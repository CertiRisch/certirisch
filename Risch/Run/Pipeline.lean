import Risch.Run.Liou
import Risch.Tower.Frac
import Risch.Rational.FastDiv
import Risch.Run.ToRat
import Risch.Linear.ArrQ
import Risch.Run.Memo

/-!
# The executable pipeline for one parametric RDE with `b = 0` (ADR 0005 P10b)

`pipeline η₀ g oracle`: the P9 pipeline on `K(t)`, `Dt = η₀` (primitive), for right sides
`g : Fin m → Frac K`. The level-below queries go to `oracle`. The stages are:
- the normal denominator (`f = 0`);
- LinearConstraints;
- the bound;
- the divide-by-`g` / SPDE loop;
- the Liouvillian rounds;
- the re-encoding (block (7.18));
- `W` by the array-based `solve`, with the constant matrix eliminated over `ℚ` when its entries
  read as rationals (O3, `solveSel`; the answer is the same, `solveSel_eq`).

Every witness is produced here and **checked**. The answer is returned only if all checks and
`ansCheckX` pass; otherwise the result is `none`, the failure channel (review H-1). The producers
need no proof: soundness rests on the checks.
-/

namespace Risch.Run

open Polynomial Risch.Rde CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

/-! ### Witness producers (unverified; every output is checked) -/

/-- Extended Euclid with **unscaled** remainders (quotients by the project's `divR`, as `gcdU`;
lead 2026-11-03: not CompPoly's scaled `xgcd`/`gcdMonic`). Unverified; every result is checked. -/
def xgcdUFuel : ℕ → Poly K → Poly K → Poly K → Poly K → Poly K → Poly K → Poly K × Poly K × Poly K
  | 0, r₀, _, s₀, _, t₀, _ => (r₀, s₀, t₀)
  | f + 1, r₀, r₁, s₀, s₁, t₀, t₁ =>
    if r₁ = 0 then (r₀, s₀, t₀) else
      let q := CPolynomial.divR r₀ r₁
      xgcdUFuel f r₁ (r₀ - q * r₁) s₁ (s₀ - q * s₁) t₁ (t₀ - q * t₁)

/-- A monic gcd with its Bézout coefficients (unscaled Euclid, then made monic). -/
def gcdWit (a b : Poly K) : GcdEvX K :=
  let x := xgcdUFuel (a.val.size + b.val.size + 1) a b 1 0 0 1
  let c : K := (x.1.leadingCoeff)⁻¹
  let g := x.1 * CPolynomial.C c
  ⟨g, CPolynomial.divR a g, CPolynomial.divR b g, x.2.1 * CPolynomial.C c,
    x.2.2 * CPolynomial.C c⟩

/-- A splitting for the primitive case (everything normal): `d_s = 1`, `d_n = d`, `s` the
squarefree part (by the project's `gcdU`). -/
def splitWit (η d : Poly K) : SplitEvX K :=
  let s := CPolynomial.divR d (CPolynomial.gcdU d (CPolynomial.derivative d))
  let N := d.natDegree
  let G := gcdWit s (Poly.polyDM η s)
  ⟨1, d, s, CPolynomial.divR d s, N, CPolynomial.divR (s ^ N) d, G.s, G.t, 0⟩

/-- `lcm` (as `a·b / gcd`, by `gcdU` and `divR`). -/
def lcmX (a b : Poly K) : Poly K := CPolynomial.divR (a * b) (CPolynomial.gcdU a b)

/-- The normal-denominator witnesses (`f = 0`). -/
def ndWit (η : Poly K) {m : ℕ} (g : Fin m → RatFn K) : ParamNormalDenomEvX K m :=
  let e := (List.finRange m).foldr (fun i acc => lcmX (g i).den acc) 1
  let se := splitWit η e
  let c₀ := gcdWit 1 se.dn
  let c₁ := gcdWit se.dn (Poly.polyDM η se.dn)
  let c₂ := gcdWit c₀.g (Poly.polyDM η c₀.g)
  ⟨⟨1, 1, 1, 1, 0, 1, 1, 0, 0⟩, e, fun i => CPolynomial.divR e (g i).den, se, c₀, c₁, c₂,
    CPolynomial.divR c₁.g c₂.g⟩

/-- The divide-by-`g` / SPDE loop (fuel-bounded). -/
def stepsWit (η : Poly K) {m : ℕ} : ℕ → Poly K → Poly K → (Fin m → Poly K) →
    List (ChainStepX K m)
  | 0, _, _, _ => []
  | fuel + 1, a, b, q =>
    if a = 1 then [] else
      let G := gcdWit a b
      if 0 < G.g.natDegree then
        let sq : Fin m → Poly K := fun i => CPolynomial.divR (q i) G.g
        let tq : Fin m → Poly K := fun i => q i - G.g * sq i
        .div G sq tq :: stepsWit η fuel G.qa G.qb sq
      else
        let r : Fin m → Poly K := fun i => G.t * q i - a * CPolynomial.divR (G.t * q i) a
        let z : Fin m → Poly K := fun i => CPolynomial.divR (q i - b * r i) a
        .spde G.s G.t r z ::
          stepsWit η fuel a (b + Poly.polyDM η a) (fun i => z i - Poly.polyDM η (r i))

/-- `stepsWit` with each level's coefficient functions stored in arrays (`Risch.Run.arrFn`), so that compiled code
evaluates each level once per index (known debt 53). Equal to `stepsWit` (`stepsWit_eq_stepsWitM`),
which the compiler uses in its place (`@[csimp]`). -/
def stepsWitM (η : Poly K) {m : ℕ} : ℕ → Poly K → Poly K → (Fin m → Poly K) →
    List (ChainStepX K m)
  | 0, _, _, _ => []
  | fuel + 1, a, b, q0 =>
    let qa := Array.ofFn q0
    let q : Fin m → Poly K := arrFn qa (by simp [qa])
    if a = 1 then [] else
      let G := gcdWit a b
      if 0 < G.g.natDegree then
        let sqa := Array.ofFn fun i : Fin m => CPolynomial.divR (q i) G.g
        let sq : Fin m → Poly K := arrFn sqa (by simp [sqa])
        let tqa := Array.ofFn fun i : Fin m => q i - G.g * sq i
        let tq : Fin m → Poly K := arrFn tqa (by simp [tqa])
        .div G sq tq :: stepsWitM η fuel G.qa G.qb sq
      else
        let ra := Array.ofFn fun i : Fin m => G.t * q i - a * CPolynomial.divR (G.t * q i) a
        let r : Fin m → Poly K := arrFn ra (by simp [ra])
        let za := Array.ofFn fun i : Fin m => CPolynomial.divR (q i - b * r i) a
        let z : Fin m → Poly K := arrFn za (by simp [za])
        .spde G.s G.t r z ::
          stepsWitM η fuel a (b + Poly.polyDM η a) (fun i => z i - Poly.polyDM η (r i))

theorem stepsWitM_eq (η : Poly K) {m : ℕ} (fuel : ℕ) (a b : Poly K) (q : Fin m → Poly K) :
    stepsWitM η fuel a b q = stepsWit η fuel a b q := by
  induction fuel generalizing a b q with
  | zero => rfl
  | succ fuel ih =>
    simp only [stepsWitM, stepsWit, arrFn_ofFn]
    split_ifs <;> simp [ih]

/-- The compiler runs `stepsWitM` for `stepsWit` (known debt 53). -/
@[csimp] theorem stepsWit_eq_stepsWitM : @stepsWit = @stepsWitM := by
  funext K _ _ _ η m fuel a b q
  exact (stepsWitM_eq η fuel a b q).symm

/-- `polyRows`, executed. -/
def polyRowsX {m : ℕ} (v : Fin m → Poly K) : List (Fin m → K) :=
  (List.range ((Finset.univ.sup fun i => (v i).natDegree) + 1)).map fun j i => (v i).coeff j

/-! ### The pipeline -/

/-- All of the run's checks except the final `ansCheckX`. -/
def pipeChecks (η₀ : K) {m : ℕ} (g : Fin m → RatFn K) (nd : ParamNormalDenomEvX K m) (d : Poly K)
    (qd q r : Fin m → Poly K) (steps : List (ChainStepX K m)) (μ : ℤ) (nB : ℕ) : Bool :=
  let η := CPolynomial.C η₀
  let nx := ndNextX η nd g
  nd.checkLI η g && linConsCheckX d nx.2.2 qd q r && decide (μ = muX nx.2.2) &&
    decide ((nB : ℤ) = (nd.h.natDegree : ℤ) + max 0 (1 - μ) - stepsDropX steps nx.1) &&
    stepsOkX η steps nx.1 nx.2.1 q &&
    decide ((stepsEndX η steps nx.1 nx.2.1 q).1 = 1) &&
    decide ((stepsEndX η steps nx.1 nx.2.1 q).2.1 = 0)

/-- **F-1 (P10c, signed off 2026-11-03).** The LinearConstraints and divide-by-`g` rows made
constant by the array-based ConstantSystem (as `ChainEv.consRows`; Bronstein p.224). -/
def consRowsX {m : ℕ} (r : Fin m → Poly K) (steps : List (ChainStepX K m)) : List (Fin m → K) :=
  (Risch.Linear.constantSystemArr m
    (((polyRowsX r) ++ (stepsConsX steps).flatMap polyRowsX).map fun v => (Array.ofFn v, 0))).map
    fun e => Risch.Linear.Arr.toVec m e.1

/-- The rows on `(c ; d)` (as `ChainEv.rows`). -/
def innerRowsX {m : ℕ} (S : LStateX K m) (r : Fin m → Poly K) (steps : List (ChainStepX K m)) :
    List (Fin (m + S.M) → K) :=
  (S.rows.map (fun v => Fin.append (0 : Fin m → K) v) ++
    (List.finRange m).map fun i => Fin.append (-(Pi.single i (1 : K))) (Pi.single (S.emb i) 1)) ++
  (consRowsX r steps).map fun v => Fin.append v 0

/-- The re-encoded rows on `(c ; d′ ; d)` (as `ChainEv.ansRows`). -/
def ansRowsX {m : ℕ} (S : LStateX K m) (r : Fin m → Poly K) (steps : List (ChainStepX K m)) :
    List (Fin (m + (m + S.M)) → K) :=
  (List.finRange m).map (fun i => Fin.append (-(Pi.single i 1)) (Fin.append (Pi.single i 1) 0)) ++
    (innerRowsX S r steps).map fun v => Fin.append (fun i => v (Fin.castAdd S.M i))
      (Fin.append (0 : Fin m → K) (fun j => v (Fin.natAdd m j)))

/-- The run's witnesses before the Liouvillian stage. -/
structure PipeData (K : Type) [Field K] (m : ℕ) where
  nd : ParamNormalDenomEvX K m
  d : Poly K
  qd : Fin m → Poly K
  q : Fin m → Poly K
  r : Fin m → Poly K
  steps : List (ChainStepX K m)
  μ : ℤ
  nB : ℕ

/-- The next problem after the normal denominator. -/
def PipeData.nx (η₀ : K) {m : ℕ} (D : PipeData K m) (gr : Fin m → RatFn K) :
    Poly K × Poly K × (Fin m → RatFn K) := ndNextX (CPolynomial.C η₀) D.nd gr

/-- The final problem after the steps. -/
def PipeData.fin (η₀ : K) {m : ℕ} (D : PipeData K m) (gr : Fin m → RatFn K) :
    Poly K × Poly K × (Fin m → Poly K) :=
  stepsEndX (CPolynomial.C η₀) D.steps (D.nx η₀ gr).1 (D.nx η₀ gr).2.1 D.q

/-- The back-transform `(ρ, M)`. -/
def PipeData.back (η₀ : K) {m : ℕ} (D : PipeData K m) (gr : Fin m → RatFn K) :
    (Fin m → Poly K) × Poly K :=
  stepsBackX (CPolynomial.C η₀) D.steps (D.nx η₀ gr).1 (D.nx η₀ gr).2.1 D.q

/-- **Producing the witnesses** (unverified; all checked later). -/
def pipeData (η₀ : K) {m : ℕ} (gr : Fin m → RatFn K) : PipeData K m :=
  let η := CPolynomial.C η₀
  let nd := ndWit η gr
  let nx := ndNextX η nd gr
  let g₁ := nx.2.2
  let d := (List.finRange m).foldr (fun i acc => lcmX (g₁ i).den acc) 1
  let qd : Fin m → Poly K := fun i => CPolynomial.divR d (g₁ i).den
  let q : Fin m → Poly K := fun i => CPolynomial.divR ((g₁ i).num * qd i) d
  let r : Fin m → Poly K := fun i => (g₁ i).num * qd i - d * q i
  let steps := stepsWit η (2 * nx.1.natDegree + 2) nx.1 nx.2.1 q
  let μ := muX g₁
  let nB : ℕ := ((nd.h.natDegree : ℤ) + max 0 (1 - μ) - stepsDropX steps nx.1).toNat
  ⟨nd, d, qd, q, r, steps, μ, nB⟩

/-- The re-encoded basis (block (7.18)). -/
def basisX (η₀ : K) {m : ℕ} (D : PipeData K m) (gr : Fin m → RatFn K) (S : LStateX K m)
    (hh : D.nd.h ≠ 0) : Fin (m + S.M) → Frac K :=
  Fin.append (fun i => Frac.mk ⟨(D.back η₀ gr).1 i, D.nd.h, hh⟩)
    (fun j => Frac.mk ⟨(D.back η₀ gr).2 * S.P j, D.nd.h, hh⟩)

/-- The answer, given `W`. -/
def assemble (η₀ : K) {m : ℕ} (D : PipeData K m) (gr : Fin m → RatFn K) (S : LStateX K m)
    (hh : D.nd.h ≠ 0) (W : Fin (ansRowsX S D.r D.steps).length → Frac K) :
    ParamRdeAns (Frac K) m :=
  ⟨m + S.M, basisX η₀ D gr S hh, (ansRowsX S D.r D.steps).length,
    fun l j => Frac.C ((ansRowsX S D.r D.steps).get l j), W⟩

/-- **The executable pipeline.** `none` on any failed check (H-1). -/
def pipeline [CharZero K] [ToRat K] (η₀ : K)
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M)) {m : ℕ}
    (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let gr : Fin m → RatFn K := fun i => (g i).1
  let D := pipeData η₀ gr
  match liouRunX η₀ oracle (D.nB + 1) (liouInitX (D.fin η₀ gr).2.2 D.nB) with
  | none => none
  | some S =>
    if hh : D.nd.h = 0 then none else
    let rows := ansRowsX S D.r D.steps
    let vec : Fin (m + (m + S.M)) → Frac K :=
      Fin.addCases (fun i => -g i) (fun j => (basisX η₀ D gr S hh j)′)
    match Risch.Linear.solveSel (Rat.castHom (Frac K)) ToRat.toRat? (m + (m + S.M)) rows.length
        (Risch.Linear.Arr.ofMatrix fun j l => Frac.C (rows.get l j)) (Array.ofFn vec) with
    | .inr _ => none
    | .inl W =>
      let ans := assemble η₀ D gr S hh (Risch.Linear.Arr.toVec _ W)
      if pipeChecks η₀ gr D.nd D.d D.qd D.q D.r D.steps D.μ D.nB && ansCheckX 0 g ans then some ans
      else none

/-- What `pipeline` returning `some` means. -/
theorem pipeline_eq_some [CharZero K] [ToRat K] (η₀ : K)
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M))
    {m : ℕ} (g : Fin m → Frac K) (ans : ParamRdeAns (Frac K) m)
    (h : pipeline η₀ oracle g = some ans) :
    ∃ S hh W, liouRunX η₀ oracle ((pipeData η₀ fun i => (g i).1).nB + 1)
        (liouInitX ((pipeData η₀ fun i => (g i).1).fin η₀ fun i => (g i).1).2.2
          (pipeData η₀ fun i => (g i).1).nB) = some S ∧
      ans = assemble η₀ (pipeData η₀ fun i => (g i).1) (fun i => (g i).1) S hh W ∧
      pipeChecks η₀ (fun i => (g i).1) (pipeData η₀ fun i => (g i).1).nd
        (pipeData η₀ fun i => (g i).1).d (pipeData η₀ fun i => (g i).1).qd
        (pipeData η₀ fun i => (g i).1).q (pipeData η₀ fun i => (g i).1).r
        (pipeData η₀ fun i => (g i).1).steps (pipeData η₀ fun i => (g i).1).μ
        (pipeData η₀ fun i => (g i).1).nB = true ∧
      (letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩;
        ansCheckX 0 g ans = true) := by
  unfold pipeline at h
  dsimp only at h
  split at h
  · cases h
  rename_i S hS
  split at h
  · cases h
  rename_i hh
  split at h
  · cases h
  rename_i W hW
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true] at hc
  exact ⟨S, hh, _, hS, rfl, hc.1, hc.2⟩

end Risch.Run

import Risch.Run.Liou
import Risch.Tower.Frac
import Risch.Rational.FastDiv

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
- `W` by the array-based `solve`.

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

/-- The re-encoded rows on `(c ; d′ ; d)` (as `ChainEv.ansRows`). -/
def ansRowsX {m : ℕ} (S : LStateX K m) (r : Fin m → Poly K) (steps : List (ChainStepX K m)) :
    List (Fin (m + (m + S.M)) → K) :=
  let rows : List (Fin (m + S.M) → K) :=
    (S.rows.map (fun v => Fin.append (0 : Fin m → K) v) ++
      (List.finRange m).map fun i => Fin.append (-(Pi.single i (1 : K))) (Pi.single (S.emb i) 1)) ++
    ((polyRowsX r) ++ (stepsConsX steps).flatMap polyRowsX).map fun v => Fin.append v 0
  (List.finRange m).map (fun i => Fin.append (-(Pi.single i 1)) (Fin.append (Pi.single i 1) 0)) ++
    rows.map fun v => Fin.append (fun i => v (Fin.castAdd S.M i))
      (Fin.append (0 : Fin m → K) (fun j => v (Fin.natAdd m j)))

/-- **The executable pipeline.** `none` on any failed check (H-1). -/
def pipeline (η₀ : K) (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M)) {m : ℕ}
    (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let η := CPolynomial.C η₀
  let gr : Fin m → RatFn K := fun i => (g i).1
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
  let fin := stepsEndX η steps nx.1 nx.2.1 q
  match liouRunX η₀ oracle (nB + 1) (liouInitX fin.2.2 nB) with
  | none => none
  | some S =>
    if hh : nd.h = 0 then none else
    let back := stepsBackX η steps nx.1 nx.2.1 q
    let basis : Fin (m + S.M) → Frac K := Fin.append
      (fun i => Frac.mk ⟨back.1 i, nd.h, hh⟩) (fun j => Frac.mk ⟨back.2 * S.P j, nd.h, hh⟩)
    let rows := ansRowsX S r steps
    let A : Fin rows.length → Fin (m + (m + S.M)) → Frac K := fun l j => Frac.C (rows.get l j)
    let vec : Fin (m + (m + S.M)) → Frac K :=
      Fin.addCases (fun i => -g i) (fun j => (basis j)′)
    match Risch.Linear.solveArr (m + (m + S.M)) rows.length
        (Risch.Linear.Arr.ofMatrix fun j l => A l j) (Array.ofFn vec) with
    | .inr _ => none
    | .inl W =>
      let ans : ParamRdeAns (Frac K) m :=
        ⟨m + S.M, basis, rows.length, A, Risch.Linear.Arr.toVec rows.length W⟩
      if pipeChecks η₀ gr nd d qd q r steps μ nB && ansCheckX 0 g ans then some ans else none

end Risch.Run

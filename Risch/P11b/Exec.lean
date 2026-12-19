import Risch.Exp.Driver
import Risch.Run.LimIntX
import Risch.S2b.OpsCore
import Risch.Run.Memo

/-!
# P11b, executable bodies: the checkpoint (ADR 0005 "P11b draft v2", lead's decisions 2026-11-05)

The lead's checkpoint: one log level above an exp level, end to end, before generalizing. This file
holds the executable bodies the checkpoint path needs. **No proofs yet:** every parametric answer
is checked at run time (`ansCheckX`, the sound direction, `ParamRdeAns.sound`). Its spanning part,
and every other stage statement, are proved after the bodies, as decision 8 requires.

* `baseParamX`: the parametric RDE `Dy + f·y = Σ cᵢ·gᵢ` on `ℚ(x)`, `D = d/dx`, for **any** `f`.
  It uses ParamRdeNormalDenominator (p.219) and ParamRdeBoundDegreeBase (p.228) for the
  denominator `h` and the degree bound `n`. Then `y = Σ dₑ xᵉ/h`, and the equation is one linear
  system over `ℚ`: the coefficient rows of `E·(Dy + f·y − Σ cᵢ·gᵢ)`.
* `liReduceExp`: LimitedIntegrateReduce (p.248) at an exp level, for `Dv = Σ cᵢ·gᵢ`. It computes
  the normal part `h_n`, the special part `h_s = tᵏ` and the bound `N` with **no question** (M-2).
* `coreG`: from LinearConstraints (p.223) on, at an exp (`Dt = η₀·t`) or primitive (`Dt = η₀`) level:
  - the divide-by-gcd / ParSPDE loop (P9's `stepsWit`, generic in `η`);
  - the cancellation case `b ∈ k` (p.241, (7.23)), which decouples into one parametric RDE per
    power `tʲ`, `Dqⱼ + (b + j·η₀)·qⱼ = …` **one level down** (`below`);
  - the re-encoding, as P9's `ansRowsX`.
  - the non-cancellation case `deg b > 0` (ParamPolyRischDENoCancel1, p.234).
* `limIntExpX`: LimitedIntegrate at an exp level (Cor. 7.2.1, through `liReduceExp`).
* `stepLogExpX`: a log level over a level with an exp step below. P10's stages and IPP run with
  `limIntExpX`; the degree-0 remainder goes to `down`, P11a's run one level down.
-/

namespace Risch.P11b

open Risch Risch.Run Risch.Exp Risch.Rde Polynomial
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## The 3-valued parametric answer (draft v2, unchanged) -/

inductive ParamAns3 {n : ℕ} (T : Tower n) (M : ℕ) where
  | ans (a : ParamRdeAns (Lvl n) M)
  | cond (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
  | fail

/-! ## Polynomial helpers -/

section Helpers

variable {K : Type} [Field K] [DecidableEq K]

/-- `lcm` of a finite family (by `lcmX`). -/
def lcmL {m : ℕ} (d : Fin m → Poly K) : Poly K :=
  (List.finRange m).foldr (fun i acc => lcmX (d i) acc) 1

/-- The monic associate (`0` stays `0`). -/
def monicP (p : Poly K) : Poly K :=
  if p = 0 then p else p * CPolynomial.C (p.leadingCoeff)⁻¹

/-- `p·tᵉ` for `e ≥ 0`, `p div t⁻ᵉ` for `e < 0`. -/
def mulXz (p : Poly K) (e : ℤ) : Poly K :=
  if 0 ≤ e then p * CPolynomial.X ^ e.toNat else CPolynomial.divR p (CPolynomial.X ^ (-e).toNat)

/-- The degree as an integer, `−1` for `0` (enough for the bounds: `−∞` is never needed below
`−1` there). -/
def degZ (p : Poly K) : ℤ := if p = 0 then -1 else p.natDegree

/-- The largest degree of the polynomial parts, `0` if there are none. -/
def maxDeg {m : ℕ} (q : Fin m → Poly K) : ℕ := Finset.univ.sup fun i => (q i).natDegree

/-- **Coefficient rows** of a family of fractions: with `E` the lcm of the denominators,
`E·vⱼ = Σₑ (rows e j)·xᵉ`. -/
def coeffRows {N : ℕ} (v : Fin N → RatFn K) : Poly K × List (Fin N → K) :=
  let E := lcmL fun j => (v j).den
  let nums : Fin N → Poly K := fun j => (v j).num * CPolynomial.divR E (v j).den
  (E, (List.range (maxDeg nums + 1)).map fun e j => (nums j).coeff e)

end Helpers

/-! ## Weak normalization of `f` (Thm 7.1.1's hypothesis; Thm 6.1.1) -/

section Weak

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}

/-- **Solving through a weak normalizer `q`**: with `f' = f − Dq/q`, `y` solves
`Dy + f·y = Σ cᵢ·gᵢ` iff `z = q·y` solves `Dz + f'·z = Σ cᵢ·(q·gᵢ)`. An answer `(fⱼ, A, W)` of the
second gives `(fⱼ/q, A, W/q)` for the first (the checked identity divides by `q`). -/
def viaWeak (tp : Poly K) (q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m × List Q) :=
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  let qf : Frac K := Run.ofP q
  if qf = 0 then none else
  if q = 1 then solve f g else
  match solve (f - (qf)′ / qf) (fun i => qf * g i) with
  | none => none
  | some (a, qs) =>
    let ans : ParamRdeAns (Frac K) m := ⟨a.r, fun j => a.f j / qf, a.s, a.A, fun l => a.W l / qf⟩
    if ansCheckX f g ans then some (ans, qs) else none

end Weak

/-! ## The base level `ℚ(x)`: the parametric RDE for any `f` -/

section Base

/-- ParamRdeBoundDegreeBase (p.228) for `a·Dq + b·q = Σ cᵢ·qᵢ`, `D = d/dx`. -/
def boundBaseParamK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀]
    (a b : Poly K₀) (dc : ℕ) : ℕ :=
  let da : ℤ := a.natDegree
  let db : ℤ := degZ b
  let n0 : ℤ := max 0 ((dc : ℤ) - max db (da - 1))
  let n1 : ℤ :=
    if b ≠ 0 ∧ db = da - 1 then
      match ToRat.toRat? (-(b.leadingCoeff / a.leadingCoeff)) with
      | some s => if s.den = 1 then max n0 (max s.num ((dc : ℤ) - db)) else n0
      | none => n0
    else n0
  n1.toNat

/-- **The parametric RDE on `ℚ(x)`** (any `f`). `none` if a produced witness fails its check. -/
def baseParamXK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] {m : ℕ}
    (f : Frac K₀) (g : Fin m → Frac K₀) : Option (ParamRdeAns (Frac K₀) m) :=
  letI : Differential K₀ := ⟨0⟩
  letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  let fr := f.1
  -- ParamRdeNormalDenominator (p.219): every irreducible of `ℚ[x]` is normal
  let dn := fr.den
  let en := lcmL fun i => (g i).1.den
  let p := CPolynomial.gcdU dn en
  let h := monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
    (CPolynomial.gcdU p (CPolynomial.derivative p)))
  if hh : h = 0 then none else
  let a := dn * h
  let b := h * fr.num - dn * CPolynomial.derivative h
  -- the polynomial parts of `dₙh²gᵢ` (LinearConstraints, p.223), for the bound only
  let G : Fin m → RatFn K₀ := fun i => ⟨dn * h ^ 2 * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩
  let d := lcmL fun i => (G i).den
  let q : Fin m → Poly K₀ := fun i =>
    CPolynomial.divR ((G i).num * CPolynomial.divR d (G i).den) d
  let nB := boundBaseParamK a b (maxDeg q)
  -- `y = Σ dₑ xᵉ/h`, `e ≤ nB`
  let basis : Fin (nB + 1) → Frac K₀ := fun e =>
    Frac.mk ⟨CPolynomial.X ^ (e : ℕ), h, hh⟩
  let vec : Fin (m + (nB + 1)) → Frac K₀ :=
    Fin.addCases (fun i => -g i) (fun e => (basis e)′ + f * basis e)
  let cr := coeffRows fun j => (vec j).1
  if hE : cr.1 = 0 then none else
  let ans : ParamRdeAns (Frac K₀) m :=
    ⟨nB + 1, basis, cr.2.length, fun l j => Frac.C (cr.2.get l j),
      fun l => Frac.mk ⟨CPolynomial.X ^ (l : ℕ), cr.1, hE⟩⟩
  if ansCheckX f g ans then some ans else none

/-- **`baseParamX` after weak normalization** (Thm 6.1.1 with `Dx = 1`; every irreducible is
normal). -/
def baseParamWK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
    (ops0 : Risch.S2b.ExpOps K₀ K₀) {m : ℕ} (f : Frac K₀) (g : Fin m → Frac K₀) :
    Option (ParamRdeAns (Frac K₀) m) :=
  letI : Differential K₀ := ⟨0⟩
  let q := (Risch.S2b.weakNormWitGK ops0 (CPolynomial.C 1) (splitWit (CPolynomial.C 1)) f).1
  (viaWeak (Q := Unit) (CPolynomial.C 1) q (fun f' _ g' => (baseParamXK f' g').map fun a => (a, []))
    f g).map Prod.fst

/-- ParamRdeBoundDegreeBase (p.228) for `a·Dq + b·q = Σ cᵢ·qᵢ`, `D = d/dx`. -/
def boundBaseParam (a b : Poly ℚ) (dc : ℕ) : ℕ :=
  let da : ℤ := a.natDegree
  let db : ℤ := degZ b
  let n0 : ℤ := max 0 ((dc : ℤ) - max db (da - 1))
  let n1 : ℤ :=
    if b ≠ 0 ∧ db = da - 1 then
      let s : ℚ := -(b.leadingCoeff / a.leadingCoeff)
      if s.den = 1 then max n0 (max s.num ((dc : ℤ) - db)) else n0
    else n0
  n1.toNat

/-- **The parametric RDE on `ℚ(x)`** (any `f`). `none` if a produced witness fails its check. -/
def baseParamX {m : ℕ} (f : Frac ℚ) (g : Fin m → Frac ℚ) : Option (ParamRdeAns (Frac ℚ) m) :=
  letI : Differential ℚ := ⟨0⟩
  letI : Differential (Frac ℚ) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  let fr := f.1
  -- ParamRdeNormalDenominator (p.219): every irreducible of `ℚ[x]` is normal
  let dn := fr.den
  let en := lcmL fun i => (g i).1.den
  let p := CPolynomial.gcdU dn en
  let h := monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
    (CPolynomial.gcdU p (CPolynomial.derivative p)))
  if hh : h = 0 then none else
  let a := dn * h
  let b := h * fr.num - dn * CPolynomial.derivative h
  -- the polynomial parts of `dₙh²gᵢ` (LinearConstraints, p.223), for the bound only
  let G : Fin m → RatFn ℚ := fun i => ⟨dn * h ^ 2 * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩
  let d := lcmL fun i => (G i).den
  let q : Fin m → Poly ℚ := fun i =>
    CPolynomial.divR ((G i).num * CPolynomial.divR d (G i).den) d
  let nB := boundBaseParam a b (maxDeg q)
  -- `y = Σ dₑ xᵉ/h`, `e ≤ nB`
  let basis : Fin (nB + 1) → Frac ℚ := fun e =>
    Frac.mk ⟨CPolynomial.X ^ (e : ℕ), h, hh⟩
  let vec : Fin (m + (nB + 1)) → Frac ℚ :=
    Fin.addCases (fun i => -g i) (fun e => (basis e)′ + f * basis e)
  let cr := coeffRows fun j => (vec j).1
  if hE : cr.1 = 0 then none else
  let ans : ParamRdeAns (Frac ℚ) m :=
    ⟨nB + 1, basis, cr.2.length, fun l j => Frac.C (cr.2.get l j),
      fun l => Frac.mk ⟨CPolynomial.X ^ (l : ℕ), cr.1, hE⟩⟩
  if ansCheckX f g ans then some ans else none

/-- **`baseParamX` after weak normalization** (Thm 6.1.1 with `Dx = 1`; every irreducible is
normal). -/
def baseParamW {m : ℕ} (f : Frac ℚ) (g : Fin m → Frac ℚ) : Option (ParamRdeAns (Frac ℚ) m) :=
  letI : Differential ℚ := ⟨0⟩
  let q := (weakNormWitG (CPolynomial.C 1) (splitWit (CPolynomial.C 1)) f).1
  (viaWeak (Q := Unit) (CPolynomial.C 1) q (fun f' _ g' => (baseParamX f' g').map fun a => (a, []))
    f g).map Prod.fst

end Base

/-! ## An exp level `k(t)`, `Dt = η₀·t` -/

section ExpLevel

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  {Q : Type}

/-- The input of the polynomial core: `a·Dp + b·p = Σ cᵢ·Gᵢ`, `y = p/H`, `deg p ≤ N`. -/
structure CoreIn (K : Type) [Field K] [DecidableEq K] (m : ℕ) where
  a : Poly K
  b : Poly K
  G : Fin m → RatFn K
  H : Poly K
  N : ℕ

/-- **The exp round** (p.241, (7.23)): the `tʲ` coefficient's answer, no coupling to `tʲ⁻¹`. -/
def nextExp {m : ℕ} (S : LStateX K m) (j : ℕ) (ans : ParamRdeAns K S.M) : LStateX K m where
  M := S.M + ans.r
  emb := fun i => Fin.castAdd ans.r (S.emb i)
  P := Fin.append S.P fun x => CPolynomial.C (ans.f x) * CPolynomial.X ^ j
  Q := Fin.append (fun l => S.Q l - CPolynomial.C ((S.Q l).coeff j) * CPolynomial.X ^ j)
    fun _ => 0
  rows := S.rows.map (fun v => Fin.append v 0) ++ List.ofFn ans.A

/-- The rounds `j = n, n − 1, …, 0`: `Dqⱼ + (b₀ + j·η₀)·qⱼ = Σ (coefficients)` one level down. -/
def expRounds (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) {m : ℕ} :
    ℕ → LStateX K m → Option (LStateX K m × List Q)
  | 0, S => some (S, [])
  | j + 1, S =>
    let rhs : Fin S.M → K := fun l => (S.Q l).coeff j
    match below (b₀ + (j : K) * η₀) S.M rhs with
    | none => none
    | some (a, qs) =>
      if ansCheckX (b₀ + (j : K) * η₀) rhs a then
        (expRounds η₀ b₀ below j (nextExp S j a)).map fun r => (r.1, qs ++ r.2)
      else none

/-- The primitive rounds (p.241, (7.22)): `Dqⱼ + b₀·qⱼ = (coefficients)` one level down, with the
coupling `j·η₀·fₓ·tʲ⁻¹` of `D(fₓtʲ)` passed to the next round (`LStateX.next`, P9). -/
def primRounds (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) {m : ℕ} :
    ℕ → LStateX K m → Option (LStateX K m × List Q)
  | 0, S => some (S, [])
  | j + 1, S =>
    let rhs : Fin S.M → K := fun l => (S.Q l).coeff j
    match below b₀ S.M rhs with
    | none => none
    | some (a, qs) =>
      if ansCheckX b₀ rhs a then
        (primRounds η₀ b₀ below j (S.next η₀ j a)).map fun r => (r.1, qs ++ r.2)
      else none

/-- The level kinds of the core. -/
inductive Kind where
  | exp
  | prim

/-- `Dt` as a polynomial: `η₀·t` (exp) or `η₀` (primitive). -/
def Kind.tp (κ : Kind) (η₀ : K) : Poly K :=
  match κ with
  | .exp => CPolynomial.C η₀ * CPolynomial.X
  | .prim => CPolynomial.C η₀

/-- **ParamPolyRischDENoCancel1 (p.234)** for `Dt = η` a Liouvillian monomial (`deg b > 0 ≥
δ(t) − 1`): the loop
`sᵢ = coeff(qᵢ, tⁿ⁺ᵈᵇ)/lc b`, `hᵢ += sᵢtⁿ`, `qᵢ −= D(sᵢtⁿ) + b·sᵢtⁿ`, for `n = N, …, 0`.
It returns the state with `P = h` (so `q = Σ cᵢ·hᵢ` through the link rows `dᵢ = cᵢ`, block
(7.18)) and the constant rows of `Σ cᵢ·qᵢ = 0` (Lemma 7.1.2). -/
def noCancel1G (η : Poly K) {m : ℕ} (b : Poly K) (N : ℕ) (q : Fin m → Poly K) : LStateX K m :=
  let db := b.natDegree
  let lb := b.leadingCoeff
  let step : (Fin m → Poly K) × (Fin m → Poly K) → ℕ → (Fin m → Poly K) × (Fin m → Poly K) :=
    fun hq n =>
      let s : Fin m → Poly K := fun i =>
        CPolynomial.C ((hq.2 i).coeff (n + db) / lb) * CPolynomial.X ^ n
      (fun i => hq.1 i + s i, fun i => hq.2 i - (Poly.polyDM η (s i) + b * s i))
  let hq := ((List.range (N + 1)).reverse).foldl step (0, q)
  let eqs : List (Risch.Linear.Eqn K m) :=
    (List.range (maxDeg hq.2 + 1)).map fun e => (fun i => (hq.2 i).coeff e, 0)
  { M := m, emb := id, P := hq.1, Q := 0,
    rows := (Risch.Linear.constantSystemArr m (eqs.map fun e => (Array.ofFn e.1, e.2))).map
      fun e => Risch.Linear.Arr.toVec m e.1 }

/-- **The ParSPDE loop with its bound** (p.231): P9's `stepsWit`, stopping after the SPDE step that
makes the bound `n` negative (Bronstein's `n < 0` exit). Then the remaining unknown is `0`, and its
equation becomes the constraint `Σ cᵢ·qᵢ = 0`. P9's `f = 0` pipeline always reaches `a = 1` first;
for general `f` the bound can run out with `deg a > 0` (`Dy + y/θ = …`, `Test/P11bDegenerate.lean`). -/
def stepsWitB {K : Type} [Field K] [DecidableEq K] [Differential K] (η : Poly K) {m : ℕ} :
    ℕ → ℤ → Poly K → Poly K → (Fin m → Poly K) → List (ChainStepX K m)
  | 0, _, _, _, _ => []
  | fuel + 1, n, a, b, q =>
    if a = 1 then [] else
      let G := gcdWit a b
      if 0 < G.g.natDegree then
        let sq : Fin m → Poly K := fun i => CPolynomial.divR (q i) G.g
        let tq : Fin m → Poly K := fun i => q i - G.g * sq i
        .div G sq tq :: stepsWitB η fuel n G.qa G.qb sq
      else
        let r : Fin m → Poly K := fun i => G.t * q i - a * CPolynomial.divR (G.t * q i) a
        let z : Fin m → Poly K := fun i => CPolynomial.divR (q i - b * r i) a
        .spde G.s G.t r z ::
          if n - a.natDegree < 0 then [] else
          stepsWitB η fuel (n - a.natDegree) a (b + Poly.polyDM η a)
            (fun i => z i - Poly.polyDM η (r i))

/-- `stepsWitB` with each level's coefficient functions stored in arrays (`Risch.Run.arrFn`), so that compiled code
evaluates each level once per index (known debt 53). Equal to `stepsWitB` (`stepsWitBM_eq`), which
the compiler uses in its place (`@[csimp]`). -/
def stepsWitBM {K : Type} [Field K] [DecidableEq K] [Differential K] (η : Poly K) {m : ℕ} :
    ℕ → ℤ → Poly K → Poly K → (Fin m → Poly K) → List (ChainStepX K m)
  | 0, _, _, _, _ => []
  | fuel + 1, n, a, b, q0 =>
    let qa := Array.ofFn q0
    let q : Fin m → Poly K := arrFn qa (by simp [qa])
    if a = 1 then [] else
      let G := gcdWit a b
      if 0 < G.g.natDegree then
        let sqa := Array.ofFn fun i : Fin m => CPolynomial.divR (q i) G.g
        let sq : Fin m → Poly K := arrFn sqa (by simp [sqa])
        let tqa := Array.ofFn fun i : Fin m => q i - G.g * sq i
        let tq : Fin m → Poly K := arrFn tqa (by simp [tqa])
        .div G sq tq :: stepsWitBM η fuel n G.qa G.qb sq
      else
        let ra := Array.ofFn fun i : Fin m => G.t * q i - a * CPolynomial.divR (G.t * q i) a
        let r : Fin m → Poly K := arrFn ra (by simp [ra])
        let za := Array.ofFn fun i : Fin m => CPolynomial.divR (q i - b * r i) a
        let z : Fin m → Poly K := arrFn za (by simp [za])
        .spde G.s G.t r z ::
          if n - a.natDegree < 0 then [] else
          stepsWitBM η fuel (n - a.natDegree) a (b + Poly.polyDM η a)
            (fun i => z i - Poly.polyDM η (r i))

theorem stepsWitBM_eq {K : Type} [Field K] [DecidableEq K] [Differential K] (η : Poly K) {m : ℕ}
    (fuel : ℕ) (n : ℤ) (a b : Poly K) (q : Fin m → Poly K) :
    stepsWitBM η fuel n a b q = stepsWitB η fuel n a b q := by
  induction fuel generalizing n a b q with
  | zero => rfl
  | succ fuel ih =>
    simp only [stepsWitBM, stepsWitB, arrFn_ofFn]
    split_ifs <;> simp [ih]

/-- The compiler runs `stepsWitBM` for `stepsWitB` (known debt 53). -/
@[csimp] theorem stepsWitB_eq_stepsWitBM : @stepsWitB = @stepsWitBM := by
  funext K _ _ _ η m fuel n a b q
  exact (stepsWitBM_eq η fuel n a b q).symm

/-- The state with no unknowns: the solution is `0`, subject to `Σ cᵢ·qᵢ = 0` (constant rows,
Lemma 7.1.2). -/
def zeroStateX {K : Type} [Field K] [DecidableEq K] [Differential K] {m : ℕ}
    (q : Fin m → Poly K) : LStateX K m :=
  let eqs : List (Risch.Linear.Eqn K m) :=
    (List.range (maxDeg q + 1)).map fun e => (fun i => (q i).coeff e, 0)
  { M := m, emb := id, P := 0, Q := 0,
    rows := (Risch.Linear.constantSystemArr m (eqs.map fun e => (Array.ofFn e.1, e.2))).map
      fun e => Risch.Linear.Arr.toVec m e.1 }

/-- **The polynomial core at an exp or primitive level** (LinearConstraints p.223, the ParSPDE loop p.231,
NoCancel1 p.234 for `deg b > 0`, the cancellation case `b ∈ k` p.241, (7.23) at an exp level, (7.22) at a primitive one). `none` on a
failed check. -/
def coreG (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m) :
    Option (ParamRdeAns (Frac K) m × List Q) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  let η : Poly K := κ.tp η₀
  if ci.a = 0 then none else
  -- LinearConstraints
  let d := lcmL fun i => (ci.G i).den
  let qd : Fin m → Poly K := fun i => CPolynomial.divR d (ci.G i).den
  let q0 : Fin m → Poly K := fun i => CPolynomial.divR ((ci.G i).num * qd i) d
  let r : Fin m → Poly K := fun i => (ci.G i).num * qd i - d * q0 i
  -- make `a` monic
  let la := ci.a.leadingCoeff
  let a := ci.a * CPolynomial.C la⁻¹
  let b := ci.b * CPolynomial.C la⁻¹
  let q : Fin m → Poly K := fun i => q0 i * CPolynomial.C la⁻¹
  -- the divide-by-gcd / SPDE loop
  let steps := stepsWitB η (2 * a.natDegree + ci.N + 3) (ci.N : ℤ) a b q
  -- the witness checks of LinearConstraints and of the step list (P9's, rule 9c)
  if !(linConsCheckX d ci.G qd q0 r && stepsOkX η steps a b q) then none else
  let fin := stepsEndX η steps a b q
  let nBz : ℤ := (ci.N : ℤ) - stepsDropX steps a
  let nB : ℕ := nBz.toNat
  if fin.1 ≠ 1 ∧ 0 ≤ nBz then none else
  let rounds : Option (LStateX K m × List Q) :=
    if nBz < 0 then some (zeroStateX fin.2.2, [])
    else if 0 < fin.2.1.natDegree then some (noCancel1G η fin.2.1 nB fin.2.2, [])
    else match κ with
      | .exp => expRounds η₀ (fin.2.1.coeff 0) below (nB + 1) (liouInitX fin.2.2 nB)
      | .prim => primRounds η₀ (fin.2.1.coeff 0) below (nB + 1) (liouInitX fin.2.2 nB)
  match rounds with
  | none => none
  | some (S, qs) =>
    if hH : ci.H = 0 then none else
    let back := stepsBackX η steps a b q
    let rows := ansRowsX S r steps
    let basis : Fin (m + S.M) → Frac K :=
      Fin.append (fun i => Frac.mk ⟨back.1 i, ci.H, hH⟩)
        (fun j => Frac.mk ⟨back.2 * S.P j, ci.H, hH⟩)
    let vec : Fin (m + (m + S.M)) → Frac K :=
      Fin.addCases (fun i => -g i) (fun j => (basis j)′ + f * basis j)
    match Risch.Linear.solveSel (Rat.castHom (Frac K)) ToRat.toRat? (m + (m + S.M)) rows.length
        (Risch.Linear.Arr.ofMatrix fun j l => Frac.C (rows.get l j)) (Array.ofFn vec) with
    | .inr _ => none
    | .inl W =>
      let ans : ParamRdeAns (Frac K) m :=
        ⟨m + S.M, basis, rows.length, fun l j => Frac.C (rows.get l j),
          Risch.Linear.Arr.toVec _ W⟩
      if ansCheckX f g ans then some (ans, qs) else none

/-- **LimitedIntegrateReduce (p.248) at an exp level**, for `Dv = Σ cᵢ·gᵢ`. `t` is the only
special irreducible and `S¹ = Sⁱʳʳ`, so `h_s = tᵏ`. With `v = p/(h_n·h_s)`:
`h_n·Dp − (Dh_n + k·η₀·h_n)·p = Σ cᵢ·h_n²·h_s·gᵢ`, `deg p ≤ deg h_n + k + max(0, −μ)`
(Cor. 7.2.1 (ii), `δ(t) = 1`). No question is asked (M-2). -/
def liReduceExp (η₀ : K) {m : ℕ} (g : Fin m → Frac K) : CoreIn K m :=
  let η : Poly K := CPolynomial.C η₀ * CPolynomial.X
  let ks : Fin m → ℕ := fun i => ordX (g i).1.den
  let dns : Fin m → Poly K := fun i =>
    CPolynomial.divR (g i).1.den (CPolynomial.X ^ ks i)
  let c := lcmL dns
  let hn := monicP (CPolynomial.gcdU c (CPolynomial.derivative c))
  let k := Finset.univ.sup ks
  let hs : Poly K := CPolynomial.X ^ k
  let μ := muX fun i => (g i).1
  ⟨hn, -(Poly.polyDM η hn + CPolynomial.C ((k : K) * η₀) * hn),
    fun i => ⟨hn ^ 2 * hs * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩, hn * hs,
    (hn.natDegree + k + max 0 (-μ)).toNat⟩

/-- **`Dv = Σ cᵢ·gᵢ` at an exp level** (LimitedIntegrateReduce, then the core). -/
def paramExpLI (η₀ : K) (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m × List Q) :=
  coreG .exp η₀ below 0 g (liReduceExp η₀ g)

/-- `IntLimAns` from a LimitedIntegrate answer (`α = s·η₀ + Dz`, `s ∈ ℤ`): `c` is unique since `t` is
a monomial, so a non-integer `c` is a "no" (as `intLimOf`). A "no" carries the answer's cited
questions (it is conditional on them). `none` on failure. -/
def intLimFrom (li : K → K → Option (LIAnswer K × List Q)) (α η₀ : K) :
    Option (IntLimAns K × List Q) :=
  match li α η₀ with
  | some (.sol z c, qs) =>
    match ToRat.toRat? c with
    | some q => if q.den = 1 then some (.yes q.num z, []) else some (.no, qs)
    | none => some (.no, qs)
  | some (.no, qs) => some (.no, qs)
  | some (.fail, _) => none
  | none => none

/-- **The parametric RDE at a primitive level** `k(t)`, `Dt = η₀`, for weakly normalized `f`:
ParamRdeNormalDenominator (p.219; every irreducible is normal), LinearConstraints (p.223),
ParamRdeBoundDegreePrim (p.227, with the level below's limited integration `li` and P9b `ld`),
then the core. -/
def paramPrimX0 (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m × List Q) :=
  let tp : Poly K := CPolynomial.C η₀
  let fr := f.1
  let dn := fr.den
  let en := lcmL fun i => (g i).1.den
  let p := CPolynomial.gcdU dn en
  let h := monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
    (CPolynomial.gcdU p (CPolynomial.derivative p)))
  if h = 0 then none else
  let a := dn * h
  let b := h * fr.num - dn * Poly.polyDM tp h
  let G : Fin m → RatFn K := fun i => ⟨dn * h ^ 2 * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩
  let d := lcmL fun i => (G i).den
  let qp : Fin m → Poly K := fun i => CPolynomial.divR ((G i).num * CPolynomial.divR d (G i).den) d
  -- the bound's questions (p.227), as `rdeLog`; a conditional "no" keeps the "no" bound and its
  -- questions
  let r₁ := -b.leadingCoeff / a.leadingCoeff
  let o1 : Option (IntLimAns K × List Q) :=
    if b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 then intLimFrom li r₁ η₀ else some (.no, [])
  let oL : Option (LogDerivAns K × List Q) :=
    if b ≠ 0 ∧ b.natDegree = a.natDegree then ld r₁ else some (.no, [])
  match o1, oL with
  | some (ans1, q1), some (ansL, qL) =>
    let o2 : Option (IntLimAns K × List Q) := match ansL with
      | .yes z =>
        if ¬ (z ≠ 0 ∧ r₁ = z′ / z) then none else
        let lcq := (a * Poly.polyDM tp (CPolynomial.C z) + b * CPolynomial.C z).leadingCoeff
        intLimFrom li (-lcq / (z * a.leadingCoeff)) η₀
      | .no => some (.no, [])
    match o2 with
    | some (ans2, q2) =>
      let nB := boundPrimX a b (maxDeg qp) ans1 ansL ans2
      (coreG .prim η₀ below f g ⟨a, b, G, h, nB.toNat⟩).map fun r => (r.1, q1 ++ qL ++ q2 ++ r.2)
    | none => none
  | _, _ => none

/-- **`paramPrimX0` after weak normalization** (Thm 6.1.1; every irreducible is normal). -/
def paramPrimX [FastResultant K] (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m × List Q) :=
  let tp : Poly K := CPolynomial.C η₀
  let q := (weakNormWitG tp (splitWit tp) f).1
  viaWeak tp q (fun f' _ g' => paramPrimX0 η₀ li ld below f' g') f g

/-- **`paramPrimX` with the constant operations** (ADR 0051 S2b-E1, approved 2026-12-01): the weak
normalizer's `r₀` read into `K₀[z]` and its positive integer roots listed by `ops` (B-D10 as
amended), so the normalization is complete over `K₀`; written beside today's body. At `ℚ` with
`ExpOps.ofQ` it is `paramPrimX` (`paramPrimXK_ofQ`). -/
def paramPrimXK {K₀ : Type} [Field K₀] [DecidableEq K₀] [FastResultant K]
    (ops : Risch.S2b.ExpOps K₀ K) (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m × List Q) :=
  let tp : Poly K := CPolynomial.C η₀
  let q := (Risch.S2b.weakNormWitGK ops tp (splitWit tp) f).1
  viaWeak tp q (fun f' _ g' => paramPrimX0 η₀ li ld below f' g') f g

end ExpLevel

/-! ## LimitedIntegrate at an exp level, and a log level over it -/

section Run

variable {n : ℕ}

/-- `liFromParam` over any field, its rational reader `rd` a parameter. -/
def liFromParamK {K : Type} [Field K] [DecidableEq K] [CharZero K] (rd : K → Option ℚ) {Q : Type}
    (ans : Option (ParamRdeAns K 2 × List Q)) : Option (LIAnswer K × List Q) :=
  match ans with
  | none => none
  | some (ans, qs) =>
    match Risch.Linear.solveSel (Rat.castHom K) rd ans.s (1 + ans.r)
        (Risch.Linear.Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
    | .inl x =>
      let xv := Risch.Linear.Arr.toVec (1 + ans.r) x
      some (.sol (∑ j : Fin ans.r, xv (Fin.natAdd 1 j) * ans.f j) (xv (Fin.castAdd ans.r 0)), [])
    | .inr _ => some (.no, qs)

/-- LimitedIntegrate from a parametric answer for `Dv = c₀·f − c₁·w` (Cor. 7.2.1, p.247), with
`c₀ = 1` solved over the constants (as `limitedIntegrateX`). A solution is definite; a "no" is
conditional on the answer's questions. -/
def liFromParam {n : ℕ} {Q : Type} (ans : Option (ParamRdeAns (Lvl n) 2 × List Q)) :
    Option (LIAnswer (Lvl n) × List Q) :=
  liFromParamK ToRat.toRat? ans


/-- The `t`-adic order of `num/tᵏ` (`none` for `0`). -/
def ordNum {K : Type} [Field K] [DecidableEq K] (num : Poly K) (k : ℕ) : Option ℤ :=
  if num = 0 then none else some ((ordX num : ℤ) - k)

section GenericK

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)] {n : ℕ}

/-- The level-below answers on `T'` as the core's `below`. -/
abbrev BelowP {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (T' : TowerK K₀ n) : Type :=
  LvlK K₀ n → (M : ℕ) → (Fin M → LvlK K₀ n) → Option (ParamRdeAns (LvlK K₀ n) M × List (PLDQ T'))

/-- The base level's `below` (it asks nothing). -/
def belowBaseK (ops0 : Risch.S2b.ExpOps K₀ K₀) : BelowP (TowerK.base : TowerK K₀ 0) :=
  fun f _ g => (baseParamWK ops0 f g).map fun a => (a, [])

/-- **ParamRdeNormalDenominator's data at an exp level** (p.219), computed from `f` and `g` by
`expNDK` (review M-2: the front end's sub-problems are named, so S5 can pin the cited questions). -/
structure ExpNDK (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] (n m : ℕ) where
  /-- `ord_t` of `den f`. -/
  kf : ℕ
  /-- The normal part `dₙ` of `den f`. -/
  dn : Poly (LvlK K₀ n)
  /-- The normal denominator `h`. -/
  h : Poly (LvlK K₀ n)
  /-- `a = dₙ·h`. -/
  a : Poly (LvlK K₀ n)
  /-- `b = bnum / tᵏ`, with `bnum = h·num f − tᵏ·dₙ·Dh`. -/
  bnum : Poly (LvlK K₀ n)
  /-- `G = dₙh²·g`. -/
  G : Fin m → RatFn (LvlK K₀ n)

/-- **`ExpNDK K₀` from `f`, `g`** (p.219); `none` iff `h = 0`. -/
def expNDK (T' : TowerK K₀ n) (b0 : LvlK K₀ n) {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) :
    Option (ExpNDK K₀ n m) :=
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  let η : Poly (LvlK K₀ n) := CPolynomial.C (T'.D b0) * CPolynomial.X
  let fr := (ofLK f).1
  let gr : Fin m → RatFn (LvlK K₀ n) := fun i => (ofLK (g i)).1
  let kf := ordX fr.den
  let dn := CPolynomial.divR fr.den (CPolynomial.X ^ kf)
  let e := lcmL fun i => (gr i).den
  let en := CPolynomial.divR e (CPolynomial.X ^ ordX e)
  let p := CPolynomial.gcdU dn en
  let h := monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
    (CPolynomial.gcdU p (CPolynomial.derivative p)))
  if h = 0 then none else
  some ⟨kf, dn, h, dn * h, h * fr.num - CPolynomial.X ^ kf * dn * Poly.polyDM η h,
    fun i => ⟨dn * h ^ 2 * (gr i).num, (gr i).den, (gr i).den_ne_zero⟩⟩

/-- `ord_t b` (`none` for `b = 0`). -/
def ExpNDK.nb {n m : ℕ} (F : ExpNDK K₀ n m) : Option ℤ := ordNum F.bnum F.kf

/-- ParamRdeSpecialDenomExp's "no" bound `n₀` (p.221). -/
def ExpNDK.n0 {n m : ℕ} (F : ExpNDK K₀ n m) : ℤ :=
  let ncs := (List.finRange m).filterMap fun i => ordNum (F.G i).num (ordX (F.G i).den)
  match ncs.min? with
  | none => 0
  | some nc => min 0 (nc - min 0 (F.nb.getD 0))

/-- **The p.221 question's `α`** (`α = −b(0)/a(0)`, asked when `ord_t b = 0`), computed from
`f`, `g` through `expNDK`. -/
def ExpNDK.alphaSD {n m : ℕ} (F : ExpNDK K₀ n m) : Option (LvlK K₀ n) :=
  if F.nb = some 0 then some (-(F.bnum.coeff F.kf / F.a.coeff 0)) else none

/-- **ParamRdeSpecialDenomExp's oracle step** (p.221): the bound `n_s` and its question. -/
def sdStageK (orc : ElemOracleFamK K₀) (T' : TowerK K₀ n) (b0 : LvlK K₀ n) {m : ℕ} (F : ExpNDK K₀ n m) :
    Option (ℤ × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  match F.alphaSD with
  | some α =>
    match orc T' (T'.D b0) α with
    | .yes s z => if yesOkX (T'.D b0) α (.yes s z) then some (min F.n0 s, []) else none
    | .no => some (F.n0, [])
    | .undecided => some (F.n0, [askAtK T' b0 α .pSpecialDenom F.n0])
  | none => some (F.n0, [])

/-- **ParamRdeBoundDegreeExp's data** (p.229, with LinearConstraints p.223 on the polynomial
parts), computed from `ExpNDK K₀` and `n_s`. -/
structure ExpBDK (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] (n m : ℕ) where
  A : Poly (LvlK K₀ n)
  B : Poly (LvlK K₀ n)
  Gs : Fin m → RatFn (LvlK K₀ n)
  H : Poly (LvlK K₀ n)
  /-- The "no" bound `max(0, deg q − max(deg B, deg A))`. -/
  nD0 : ℤ

/-- **`ExpBDK K₀` from `ExpNDK K₀` and `n_s`.** -/
def expBDK (T' : TowerK K₀ n) (b0 : LvlK K₀ n) {m : ℕ} (F : ExpNDK K₀ n m) (nS : ℤ) : ExpBDK K₀ n m :=
  let N : ℕ := (max 0 (-(F.nb.getD 0))).toNat
  let A := F.a * CPolynomial.X ^ N
  let B := mulXz F.bnum ((N : ℤ) - F.kf) +
    CPolynomial.C ((nS : LvlK K₀ n) * T'.D b0) * F.a * CPolynomial.X ^ N
  let Gs : Fin m → RatFn (LvlK K₀ n) := fun i =>
    ⟨(F.G i).num * CPolynomial.X ^ ((N : ℤ) - nS).toNat, (F.G i).den, (F.G i).den_ne_zero⟩
  let d := lcmL fun i => (Gs i).den
  let qp : Fin m → Poly (LvlK K₀ n) := fun i =>
    CPolynomial.divR ((Gs i).num * CPolynomial.divR d (Gs i).den) d
  ⟨A, B, Gs, F.h * CPolynomial.X ^ (-nS).toNat,
    max 0 ((maxDeg qp : ℤ) - max (degZ B) (A.natDegree : ℤ))⟩

/-- **The p.229 question's `α`** (`α = −lc B/lc A`, asked when `deg B = deg A`). -/
def ExpBDK.alphaDB {n m : ℕ} (E : ExpBDK K₀ n m) : Option (LvlK K₀ n) :=
  if E.B ≠ 0 ∧ (E.A.natDegree : ℤ) = degZ E.B then some (-(E.B.leadingCoeff / E.A.leadingCoeff))
  else none

/-- **ParamRdeBoundDegreeExp's oracle step** (p.229): the bound `N` and its question. -/
def bdStageK (orc : ElemOracleFamK K₀) (T' : TowerK K₀ n) (b0 : LvlK K₀ n) {m : ℕ} (E : ExpBDK K₀ n m) :
    Option (ℤ × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  match E.alphaDB with
  | some α =>
    match orc T' (T'.D b0) α with
    | .yes s z => if yesOkX (T'.D b0) α (.yes s z) then some (max E.nD0 s, []) else none
    | .no => some (E.nD0, [])
    | .undecided => some (E.nD0, [askAtK T' b0 α .pDegreeBound E.nD0])
  | none => some (E.nD0, [])

/-- **The parametric RDE at an exp level, with its questions** (the front end of the draft's
`paramExp`): ParamRdeNormalDenominator (`expNDK`, p.219), ParamRdeSpecialDenomExp (`sdStageK`,
p.221; question at `.pSpecialDenom`), ParamRdeBoundDegreeExp (`expBDK`, `bdStageK`, p.229; question
at `.pDegreeBound`), then the core. Every question is `askAtK T' b0 α s B` with the stage's own
computed `α` (`ExpNDK.alphaSD`, `ExpBDK.alphaDB`) and "no" bound `B`, asked only when the oracle
answers `undecided` (rule 9c, P11.15). `f` must be weakly normalized (Thm 7.1.1): `paramExpXK`. -/
def paramExpX0K (orc : ElemOracleFamK K₀) (T' : TowerK K₀ n) (b0 : LvlK K₀ n) (below : BelowP T')
    {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) :
    Option (ParamRdeAns (Frac (LvlK K₀ n)) m × List (PLDQ (T'.snoc (.exp b0)))) :=
  match expNDK T' b0 f g with
  | none => none
  | some F =>
  match sdStageK orc T' b0 F with
  | none => none
  | some (nS, qs₁) =>
  let E := expBDK T' b0 F nS
  match bdStageK orc T' b0 E with
  | none => none
  | some (nD, qs₂) =>
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  (coreG .exp (T'.D b0) below (ofLK f) (fun i => ofLK (g i)) ⟨E.A, E.B, E.Gs, E.H, nD.toNat⟩).map
    fun r => (r.1, qs₁ ++ qs₂ ++ r.2.map (PLDQ.liftK (.exp b0)))

/-- **`paramExpX0K` after weak normalization** at the exp level (Thm 6.1.1; `weakNormWit`). -/
def paramExpXK (orc : ElemOracleFamK K₀) (ops : Risch.S2b.ExpOps K₀ (LvlK K₀ n)) (T' : TowerK K₀ n)
    (b0 : LvlK K₀ n) (below : BelowP T')
    {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) :
    Option (ParamRdeAns (Frac (LvlK K₀ n)) m × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let q := (Risch.S2b.weakNormWitK ops η₀ (ofLK f)).1
  viaWeak (CPolynomial.C η₀ * CPolynomial.X) q
    (fun f' _ g' => paramExpX0K orc T' b0 below (toLK f') (fun i => toLK (g' i))) (ofLK f) (fun i => ofLK (g i))

set_option maxHeartbeats 4000000 in
/-- **P9b, 3-valued, at every level** (decision 5): `α = Dz/z`. `stripG` removes the normal part
(residues); the remainder must lie one level down. At a log level it is P9b one level down. At an
exp level it is the element form `α₀ = s·η₀ + Dw/w` one level down (the oracle), and an
`undecided` cites `askAtK T' b0 α₀ .logDeriv 0`, a conditional "no". A `yes` is checked. `none` on a
failed check or failure. -/
def logDeriv3K (orc : ElemOracleFamK K₀) : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n →
    Option (LogDerivAns (LvlK K₀ n) × List (PLDQ T))
  | 0, .base => fun α => (logDerivOK TowerK.base α).map fun a => (a, [])
  | _, .snoc T' (.log u hu) => fun α =>
    match stripLK T' (CPolynomial.C (T'.D u / u)) α with
    | some (some (z₁, r)) =>
      if r.natDegree ≠ 0 then some (.no, []) else
      match logDeriv3K orc T' (r.coeff 0) with
      | some (.yes z₀, _) =>
        let z : LvlK K₀ (_ + 1) := toLK (Frac.C z₀ * z₁)
        if z ≠ 0 ∧ α = (T'.snoc (.log u hu)).D z / z then some (.yes z, []) else none
      | some (.no, qs) => some (.no, qs.map (PLDQ.liftK (.log u hu)))
      | none => none
    | some none => some (.no, [])
    | none => none
  | _, .snoc T' (.exp b0) => fun α =>
    match stripLK T' (CPolynomial.C (T'.D b0) * CPolynomial.X) α with
    | some (some (z₁, r)) =>
      if r.natDegree ≠ 0 then some (.no, []) else
      let α₀ := r.coeff 0
      match orc T' (T'.D b0) α₀ with
      | .yes s w =>
        let z : LvlK K₀ (_ + 1) := toLK (Frac.C w * Frac.X ^ s * z₁)
        if z ≠ 0 ∧ α = (T'.snoc (.exp b0)).D z / z then some (.yes z, []) else none
      | .no => some (.no, [])
      | .undecided => some (.no, [askAtK T' b0 α₀ .logDeriv 0])
    | some none => some (.no, [])
    | none => none

/-- **The `.logDeriv` question's `α₀` at an exp level** (review M-2): the degree-0 remainder of
`α` after `stripLK` removes its normal part, computed from `α`. `logDeriv3K` cites
`askAtK T' b0 α₀ .logDeriv 0` with exactly this `α₀`. -/
def ldAlpha0K (T' : TowerK K₀ n) (b0 : LvlK K₀ n) (α : LvlK K₀ (n + 1)) : Option (LvlK K₀ n) :=
  match stripLK T' (CPolynomial.C (T'.D b0) * CPolynomial.X) α with
  | some (some (_, r)) => if r.natDegree ≠ 0 then none else some (r.coeff 0)
  | _ => none

/-- The per-level drivers: the parametric RDE, LimitedIntegrate and P9b, each 3-valued. -/
structure Drv {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (T : TowerK K₀ n) where
  param : BelowP T
  li : LvlK K₀ n → LvlK K₀ n → Option (LIAnswer (LvlK K₀ n) × List (PLDQ T))

set_option maxHeartbeats 4000000 in
/-- **The drivers on every tower**, by recursion. On log towers LimitedIntegrate is P10's
(`limitedIntegrateX`, decision 2); at an exp level it is LimitedIntegrateReduce (M-2). -/
def drvsK (ops0 : Risch.S2b.ExpOps K₀ K₀) (ops : ∀ n, Risch.S2b.ExpOps K₀ (LvlK K₀ n))
    (isLog : ∀ {n : ℕ}, TowerK K₀ n → Bool)
    (liLog : ∀ {n : ℕ} (T : TowerK K₀ n), LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n))
    (orc : ElemOracleFamK K₀) : {n : ℕ} → (T : TowerK K₀ n) → Drv T
  | 0, .base => ⟨belowBaseK ops0, fun f w => some (liLog TowerK.base f w, [])⟩
  | _, .snoc T' (.log u hu) =>
    let D' := drvsK ops0 ops isLog liLog orc T'
    let param : BelowP (T'.snoc (.log u hu)) := fun f _ g =>
      letI : Differential (LvlK K₀ _) := ⟨T'.D⟩
      (paramPrimXK (ops _) (T'.D u / u) D'.li (logDeriv3K orc T') D'.param (ofLK f)
        (fun i => ofLK (g i))).map
        fun r => (r.1, r.2.map (PLDQ.liftK (.log u hu)))
    ⟨param, fun f w =>
      if isLog T' then some (liLog (T'.snoc (.log u hu)) f w, [])
      else liFromParamK ToRat.toRat? (param 0 2 ![f, -w])⟩
  | _, .snoc T' (.exp b0) =>
    let D' := drvsK ops0 ops isLog liLog orc T'
    ⟨fun f _ g => paramExpXK orc (ops _) T' b0 D'.param f g, fun f w =>
      letI : Differential (LvlK K₀ _) := ⟨T'.D⟩
      liFromParamK ToRat.toRat? ((paramExpLI (T'.D b0) D'.param (m := 2) ![ofLK f, -ofLK w]).map fun r =>
        (r.1, r.2.map (PLDQ.liftK (.exp b0))))⟩

/-- **LimitedIntegrate at an exp level** `T'.snoc (.exp b0)`: `f = Dv + c·w` through
`paramExpLI ![f, −w]`, then the constant solve (as `limitedIntegrateX`). A cited question makes
the answer `fail` for now (decision 7's 3-valued IPP comes with the generalization). -/
def limIntExpXK (T' : TowerK K₀ n) (b0 : LvlK K₀ n) (below : BelowP T') (f w : LvlK K₀ (n + 1)) :
    LIAnswer (LvlK K₀ (n + 1)) :=
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  match paramExpLI (T'.D b0) below (m := 2) ![ofLK f, -ofLK w] with
  | none => .fail
  | some (ans, qs) =>
    if qs ≠ [] then .fail else
    match Risch.Linear.solveSel (Rat.castHom (Frac (LvlK K₀ n))) ToRat.toRat? ans.s (1 + ans.r)
        (Risch.Linear.Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
    | .inl x =>
      let xv := Risch.Linear.Arr.toVec (1 + ans.r) x
      .sol (toLK (∑ j : Fin ans.r, xv (Fin.natAdd 1 j) * ans.f j)) (toLK (xv (Fin.castAdd ans.r 0)))
    | .inr _ => .no


end GenericK

/-- The base level's `below` (it asks nothing). -/
def belowBase : BelowP Tower.base := fun f _ g => (baseParamW f g).map fun a => (a, [])

/-- **ParamRdeNormalDenominator's data at an exp level** (p.219), computed from `f` and `g` by
`expND` (review M-2: the front end's sub-problems are named, so S5 can pin the cited questions). -/
abbrev ExpND (n m : ℕ) := ExpNDK ℚ n m

/-- **`ExpND` from `f`, `g`** (p.219); `none` iff `h = 0`. -/
def expND (T' : Tower n) (b0 : Lvl n) {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Option (ExpND n m) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η : Poly (Lvl n) := CPolynomial.C (T'.D b0) * CPolynomial.X
  let fr := (ofL f).1
  let gr : Fin m → RatFn (Lvl n) := fun i => (ofL (g i)).1
  let kf := ordX fr.den
  let dn := CPolynomial.divR fr.den (CPolynomial.X ^ kf)
  let e := lcmL fun i => (gr i).den
  let en := CPolynomial.divR e (CPolynomial.X ^ ordX e)
  let p := CPolynomial.gcdU dn en
  let h := monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
    (CPolynomial.gcdU p (CPolynomial.derivative p)))
  if h = 0 then none else
  some ⟨kf, dn, h, dn * h, h * fr.num - CPolynomial.X ^ kf * dn * Poly.polyDM η h,
    fun i => ⟨dn * h ^ 2 * (gr i).num, (gr i).den, (gr i).den_ne_zero⟩⟩

/-- `ord_t b` (`none` for `b = 0`). -/
def ExpND.nb {n m : ℕ} (F : ExpND n m) : Option ℤ := ordNum F.bnum F.kf

/-- ParamRdeSpecialDenomExp's "no" bound `n₀` (p.221). -/
def ExpND.n0 {n m : ℕ} (F : ExpND n m) : ℤ :=
  let ncs := (List.finRange m).filterMap fun i => ordNum (F.G i).num (ordX (F.G i).den)
  match ncs.min? with
  | none => 0
  | some nc => min 0 (nc - min 0 (F.nb.getD 0))

/-- **The p.221 question's `α`** (`α = −b(0)/a(0)`, asked when `ord_t b = 0`), computed from
`f`, `g` through `expND`. -/
def ExpND.alphaSD {n m : ℕ} (F : ExpND n m) : Option (Lvl n) :=
  if F.nb = some 0 then some (-(F.bnum.coeff F.kf / F.a.coeff 0)) else none

/-- **ParamRdeSpecialDenomExp's oracle step** (p.221): the bound `n_s` and its question. -/
def sdStage (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n) {m : ℕ} (F : ExpND n m) :
    Option (ℤ × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match F.alphaSD with
  | some α =>
    match orc T' (T'.D b0) α with
    | .yes s z => if yesOkX (T'.D b0) α (.yes s z) then some (min F.n0 s, []) else none
    | .no => some (F.n0, [])
    | .undecided => some (F.n0, [askAt T' b0 α .pSpecialDenom F.n0])
  | none => some (F.n0, [])

/-- **ParamRdeBoundDegreeExp's data** (p.229, with LinearConstraints p.223 on the polynomial
parts), computed from `ExpND` and `n_s`. -/
abbrev ExpBD (n m : ℕ) := ExpBDK ℚ n m

/-- **`ExpBD` from `ExpND` and `n_s`.** -/
def expBD (T' : Tower n) (b0 : Lvl n) {m : ℕ} (F : ExpND n m) (nS : ℤ) : ExpBD n m :=
  let N : ℕ := (max 0 (-(F.nb.getD 0))).toNat
  let A := F.a * CPolynomial.X ^ N
  let B := mulXz F.bnum ((N : ℤ) - F.kf) +
    CPolynomial.C ((nS : Lvl n) * T'.D b0) * F.a * CPolynomial.X ^ N
  let Gs : Fin m → RatFn (Lvl n) := fun i =>
    ⟨(F.G i).num * CPolynomial.X ^ ((N : ℤ) - nS).toNat, (F.G i).den, (F.G i).den_ne_zero⟩
  let d := lcmL fun i => (Gs i).den
  let qp : Fin m → Poly (Lvl n) := fun i =>
    CPolynomial.divR ((Gs i).num * CPolynomial.divR d (Gs i).den) d
  ⟨A, B, Gs, F.h * CPolynomial.X ^ (-nS).toNat,
    max 0 ((maxDeg qp : ℤ) - max (degZ B) (A.natDegree : ℤ))⟩

/-- **The p.229 question's `α`** (`α = −lc B/lc A`, asked when `deg B = deg A`). -/
def ExpBD.alphaDB {n m : ℕ} (E : ExpBD n m) : Option (Lvl n) :=
  if E.B ≠ 0 ∧ (E.A.natDegree : ℤ) = degZ E.B then some (-(E.B.leadingCoeff / E.A.leadingCoeff))
  else none

/-- **ParamRdeBoundDegreeExp's oracle step** (p.229): the bound `N` and its question. -/
def bdStage (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n) {m : ℕ} (E : ExpBD n m) :
    Option (ℤ × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match E.alphaDB with
  | some α =>
    match orc T' (T'.D b0) α with
    | .yes s z => if yesOkX (T'.D b0) α (.yes s z) then some (max E.nD0 s, []) else none
    | .no => some (E.nD0, [])
    | .undecided => some (E.nD0, [askAt T' b0 α .pDegreeBound E.nD0])
  | none => some (E.nD0, [])

/-- **The parametric RDE at an exp level, with its questions** (the front end of the draft's
`paramExp`): ParamRdeNormalDenominator (`expND`, p.219), ParamRdeSpecialDenomExp (`sdStage`,
p.221; question at `.pSpecialDenom`), ParamRdeBoundDegreeExp (`expBD`, `bdStage`, p.229; question
at `.pDegreeBound`), then the core. Every question is `askAt T' b0 α s B` with the stage's own
computed `α` (`ExpND.alphaSD`, `ExpBD.alphaDB`) and "no" bound `B`, asked only when the oracle
answers `undecided` (rule 9c, P11.15). `f` must be weakly normalized (Thm 7.1.1): `paramExpX`. -/
def paramExpX0 (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Option (ParamRdeAns (Frac (Lvl n)) m × List (PLDQ (T'.snoc (.exp b0)))) :=
  match expND T' b0 f g with
  | none => none
  | some F =>
  match sdStage orc T' b0 F with
  | none => none
  | some (nS, qs₁) =>
  let E := expBD T' b0 F nS
  match bdStage orc T' b0 E with
  | none => none
  | some (nD, qs₂) =>
  letI : Differential (Lvl n) := ⟨T'.D⟩
  (coreG .exp (T'.D b0) below (ofL f) (fun i => ofL (g i)) ⟨E.A, E.B, E.Gs, E.H, nD.toNat⟩).map
    fun r => (r.1, qs₁ ++ qs₂ ++ r.2.map (PLDQ.lift (.exp b0)))

/-- **`paramExpX0` after weak normalization** at the exp level (Thm 6.1.1; `weakNormWit`). -/
def paramExpX (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Option (ParamRdeAns (Frac (Lvl n)) m × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let q := (weakNormWit η₀ (ofL f)).1
  viaWeak (CPolynomial.C η₀ * CPolynomial.X) q
    (fun f' _ g' => paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i))) (ofL f) (fun i => ofL (g i))

set_option maxHeartbeats 4000000 in
/-- **P9b, 3-valued, at every level** (decision 5): `α = Dz/z`. `stripG` removes the normal part
(residues); the remainder must lie one level down. At a log level it is P9b one level down. At an
exp level it is the element form `α₀ = s·η₀ + Dw/w` one level down (the oracle), and an
`undecided` cites `askAt T' b0 α₀ .logDeriv 0`, a conditional "no". A `yes` is checked. `none` on a
failed check or failure. -/
def logDeriv3 (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n →
    Option (LogDerivAns (Lvl n) × List (PLDQ T))
  | 0, .base => fun α => (logDerivO Tower.base α).map fun a => (a, [])
  | _, .snoc T' (.log u hu) => fun α =>
    match stripL T' (CPolynomial.C (T'.D u / u)) α with
    | some (some (z₁, r)) =>
      if r.natDegree ≠ 0 then some (.no, []) else
      match logDeriv3 orc T' (r.coeff 0) with
      | some (.yes z₀, _) =>
        let z : Lvl (_ + 1) := toL (Frac.C z₀ * z₁)
        if z ≠ 0 ∧ α = (T'.snoc (.log u hu)).D z / z then some (.yes z, []) else none
      | some (.no, qs) => some (.no, qs.map (PLDQ.lift (.log u hu)))
      | none => none
    | some none => some (.no, [])
    | none => none
  | _, .snoc T' (.exp b0) => fun α =>
    match stripL T' (CPolynomial.C (T'.D b0) * CPolynomial.X) α with
    | some (some (z₁, r)) =>
      if r.natDegree ≠ 0 then some (.no, []) else
      let α₀ := r.coeff 0
      match orc T' (T'.D b0) α₀ with
      | .yes s w =>
        let z : Lvl (_ + 1) := toL (Frac.C w * Frac.X ^ s * z₁)
        if z ≠ 0 ∧ α = (T'.snoc (.exp b0)).D z / z then some (.yes z, []) else none
      | .no => some (.no, [])
      | .undecided => some (.no, [askAt T' b0 α₀ .logDeriv 0])
    | some none => some (.no, [])
    | none => none

/-- **The `.logDeriv` question's `α₀` at an exp level** (review M-2): the degree-0 remainder of
`α` after `stripL` removes its normal part, computed from `α`. `logDeriv3` cites
`askAt T' b0 α₀ .logDeriv 0` with exactly this `α₀`. -/
def ldAlpha0 (T' : Tower n) (b0 : Lvl n) (α : Lvl (n + 1)) : Option (Lvl n) :=
  match stripL T' (CPolynomial.C (T'.D b0) * CPolynomial.X) α with
  | some (some (_, r)) => if r.natDegree ≠ 0 then none else some (r.coeff 0)
  | _ => none


set_option maxHeartbeats 4000000 in
/-- **The drivers on every tower**, by recursion. On log towers LimitedIntegrate is P10's
(`limitedIntegrateX`, decision 2); at an exp level it is LimitedIntegrateReduce (M-2). -/
def drvs (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Drv T
  | 0, .base => ⟨belowBase, fun f w => some (limitedIntegrateX Tower.base f w, [])⟩
  | _, .snoc T' (.log u hu) =>
    let D' := drvs orc T'
    let param : BelowP (T'.snoc (.log u hu)) := fun f _ g =>
      letI : Differential (Lvl _) := ⟨T'.D⟩
      (paramPrimX (T'.D u / u) D'.li (logDeriv3 orc T') D'.param (ofL f) (fun i => ofL (g i))).map
        fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))
    ⟨param, fun f w =>
      if T'.isLogB then some (limitedIntegrateX (T'.snoc (.log u hu)) f w, [])
      else liFromParam (param 0 2 ![f, -w])⟩
  | _, .snoc T' (.exp b0) =>
    let D' := drvs orc T'
    ⟨fun f _ g => paramExpX orc T' b0 D'.param f g, fun f w =>
      letI : Differential (Lvl _) := ⟨T'.D⟩
      liFromParam ((paramExpLI (T'.D b0) D'.param (m := 2) ![ofL f, -ofL w]).map fun r =>
        (r.1, r.2.map (PLDQ.lift (.exp b0))))⟩

/-- **LimitedIntegrate at an exp level** `T'.snoc (.exp b0)`: `f = Dv + c·w` through
`paramExpLI ![f, −w]`, then the constant solve (as `limitedIntegrateX`). A cited question makes
the answer `fail` for now (decision 7's 3-valued IPP comes with the generalization). -/
def limIntExpX (T' : Tower n) (b0 : Lvl n) (below : BelowP T') (f w : Lvl (n + 1)) :
    LIAnswer (Lvl (n + 1)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match paramExpLI (T'.D b0) below (m := 2) ![ofL f, -ofL w] with
  | none => .fail
  | some (ans, qs) =>
    if qs ≠ [] then .fail else
    match Risch.Linear.solveSel (Rat.castHom (Frac (Lvl n))) ToRat.toRat? ans.s (1 + ans.r)
        (Risch.Linear.Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
    | .inl x =>
      let xv := Risch.Linear.Arr.toVec (1 + ans.r) x
      .sol (toL (∑ j : Fin ans.r, xv (Fin.natAdd 1 j) * ans.f j)) (toL (xv (Fin.castAdd ans.r 0)))
    | .inr _ => .no

set_option maxHeartbeats 4000000 in
/-- **A log level over a level with an exp step below** (`Dt = Du/u`): P10's stages, IPP with
`LI`, and `down` (P11a's run one level down) on the degree-0 remainder. -/
def stepLogExpX (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (LI : Lvl n → Lvl n → LIAnswer (Lvl n)) (down : Lvl n → RunResU T') (f : Lvl (n + 1)) :
    RunResU (T'.snoc (.log u hu)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D u / u
  match logStage η₀ (ofL f) with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots p =>
    match ippLoop η₀ (fun lc => LI lc η₀) (p.natDegree + 1) p 0 with
    | .no => .no
    | .err => .internalError
    | .done a₀ acc =>
      match down a₀ with
      | .int v' logs' roots' =>
        .int (toL (v₀ + acc + Frac.C v')) (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumG.map Frac.C))
      | .no => .no
      | .undecided qs => .undecided (qs.map (PLDQ.lift (.log u hu)))
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

end Run

/-! ## The run on every tower -/

section RunAll

variable {n : ℕ}

/-- **IPP, 3-valued** (decision 7): as `ippLoop`, with a conditional "no" giving its questions. -/
inductive Ipp3 (K : Type) [Field K] [DecidableEq K] (Q : Type) where
  | done (a₀ : K) (acc : Frac K)
  | no
  | undecided (qs : List Q)
  | err

def ippLoop3 {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] {Q : Type}
    (η₀ : K) (LI : K → Option (LIAnswer K × List Q)) : ℕ → Poly K → Frac K → Ipp3 K Q
  | 0, _, _ => .err
  | fuel + 1, p, acc =>
    if p.natDegree = 0 then .done (p.coeff 0) acc else
    match LI p.leadingCoeff with
    | some (.sol b c, _) =>
      if ippCheckX η₀ p b c then
        ippLoop3 η₀ LI fuel (ippNextX η₀ p b c) (acc + Frac.mk (RatFn.ofPoly (ippQ0 p b c)))
      else .err
    | some (.no, []) => .no
    | some (.no, qs) => .undecided qs
    | some (.fail, _) => .err
    | none => .err

set_option maxHeartbeats 4000000 in
/-- **A log level over a level that is not a log tower**: P10's stages, the 3-valued IPP with the
level below's LimitedIntegrate, and `down`. -/
def stepLogW (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T'))) (down : Lvl n → RunResU T')
    (f : Lvl (n + 1)) : RunResU (T'.snoc (.log u hu)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D u / u
  let lift := fun (qs : List (PLDQ T')) => qs.map (PLDQ.lift (.log u hu))
  match logStage η₀ (ofL f) with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots p =>
    match ippLoop3 η₀ (fun lc => LI lc η₀) (p.natDegree + 1) p 0 with
    | .no => .no
    | .err => .internalError
    | .undecided qs => .undecided (lift qs)
    | .done a₀ acc =>
      match down a₀ with
      | .int v' logs' roots' =>
        .int (toL (v₀ + acc + Frac.C v')) (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumG.map Frac.C))
      | .no => .no
      | .undecided qs => .undecided (lift qs)
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

/-- `rdeFromParam` over any field, its rational reader `rd` a parameter. -/
def rdeFromParamK {K : Type} [Field K] [DecidableEq K] [CharZero K] (rd : K → Option ℚ) {Q : Type}
    (P : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (f g : K) : RdeOutG K Q :=
  match P f 1 ![g] with
  | none => .err
  | some (ans, qs) =>
    match Risch.Linear.solveSel (Rat.castHom K) rd ans.s ans.r
        (Risch.Linear.Arr.ofMatrix fun l j => ans.A l (Fin.natAdd 1 j))
        (Array.ofFn fun l => -ans.A l 0) with
    | .inl dv =>
      let d := Risch.Linear.Arr.toVec ans.r dv
      .sol (∑ j, d j * ans.f j)
    | .inr _ => if qs = [] then .no else .undecided qs

/-- The RDE `Dy + f·y = g` from the parametric driver (`c₀ = 1`; H-3). -/
def rdeFromParam {T : Tower n} (P : BelowP T) (f g : Lvl n) : RdeOutX T :=
  rdeFromParamK ToRat.toRat? P f g

set_option maxHeartbeats 4000000 in
/-- **The exp step with a given coefficient RDE** (`stepExpUWith` with `rdeXWith orc T'` replaced
by `rde`). -/
def stepExpR {n : ℕ} (T' : Tower n) (b0 : Lvl n) (rde : Lvl n → Lvl n → RdeOutX T')
    (down : Lvl n → RunResU T') (f : Lvl (n + 1)) : RunResU (T'.snoc (.exp b0)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  match expLogStage η₀ (fun R => [R]) (ofL f) with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots s a =>
    let rs : List (ℤ × RdeOutX T') :=
      (s.sort (· ≤ ·)).map fun (i : ℤ) => (i, rde (((i : ℤ) : Lvl n) * η₀) (a i))
    let anyErr := rs.any fun r => match r.2 with | .err => true | _ => false
    let anyNo := rs.any fun r => match r.2 with | .no => true | _ => false
    let qs : List (PLDQ (T'.snoc (.exp b0))) := rs.flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []
    if anyErr then .internalError else
    match down (a 0) with
    | .internalError => .internalError
    | .notYetImplemented => .notYetImplemented
    | .no => .no
    | .undecided qd => if anyNo then .no else .undecided (qs ++ qd.map (PLDQ.lift (.exp b0)))
    | .int v' logs' roots' =>
      if anyNo then .no else
      if qs ≠ [] then .undecided qs else
      let vs : List (Frac (Lvl n)) := rs.map fun r => match r.2 with
        | .sol y => Frac.C y * Frac.X ^ r.1 | _ => 0
      .int (toL (v₀ + vs.sum + Frac.C v')) (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
        (roots ++ roots'.map (RootSumG.map Frac.C))

/-- **The run on every tower** (draft `runUWith'`): P10's `runX` on log towers, P11a's run on P11a
towers (no regression), and the new steps elsewhere. -/
def runUW (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n → RunResU T
  | 0, .base, f => ofRunResG (runX .base f)
  | _, .snoc T' (.log u hu), f =>
    if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f)
    else stepLogW T' u hu (drvs orc T').li (runUW orc T') f
  | _, .snoc T' (.exp b0), f =>
    if (T'.snoc (.exp b0)).isLogBelowExpB then runUcoreWith orc (T'.snoc (.exp b0)) f
    else stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f

end RunAll

end Risch.P11b

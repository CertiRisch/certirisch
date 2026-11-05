import Risch.Exp.Driver
import Risch.Run.LimIntX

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
* `expCore`: from LinearConstraints (p.223) on, at an exp level `k(t)`, `Dt = η₀·t`:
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

/-- **ParamPolyRischDENoCancel1 (p.234)** at an exp level (`deg b > 0 = δ(t) − 1`): the loop
`sᵢ = coeff(qᵢ, tⁿ⁺ᵈᵇ)/lc b`, `hᵢ += sᵢtⁿ`, `qᵢ −= D(sᵢtⁿ) + b·sᵢtⁿ`, for `n = N, …, 0`.
It returns the state with `P = h` (so `q = Σ cᵢ·hᵢ` through the link rows `dᵢ = cᵢ`, block
(7.18)) and the constant rows of `Σ cᵢ·qᵢ = 0` (Lemma 7.1.2). -/
def noCancel1Exp (η₀ : K) {m : ℕ} (b : Poly K) (N : ℕ) (q : Fin m → Poly K) : LStateX K m :=
  let η : Poly K := CPolynomial.C η₀ * CPolynomial.X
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

/-- **The polynomial core at an exp level** (LinearConstraints p.223, the ParSPDE loop p.231,
NoCancel1 p.234 for `deg b > 0`, the cancellation case `b ∈ k` p.241). `none` on a failed
check. -/
def expCore (η₀ : K) (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m) :
    Option (ParamRdeAns (Frac K) m × List Q) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩
  let η : Poly K := CPolynomial.C η₀ * CPolynomial.X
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
  let steps := stepsWit η (2 * a.natDegree + 2) a b q
  let fin := stepsEndX η steps a b q
  if fin.1 ≠ 1 then none else
  let nB : ℕ := ((ci.N : ℤ) - stepsDropX steps a).toNat
  let rounds : Option (LStateX K m × List Q) :=
    if 0 < fin.2.1.natDegree then some (noCancel1Exp η₀ fin.2.1 nB fin.2.2, [])
    else expRounds η₀ (fin.2.1.coeff 0) below (nB + 1) (liouInitX fin.2.2 nB)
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
  expCore η₀ below 0 g (liReduceExp η₀ g)

end ExpLevel

/-! ## LimitedIntegrate at an exp level, and a log level over it -/

section Run

variable {n : ℕ}

/-- The level-below answers on `T'` as the core's `below`. -/
abbrev BelowP (T' : Tower n) : Type :=
  Lvl n → (M : ℕ) → (Fin M → Lvl n) → Option (ParamRdeAns (Lvl n) M × List (PLDQ T'))

/-- The base level's `below` (it asks nothing). -/
def belowBase : BelowP Tower.base := fun f _ g => (baseParamW f g).map fun a => (a, [])

/-- The `t`-adic order of `num/tᵏ` (`none` for `0`). -/
def ordNum {K : Type} [Field K] [DecidableEq K] (num : Poly K) (k : ℕ) : Option ℤ :=
  if num = 0 then none else some ((ordX num : ℤ) - k)

/-- **The parametric RDE at an exp level, with its questions** (the front end of the draft's
`paramExp`): ParamRdeNormalDenominator (p.219), ParamRdeSpecialDenomExp (p.221; question at
`.pSpecialDenom`), ParamRdeBoundDegreeExp (p.229; question at `.pDegreeBound`), then the core.
Every question is `askAt T' b0 α s B` with the stage's own `α` and "no" bound `B`, asked only when
the oracle answers `undecided` (rule 9c, P11.15). `f` must be weakly normalized (Thm 7.1.1); the
weak normalization step is not yet included. -/
def paramExpX0 (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Option (ParamRdeAns (Frac (Lvl n)) m × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let η : Poly (Lvl n) := CPolynomial.C η₀ * CPolynomial.X
  let fr := (ofL f).1
  let gr : Fin m → RatFn (Lvl n) := fun i => (ofL (g i)).1
  -- ParamRdeNormalDenominator (p.219)
  let kf := ordX fr.den
  let dn := CPolynomial.divR fr.den (CPolynomial.X ^ kf)
  let e := lcmL fun i => (gr i).den
  let en := CPolynomial.divR e (CPolynomial.X ^ ordX e)
  let p := CPolynomial.gcdU dn en
  let h := monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
    (CPolynomial.gcdU p (CPolynomial.derivative p)))
  if h = 0 then none else
  let a := dn * h
  -- `b = dₙhf − dₙDh = (h·num f − tᵏ·dₙ·Dh)/tᵏ`
  let bnum := h * fr.num - CPolynomial.X ^ kf * dn * Poly.polyDM η h
  let G : Fin m → RatFn (Lvl n) := fun i => ⟨dn * h ^ 2 * (gr i).num, (gr i).den, (gr i).den_ne_zero⟩
  -- ParamRdeSpecialDenomExp (p.221)
  let nb := ordNum bnum kf
  let ncs := (List.finRange m).filterMap fun i => ordNum (G i).num (ordX (G i).den)
  let n0 : ℤ := match ncs.min? with
    | none => 0
    | some nc => min 0 (nc - min 0 (nb.getD 0))
  let sd : Option (ℤ × List (PLDQ (T'.snoc (.exp b0)))) :=
    if nb = some 0 then
      let α : Lvl n := -(bnum.coeff kf / a.coeff 0)
      match orc T' η₀ α with
      | .yes s z => if yesOkX η₀ α (.yes s z) then some (min n0 s, []) else none
      | .no => some (n0, [])
      | .undecided => some (n0, [askAt T' b0 α .pSpecialDenom n0])
    else some (n0, [])
  match sd with
  | none => none
  | some (nS, qs₁) =>
  let N : ℕ := (max 0 (-(nb.getD 0))).toNat
  let A := a * CPolynomial.X ^ N
  let B := mulXz bnum ((N : ℤ) - kf) + CPolynomial.C ((nS : Lvl n) * η₀) * a * CPolynomial.X ^ N
  let Gs : Fin m → RatFn (Lvl n) := fun i =>
    ⟨(G i).num * CPolynomial.X ^ ((N : ℤ) - nS).toNat, (G i).den, (G i).den_ne_zero⟩
  let H := h * CPolynomial.X ^ (-nS).toNat
  -- ParamRdeBoundDegreeExp (p.229), on the polynomial parts (LinearConstraints, p.223)
  let d := lcmL fun i => (Gs i).den
  let qp : Fin m → Poly (Lvl n) := fun i =>
    CPolynomial.divR ((Gs i).num * CPolynomial.divR d (Gs i).den) d
  let da : ℤ := A.natDegree
  let db : ℤ := degZ B
  let dc : ℤ := maxDeg qp
  let nD0 : ℤ := max 0 (dc - max db da)
  let bd : Option (ℤ × List (PLDQ (T'.snoc (.exp b0)))) :=
    if B ≠ 0 ∧ da = db then
      let α : Lvl n := -(B.leadingCoeff / A.leadingCoeff)
      match orc T' η₀ α with
      | .yes s z => if yesOkX η₀ α (.yes s z) then some (max nD0 s, []) else none
      | .no => some (nD0, [])
      | .undecided => some (nD0, [askAt T' b0 α .pDegreeBound nD0])
    else some (nD0, [])
  match bd with
  | none => none
  | some (nD, qs₂) =>
  (expCore η₀ below (ofL f) (fun i => ofL (g i)) ⟨A, B, Gs, H, nD.toNat⟩).map fun r =>
    (r.1, qs₁ ++ qs₂ ++ r.2.map (PLDQ.lift (.exp b0)))

/-- **`paramExpX0` after weak normalization** at the exp level (Thm 6.1.1; `weakNormWit`). -/
def paramExpX (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Option (ParamRdeAns (Frac (Lvl n)) m × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let q := (weakNormWit η₀ (ofL f)).1
  viaWeak (CPolynomial.C η₀ * CPolynomial.X) q
    (fun f' _ g' => paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i))) (ofL f) (fun i => ofL (g i))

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

end Risch.P11b

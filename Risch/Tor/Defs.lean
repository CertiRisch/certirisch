import Risch.HypK.Run
import Risch.HypK.Exists
import Risch.Hyp.Liouville
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# ADR 0020 milestone 1: definitions T1–T7 (signed off as draft v2, 2026-11-11)

ADR 0020's Appendix A, verbatim: the evaluation helpers (T1), the Weierstrass model and its
computable group law (T2), the certificate (T3), the checks (T4), the answer and the run (T5–T6),
the meaning (T7), and the bridge to Mathlib's points (`Model.toW`, `mkPt`, `toPoint`, `ordAt`;
the proved helpers `checkTor_curve`, `checkTor_fact`).

**The class:** `y² = P`, `deg P = 3`, residues in `ℚ(√d)` (`d` a non-square) of rank 1.
**`notElementaryTor`:** one odd prime `p` split in `ℚ(√d)`, with `m·S ∈ E₁(𝔭)` and `m·S ≠ O`.
Since `E₁(ℚ_p)` is torsion-free for `p` odd (AEC VII.3.4; U3), `S` has infinite order, and an
elementary integral would make it torsion (Trager's step and Abel–Jacobi; U5, U6).
-/

universe u

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK
open scoped Differential

/-! ## T1: polynomials of `ℚ(x)` evaluated in `ℚ(√d)`, residues mod `p` -/

/-- The denominator's coefficients of a level-0 element (a reduced fraction). -/
def dcoeff (g : Lvl 0) (i : ℕ) : ℚ := (show Frac ℚ from g).1.den.coeff i

/-- The denominator's degree. -/
def ddeg (g : Lvl 0) : ℕ := (show Frac ℚ from g).1.den.natDegree

/-- **T1.** The numerator of `g`, evaluated at `a ∈ ℚ(√d)`. -/
def evNum {d : ℚ} (g : Lvl 0) (a : QF d) : QF d :=
  ((List.range (pdeg g + 1)).map fun i => (pcoeff g i : QF d) * a ^ i).sum

/-- **T1.** The denominator of `g`, evaluated at `a`. -/
def evDen {d : ℚ} (g : Lvl 0) (a : QF d) : QF d :=
  ((List.range (ddeg g + 1)).map fun i => (dcoeff g i : QF d) * a ^ i).sum

/-- **T1.** The denominator's derivative, evaluated at `a`. -/
def evDen' {d : ℚ} (g : Lvl 0) (a : QF d) : QF d :=
  ((List.range (ddeg g + 1)).map fun i : ℕ => ((((i : ℚ) * dcoeff g i : ℚ)) : QF d) * a ^ (i - 1)).sum

/-- **T1.** A rational number mod `p` (meaningful when `p ∤ den q`). -/
def modP (p : ℕ) (q : ℚ) : ZMod p := (q.num : ZMod p) * ((q.den : ℕ) : ZMod p)⁻¹

/-- `p ∤ den q`. -/
def pInt (p : ℕ) (q : ℚ) : Bool := q.den % p != 0

/-! ## T2: the Weierstrass model and its computable group law -/

/-- **T2.** The model of `y² = c₃x³ + c₂x² + c₁x + c₀`: `Y² = X³ + a₂X² + a₄X + a₆` with
`a₂ = c₂`, `a₄ = c₁c₃`, `a₆ = c₀c₃²`, through `(X, Y) = (c₃x, c₃y)`. Computed from `P`. -/
structure Model where
  a₂ : ℚ
  a₄ : ℚ
  a₆ : ℚ
  c₃ : ℚ

/-- **T2.** The model of a cubic `P`. -/
def model (P : Lvl 0) : Model :=
  ⟨pcoeff P 2, pcoeff P 1 * pcoeff P 3, pcoeff P 0 * pcoeff P 3 ^ 2, pcoeff P 3⟩

/-- **T2.** Affine points over `ℚ(√d)`, `none` the point at infinity `O`. -/
abbrev Pt (d : ℚ) := Option (QF d × QF d)

/-- **T2.** The chord-and-tangent addition on the model (computable; U2 ties it to Mathlib's). -/
def addPt {d : ℚ} (M : Model) : Pt d → Pt d → Pt d
  | none, q => q
  | p, none => p
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ then
      if y₁ + y₂ = 0 then none
      else
        let l := (3 * x₁ ^ 2 + 2 * (M.a₂ : QF d) * x₁ + (M.a₄ : QF d)) / (2 * y₁)
        let x₃ := l ^ 2 - (M.a₂ : QF d) - x₁ - x₂
        some (x₃, -(y₁ + l * (x₃ - x₁)))
    else
      let l := (y₂ - y₁) / (x₂ - x₁)
      let x₃ := l ^ 2 - (M.a₂ : QF d) - x₁ - x₂
      some (x₃, -(y₁ + l * (x₃ - x₁)))

/-- **T2.** `−P`. -/
def negPt {d : ℚ} : Pt d → Pt d
  | none => none
  | some (x, y) => some (x, -y)

/-- **T2.** `k·P` by double-and-add. -/
def nsmulPt {d : ℚ} (M : Model) (P : Pt d) : ℕ → Pt d
  | 0 => none
  | k + 1 =>
    let Q := nsmulPt M (addPt M P P) ((k + 1) / 2)
    if (k + 1) % 2 = 0 then Q else addPt M Q P
  decreasing_by omega

/-- **T2.** `n·P` for `n : ℤ`. -/
def zsmulPt {d : ℚ} (M : Model) (P : Pt d) (n : ℤ) : Pt d :=
  if 0 ≤ n then nsmulPt M P n.toNat else negPt (nsmulPt M P (-n).toNat)

/-! ## T3: the certificate -/

/-- **T3.** One place pair: `(α, β)` with coefficient `n` (and `(α, −β)` with `−n`). -/
structure TorPlace (d : ℚ) where
  α : QF d
  β : QF d
  n : ℤ

/-- **T3.** The prime of the infinite-order certificate: `p`, `s` with `s² ≡ d (mod p)`, and `m`
(the producer's order of the reduced class; only `m·S ∈ E₁`, `m·S ≠ O` is checked). -/
structure TorPrime where
  p : ℕ
  s : ℕ
  m : ℕ

/-- **T3.** The witness. Witnesses only (rule 9c): the remainder `c_r`, its numerator `G` and
denominator `Dn`, the model, `S` and the multiples are computed by the run. -/
structure TorCert where
  /-- ADR 0011's curve part and Hermite part (`lin` unused). -/
  base : HypCert
  /-- A Bézout pair for `Dn` squarefree: `sD·Dn + tD·Dn′ = 1`. -/
  sD : Lvl 0
  tD : Lvl 0
  d : ℚ
  places : List (TorPlace d)
  /-- The residue unit `e` (rank 1: every residue is `n·e`). -/
  e : QF d
  /-- One odd prime (draft v2; review M-1, option (b)). -/
  pr : TorPrime

/-! ## T4: the checks -/

/-- The remainder `c_r` (stage 2a's `crOf`, computed). -/
def cr (inp : HypInput) (c : TorCert) : Lvl 0 := crOf inp c.base

/-- `Dn` as a level-0 element (the remainder's monic denominator). -/
def Dn (inp : HypInput) (c : TorCert) : Lvl 0 :=
  ((List.range (ddeg (cr inp c) + 1)).map fun i =>
    (dcoeff (cr inp c) i : Lvl 0) * Lvl.x 0 ^ i).sum

/-- **T4.** The curve: stage 2a's check, and `deg P = 3`. -/
def checkTorCurve (inp : HypInput) (c : TorCert) : Bool :=
  checkCurve inp c.base && decide (pdeg inp.P = 3)

/-- **T4.** The residue divisor: `d` a non-square (so `QF d` is a field; review H-1), `Dn`
squarefree (Bézout), `e ≠ 0`, the `αᵢ` distinct roots of `Dn`
with `#places = deg Dn` (so every pole is listed), `βᵢ² = P(αᵢ)`, `βᵢ ≠ 0`, and the residue at
`(αᵢ, βᵢ)` is `nᵢ·e`: `G(αᵢ) = nᵢ·e·Dn′(αᵢ)·βᵢ`. -/
def checkDivisor (inp : HypInput) (c : TorCert) : Bool :=
  let r := cr inp c
  isPoly c.sD && isPoly c.tD &&
  decide (c.sD * Dn inp c + c.tD * D0 (Dn inp c) = 1) &&
  decide (c.e ≠ 0) && decide (¬ (IsSquare c.d.num ∧ IsSquare (c.d.den : ℤ))) &&
  decide (c.places.length = ddeg r) &&
  decide ((c.places.map (·.α)).Nodup) &&
  c.places.all fun pl =>
    decide (evDen r pl.α = 0) && decide (pl.β ≠ 0) &&
    decide (pl.β ^ 2 = evNum inp.P pl.α) &&
    decide (evNum r pl.α = (pl.n : QF c.d) * c.e * evDen' r pl.α * pl.β)

/-- **T4.** The divisor's point `S = Σᵢ 2nᵢ·ψ(αᵢ, βᵢ)` on the model (computed). -/
def pointS (inp : HypInput) (c : TorCert) : Pt c.d :=
  let M := model inp.P
  c.places.foldl (fun acc pl =>
    addPt M acc (zsmulPt M (some ((M.c₃ : QF c.d) * pl.α, (M.c₃ : QF c.d) * pl.β)) (2 * pl.n)))
    none

/-- **T4.** `R ∈ E₁(𝔭)` at `√d ↦ s (mod p)`: `R ≠ O` and `z = 1/x(R) = u + v√d` has `u, v`
`p`-integral with `u + v·s ≡ 0 (mod p)`. -/
def inE1 {d : ℚ} (pr : TorPrime) : Pt d → Bool
  | none => false
  | some (x, _) =>
    let z := x⁻¹
    decide (x ≠ 0) && pInt pr.p z.re && pInt pr.p z.im &&
      decide (modP pr.p z.re + modP pr.p z.im * (pr.s : ZMod pr.p) = 0)

/-- **T4.** A prime of the certificate: `p` an odd prime, `p ∤ d`, `s² ≡ d`, the model
`p`-integral, `m ≥ 1`, and `m·S ∈ E₁(𝔭)` (exact multiple, computed). -/
def checkPrime (inp : HypInput) (c : TorCert) (pr : TorPrime) : Bool :=
  let M := model inp.P
  decide (Nat.Prime pr.p) && decide (pr.p ≠ 2) &&
  pInt pr.p c.d && decide (modP pr.p c.d ≠ 0) &&
  decide ((pr.s : ZMod pr.p) ^ 2 = modP pr.p c.d) &&
  pInt pr.p M.a₂ && pInt pr.p M.a₄ && pInt pr.p M.a₆ &&
  decide (1 ≤ pr.m) &&
  inE1 pr (nsmulPt M (pointS inp c) pr.m)

/-- **T4.** The certificate: curve, source, divisor, and one odd prime with `m·S ∈ E₁`,
`m·S ≠ O` (draft v2: the second prime and the incompatibility check are dropped; review M-1). -/
def checkTor (inp : HypInput) (c : TorCert) : Bool :=
  checkTorCurve inp c && checkSrcH inp && checkDivisor inp c && checkPrime inp c c.pr

/-! ## T5–T6: the answer and the run -/

/-- **T5.** Why the torsion check refused (it claims nothing). -/
inductive TorRefuse where
  | noCertificate
  | checkFails
  deriving DecidableEq, Repr

/-- **T5.** The answer: ADR 0015's answer when it gives one; else `notElementaryTor` from a
checked certificate; else a refusal. -/
inductive TorResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : HypKResult K inp)
  | notElementaryTor (c : TorCert) (h : checkTor inp c = true)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse) (whyK : HypKRefuse) (whyT : TorRefuse)

/-- **T6.** The run: ADR 0015's `rischHypK` first (unchanged), then the torsion certificate on
its refusals. -/
def rischTor {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (inp : HypInput) : TorResult K inp :=
  match rischHypK prodA prodL prodK inp with
  | .refused why whyLog whyK =>
    match prodT inp with
    | none => .refused why whyLog whyK .noCertificate
    | some c =>
      if h : checkTor inp c = true then .notElementaryTor c h
      else .refused why whyLog whyK .checkFails
  | r => .base r

/-! ## T7: meaning -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **T7.** What an answer means: ADR 0015's for its answers; for `notElementaryTor`, the source
names no generator and has no elementary integral, with any constants (ADR 0011's E7 meaning of
`notElementary`). Refusals claim nothing. -/
def TorResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : TorResult K inp → Prop
  | .base r => r.Holds R
  | .notElementaryTor .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## Mathlib's side: the model as a `WeierstrassCurve`, points over a field -/

/-- The model as Mathlib's Weierstrass curve over `ℚ`. -/
def Model.toW (M : Model) : WeierstrassCurve ℚ := ⟨0, M.a₂, 0, M.a₄, M.a₆⟩

/-- A point of `W` over a field `F` from coordinates (`0` if they are not on the curve). -/
noncomputable def mkPt {F : Type*} [Field F] (W : WeierstrassCurve F) (x y : F) :
    W.toAffine.Point := by
  classical
  exact if h : W.toAffine.Nonsingular x y then .some x y h else 0

/-- A computable point as Mathlib's affine point over `QF d` (`O`, or `some` when it lies on
the curve; `0` otherwise). -/
noncomputable def toPoint {d : ℚ} [Fact (¬ IsSquare d)] (M : Model) : Pt d → (M.toW.baseChange (QF d)).toAffine.Point
  | none => 0
  | some (x, y) => mkPt (M.toW.baseChange (QF d)) x y

/-- The curve part of a checked torsion certificate (a helper for the statements; proved). -/
theorem checkTor_curve {inp : HypInput} {c : TorCert} (h : checkTor inp c = true) :
    checkCurve inp c.base = true := by
  simp only [checkTor, checkTorCurve, Bool.and_eq_true] at h; exact h.1.1.1.1

/-- A checked certificate's `d` is a non-square, so `QF d` is a field (review H-1; proved). -/
theorem checkTor_fact {inp : HypInput} {c : TorCert} (h : checkTor inp c = true) :
    Fact (¬ IsSquare c.d) := by
  simp only [checkTor, checkDivisor, Bool.and_eq_true, decide_eq_true_eq] at h
  exact QF.fact_not_isSquare (by tauto)

/-- The order of `w` at the point `(a, b)` of the curve (`P(a) ≠ 0`), through stage 2a's place
over `x = a` whose `y` has constant term `b`, or its sign change. -/
noncomputable def ordAt {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) (a b : C) (w : L) : ℤ := by
  classical
  exact if h : (Pk (C := C) inp).eval a ≠ 0 then
    if PowerSeries.constantCoeff (sqrtPS _ (by
        rw [ofPS_coe_constantCoeff, Polynomial.taylor_coeff_zero]; exact h)) = b then
      ((place1 hc a h).phi hc R w).order
    else (((place1 hc a h).neg).phi hc R w).order
  else 0

end Risch.Tor

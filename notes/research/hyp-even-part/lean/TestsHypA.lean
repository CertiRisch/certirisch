/-! # ADR 0011 amendment A (draft v1): tests (appended to `DraftHypA.lean`) -/

namespace Risch.Hyp.EvenPart.Tests

open Risch Risch.Run Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Route Risch.G0K
open Risch.Hyp.EvenPart
open scoped Differential

local notation "X" => Lvl.x 0

instance : Fact (¬ IsSquare ((-1) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

/-! ## D-E1 sanity: `baseInt` on the degenerate and honest even parts -/

/-- A base certificate's shape: `v`, the number of log terms and of root sums. -/
def shape {A : Lvl 0} (c : TowerIntegralCert Tower.base A) : Lvl 0 × ℕ × ℕ :=
  (c.v, c.logs.length, c.roots.length)

-- `A = x`: `∫A = x²/2` (honest, a polynomial part).
#guard shape (baseInt X) == (X ^ 2 / 2, 0, 0)
#guard checkTowerIntegral Tower.base X (baseInt X)
-- `A = 0` (degenerate): the empty certificate, so the trig corpus's certificates gain nothing.
#guard shape (baseInt 0) == (0, 0, 0)
#guard checkTowerIntegral Tower.base 0 (baseInt 0)
-- `A = 1` (a constant): `∫A = x`.
#guard shape (baseInt 1) == (X, 0, 0)
-- `A = 1/x`: one log term `1·log x`.
#guard shape (baseInt X⁻¹) == (0, 1, 0)
#guard (baseInt X⁻¹).logs.map (fun p => (p.1, decide (p.2 = X))) == [(1, true)]
#guard checkTowerIntegral Tower.base X⁻¹ (baseInt X⁻¹)
-- `A = 1/(x² + 1)`, `A = 1/(x² − 2)`: a root sum each (non-rational residues).
#guard shape (baseInt (1 / (X ^ 2 + 1))) == (0, 0, 1)
#guard checkTowerIntegral Tower.base (1 / (X ^ 2 + 1)) (baseInt (1 / (X ^ 2 + 1)))
#guard shape (baseInt (1 / (X ^ 2 - 2))) == (0, 0, 1)
#guard checkTowerIntegral Tower.base (1 / (X ^ 2 - 2)) (baseInt (1 / (X ^ 2 - 2)))
-- Negative controls (rule 9): S-E1's check is not vacuous. A wrong or empty certificate for
-- `A = x` is rejected (`⟨x², [], []⟩` is off by a factor 2; the empty one claims `∫x = 0`).
#guard checkTowerIntegral Tower.base X ⟨X ^ 2, [], []⟩ == false
#guard checkTowerIntegral Tower.base X ⟨0, [], []⟩ == false
#guard checkTowerIntegral Tower.base X⁻¹ ⟨0, [], []⟩ == false

/-! ## The routes (A ≠ 0 tests and the A = 0 controls) -/

/-- `x³ + 1`, `x³ − 1` (as `Expr` and as `Lvl 0`). -/
def P3 : Expr := .add (.zpow .x 3) (.rat 1)
def P3m : Expr := .add (.zpow .x 3) (.rat (-1))
def P3v : Lvl 0 := X ^ 3 + 1
def P3mv : Lvl 0 := X ^ 3 - 1
/-- `√a` as a radical node. -/
def sq (a : Expr) : Expr := .exp (.mul (.rat (1 / 2)) (.log a))

/-- Hyp: `e1 = x + (√(x³+1))′`, `e2` the same with radicand `x²(x³+1)` (normalized: `P = x³+1`,
`g = x`), `e0` the control (`A = 0`). -/
def e1 : Expr := .add .x (.mul (.mul (.rat (3 / 2)) (.mul (.zpow .x 2) (.inv P3))) (sq P3))
def e2 : Expr :=
  .add .x (.mul (.mul (.rat (3 / 2)) (.mul .x (.inv P3))) (sq (.mul (.zpow .x 2) P3)))
def e0 : Expr := .mul (.mul (.rat (3 / 2)) (.mul (.zpow .x 2) (.inv P3))) (sq P3)

/-- HypB: corpus entry `hypB:1.1.3.2 … m:702` (`1/(x·√(x³+1))`, `Test/Route2HypB01.lean`) as the
control, `+ x` (`A = x`), and its normalized twin (radicand `x²(x³+1)`: `1/√(x²(x³+1))`). -/
def b0 : Expr := .zpow (.mul .x (sq P3)) (-1)
def b1 : Expr := .add .x b0
def b2 : Expr := .add .x (.zpow (sq (.mul (.zpow .x 2) P3)) (-1))

/-- HypK: corpus entry `hypK:1.1.3.2 … m:746` (`1/(x·√(x³−1))`, `Test/Route2HypK01.lean`) as the
control, `+ x`, and its normalized twin. -/
def k0 : Expr := .zpow (.mul .x (sq P3m)) (-1)
def k1 : Expr := .add .x k0
def k2 : Expr := .add .x (.zpow (sq (.mul (.zpow .x 2) P3m)) (-1))

/-- Hyp's certificate for `B = P′/(2P)` on `y² = x³+1`: Bézout `1·P − (x/3)·P′ = 1`, `h = 1`,
`b = 0`. -/
def hcert : HypCert := ⟨1, -(X / 3), 1, .sol 0⟩
/-- The same antiderivative with `h = 0`, `b = 1` (`L(1) = P′ = 2·c_r`, `c_r = B·P = 3x²/2`):
the odd part `h + b` must keep `b`. -/
def hcertB : HypCert := ⟨1, -(X / 3), 0, .sol 1⟩
/-- HypB's log certificate (the corpus entry's, verbatim). -/
def bcert : HypLogCert := ⟨1, -(X / 3), 0, [⟨1 / 3, -1, 1⟩]⟩
/-- HypK's (the corpus entry's `hkC`, verbatim). -/
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
def kcert : HypLogCertK (QF (-1)) :=
  ⟨-1, (1 : Lvl 0) * X ^ 1 / 3, cc (⟨0, 0⟩ : QF (-1)),
    [⟨(⟨0, 1 / 3⟩ : QF (-1)), cc (⟨1, 0⟩ : QF (-1)), cc (⟨0, -1⟩ : QF (-1))⟩]⟩

/-- The stored part from `toH` on the problem's own source (what an honest front end writes). -/
def stored (q : XYProblem) : Option HypStored := (toH q.a q.src.f).map fun u => ⟨u.a, u.b⟩

/-- Untrusted producers: each offers its certificate only for its curve. -/
def pr : Producers :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3v then (stored q).map fun s => (s, hcert) else none⟩
def pr2B : Producers2 :=
  ⟨fun _ => none, fun q => if q.a = P3v then (stored q).map fun s => (s, none, bcert) else none,
   fun _ => none, fun _ => none⟩
def prB : Producers :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3v then (stored q).map fun s => (s, hcertB) else none⟩
/-- HypB with a stage-2a certificate: `rischHypB` answers `.stage2a (.integral …)`. -/
def pr2S : Producers2 :=
  ⟨fun _ => none, fun q => if q.a = P3v then (stored q).map fun s => (s, some hcert, bcert) else none,
   fun _ => none, fun _ => none⟩
def prN : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr2K : Producers2 :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3mv then (stored q).map fun s => (s, { d := -1, c := kcert }) else none,
   fun _ => none⟩

/-- A routed answer's tag, its stored `A` (is it `0`?), and the complete certificate's base
shape. -/
def fullR {e : Expr} : Routed e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .hyp _ _ _ _ s r => ("hyp", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .direct _ => ("direct", false, none)
  | _ => ("other", false, none)

def fullR2 {e : Expr} : Routed2 e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .base r => let t := fullR r; ("base " ++ t.1, t.2)
  | .hypB _ _ _ _ s r => ("hypB", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypK _ _ _ _ s _ r => ("hypK", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | _ => ("other", false, none)

def fullR3 {e : Expr} : Routed3 e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .base r => let t := fullR2 r; ("base " ++ t.1, t.2)
  | .hyp _ _ _ _ s r => ("norm hyp", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypB _ _ _ _ s r => ("norm hypB", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypK _ _ _ _ s _ r => ("norm hypK", decide (s.A = 0), r.fullCert.map fun f => shape f.base)

/-- The odd part of a Hyp answer's complete certificate is the signed-off one (`h + b`). -/
def oddR {e : Expr} : Routed e → Option (Lvl 0)
  | .hyp _ _ _ _ _ r => r.fullCert.map (·.odd)
  | _ => none

/-- The HypB/HypK complete certificates' log parts (count), and HypB's `w`. -/
def logsR3 {e : Expr} : Routed3 e → Option ℕ
  | .base (.hypB _ _ _ _ _ r) | .hypB _ _ _ _ _ r => r.fullCert.map (·.logs.length)
  | .base (.hypK _ _ _ _ _ _ r) | .hypK _ _ _ _ _ _ r => r.fullCert.map (·.logs.length)
  | _ => none

-- Hyp, plain route (ADR 0014's `routeExpr`): `A = x`, `∫A = x²/2`, odd part `1·y` unchanged.
#guard fullR (routeExpr pr e1) == ("hyp", false, some (X ^ 2 / 2, 0, 0))
#guard oddR (routeExpr pr e1) == some 1
#guard (routeExpr pr e1).verdict == some true
-- `h = 0`, `b = 1`: the odd part is `h + b = 1`.
#guard fullR (routeExpr prB e1) == ("hyp", false, some (X ^ 2 / 2, 0, 0))
#guard oddR (routeExpr prB e1) == some 1
-- HypB answering through stage 2a (`.stage2a (.integral …)`): `∫A` and no log part.
#guard fullR3 (routeExpr3 prN pr2S e1) == ("base hypB", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2S e1) == some 0
-- … reached through `routeExpr3`'s `.base`:
#guard fullR3 (routeExpr3 pr pr2B e1) == ("base base hyp", false, some (X ^ 2 / 2, 0, 0))
-- Hyp, normalized route (ADR 0024): `A = x`.
#guard fullR3 (routeExpr3 pr pr2B e2) == ("norm hyp", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 pr pr2B e2).verdict == some true
-- Control: `A = 0`, the base certificate empty, the odd part as before.
#guard fullR (routeExpr pr e0) == ("hyp", true, some (0, 0, 0))
#guard oddR (routeExpr pr e0) == some 1
-- HypB (ADR 0017's `routeExpr2`): `A = x`; the control is the corpus entry (`A = 0`).
#guard fullR3 (routeExpr3 prN pr2B b1) == ("base hypB", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2B b1) == some 1
#guard fullR3 (routeExpr3 prN pr2B b0) == ("base hypB", true, some (0, 0, 0))
#guard logsR3 (routeExpr3 prN pr2B b0) == some 1
-- HypB, normalized:
#guard fullR3 (routeExpr3 prN pr2B b2) == ("norm hypB", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 prN pr2B b2).verdict == some true
-- HypK (ADR 0017): `A = x`; the control is the corpus entry.
#guard fullR3 (routeExpr3 prN pr2K k1) == ("base hypK", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2K k1) == some 1
#guard fullR3 (routeExpr3 prN pr2K k0) == ("base hypK", true, some (0, 0, 0))
-- HypK, normalized:
#guard fullR3 (routeExpr3 prN pr2K k2) == ("norm hypK", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 prN pr2K k2).verdict == some true

/-! ## Proved tests -/

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The Hyp input of `e1`'s routed problem, written out (`P = x³+1`, `A = x`). -/
def inp1 : HypInput := ⟨P3v, .x, X, 0⟩

/-- **The complete certificate's value is the derivative of `x²/2 + y`** for `A = x` and odd
part `1` (S-E2 at an instance: the amended meaning names `∫A` explicitly). -/
theorem val_e1 (R : HypRealization inp1 C L) :
    HypFull.val R ⟨baseInt inp1.A, 1⟩ = R.ev X + R.y′ := by
  simp only [HypFull.val, map_one, one_mul]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const inp1.A]; rfl

/-- The even part's certificate is not the empty one when `A ≠ 0`: dropping it from the meaning
changes it (the empty certificate's value is `0`, not `ev x`). -/
theorem certVal_zero_ne (ev : Lvl 0 →+* L) (hx : (ev X)′ = 1)
    (hc : ∀ c : C, (algebraMap C L c)′ = 0) :
    certVal C ev (⟨0, [], []⟩ : TowerIntegralCert Tower.base X) ≠ certVal C ev (baseInt X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  rw [certVal_baseInt ev hx hc]
  simp only [certVal, map_zero, List.map_nil, List.sum_nil, add_zero]
  intro h
  have := congrArg (fun z : L => z′) h.symm
  simp only [Derivation.map_zero, hx] at this
  exact one_ne_zero this

end Risch.Hyp.EvenPart.Tests

#print axioms Risch.Hyp.EvenPart.baseInt_check
#print axioms Risch.Hyp.EvenPart.certVal_baseInt
#print axioms Risch.Hyp.EvenPart.HypResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.HypBResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.HypKResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.rischHyp_soundA
#print axioms Risch.Hyp.EvenPart.rischHypB_soundA
#print axioms Risch.Hyp.EvenPart.rischHypK_soundA
#print axioms Risch.Hyp.EvenPart.rischHyp_fullCert
#print axioms Risch.Hyp.EvenPart.rischHyp_norm_origA
#print axioms Risch.Hyp.EvenPart.hypReads_iff
#print axioms Risch.Hyp.EvenPart.hypBReads_iff
#print axioms Risch.Hyp.EvenPart.hypKReads_iff
#print axioms Risch.Hyp.EvenPart.Tests.val_e1
#print axioms Risch.Hyp.EvenPart.Tests.certVal_zero_ne

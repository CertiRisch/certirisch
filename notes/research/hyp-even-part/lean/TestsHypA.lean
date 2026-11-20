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
/-- HypB with the stage-2a certificate `h = 0, b = 1` (v2, review M-2: X3). -/
def pr2SB : Producers2 :=
  ⟨fun _ => none, fun q => if q.a = P3v then (stored q).map fun s => (s, some hcertB, bcert) else none,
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

/-- HypB's complete certificate's `w` (v2, M-2: the stage-2a odd part `h + b`). -/
def wR3 {e : Expr} : Routed3 e → Option (Lvl 0)
  | .base (.hypB _ _ _ _ _ r) | .hypB _ _ _ _ _ r => r.fullCert.map (·.w)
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
-- v2 (review M-2, X3): stage 2a with `h = 0`, `b = 1`: the odd part `w = h + b = 1`.
#guard fullR3 (routeExpr3 prN pr2SB e1) == ("base hypB", false, some (X ^ 2 / 2, 0, 0))
#guard wR3 (routeExpr3 prN pr2SB e1) == some 1
#guard wR3 (routeExpr3 prN pr2S e1) == some 1
-- v2 (review M-2): the normalized HypB through stage 2a.
#guard fullR3 (routeExpr3 prN pr2S e2) == ("norm hypB", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2S e2) == some 0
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

/-! ## v2 (review M-2): no complete certificate off the `integral`-kind answers -/

/-- Stage 2a's `notElementary` certificate for `1/y` on `y² = x³ + 1` (`Test/HypChecks.lean`). -/
def hcertNE : HypCert := ⟨1, -(X / 3), 0, .incons [1]⟩
/-- `x + 1/√(x³+1)`: `A = x`, `notElementary` (`Test/HypChecks.lean:58`). -/
def inpNE : HypInput := ⟨P3v, .add .x (.inv .y), X, 1 / P3v⟩
def kindH {inp : HypInput} : HypResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused _ => "refused"
#guard kindH (rischHyp (fun _ => some hcertNE) inpNE) == "notElementary"
#guard (rischHyp (fun _ => some hcertNE) inpNE).fullCert.isNone
#guard kindH (rischHyp (fun _ => none) inpNE) == "refused"
#guard (rischHyp (fun _ => none) inpNE).fullCert.isNone
-- HypB through stage 2a's `notElementary` (with `A = x`):
#guard (rischHypB (fun _ => some hcertNE) (fun _ => none) inpNE).fullCert.isNone
/-- ADR 0013's `notElementaryLog` example (`Test/HypLogChecks.lean`, copied). -/
def aS : Lvl 0 := X ^ 3 / 6 + 2 * X ^ 2 - X + 5 / 3
def inpS : HypInput := ⟨P3v, .mul .x (.inv (.mul (.add (.rat 2) (.neg .x)) .y)), 0, X / ((2 - X) * P3v)⟩
def cS : HypLogCert := ⟨1, -X / 3, 0, [⟨1/9, aS, X + 1⟩]⟩
def remS : HypCert := ⟨1, -X / 3, 0, .incons [1]⟩
def kindB {inp : HypInput} : HypBResult inp → String
  | .notElementaryLog .. => "notElementaryLog"
  | _ => "other"
#guard kindB (rischHypB (fun _ => some remS) (fun _ => some cS) inpS) == "notElementaryLog"
#guard (rischHypB (fun _ => some remS) (fun _ => some cS) inpS).fullCert.isNone
-- … and with `A = x` (the same certificates: they read `B` only):
def inpSx : HypInput := ⟨P3v, .add .x inpS.src, X, inpS.B⟩
#guard kindB (rischHypB (fun _ => some remS) (fun _ => some cS) inpSx) == "notElementaryLog"
#guard (rischHypB (fun _ => some remS) (fun _ => some cS) inpSx).fullCert.isNone
-- HypK on a refusal (no producer at all):
#guard (rischHypK (K := QF (-1)) (fun _ => none) (fun _ => none) (fun _ => none) inpNE).fullCert.isNone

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

/-- v2 (review M-2): a proved value test for HypB: with `A = x`, `w = 0` and the corpus log term
`(1/3)·(log(−1 + y) − log(−1 − y))`, the value is `x + (1/3)·((log u)′ − (log σu)′)`. -/
def inpB : HypInput := ⟨P3v, .x, X, 0⟩
theorem val_b (R : HypRealization inpB C L) :
    HypBFull.val R ⟨baseInt inpB.A, 0, [⟨1 / 3, -1, 1⟩]⟩ =
      R.ev X + ((1 / 3 : ℚ) : L) * (Differential.logDeriv (R.ev (-1) + R.ev 1 * R.y) -
        Differential.logDeriv (R.ev (-1) - R.ev 1 * R.y)) := by
  simp only [HypBFull.val, map_zero, zero_mul, add_zero, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const inpB.A]
  rfl

/-- v2 (review M-2): the same for HypK, with `evK` and a coefficient in `K`. -/
theorem val_k (R : HypRealizationK (QF (-1)) inpB C L) (c : QF (-1)) (a b : LvlK (QF (-1)) 0) :
    HypKFull.val R ⟨baseInt inpB.A, 0, [⟨c, a, b⟩]⟩ =
      R.ev X + R.evK (LvlK.const c) * (Differential.logDeriv (R.evK a + R.evK b * R.y) -
        Differential.logDeriv (R.evK a - R.evK b * R.y)) := by
  simp only [HypKFull.val, map_zero, zero_mul, add_zero, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const inpB.A]
  rfl

/-! v2 (review L-2): the amended bodies, pinned (as `Test/HypLogGenControl.lean` pins F5's). The
statement check `Test/Adr11AStatements.lean` will carry these at build. -/

example {inp : HypInput} (R : HypRealization inp C L) (c : HypCert) (h hb) :
    HypResult.HoldsA R (.integral c h hb) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev (c.h + c.lin.solVal) * R.y)′) := Iff.rfl

example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (h) :
    HypBResult.HoldsA R (.integralLog c h) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev c.w * R.y)′ +
        (c.logs.map fun l => ((l.c : ℚ) : L) *
          (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
            Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum) := Iff.rfl

example {inp : HypInput} (R : HypRealizationK (QF (-1)) inp C L) (c : HypLogCertK (QF (-1))) (h) :
    HypKResult.HoldsA R (.integralLogK c h) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.evK c.w * R.y)′ +
        (c.logs.map fun l => R.evK (LvlK.const l.c) *
          (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
            Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum) := Iff.rfl

/-! v2 (review L-1): `Test/HypLogGenControl.lean`'s two `integralLog` lemmas, restated with the
amended clause (to replace lines 86–88, 97–108 at build); `new_notElementaryLog_false` is
unchanged (decision 4). The mutated source check's input: `.gen 0` with `A = B = 0`. -/
def Ig : HypInput := ⟨P3v, .gen 0, 0, 0⟩
def cg : HypLogCert := ⟨1, -X / 3, 0, []⟩

/-- The amended clause, without its no-generator conjunct, holds for the mutated run's answer. -/
theorem old_integralLog_holdsA (R : HypRealization Ig C L) :
    R.srcVal = HypBFull.val R ⟨baseInt Ig.A, cg.w, cg.logs⟩ := by
  simp only [HypBFull.val]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const Ig.A]
  change (0 : L) = R.ev 0 + (R.ev 0 * R.y)′ + ([] : List L).sum
  simp

omit [IsAlgClosed C] in
/-- The amended clause, with the conjunct, is false in every realization. -/
theorem new_integralLog_falseA (R : HypRealization Ig C L) :
    ¬ (Ig.src.hasGen = false ∧ R.srcVal = HypBFull.val R ⟨baseInt Ig.A, cg.w, cg.logs⟩) :=
  fun h => absurd h.1 (by decide)

end Risch.Hyp.EvenPart.Tests

/-! # The review's probe (`~/scratch/review-adr11A/Probe.lean`, P1–P5), kept as a permanent test
of the stage-2a path (v2, review M-1(d)). P1's second guard asserted the defect (`isSome ==
some false`); after M-1's fix it is `some true` (the one changed expectation). Extended with Tor,
Jac and JacK's complete certificates and HypK's `.base (.integralLog …)` path. -/
namespace Risch.Hyp.EvenPart.ReviewProbe
open Risch Risch.Run Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Route Risch.Tor
open Risch.Hyp.EvenPart Risch.Hyp.EvenPart.Tests
local notation "X" => Lvl.x 0

/-- The Hyp input that `routeExpr pr e1` answers (A = x). -/
def inpE1 : Option HypInput :=
  match routeExpr pr e1 with
  | .hyp p _ _ _ s _ => some (p.toHyp s)
  | _ => none
#guard inpE1.isSome
#guard (inpE1.map (·.A)) == some X

def kindK {inp : HypInput} : HypKResult (QF (-1)) inp → String
  | .base (.stage2a (.integral ..)) => "base stage2a integral"
  | .base (.integralLog ..) => "base integralLog"
  | .base _ => "base other"
  | .integralLogK .. => "integralLogK"
  | .refused .. => "refused"

-- P1: rischHypK as an entry point (any producers): an `integral`-kind answer through `.base`.
#guard (inpE1.map fun inp => kindK (rischHypK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) inp)) == some "base stage2a integral"
-- v2: its complete certificate is HypB's, read over `K(x)` (was `some false`: the defect).
#guard (inpE1.map fun inp => (rischHypK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) inp).fullCert.isSome) == some true
#guard (inpE1.map fun inp => ((rischHypK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) inp).fullCert.map fun f => shape f.base)) == some (some (X ^ 2 / 2, 0, 0))
#guard (inpE1.map fun inp => ((rischHypK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) inp).fullCert.map fun f => decide (f.w = Risch.G0K.ofQ 1))) == some (some true)
-- … while the HypB answer inside has one:
#guard (inpE1.map fun inp => (rischHypB (fun _ => some hcert) (fun _ => none) inp).fullCert.isSome) == some true

-- P2: rischTor wraps it in `.base`; v2: Tor, Jac and JacK carry the complete certificate.
def kindT {inp : HypInput} : TorResult (QF (-1)) inp → String
  | .base r => "base " ++ kindK r
  | _ => "other"
#guard (inpE1.map fun inp => kindT (rischTor (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) (fun _ => none) inp)) == some "base base stage2a integral"
#guard (inpE1.map fun inp => ((rischTor (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) (fun _ => none) inp).fullCert.map fun f => shape f.base)) == some (some (X ^ 2 / 2, 0, 0))
#guard (inpE1.map fun inp => ((Risch.Jac.rischJac (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) ⟨0, 0, 0⟩ inp).fullCert.map fun f => shape f.base)) == some (some (X ^ 2 / 2, 0, 0))
#guard (inpE1.map fun inp => ((Risch.JacK.rischK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) ⟨0, 0, 0⟩ ⟨0, 0⟩ inp).fullCert.map fun f => shape f.base)) == some (some (X ^ 2 / 2, 0, 0))

-- P3: negative control of the probe: with no stage-2a producer, HypK refuses (not `.base`), and
-- no family has a complete certificate.
#guard (inpE1.map fun inp => kindK (rischHypK (K := QF (-1)) (fun _ => none) (fun _ => none) (fun _ => none) inp)) == some "refused"
#guard (inpE1.map fun inp => (rischHypK (K := QF (-1)) (fun _ => none) (fun _ => none) (fun _ => none) inp).fullCert.isNone) == some true

-- v2: HypK's `.base (.integralLog …)` path (a `ℚ`-log producer), on `b1`'s routed input (`A = x`):
-- the log term read over `K(x)` (coefficient `1/3 ∈ K`, `a`, `b` by `ofQ`), `w = ofQ 0`.
def inpB1 : Option HypInput :=
  match routeExpr3 prN pr2B b1 with
  | .base (.hypB p _ _ _ s _) => some (p.toHyp s)
  | _ => none
#guard (inpB1.map (·.A)) == some X
#guard (inpB1.map fun inp => kindK (rischHypK (K := QF (-1)) (fun _ => none) (fun _ => some bcert) (fun _ => none) inp)) == some "base integralLog"
#guard (inpB1.map fun inp => ((rischHypK (K := QF (-1)) (fun _ => none) (fun _ => some bcert) (fun _ => none) inp).fullCert.map fun f =>
    (shape f.base, decide (f.w = Risch.G0K.ofQ 0),
      f.logs.map fun l => (decide (l.c = ((1 / 3 : ℚ) : QF (-1))), decide (l.a = Risch.G0K.ofQ (-1)), decide (l.b = Risch.G0K.ofQ 1))))) ==
  some (some ((X ^ 2 / 2, 0, 0), true, [(true, true, true)]))

-- P4: degenerate A: a non-polynomial even part with both log and root sum parts
#guard checkTowerIntegral Tower.base (X⁻¹ + 1 / (X ^ 2 + 1) + X ^ 3) (baseInt (X⁻¹ + 1 / (X ^ 2 + 1) + X ^ 3))
#guard checkTowerIntegral Tower.base (1 / (X ^ 2 + 1) ^ 2) (baseInt (1 / (X ^ 2 + 1) ^ 2))
#guard checkTowerIntegral Tower.base (1 / (X ^ 3 - 2 * X + 7)) (baseInt (1 / (X ^ 3 - 2 * X + 7)))
-- P5: the check accepts any constant shift of `v` (an antiderivative up to a constant)
#guard checkTowerIntegral Tower.base X ⟨X ^ 2 / 2 + 5, [], []⟩
end Risch.Hyp.EvenPart.ReviewProbe

#print axioms Risch.Hyp.EvenPart.baseInt_check
#print axioms Risch.Hyp.EvenPart.certVal_baseInt
#print axioms Risch.Hyp.EvenPart.HypResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.HypBResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.HypKResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.rischHyp_soundA
#print axioms Risch.Hyp.EvenPart.rischHypB_soundA
#print axioms Risch.Hyp.EvenPart.rischHypK_soundA
#print axioms Risch.Hyp.EvenPart.rischHyp_fullCert
#print axioms Risch.Hyp.EvenPart.rischHypB_fullCert
#print axioms Risch.Hyp.EvenPart.rischHypK_fullCert
#print axioms Risch.Hyp.EvenPart.rischTor_fullCert
#print axioms Risch.Hyp.EvenPart.rischJac_fullCert
#print axioms Risch.Hyp.EvenPart.rischK_fullCert
#print axioms Risch.Hyp.EvenPart.HypBFull.val_toK
#print axioms Risch.Hyp.EvenPart.HypKResult.fullCert_isSome_iff
#print axioms Risch.Hyp.EvenPart.HypBResult.fullCert_isSome_iff
#print axioms Risch.Hyp.EvenPart.KResult.fullCert_isSome_iff
#print axioms Risch.Hyp.EvenPart.TorResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.JacResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.KResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.rischHyp_norm_origA
#print axioms Risch.Hyp.EvenPart.hypReads_iff
#print axioms Risch.Hyp.EvenPart.hypBReads_iff
#print axioms Risch.Hyp.EvenPart.hypKReads_iff
#print axioms Risch.Hyp.EvenPart.Tests.val_e1
#print axioms Risch.Hyp.EvenPart.Tests.certVal_zero_ne
#print axioms Risch.Hyp.EvenPart.Tests.val_b
#print axioms Risch.Hyp.EvenPart.Tests.val_k
#print axioms Risch.Hyp.EvenPart.Tests.old_integralLog_holdsA
#print axioms Risch.Hyp.EvenPart.Tests.new_integralLog_falseA

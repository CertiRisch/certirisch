import Risch

/-!
# ADR 0022 S4: the end-to-end path test of the trig route

Three real Rubi entries (`corpus/route_trig_entries.json`) through every stage of ADR 0022's run
`routeTrig pr pr2 e` (T6), each stage checked by a `#guard`:

1. **G0 (answered):** 4.7.7 Trig functions.m:1688, `sec x·√(sec x + tan x)` (Rubi: elementary;
   re-review N-H1). `toTrig` (T5) computes `q = 1` and `e_t`; `toXY e_t` (ADR 0014 F3) routes `g0`
   with `n = 2`; G0's own answer on that problem, with the G0 producer's stored parts and
   certificate, is `integral`; and `routeTrig` answers `base g0 integral` (verdict `some true`).
   `pr` is the output of `scripts/route_producers.py`'s `produce_g0` (untrusted), written as the
   runner `scripts/run_trig_route_corpus.py` writes it (re-run on 2026-11-13: identical).
2. **Reported:** 4.2.7 (d trig)^m (a+b (c cos)^n)^p.m:205, `1/√(1 + cos² x)` (Rubi: Elliptic).
   `toTrig` and `toXY` succeed (`g0`, `n = 2`), every producer refuses (the radicand `a_t` is
   rational in `t` with a squarefree part of degree 4), and `routeTrig` answers
   `base direct report` (verdict `none`).
3. **Refused:** 4.1.2.1 (a+b sin)^m (c+d sin)^n.m:160, `1/(√(1 + sin x)·√(sin x))` (two radicands):
   `toTrig` has no problem, and `routeTrig` answers `noRoute`.

The producers' data are constants (untrusted); the answers are computed when the file runs.
-/

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.G0K Risch.HypK Risch.Sqrt
open Risch.Route CompPoly

/-- `t` (level 0's variable) at level `k`. -/
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
/-- The generator `θ_j` at level `k` (0 if `j ≥ k`). -/
def th (k j : ℕ) : Lvl k := (G0.genAt k j).getD 0
/-- A rational constant at level `k`. -/
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
local notation "X" => Lvl.x 0
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

/-- A log step whose side condition `u ≠ 0` is decided when the file runs, as ADR 0008's checker
does (`Risch/Build/Check.lean`), instead of by `decide +kernel` at elaboration (for the routed
towers' extra top step this exceeded 200000 heartbeats and 8 GB). A zero argument gives `log 1`:
stored parts are untrusted, and the source check rejects one that is not `toXY`'s. -/
def logS {n : ℕ} (u : Lvl n) : Step n := if h : u = 0 then .log 1 one_ne_zero else .log u h

def tagR {e : Expr} : Routed e → String
  | .direct (.ran ..) => "direct ran"
  | .direct (.report ..) => "direct report"
  | .direct (.failed _) => "direct failed"
  | .g0 _ _ _ _ (.answer _ _ _ (.integral ..)) => "g0 integral"
  | .g0 _ _ _ _ (.answer _ _ _ .notElementary) => "g0 notElementary"
  | .g0 _ _ _ _ (.answer _ _ _ (.invalidTower _)) => "g0 invalidTower"
  | .g0 _ _ _ _ (.answer _ _ _ (.unknown _)) => "g0 unknown"
  | .g0 _ _ _ _ (.refused _) => "g0 refused"
  | .sub _ _ _ _ _ (.answer _ _ _ (.integral ..)) => "sub integral"
  | .sub _ _ _ _ _ (.answer _ _ _ .notElementary) => "sub notElementary"
  | .sub _ _ _ _ _ (.answer _ _ _ (.invalidTower _)) => "sub invalidTower"
  | .sub _ _ _ _ _ (.answer _ _ _ (.unknown _)) => "sub unknown"
  | .sub _ _ _ _ _ (.refused _) => "sub refused"
  | .hyp _ _ _ _ _ (.integral ..) => "hyp integral"
  | .hyp _ _ _ _ _ (.notElementary ..) => "hyp notElementary"
  | .hyp _ _ _ _ _ (.refused _) => "hyp refused"

def tagG {i : G0Input} : G0Result i → String
  | .refused .noCertificate => "refused:noCertificate"
  | .refused .certificateRejected => "refused:certificateRejected"
  | .refused .sourceMismatch => "refused:sourceMismatch"
  | .answer _ _ _ (.integral ..) => "integral"
  | .answer _ _ _ .notElementary => "notElementary"
  | .answer _ _ _ (.unknown _) => "unknown"
  | .answer _ _ _ (.invalidTower _) => "invalidTower"

def tagS {i : SubInput} : SubResult i → String
  | .refused .noCertificate => "refused:noCertificate"
  | .refused .certificateRejected => "refused:certificateRejected"
  | .refused .sourceMismatch => "refused:sourceMismatch"
  | .answer _ _ _ (.integral ..) => "integral"
  | .answer _ _ _ .notElementary => "notElementary"
  | .answer _ _ _ (.unknown _) => "unknown"
  | .answer _ _ _ (.invalidTower _) => "invalidTower"

def tagH {i : HypInput} : HypResult i → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused _ => "refused"

def tagB {i : HypInput} : HypBResult i → String
  | .stage2a r => s!"stage2a {tagH r}"
  | .integralLog .. => "integralLog"
  | .notElementaryLog .. => "notElementaryLog"
  | .refused .. => "refused"

/-- ADR 0016's component helpers (as in its corpus files): v1's certificate for a level-0
integrand, and the genus-0 component's certificate (untrusted producer data). -/
def v1c (g : Lvl 0) : CompCert :=
  match risch Tower.base g with
  | .integral ic _ => .rat ic.v ic.logs ic.roots
  | _ => .zero

def ratc (inp : SqInput) : CompCert := v1c (mqGet inp.comps 0)

def g0c (inp : SqInput) (n : ℕ) (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : CompCert :=
  match v1c (subst Xp (mqGet inp.comps n) * Yp * D0 Xp) with
  | .rat v logs roots => .g0 Xp Yp coord v logs roots
  | _ => .zero

def _root_.Risch.G0K.G0KResult.isIntegral {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {i : G0KInput K} : G0KResult i → Bool
  | .integral .. => true
  | .refused _ => false

/-- ADR 0017's answer: `base` with ADR 0014's own tag, or the newer entry point's. -/
def tag2 {e : Expr} : Routed2 e → String
  | .base r => s!"base {tagR r}"
  | .g0k _ _ _ _ (.integral ..) => "g0k integral"
  | .g0k _ _ _ _ (.refused _) => "g0k refused"
  | .hypB _ _ _ _ _ r => s!"hypB {tagB r}"
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => "hypK integralLogK"
  | .hypK _ _ _ _ _ _ _ => "hypK other"
  | .sq _ _ _ (.integral ..) => "sq integral"
  | .sq _ _ _ (.notElementary ..) => "sq notElementary"
  | .sq _ _ _ (.refused _) => "sq refused"


/-! Helpers for `ExprK ℚ(i)` as ADR 0018's front end writes it (`scripts/trig_frontend.py`). -/
abbrev EK := Risch.M2I.ExprK Risch.Trig.QI
def xK : EK := .x
def iK : EK := .cst Risch.Trig.ι
def qK (r : ℚ) : EK := .cst ((r : ℚ) : Risch.Trig.QI)
def cK (a b : ℚ) : EK := .cst ((a : Risch.Trig.QI) + (b : Risch.Trig.QI) * Risch.Trig.ι)

/-- ADR 0022's answer: `noRoute`, or `routeExpr2`'s tag on `e_t`. -/
def tagT {e : EK} : Risch.Trig.TrigRouted e → String
  | .noRoute => "noRoute"
  | .routed _ _ r => tag2 r

namespace Risch.Trig.TrigPath

namespace G0

def eK : EK := (.mul (.exp (.mul (qK (1/2)) (.log (.add (.inv (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2))))) (.mul (.mul (.add (.exp (.mul iK xK)) (.neg (.exp (.neg (.mul iK xK))))) (.inv (.mul (qK (2)) iK))) (.inv (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))))))))) (.inv (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2))))))

def e : Expr := (((Risch.Trig.toTrig eK).map (·.et)).getD (.rat 0))

def pr : Producers :=
  ⟨fun _ => some (⟨[((qq 0 (-1))) / ((qq 0 (1) * (tl 0))), ((qq 0 (1) * (tl 0)) + (qq 0 (-1))) / ((qq 0 (1) * (tl 0)))], 1, (Tower.base.snoc (logS (((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (-2) * (tl 0)) + (qq 0 (1))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (2) * (tl 0)) + (qq 0 (1)))))), ((qq 1 (2) * (tl 1) ^ 4) + (qq 1 (4) * (tl 1) ^ 2) + (qq 1 (2))) / ((qq 1 (1) * (tl 1) ^ 4) + (qq 1 (2) * (tl 1) ^ 3) + (qq 1 (-2) * (tl 1)) + (qq 1 (-1)))⟩, ⟨((qq 0 (-2) * (tl 0))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1))), ((qq 0 (1) * (tl 0)) + (qq 0 (-1))) / ((qq 0 (1) * (tl 0)) + (qq 0 (1)))⟩), fun _ => none, fun _ => none⟩

def pr2 : Producers2 :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

#guard (Risch.Trig.toTrig eK).map (·.q) == some 1
#guard (Risch.Trig.toTrig eK).map (·.terms.map (·.1)) == some [1/2]
#guard (match toXY e with | some p => decide (p.kind = .g0) && p.n == 2 | none => false)
/-- G0's own answer on `toXY e_t`'s problem, with the producer's stored parts and certificate. -/
def g0Own : String := match toXY e with
  | some p => match pr.g0 p with
    | some (s, c) => tagG (rischG0With (fun _ => some c) (p.toG0 s))
    | none => "no offer"
  | none => "toXY none"
#guard g0Own == "integral"
#guard tagT (Risch.Trig.routeTrig pr pr2 eK) == "base g0 integral"
#guard (Risch.Trig.routeTrig pr pr2 eK).verdict == some true

end G0

namespace Report

def eK : EK := (.exp (.mul (qK (-1/2)) (.log (.add (qK (1)) (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2))))))

def e : Expr := (((Risch.Trig.toTrig eK).map (·.et)).getD (.rat 0))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def pr2 : Producers2 :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

#guard (Risch.Trig.toTrig eK).map (·.q) == some 1
#guard (match toXY e with | some p => decide (p.kind = .g0) && p.n == 2 | none => false)
#guard tagT (Risch.Trig.routeTrig pr pr2 eK) == "base direct report"
#guard (Risch.Trig.routeTrig pr pr2 eK).verdict == none

end Report

namespace Refused

def eK : EK := (.mul (.exp (.mul (qK (-1/2)) (.log (.add (qK (1)) (.mul (.add (.exp (.mul iK xK)) (.neg (.exp (.neg (.mul iK xK))))) (.inv (.mul (qK (2)) iK))))))) (.exp (.mul (qK (-1/2)) (.log (.mul (.add (.exp (.mul iK xK)) (.neg (.exp (.neg (.mul iK xK))))) (.inv (.mul (qK (2)) iK)))))))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def pr2 : Producers2 :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

#guard (Risch.Trig.toTrig eK).isNone
#guard tagT (Risch.Trig.routeTrig pr pr2 eK) == "noRoute"
#guard (Risch.Trig.routeTrig pr pr2 eK).verdict == none

end Refused

end Risch.Trig.TrigPath

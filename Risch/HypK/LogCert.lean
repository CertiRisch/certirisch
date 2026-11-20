import Risch.Hyp.LogSound
import Risch.G0K.Exists

/-!
# ADR 0015 (signed off 2026-11-10, draft v2): log-part certificates over `K` on `y² = P`

L1–L5, verbatim from the ADR's Appendix A (only the namespace changed from the draft's
`Risch.Draft15`). ADR 0013's log certificate (F1–F5) with coefficients in a constant field `K` (in
practice `K = ℚ(√d)`, ADR 0012's `QF d`). The curve `P`, the source and the integrand `A + B·y`
stay rational (ADR 0011's `HypInput`, unchanged); the certificate's `w`, `cⱼ`, `aⱼ`, `bⱼ` live in
`K(x)` and `K`, and the identity is checked in `K(x)` with `P` and `B` read by ADR 0012's `ofQ`.
A realization over `K` extends ADR 0011's `HypRealization` with a ring hom `evK` on `K(x)` that
agrees with `ev` on `ℚ(x)` (`agree`, as ADR 0012's E9).

New, `K`-generic code; nothing in `Risch/Hyp/` (ADRs 0011 and 0013) is edited.
-/

universe u

namespace Risch.HypK

open Risch Risch.G0 Risch.G0K Risch.Hyp
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `d/dx` on `K(x)`. -/
abbrev DK (g : LvlK K 0) : LvlK K 0 := (TowerK.base : TowerK K 0).D g

/-! ## L1–L2: the certificate and its check -/

/-- **L1.** A log term `c·(log u − log σu)`, `u = a + b·y`, with `c ∈ K` and `a, b ∈ K(x)`. -/
structure LogTermK (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  c : K
  a : LvlK K 0
  b : LvlK K 0

/-- **L1.** The certificate: ADR 0013's curve part (`s, t`: a Bézout pair for `P` squarefree,
over `ℚ`), the algebraic part `w ∈ K(x)`, and the log terms. Witnesses only (rule 9c). -/
structure HypLogCertK (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  s : Lvl 0
  t : Lvl 0
  w : LvlK K 0
  logs : List (LogTermK K)

/-- The curve part, as a stage-2a certificate (`checkCurve` reads only `s`, `t`). -/
def HypLogCertK.toCert (c : HypLogCertK K) : HypCert := ⟨c.s, c.t, 0, .sol 0⟩

/-- **L2.** ADR 0013's `logOdd` over `K(x)`: the odd part of `(log u)′ − (log σu)′`, over `y`. -/
def logOddK (P : LvlK K 0) (l : LogTermK K) : LvlK K 0 :=
  2 * (l.a * (DK l.b + l.b * DK P / (2 * P)) - DK l.a * l.b) / (l.a ^ 2 - l.b ^ 2 * P)

/-- **L2.** The checked identity, in `K(x)`, with the rational `P` and `B` read by `ofQ`:
`B = w′ + w·P′/(2P) + Σ c·logOddK`. -/
def checkLogK (inp : HypInput) (c : HypLogCertK K) : Bool :=
  decide (ofQ inp.B = DK c.w + c.w * DK (ofQ inp.P) / (2 * ofQ inp.P) +
    (c.logs.map fun l => LvlK.const l.c * logOddK (ofQ inp.P) l).sum)

/-! ## L3–L4: the answer and the run -/

/-- **L3.** Why the `K` log check refused (it claims nothing). -/
inductive HypKRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | identityFails
  deriving DecidableEq, Repr

/-- **L3.** The answer: ADR 0013's answer when it gives one (stage 2a's, `integralLog`,
`notElementaryLog`), else `integralLogK` from a checked certificate over `K`, else a refusal with
the three reasons. -/
inductive HypKResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : HypBResult inp)
  | integralLogK (c : HypLogCertK K)
      (h : checkCurve inp c.toCert && checkSrcH inp && checkLogK inp c = true)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse) (whyK : HypKRefuse)

/-- **L4.** The run: ADR 0013's `rischHypB` first (unchanged), then the certificate over `K` on
its refusals. -/
def rischHypK (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (inp : HypInput) : HypKResult K inp :=
  match rischHypB prodA prodL inp with
  | .refused why whyLog =>
    match prodK inp with
    | none => .refused why whyLog .noCertificate
    | some c =>
      if hcur : checkCurve inp c.toCert = true then
        if hsrc : checkSrcH inp = true then
          if hl : checkLogK inp c = true then .integralLogK c (by simp [hcur, hsrc, hl])
          else .refused why whyLog .identityFails
        else .refused why whyLog .sourceMismatch
      else .refused why whyLog .notCurve
  | r => .base r

/-! ## L5: realizations over `K`, and the meaning -/

/-- **L5.** A realization over `K`: ADR 0011's (`ev` on `ℚ(x)`, `y`, constants `C`), and a ring
hom `evK` on `K(x)` that agrees with `ev` on `ℚ(x)` (as ADR 0012's E9 `agree`: the problem is
embedded the same way on both sides). -/
structure HypRealizationK (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput)
    (C L : Type u) [Field C] [Field L] [Differential L] [Algebra C L]
    extends HypRealization inp C L where
  evK : LvlK K 0 →+* L
  agree : ∀ g : Lvl 0, evK (ofQ g) = ev g

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **L5.** The log part's value: `Σ evK(c)·((log u)′ − (log σu)′)`. -/
def HypLogCertK.logValK {inp : HypInput} (R : HypRealizationK K inp C L) (c : HypLogCertK K) :
    L :=
  (c.logs.map fun l => R.evK (LvlK.const l.c) *
    (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
      Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum

/-- **D-E2 (HypK)** (ADR 0011 amendment A, signed off 2026-11-20). As HypB's over `K(x)`. -/
structure _root_.Risch.Hyp.EvenPart.HypKFull (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  w : LvlK K 0
  logs : List (LogTermK K)

/-- **D-E2** (amendment A; review M-1). HypB's complete certificate read over `K(x)`: `w` and the
log terms' `a`, `b` by `ofQ`, the rational coefficients cast into `K`. -/
def _root_.Risch.Hyp.EvenPart.HypBFull.toK {inp : HypInput} (f : EvenPart.HypBFull inp) :
    EvenPart.HypKFull K inp :=
  ⟨f.base, ofQ f.w, f.logs.map fun l => ⟨((l.c : ℚ) : K), ofQ l.a, ofQ l.b⟩⟩

/-- **D-E2** (amendment A; review M-1). A HypK answer's complete certificate: on `.base r`
(HypB's answer, reachable from `rischHypK` with stage-2a or `ℚ`-log producers) HypB's, read over
`K(x)`; on `integralLogK` its own. -/
def HypKResult.fullCert {inp : HypInput} : HypKResult K inp → Option (EvenPart.HypKFull K inp)
  | .base r => r.fullCert.map EvenPart.HypBFull.toK
  | .integralLogK c .. => some ⟨EvenPart.baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2** (amendment A). As `HypBFull.val`, with `evK`. -/
noncomputable def _root_.Risch.Hyp.EvenPart.HypKFull.val {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : EvenPart.HypKFull K inp) : L :=
  certVal C R.ev f.base + (R.evK f.w * R.y)′ +
    (f.logs.map fun l => R.evK (LvlK.const l.c) *
      (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
        Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum

/-- **L5** (amended by ADR 0011 amendment A, D-E3, signed off 2026-11-20, in its `integralLogK`
clause). What an answer means: ADR 0013's meaning for its answers; for `integralLogK`, the source
names no generator (`srcVal` reads generators as `0`; as F3's E7 and ADR 0012's E9; review M-1),
and it is the derivative of the complete certificate's antiderivative `∫A + w·y + log part`
(`HypKFull.val`; before amendment A the even part was left as an integrand: `HoldsOdd`).
Refusals claim nothing. -/
def HypKResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : HypKResult K inp → Prop
  | .base r => r.Holds R.toHypRealization
  | .integralLogK c .. =>
      inp.src.hasGen = false ∧ R.srcVal = EvenPart.HypKFull.val R ⟨EvenPart.baseInt inp.A, c.w, c.logs⟩
  | .refused .. => True

/-- L5's body as signed off before amendment A: the even part `A` left as an integrand. Kept for
the equivalence S-E3 (`HypKResult.holds_iff_holdsOdd`) and the proofs. -/
def HypKResult.HoldsOdd {inp : HypInput} (R : HypRealizationK K inp C L) : HypKResult K inp → Prop
  | .base r => r.HoldsOdd R.toHypRealization
  | .integralLogK c .. =>
      inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + (R.evK c.w * R.y)′ + c.logValK R
  | .refused .. => True

end Risch.HypK

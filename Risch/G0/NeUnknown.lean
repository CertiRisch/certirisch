import Risch.G0.Answer
import Risch.G0.Sub.Answer
import Risch.QLog.Headline

/-!
# G0-Q's entry points never answer `unknown`, on any tower

Corollaries of ADR 0007's K1-H (`risch_ne_unknown`, in `v2.0`), signed off by the lead
(2026-11-10). `rischG0With` (ADR 0009) and `rischSubWith` (ADR 0010) either refuse or return
`.answer c hc hs r` with `r` exactly `risch`'s answer on the stored problem
(`rischG0Core_answer`, `rischSubCore_answer`), and `risch` never answers `unknown`. They extend
the third conjunct of `rischG0_correct_logTower` and `rischSub_correct_logTower` from log towers
to every tower, without `hp`, `hT` or `hreg`. In particular ADR 0010's log case (`x = exp X(t)`,
an exp tower) no longer allows `unknown`. Tests: `Test/G0NeUnknown.lean`.
-/

namespace Risch.G0

open Risch Risch.Run

/-- **G0-Q never answers `unknown`** (ADR 0009; corollary of ADR 0007 K1-H), on every tower. -/
theorem rischG0_ne_unknown (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (r : UnknownReason inp.T) :
    rischG0With prod inp ≠ .answer c hc hs (.unknown r) := by
  intro h
  exact Risch.QLog.risch_ne_unknown _ _ r (rischG0Core_answer _ prod inp c hc hs _ h).2.symm

end Risch.G0

namespace Risch.G0.Sub

open Risch Risch.Run Risch.G0

/-- **G0-Q after one first step never answers `unknown`** (ADR 0010; corollary of ADR 0007
K1-H), on every tower, including the log case's exp tower. -/
theorem rischSub_ne_unknown (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (r : UnknownReason inp.T) :
    rischSubWith prod inp ≠ .answer c hc hs (.unknown r) := by
  intro h
  exact Risch.QLog.risch_ne_unknown _ _ r (rischSubCore_answer _ prod inp c hc hs _ h).2.symm

end Risch.G0.Sub

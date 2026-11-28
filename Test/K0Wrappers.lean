import Risch.K0.Wrappers

/-!
# ADR 0057 K0-2b: each wrapper has the pinned ℚ statement's type

`Risch.K0.Wrap.X` is proved from the generic `Risch.GC.K.X`; this file checks that its type is
the pinned theorem's (G5's for `checkPrin_complete`), so the ℚ statements are instances of the
generic ones (ADR 0057 decision (1) on v1). Negative control: `scripts/test_k0_wrappers.py`.
Debt 21 S3 (2026-11-27): the 21 other pinned ℚ theorems (ADR 0025, ADR 0029) are proved from the
generic ones in place, so their `Risch.K0.Wrap` copies and the equations here are gone;
`Test/K0WrapperDeps.lean`'s `#check_div_wrappers` requires each of them to be in its scope.
-/

example : type_of% @Risch.K0.Wrap.checkPrin_complete = type_of% @Risch.G5.checkPrin_complete := rfl

import Risch.K0.Wrappers

/-!
# ADR 0057 K0-2b: each wrapper has the pinned ℚ statement's type

`Risch.K0.Wrap.X` is proved from the generic `Risch.GC.K.X`; this file checks that its type is
the pinned `Risch.GC.X`'s (G5's for `checkPrin_complete`), so the ℚ statements are instances of the
generic ones (ADR 0057 decision (1) on v1). Negative control: `scripts/test_k0_wrappers.py`.
-/

example : type_of% @Risch.K0.Wrap.mem_span_of_checkMaxAt = type_of% @Risch.GC.mem_span_of_checkMaxAt := rfl
example : type_of% @Risch.K0.Wrap.span_eq_integralClosure = type_of% @Risch.GC.span_eq_integralClosure := rfl
example : type_of% @Risch.K0.Wrap.irreducible_atInf = type_of% @Risch.GC.irreducible_atInf := rfl
example : type_of% @Risch.K0.Wrap.atInf_equiv = type_of% @Risch.GC.atInf_equiv := rfl
example : type_of% @Risch.K0.Wrap.exists_expansion = type_of% @Risch.GC.exists_expansion := rfl
example : type_of% @Risch.K0.Wrap.place_ideal = type_of% @Risch.GC.place_ideal := rfl
example : type_of% @Risch.K0.Wrap.fibre_complete = type_of% @Risch.GC.fibre_complete := rfl
example : type_of% @Risch.K0.Wrap.fibre_complete_atInf = type_of% @Risch.GC.fibre_complete_atInf := rfl
example : type_of% @Risch.K0.Wrap.wdiv_exists = type_of% @Risch.GC.wdiv_exists := rfl
example : type_of% @Risch.K0.Wrap.val_bridge = type_of% @Risch.GC.val_bridge := rfl
example : type_of% @Risch.K0.Wrap.val_bridge_inf = type_of% @Risch.GC.val_bridge_inf := rfl
example : type_of% @Risch.K0.Wrap.L_basis = type_of% @Risch.GC.L_basis := rfl
example : type_of% @Risch.K0.Wrap.L_eq_bot = type_of% @Risch.GC.L_eq_bot := rfl
example : type_of% @Risch.K0.Wrap.prin_sound = type_of% @Risch.GC.prin_sound := rfl
example : type_of% @Risch.K0.Wrap.reduced_of_check = type_of% @Risch.GC.reduced_of_check := rfl
example : type_of% @Risch.K0.Wrap.reduced_unique = type_of% @Risch.GC.reduced_unique := rfl
example : type_of% @Risch.K0.Wrap.reduced_principal = type_of% @Risch.GC.reduced_principal := rfl
example : type_of% @Risch.K0.Wrap.constField_eq_rat = type_of% @Risch.GC.constField_eq_rat := rfl
example : type_of% @Risch.K0.Wrap.constField_of_checkFibre = type_of% @Risch.GC.constField_of_checkFibre := rfl
example : type_of% @Risch.K0.Wrap.constField_of_checkFibre_inf = type_of% @Risch.GC.constField_of_checkFibre_inf := rfl
example : type_of% @Risch.K0.Wrap.phiInf_unique' = type_of% @Risch.GC.phiInf_unique := rfl
example : type_of% @Risch.K0.Wrap.checkPrin_complete = type_of% @Risch.G5.checkPrin_complete := rfl

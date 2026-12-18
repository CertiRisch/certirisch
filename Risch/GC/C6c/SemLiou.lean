import Risch.GC.C6c.SemLiouEmb

/-!
# ADR 0065 C6c-6: S5 `const_of_order_zeroC` and S6 `elementary_iff_of_residueFree_C` (C6-6)

Statements verbatim from the signed-off draft v2 (§28.19).

* **S5** (`hcomplete` for class C): GI's closing step `GReal.mem_range_of_embeddings` on C6-3's realization `toGC`,
  with embeddings over every point from `SemLiouEmb` (`mem_range_of_NN`: C2's fibres at algebraic points and at
  infinity, Hensel places at transcendental points). The acceptance certificate is not read: Round 2's bases (total on
  `CHyp` curves) carry the fibres.
* **S6**: `residueFree_of_family` over every `DPlace`, with S5 as completeness (class P's
  `elementary_iff_of_residueFree_P` pattern).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

/-- `gin inp` has the same curve. -/
local instance factGinSL {inp : AlgInput} [h : Fact (Irreducible inp.C.toPolyK)] :
    Fact (Irreducible (M1.gin inp).C.toPolyK) := h

section Semantic

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **C6c-6-S5 `const_of_order_zeroC`** (`hcomplete` for class C). On a curve with a checked acceptance certificate,
an element of a realization with order `0` at every `DPlace` is a constant. (Embeddings over every `α ∈ Ck`: Hensel
over `α` off the discriminant, `embOver_fibre` on C2's fibre over `α`'s minimal polynomial, and on C2's fibre over `x`
on `C.atInf`; then `GReal.mem_range_of_embeddings`.) -/
theorem const_of_order_zeroC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (R : AlgReal inp Ck L) (w : L) (hw : w ≠ 0) (hord : ∀ p : DPlace Ck L, (p.φ w).order = 0) : w′ = 0 := by
  obtain ⟨k, hk⟩ := mem_range_of_NN (toGC R hC) hC.hn hC.hl w fun p => Or.inr (by rw [hord p])
  rw [← hk]
  exact R.const k

/-- **C6c-6-S6 `elementary_iff_of_residueFree_C`** (C6-6; P4-S4 for class C). If `g dx` has zero residue at every
`DPlace`, `g` has an elementary integral (new constants allowed) iff it has an antiderivative in `L`. -/
theorem elementary_iff_of_residueFree_C [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  constructor
  · intro he
    have hcomplete : ∀ w : L, w ≠ 0 → (∀ p : DPlace Ck L, True → (p.φ w).order = 0) → w′ = 0 :=
      fun w hw hord => const_of_order_zeroC hC hA R w hw fun p => hord p trivial
    exact residueFree_of_family (fun _ => True) R.const R.constants hcomplete (fun p _ => h0 p) he
  · rintro ⟨v, hv⟩
    exact (Risch.hasElementaryIntegral_of_eq_deriv hv).anyConstants

end Semantic

end Risch.GC.C6c

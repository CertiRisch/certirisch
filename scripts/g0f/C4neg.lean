/-! C4neg (ADR 0031 v3, re-review N-2): the implication of C4 for the forgery `icN`. It is false
(C1, C2), so this file must **not** compile; it is run appended to Appendix A and must exit 1. -/
namespace Risch.G0F.Ctl
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
theorem weak_imp_strong_forged (R : G0FRealization I7 C L) (h : CertHoldsW R fa icN) :
    CertHolds R fa icN := by
  obtain ⟨hF, ρ, hX, hE⟩ := h
  refine ⟨hF, ρ, hX, ?_, hE⟩
  have hX' : ρ (xx ^ 2) = R.ev xx := hX
  rw [hE, certVal_N R ρ hX']
  show ρ (3 * xx) = _
  rw [map_mul, map_ofNat]
end Risch.G0F.Ctl

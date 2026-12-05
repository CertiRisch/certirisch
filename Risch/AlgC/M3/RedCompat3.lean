import Risch.AlgC.M3.InfDatum
import Risch.JacK.NewtonPoly
import Risch.JacK.RedPoly

/-!
# ADR 0060 draft v5 (§11f), Appendix A part 4: the infinity datum's reduction contract

§11e, option (1) (lead, 2026-12-04): D-S1 at the points at infinity is proved on the auxiliary curve
`wᵍ = rev f(t)` (`t = 1/x`, `w = z₀`). Each side (`𝕂`, `𝓀[𝕂]`) reads its own datum through M3-S13; what
ties the two sides together is that the datum's discrete data commute with reduction: the exponents of
`z = y^a/x^b`, the ramification `e`, and the root polynomial `R` (integral, reducing to the reduced
datum's `R`). M3-D35 states this; M3-S14 is K1's producer meeting it. A class-P producer supplies its own
M3-S14 alongside its M3-S13K1.

`RedCompat` alone accepts degenerate pairs (both `R = 0`); the contract is M3-S13 on each side **and**
M3-D35, and M3-S13's count `e·deg R = n` rejects them (`redCompat_zero_R`, `spec_rejects_zero_R`).
`p ∤ n` is not part of M3-D35: it is what M3-S13K1 needs on the reduced side.
-/

namespace Risch.AlgC.M3

open Polynomial Risch.JacK Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **M3-D35 (`InfDatum.RedCompat`).** A datum over `𝕂` and one over the residue field `𝓀[𝕂]` are
compatible with reduction: the same exponents `a`, `b` of `z = y^a/x^b`, the same ramification `e`, and the
root polynomial `R` is integral and reduces to the reduced datum's. (The branches are not compared: each side
reads its own through M3-S13.) -/
def InfDatum.RedCompat (D : InfDatum 𝕂) (D' : InfDatum 𝓀[𝕂]) : Prop :=
  D'.a = D.a ∧ D'.b = D.b ∧ D'.e = D.e ∧ IntPoly D.R ∧ redP D.R = D'.R

/-- **M3-S14 (`infDatumK1_redCompat`, cyclic-specific).** For `F` with unit leading coefficient (no
integrality of `F` is needed: `redP` keeps `deg F` and `lc`, and `R` reads nothing else), K1's producer at `F` and at its reduction `F̄` are compatible with reduction. -/
theorem infDatumK1_redCompat (n : ℕ) (F : 𝕂[X]) (hlc : ‖F.leadingCoeff‖ = 1) :
    (infDatumK1 n F).RedCompat (infDatumK1 n (redP F)) := by
  classical
  have hlc0 : F.leadingCoeff ≠ 0 := fun h => by rw [h, norm_zero] at hlc; exact zero_ne_one hlc
  have hF0 : F ≠ 0 := fun h => hlc0 (by rw [h, leadingCoeff_zero])
  have rd0 : rd (0 : 𝕂) = 0 := by simpa using rd_natCast (p := p) 0
  have hlcr : rd F.leadingCoeff ≠ 0 := fun h => by
    rw [rd_eq_zero_iff hlc.le, hlc] at h; exact lt_irrefl _ h
  have hd : (redP F).natDegree = F.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_redP, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk), rd0]
    · rw [coeff_redP]; exact hlcr
  have hl : (redP F).leadingCoeff = rd F.leadingCoeff := by
    rw [leadingCoeff, hd, coeff_redP]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (zExpK1 n (redP F).natDegree).1 = (zExpK1 n F.natDegree).1; rw [hd]
  · show (zExpK1 n (redP F).natDegree).2 = (zExpK1 n F.natDegree).2; rw [hd]
  · show n / Nat.gcd n (redP F).natDegree = n / Nat.gcd n F.natDegree; rw [hd]
  · intro k
    show ‖(X ^ Nat.gcd n F.natDegree - C F.leadingCoeff : 𝕂[X]).coeff k‖ ≤ 1
    rw [coeff_sub, coeff_X_pow, coeff_C]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hlc]
  · ext k
    show (redP (X ^ Nat.gcd n F.natDegree - C F.leadingCoeff)).coeff k =
      (X ^ Nat.gcd n (redP F).natDegree - C (redP F).leadingCoeff : 𝓀[𝕂][X]).coeff k
    rw [coeff_redP, hd, hl, coeff_sub, coeff_sub, coeff_X_pow, coeff_X_pow, coeff_C, coeff_C]
    have h1 : ‖(if k = Nat.gcd n F.natDegree then (1 : 𝕂) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖(if k = 0 then F.leadingCoeff else 0)‖ ≤ 1 := by split_ifs <;> simp [hlc]
    rw [rd_sub h1 h2]
    congr 1
    · split_ifs
      · exact rd_one
      · exact rd0
    · split_ifs
      · rfl
      · exact rd0

end Risch.AlgC.M3

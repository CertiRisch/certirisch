import Risch.K0.DivToK
import Risch.GC.Div.G4b

/-!
# ADR 0029 stage G4c: the exact constant field (Amendment 1, signed off 2026-11-15)

A rational place certifies that the constant field of `FF C` is exactly `ℚ` (D-S10), with its
certificate forms at a finite fibre (D-S11) and at the fibre at infinity (D-S12). Proof: an element
algebraic over `ℚ` has no poles; G4b's residue lemma gives `q` with `v_A(z − q) < 1`; a nonzero
algebraic `w` has `v_A(w) = 1`, since `w⁻¹` is algebraic too.
-/

namespace Risch.GC

open Polynomial CompPoly IsDedekindDomain

section

variable {D : Curve} [Fact (Irreducible D.toPolyK)]

end

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **D-S10 (G4c).** A rational place certifies that the constant field of `FF C` is exactly `ℚ`:
every element algebraic over `ℚ` is a rational constant. -/
theorem constField_eq_rat (A : Place C) (hA : Place.IsRational C A) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  obtain ⟨q, hq⟩ := Risch.GC.K.constField_eq_rat C A ((Risch.K0.Wrap.isRational_iff C A).2 hA) z
    (Risch.K0.Wrap.isAlgebraic_conv hz)
  exact ⟨q, hq.trans (by simp only [eq_ratCast])⟩

/-- **D-S11 (G4c).** The certificate form: a checked fibre (maximal basis) with a witnessed place of
residue degree 1 (`deg μ = 1`). -/
theorem constField_of_checkFibre (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  rw [Risch.GC.K.checkFibre_toK] at h
  have hdeg' : ((Risch.GC.K.FibreW.toK fw).places.get
      (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i)).μ.natDegree = 1 := by
    rw [Risch.K0.Wrap.get_toK]; exact hdeg
  obtain ⟨q, hq⟩ := Risch.GC.K.constField_of_checkFibre (S := Risch.GC.K.irrQZ) C B mc hB _ h _ hdeg' z
    (Risch.K0.Wrap.isAlgebraic_conv hz)
  exact ⟨q, hq.trans (by simp only [eq_ratCast])⟩

/-- **D-S12 (G4c).** The certificate form at infinity: the fibre at infinity, checked against a basis
checked by `checkMaxAt` on `C.atInf`, with a witnessed place of residue degree 1. -/
theorem constField_of_checkFibre_inf (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMaxAt C.atInf Bi mci = true) (fw : FibreW) (hπ : fw.π = pX)
    (h : checkFibre C.atInf Bi fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  rw [Risch.GC.K.checkFibre_toK] at h
  have hdeg' : ((Risch.GC.K.FibreW.toK fw).places.get
      (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i)).μ.natDegree = 1 := by
    rw [Risch.K0.Wrap.get_toK]; exact hdeg
  obtain ⟨q, hq⟩ := Risch.GC.K.constField_of_checkFibre_inf (S := Risch.GC.K.irrQZ) C Bi mci hBi _
    (by show fw.π = _; rw [hπ]; rfl) h _ hdeg' z (Risch.K0.Wrap.isAlgebraic_conv hz)
  exact ⟨q, hq.trans (by simp only [eq_ratCast])⟩

end Risch.GC

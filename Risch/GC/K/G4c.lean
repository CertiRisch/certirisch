import Risch.GC.K.G4b
import Risch.GC.K.Sep

/-!
# ADR 0029 stage G4c: the exact constant field (Amendment 1, signed off 2026-11-15)

A rational place certifies that the constant field of `FF C` is exactly `K` (D-S10), with its
certificate forms at a finite fibre (D-S11) and at the fibre at infinity (D-S12). Proof: an element
algebraic over `K` has no poles; G4b's residue lemma gives `q` with `v_A(z − q) < 1`; a nonzero
algebraic `w` has `v_A(w) = 1`, since `w⁻¹` is algebraic too.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly IsDedekindDomain

section

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]

/-- Integral over `K` gives integral over `K[x]`. -/
lemma isIntegral_polyQ {z : FF D} (hz : IsIntegral K z) : IsIntegral (Polynomial K) z := by
  obtain ⟨p, hpm, hp⟩ := hz
  refine ⟨p.map Polynomial.C, hpm.map _, ?_⟩
  rw [eval₂_map]
  have : (algebraMap (Polynomial K) (FF D)).comp Polynomial.C = algebraMap K (FF D) :=
    RingHom.ext fun a => by
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq (R := K), ← IsScalarTower.algebraMap_apply]
  rw [this]; exact hp

lemma val_le_one_of_isIntegral_rat (v : HeightOneSpectrum (OC D)) {z : FF D} (hz : IsIntegral K z) :
    v.valuation (FF D) z ≤ 1 :=
  v.valuation_le_one (K := FF D) (⟨z, isIntegral_polyQ hz⟩ : OC D)

end

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

lemma isIntegral_phiInf {z : FF C} (hz : IsIntegral K z) : IsIntegral K (phiInf C z) := by
  obtain ⟨p, hpm, hp⟩ := hz
  refine ⟨p, hpm, ?_⟩
  have := congrArg (phiInf C : FF C →+* FF C.atInf) hp
  rw [map_zero, hom_eval₂] at this
  rwa [show (phiInf C : FF C →+* FF C.atInf).comp (algebraMap K (FF C)) = algebraMap K (FF C.atInf) from
    RingHom.ext fun a => phiInf_const C a] at this

/-- An element algebraic over `K` has no poles. -/
lemma Place.val_le_one_of_isAlgebraic (p : Place C) {z : FF C} (hz : IsAlgebraic K z) : Place.val C p z ≤ 1 := by
  cases p with
  | inl v => exact val_le_one_of_isIntegral_rat v hz.isIntegral
  | inr w => exact val_le_one_of_isIntegral_rat w.1 (isIntegral_phiInf C hz.isIntegral)

/-- **D-S10 (G4c).** A rational place certifies that the constant field of `FF C` is exactly `K`:
every element algebraic over `K` is a rational constant. -/
theorem constField_eq_rat (A : Place C) (hA : Place.IsRational C A) (z : FF C) (hz : IsAlgebraic K z) :
    ∃ q : K, z = algebraMap K (FF C) q := by
  obtain ⟨q, hq⟩ := Place.exists_rat_sub_lt_one C A hA z (Place.val_le_one_of_isAlgebraic C A hz)
  refine ⟨q, ?_⟩
  by_contra hne
  set w := z - algebraMap K (FF C) q
  have hw : w ≠ 0 := sub_ne_zero.2 hne
  have halg : IsAlgebraic K w := hz.sub (isAlgebraic_algebraMap q)
  have h1 := Place.val_le_one_of_isAlgebraic C A halg.inv
  rw [Place.val_inv] at h1
  have hx0 : Place.val C A w ≠ 0 := by
    cases A with
    | inl v => exact (Valuation.ne_zero_iff _).2 hw
    | inr v => exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hw)
  have : (1 : WithZero (Multiplicative ℤ)) < 1 :=
    calc (1 : WithZero (Multiplicative ℤ)) = Place.val C A w * (Place.val C A w)⁻¹ := (mul_inv_cancel₀ hx0).symm
      _ ≤ Place.val C A w * 1 := mul_le_mul' le_rfl h1
      _ = Place.val C A w := mul_one _
      _ < 1 := hq
  exact lt_irrefl _ this

/-- **D-S11 (G4c).** The certificate form: a checked fibre (maximal basis) with a witnessed place of
residue degree 1 (`deg μ = 1`). -/
theorem constField_of_checkFibre (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true)
    (fw : (FibreWK K W)) (h : checkFibreK S C B fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic K z) :
    ∃ q : K, z = algebraMap K (FF C) q := by
  obtain ⟨v, ε, hε, -, -, hbr, -⟩ := fibre_place B mc (checkMaxAt_basis (checkMaxAt_of_checkMax hB)) fw h i
  have pcw := placeCheck_of ((checkFibre_spec h).1 _ (List.get_mem _ i))
  have : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) := ⟨S.sound _ _ pcw.μIrr⟩
  rw [CPolynomial.natDegree_toPoly] at hdeg
  exact constField_eq_rat C (.inl v) (rational_of_deg_one (monic_of_lc pcw.μlc) hdeg hε v hbr) z hz

/-- **D-S12 (G4c).** The certificate form at infinity: the fibre at infinity, checked against a basis
checked by `checkMaxAt` on `C.atInf`, with a witnessed place of residue degree 1. -/
theorem constField_of_checkFibre_inf (Bi : OrderBasis K) (mci : MaxCert K)
    (hBi : checkMaxAt C.atInf Bi mci = true) (fw : (FibreWK K W)) (hπ : fw.π = pXK)
    (h : checkFibreK S C.atInf Bi fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic K z) :
    ∃ q : K, z = algebraMap K (FF C) q := by
  obtain ⟨v, ε, hε, -, -, hbr, hmem⟩ := fibre_place Bi mci (checkMaxAt_basis hBi) fw h i
  have hX : algebraMap (Polynomial K) (OC C.atInf) Polynomial.X ∈ v.asIdeal := by
    rwa [hπ, pXK, CPolynomial.X_toPoly] at hmem
  have pcw := placeCheck_of ((checkFibre_spec h).1 _ (List.get_mem _ i))
  have : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) := ⟨S.sound _ _ pcw.μIrr⟩
  rw [CPolynomial.natDegree_toPoly] at hdeg
  exact constField_eq_rat C (.inr ⟨v, hX⟩) (rational_of_deg_one (monic_of_lc pcw.μlc) hdeg hε v hbr) z hz

end Risch.GC.K

import Risch.G5.XMults

/-!
# ADR 0038 P4, part 2: the base point `A`

`A` is a listed rational unramified place (`baseOK`): its witness has `μ = X − r` (monic of
degree 1), `x_A = α(r)`, `y_A = ys₀(r)` (`ratPt`); its fibre's `π` is `X − x_A`
(`pi_base`), and `ord_A(x − x_A) = 1` (`val_base`, from P3e).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW}

/-- A monic witness of degree `1` is `X − r` with `r = ratPt`'s root. -/
lemma mu_eq_of_deg_one (hm : (CPolynomial.toPoly w.μ).Monic) (hd : w.μ.natDegree = 1) :
    CPolynomial.toPoly w.μ = X - Polynomial.C (-(w.μ.coeff 0) / w.μ.coeff 1) := by
  have hd' : (CPolynomial.toPoly w.μ).natDegree = 1 := by rw [← CPolynomial.natDegree_toPoly]; exact hd
  have h1 : w.μ.coeff 1 = 1 := by
    rw [CPolynomial.coeff_toPoly, ← hd']; exact hm.coeff_natDegree
  rw [h1, div_one, sub_eq_add_neg, ← Polynomial.C_neg, neg_neg, CPolynomial.coeff_toPoly]
  exact hm.eq_X_add_C hd'

/-- The evaluation of the residue field at the rational root of a degree-`1` `μ`. -/
noncomputable def evR (w : PlaceW) (hμ : CPolynomial.toPoly w.μ = X - Polynomial.C (-(w.μ.coeff 0) / w.μ.coeff 1)) :
    Kμ w.μ →+* ℚ :=
  AdjoinRoot.lift (RingHom.id ℚ) (-(w.μ.coeff 0) / w.μ.coeff 1) (by rw [hμ]; simp)

lemma evR_ev (hμ : CPolynomial.toPoly w.μ = X - Polynomial.C (-(w.μ.coeff 0) / w.μ.coeff 1)) (a : PQ) :
    evR w hμ (ev w.μ a) = (CPolynomial.toPoly a).eval (-(w.μ.coeff 0) / w.μ.coeff 1) := by
  rw [ev_apply]
  unfold evR
  rw [AdjoinRoot.lift_mk, Polynomial.eval₂_id]

/-- **The base fibre's `π` is `X − x_A`.** -/
lemma pi_base (pc : PlaceCheck C B π w) (hd : w.μ.natDegree = 1) :
    CPolynomial.toPoly π = X - Polynomial.C (ratPt w).1 := by
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμ := mu_eq_of_deg_one hμm hd
  have hπirr := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
  have hπm := monic_of_checkIrrQZ pc.πIrr
  have hroot : (CPolynomial.toPoly π).IsRoot (ratPt w).1 := by
    have h0 := congrArg (evR w hμ) (ev2_pi hμm pc.α_root)
    rw [lift_ev2, evR_ev, map_zero] at h0
    have hr : (ratPt w).1 = (CPolynomial.toPoly w.α).eval (-(w.μ.coeff 0) / w.μ.coeff 1) := by
      rw [← CPolynomial.eval_toPoly]; rfl
    rw [IsRoot, ← h0, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id, hr]
  generalize (ratPt w).1 = xA at hroot ⊢
  have hdvd : X - Polynomial.C xA ∣ CPolynomial.toPoly π := dvd_iff_isRoot.2 hroot
  generalize CPolynomial.toPoly π = P at hdvd hπirr hπm ⊢
  exact (eq_of_monic_of_associated (monic_X_sub_C _) hπm
    (associated_of_dvd_dvd hdvd ((irreducible_X_sub_C xA).dvd_symm hπirr hdvd))).symm

/-- **`ord_A(x − x_A) = 1`** at the base place (P3e with `π_A = X − x_A`). -/
lemma val_base_of {Bi : OrderBasis} {mci : MaxCert} {s : WSupp} (hsupp : SuppFacts C B mc Bi mci s)
    {fw : FibreW} (hfw : fw ∈ s.fins) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (OC C))
    (hw : PlaceIs C w v.asIdeal) (hd : w.μ.natDegree = 1) (he : w.e = 1) :
    Place.val C (.inl v) (xF C - algebraMap (RatFunc ℚ) (FF C) (RatFunc.C (ratPt w).1)) =
      WithZero.exp (-1) := by
  obtain ⟨-, -, pc⟩ := placeCheck_of_supp_of C B mc Bi mci s hsupp fw hfw w hwf
  have h := val_piHat_of C B mc Bi mci s hsupp fw hfw w hwf v hw
  rw [piHat_of_monic _ (monic_of_checkIrrQZ pc.πIrr), pi_base pc hd, he] at h
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) (X - Polynomial.C (ratPt w).1) =
      RatFunc.X - RatFunc.C (ratPt w).1 := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h1, Nat.cast_one] at h
  rw [xF, ← map_sub, h]

lemma val_base {Bi : OrderBasis} {mci : MaxCert} {s : WSupp} (hsupp : checkSupp C B mc Bi mci s = true)
    {fw : FibreW} (hfw : fw ∈ s.fins) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (OC C))
    (hw : PlaceIs C w v.asIdeal) (hd : w.μ.natDegree = 1) (he : w.e = 1) :
    Place.val C (.inl v) (xF C - algebraMap (RatFunc ℚ) (FF C) (RatFunc.C (ratPt w).1)) =
      WithZero.exp (-1) := by
  classical
  exact val_base_of (hsupp := checkSupp_facts _ hsupp) (Bi := Bi) (mci := mci) (s := s) (fw := fw) (hfw := hfw) (hwf := hwf) (v := v) (hw := hw) (hd := hd) (he := he)

end Risch.G5

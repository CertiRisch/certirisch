import Risch.G5.K.XMults

/-!
# K0-3: ADR 0038 P4 part 2 over `K`: the base point `A`

`A` is a listed rational unramified place (`baseOK`): its witness has `μ = X − r` (monic of
degree 1), `x_A = α(r)`, `y_A = ys₀(r)` (`ratPt`); its fibre's `π` is `X − x_A`
(`pi_baseK`), and `ord_A(x − x_A) = 1` (`val_base_ofK`, from P3e). Over `K` (port5.py): `evR` is the
evaluation `Kμ w.μ →+* K` at the root in `K` (no external map); `pi_baseK` uses Appendix D.5's
`lift_ev2K` with `evR_compK` (`evR` is the identity on `K`). `main`'s `val_base` (the `checkSupp` form)
is not reached by scope (a) and is not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} (D : DegOnePrimeSystem K)

open Polynomial IsDedekindDomain CompPoly

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} {π : (Poly K)}
  {w : (PlaceWK K W)}

/-- A monic witness of degree `1` is `X − r` with `r = ratPt`'s root. -/
lemma mu_eq_of_deg_oneK (hm : (CPolynomial.toPoly w.μ).Monic) (hd : w.μ.natDegree = 1) :
    CPolynomial.toPoly w.μ = X - Polynomial.C (-(w.μ.coeff 0) / w.μ.coeff 1) := by
  have hd' : (CPolynomial.toPoly w.μ).natDegree = 1 := by rw [← CPolynomial.natDegree_toPoly]; exact hd
  have h1 : w.μ.coeff 1 = 1 := by
    rw [CPolynomial.coeff_toPoly, ← hd']; exact hm.coeff_natDegree
  rw [h1, div_one, sub_eq_add_neg, ← Polynomial.C_neg, neg_neg, CPolynomial.coeff_toPoly]
  exact hm.eq_X_add_C hd'

/-- The evaluation of the residue field at the rational root of a degree-`1` `μ`. -/
noncomputable def evR (w : (PlaceWK K W)) (hμ : CPolynomial.toPoly w.μ = X - Polynomial.C (-(w.μ.coeff 0) / w.μ.coeff 1)) :
    Risch.GC.K.Kμ w.μ →+* K :=
  AdjoinRoot.lift (RingHom.id K) (-(w.μ.coeff 0) / w.μ.coeff 1) (by rw [hμ]; simp)

lemma evR_evK (hμ : CPolynomial.toPoly w.μ = X - Polynomial.C (-(w.μ.coeff 0) / w.μ.coeff 1)) (a : (Poly K)) :
    evR w hμ (Risch.GC.K.ev w.μ a) = (CPolynomial.toPoly a).eval (-(w.μ.coeff 0) / w.μ.coeff 1) := by
  rw [Risch.GC.K.ev_apply]
  unfold evR
  rw [AdjoinRoot.lift_mk, Polynomial.eval₂_id]

/-- `evR` is the identity on `K`. -/
lemma evR_compK (hμ : CPolynomial.toPoly w.μ = X - Polynomial.C (-(w.μ.coeff 0) / w.μ.coeff 1)) :
    (evR w hμ).comp (algebraMap K (Risch.GC.K.Kμ w.μ)) = RingHom.id K := by
  ext a
  rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, evR, AdjoinRoot.lift_of, RingHom.id_apply]

/-- **The base fibre's `π` is `X − x_A`.** -/
lemma pi_baseK (pc : Risch.GC.K.PlaceCheck S C B π w) (hd : w.μ.natDegree = 1) :
    CPolynomial.toPoly π = X - Polynomial.C (ratPtK w).1 := by
  have hμm := monic_of_lc pc.μlc
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμ := mu_eq_of_deg_oneK hμm hd
  have hπirr := S.sound _ _ pc.πIrr
  have hπm := monic_of_lc pc.πlc
  have hroot : (CPolynomial.toPoly π).IsRoot (ratPtK w).1 := by
    have h0 := congrArg (evR w hμ) (Risch.GC.K.ev2_pi hμm pc.α_root)
    rw [lift_ev2K, evR_compK, evR_evK, map_zero] at h0
    have hr : (ratPtK w).1 = (CPolynomial.toPoly w.α).eval (-(w.μ.coeff 0) / w.μ.coeff 1) := by
      rw [← CPolynomial.eval_toPoly]; rfl
    rw [IsRoot, ← h0, Polynomial.eval₂_id, hr]
  generalize (ratPtK w).1 = xA at hroot ⊢
  have hdvd : X - Polynomial.C xA ∣ CPolynomial.toPoly π := dvd_iff_isRoot.2 hroot
  generalize CPolynomial.toPoly π = P at hdvd hπirr hπm ⊢
  exact (eq_of_monic_of_associated (monic_X_sub_C _) hπm
    (associated_of_dvd_dvd hdvd ((irreducible_X_sub_C xA).dvd_symm hπirr hdvd))).symm

/-- **`ord_A(x − x_A) = 1`** at the base place (P3e with `π_A = X − x_A`). -/
lemma val_base_ofK {Bi : OrderBasis K} {mci : MaxCert K} {s : (WSuppK K W)} (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {fw : (FibreWK K W)} (hfw : fw ∈ s.fins) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hw : Risch.GC.K.PlaceIs C w v.asIdeal) (hd : w.μ.natDegree = 1) (he : w.e = 1) :
    Risch.GC.K.Place.val C (.inl v) (xF C - algebraMap (RatFunc K) (FF C) (RatFunc.C (ratPtK w).1)) =
      WithZero.exp (-1) := by
  obtain ⟨-, -, pc⟩ := placeCheck_of_supp_ofK C B mc Bi mci s hsupp fw hfw w hwf
  have h := val_piHat_ofK C B mc Bi mci s hsupp fw hfw w hwf v hw
  rw [piHat_of_monicK _ (monic_of_lc pc.πlc), pi_baseK pc hd, he] at h
  have h1 : algebraMap K[X] (RatFunc K) (X - Polynomial.C (ratPtK w).1) =
      RatFunc.X - RatFunc.C (ratPtK w).1 := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h1, Nat.cast_one] at h
  rw [xF, ← map_sub, h]

end Risch.G5.K

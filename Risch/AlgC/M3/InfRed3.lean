import Risch.AlgC.M3.InfMatch3
import Risch.AlgC.M3.InfRows3
import Risch.AlgC.M3.InfSep3
import Risch.AlgC.M2.RB.OrdKGeoC

/-!
# ADR 0060 stage S5a: the reduced points at infinity and the witnesses' `θ̄` (§11q, `sound_port.md` (W))

**Cyclic-specific.** At a good prime with `HintInfK`:
* `oEv_modByMonic`, `oEv_thetaBar`: `ordRedK3`'s `θ̄_w` (computed from the lifted witness) evaluated at `rd τ`, `τ` a
  root of `μ^σ`, is the reduction of `θ_w^σ(τ)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued Risch.AlgC.M1 Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgIR3 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

omit [CharZero K] in
/-- `oEv` at a root of a monic `μ̄` ignores reduction mod `μ̄`. -/
lemma oEv_modByMonic (μ a : PF R.p) (hμ : (CPolynomial.toPoly μ).Monic) (t : 𝓀[𝕂]) (ht : oEv t μ = 0) :
    oEv t (a.modByMonic μ) = oEv t a := by
  rw [oEv_apply, oEv_apply, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ ((CPolynomial.monic_toPoly_iff _).mpr hμ)]
  have h := Polynomial.modByMonic_add_div (CPolynomial.toPoly a) (CPolynomial.toPoly μ)
  conv_rhs => rw [← h]
  rw [eval₂_add, eval₂_mul, show (CPolynomial.toPoly μ).eval₂ (algebraMap (ZMod R.p) 𝓀[𝕂]) t = 0 by
    rw [← oEv_apply]; exact ht, zero_mul, add_zero]

include hR

/-- **`θ̄_w` at `rd τ` is the reduction of `θ_w^σ(τ)`** (`θ_w = ys[r']ᵉ·cinv^{r'}`), for a root `τ` of `μ^σ`. -/
lemma oEv_thetaBar (e r' : ℕ) (pw : PlaceWK K W) (hμm : (CPolynomial.toPoly pw.μ).Monic)
    (hμi : polyIntK R pw.μ = true) (hci : polyIntK R pw.cinv = true) (hyi : polyIntK R (lget pw.ys r') = true)
    (hlen : r' < pw.ys.length) (τ : 𝕂) (hτ : (CPolynomial.toPoly pw.μ).eval₂ (embσ σ₀) τ = 0) :
    oEv (Risch.JacK.rd τ) (thetaW e r' (oRedP R.p (liftP R pw.μ)) (oRedP R.p (liftP R pw.cinv))
        ((pw.ys.map (liftP R)).map (oRedP R.p))) =
      Risch.JacK.rd ((CPolynomial.toPoly (lget pw.ys r' ^ e * pw.cinv ^ r')).eval₂ (embσ σ₀) τ) := by
  have hτ1 : ‖τ‖ ≤ 1 := norm_le_one_of_rootσ R hR pw.μ hμm hμi τ hτ
  have hμb := (oRedP_liftP_monic R hR _ hμm).1
  have hroot : oEv (Risch.JacK.rd τ) (oRedP R.p (liftP R pw.μ)) = 0 := by
    rw [oEv_oRedPK R hR _ hμi, ← rd_aevalσ R hR _ hμi τ hτ1, hτ, Risch.G5.K.rd_zeroK]
  have hy1 : ‖(CPolynomial.toPoly (lget pw.ys r')).eval₂ (embσ σ₀) τ‖ ≤ 1 := norm_eval₂_le_oneσ R hR _ hyi τ hτ1
  have hc1 : ‖(CPolynomial.toPoly pw.cinv).eval₂ (embσ σ₀) τ‖ ≤ 1 := norm_eval₂_le_oneσ R hR _ hci τ hτ1
  have hget : lget ((pw.ys.map (liftP R)).map (oRedP R.p)) r' = oRedP R.p (liftP R (lget pw.ys r')) := by
    simp only [lget, List.map_map]
    rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getD_eq_getElem _ _ hlen, List.getElem_map]
    rfl
  rw [thetaW, oEv_modByMonic R _ _ hμb _ hroot, map_mul, map_pow, map_pow, hget,
    oEv_oRedPK R hR _ hyi, oEv_oRedPK R hR _ hci, ← rd_aevalσ R hR _ hyi τ hτ1, ← rd_aevalσ R hR _ hci τ hτ1,
    CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.toPoly_pow, eval₂_mul, eval₂_pow, eval₂_pow,
    Risch.JacK.rd_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc1),
    Risch.JacK.rd_pow hy1, Risch.JacK.rd_pow hc1]

/-- **The infinity polynomial over `𝕂`**: `G = Xᵍ − C(σ lc f)` is monic, integral, with integral roots; its reduction is
`Ȳᵍ − lc̄`, and reduction is injective on its roots (`infR_red_separable`). -/
lemma infG_facts {n : ℕ} {f : Poly K} {gw : GoodWK K} (hp5 : goodRed5K R n f gw = true) (hg : 1 ≤ Nat.gcd n f.natDegree) :
    let G : 𝕂[X] := X ^ Nat.gcd n f.natDegree - C (embσ σ₀ (f.coeff f.natDegree))
    G.Monic ∧ Risch.JacK.IntPoly G ∧ (∀ u ∈ G.roots, ‖u‖ ≤ 1) ∧
      Risch.JacK.redP G = X ^ Nat.gcd n f.natDegree - C (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff ∧
      ∀ u ∈ G.roots, ∀ u' ∈ G.roots, Risch.JacK.rd u = Risch.JacK.rd u' → u = u' := by
  intro G
  obtain ⟨-, -, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hc1 : ‖embσ σ₀ (f.coeff f.natDegree)‖ = 1 := norm_eq_one_of_pUnitσ R hR _ hlc
  have hGm : G.Monic := monic_X_pow_sub_C _ (by omega)
  have hGi : Risch.JacK.IntPoly G := by
    intro k
    simp only [G, coeff_sub, coeff_X_pow, coeff_C]
    by_cases h1 : k = Nat.gcd n f.natDegree
    · subst h1; rw [if_pos rfl, if_neg (by omega), sub_zero, norm_one]
    · rw [if_neg h1]
      split_ifs
      · rw [zero_sub, norm_neg, hc1]
      · simp
  have hGr : ∀ u ∈ G.roots, ‖u‖ ≤ 1 := by
    intro u hu
    rw [mem_roots hGm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hu
    have h := congrArg norm hu
    rw [norm_pow, hc1] at h
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h)
  have hred : Risch.JacK.redP G = X ^ Nat.gcd n f.natDegree - C (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff := by
    obtain ⟨-, -, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
    have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
      rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
    have hlcr : (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff = Risch.JacK.rd (embσ σ₀ (f.coeff f.natDegree)) := by
      rw [leadingCoeff, natDegree_redPoly_eqσ R hR _ hlc', redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map,
        ← CPolynomial.natDegree_toPoly, CPolynomial.coeff_toPoly]
    ext k
    rw [Risch.JacK.coeff_redP, hlcr]
    simp only [G, coeff_sub, coeff_X_pow, coeff_C]
    by_cases hk : k = Nat.gcd n f.natDegree
    · subst hk
      rw [if_pos rfl, if_neg (by omega), sub_zero, if_pos rfl, if_neg (by omega), sub_zero]
      exact Risch.JacK.rd_one
    · rw [if_neg hk, if_neg hk, zero_sub, zero_sub]
      split_ifs
      · exact Risch.JacK.rd_neg hc1.le
      · exact Risch.G5.K.rd_zeroK.trans neg_zero.symm |>.trans (by simp)
  refine ⟨hGm, hGi, hGr, hred, ?_⟩
  have hnd : (G.roots.map Risch.JacK.rd).Nodup := by
    rw [← Risch.AlgC.M1.roots_redP G hGm hGi hGr, hred]
    exact infR_red_nodup R hR hp5
  exact fun u hu u' hu' h => Multiset.inj_on_of_nodup_map hnd u hu u' hu' h

end

end Risch.AlgC.M3

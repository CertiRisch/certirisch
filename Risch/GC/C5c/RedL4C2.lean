import Risch.GC.C5c.RedL4C

/-!
# ADR 0065 C5c-4, L4-C (part 2): reducing C5b's `ℤ_p`-objects to `K̄`

`ψ = ζ ∘ toZMod : ℤ_p → K̄`. The reduction of `c(x_A + t)` is `c̄(x̄_A + s)` (`map_psi_shiftZp`), and reduction commutes
with evaluation at `x_A` (`eval_redK_res`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable {R : DegOnePrime ℚ} [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]}

/-- `ℤ_p → K̄`. -/
noncomputable def psiK (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Kbar p := (algebraMap (ZMod p) (Kbar p)).comp PadicInt.toZMod

lemma resPoly_map_eq_redK (hR : R.Realizes σ) {c : ℚ[X]} (hc : IntP R.p c) :
    (Risch.AlgC.M4.resPoly R c).map (algebraMap (ZMod R.p) (Kbar R.p)) = redK R.p c := by
  have h0 : R.res 0 = 0 := by rw [res_eq_σq hR (Zq R.p).zero_mem]; exact map_zero _
  ext j
  rw [Polynomial.coeff_map, coeff_resPoly h0, coeff_redK, res_eq_σq hR (hc j)]
  rfl

lemma map_psi_shiftZp (hR : R.Realizes σ) (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1) (c : ℚ[X]) (hc : IntP R.p c) :
    PowerSeries.map (psiK R.p) (shiftZp σ xA c) =
      shiftPS (algebraMap (ZMod R.p) (Kbar R.p) (R.res xA)) (redK R.p c) := by
  have hcn : ∀ j, ‖σ (c.coeff j)‖ ≤ 1 := fun j => by
    rw [σ_eq_cast]; exact (norm_le_one_iff_Zq _).2 (hc j)
  rw [psiK, PowerSeries.map_comp, RingHom.comp_apply, red_shiftZp R σ hR xA hxA c hcn, ← Polynomial.polynomial_map_coe,
    shiftPS_eq_taylor, Polynomial.taylor_apply, ← resPoly_map_eq_redK hR hc, Polynomial.map_comp]
  simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]

lemma eval_redK_res (hR : R.Realizes σ) {c : ℚ[X]} (hc : IntP R.p c) {x : ℚ} (hx : x ∈ Zq R.p) :
    (redK R.p c).eval (algebraMap (ZMod R.p) (Kbar R.p) (R.res x)) =
      algebraMap (ZMod R.p) (Kbar R.p) (R.res (c.eval x)) := by
  obtain ⟨c', rfl⟩ := exists_zqPoly R.p hc
  have hev : (zqPoly R.p c').eval x = ((c'.eval ⟨x, hx⟩ : Zq R.p) : ℚ) := by
    rw [zqPoly, Polynomial.coe_mapRingHom, Polynomial.eval_map]
    exact Polynomial.eval₂_hom (Zq R.p).subtype (⟨x, hx⟩ : Zq R.p)
  have hevZ : (zqPoly R.p c').eval x ∈ Zq R.p := by rw [hev]; exact (c'.eval ⟨x, hx⟩).2
  have hsub : (⟨(zqPoly R.p c').eval x, hevZ⟩ : Zq R.p) = c'.eval ⟨x, hx⟩ := Subtype.ext hev
  rw [res_eq_σq hR hx, res_eq_σq hR hevZ, hsub, redK_zqPoly]
  exact Polynomial.eval_map_apply ((algebraMap (ZMod R.p) (Kbar R.p)).comp (σq R.p)) _

end Risch.GC.C5c

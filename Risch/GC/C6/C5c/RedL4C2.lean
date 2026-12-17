import Risch.GC.C5c.RedL4C2
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedL4C

/-!
# ADR 0065 C5c-4, L4-C (part 2): reducing C5b's `ℤ_p`-objects to `K̄`

`ψ = ζ ∘ toZMod : ℤ_p → K̄`. The reduction of `c(x_A + t)` is `c̄(x̄_A + s)` (`map_psi_shiftZp hR`), and reduction commutes
with evaluation at `x_A` (`eval_redK_res hR`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable {R : DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}

lemma resPoly_map_eq_redK (hR : R.Realizes σ) {c : K[X]} (hc : IntP hR c) :
    (Risch.AlgC.M4.resPoly R c).map (algebraMap (ZMod R.p) (Kbar R.p)) = redK R c := by
  have h0 : R.res 0 = 0 := by rw [res_eq_σq hR (ZS hR).zero_mem]; exact map_zero _
  ext j
  rw [Polynomial.coeff_map, coeff_resPoly h0, coeff_redK hR]

lemma map_psi_shiftZp (hR : R.Realizes σ) (xA : K) (hxA : ‖σ xA‖ ≤ 1) (c : K[X]) (hc : IntP hR c) :
    PowerSeries.map (psiK R.p) (shiftZp σ xA c) =
      shiftPS (algebraMap (ZMod R.p) (Kbar R.p) (R.res xA)) (redK R c) := by
  have hcn : ∀ j, ‖σ (c.coeff j)‖ ≤ 1 := fun j => by
    exact (mem_ZS hR).1 (hc j)
  rw [psiK, PowerSeries.map_comp, RingHom.comp_apply, red_shiftZp R σ hR xA hxA c hcn, ← Polynomial.polynomial_map_coe,
    shiftPS_eq_taylor, Polynomial.taylor_apply, ← resPoly_map_eq_redK hR hc, Polynomial.map_comp]
  simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]

lemma eval_redK_res (hR : R.Realizes σ) {c : K[X]} (hc : IntP hR c) {x : K} (hx : x ∈ ZS hR) :
    (redK R c).eval (algebraMap (ZMod R.p) (Kbar R.p) (R.res x)) =
      algebraMap (ZMod R.p) (Kbar R.p) (R.res (c.eval x)) := by
  obtain ⟨c', rfl⟩ := exists_zqPoly hR hc
  have hev : (zqPoly hR c').eval x = ((c'.eval ⟨x, hx⟩ : ZS hR) : K) := by
    rw [zqPoly, Polynomial.coe_mapRingHom, Polynomial.eval_map]
    exact Polynomial.eval₂_hom (ZS hR).subtype (⟨x, hx⟩ : ZS hR)
  have hevZ : (zqPoly hR c').eval x ∈ ZS hR := by rw [hev]; exact (c'.eval ⟨x, hx⟩).2
  have hsub : (⟨(zqPoly hR c').eval x, hevZ⟩ : ZS hR) = c'.eval ⟨x, hx⟩ := Subtype.ext hev
  rw [res_eq_σq hR hx, res_eq_σq hR hevZ, hsub, redK_zqPoly hR]
  exact Polynomial.eval_map_apply ((algebraMap (ZMod R.p) (Kbar R.p)).comp (σS hR)) _

end Risch.GC.C5c.OverK

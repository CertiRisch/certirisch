import Risch.AlgC.M3.PrimeRBS3
import Risch.AlgC.M2.RB.TdsComp

/-!
# ADR 0060 stage S1b: TD-S over the compositum on K1 (M2-S20b's K1 text)

The K1 text (ADR 0060 Appendix A part 2, verbatim, in its generated section) of M2-S20b
`tdsHyps_compositum`, replaced by the K1 bodies (review H-1). The proof is milestone 2's with
`primeOKA3` and `taylorInv3`: it reads no gcd (the unit scaling `leftInvPK_route_a` is per row).

**Cyclic-specific** (ADR 0060 §11): route (a)'s Taylor matrix on `yⁿ = T`.
-/

section
namespace Risch.AlgC.M2
open CompPoly Risch.GC Risch.G5 Risch.AlgC.M1 Risch.NumField
open Risch.AlgC.M3
/-- **M3-K1-tdsHyps_compositum (`tdsHyps_compositum`; source: M2-S20b [new; D1; review 2's H-2: TD-S over the compositum at '[x₀, ι₂ α]']).** Generated K1 text (ADR 0060 part 2). -/
theorem tdsHyps_compositum3 (P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P'.poly)]
    (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ) (hx : Risch.AlgC.M3.nonWeierA3 C.n f x₀ = true)
    (p : ℕ) [hpr : Fact p.Prime] (hp : Risch.AlgC.M3.primeOKA3 C.n f gw x₀ p = true)
    (αK : NF P') (hα : αK ^ C.n = ((f.eval (x₀ : ℚ) : ℚ) : NF P')) (σ' : NF P' →+* ℚ_[p]) :
    letI : Fact (degOneOfσ p σ').p.Prime := hpr
    (degOneOfσ p σ').Realizes σ' ∧
    Risch.GC.K.goodRed5K (degOneOfσ p σ') C.n (CPolynomial.mapRingHom (Rat.castHom (NF P')) f)
      ⟨(CPolynomial.mapRingHom (Rat.castHom (NF P')) gw.s), (CPolynomial.mapRingHom (Rat.castHom (NF P')) gw.t)⟩ = true ∧
    Risch.GC.K.pIntK (degOneOfσ p σ') ((x₀ : ℚ) : NF P') = true ∧
    Risch.GC.K.pUnitK (degOneOfσ p σ') αK = true ∧
    ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
      ∃ L, Risch.GC.K.leftInvPK (degOneOfσ p σ') L
        (Risch.GC.K.taylorMK C.n (CPolynomial.mapRingHom (Rat.castHom (NF P')) f) ((x₀ : ℚ) : NF P') αK d) d = true := by
  letI : Fact (degOneOfσ p σ').p.Prime := hpr
  have hR := degOneOfσ_realizes p σ'
  have hok := hp
  unfold primeOKA3 at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨h5, hu⟩, -⟩, hL⟩ := hok
  have hn2 := two_le_n_of_superF hf
  -- `αK` is a unit: `‖σ' αK‖ⁿ = ‖a‖ = 1`
  have hnorm : ‖σ' αK‖ = 1 := by
    have h1 : ‖σ' αK‖ ^ C.n = 1 := by
      rw [← norm_pow, ← map_pow, hα, map_ratCast]
      exact norm_rat_eq_one_of_pUnit _ hu
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  have hαu : Risch.GC.K.pUnitK (degOneOfσ p σ') αK = true :=
    Risch.G5.K.pUnitK_of_normσ (degOneOfσ p σ') hR αK hnorm
  refine ⟨hR, goodRed5K_of_goodRed5 (degOneOfσ p σ') σ' hR C.n f gw h5,
    pIntK_ratCast (degOneOfσ p σ') hR _ (by simp [pInt]; exact hpr.out.one_lt.ne'), hαu, fun d hd1 hdg => ?_⟩
  refine leftInvPK_route_a (degOneOfσ p σ') σ' hR C.n f x₀ αK hαu d
    ⟨(taylorInv3 C.n f x₀ 1).take d, ?_⟩
  have := hL (d - 1) (by omega)
  rwa [Nat.sub_add_cancel hd1] at this

end Risch.AlgC.M2
end

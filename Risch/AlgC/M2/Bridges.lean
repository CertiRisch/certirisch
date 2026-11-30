import Risch.AlgC.M2.Scale
import Risch.G5.K.RedPrim
import Risch.G5.RedPrim

/-!
# ADR 0058 part A, S3: step a3's ℚ → `K` bridges (A.6, confirmation M-A3)

* **B1 `goodRed5K_of_goodRed5`**: ℚ's `goodRed5` at `p = R.p` gives `goodRed5K` at a degree-1 prime
  `R` realized by `σ`, for the mapped `T` and Bézout pair: `σ` fixes ℚ, so `p`-integrality and
  `p`-units read the same through `σ`, and `mapRingHom` keeps degrees, leading coefficients and the
  Bézout identity (`derivative_mapRingHom`).
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1

section TDSK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

lemma derivative_mapRingHom (φ : ℚ →+* K) (f : PQ) :
    CPolynomial.derivative (CPolynomial.mapRingHom φ f) =
      CPolynomial.mapRingHom φ (CPolynomial.derivative f) := by
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.derivative_toPoly, CPolynomial.toPoly_mapRingHom, CPolynomial.toPoly_mapRingHom,
    CPolynomial.derivative_toPoly, Polynomial.derivative_map]

lemma norm_rat_eq_one_of_pUnit {p : ℕ} [Fact p.Prime] (q : ℚ) (h : pUnit p q = true) :
    ‖((q : ℚ) : ℚ_[p])‖ = 1 := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp [pUnit, pInt] at h
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq, (pUnit_iff_padicValRat q hq).1 h]
  simp

lemma pUnitK_ratCast (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ) (q : ℚ) (h : pUnit R.p q = true) : Risch.GC.K.pUnitK R (q : K) = true :=
  Risch.G5.K.pUnitK_of_normσ R hR _ (by rw [map_ratCast]; exact norm_rat_eq_one_of_pUnit q h)

lemma polyIntK_map (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ) (a : PQ) (h : polyInt R.p a = true) :
    Risch.GC.K.polyIntK R (CPolynomial.mapRingHom (Rat.castHom K) a) = true := by
  unfold polyInt at h
  unfold Risch.GC.K.polyIntK
  simp only [List.all_eq_true, List.mem_range, natDegree_mapRingHom] at h ⊢
  intro i hi
  rw [coeff_mapRingHom]
  exact pIntK_ratCast R hR _ (h i hi)

/-- **Bridge B1 (new).** ℚ's `goodRed5` at `p = R.p` gives `goodRed5K` at `R` for the mapped `T`
and Bézout pair. -/
theorem goodRed5K_of_goodRed5 (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (n : ℕ) (f : PQ) (gw : GoodW) (h : goodRed5 R.p n f gw = true) :
    Risch.GC.K.goodRed5K R n (CPolynomial.mapRingHom (Rat.castHom K) f)
      ⟨CPolynomial.mapRingHom (Rat.castHom K) gw.s, CPolynomial.mapRingHom (Rat.castHom K) gw.t⟩ = true := by
  unfold goodRed5 at h
  unfold Risch.GC.K.goodRed5K
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h2⟩, h3⟩, hf⟩, hs⟩, ht⟩, hlc⟩, hbz⟩ := h
  refine ⟨⟨⟨⟨⟨⟨h2, h3⟩, polyIntK_map R hR f hf⟩, polyIntK_map R hR _ hs⟩, polyIntK_map R hR _ ht⟩,
    ?_⟩, ?_⟩
  · rw [natDegree_mapRingHom, coeff_mapRingHom]
    exact pUnitK_ratCast R hR _ hlc
  · rw [derivative_mapRingHom, ← map_mul, ← map_mul, ← map_add, hbz, map_one]

end TDSK

end Risch.AlgC.M2

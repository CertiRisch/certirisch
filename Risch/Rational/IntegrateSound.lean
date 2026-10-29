import Risch.Rational.Integrate
import Risch.Rational.LogResultant

/-!
# Soundness of `integrateRational` (task 9)

`integrateRational_sound`, statement as approved (2026-10-29; the
`needsAlgebraicExtension` branch restated in terms of the canonical
`logResultant` after the independent review). The `integral` branch is the
certificate checker's soundness (the answer is only returned after
`checkIntegral` passes). The `needsAlgebraicExtension` branch combines the
Hermite reduction (`hermiteReduce_spec`), the split of the polynomial part,
completeness of the rational-root search (`mem_rationalRoots_of_eval_eq_zero`,
with `R(0) ≠ 0`), the identification of the interpolated resultant with
Mathlib's (`toPoly_rtResultant`), and the identification of that with
`logResultant` (`logResultant_decompose`, by uniqueness of the logarithmic
part).
-/

namespace Risch

open CompPoly CPolynomial
open scoped Differential Risch

local notation "ι" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

/-! ## The branches of `integrateRational` -/

lemma integrateRational_integral {f : RatFn ℚ} {c : IntegralCert ℚ}
    (h : integrateRational f = .integral c) : checkIntegral f c = true := by
  simp only [integrateRational, certify] at h
  split_ifs at h
  all_goals (simp only [RationalIntegral.integral.injEq] at h; subst h; assumption)

lemma integrateRational_needs {f : RatFn ℚ} {p : Poly ℚ}
    (h : integrateRational f = .needsAlgebraicExtension p) :
    (decompose f).2.2.2.natDegree ≠ 0 ∧ p.natDegree ≠ 0 ∧
      ((p = (Poly.deflateRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2)
          (Poly.fastRationalRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2))) ∧
          (Poly.noRootPrime (Poly.deflateRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2)
          (Poly.fastRationalRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2)))).isSome) ∨
        p = Poly.deflateRoots (Poly.deflateRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2)
          (Poly.fastRationalRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2)))
          (Poly.rationalRoots (Poly.deflateRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2)
          (Poly.fastRationalRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2))))) := by
  simp only [integrateRational, certify] at h
  split_ifs at h
  all_goals simp only [RationalIntegral.needsAlgebraicExtension.injEq] at h
  · subst h; exact ⟨‹_›, ‹_›, Or.inl ⟨rfl, ‹_›⟩⟩
  · subst h; exact ⟨‹_›, ‹_›, Or.inr rfl⟩

/-! ## Deflation -/

lemma deflateRoots_spec : ∀ (roots : List ℚ) (p : Poly ℚ), toPoly p ≠ 0 →
    toPoly (Poly.deflateRoots p roots) ∣ toPoly p ∧ toPoly (Poly.deflateRoots p roots) ≠ 0 ∧
      ∀ a ∈ roots, (toPoly (Poly.deflateRoots p roots)).eval a ≠ 0 := by
  intro roots
  induction roots with
  | nil => intro p hp; exact ⟨dvd_rfl, hp, by simp⟩
  | cons a rest ih =>
    intro p hp
    set V : Poly ℚ := X - C a
    have hVp : toPoly V = Polynomial.X - Polynomial.C a := by
      rw [toPoly_sub, X_toPoly, C_toPoly]
    have hV : 0 < (toPoly V).natDegree := by rw [hVp, Polynomial.natDegree_X_sub_C]; omega
    obtain ⟨hprod, hmax⟩ := Poly.splitPow_spec V hV (p.natDegree + 1) p 0 hp
      (by rw [natDegree_toPoly]; omega)
    set p' := (Poly.splitPow V (p.natDegree + 1) p 0).1
    rw [pow_zero, mul_one] at hprod
    have hp' : toPoly p' ≠ 0 := fun h0 => hp (by rw [hprod, h0, MulZeroClass.zero_mul])
    have hroot : (toPoly p').eval a ≠ 0 := fun h0 => hmax (by
      rw [hVp]; exact Polynomial.dvd_iff_isRoot.mpr h0)
    obtain ⟨hdvd, hne, hroots⟩ := ih p' hp'
    have hdef : Poly.deflateRoots p (a :: rest) = Poly.deflateRoots p' rest := rfl
    rw [hdef]
    refine ⟨hdvd.trans ⟨_, hprod⟩, hne, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · intro h0
      obtain ⟨q, hq⟩ := hdvd
      exact hroot (by rw [hq, Polynomial.eval_mul, h0, MulZeroClass.zero_mul])
    · exact hroots b hb

/-! ## The decomposition -/

/-- A reduced `RatFn`'s denominator is the `RatFunc` denominator. -/
lemma denom_of_isReduced {h : RatFn ℚ} (hr : h.IsReduced) :
    h.toRatFunc.denom = toPoly h.den := by
  have hcop := Poly.isCoprime_of_gcdMonic_eq_one hr.2
  have hmon : (toPoly h.den).Monic := (monic_toPoly_iff _).mp hr.1
  rw [RatFn.toRatFunc_def]
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) hmon
    (associated_of_dvd_dvd (RatFunc.denom_div_dvd _ _)
      (dvd_denom_div_of_isCoprime (Poly.toPoly_ne_zero h.den_ne_zero) hcop))

lemma decompose_spec [Differential ℚ] [Fact (∀ c : ℚ, c′ = 0)] (f : RatFn ℚ) :
    let d := decompose f
    f.toRatFunc = d.1.toRatFunc′ + ι (toPoly d.2.1) + ι (toPoly d.2.2.1) / ι (toPoly d.2.2.2) ∧
      Squarefree (toPoly d.2.2.2) ∧ IsCoprime (toPoly d.2.2.1) (toPoly d.2.2.2) ∧
      toPoly d.2.2.2 ≠ 0 ∧
      (d.2.2.2.natDegree ≠ 0 → (toPoly d.2.2.1).natDegree < (toPoly d.2.2.2).natDegree) := by
  intro d
  have hspec := RatFn.hermiteReduce_spec f
  set h := (RatFn.hermiteReduce f).2 with hh
  have hred : h.IsReduced := RatFn.normalize_isReduced _
  have hD : toPoly h.den ≠ 0 := Poly.toPoly_ne_zero h.den_ne_zero
  have hcop := Poly.isCoprime_of_gcdMonic_eq_one hred.2
  have hA : toPoly (h.num - h.num / h.den * h.den) = toPoly h.num % toPoly h.den := by
    rw [toPoly_sub, toPoly_mul, Poly.toPoly_div', EuclideanDomain.mod_eq_sub_mul_div]
    ring
  obtain ⟨hf, hsq, -, -⟩ := hspec
  change f.toRatFunc = (RatFn.hermiteReduce f).1.toRatFunc′ + h.toRatFunc at hf
  change Squarefree h.toRatFunc.denom at hsq
  show f.toRatFunc = (RatFn.hermiteReduce f).1.toRatFunc′ + ι (toPoly (h.num / h.den)) +
      ι (toPoly (h.num - h.num / h.den * h.den)) / ι (toPoly h.den) ∧
    Squarefree (toPoly h.den) ∧ IsCoprime (toPoly (h.num - h.num / h.den * h.den)) (toPoly h.den) ∧
    toPoly h.den ≠ 0 ∧
    (h.den.natDegree ≠ 0 → (toPoly (h.num - h.num / h.den * h.den)).natDegree <
      (toPoly h.den).natDegree)
  refine ⟨?_, (denom_of_isReduced hred) ▸ hsq, ?_, hD, ?_⟩
  · rw [hf, RatFn.toRatFunc_def h, add_assoc]
    congr 1
    have hDι := RatFunc.algebraMap_ne_zero hD
    rw [toPoly_sub, toPoly_mul, map_sub, map_mul]
    field_simp
    ring
  · have := hcop.add_mul_left_left (-(toPoly (h.num / h.den)))
    convert this using 1
    rw [toPoly_sub, toPoly_mul]
    ring
  · intro h0
    rw [hA]
    exact Polynomial.natDegree_mod_lt _ (by rwa [← natDegree_toPoly])

/-! ## The decomposition when `D` is constant -/

lemma decompose_num_eq_zero (f : RatFn ℚ) (h0 : (decompose f).2.2.2.natDegree = 0) :
    toPoly (decompose f).2.2.1 = 0 := by
  set h := (RatFn.hermiteReduce f).2
  change toPoly (h.num - h.num / h.den * h.den) = 0
  change h.den.natDegree = 0 at h0
  have hD : toPoly h.den ≠ 0 := Poly.toPoly_ne_zero h.den_ne_zero
  rw [natDegree_toPoly] at h0
  have hu : IsUnit (toPoly h.den) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hD ⊢
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h => hD (by rw [h, map_zero]))
  rw [toPoly_sub, toPoly_mul, Poly.toPoly_div', mul_comm, ← EuclideanDomain.mod_eq_sub_mul_div]
  exact EuclideanDomain.mod_eq_zero.mpr hu.dvd


/-- The `D` of `decompose` is monic (it is the denominator of a reduced `RatFn`). -/
lemma decompose_monic (f : RatFn ℚ) : (toPoly (decompose f).2.2.2).Monic :=
  (monic_toPoly_iff _).mp (RatFn.normalize_isReduced _).1

/-- `deg A < deg D` for `decompose`, including the case of constant `D` (then `A = 0`). -/
lemma decompose_degree_lt [Differential ℚ] [Fact (∀ c : ℚ, c′ = 0)] (f : RatFn ℚ) :
    (toPoly (decompose f).2.2.1).degree < (toPoly (decompose f).2.2.2).degree := by
  obtain ⟨-, -, -, hD, hdeg⟩ := decompose_spec f
  by_cases h0 : (decompose f).2.2.2.natDegree = 0
  · rw [decompose_num_eq_zero f h0, Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hD)
  · have hA := hdeg h0
    rcases eq_or_ne (toPoly (decompose f).2.2.1) 0 with hA0 | hA0
    · rw [hA0, Polynomial.degree_zero]; exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hD)
    · exact Polynomial.degree_lt_degree hA

/-- `logResultant` of `f` is the resultant of the `A`, `D` that `decompose` computes. -/
theorem logResultant_decompose (f : RatFn ℚ) :
    logResultant f.toRatFunc =
      rtResultantMath (toPoly (decompose f).2.2.1) (toPoly (decompose f).2.2.2) := by
  obtain ⟨hf, hsq, hcop, -, -⟩ := decompose_spec f
  exact logResultant_eq hsq (decompose_degree_lt f) hcop (decompose_monic f) hf

/-! ## Soundness -/

/-- **Soundness of the rational integrator** (ADR 0003 §3).
* `integral c`: a Liouville-form identity `f = v′ + Σ cᵢ·Gᵢ′/Gᵢ` in `ℚ(x)`, with
  every `Gᵢ ≠ 0`. This is **not** `HasElementaryIntegral (RatFunc ℚ) f`;
  building the logarithmic extension is Phase 2 (formal-spec §3.3).
* `needsAlgebraicExtension p`: a computational fact, not a non-integrability
  claim: `p` is nonconstant, has no rational root, and divides
  `logResultant f`, the resultant `res_x(D, A − z·D′)` of the (unique)
  logarithmic part `A/D` of `f`. In particular `logResultant f` does not
  split over `ℚ` (`integrateRational_integral_iff`).
* `internalError`: no claim (a producer bug; it never occurs, by
  `integrateRational_ne_internalError`, task 4b).

The derivations are the scoped ones: `0` on `ℚ` (`instDifferentialRat`) and
`d/dx` on `ℚ(x)` (`instDifferentialRatFunc`). -/
theorem integrateRational_sound (f : RatFn ℚ) :
    match integrateRational f with
    | .integral c =>
        f.toRatFunc = c.v.toRatFunc′ +
            (c.logs.map fun aG => RatFunc.C aG.1 *
              Differential.logDeriv (algebraMap (Polynomial ℚ) (RatFunc ℚ) aG.2.toPoly)).sum ∧
          ∀ aG ∈ c.logs, aG.2 ≠ 0
    | .needsAlgebraicExtension p =>
        0 < p.toPoly.natDegree ∧ (∀ a : ℚ, p.toPoly.eval a ≠ 0) ∧
          p.toPoly ∣ logResultant f.toRatFunc
    | .internalError => True := by
  rcases hres : integrateRational f with c | p | _
  · exact checkIntegral_sound (integrateRational_integral hres)
  · obtain ⟨hD0, hpdeg, hp⟩ := integrateRational_needs hres
    obtain ⟨hf, hsq, hcop, hD, hdeg⟩ := decompose_spec f
    set A := (decompose f).2.2.1
    set D := (decompose f).2.2.2
    have hAD := hdeg hD0
    set R := Poly.rtResultant A D
    have hRe : toPoly R = rtResultantMath (toPoly A) (toPoly D) := Poly.toPoly_rtResultant A D hAD
    have hR0 : (toPoly R).eval 0 ≠ 0 := by
      rw [hRe]
      exact rtResultantMath_eval_zero_ne_zero hD (by omega) hcop
    have hR : toPoly R ≠ 0 := fun h => hR0 (by rw [h, Polynomial.eval_zero])
    -- `p₁`: `R` deflated over the fast roots; a divisor of `R`, so `p₁(0) ≠ 0`
    obtain ⟨hdvd₁, hp₁, -⟩ := deflateRoots_spec (Poly.fastRationalRoots R) R hR
    generalize Poly.deflateRoots R (Poly.fastRationalRoots R) = p₁ at hp hdvd₁ hp₁
    have hp₁0 : (toPoly p₁).eval 0 ≠ 0 := by
      obtain ⟨q, hq⟩ := hdvd₁
      intro h0; exact hR0 (by rw [hq, Polynomial.eval_mul, h0, MulZeroClass.zero_mul])
    -- in both branches `p ∣ p₁ ∣ R` and `p` has no rational root
    obtain ⟨hdvd, hroots⟩ : toPoly p ∣ toPoly p₁ ∧ ∀ a : ℚ, (toPoly p).eval a ≠ 0 := by
      rcases hp with ⟨rfl, hm⟩ | rfl
      · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hm
        exact ⟨dvd_rfl, Poly.noRootPrime_spec hq⟩
      · obtain ⟨hdvd, -, hroots⟩ := deflateRoots_spec (Poly.rationalRoots p₁) p₁ hp₁
        refine ⟨hdvd, fun a ha => ?_⟩
        have hp₁a : (toPoly p₁).eval a = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, Polynomial.eval_mul, ha, MulZeroClass.zero_mul]
        exact hroots a (Poly.mem_rationalRoots_of_eval_eq_zero hp₁0 hp₁a) ha
    refine ⟨?_, hroots, by
      rw [logResultant_decompose, ← hRe]; exact hdvd.trans hdvd₁⟩
    rw [← natDegree_toPoly]; omega
  · trivial

end Risch

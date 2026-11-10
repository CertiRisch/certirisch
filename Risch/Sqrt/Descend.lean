import Risch.Sqrt.Split

/-!
# ADR 0016 S3: Q6 (Lemma B, descent)

A component `c·y_T` with a Liouville form in `L` has one with every `uᵢ` and `v` in
`B = F + F·y_T`: apply the `σ_J` fixing `y_T` (`sgnS J T = 1`) and take norms and traces over
them (`descend_form`). The elements fixed by all of them are in `B` (`fixed_mem`): for every
`n ∉ {0, T}` some such `σ_J` changes the sign of `y_n`. Then any realization `R'` of the
component's own problem (`compHyp`) maps into `L` (`x ↦ x`, `y ↦ y_T`, by `liftHom` for the
one-root realization `R'.toSq`), onto `B`, compatibly with the derivations, and the form pulls
back to `R'` (`descend`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)

lemma sgnS_map {M N : Type*} [CommRing M] [CommRing N] (f : M →+* N) (k J n : ℕ) :
    f (sgnS M k J n) = sgnS N k J n := by
  unfold sgnS bitProd sg
  rw [map_list_prod, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  simp only [Function.comp_apply]; split_ifs <;> simp

lemma sgnS_zero_left (M : Type*) [CommRing M] (k n : ℕ) : sgnS M k 0 n = 1 := by
  simp [sgnS, bitProd, sg]

/-- For `n ∉ {0, T}` below `2ᵏ`, a sign change fixing `y_T` and changing the sign of `y_n`. -/
lemma exists_sign {k T n : ℕ} (hT : T < 2 ^ k) (hn : n < 2 ^ k) (hn0 : n ≠ 0) (hnT : n ≠ T) :
    ∃ J < 2 ^ k, sgnS L k J T = 1 ∧ sgnS L k J n = -1 := by
  have hbit : ∀ {m j : ℕ}, m < 2 ^ k → m.testBit j = true → j < k := fun {m j} hm hj => by
    by_contra h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num)
      (not_lt.mp h)))] at hj
    cases hj
  by_cases hA : ∃ i < k, n.testBit i = true ∧ T.testBit i = false
  · obtain ⟨i, hi, hni, hTi⟩ := hA
    refine ⟨2 ^ i, Nat.pow_lt_pow_right (by norm_num) hi, ?_, ?_⟩
    · rw [sgnS_two_pow hi, hTi]; simp
    · rw [sgnS_two_pow hi, hni]; simp
  · have hA' : ∀ i < k, n.testBit i = true → T.testBit i = true := fun i hi hni => by
      cases h : T.testBit i
      · exact absurd ⟨i, hi, hni, h⟩ hA
      · rfl
    obtain ⟨i, hni⟩ := Nat.exists_testBit_of_ne_zero hn0
    have hik := hbit hn hni
    obtain ⟨j, hj⟩ := Nat.exists_testBit_ne_of_ne hnT
    have hnj : n.testBit j = false := by
      cases h : n.testBit j
      · rfl
      · exact absurd (hA' j (hbit hn h) h) (by rw [← h]; exact Ne.symm hj)
    have hTj : T.testBit j = true := by
      cases h : T.testBit j
      · rw [hnj, h] at hj; exact absurd rfl hj
      · rfl
    have hjk := hbit hT hTj
    have hTi := hA' i hik hni
    refine ⟨2 ^ i ^^^ 2 ^ j, Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) hik)
      (Nat.pow_lt_pow_right (by norm_num) hjk), ?_, ?_⟩
    · rw [← sgnS_xor, sgnS_two_pow hik, sgnS_two_pow hjk, hTi, hTj]; simp
    · rw [← sgnS_xor, sgnS_two_pow hik, sgnS_two_pow hjk, hni, hnj]; simp

/-- **The fixed elements.** An element fixed by every `σ_J` that fixes `y_T` is in `F + F·y_T`. -/
lemma SqRealization.fixed_mem (hq : NoSq C inp.P) {T : ℕ} (hT0 : T ≠ 0)
    (hT : T < 2 ^ inp.P.length) {w : L}
    (hw : ∀ J < 2 ^ inp.P.length, sgnS L inp.P.length J T = 1 → R.sigma hq J w = w) :
    ∃ a b : RatFunc C, w = R.psi a + R.psi b * R.yS T := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  set k := inp.P.length
  have hc : ∀ n < 2 ^ k, n ≠ 0 → n ≠ T → R.coord w n = 0 := by
    intro n hn hn0 hnT
    obtain ⟨J, hJ, hJT, hJn⟩ := exists_sign (L := L) hT hn hn0 hnT
    have h1 : R.sigma hq J w = ∑ m ∈ Finset.range (2 ^ k),
        R.psi (sgnS (RatFunc C) k J m * R.coord w m) * R.yS m := by
      conv_lhs => rw [R.coord_spec w]
      rw [R.sigma_comb]
      apply Finset.sum_congr rfl; intro m _
      rw [map_mul, sgnS_map]; ring
    have h2 := R.coord_unique hq _ ((hw J hJ hJT).symm.trans h1) n hn
    have h3 := congrArg R.psi h2
    rw [map_mul, sgnS_map, hJn] at h3
    apply R.psi.injective
    rw [map_zero]
    have h4 : (2 : L) * R.psi (R.coord w n) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
  refine ⟨R.coord w 0, R.coord w T, ?_⟩
  conv_lhs => rw [R.coord_spec w]
  rw [Finset.sum_eq_add 0 T (Ne.symm hT0), R.yS_zero, mul_one]
  · intro n hn ⟨h0, hTn⟩
    rw [hc n (Finset.mem_range.mp hn) h0 hTn, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.two_pow_pos _)) h
  · intro h; exact absurd (Finset.mem_range.mpr hT) h

/-- The sign changes fixing `y_T`. -/
noncomputable def grp (L : Type*) [CommRing L] (k T : ℕ) : Finset ℕ := by
  classical exact (Finset.range (2 ^ k)).filter fun J => sgnS L k J T = 1

lemma mem_grp {k T J : ℕ} : J ∈ grp L k T ↔ J < 2 ^ k ∧ sgnS L k J T = 1 := by
  unfold grp; simp only [Finset.mem_filter, Finset.mem_range]

lemma xor_mem_grp {k T J J' : ℕ} (hJ : J ∈ grp L k T) (hJ' : J' ∈ grp L k T) :
    J' ^^^ J ∈ grp L k T := by
  rw [mem_grp] at *
  exact ⟨Nat.xor_lt_two_pow hJ'.1 hJ.1, by rw [← sgnS_xor, hJ.2, hJ'.2, one_mul]⟩

lemma zero_mem_grp (k T : ℕ) : 0 ∈ grp L k T :=
  mem_grp.mpr ⟨Nat.two_pow_pos _, sgnS_zero_left L _ _⟩

lemma SqRealization.norm_fixed (hq : NoSq C inp.P) (T : ℕ) (u : L) {J' : ℕ} (hJ' : J' ∈ grp L inp.P.length T) :
    R.sigma hq J' (∏ J ∈ grp L inp.P.length T, R.sigma hq J u) = ∏ J ∈ grp L inp.P.length T, R.sigma hq J u := by
  rw [map_prod]
  simp only [R.sigma_comp]
  refine Finset.prod_nbij' (fun J => J' ^^^ J) (fun J => J' ^^^ J) (fun J hJ => xor_mem_grp hJ hJ')
    (fun J hJ => xor_mem_grp hJ hJ') (fun J _ => by simp [← Nat.xor_assoc])
    (fun J _ => by simp [← Nat.xor_assoc]) (fun J _ => rfl)

lemma SqRealization.trace_fixed (hq : NoSq C inp.P) (T : ℕ) (v : L) {J' : ℕ} (hJ' : J' ∈ grp L inp.P.length T) :
    R.sigma hq J' (∑ J ∈ grp L inp.P.length T, R.sigma hq J v) = ∑ J ∈ grp L inp.P.length T, R.sigma hq J v := by
  rw [map_sum]
  simp only [R.sigma_comp]
  refine Finset.sum_nbij' (fun J => J' ^^^ J) (fun J => J' ^^^ J) (fun J hJ => xor_mem_grp hJ hJ')
    (fun J hJ => xor_mem_grp hJ hJ') (fun J _ => by simp [← Nat.xor_assoc])
    (fun J _ => by simp [← Nat.xor_assoc]) (fun J _ => rfl)

lemma SqRealization.sigma_logDeriv (hq : NoSq C inp.P) (J : ℕ) (u : L) :
    R.sigma hq J (Differential.logDeriv u) = Differential.logDeriv (R.sigma hq J u) := by
  simp only [Differential.logDeriv, map_div₀, R.sigma_deriv]

/-- **The descended form.** A Liouville form of an element fixed by the `σ_J` fixing `y_T` can be
taken with every log argument and the rational part in `F + F·y_T`. -/
theorem SqRealization.descend_form (hq : NoSq C inp.P) {T : ℕ} (hT0 : T ≠ 0)
    (hT : T < 2 ^ inp.P.length) {g : L}
    (hg : ∀ J < 2 ^ inp.P.length, sgnS L inp.P.length J T = 1 → R.sigma hq J g = g)
    (h : HasLF L g) :
    ∃ (ι : Type) (_ : Fintype ι) (γ : ι → C) (a b : ι → RatFunc C) (a₀ b₀ : RatFunc C),
      g = ∑ i, algebraMap C L (γ i) *
          Differential.logDeriv (R.psi (a i) + R.psi (b i) * R.yS T) +
        (R.psi a₀ + R.psi b₀ * R.yS T)′ := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  obtain ⟨ι, _, c, hc, u, v, hf⟩ := h
  choose γ hγ using fun i => R.constants (c i) (hc i)
  set G := grp L inp.P.length T
  have hfixG : ∀ {w : L}, (∀ J ∈ G, R.sigma hq J w = w) →
      ∃ a b : RatFunc C, w = R.psi a + R.psi b * R.yS T := fun {w} hw =>
    R.fixed_mem hq hT0 hT fun J hJ hJT => hw J ((mem_grp).mpr ⟨hJ, hJT⟩)
  -- norms and the trace
  choose a b hab using fun i => hfixG (w := ∏ J ∈ G, R.sigma hq J (u i))
    fun J hJ => R.norm_fixed hq T (u i) hJ
  obtain ⟨a₀, b₀, hab₀⟩ := hfixG (w := ∑ J ∈ G, R.sigma hq J v)
    fun J hJ => R.trace_fixed hq T v hJ
  -- `|G|·g = Σ cᵢ·logDeriv(N uᵢ) + (Tr v)′`
  have hlog : ∀ i, ∑ J ∈ G, Differential.logDeriv (R.sigma hq J (u i)) =
      Differential.logDeriv (∏ J ∈ G, R.sigma hq J (u i)) := fun i => by
    by_cases hu : u i = 0
    · rw [Finset.prod_eq_zero (zero_mem_grp (L := L) _ T) (by rw [hu, map_zero])]
      simp [hu]
    · rw [Differential.logDeriv_prod]
      intro J _; exact (_root_.map_ne_zero _).mpr hu
  have key : (G.card : L) * g = ∑ i, c i * Differential.logDeriv (∏ J ∈ G, R.sigma hq J (u i)) +
      (∑ J ∈ G, R.sigma hq J v)′ := by
    have h1 : (G.card : L) * g = ∑ J ∈ G, R.sigma hq J g := by
      rw [Finset.sum_congr rfl fun J hJ => hg J ((mem_grp).mp hJ).1 ((mem_grp).mp hJ).2,
        Finset.sum_const, nsmul_eq_mul]
    rw [h1, map_sum]
    simp only [← hlog, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro J _
    rw [hf, map_add, map_sum, R.sigma_deriv]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [map_mul, R.sigma_logDeriv, ← hγ i, R.sigma_algebraMap]
  have hG : (G.card : L) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem (zero_mem_grp (L := L) _ T))
  set q : C := (G.card : C)⁻¹
  have hq' : algebraMap C L q * (G.card : L) = 1 := by
    rw [map_inv₀, map_natCast, inv_mul_cancel₀ hG]
  refine ⟨ι, inferInstance, fun i => q * γ i, a, b, RatFunc.C q * a₀, RatFunc.C q * b₀, ?_⟩
  have hg' : g = algebraMap C L q * ((G.card : L) * g) := by rw [← mul_assoc, hq', one_mul]
  rw [hg', key, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    rw [map_mul, ← hγ i, ← hab i]; ring
  · rw [hab₀, show R.psi (RatFunc.C q * a₀) + R.psi (RatFunc.C q * b₀) * R.yS T =
        algebraMap C L q * (R.psi a₀ + R.psi b₀ * R.yS T) by rw [map_mul, map_mul, R.psi_C]; ring,
      Derivation.leibniz, R.const, smul_zero, add_zero, smul_eq_mul]

/-! ## The one-root realization of a component problem -/

/-- The component problem as a one-root input. -/
def inp1 (inp : SqInput) (n : ℕ) : SqInput := ⟨[radProd inp.P n], inp.src, inp.comps⟩

variable {L' : Type u} [Field L'] [Differential L'] [Algebra C L']

/-- A realization of `compHyp inp n` as a one-root `SqRealization`. -/
def toSq {n : ℕ} (R' : HypRealization (compHyp inp n) C L') : SqRealization (inp1 inp n) C L' where
  ev := R'.ev
  y := fun _ => R'.y
  x_deriv := R'.x_deriv
  rad := fun i hi => by
    have : i = 0 := by simpa [inp1] using hi
    subst this; simpa [inp1, compHyp] using R'.rad
  const := R'.const
  constants := R'.constants
  gen := by
    convert R'.gen using 2
    ext w; simp [inp1, eq_comm]

lemma noSq_inp1 {n : ℕ} (hq : NoSq C inp.P) (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) :
    NoSq C (inp1 inp n).P := by
  intro m hm0 hm f
  have hm1 : m = 1 := by simp [inp1] at hm; omega
  subst hm1
  have : radProd (inp1 inp n).P 1 = radProd inp.P n := by simp [inp1, radProd]
  rw [this]; exact hq n hn0 hn f

/-- **Q6 (Lemma B, descent)** (ADR 0016, signed off). With independence, a component with an
elementary integral in a realization of the input has one in every realization of its own problem
(`compHyp`). -/
theorem descend {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) (R : SqRealization inp C L)
    (h : HasElementaryIntegralAnyConstants L (R.ev (mqGet inp.comps n) * R.yS n))
    {L' : Type u} [Field L'] [Differential L'] [Algebra C L'] (R' : HypRealization (compHyp inp n) C L') :
    HasElementaryIntegralAnyConstants L' (R'.ev (mqGet inp.comps n) * R'.y) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have : CharZero L' := charZero_of_injective_algebraMap (R := C) (algebraMap C L').injective
  have hq := noSq_of_checkIndep (C := C) hi
  -- the form in `L`, descended
  have hLF : HasLF L _ := liouville_anyConstants R.constantsAlgClosed h
  have hfix : ∀ J < 2 ^ inp.P.length, sgnS L inp.P.length J n = 1 →
      R.sigma hq J (R.ev (mqGet inp.comps n) * R.yS n) = R.ev (mqGet inp.comps n) * R.yS n :=
    fun J _ hJ => by rw [map_mul, R.sigma_ev, R.sigma_yS hq J hn, hJ, one_mul]
  obtain ⟨ι, _, γ, a, b, a₀, b₀, hform⟩ := R.descend_form hq hn0 hn hfix hLF
  -- the map `L' → L`
  set R₁ := toSq R'
  have hq₁ := noSq_inp1 hq hn0 hn
  have hP₁ : (inp1 inp n).P.getD 0 1 = radProd inp.P n := rfl
  have hz : ∀ i < (inp1 inp n).P.length, (fun _ => R.yS n) i * (fun _ => R.yS n) i =
      R.psi (iota ((inp1 inp n).P.getD i 1)) := fun i hi => by
    have : i = 0 := by simpa [inp1] using hi
    subst this
    rw [hP₁, ← R.ev_eq, ← R.yS_sq, sq]
  set φ := R₁.liftHom R.psi (fun _ => R.yS n) hq₁ hz
  have hφd : ∀ w, φ (w′) = (φ w)′ := R₁.liftHom_deriv _ _ hq₁ hz
    (fun g => by rw [← R.ev_eq, ← R.ev_eq, R.ev_deriv]) (fun c => by rw [R.psi_C, R.const])
    (fun i hi' => by
      have : i = 0 := by simpa [inp1] using hi'
      subst this
      rw [hP₁, R.yS_deriv hi hn0 hn, R.ev_eq])
  have hφψ : ∀ r, φ (R₁.psi r) = R.psi r := R₁.liftHom_psi _ _ hq₁ hz
  have hφy : φ R'.y = R.yS n := R₁.liftHom_y _ _ hq₁ hz (i := 0) (by simp [inp1])
  have hφev : ∀ g, φ (R'.ev g) = R.ev g := fun g => by
    rw [show R'.ev g = R₁.ev g from rfl, R₁.liftHom_ev _ _ hq₁ hz, ← R.ev_eq]
  have hφC : ∀ c : C, φ (algebraMap C L' c) = algebraMap C L c := fun c => by
    rw [R₁.liftHom_algebraMap _ _ hq₁ hz, R.psi_C]
  -- pull the form back
  have hpull : R'.ev (mqGet inp.comps n) * R'.y = ∑ i, algebraMap C L' (γ i) *
      Differential.logDeriv (R₁.psi (a i) + R₁.psi (b i) * R'.y) +
        (R₁.psi a₀ + R₁.psi b₀ * R'.y)′ := by
    apply φ.injective
    rw [map_mul, hφev, hφy, hform]
    simp only [map_add, map_sum, map_mul, Differential.logDeriv, map_div₀, hφd, hφψ, hφy, hφC]
  refine (hasElementaryIntegral_of_hasLF ⟨ι, inferInstance, fun i => algebraMap C L' (γ i),
    fun i => R'.const _, fun i => R₁.psi (a i) + R₁.psi (b i) * R'.y,
    R₁.psi a₀ + R₁.psi b₀ * R'.y, hpull⟩).anyConstants

end Risch.Sqrt

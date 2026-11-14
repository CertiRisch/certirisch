import Risch.JacK.Pattern
import Risch.JacK.NewtonPoly
import Risch.Jac.CantorValid

/-!
# ADR 0027 T7, part 4: what `finPart` (K3) says over `ℚ̄_p` (stage K4)

If `finPart e u = some (j₀, ū)` for a monic `u` over `ℚ(√d)` and `σ` agrees with `e` on `u`'s
coefficients, then `j₀` roots of `σu` are integral and `ū`, read in the residue field, is
`∏_{‖α‖ ≤ 1} (X − ᾱ)` (`finPart_spec`). From the list folds: every nonzero coefficient is
resolved, `v_min` is their least valuation, `j₀` the last index attaining it; then `newton_poly`
with `κ = p^{−v_min}`.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-! ## List lemmas -/

section Lists

lemma mapM_some_mem {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      (∀ y ∈ r, ∃ x ∈ l, f x = some y) ∧ (∀ x ∈ l, ∃ y ∈ r, f x = some y)
  | [], r, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_some_mem f l bs hbs
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨x, hx, hfx⟩ := h1 y hy; exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨y, hy, hfy⟩ := h2 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

lemma mapM_some_getD {α β : Type*} [Zero β] (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      ∀ i (hi : i < l.length), f l[i] = some (r.getD i 0)
  | [], r, _, i, hi => absurd hi (by simp)
  | a :: l, r, h, i, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases i with _ | i
    · simpa using hb
    · simp only [List.getElem_cons_succ, List.getD_cons_succ]
      exact mapM_some_getD f l bs hbs i (by simpa using hi)

lemma mapM_some_length {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_some_length f l bs hbs]

lemma foldl_min_le : ∀ (l : List ℤ) (a : ℤ), l.foldl min a ≤ a ∧ ∀ y ∈ l, l.foldl min a ≤ y
  | [], a => by simp
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_min_le l (min a b)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _), h2⟩

lemma foldl_min_mem : ∀ (l : List ℤ) (a : ℤ), l.foldl min a = a ∨ l.foldl min a ∈ l
  | [], a => by simp
  | b :: l, a => by
    simp only [List.foldl_cons, List.mem_cons]
    rcases foldl_min_mem l (min a b) with h | h
    · rw [h]; rcases min_choice a b with h' | h' <;> rw [h'] <;> simp
    · exact Or.inr (Or.inr h)

lemma foldl_max_ge {γ : Type*} (g : γ → ℕ) :
    ∀ (l : List γ) (a : ℕ), a ≤ l.foldl (fun acc x => max acc (g x)) a ∧
      ∀ y ∈ l, g y ≤ l.foldl (fun acc x => max acc (g x)) a
  | [], a => by simp
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_max_ge g l (max a (g b))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

lemma foldl_max_mem {γ : Type*} (g : γ → ℕ) :
    ∀ (l : List γ) (a : ℕ), l.foldl (fun acc x => max acc (g x)) a = a ∨
      ∃ y ∈ l, g y = l.foldl (fun acc x => max acc (g x)) a
  | [], a => by simp
  | b :: l, a => by
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rcases foldl_max_mem g l (max a (g b)) with h | ⟨y, hy, hgy⟩
    · rw [h]; rcases max_choice a (g b) with h' | h' <;> rw [h'] <;> simp
    · exact Or.inr (Or.inr ⟨y, hy, hgy⟩)

end Lists

/-! ## `coeffs` and `ofList` -/

section Coeffs

variable {K : Type} [Field K] [DecidableEq K]

lemma coeffs_length (u : Poly K) : (coeffs u).length = u.natDegree + 1 := by simp [coeffs]

lemma coeffs_getD (u : Poly K) (j : ℕ) : (coeffs u).getD j 0 = u.coeff j := by
  rw [coeffs, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < u.natDegree + 1
  · simp [h]
  · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none]
    rw [CPolynomial.coeff_toPoly]
    exact (coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)).symm

lemma tp_ofList (cs : List K) (j : ℕ) : (tp (ofList cs)).coeff j = cs.getD j 0 := by
  have h : tp (ofList cs) = ∑ i ∈ Finset.range cs.length, Polynomial.C (cs.getD i 0) * X ^ i := by
    rw [ofList, ← CPolynomial.toPolyRingHom_apply, map_list_sum, List.map_map]
    rw [show (∑ i ∈ Finset.range cs.length, Polynomial.C (cs.getD i 0) * X ^ i) =
      ((List.range cs.length).map fun i => Polynomial.C (cs.getD i 0) * X ^ i).sum from rfl]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, CPolynomial.toPolyRingHom_apply, CPolynomial.toPoly_mul,
      CPolynomial.C_toPoly, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range, not_lt] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]; rfl

end Coeffs

/-! ## The specification of `finPart` -/

section Spec

variable {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [he : Fact (Nat.Prime e.p)]

local notation "𝕂" => PadicAlgCl e.p

lemma norm_p_zpow (z : ℤ) : ‖(((e.p : ℚ) ^ z : ℚ) : 𝕂)‖ = (e.p : ℝ) ^ (-z) := by
  have hp0 : (e.p : ℚ) ≠ 0 := by exact_mod_cast he.out.ne_zero
  rw [Rat.cast_zpow, norm_zpow, norm_rat_K hp0, vq_eq, padicValRat.self he.out.one_lt, ← zpow_mul]
  ring_nf

lemma vEmb_one : vEmb e (1 : QF d) = some 0 := by
  have h1 : (1 : QF d).im = 0 := rfl
  have h2 : (1 : QF d).re = 1 := rfl
  simp only [vEmb, resolved, h1, beq_self_eq_true, Bool.true_or, and_true, ne_eq, one_ne_zero,
    not_false_eq_true, if_true, embQ, h2, zero_mul, add_zero, Option.some.injEq]
  rw [vq_eq]; simp

omit [Fact (¬ IsSquare d)] in
lemma coeff_polyCl (σ : QF d →+* 𝕂) (u : Poly (QF d)) (j : ℕ) :
    (polyCl σ u).coeff j = σ (u.coeff j) := by
  rw [polyCl, coeff_map, CPolynomial.coeff_toPoly]

/-- **What `finPart` says.** -/
theorem finPart_spec {u : Poly (QF d)} (hmon : u.leadingCoeff = 1) (σ : QF d →+* 𝕂)
    (hag : ∀ j (q : ℚ), AgreesAt σ e (u.coeff j * (q : QF d))) {j0 : ℕ} {ub : Poly (ZMod e.p)}
    (h : finPart e u = some (j0, ub)) :
    (finRoots (polyCl σ u)).card = j0 ∧ (tp ub).map zmodK = finRed (polyCl σ u) := by
  have hp1 : (1 : ℝ) < e.p := by exact_mod_cast he.out.one_lt
  simp only [finPart, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨vs, hvs, red, hred, hj, hub⟩ := h
  simp only [coeffs_getD, coeffs_length] at hvs hred
  set vmin := (vs.map Prod.snd).foldl min (vq e.p 1) with hvmin
  set U := polyCl σ u
  have hUm : U.Monic := by
    have : (tp u).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hmon
    exact this.map σ
  obtain ⟨hvs1, hvs2⟩ := mapM_some_mem _ _ _ hvs
  -- every entry of `vs` is a resolved nonzero coefficient
  have hent : ∀ jv ∈ vs, u.coeff jv.1 ≠ 0 ∧ ‖σ (u.coeff jv.1)‖ = (e.p : ℝ) ^ (-jv.2) := by
    intro jv hjv
    obtain ⟨j, hj, hf⟩ := hvs1 jv hjv
    rw [List.mem_filter] at hj
    have hne : u.coeff j ≠ 0 := by simpa using hj.2
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hf
    simp only [vEmb, ne_eq, hne, not_false_eq_true, true_and] at hv
    split_ifs at hv with hres
    cases hv
    refine ⟨hne, ?_⟩
    have := resolved_norm σ (by simpa using hag j 1) hres hne
    simpa using this
  have hcov : ∀ j, u.coeff j ≠ 0 → ∃ v, (j, v) ∈ vs := by
    intro j hj
    have hjn : j ≤ u.natDegree := by
      by_contra hlt
      apply hj
      rw [CPolynomial.coeff_toPoly]
      exact coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
    obtain ⟨y, hy, hf⟩ := hvs2 j (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa using hj⟩)
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact ⟨v, hy⟩
  -- `vmin` is the least valuation, and it is attained (the leading coefficient has valuation 0)
  obtain ⟨hmin0, hminle⟩ := foldl_min_le (vs.map Prod.snd) (vq e.p 1)
  have hvq1 : vq e.p 1 = 0 := by rw [vq_eq]; simp
  have hlead : (u.natDegree, (0 : ℤ)) ∈ vs := by
    have hl : u.coeff u.natDegree = 1 := hmon
    obtain ⟨y, hy, hf⟩ := hvs2 u.natDegree (List.mem_filter.2 ⟨List.mem_range.2 (by omega),
      by simp [hl]⟩)
    rw [hl, vEmb_one] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    rw [hf]; exact hy
  have hatt : ∃ jv ∈ vs, jv.2 = vmin := by
    rcases foldl_min_mem (vs.map Prod.snd) (vq e.p 1) with h0 | hm
    · exact ⟨_, hlead, by rw [← hvmin] at h0; rw [h0, hvq1]⟩
    · obtain ⟨jv, hjv, hjv2⟩ := List.mem_map.1 hm; exact ⟨jv, hjv, hjv2⟩
  set F := vs.filter fun jv => decide (jv.2 = vmin)
  obtain ⟨-, hFle⟩ := foldl_max_ge (fun jv : ℕ × ℤ => jv.1) F 0
  have hj0mem : ∃ jv ∈ vs, jv.2 = vmin ∧ jv.1 = j0 := by
    obtain ⟨jv, hjv, hjv2⟩ := hatt
    have hjvF : jv ∈ F := List.mem_filter.2 ⟨hjv, by simpa using hjv2⟩
    rcases foldl_max_mem (fun jv : ℕ × ℤ => jv.1) F 0 with h0 | ⟨y, hy, hgy⟩
    · have := hFle jv hjvF
      rw [h0] at this
      refine ⟨jv, hjv, hjv2, ?_⟩
      rw [← hj, h0]; simpa using this
    · obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
      exact ⟨y, hy1, by simpa using hy2, by rw [← hj]; exact hgy⟩
  -- the scale `κ = p^{−vmin}`
  set κ : 𝕂 := (((e.p : ℚ) ^ (-vmin) : ℚ) : 𝕂)
  have hκ : ‖κ‖ = (e.p : ℝ) ^ vmin := by rw [norm_p_zpow, neg_neg]
  have hσq : ∀ j, σ (u.coeff j * (((e.p : ℚ) ^ (-vmin) : ℚ) : QF d)) = κ * U.coeff j := by
    intro j; rw [map_mul, map_ratCast, coeff_polyCl, mul_comm]
  have hnorm : ∀ j, u.coeff j ≠ 0 → ∃ v, (j, v) ∈ vs ∧ ‖κ * U.coeff j‖ = (e.p : ℝ) ^ (vmin - v) := by
    intro j hj
    obtain ⟨v, hv⟩ := hcov j hj
    refine ⟨v, hv, ?_⟩
    rw [norm_mul, hκ, coeff_polyCl, (hent _ hv).2, ← zpow_add₀ (by positivity)]
    ring_nf
  have hint : ∀ j, ‖κ * U.coeff j‖ ≤ 1 := by
    intro j
    by_cases hj : u.coeff j = 0
    · rw [coeff_polyCl, hj, map_zero, mul_zero, norm_zero]; exact zero_le_one
    · obtain ⟨v, hv, hn⟩ := hnorm j hj
      rw [hn]
      exact zpow_le_one_of_nonpos₀ hp1.le (by have := hminle v (List.mem_map.2 ⟨_, hv, rfl⟩); omega)
  have hj0 : ‖κ * U.coeff j0‖ = 1 := by
    obtain ⟨jv, hjv, hjv2, hjv1⟩ := hj0mem
    have hne := (hent jv hjv).1
    rw [hjv1] at hne
    obtain ⟨v, hv, hn⟩ := hnorm j0 hne
    rw [hn]
    -- `v` is `jv.2 = vmin` (one entry per index)
    have hv' : v = vmin := by
      have h1 := (hent _ hv).2
      have h2 := (hent _ hjv).2
      rw [hjv1] at h2
      rw [h1] at h2
      have := zpow_right_injective₀ (by positivity : (0 : ℝ) < e.p) hp1.ne' h2
      simp only [neg_inj] at this
      rw [this, hjv2]
    rw [hv', sub_self, zpow_zero]
  have habove : ∀ j, j0 < j → ‖κ * U.coeff j‖ < 1 := by
    intro j hjj
    by_cases hz : u.coeff j = 0
    · rw [coeff_polyCl, hz, map_zero, mul_zero, norm_zero]; exact zero_lt_one
    · obtain ⟨v, hv, hn⟩ := hnorm j hz
      rw [hn]
      have hle := hminle v (List.mem_map.2 ⟨_, hv, rfl⟩)
      have hne : v ≠ vmin := by
        intro hveq
        have := hFle (j, v) (List.mem_filter.2 ⟨hv, by simpa using hveq⟩)
        rw [hj] at this
        exact absurd this (not_le.2 hjj)
      exact zpow_lt_one_of_neg₀ hp1 (by omega)
  obtain ⟨hcard, μ, hμ, hrd⟩ := newton_poly hUm hint hj0 habove
  refine ⟨hcard, ?_⟩
  -- the reductions
  have hredj : ∀ j ≤ j0, zmodK (red.getD j 0) = μ * (finRed U).coeff j := by
    intro j hjle
    have := mapM_some_getD _ _ _ hred j (by rw [List.length_range, hj]; omega)
    rw [List.getElem_range] at this
    obtain ⟨x, hx, hxr⟩ := redEmb_spec σ (hag j _) this
    rw [← hxr, ← rd_coe, hx, hσq, hrd]
  have hdeg : (finRed U).natDegree = j0 := by rw [finRed_natDegree, hcard]
  have hmap : (tp (ofList red)).map zmodK = C μ * finRed U := by
    ext j
    rw [coeff_map, tp_ofList, coeff_C_mul]
    by_cases hjle : j ≤ j0
    · exact hredj j hjle
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (finRed U).natDegree < j), mul_zero]
      have hlen : red.length = j0 + 1 := by
        rw [mapM_some_length _ _ _ hred, List.length_range, hj]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  have hlc : zmodK (tp (ofList red)).leadingCoeff = μ := by
    rw [← leadingCoeff_map, hmap, leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 hμ),
      (finRed_monic U).leadingCoeff, mul_one]
  rw [← hub, tp_monicize, Polynomial.map_mul, map_C, map_inv₀, hlc, hmap, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ hμ, C_1, one_mul]

end Spec

end Risch.JacK

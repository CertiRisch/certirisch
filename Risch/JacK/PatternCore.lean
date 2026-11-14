import Risch.JacK.RedPoly
import Risch.JacK.Pattern
import Risch.JacK.Defs

/-!
# ADR 0027 T7, part 6: the disc pattern from the reduced data (stage K4)

The checker's conditions, read over `𝕂 = ℚ̄_p` (`pattern_core`): `U` monic of degree `≤ g < p`,
`V(α)² = F(α)` at its roots, `F` integral of degree `≤ 2g + 1`; the reduced integral roots are the
centres `cᵢ` with multiplicities `nᵢ` (distinct mod `p`); even `nᵢ` where `F̄(cᵢ) = 0`; `a` not a
centre; and at every other centre the trace `Σ_α V(α) Wᵢ(α) (α − a)^{−M}` (`M = #centres + g`,
`Wᵢ = ∏_{j ≠ i}(x − cⱼ)`) lies in `𝓂`. Then `(U, V)` has the disc pattern (K1).

Per root `α`, the term `tᵢ(α)` is integral. If `‖α‖ > 1`, then `‖tᵢ‖² ≤ ‖α‖^{2g+1+2(#c−1)−2M} < 1`. If `ᾱ = cⱼ` with
`j ≠ i`, then `t̄ᵢ = 0`. On the disc of `cᵢ`, `t̄ᵢ = ±ȳ_c · wb · qb`. So the reduced trace is `(#A − #B) ȳ_c wb qb`,
and `|#A − #B| ≤ g < p`.
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-! ## Multiset helpers -/

section MS

variable {α β : Type*}

lemma sum_map_ite_zero [AddCommMonoid β] (s : Multiset α) (P : α → Prop) [DecidablePred P]
    (f : α → β) : (s.map fun a => if P a then f a else 0).sum = ((s.filter P).map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : P a
    · simp [h, ih, Multiset.filter_cons_of_pos _ h]
    · simp [h, ih, Multiset.filter_cons_of_neg _ h]

lemma sum_map_pm [AddCommGroup β] (s : Multiset α) (P : α → Prop) [DecidablePred P] (x : β) :
    (s.map fun a => if P a then x else -x).sum =
      ((s.filter P).card : ℤ) • x - ((s.filter fun a => ¬ P a).card : ℤ) • x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : P a
    · rw [Multiset.map_cons, Multiset.sum_cons, if_pos h, ih, Multiset.filter_cons_of_pos _ h,
        Multiset.filter_cons_of_neg (p := fun a => ¬ P a) _ (not_not.2 h), Multiset.card_cons]
      push_cast; rw [add_smul, one_smul]; abel
    · rw [Multiset.map_cons, Multiset.sum_cons, if_neg h, ih, Multiset.filter_cons_of_neg _ h,
        Multiset.filter_cons_of_pos (p := fun a => ¬ P a) _ h, Multiset.card_cons]
      push_cast; rw [add_smul, one_smul]; abel

lemma filter_and (s : Multiset α) (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    s.filter (fun x => A x ∧ B x) = (s.filter A).filter B := by
  rw [Multiset.filter_filter]; exact Multiset.filter_congr fun _ _ => and_comm

end MS

/-! ## Reductions of units -/

lemma rd_inv {x : 𝕂} (hx : ‖x‖ = 1) : ‖x⁻¹‖ = 1 ∧ rd x⁻¹ = (rd x)⁻¹ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hi : ‖x⁻¹‖ = 1 := by rw [norm_inv, hx, inv_one]
  refine ⟨hi, ?_⟩
  have h1 : rd x * rd x⁻¹ = 1 := by
    rw [← rd_mul hx.le hi.le, mul_inv_cancel₀ hx0, rd_one]
  exact (eq_inv_of_mul_eq_one_right h1)

lemma norm_eq_one_of_rd_ne {x y : 𝕂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : rd x ≠ rd y) :
    ‖x - y‖ = 1 := by
  have hs : ‖x - y‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max x (-y)
    rw [norm_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le hx hy)
  refine norm_eq_one_of_rd_ne_zero hs ?_
  rw [rd_sub hx hy]; exact sub_ne_zero.2 h

lemma rd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → 𝕂) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 ∧ rd (∏ i ∈ s, f i) = ∏ i ∈ s, rd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, norm_one, le_refl, true_and]; exact rd_one
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfa := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, rd_mul hfa h1, h2, norm_mul]
    exact ⟨mul_le_one₀ hfa (norm_nonneg _) h1, rfl⟩

lemma norm_le_one_of_disc {α c : 𝕂} (hc : ‖c‖ ≤ 1) (h : ‖α - c‖ < 1) : ‖α‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (α - c) c
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le hc)

/-! ## The core -/

section Core

variable {F U V : Polynomial (PadicAlgCl p)} {g m a : ℕ} {cc nn : ℕ → ℕ}

/-- `Wᵢ(α) = ∏_{j ≠ i} (α − cⱼ)`. -/
noncomputable def Wv (m : ℕ) (cc : ℕ → ℕ) (i : ℕ) (α : 𝕂) : 𝕂 :=
  ∏ j ∈ (Finset.range m).erase i, (α - (cc j : 𝕂))

lemma roots_int_centre
    (hfin : finRed U = ∏ j ∈ Finset.range m, (X - C ((cc j : 𝓀[𝕂]))) ^ nn j)
    {α : 𝕂} (hα : α ∈ U.roots) (hα1 : ‖α‖ ≤ 1) : ∃ k < m, rd α = cc k := by
  have hmem : rd α ∈ (finRed U).roots := by
    rw [finRed_roots]; exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hα, hα1⟩)
  rw [hfin, roots_prod _ _ (Monic.ne_zero (monic_prod_of_monic _ _ fun j _ =>
    (monic_X_sub_C _).pow _))] at hmem
  obtain ⟨k, hk, hk2⟩ := Multiset.mem_bind.1 hmem
  rw [roots_pow, roots_X_sub_C] at hk2
  refine ⟨k, Finset.mem_range.1 hk, ?_⟩
  exact Multiset.eq_of_mem_replicate (by rwa [Multiset.nsmul_singleton] at hk2)

open Classical in
lemma disc_card
    (hfin : finRed U = ∏ j ∈ Finset.range m, (X - C ((cc j : 𝓀[𝕂]))) ^ nn j)
    {c : 𝕂} (hc : ‖c‖ ≤ 1) :
    (U.roots.filter fun α => ‖α - c‖ < 1).card =
      ∑ j ∈ Finset.range m, if (cc j : 𝓀[𝕂]) = rd c then nn j else 0 := by
  classical
  have hD : (U.roots.filter fun α => ‖α - c‖ < 1) = (finRoots U).filter fun α => rd c = rd α := by
    rw [finRoots, Multiset.filter_filter]
    refine Multiset.filter_congr fun α _ => ?_
    constructor
    · intro h
      have h1 := norm_le_one_of_disc hc h
      exact ⟨((rd_eq_iff h1 hc).2 h).symm, h1⟩
    · rintro ⟨h2, h1⟩
      exact (rd_eq_iff h1 hc).1 h2.symm
  have hcm : ((finRoots U).filter fun α => rd c = rd α).card =
      Multiset.count (rd c) ((finRoots U).map rd) := by
    rw [Multiset.count_map]
  rw [hD, hcm, ← finRed_roots, hfin, roots_prod _ _ (Monic.ne_zero
    (monic_prod_of_monic _ _ fun j _ => (monic_X_sub_C _).pow _)), Multiset.count_bind]
  rw [Finset.sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun j _ => ?_
  rw [roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

lemma norm_V_le (hF : IntPoly F) (hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α)
    {α : 𝕂} (hα : α ∈ U.roots) (hα1 : ‖α‖ ≤ 1) : ‖V.eval α‖ ≤ 1 := by
  have h := norm_eval_le_one hF hα1
  rw [← hroot α hα, norm_pow] at h
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma rd_V_sq (hF : IntPoly F) (hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α)
    {α : 𝕂} (hα : α ∈ U.roots) (hα1 : ‖α‖ ≤ 1) :
    rd (V.eval α) ^ 2 = (redP F).eval (rd α) := by
  rw [← rd_pow (norm_V_le hF hroot hα hα1), hroot α hα, rd_eval hF hα1]

lemma norm_Wv_le {i : ℕ} (hi : i < m) {α : 𝕂} (hα : 1 ≤ ‖α‖) :
    ‖Wv m cc i α‖ ≤ ‖α‖ ^ (m - 1) := by
  rw [Wv, norm_prod]
  have hcard : ((Finset.range m).erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]
  rw [← hcard, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
  have := IsUltrametricDist.norm_add_le_max α (-(cc j : 𝕂))
  rw [norm_neg, ← sub_eq_add_neg] at this
  exact this.trans (max_le le_rfl ((norm_natCast_le _).trans hα))

lemma norm_sub_nat_far {α : 𝕂} (hα : 1 < ‖α‖) (a : ℕ) : ‖α - (a : 𝕂)‖ = ‖α‖ := by
  refine norm_eq_of_sub_lt ?_
  rw [sub_sub_cancel_left, norm_neg]
  exact lt_of_le_of_lt (norm_natCast_le a) hα

/-- **Far roots contribute to `𝓂`.** -/
lemma term_far (hF : IntPoly F) (hFdeg : F.natDegree ≤ 2 * g + 1)
    (hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α) {i : ℕ} (hi : i < m)
    {α : 𝕂} (hα : α ∈ U.roots) (hfar : 1 < ‖α‖) :
    ‖V.eval α * Wv m cc i α * ((α - (a : 𝕂)) ^ (m + g))⁻¹‖ < 1 := by
  set r := ‖α‖
  have hr0 : 0 < r := by linarith
  have hV : ‖V.eval α‖ ^ 2 ≤ r ^ (2 * g + 1) := by
    rw [← norm_pow, hroot α hα]
    exact (norm_eval_le_pow hF hfar.le).trans (pow_le_pow_right₀ hfar.le hFdeg)
  have hW := norm_Wv_le (cc := cc) hi hfar.le
  have hQ : ‖((α - (a : 𝕂)) ^ (m + g))⁻¹‖ = (r ^ (m + g))⁻¹ := by
    rw [norm_inv, norm_pow, norm_sub_nat_far hfar]
  rw [norm_mul, norm_mul, hQ]
  have hsq : (‖V.eval α‖ * ‖Wv m cc i α‖ * (r ^ (m + g))⁻¹) ^ 2 < 1 := by
    rw [mul_pow, mul_pow, inv_pow, ← pow_mul]
    have hW2 : ‖Wv m cc i α‖ ^ 2 ≤ r ^ (2 * (m - 1)) := by
      rw [pow_mul']; exact pow_le_pow_left₀ (norm_nonneg _) hW 2
    have hnum : ‖V.eval α‖ ^ 2 * ‖Wv m cc i α‖ ^ 2 ≤ r ^ (2 * g + 1 + 2 * (m - 1)) := by
      rw [pow_add]; exact mul_le_mul hV hW2 (by positivity) (by positivity)
    have hexp : 2 * g + 1 + 2 * (m - 1) < (m + g) * 2 := by omega
    rw [mul_inv_lt_iff₀ (by positivity), one_mul]
    exact lt_of_le_of_lt hnum (pow_lt_pow_right₀ hfar hexp)
  have h0 : 0 ≤ ‖V.eval α‖ * ‖Wv m cc i α‖ * (r ^ (m + g))⁻¹ := by positivity
  nlinarith

/-- **Integral roots: the term is integral, with an explicit reduction.** -/
lemma term_int (hF : IntPoly F)
    (hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α)
    (hfin : finRed U = ∏ j ∈ Finset.range m, (X - C ((cc j : 𝓀[𝕂]))) ^ nn j)
    (ha : ∀ j < m, (a : 𝓀[𝕂]) ≠ cc j) (i : ℕ)
    {α : 𝕂} (hα : α ∈ U.roots) (hα1 : ‖α‖ ≤ 1) :
    ‖V.eval α * Wv m cc i α * ((α - (a : 𝕂)) ^ (m + g))⁻¹‖ ≤ 1 ∧
      rd (V.eval α * Wv m cc i α * ((α - (a : 𝕂)) ^ (m + g))⁻¹) =
        rd (V.eval α) * (∏ j ∈ (Finset.range m).erase i, (rd α - (cc j : 𝓀[𝕂]))) *
          ((rd α - (a : 𝓀[𝕂])) ^ (m + g))⁻¹ := by
  obtain ⟨k, hk, hrk⟩ := roots_int_centre hfin hα hα1
  have hV := norm_V_le hF hroot hα hα1
  have hsub : ∀ n : ℕ, ‖α - (n : 𝕂)‖ ≤ 1 ∧ rd (α - (n : 𝕂)) = rd α - (n : 𝓀[𝕂]) := fun n =>
    ⟨(IsUltrametricDist.norm_add_le_max α (-(n : 𝕂))).trans_eq' (by rw [sub_eq_add_neg]) |>.trans
      (max_le hα1 (by rw [norm_neg]; exact norm_natCast_le n)),
     by rw [rd_sub hα1 (norm_natCast_le n), rd_natCast]⟩
  obtain ⟨hW1, hW2⟩ := rd_finset_prod ((Finset.range m).erase i) (fun j => α - (cc j : 𝕂))
    fun j _ => (hsub (cc j)).1
  have hane : rd α ≠ rd (a : 𝕂) := by rw [hrk, rd_natCast]; exact (ha k hk).symm
  have ha1 : ‖α - (a : 𝕂)‖ = 1 := norm_eq_one_of_rd_ne hα1 (norm_natCast_le a) hane
  have hpow1 : ‖(α - (a : 𝕂)) ^ (m + g)‖ = 1 := by rw [norm_pow, ha1, one_pow]
  obtain ⟨hQ1, hQ2⟩ := rd_inv hpow1
  rw [rd_pow ha1.le, (hsub a).2] at hQ2
  have hVW : ‖V.eval α * Wv m cc i α‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ hV (norm_nonneg _) hW1
  refine ⟨by rw [norm_mul, hQ1, mul_one]; exact hVW, ?_⟩
  rw [rd_mul hVW hQ1.le, show Wv m cc i α = ∏ j ∈ (Finset.range m).erase i, (α - (cc j : 𝕂))
    from rfl, rd_mul hV hW1, hW2, hQ2]
  congr 2
  exact Finset.prod_congr rfl fun j _ => (hsub (cc j)).2

/-- **The core of T7.** -/
theorem pattern_core (hUg : U.natDegree ≤ g) (hgp : g < p)
    (hF : IntPoly F) (hFdeg : F.natDegree ≤ 2 * g + 1)
    (hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α)
    (hfin : finRed U = ∏ j ∈ Finset.range m, (X - C ((cc j : 𝓀[𝕂]))) ^ nn j)
    (hdist : ∀ j < m, ∀ k < m, (cc j : 𝓀[𝕂]) = cc k → j = k)
    (ha : ∀ j < m, (a : 𝓀[𝕂]) ≠ cc j)
    (hW : ∀ i < m, (redP F).eval (cc i : 𝓀[𝕂]) = 0 → Even (nn i))
    (htr : ∀ i < m, (redP F).eval (cc i : 𝓀[𝕂]) ≠ 0 →
      ‖(U.roots.map fun α => V.eval α * Wv m cc i α * ((α - (a : 𝕂)) ^ (m + g))⁻¹).sum‖ < 1) :
    K1Pattern F U V := by
  classical
  intro c hc yc hyc
  have hyc1 : ‖yc‖ ≤ 1 := by
    have h := norm_eval_le_one hF hc
    rw [← hyc, norm_pow] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hFc : (redP F).eval (rd c) = rd yc ^ 2 := by
    rw [← rd_eval hF hc, ← hyc, rd_pow hyc1]
  set D := U.roots.filter fun α => ‖α - c‖ < 1 with hDdef
  have hcard := disc_card (U := U) hfin (nn := nn) hc
  rw [← hDdef] at hcard
  -- either no centre reduces to `c̄`, or exactly one does
  by_cases hex : ∃ i < m, (cc i : 𝓀[𝕂]) = rd c
  swap
  · push Not at hex
    have hD0 : D = 0 := by
      rw [← Multiset.card_eq_zero, hcard]
      exact Finset.sum_eq_zero fun j hj => if_neg (hex j (Finset.mem_range.1 hj))
    refine ⟨fun _ => by rw [hD0]; exact ⟨0, rfl⟩, fun _ => ?_⟩
    rw [filter_and, filter_and, ← hDdef, hD0]
    simp
  obtain ⟨i, hi, hic⟩ := hex
  have hDi : D.card = nn i := by
    rw [hcard, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi), if_pos hic]
    intro j hj hji
    rw [if_neg]
    intro h
    exact hji (hdist j (Finset.mem_range.1 hj) i hi (h.trans hic.symm))
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · -- a Weierstrass disc
    rw [hDi]
    refine hW i hi ?_
    rw [hic, hFc, (rd_eq_zero_iff hyc1).2 hy]; ring
  · -- a pair disc
    have hy0 : rd yc ≠ 0 := fun h => by
      rw [rd_eq_zero_iff hyc1] at h; linarith
    rw [filter_and, filter_and, ← hDdef]
    -- on the disc, `V(α) ≡ ±y_c`
    have hDint : ∀ α ∈ D, α ∈ U.roots ∧ ‖α‖ ≤ 1 ∧ rd α = cc i := by
      intro α hα
      obtain ⟨hα1, hα2⟩ := Multiset.mem_filter.1 hα
      have h1 := norm_le_one_of_disc hc hα2
      exact ⟨hα1, h1, ((rd_eq_iff h1 hc).2 hα2).trans hic.symm⟩
    have hpm : ∀ α ∈ D, rd (V.eval α) = rd yc ∨ rd (V.eval α) = -rd yc := by
      intro α hα
      obtain ⟨hα1, h1, h2⟩ := hDint α hα
      have := rd_V_sq hF hroot hα1 h1
      rw [h2, hic, hFc] at this
      exact sq_eq_sq_iff_eq_or_eq_neg.1 this
    have hnear : ∀ α ∈ D, (‖V.eval α - yc‖ < 1 ↔ rd (V.eval α) = rd yc) := by
      intro α hα
      obtain ⟨hα1, h1, -⟩ := hDint α hα
      exact (rd_eq_iff (norm_V_le hF hroot hα1 h1) hyc1).symm
    have hnear' : ∀ α ∈ D, (‖V.eval α + yc‖ < 1 ↔ rd (V.eval α) = -rd yc) := by
      intro α hα
      obtain ⟨hα1, h1, -⟩ := hDint α hα
      have hn : ‖-yc‖ ≤ 1 := by rw [norm_neg]; exact hyc1
      rw [← rd_neg hyc1, rd_eq_iff (norm_V_le hF hroot hα1 h1) hn, sub_neg_eq_add]
    by_cases hp2 : p = 2
    · -- characteristic 2: `ȳ = −ȳ`
      have h2 : (2 : 𝓀[𝕂]) = 0 := by
        have : ((2 : ℕ) : 𝓀[𝕂]) = 0 := by
          rw [CharP.cast_eq_zero_iff 𝓀[𝕂] p]; exact ⟨1, by omega⟩
        exact_mod_cast this
      have hneg : -rd yc = rd yc := by
        rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
      congr 1
      refine Multiset.filter_congr fun α hα => ?_
      rw [hnear α hα, hnear' α hα, hneg]
    · -- odd `p`: the reduced trace is `(#A − #B) ȳ wb qb`
      have h2 : (2 : 𝓀[𝕂]) ≠ 0 := by
        intro h
        have : ((2 : ℕ) : 𝓀[𝕂]) = 0 := by exact_mod_cast h
        rw [CharP.cast_eq_zero_iff 𝓀[𝕂] p] at this
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
      have hne : rd yc ≠ -rd yc := by
        intro h
        have : (2 : 𝓀[𝕂]) * rd yc = 0 := by linear_combination h
        exact hy0 ((mul_eq_zero.1 this).resolve_left h2)
      have hBA : D.filter (fun α => ‖V.eval α + yc‖ < 1) =
          D.filter (fun α => ¬ ‖V.eval α - yc‖ < 1) := by
        refine Multiset.filter_congr fun α hα => ?_
        rw [hnear α hα, hnear' α hα]
        rcases hpm α hα with h | h
        · rw [h]; exact ⟨fun h' => absurd h' hne, fun h' => absurd rfl h'⟩
        · rw [h]; exact ⟨fun _ h' => hne h'.symm, fun _ => rfl⟩
      set wb := ∏ j ∈ (Finset.range m).erase i, ((cc i : 𝓀[𝕂]) - (cc j : 𝓀[𝕂]))
      set qb := (((cc i : 𝓀[𝕂]) - (a : 𝓀[𝕂])) ^ (m + g))⁻¹
      have hw : wb ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => ?_
        obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
        exact hji (hdist j (Finset.mem_range.1 hj) i hi h.symm)
      have hq : qb ≠ 0 := inv_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (ha i hi).symm))
      -- each term's reduction
      set t := fun α : 𝕂 => V.eval α * Wv m cc i α * ((α - (a : 𝕂)) ^ (m + g))⁻¹
      have hterm : ∀ α ∈ U.roots, ‖t α‖ ≤ 1 ∧
          rd (t α) = if ‖α - c‖ < 1 then rd (V.eval α) * wb * qb else 0 := by
        intro α hα
        by_cases hα1 : ‖α‖ ≤ 1
        · obtain ⟨h1, h2⟩ := term_int (g := g) (m := m) (a := a) (cc := cc) hF hroot hfin ha i hα hα1
          refine ⟨h1, ?_⟩
          rw [h2]
          split_ifs with hD
          · rw [((rd_eq_iff hα1 hc).2 hD).trans hic.symm]
          · obtain ⟨k, hk, hrk⟩ := roots_int_centre hfin hα hα1
            have hki : k ≠ i := by
              rintro rfl
              exact hD ((rd_eq_iff hα1 hc).1 (hrk.trans hic))
            rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hki, Finset.mem_range.2 hk⟩)
              (by rw [hrk, sub_self])]
            ring
        · have hfar : 1 < ‖α‖ := not_le.1 hα1
          have hsmall := term_far (cc := cc) (a := a) hF hFdeg hroot hi hα hfar
          refine ⟨hsmall.le, ?_⟩
          rw [(rd_eq_zero_iff hsmall.le).2 hsmall, if_neg]
          intro hD
          exact hα1 (norm_le_one_of_disc hc hD)
      -- the reduced trace
      obtain ⟨-, hsum⟩ := rd_multiset_sum (U.roots.map t) (by
        intro x hx
        obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
        exact (hterm α hα).1)
      have hS0 : rd (U.roots.map t).sum = 0 :=
        (rd_eq_zero_iff (rd_multiset_sum (U.roots.map t) (by
          intro x hx
          obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
          exact (hterm α hα).1)).1).2 (htr i hi (by rw [hic, hFc]; exact pow_ne_zero 2 hy0))
      rw [hsum, Multiset.map_map] at hS0
      have hmap : (U.roots.map (rd ∘ t)) =
          U.roots.map fun α => if ‖α - c‖ < 1 then rd (V.eval α) * wb * qb else 0 :=
        Multiset.map_congr rfl fun α hα => (hterm α hα).2
      rw [hmap, sum_map_ite_zero, ← hDdef] at hS0
      have hpmD : (D.map fun α => rd (V.eval α) * wb * qb) =
          D.map fun α => (if ‖V.eval α - yc‖ < 1 then rd yc else -rd yc) * (wb * qb) := by
        refine Multiset.map_congr rfl fun α hα => ?_
        rw [mul_assoc]
        congr 1
        split_ifs with h
        · exact (hnear α hα).1 h
        · rcases hpm α hα with h' | h'
          · exact absurd ((hnear α hα).2 h') h
          · exact h'
      rw [hpmD, Multiset.sum_map_mul_right, sum_map_pm, ← hBA] at hS0
      have hz : (Int.cast (((D.filter fun α => ‖V.eval α - yc‖ < 1).card : ℤ) -
          ((D.filter fun α => ‖V.eval α + yc‖ < 1).card : ℤ)) : 𝓀[𝕂]) = 0 := by
        rw [← sub_smul, zsmul_eq_mul] at hS0
        have := (mul_eq_zero.1 hS0).resolve_right (mul_ne_zero hw hq)
        exact_mod_cast (mul_eq_zero.1 this).resolve_right hy0
      rw [CharP.intCast_eq_zero_iff 𝓀[𝕂] p] at hz
      have hle : ∀ P : 𝕂 → Prop, [DecidablePred P] → (D.filter P).card ≤ g := fun P _ =>
        (Multiset.card_le_card (Multiset.filter_le _ _)).trans
          ((Multiset.card_le_card (Multiset.filter_le _ _)).trans
            ((Polynomial.card_roots' U).trans hUg))
      have h1 := hle (fun α => ‖V.eval α - yc‖ < 1)
      have h2 := hle (fun α => ‖V.eval α + yc‖ < 1)
      have := Int.eq_zero_of_abs_lt_dvd hz (by
        rw [abs_lt]; constructor <;> omega)
      omega

end Core

end Risch.JacK

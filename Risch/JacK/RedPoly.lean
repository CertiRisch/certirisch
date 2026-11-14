import Risch.JacK.NewtonPoly

/-!
# ADR 0027 T7, part 5: integral polynomials over `ℚ̄_p` and their reductions (stage K4)

For `G` with integral coefficients: at an integral point the value is integral and reduces to
`Ḡ(ᾱ)` (`rd_eval`); off the unit disc `‖G(α)‖ ≤ ‖α‖^{deg G}` (`norm_eval_le_pow`). Reduction is
additive on multisets of integral elements (`rd_multiset_sum`).
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ι" => algebraMap 𝒪[𝕂] 𝕂

/-- `G` has integral coefficients. -/
def IntPoly (G : 𝕂[X]) : Prop := ∀ k, ‖G.coeff k‖ ≤ 1

/-- `G` over `𝒪[𝕂]` (coefficients `lift`ed). -/
noncomputable def intLift (G : 𝕂[X]) : 𝒪[𝕂][X] :=
  ∑ k ∈ Finset.range (G.natDegree + 1), C (lift (G.coeff k)) * X ^ k

lemma coeff_intLift (G : 𝕂[X]) (k : ℕ) : (intLift G).coeff k = lift (G.coeff k) := by
  rw [intLift, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact (Subtype.ext (lift_coe (by simp))).symm

lemma intLift_map {G : 𝕂[X]} (hG : IntPoly G) : (intLift G).map ι = G := by
  ext k; rw [coeff_map, coeff_intLift]; exact lift_coe (hG k)

lemma eval_intLift {G : 𝕂[X]} (hG : IntPoly G) {α : 𝕂} (hα : ‖α‖ ≤ 1) :
    G.eval α = (((intLift G).eval (lift α) : 𝒪[𝕂]) : 𝕂) := by
  conv_lhs => rw [← intLift_map hG, ← lift_coe hα]
  rw [eval_map]
  exact eval₂_at_apply (algebraMap 𝒪[𝕂] 𝕂) (lift α)

lemma norm_eval_le_one {G : 𝕂[X]} (hG : IntPoly G) {α : 𝕂} (hα : ‖α‖ ≤ 1) : ‖G.eval α‖ ≤ 1 := by
  rw [eval_intLift hG hα]; exact (mem_integer_iff' _).1 (Subtype.prop _)

/-- The reduction of `G`. -/
noncomputable def redP (G : 𝕂[X]) : 𝓀[𝕂][X] := (intLift G).map resK

lemma coeff_redP (G : 𝕂[X]) (k : ℕ) : (redP G).coeff k = rd (G.coeff k) := by
  rw [redP, coeff_map, coeff_intLift]; rfl

lemma rd_eval {G : 𝕂[X]} (hG : IntPoly G) {α : 𝕂} (hα : ‖α‖ ≤ 1) :
    rd (G.eval α) = (redP G).eval (rd α) := by
  rw [eval_intLift hG hα, rd_coe, redP, eval_map, rd]
  exact (eval₂_at_apply resK (lift α)).symm

lemma norm_eval_le_pow {G : 𝕂[X]} (hG : IntPoly G) {α : 𝕂} (hα : 1 ≤ ‖α‖) :
    ‖G.eval α‖ ≤ ‖α‖ ^ G.natDegree := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [norm_mul, norm_pow]
  calc ‖G.coeff k‖ * ‖α‖ ^ k ≤ 1 * ‖α‖ ^ k :=
        mul_le_mul_of_nonneg_right (hG k) (by positivity)
    _ = ‖α‖ ^ k := one_mul _
    _ ≤ ‖α‖ ^ G.natDegree := pow_le_pow_right₀ hα (by omega)

/-! ## Reduction of sums, powers, constants -/

lemma norm_add_le_one {x y : 𝕂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma rd_multiset_sum (s : Multiset 𝕂) (h : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ‖s.sum‖ ≤ 1 ∧ rd s.sum = (s.map rd).sum := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.sum_zero, norm_zero, zero_le_one, Multiset.map_zero, true_and];
             rw [show (0 : 𝕂) = ((0 : 𝒪[𝕂]) : 𝕂) from rfl, rd_coe, map_zero]
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, rd_add ha h1, h2]
    exact ⟨norm_add_le_one ha h1, rfl⟩

lemma rd_pow {x : 𝕂} (hx : ‖x‖ ≤ 1) (n : ℕ) : rd (x ^ n) = rd x ^ n := by
  have : x ^ n = ((lift x ^ n : 𝒪[𝕂]) : 𝕂) := by
    rw [SubmonoidClass.coe_pow, lift_coe hx]
  rw [this, rd_coe, map_pow, rd]

lemma rd_neg {x : 𝕂} (hx : ‖x‖ ≤ 1) : rd (-x) = -rd x := by
  have : -x = ((-lift x : 𝒪[𝕂]) : 𝕂) := by
    rw [NegMemClass.coe_neg, lift_coe hx]
  rw [this, rd_coe, map_neg, rd]

lemma norm_natCast_le (n : ℕ) : ‖(n : 𝕂)‖ ≤ 1 := by
  rw [show (n : 𝕂) = ((n : 𝒪[𝕂]) : 𝕂) by push_cast; rfl]
  exact (mem_integer_iff' _).1 (Subtype.prop _)

lemma rd_natCast (n : ℕ) : rd (n : 𝕂) = (n : 𝓀[𝕂]) := by
  rw [show (n : 𝕂) = ((n : 𝒪[𝕂]) : 𝕂) by push_cast; rfl, rd_coe, map_natCast]

lemma norm_list_prod_le_one (l : List 𝕂) (h : ∀ x ∈ l, ‖x‖ ≤ 1) :
    ‖l.prod‖ ≤ 1 ∧ rd l.prod = (l.map rd).prod := by
  induction l with
  | nil => simp only [List.prod_nil, norm_one, le_refl, List.map_nil, true_and]; exact rd_one
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    rw [List.prod_cons, List.map_cons, List.prod_cons, rd_mul ha h1, h2, norm_mul]
    exact ⟨mul_le_one₀ ha (norm_nonneg _) h1, rfl⟩

end Risch.JacK

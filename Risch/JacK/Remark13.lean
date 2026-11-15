import Risch.JacK.PatternCore
import Risch.JacK.UnramLift

/-!
# ADR 0027 K6 (F9): THEOREM-K Remark 1.3 — rational centres in genus `≤ 3`

Under the disc pattern every centre carries at least two of `u`'s integral roots
(`two_le_disc`). With at most three integral roots there is a single centre (`finRed_eq_pow`), and
since `ū_fin = (x − ξ)^n` has coefficients in `F_p` with `n < p`, the centre is `F_p`-rational
(`rational_centre`).
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {F U V : Polynomial (PadicAlgCl p)}

lemma card_filter_add_le {α : Type*} (D : Multiset α) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a, ¬ (P a ∧ Q a)) :
    (D.filter P).card + (D.filter Q).card ≤ D.card := by
  classical
  rw [← Multiset.card_add]
  refine Multiset.card_le_card (Multiset.le_iff_count.2 fun a => ?_)
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
  by_cases hP : P a
  · rw [if_pos hP, if_neg fun hQ => h a ⟨hP, hQ⟩, add_zero]
  · rw [if_neg hP, zero_add]; split_ifs <;> omega

open Classical in
/-- **Each centre carries at least two roots.** -/
lemma two_le_disc (hp2 : p ≠ 2) (hpat : K1Pattern F U V) (hF : IntPoly F)
    (hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α) {α0 : 𝕂} (hα0 : α0 ∈ U.roots)
    (h1 : ‖α0‖ ≤ 1) : 2 ≤ ((finRoots U).filter fun α => rd α = rd α0).card := by
  classical
  set yc := V.eval α0
  have hyc : yc ^ 2 = F.eval α0 := hroot α0 hα0
  have hy1 : ‖yc‖ ≤ 1 := norm_V_le hF hroot hα0 h1
  have hD : (U.roots.filter fun α => ‖α - α0‖ < 1) =
      (finRoots U).filter fun α => rd α = rd α0 := by
    rw [finRoots, Multiset.filter_filter]
    refine Multiset.filter_congr fun α _ => ?_
    constructor
    · intro h
      have h' := norm_le_one_of_disc h1 h
      exact ⟨(rd_eq_iff h' h1).2 h, h'⟩
    · rintro ⟨h2, h'⟩
      exact (rd_eq_iff h' h1).1 h2
  rw [← hD]
  have hmem : α0 ∈ U.roots.filter fun α => ‖α - α0‖ < 1 :=
    Multiset.mem_filter.2 ⟨hα0, by simp⟩
  have hpos : 0 < (U.roots.filter fun α => ‖α - α0‖ < 1).card :=
    Multiset.card_pos_iff_exists_mem.2 ⟨α0, hmem⟩
  rcases lt_or_eq_of_le hy1 with hlt | heq
  · obtain ⟨k, hk⟩ := (hpat α0 h1 yc hyc).1 hlt
    have hk' : (U.roots.filter fun α => ‖α - α0‖ < 1).card = k + k := by convert hk
    omega
  · have hbal := (hpat α0 h1 yc hyc).2 heq
    have hbal' : (U.roots.filter fun α => ‖α - α0‖ < 1 ∧ ‖V.eval α - yc‖ < 1).card =
        (U.roots.filter fun α => ‖α - α0‖ < 1 ∧ ‖V.eval α + yc‖ < 1).card := by convert hbal
    have hA : 1 ≤ (U.roots.filter fun α => ‖α - α0‖ < 1 ∧ ‖V.eval α - yc‖ < 1).card :=
      Multiset.card_pos_iff_exists_mem.2 ⟨α0, Multiset.mem_filter.2 ⟨hα0, by simp [yc]⟩⟩
    have h2 : (2 : 𝓀[𝕂]) ≠ 0 := Unram.two_ne_zero_res hp2
    have h22 : ‖(2 : 𝕂)‖ = 1 := by
      have h2' : rd (2 : 𝕂) ≠ 0 := by
        rw [show (2 : 𝕂) = ((2 : ℕ) : 𝕂) by norm_num, rd_natCast]; exact_mod_cast h2
      have hle : ‖(2 : 𝕂)‖ ≤ 1 := by
        rw [show (2 : 𝕂) = ((2 : ℕ) : 𝕂) by norm_num]; exact norm_natCast_le 2
      rcases lt_or_eq_of_le hle with h | h
      · exact absurd ((rd_eq_zero_iff hle).2 h) h2'
      · exact h
    have hdisj : ∀ α, ¬ (‖V.eval α - yc‖ < 1 ∧ ‖V.eval α + yc‖ < 1) := by
      rintro α ⟨ha, hb⟩
      have h3 : ‖(V.eval α + yc) + -(V.eval α - yc)‖ < 1 :=
        lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hb (by rwa [norm_neg]))
      rw [show (V.eval α + yc) + -(V.eval α - yc) = 2 * yc by ring, norm_mul, h22, heq,
        one_mul] at h3
      exact lt_irrefl _ h3
    have hle := card_filter_add_le (U.roots.filter fun α => ‖α - α0‖ < 1)
      (fun α => ‖V.eval α - yc‖ < 1) (fun α => ‖V.eval α + yc‖ < 1) hdisj
    rw [← filter_and, ← filter_and] at hle
    omega

open Classical in
/-- **A single centre** when at most three roots are integral. -/
theorem finRed_eq_pow (hp2 : p ≠ 2) (hpat : K1Pattern F U V) (hF : IntPoly F)
    (hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α) (hdeg : (finRoots U).card ≤ 3) :
    ∃ ξ : 𝓀[𝕂], finRed U = (X - C ξ) ^ (finRoots U).card := by
  by_cases h0 : finRoots U = 0
  · refine ⟨0, ?_⟩
    rw [finRed, h0]; simp
  obtain ⟨α0, hα0⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨hα0r, h1⟩ := Multiset.mem_filter.1 hα0
  refine ⟨rd α0, ?_⟩
  have hall : ∀ α ∈ finRoots U, rd α = rd α0 := by
    intro α hα
    by_contra hne
    obtain ⟨hαr, hα1⟩ := Multiset.mem_filter.1 hα
    have hA := two_le_disc hp2 hpat hF hroot hα0r h1
    have hB := two_le_disc hp2 hpat hF hroot hαr hα1
    have hle := card_filter_add_le (finRoots U) (fun β => rd β = rd α0) (fun β => rd β = rd α)
      fun β h => hne (h.2.symm.trans h.1)
    omega
  rw [finRed, Multiset.map_congr rfl (fun α hα => by rw [hall α hα]), Multiset.map_const',
    Multiset.prod_replicate]

/-- **The centre is `F_p`-rational** (`n < p`). -/
lemma rational_centre {ub : (ZMod p)[X]} {ξ : 𝓀[𝕂]} {n : ℕ}
    (h : ub.map zmodK = (X - C ξ) ^ n) (hn : 1 ≤ n) (hnp : n < p) :
    ∃ c : ZMod p, zmodK c = ξ := by
  have hc := congrArg (fun Q => Q.coeff (n - 1)) h
  simp only [coeff_map] at hc
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, show n - (n - 1) = 1 by omega, pow_one,
    Nat.choose_symm_of_eq_add (by omega : n = (n - 1) + 1), Nat.choose_one_right] at hc
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  refine ⟨-(ub.coeff (n - 1)) * (n : ZMod p)⁻¹, ?_⟩
  rw [map_mul, map_neg, hc, map_inv₀, map_natCast]
  have hnk : (n : 𝓀[𝕂]) ≠ 0 := by
    rw [← map_natCast zmodK]; exact (_root_.map_ne_zero _).2 hn0
  field_simp

end Risch.JacK

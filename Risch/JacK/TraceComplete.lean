import Risch.JacK.PatternCore
import Risch.JacK.UnramLift

/-!
# ADR 0027 K6 (F9): the disc pattern makes the traces small (Prop. 5.1(d) read backwards)

`trace_small_of_pattern`: under `pattern_core`'s hypotheses, `K1Pattern` makes the trace sum at
every non-Weierstrass centre small (`‖·‖ < 1`). The reduced sum is `(#A − #B)·ȳ·w̄·q̄`, and the
pattern says `#A = #B`.
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {F U V : Polynomial (PadicAlgCl p)} {g m a : ℕ} {cc nn : ℕ → ℕ}

open Classical in
/-- **F9 (the traces).** -/
theorem trace_small_of_pattern (hp2 : p ≠ 2) (hF : IntPoly F) (hFdeg : F.natDegree ≤ 2 * g + 1)
    (hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α)
    (hfin : finRed U = ∏ j ∈ Finset.range m, (X - C ((cc j : 𝓀[𝕂]))) ^ nn j)
    (hdist : ∀ j < m, ∀ k < m, (cc j : 𝓀[𝕂]) = cc k → j = k)
    (ha : ∀ j < m, (a : 𝓀[𝕂]) ≠ cc j) (hpat : K1Pattern F U V) {i : ℕ} (hi : i < m)
    (hne : (redP F).eval (cc i : 𝓀[𝕂]) ≠ 0) :
    ‖(U.roots.map fun α => V.eval α * Wv m cc i α * ((α - (a : 𝕂)) ^ (m + g))⁻¹).sum‖ < 1 := by
  classical
  set c : 𝕂 := (cc i : 𝕂)
  have hc : ‖c‖ ≤ 1 := norm_natCast_le _
  have hic : (cc i : 𝓀[𝕂]) = rd c := (rd_natCast _).symm
  obtain ⟨yc, hyc⟩ := IsAlgClosed.exists_pow_nat_eq (F.eval c) two_pos
  have hyc1 : ‖yc‖ ≤ 1 := by
    have h := norm_eval_le_one hF hc
    rw [← hyc, norm_pow] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hFc : (redP F).eval (rd c) = rd yc ^ 2 := by
    rw [← rd_eval hF hc, ← hyc, rd_pow hyc1]
  have hy0 : rd yc ≠ 0 := fun h => hne (by rw [hic, hFc, h]; ring)
  have hy1 : ‖yc‖ = 1 := by
    rcases lt_or_eq_of_le hyc1 with h | h
    · exact absurd ((rd_eq_zero_iff hyc1).2 h) hy0
    · exact h
  have hbal := (hpat c hc yc hyc).2 hy1
  set D := U.roots.filter fun α => ‖α - c‖ < 1 with hDdef
  rw [filter_and, filter_and, ← hDdef] at hbal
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
  have h2 : (2 : 𝓀[𝕂]) ≠ 0 := Unram.two_ne_zero_res hp2
  have hne' : rd yc ≠ -rd yc := by
    intro h
    have : (2 : 𝓀[𝕂]) * rd yc = 0 := by linear_combination h
    exact hy0 ((mul_eq_zero.1 this).resolve_left h2)
  have hBA : D.filter (fun α => ‖V.eval α + yc‖ < 1) =
      D.filter (fun α => ¬ ‖V.eval α - yc‖ < 1) := by
    refine Multiset.filter_congr fun α hα => ?_
    rw [hnear α hα, hnear' α hα]
    rcases hpm α hα with h | h
    · rw [h]; exact ⟨fun h' => absurd h' hne', fun h' => absurd rfl h'⟩
    · rw [h]; exact ⟨fun _ h' => hne' h'.symm, fun _ => rfl⟩
  set wb := ∏ j ∈ (Finset.range m).erase i, ((cc i : 𝓀[𝕂]) - (cc j : 𝓀[𝕂]))
  set qb := (((cc i : 𝓀[𝕂]) - (a : 𝓀[𝕂])) ^ (m + g))⁻¹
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
  have hint : ∀ x ∈ U.roots.map t, ‖x‖ ≤ 1 := by
    intro x hx
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
    exact (hterm α hα).1
  obtain ⟨hS1, hsum⟩ := rd_multiset_sum (U.roots.map t) hint
  refine (rd_eq_zero_iff hS1).1 ?_
  rw [hsum, Multiset.map_map]
  have hmap : (U.roots.map (rd ∘ t)) =
      U.roots.map fun α => if ‖α - c‖ < 1 then rd (V.eval α) * wb * qb else 0 :=
    Multiset.map_congr rfl fun α hα => (hterm α hα).2
  rw [hmap, sum_map_ite_zero, ← hDdef]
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
  rw [hpmD, Multiset.sum_map_mul_right, sum_map_pm, ← hBA, hbal, sub_self, zero_mul]

end Risch.JacK

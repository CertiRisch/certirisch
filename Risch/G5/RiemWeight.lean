import Risch.G5.RiemDefs
import Risch.G5.RedInfDeg
import Risch.G5.HoloCount

/-!
# G5c milestone 3 (C1a): the weights at `∞`

For `gcd(n, d) = 1`, the monomials `xⁱyʲ` (`j < n`) of weight `n·i + d·j ≤ N` number at least
`N + 1 − g`, `g = (n − 1)(d − 1)/2` (`card_idxW_ge`). Proof: every `m ∈ [0, N]` lies in the residue
class of `d·j mod n` for exactly one `j < n` (`gcd = 1`); the class of `d·j` meets `[0, N]` in at most
`A_j + ⌊(jd − 1)/n⌋` points, `A_j` the monomials of index `j`; and `Σ_j ⌊(jd − 1)/n⌋ = g` is G5b's
`holoIdx` count (`length_holoIdx`).

`idxW n d N` is a proof-internal index set (no signed-off statement depends on it).
-/

namespace Risch.G5

open Polynomial

/-- The monomial indices `(j, i)` (`xⁱyʲ`, `j < n`) of weight `n·i + d·j ≤ N`. Proof-internal. -/
def idxW (n d N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range (N + 1)).filter fun ji => n * ji.2 + d * ji.1 ≤ N

/-- `Σ_{j<n} (c + j)/n = c` (Hermite's identity for `c/n`). -/
lemma sum_range_add_div (n : ℕ) (hn : 0 < n) (c : ℕ) : ∑ j ∈ Finset.range n, (c + j) / n = c := by
  induction c with
  | zero =>
    rw [Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_range] at hj
    simpa using Nat.div_eq_of_lt hj
  | succ c ih =>
    have h1 := Finset.sum_range_succ' (fun j => (c + j) / n) n
    have h2 := Finset.sum_range_succ (fun j => (c + j) / n) n
    have hs : ∑ j ∈ Finset.range n, (c + 1 + j) / n = ∑ j ∈ Finset.range n, (c + (j + 1)) / n :=
      Finset.sum_congr rfl fun j _ => by rw [add_assoc, add_comm 1 j]
    have hn' : (c + n) / n = c / n + 1 := by
      rw [Nat.add_div_right _ hn]
    simp only [add_zero] at h1
    rw [hs]
    omega

/-- The monomials of index `j`. -/
lemma card_idxW_j (n d N j : ℕ) (hn : 0 < n) :
    ((Finset.range (N + 1)).filter fun i => n * i + d * j ≤ N).card =
      if d * j ≤ N then (N - d * j) / n + 1 else 0 := by
  split_ifs with h
  · have : ((Finset.range (N + 1)).filter fun i => n * i + d * j ≤ N) =
        Finset.range ((N - d * j) / n + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have h3 : n * i = i * n := mul_comm _ _
      constructor
      · rintro ⟨-, hi⟩
        have h4 := (Nat.le_div_iff_mul_le hn).2 (show i * n ≤ N - d * j by omega)
        omega
      · intro hi
        have h1 := (Nat.le_div_iff_mul_le hn).1 (show i ≤ (N - d * j) / n by omega)
        have h2 : i ≤ i * n := Nat.le_mul_of_pos_right i hn
        constructor <;> omega
    rw [this, Finset.card_range]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    omega

lemma card_idxW (n d N : ℕ) (hn : 0 < n) :
    (idxW n d N).card = ∑ j ∈ Finset.range n, if d * j ≤ N then (N - d * j) / n + 1 else 0 := by
  rw [idxW, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← card_idxW_j n d N j hn, Finset.card_filter]

/-- The points of `[0, N]` in the residue class `r`: at most `(N − r)/n + 1` (none if `r > N`). -/
lemma card_class_le (n N r : ℕ) (hn : 0 < n) :
    ((Finset.range (N + 1)).filter fun m => m % n = r).card ≤ if r ≤ N then (N - r) / n + 1 else 0 := by
  split_ifs with h
  · rw [← Finset.card_range ((N - r) / n + 1)]
    refine Finset.card_le_card_of_injOn (fun m => m / n) (fun m hm => ?_) (fun m₁ h₁ m₂ h₂ he => ?_)
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hm
      simp only [Finset.coe_range, Set.mem_Iio]
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hn]
      have := Nat.div_add_mod m n
      rw [mul_comm]; omega
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at h₁ h₂
      have e1 := Nat.div_add_mod m₁ n
      have e2 := Nat.div_add_mod m₂ n
      simp only at he
      rw [he, h₁.2] at e1
      rw [h₂.2] at e2
      omega
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hmr
    rw [Finset.mem_range] at hm
    have := Nat.mod_le m n
    omega

/-- The class of `d·j` meets `[0, N]` in at most `A_j + ⌊(jd − 1)/n⌋` points. -/
lemma class_le_arith (n d N j : ℕ) (hn : 0 < n) (hcop : Nat.gcd n d = 1) (hj : j < n) :
    ((Finset.range (N + 1)).filter fun m => m % n = d * j % n).card ≤
      (if d * j ≤ N then (N - d * j) / n + 1 else 0) + (j * d - 1) / n := by
  refine (card_class_le n N _ hn).trans ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  set a := d * j
  set q := a / n
  set r := a % n
  have hqr : a = n * q + r := (Nat.div_add_mod a n).symm
  have hrn : r < n := Nat.mod_lt _ hn
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      have hdvd : n ∣ d * j := Nat.dvd_of_mod_eq_zero h
      have := (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd)
      exact absurd (Nat.le_of_dvd hj0 this) (by omega)
    · exact h
  have hq : (j * d - 1) / n = q := by
    rw [mul_comm j d]
    show (a - 1) / n = q
    have e1 : q * n = n * q := mul_comm _ _
    have e2 : (q + 1) * n = n * q + n := by ring
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hq]
  split_ifs with h1 h2 h2
  · -- `r ≤ N`, `a ≤ N`
    have : (N - r) / n = (N - a) / n + q := by
      have e : N - r = (N - a) + q * n := by rw [hqr]; rw [mul_comm q n]; omega
      rw [e, Nat.add_mul_div_right _ _ hn]
    rw [this]
    exact le_of_eq (by ring)
  · -- `r ≤ N < a`
    have : (N - r) / n < q := by
      rw [Nat.div_lt_iff_lt_mul hn]
      rw [hqr] at h2; rw [mul_comm q n]; omega
    rw [zero_add]; exact this
  · exact Nat.zero_le _
  · exact Nat.zero_le _

lemma list_sum_map_range (g : ℕ → ℕ) : ∀ m : ℕ, ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_map_range g m,
      Finset.sum_range_succ]
    simp

/-- `Σ_{j<n} ⌊(jd − 1)/n⌋ = g`. -/
lemma sum_gaps (n d : ℕ) (hn : 0 < n) (hcop : Nat.gcd n d = 1) :
    ∑ j ∈ Finset.range n, (j * d - 1) / n = supGenus n d := by
  rw [← length_holoIdx n d hn hcop]
  unfold holoIdx
  rw [List.length_flatMap]
  simp only [length_holo_j n d _ hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [zero_mul, Nat.zero_sub, Nat.zero_div, add_zero]
  exact (list_sum_map_range _ m).symm

/-- **C1a, the weight count:** at least `N + 1 − g` monomials of weight `≤ N`. -/
theorem card_idxW_ge (n d N : ℕ) (hn : 0 < n) (hcop : Nat.gcd n d = 1) :
    N + 1 ≤ (idxW n d N).card + supGenus n d := by
  classical
  -- the residue classes cover `[0, N]`
  have hcover : N + 1 = ∑ r ∈ Finset.range n, ((Finset.range (N + 1)).filter fun m => m % n = r).card := by
    conv_lhs => rw [← Finset.card_range (N + 1)]
    exact Finset.card_eq_sum_card_fiberwise fun m _ => by
      simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.mod_lt _ hn
  -- `j ↦ d·j mod n` permutes `[0, n)`
  have hinj : Set.InjOn (fun j => d * j % n) ↑(Finset.range n) := by
    intro j₁ h₁ j₂ h₂ he
    simp only [Finset.coe_range, Set.mem_Iio] at h₁ h₂
    have hmod : d * j₁ ≡ d * j₂ [MOD n] := he
    have := Nat.ModEq.cancel_left_of_coprime hcop hmod
    exact Nat.ModEq.eq_of_lt_of_lt this h₁ h₂
  have himg : (Finset.range n).image (fun j => d * j % n) = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_range.2 (Nat.mod_lt _ hn)
    · rw [Finset.card_image_of_injOn hinj]
  have hperm : ∑ r ∈ Finset.range n, ((Finset.range (N + 1)).filter fun m => m % n = r).card =
      ∑ j ∈ Finset.range n, ((Finset.range (N + 1)).filter fun m => m % n = d * j % n).card := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image hinj]
  rw [hcover, hperm, card_idxW n d N hn, ← sum_gaps n d hn hcop, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj => class_le_arith n d N j hn hcop (Finset.mem_range.1 hj)

end Risch.G5

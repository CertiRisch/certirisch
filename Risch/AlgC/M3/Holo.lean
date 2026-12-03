import Risch.AlgC.M3.Scope
import Risch.G5.HoloCount

/-!
# ADR 0060 (S1b, from S4's content): the holomorphic differentials on K1

Signed off with ADR 0060 v3 (2026-12-02), Appendix A part 1, verbatim: M3-D8 `holoIdx3`, and M3-S8
`holoIdx3_eq`, `holoIdx_length`. §6 lists M3-S8 under S4, but S1b's K1 bodies are sized by `kumGenus` and
read `holoIdx_length` in place of G5's `length_holoIdx` (`gcd = 1` only), so it is proved here.

**The count.** For `1 ≤ a < n`, `⌊(aD − 1)/n⌋ + ⌊((n − a)D − 1)/n⌋` is `D − 1`, or `D − 2` when `n ∣ aD`
(G5's `pair_sum`, without `gcd(n, D) = 1`). The `a` with `n ∣ aD` are the multiples of `n/gcd(n, D)`, of
which there are `gcd(n, D) − 1`. So `2·|holoIdx| = (n − 1)(D − 1) − (gcd − 1)`.

**Carries to P?** No: `holoIdx` is `yⁿ = T`'s basis of differentials (cyclic-specific; ADR 0060 §11).
-/

namespace Risch.AlgC.M3

open Risch.G5

/-- **M3-D8 (not a new definition: a finding).** G5-D4's index set `holoIdx n d`
(`n·i ≤ j·d − n − 1`) is already K1's (`n·i ≤ j·d − n − gcd(n, d)`, holomorphic at the `gcd(n, d)`
places at infinity of index `n/gcd`): `n(i + 1)` and `j·d` are multiples of `gcd(n, d)`, so
`n(i + 1) < j·d ↔ n(i + 1) ≤ j·d − gcd(n, d)`. `holoIdx3` states K1's condition literally, for M3-S8. -/
def holoIdx3 (n d : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 1)).flatMap fun j' =>
    let j := j' + 1
    (List.range (j * d + 1)).filterMap fun i => if n * i + n + Nat.gcd n d ≤ j * d then some (i, j) else none

/-- The two conditions agree: `n(i + 1)` and `jd` are multiples of `gcd(n, d)`. -/
lemma holo_cond_iff (n d i j : ℕ) (hn : 1 ≤ n) :
    n * i + n + Nat.gcd n d ≤ j * d ↔ n * i + n + 1 ≤ j * d := by
  have hg : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left _ (by omega)
  constructor
  · intro h; omega
  · intro h
    have ha : Nat.gcd n d ∣ n * i + n := ⟨n / Nat.gcd n d * (i + 1), by
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)]; ring⟩
    have hb : Nat.gcd n d ∣ j * d := Dvd.dvd.mul_left (Nat.gcd_dvd_right n d) _
    have hsub := Nat.dvd_sub hb ha
    have := Nat.le_of_dvd (by omega) hsub
    omega

/-- **M3-S8. G5's index set is K1's** (every `n`, `d`), and lists `kumGenus n d` differentials. So
G5-D4's `taylorM`, `nonWeierA` and `taylorDetR` keep their texts on K1; what changes is the genus
(`supGenus` → `kumGenus` where a statement bounds `d` by the genus: `supGenus 3 3 = 2`, genus 1). -/
theorem holoIdx3_eq (n d : ℕ) : holoIdx3 n d = holoIdx n d := by
  unfold holoIdx3 holoIdx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine List.flatMap_congr fun j' _ => List.filterMap_congr fun i _ => ?_
  simp only [holo_cond_iff n d i (j' + 1) hn]

/-- The pair `a, n − a` (no coprimality): `D − 1`, less one when `n ∣ aD`. -/
lemma pair_sum3 (n D a : ℕ) (hD : 0 < D) (ha : 0 < a) (han : a < n) :
    (a * D - 1) / n + ((n - a) * D - 1) / n + (if n ∣ a * D then 1 else 0) = D - 1 := by
  have hn : 0 < n := by omega
  obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < n ∧ a * D = n * q + r :=
    ⟨a * D / n, a * D % n, Nat.mod_lt _ hn, (Nat.div_add_mod _ _).symm⟩
  have hdvd : n ∣ a * D ↔ r = 0 := by
    rw [hqr]; constructor
    · intro h
      exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (Dvd.intro q rfl)).1 h) hr
    · rintro rfl; exact Dvd.intro q (by ring)
  have hY0 : 0 < a * D := Nat.mul_pos ha hD
  have h1 : (n - a) * D + a * D = n * D := by rw [← Nat.add_mul, Nat.sub_add_cancel han.le]
  have hqD : q < D := by
    have h2 : a * D < n * D := Nat.mul_lt_mul_of_pos_right han hD
    have h3 : n * q ≤ a * D := by omega
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h3 (by rw [Nat.mul_comm n D]; rwa [Nat.mul_comm n D] at h2))
  have hqn : n * q + n ≤ n * D := by
    have := Nat.mul_le_mul_left n (show q + 1 ≤ D by omega)
    rwa [Nat.mul_add, mul_one] at this
  -- the coefficients `k·n` the two quotients are pinned by, in terms of `n·q` and `n·D`
  have c1 : (q - 1) * n = n * q - n := by rw [Nat.sub_mul, one_mul, Nat.mul_comm]
  have c2 : q * n = n * q := Nat.mul_comm _ _
  have c3 : (q + 1) * n = n * q + n := by ring
  have c4 : (D - q - 1) * n = n * D - n * q - n := by
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, Nat.mul_comm D n, Nat.mul_comm q n]
  have c5 : (D - q) * n = n * D - n * q := by rw [Nat.sub_mul, Nat.mul_comm D n, Nat.mul_comm q n]
  rw [show (if n ∣ a * D then 1 else 0) = (if r = 0 then 1 else 0) from by
    by_cases h : r = 0 <;> simp [h, hdvd]]
  generalize (n - a) * D = X at *
  generalize a * D = Y at *
  generalize n * q = V at *
  generalize n * D = Z at *
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · -- `n ∣ aD`: `aD = nq`, `(n − a)D = n(D − q)`
    subst hr0
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; simp at c1 c2; omega
      · exact h0
    have e1 : (Y - 1) / n = q - 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [c1]; omega
      · rw [Nat.sub_add_cancel hq0, c2]; omega
    have e2 : (X - 1) / n = D - q - 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [c4]; omega
      · rw [show D - q - 1 + 1 = D - q by omega, c5]; omega
    rw [if_pos rfl, e1, e2]; omega
  · have e1 : (Y - 1) / n = q := by
      apply Nat.div_eq_of_lt_le
      · rw [c2]; omega
      · rw [c3]; omega
    have e2 : (X - 1) / n = D - q - 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [c4]; omega
      · rw [show D - q - 1 + 1 = D - q by omega, c5]; omega
    rw [if_neg (by omega), e1, e2]; omega

/-- `n ∣ aD` for exactly `gcd(n, D) − 1` of the `1 ≤ a ≤ n − 1`. -/
lemma card_dvd_mul (n D : ℕ) (hn : 0 < n) :
    ((Finset.range (n - 1)).filter fun j => n ∣ (j + 1) * D).card = Nat.gcd n D - 1 := by
  set g := Nat.gcd n D
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hng : n = n / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n D)).symm
  have hcop : Nat.Coprime (n / g) (D / g) := Nat.coprime_div_gcd_div_gcd hg
  have hiff : ∀ a, n ∣ a * D ↔ n / g ∣ a := fun a => by
    have hD : D = D / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n D)).symm
    constructor
    · intro h
      rw [hng, hD, ← mul_assoc] at h
      exact hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hg h)
    · intro h
      obtain ⟨c, rfl⟩ := h
      refine ⟨c * (D / g), ?_⟩
      conv_lhs => rw [hD]
      conv_rhs => rw [hng]
      ring
  have hfilter : ((Finset.range (n - 1)).filter fun j => n ∣ (j + 1) * D) =
      (Finset.range (n - 1)).filter fun j => n / g ∣ j + 1 :=
    Finset.filter_congr fun j _ => hiff (j + 1)
  rw [hfilter, Nat.card_multiples]
  have hp : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n D)) hg
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, one_mul, Nat.mul_comm, ← hng]; omega
  · rw [Nat.sub_add_cancel hg, Nat.mul_comm, ← hng]; omega

theorem holoIdx_length (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (holoIdx n d).length = kumGenus n d := by
  unfold holoIdx kumGenus
  rw [List.length_flatMap]
  simp only [length_holo_j n d _ (by omega : 0 < n)]
  have hS : ((List.range (n - 1)).map fun j' => ((j' + 1) * d - 1) / n).sum =
      ∑ j ∈ Finset.range (n - 1), ((j + 1) * d - 1) / n := by
    rw [Finset.sum_range]
    induction (n - 1) with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
      simp
  rw [hS]
  set S := ∑ j ∈ Finset.range (n - 1), ((j + 1) * d - 1) / n
  have hc := card_dvd_mul n d (by omega)
  have hg1 : 1 ≤ Nat.gcd n d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgn : Nat.gcd n d ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n d)
  have h2 : 2 * S + (Nat.gcd n d - 1) = (n - 1) * (d - 1) := by
    have hrefl : ∑ j ∈ Finset.range (n - 1), ((n - 1 - 1 - j + 1) * d - 1) / n = S :=
      Finset.sum_range_reflect (fun j => ((j + 1) * d - 1) / n) (n - 1)
    have hsum : ∑ j ∈ Finset.range (n - 1),
        (((j + 1) * d - 1) / n + ((n - 1 - 1 - j + 1) * d - 1) / n +
          (if n ∣ (j + 1) * d then 1 else 0)) =
        ∑ _j ∈ Finset.range (n - 1), (d - 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have : n - 1 - 1 - j + 1 = n - (j + 1) := by omega
      rw [this]
      exact pair_sum3 n d (j + 1) (by omega) (by omega) (by omega)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrefl, Finset.sum_boole, hc,
      Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    push_cast at hsum
    omega
  have hle : Nat.gcd n d ≤ (n - 1) * (d - 1) + 1 := by
    rcases Nat.lt_or_ge d 2 with h | h
    · have : d = 1 := by omega
      subst this; simp
    · have : n - 1 ≤ (n - 1) * (d - 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  omega

end Risch.AlgC.M3

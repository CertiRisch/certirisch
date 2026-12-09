import Risch.TB.SplitFQ

/-!
# `relC` commutes with the re-basing on `FQ` (known debt 27, the restart alternative)

ADR 0051, the restart alternative (2026-12-09): the cross-pass lemma's log case needs `hrel`.
`relC` takes `canonRel`'s normal form of `logRel`'s relation when the normal form passes the
check, else the raw relation, which depends on the representative. Here: the normal form of a
checked relation always passes, because the only roots of unity in `FQ k` are `±1`
(`FQ.rootOfUnity`).
-/

namespace Risch.FF.FQ

open MvPolynomial

variable {k : ℕ}

theorem toFrac_pow (x : FQ k) : ∀ n : ℕ, toFrac (x ^ n) = toFrac x ^ n
  | 0 => by rw [pow_zero, pow_zero, toFrac_one]
  | n + 1 => by rw [pow_succ, pow_succ, toFrac_mul, toFrac_pow x n]

/-- **The roots of unity of `FQ k` are `±1`** (`ℤ[c₀…c_k]` is integrally closed, its units are
`±1`). -/
theorem rootOfUnity {s : FQ k} {n : ℕ} (hn : 0 < n) (h : s ^ n = 1) : s = 1 ∨ s = -1 := by
  set A := MvPolynomial (Fin (k + 1)) ℤ
  set t := toFrac s
  have ht : t ^ n = 1 := by rw [← toFrac_pow, h, toFrac_one]
  have hint : IsIntegral A t := by
    refine IsIntegral.of_pow hn ?_
    rw [ht]; exact isIntegral_one
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A)).1 hint
  have han : a ^ n = 1 := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_pow, ha, ht, map_one]
  have hu : IsUnit a := IsUnit.of_pow_eq_one han hn.ne'
  obtain ⟨r, hr, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu
  rcases Int.isUnit_iff.1 hr with rfl | rfl
  · left
    apply toFrac_injective
    show t = _
    rw [toFrac_one, ← ha, MvPolynomial.C_1, map_one]
  · right
    apply toFrac_injective
    show t = _
    rw [toFrac_neg, toFrac_one, ← ha, MvPolynomial.C_neg, MvPolynomial.C_1, map_neg, map_one]

end Risch.FF.FQ


namespace Risch.TB

variable {K : Type} [Field K] [CharZero K]

/-- The relation's product `Π bᵢ^{mᵢ}` (as `relC` computes it). -/
def relP (lg : List (ℕ × K)) (m : List ℤ) : K := (lg.zip m).foldr (fun bm acc => zpowB bm.1.2 bm.2 * acc) 1

theorem relP_cons (p : ℕ × K) (lg : List (ℕ × K)) (z : ℤ) (m : List ℤ) :
    relP (p :: lg) (z :: m) = p.2 ^ z * relP lg m := by
  simp [relP, zpowB_eq]

theorem relP_map (ψ : K →+* K) : ∀ (lg : List (ℕ × K)) (m : List ℤ),
    ψ (relP lg m) = relP (lg.map fun p => (p.1, ψ p.2)) m
  | [], _ => by simp [relP]
  | _ :: _, [] => by simp [relP]
  | p :: lg, z :: m => by rw [List.map_cons, relP_cons, relP_cons, map_mul, map_zpow₀, relP_map ψ lg m]

theorem relP_smul (g : ℕ) : ∀ (lg : List (ℕ × K)) (m : List ℤ),
    relP lg (m.map fun z => (g : ℤ) * z) = relP lg m ^ g
  | [], _ => by simp [relP]
  | _ :: _, [] => by simp [relP]
  | p :: lg, z :: m => by
    rw [List.map_cons, relP_cons, relP_cons, relP_smul g lg m, mul_pow, ← zpow_natCast (p.2 ^ z),
      ← zpow_mul, mul_comm (z : ℤ)]

theorem relP_ne_zero : ∀ (lg : List (ℕ × K)) (m : List ℤ), (∀ p ∈ lg, p.2 ≠ 0) → relP lg m ≠ 0
  | [], _, _ => by simp [relP]
  | _ :: _, [], _ => by simp [relP]
  | p :: lg, z :: m, h => by
    rw [relP_cons]
    exact mul_ne_zero (zpow_ne_zero _ (h p List.mem_cons_self))
      (relP_ne_zero lg m fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The fold `canonRel` divides by divides `N` and every `mᵢ`. -/
theorem gcdFold_dvd : ∀ (m : List ℤ) (N : ℕ),
    m.foldr (fun z acc => Nat.gcd z.natAbs acc) N ∣ N ∧
      ∀ z ∈ m, ((m.foldr (fun z acc => Nat.gcd z.natAbs acc) N : ℕ) : ℤ) ∣ z
  | [], N => by simp
  | z :: m, N => by
    obtain ⟨h1, h2⟩ := gcdFold_dvd m N
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨(Nat.gcd_dvd_right _ _).trans h1, ?_, fun w hw => ?_⟩
    · exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
    · exact (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (h2 w hw)

/-- **The normal form of a checked relation passes the check** (roots of unity `±1`). -/
theorem canonRel_ok (hroot : ∀ (s : K) (n : ℕ), 0 < n → s ^ n = 1 → s = 1 ∨ s = -1)
    {lg : List (ℕ × K)} (hb : ∀ p ∈ lg, p.2 ≠ 0) {κ0 : K} {N : ℕ} {m : List ℤ}
    (hN : 0 < N) (hm : m.length = lg.length) (h : κ0 ^ (2 * N) = relP lg m ^ 2) :
    0 < (canonRel N m).1 ∧ (canonRel N m).2.length = lg.length ∧
      κ0 ^ (2 * (canonRel N m).1) = relP lg (canonRel N m).2 ^ 2 := by
  unfold canonRel
  dsimp only
  set g := m.foldr (fun z acc => Nat.gcd z.natAbs acc) N with hg
  obtain ⟨hgN, hgm⟩ := gcdFold_dvd m N
  rw [← hg] at hgN hgm
  split_ifs with hg0
  · exact ⟨hN, hm, h⟩
  refine ⟨Nat.div_pos (Nat.le_of_dvd hN hgN) (Nat.pos_of_ne_zero hg0), by simp [hm], ?_⟩
  set m' := m.map (· / (g : ℤ))
  have hmm : m = m'.map fun z => (g : ℤ) * z := by
    simp only [m', List.map_map]
    conv_lhs => rw [← List.map_id m]
    exact List.map_congr_left fun z hz => (Int.mul_ediv_cancel' (hgm z hz)).symm
  have hNN : N = g * (N / g) := (Nat.mul_div_cancel' hgN).symm
  rw [hmm, relP_smul, hNN] at h
  set x := κ0 ^ (2 * (N / g))
  set y := relP lg m' ^ 2
  have hy : y ≠ 0 := pow_ne_zero _ (relP_ne_zero lg m' hb)
  have hxy : (x / y) ^ g = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy)]
    simp only [x, y, ← pow_mul]
    rw [show 2 * (N / g) * g = 2 * (g * (N / g)) by ring, h, ← pow_mul, mul_comm]
  set sq := κ0 ^ (N / g) / relP lg m'
  have hsq : x / y = sq ^ 2 := by simp only [x, y, sq, div_pow, ← pow_mul, mul_comm]
  rcases hroot _ g (Nat.pos_of_ne_zero hg0) hxy with h1 | h1
  · exact (div_eq_one_iff_eq hy).1 h1
  · exfalso
    rw [hsq] at h1
    have h4 : sq ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h1]; norm_num
    rcases hroot sq 4 (by norm_num) h4 with h5 | h5 <;>
    · rw [h5] at h1; norm_num at h1

end Risch.TB

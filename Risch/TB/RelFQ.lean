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


theorem gcdFold_mul (c : ℕ) : ∀ (m : List ℤ) (N : ℕ),
    (m.map fun z => (c : ℤ) * z).foldr (fun z acc => Nat.gcd z.natAbs acc) (c * N) =
      c * m.foldr (fun z acc => Nat.gcd z.natAbs acc) N
  | [], N => by simp
  | z :: m, N => by
    simp only [List.map_cons, List.foldr_cons, gcdFold_mul c m N, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.gcd_mul_left]

theorem gcdFold_pos : ∀ (m : List ℤ) {N : ℕ}, 0 < N → 0 < m.foldr (fun z acc => Nat.gcd z.natAbs acc) N
  | [], _, h => h
  | z :: m, _, h => Nat.gcd_pos_of_pos_right _ (gcdFold_pos m h)

/-- **Proportional relations have the same normal form.** -/
theorem canonRel_eq_of_prop {N1 N2 : ℕ} {m1 m2 : List ℤ} (h1 : 0 < N1) (h2 : 0 < N2)
    (hp : m1.map (fun z => (N2 : ℤ) * z) = m2.map (fun z => (N1 : ℤ) * z)) :
    canonRel N1 m1 = canonRel N2 m2 := by
  have hl : m1.length = m2.length := by simpa using congrArg List.length hp
  set g1 := m1.foldr (fun z acc => Nat.gcd z.natAbs acc) N1 with hg1
  set g2 := m2.foldr (fun z acc => Nat.gcd z.natAbs acc) N2 with hg2
  have hg : N2 * g1 = N1 * g2 := by
    rw [hg1, hg2, ← gcdFold_mul, ← gcdFold_mul, hp, mul_comm N2 N1]
  have hg1p := gcdFold_pos m1 h1
  have hg2p := gcdFold_pos m2 h2
  obtain ⟨hd1, hz1⟩ := gcdFold_dvd m1 N1
  obtain ⟨hd2, hz2⟩ := gcdFold_dvd m2 N2
  rw [← hg1] at hd1 hz1
  rw [← hg2] at hd2 hz2
  have hc1 : canonRel N1 m1 = (N1 / g1, m1.map (· / (g1 : ℤ))) := by
    unfold canonRel; dsimp only; rw [if_neg (Nat.pos_iff_ne_zero.1 hg1p)]
  have hc2 : canonRel N2 m2 = (N2 / g2, m2.map (· / (g2 : ℤ))) := by
    unfold canonRel; dsimp only; rw [if_neg (Nat.pos_iff_ne_zero.1 hg2p)]
  rw [hc1, hc2]
  rw [← hg1] at hg1p
  rw [← hg2] at hg2p
  obtain ⟨a1, ha1⟩ := hd1
  obtain ⟨a2, ha2⟩ := hd2
  have hq1 : N1 / g1 = a1 := by rw [ha1, Nat.mul_div_cancel_left _ hg1p]
  have hq2 : N2 / g2 = a2 := by rw [ha2, Nat.mul_div_cancel_left _ hg2p]
  have ha : a1 = a2 := by
    have : g1 * a2 * g2 = g1 * a1 * g2 := by
      have := hg; rw [ha1, ha2] at this; nlinarith [this]
    have := Nat.eq_of_mul_eq_mul_right hg2p this
    exact (Nat.eq_of_mul_eq_mul_left hg1p this).symm
  refine Prod.ext (by rw [hq1, hq2, ha]) ?_
  apply List.ext_getElem (by simp [hl])
  intro i hi1 hi2
  simp only [List.getElem_map]
  have hi1' : i < m1.length := by simpa using hi1
  have hi2' : i < m2.length := by simpa using hi2
  obtain ⟨b1, hb1⟩ := hz1 _ (List.getElem_mem hi1')
  obtain ⟨b2, hb2⟩ := hz2 _ (List.getElem_mem hi2')
  have he := congrArg (fun l => l[i]?) hp
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2',
    Option.map_some, Option.some.injEq] at he
  rw [hb1, hb2, Int.mul_ediv_cancel_left _ (by exact_mod_cast hg1p.ne'),
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hg2p.ne')]
  rw [hb1, hb2] at he
  have hg' : (N2 : ℤ) * g1 = N1 * g2 := by exact_mod_cast hg
  have hN2g1 : (N2 : ℤ) * g1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hN2g1
  calc (N2 : ℤ) * g1 * b1 = N2 * (g1 * b1) := by ring
    _ = N1 * (g2 * b2) := he
    _ = N2 * g1 * b2 := by rw [hg']; ring


/-- **Two checked relations are proportional** (the log entries independent). -/
theorem rel_prop {lg : List (ℕ × K)}
    (hind : ∀ m1 m2 : List ℤ, m1.length = lg.length → m2.length = lg.length →
      relP lg m1 ^ 2 = relP lg m2 ^ 2 → m1 = m2)
    {κ0 : K} {N1 N2 : ℕ} {m1 m2 : List ℤ} (hl1 : m1.length = lg.length) (hl2 : m2.length = lg.length)
    (h1 : κ0 ^ (2 * N1) = relP lg m1 ^ 2) (h2 : κ0 ^ (2 * N2) = relP lg m2 ^ 2) :
    m1.map (fun z => (N2 : ℤ) * z) = m2.map (fun z => (N1 : ℤ) * z) := by
  apply hind _ _ (by simp [hl1]) (by simp [hl2])
  rw [relP_smul, relP_smul, ← pow_mul, ← pow_mul, mul_comm N2 2, mul_comm N1 2, pow_mul, pow_mul,
    ← h1, ← h2, ← pow_mul, ← pow_mul, mul_assoc, mul_assoc, mul_comm N1 N2]

/-- **Two checked relations have the same normal form.** -/
theorem canonRel_unique {lg : List (ℕ × K)}
    (hind : ∀ m1 m2 : List ℤ, m1.length = lg.length → m2.length = lg.length →
      relP lg m1 ^ 2 = relP lg m2 ^ 2 → m1 = m2)
    {κ0 : K} {N1 N2 : ℕ} {m1 m2 : List ℤ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (hl1 : m1.length = lg.length) (hl2 : m2.length = lg.length)
    (h1 : κ0 ^ (2 * N1) = relP lg m1 ^ 2) (h2 : κ0 ^ (2 * N2) = relP lg m2 ^ 2) :
    canonRel N1 m1 = canonRel N2 m2 :=
  canonRel_eq_of_prop hN1 hN2 (rel_prop hind hl1 hl2 h1 h2)


section RelC

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀] [DecidableEq K]
  [Risch.S2.ConstSpan K]

/-- `relC` in terms of `relP` and the checked property. -/
theorem relC_eq (cf : BCfg K₀ K) (lg : List (ℕ × K)) (κ0 : K) :
    relC cf lg κ0 = match cf.ops.logRel (lg.map (·.2)) κ0 with
      | some (N2, m) =>
        if 0 < N2 ∧ m.length = lg.length ∧ κ0 ^ (2 * N2) = relP lg m ^ 2 then
          some (if 0 < (canonRel N2 m).1 ∧ (canonRel N2 m).2.length = lg.length ∧
              κ0 ^ (2 * (canonRel N2 m).1) = relP lg (canonRel N2 m).2 ^ 2 then canonRel N2 m
            else (N2, m))
        else none
      | none => none := by
  unfold relC
  simp only [npowB_eq, decide_eq_true_eq, relP]
  generalize cf.ops.logRel (List.map (fun x => x.2) lg) κ0 = o
  rcases o with _ | ⟨N2, m⟩
  · rfl
  · dsimp only
    split_ifs <;> first | rfl | simp [*]

/-- **`relC` commutes with an injective hom** (`logRel` sound and complete on the log entries, the
entries nonzero and independent, roots of unity `±1`). -/
theorem relC_map (cf : BCfg K₀ K) (ψ : K →+* K) (hψ : Function.Injective ψ)
    (hroot : ∀ (s : K) (n : ℕ), 0 < n → s ^ n = 1 → s = 1 ∨ s = -1)
    (hsound : ∀ (lg : List (ℕ × K)) κ N m, cf.ops.logRel (lg.map (·.2)) κ = some (N, m) →
      0 < N ∧ m.length = lg.length ∧ κ ^ (2 * N) = relP lg m ^ 2)
    (hcompl : ∀ (lg : List (ℕ × K)) κ, (∀ p ∈ lg, p.2 ≠ 0) → κ ≠ 0 →
      cf.ops.logRel (lg.map (·.2)) κ = none →
      ∀ N m, 0 < N → m.length = lg.length → κ ^ (2 * N) ≠ relP lg m ^ 2)
    (lg : List (ℕ × K)) (hb : ∀ p ∈ lg, p.2 ≠ 0)
    (hind : ∀ m1 m2 : List ℤ, m1.length = lg.length → m2.length = lg.length →
      relP lg m1 ^ 2 = relP lg m2 ^ 2 → m1 = m2) (κ0 : K) :
    relC cf (lg.map fun p => (p.1, ψ p.2)) (ψ κ0) = relC cf lg κ0 := by
  set lg' := lg.map fun p => (p.1, ψ p.2) with hlg'
  have hb' : ∀ p ∈ lg', p.2 ≠ 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (map_ne_zero_iff ψ hψ).2 (hb q hq)
  have hlen : lg'.length = lg.length := by simp [hlg']
  -- the checked property, transported
  have hok : ∀ N m, (0 < N ∧ m.length = lg'.length ∧ ψ κ0 ^ (2 * N) = relP lg' m ^ 2) ↔
      (0 < N ∧ m.length = lg.length ∧ κ0 ^ (2 * N) = relP lg m ^ 2) := by
    intro N m
    rw [hlen, hlg', ← relP_map, ← map_pow, ← map_pow, hψ.eq_iff]
  have hκ : ∀ N m, 0 < N → m.length = lg.length → κ0 ^ (2 * N) = relP lg m ^ 2 → κ0 ≠ 0 := by
    intro N m hN _ h h0
    rw [h0, zero_pow (by omega)] at h
    exact pow_ne_zero 2 (relP_ne_zero lg m hb) h.symm
  rw [relC_eq, relC_eq]
  cases ho1 : cf.ops.logRel (lg.map (·.2)) κ0 with
  | some r1 =>
    obtain ⟨N1, m1⟩ := r1
    obtain ⟨hN1, hl1, h1⟩ := hsound lg κ0 N1 m1 ho1
    obtain ⟨hc1, hcl1, hce1⟩ := canonRel_ok hroot hb hN1 hl1 h1
    simp only [hN1, hl1, h1, hc1, hcl1, hce1, and_self, if_true]
    cases ho2 : cf.ops.logRel (lg'.map (·.2)) (ψ κ0) with
    | some r2 =>
      obtain ⟨N2, m2⟩ := r2
      obtain ⟨hN2, hl2, h2⟩ := hsound lg' (ψ κ0) N2 m2 ho2
      obtain ⟨hc2, hcl2, hce2⟩ := canonRel_ok hroot hb' hN2 hl2 h2
      simp only [hN2, hl2, h2, hc2, hcl2, hce2, and_self, if_true]
      have h2' := (hok N2 m2).1 ⟨hN2, hl2, h2⟩
      rw [canonRel_unique hind hN2 hN1 h2'.2.1 hl1 h2'.2.2 h1]
    | none =>
      exfalso
      exact hcompl lg' (ψ κ0) hb' ((map_ne_zero_iff ψ hψ).2 (hκ N1 m1 hN1 hl1 h1)) ho2 N1 m1 hN1
        (by rw [hlen]; exact hl1) ((hok N1 m1).2 ⟨hN1, hl1, h1⟩).2.2
  | none =>
    cases ho2 : cf.ops.logRel (lg'.map (·.2)) (ψ κ0) with
    | some r2 =>
      exfalso
      obtain ⟨N2, m2⟩ := r2
      obtain ⟨hN2, hl2, h2⟩ := hsound lg' (ψ κ0) N2 m2 ho2
      have h2' := (hok N2 m2).1 ⟨hN2, hl2, h2⟩
      exact hcompl lg κ0 hb (hκ N2 m2 hN2 h2'.2.1 h2'.2.2) ho1 N2 m2 hN2 h2'.2.1 h2'.2.2
    | none => rfl

end RelC

end Risch.TB

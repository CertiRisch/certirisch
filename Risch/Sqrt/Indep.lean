import Risch.Sqrt.Defs

/-!
# ADR 0016 S1: independence (Q1)

`checkIndep`'s Bézout pairs make each radicand a separable (so squarefree) polynomial of positive
degree, and the radicands pairwise coprime, over every field `K` of characteristic 0. So every
non-empty subset product `R_S` is squarefree of positive degree, and `a·R_S` (`a ≠ 0`) is not a
square in `K(x)` (ADR 0011's `not_sq_of_squarefree`).
-/

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial

/-- A checked radicand, mapped to `K[X]`. -/
noncomputable def radK (K : Type*) [Field K] [CharZero K] (g : Lvl 0) : K[X] :=
  (numQ g).map (algebraMap ℚ K)

lemma radK_separable {K : Type*} [Field K] [CharZero K] {p s t : Lvl 0}
    (hp : isPoly p = true) (hs : isPoly s = true) (ht : isPoly t = true)
    (hb : s * p + t * D0 p = 1) : (radK K p).Separable := by
  have hb' := congrArg toR0 hb
  rw [map_add, map_mul, map_mul, map_one, toR0_D0_of_isPoly hp,
    toRF_of_isPoly hp, toRF_of_isPoly hs, toRF_of_isPoly ht, ← map_mul, ← map_mul,
    ← map_add, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hb'
  have hbq := RatFunc.algebraMap_injective ℚ hb'
  refine ⟨(numQ s).map (algebraMap ℚ K), (numQ t).map (algebraMap ℚ K), ?_⟩
  rw [radK, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add,
    hbq, Polynomial.map_one]

lemma radK_coprime {K : Type*} [Field K] [CharZero K] {p q u v : Lvl 0}
    (hp : isPoly p = true) (hq : isPoly q = true) (hu : isPoly u = true) (hv : isPoly v = true)
    (hb : u * p + v * q = 1) : IsCoprime (radK K p) (radK K q) := by
  have hb' := congrArg toR0 hb
  rw [map_add, map_mul, map_mul, map_one, toRF_of_isPoly hp, toRF_of_isPoly hq,
    toRF_of_isPoly hu, toRF_of_isPoly hv, ← map_mul, ← map_mul, ← map_add,
    ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hb'
  have hbq := RatFunc.algebraMap_injective ℚ hb'
  refine ⟨(numQ u).map (algebraMap ℚ K), (numQ v).map (algebraMap ℚ K), ?_⟩
  rw [radK, radK, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hbq,
    Polynomial.map_one]

lemma iota_radK {K : Type*} [Field K] [CharZero K] {g : Lvl 0} (hg : isPoly g = true) :
    iota (C := K) g = algebraMap K[X] (RatFunc K) (radK K g) := by
  rw [iota, RingHom.comp_apply, toRF_of_isPoly hg, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) _),
    ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), RatFunc.liftRingHom_apply_div]
  simp [radK]

lemma list_prod_range' {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

lemma mem_pairs {k i j : ℕ} (hij : i < j) (hj : j < k) : (i, j) ∈ pairs k := by
  unfold pairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl⟩

lemma exists_zip_partner {α β : Type*} {l : List α} {m : List β} (hl : l.length = m.length)
    {a : α} (ha : a ∈ l) : ∃ b, (a, b) ∈ l.zip m := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
  refine ⟨m[idx]'(hl ▸ hidx), ?_⟩
  have : idx < (l.zip m).length := by simp [List.length_zip, hl] ; omega
  rw [List.mem_iff_getElem]
  exact ⟨idx, this, by simp [List.getElem_zip]⟩

/-- The checked radicands' facts, unpacked. -/
lemma checkIndep_facts {P : List (Lvl 0)} {c : IndepCert} (h : checkIndep P c = true) :
    (∀ i < P.length, isPoly (P.getD i 1) = true ∧ 1 ≤ pdeg (P.getD i 1) ∧
      ∃ s t, isPoly s = true ∧ isPoly t = true ∧ s * P.getD i 1 + t * D0 (P.getD i 1) = 1) ∧
    (∀ i j, i < j → j < P.length → ∃ u v, isPoly u = true ∧ isPoly v = true ∧
      u * P.getD i 1 + v * P.getD j 1 = 1) := by
  simp only [checkIndep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨-, hsq⟩, hcop⟩, hall⟩, hpairs⟩ := h
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · have hmem : (P.getD i 1, c.sq.getD i (0, 0)) ∈ P.zip c.sq := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [List.length_zip, hsq]; omega, ?_⟩
      simp [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (hsq ▸ hi)]
    have := hall _ hmem
    simp only [] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
    exact ⟨h1, h2, _, _, h3, h4, h5⟩
  · obtain ⟨w, hw⟩ := exists_zip_partner hcop.symm (mem_pairs hij hj)
    have := hpairs _ hw
    simp only [] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    exact ⟨_, _, h1, h2, h3⟩

/-- **Q1 for a field in any universe** (ADR 0016 S3; signed off retroactively by the lead,
2026-11-10, with the signed-off `checkIndep_sound` as its `K : Type` case). Checked radicands: every
non-empty subset product is a squarefree, non-constant polynomial, hence not a non-zero constant
times a square in `K(x)`, for any field `K` of characteristic 0. -/
theorem checkIndep_sound_univ {P : List (Lvl 0)} {c : IndepCert} (h : checkIndep P c = true)
    {n : ℕ} (hn0 : n ≠ 0) (hn : n < 2 ^ P.length) (K : Type*) [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (f : RatFunc K) :
    f ^ 2 ≠ RatFunc.C a * iota (C := K) (radProd P n) := by
  obtain ⟨hrad, hcop⟩ := checkIndep_facts h
  set k := P.length
  set S := (Finset.range k).filter (fun i => n.testBit i = true)
  have hS : ∀ i ∈ S, i < k := fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  let p : ℕ → K[X] := fun i => radK K (P.getD i 1)
  have hsep : ∀ i ∈ S, Squarefree (p i) := by
    intro i hi
    obtain ⟨hp, -, s, t, hs, ht, hb⟩ := hrad i (hS i hi)
    exact (radK_separable hp hs ht hb).squarefree
  have hcp : (S : Set ℕ).Pairwise (fun i j => IsCoprime (p i) (p j)) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨u, v, hu, hv, hb⟩ := hcop i j hlt (hS j hj)
      exact radK_coprime (hrad i (hS i hi)).1 (hrad j (hS j hj)).1 hu hv hb
    · obtain ⟨u, v, hu, hv, hb⟩ := hcop j i hgt (hS i hi)
      exact (radK_coprime (hrad j (hS j hj)).1 (hrad i (hS i hi)).1 hu hv hb).symm
  set Q := ∏ i ∈ S, p i
  have hQsq : Squarefree Q := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun i hi j hj hij => (hcp hi hj hij).isRelPrime) hsep
  obtain ⟨i₀, hi₀⟩ := Nat.exists_testBit_of_ne_zero hn0
  have hi₀k : i₀ < k := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)))
    rw [this] at hi₀; cases hi₀
  have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀k, hi₀⟩
  have hne : ∀ i ∈ S, p i ≠ 0 := fun i hi => (hsep i hi).ne_zero
  have hdeg : 1 ≤ Q.natDegree := by
    rw [natDegree_prod _ _ hne]
    have h1 : 1 ≤ (p i₀).natDegree := by
      simp only [p, radK, natDegree_map_eq_of_injective (algebraMap ℚ K).injective, ← pdeg_eq]
      exact (hrad i₀ hi₀k).2.1
    exact h1.trans (Finset.single_le_sum (f := fun i => (p i).natDegree) (fun _ _ => Nat.zero_le _) hi₀S)
  have hiota : iota (C := K) (radProd P n) = algebraMap K[X] (RatFunc K) Q := by
    unfold radProd
    rw [map_list_prod, List.map_map]
    have : ∀ i ∈ List.range k, (iota (C := K) ∘ fun i => if n.testBit i then P.getD i 1 else 1) i =
        algebraMap K[X] (RatFunc K) (if n.testBit i then p i else 1) := by
      intro i hi
      simp only [Function.comp_apply]
      split_ifs
      · exact iota_radK (hrad i (List.mem_range.mp hi)).1
      · simp
    rw [List.map_congr_left this]
    rw [show (fun a => algebraMap K[X] (RatFunc K) (if n.testBit a = true then p a else 1)) =
      (algebraMap K[X] (RatFunc K)) ∘ (fun a => if n.testBit a = true then p a else 1) from rfl,
      ← List.map_map, ← map_list_prod]
    congr 1
    rw [Risch.Sqrt.list_prod_range', Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [hiota, ← RatFunc.algebraMap_C, ← map_mul]
  refine not_sq_of_squarefree ?_ ?_ f
  · rw [squarefree_mul_iff]
    exact ⟨fun d hd _ => isUnit_of_dvd_unit hd (isUnit_C.mpr (IsUnit.mk0 a ha)),
      (isUnit_C.mpr (IsUnit.mk0 a ha)).squarefree, hQsq⟩
  · rw [natDegree_C_mul ha]; exact hdeg

/-- **Q1 (independence)**, as signed off (`K : Type`); `checkIndep_sound_univ` is the same
statement for a field in any universe (used by S3, whose constants live in `Type u`). -/
theorem checkIndep_sound {P : List (Lvl 0)} {c : IndepCert} (h : checkIndep P c = true)
    {n : ℕ} (hn0 : n ≠ 0) (hn : n < 2 ^ P.length) (K : Type) [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (f : RatFunc K) :
    f ^ 2 ≠ RatFunc.C a * iota (C := K) (radProd P n) :=
  checkIndep_sound_univ h hn0 hn K ha f

end Risch.Sqrt

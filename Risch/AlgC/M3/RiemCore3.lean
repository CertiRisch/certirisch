import Risch.AlgC.M3.RiemInf3

/-!
# ADR 0060 stage S4: Riemann's inequality on K1 (`riemann_core3`)

M2's `riemann_core` (E-S1) on `PtK3`, with no `gcd` condition and constant `F` allowed (§11k: `exists_reduced(K)3`
cannot supply `1 ≤ deg F`). The affine part is M2's, on the affine divisor `affDiv D`. At infinity, with
`m = max_u D(.inr u)` and `M = e·deg q₀ + m`:
- the monomials of weight `n·i + d·j ≤ g·M` (the weight-class count `card_idxW_ge3`, general) give order
  `≥ −M` at every `.inr u`;
- at the `u` with `D(.inr u) < m`, the excess `c_u = m − D(.inr u)` is imposed piece by piece on the auxiliary
  curve (`exists_cond_inf`, `ordK3_inr_ge_of_pieces`; cyclic-specific), `c_u·[k(u) : k]` conditions per Galois
  class (`class_cost`, general; `RatK3`'s clause at infinity makes `c` constant on classes);
- the count: `g·M + 1 − genus − (n·deg q₀ − deg_aff D) − (g·m − Σ_u D(.inr u)) = deg D + 1 − genus`.
-/

section
namespace Risch.G5
open Polynomial IntermediateField
open Risch.AlgC.M3
/-- **M3-K1-riemann_core (`riemann_core`; source: E-S1 [C1a–C1c], Riemann's inequality over 'k', generic).** Generated K1 text (ADR 0060 part 2). -/
theorem riemann_core3 {K k : Type*} [Field K] [IsAlgClosed K] [Field k] [PerfectField k] [Algebra k K]
    (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (F : k[X]) (hF : (F.map (algebraMap k K)).Separable)
    (D : Risch.AlgC.M3.PtK3 K →₀ ℤ) (hD : Risch.AlgC.M3.RatK3 k D) (hDc : ∀ P, D P ≠ 0 → Risch.AlgC.M3.onCurveK3 n (F.map (algebraMap k K)) P)
    (q₀ : k[X]) (hq₀ : q₀ ≠ 0)
    (hpole : ∀ ξ η : K, Risch.AlgC.M3.onCurveK3 n (F.map (algebraMap k K)) (.inl (ξ, η)) →
      ((D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
        Risch.AlgC.M3.ordK3 n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) (.inl (ξ, η))) :
    ∃ (r : ℕ) (v : Fin r → (Fin n → k[X])), LinearIndependent k v ∧
      (∀ j, v j ∈ Risch.AlgC.M3.LKq3 (K := K) k n F q₀ D) ∧
      Risch.AlgC.M3.degK3 D - ((Risch.AlgC.M3.kumGenus n F.natDegree : ℕ) : ℤ) + 1 ≤ (r : ℤ) := by
  classical
  have hn0 : 0 < n := by omega
  have hFK0 : F.map (algebraMap k K) ≠ 0 := fun h => by rw [h] at hF; exact not_separable_zero hF
  have hF0 : F ≠ 0 := fun h => hFK0 (by rw [h, Polynomial.map_zero])
  have hqK0 : q₀.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hq₀
  have hdK : (F.map (algebraMap k K)).natDegree = F.natDegree := natDegree_map _
  set g := Nat.gcd n F.natDegree with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hn0
  set e := n / g with he
  set β := F.natDegree / g with hβ
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n _)
  have hβg : β * g = F.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right n _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  have hgK : (g : K) ≠ 0 := fun h0 => hnK (by rw [← heg, Nat.cast_mul, h0, mul_zero])
  -- the affine part `Da`
  set Da := affDiv D with hDadef
  have hDa : RatK k Da := ratK_affDiv hD
  have hDac : ∀ P, Da P ≠ 0 → onCurveK n (F.map (algebraMap k K)) P := by
    intro P hP
    rcases P with _ | p
    · exact absurd (affDiv_none D) hP
    · rw [hDadef, affDiv_some] at hP; exact hDc _ hP
  -- orders of `q₀` and the excess `c`
  let oq : PtK K → ℤ := fun P => oqZ n (q₀.map (algebraMap k K)) (ptx P).1 (ptx P).2
  let c : PtK K → ℤ := fun P => oq P - Da P
  have hoq : ∀ ξ η, ordK n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) (some (ξ, η)) =
      ((oq (some (ξ, η)) : ℤ) : WithTop ℤ) :=
    fun ξ η => ordK_cstK_aff n hn0 _ _ hqK0 ξ η
  have hc0 : ∀ ξ η, η ^ n = (F.map (algebraMap k K)).eval ξ → 0 ≤ c (some (ξ, η)) := by
    intro ξ η hP
    have h := hpole ξ η hP
    change ((D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤ ordK n _ _ (some (ξ, η)) at h
    rw [hoq, ← affDiv_some, ← hDadef] at h
    have h' := WithTop.coe_le_coe.1 h
    simp only [c]
    omega
  have hoq0 : ∀ ξ η, (q₀.map (algebraMap k K)).eval ξ ≠ 0 → oq (some (ξ, η)) = 0 := by
    intro ξ η h
    have hr : (q₀.map (algebraMap k K)).rootMultiplicity ξ = 0 :=
      rootMultiplicity_eq_zero h
    simp only [oq, ptx, Option.getD_some, oqZ, hr, mul_zero]
    split_ifs <;> rfl
  -- the finite set `Z`
  let Zf : Finset (PtK K) := (q₀.map (algebraMap k K)).roots.toFinset.biUnion fun ξ =>
    (nthRoots n ((F.map (algebraMap k K)).eval ξ)).toFinset.image fun η => (some (ξ, η) : PtK K)
  let Zd : Finset (PtK K) := Da.support.filter fun P => P ≠ none
  let Z := Zf ∪ Zd
  have hZf : ∀ P, P ∈ Zf ↔ ∃ ξ η, P = some (ξ, η) ∧ η ^ n = (F.map (algebraMap k K)).eval ξ ∧
      (q₀.map (algebraMap k K)).eval ξ = 0 := by
    intro P
    simp only [Zf, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image,
      mem_roots hqK0, IsRoot.def, mem_nthRoots hn0]
    constructor
    · rintro ⟨ξ, hξ, η, hη, rfl⟩; exact ⟨ξ, η, rfl, hη, hξ⟩
    · rintro ⟨ξ, η, rfl, hη, hξ⟩; exact ⟨ξ, hξ, η, hη, rfl⟩
  have hZaff : ∀ P ∈ Z, ∃ ξ η, P = some (ξ, η) ∧ η ^ n = (F.map (algebraMap k K)).eval ξ := by
    intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · obtain ⟨ξ, η, rfl, h1, -⟩ := (hZf P).1 h; exact ⟨ξ, η, rfl, h1⟩
    · obtain ⟨hs, hne⟩ := Finset.mem_filter.1 h
      rcases P with _ | ⟨ξ, η⟩
      · exact absurd rfl hne
      · exact ⟨ξ, η, rfl, hDac _ (Finsupp.mem_support_iff.1 hs)⟩
  have hZmem : ∀ ξ η, η ^ n = (F.map (algebraMap k K)).eval ξ →
      ((q₀.map (algebraMap k K)).eval ξ = 0 ∨ Da (some (ξ, η)) ≠ 0) → some (ξ, η) ∈ Z := by
    intro ξ η hP h
    rcases h with h | h
    · exact Finset.mem_union_left _ ((hZf _).2 ⟨ξ, η, rfl, hP, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, by simp⟩)
  -- `Σ_Z oq = n·deg q₀`
  have hsumoq : ∑ P ∈ Z, oq P = ((n * q₀.natDegree : ℕ) : ℤ) := by
    have h1 : ∑ P ∈ Z, oq P = ∑ P ∈ Zf, oq P := by
      refine (Finset.sum_subset Finset.subset_union_left fun P hPZ hPf => ?_).symm
      obtain ⟨ξ, η, rfl, hP⟩ := hZaff P hPZ
      refine hoq0 ξ η fun h0 => hPf ((hZf _).2 ⟨ξ, η, rfl, hP, h0⟩)
    have h2 : ∑ P ∈ Zf, oq P = ∑ ξ ∈ (q₀.map (algebraMap k K)).roots.toFinset,
        ∑ η ∈ (nthRoots n ((F.map (algebraMap k K)).eval ξ)).toFinset,
          oqZ n (q₀.map (algebraMap k K)) ξ η := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.sum_image fun η₁ _ η₂ _ h => by simpa using h]
        rfl
      · intro ξ₁ _ ξ₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro P h₁ h₂
        obtain ⟨η₁, -, rfl⟩ := Finset.mem_image.1 h₁
        obtain ⟨η₂, -, h⟩ := Finset.mem_image.1 h₂
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact hne h.1.symm
    rw [h1, h2]
    simp only [sum_oqZ_fibre n hnK _ _ hqK0]
    rw [← Nat.cast_sum, ← Finset.mul_sum]
    congr 2
    rw [show (∑ ξ ∈ (q₀.map (algebraMap k K)).roots.toFinset, (q₀.map (algebraMap k K)).rootMultiplicity ξ) =
        ∑ ξ ∈ (q₀.map (algebraMap k K)).roots.toFinset, (q₀.map (algebraMap k K)).roots.count ξ from
        Finset.sum_congr rfl fun ξ _ => (count_roots _).symm,
      Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  -- `Σ_Z Da = deg Da`
  have hsumD : ∑ P ∈ Z, Da P = degK Da := by
    have h1 : ∑ P ∈ Z, Da P = ∑ P ∈ Zd, Da P := by
      refine (Finset.sum_subset Finset.subset_union_right fun P hPZ hPd => ?_).symm
      obtain ⟨ξ, η, rfl, -⟩ := hZaff P hPZ
      by_contra h0
      exact hPd (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, by simp⟩)
    have h2 : degK Da = ∑ P ∈ Zd, Da P := by
      rw [degK, Finsupp.sum]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun P hP hPd => ?_).symm
      have : P = none := by
        by_contra hne; exact hPd (Finset.mem_filter.2 ⟨hP, hne⟩)
      rw [this, affDiv_none]
    rw [h1, h2]
  -- `S`
  let S := Z.filter fun P => 0 < c P
  have hsumS : ∑ P ∈ S, c P = ((n * q₀.natDegree : ℕ) : ℤ) - degK Da := by
    have : ∑ P ∈ S, c P = ∑ P ∈ Z, c P := by
      refine Finset.sum_filter_of_ne fun P hPZ hne => ?_
      obtain ⟨ξ, η, rfl, hP⟩ := hZaff P hPZ
      exact lt_of_le_of_ne (hc0 ξ η hP) (Ne.symm hne)
    rw [this]
    simp only [c, Finset.sum_sub_distrib, hsumoq, hsumD]
  have hSZ : ∀ P ∈ S, P ∈ Z ∧ 0 < c P := fun P hP => Finset.mem_filter.1 hP
  have hSaff : ∀ P ∈ S, ∃ ξ η, P = some (ξ, η) := fun P hP => by
    obtain ⟨ξ, η, h, -⟩ := hZaff P (hSZ P hP).1; exact ⟨ξ, η, h⟩
  -- points of `S` are algebraic
  have hSint : ∀ ξ η, some (ξ, η) ∈ S → IsIntegral k ξ ∧ IsIntegral k η := by
    intro ξ η hS
    obtain ⟨hZ, hpos⟩ := hSZ _ hS
    obtain ⟨ξ', η', he', hP⟩ := hZaff _ hZ
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    have hξ : IsIntegral k ξ := by
      by_cases hq : (q₀.map (algebraMap k K)).eval ξ = 0
      · refine (IsAlgebraic.isIntegral ⟨q₀, hq₀, ?_⟩)
        rw [aeval_def, eval₂_eq_eval_map, hq]
      · have hD0 : Da (some (ξ, η)) ≠ 0 := by
          intro h0
          simp only [c, hoq0 ξ η hq, h0, sub_zero, lt_irrefl] at hpos
        by_contra hni
        apply hD0
        exact ratK_transc hDa n hn0 F ξ η hP fun halg => hni (halg.isIntegral)
    refine ⟨hξ, IsIntegral.of_pow hn0 ?_⟩
    rw [hP, eval_map, ← aeval_def]
    have := (aeval (⟨ξ, hξ⟩ : integralClosure k K) F).2
    rw [Polynomial.aeval_subalgebra_coe] at this
    exact (mem_integralClosure_iff k K).1 this
  -- conjugacy preserves `c` and `S`
  have hcconj : ∀ ξ η ξ' η', ConjK k ξ η ξ' η' → c (some (ξ', η')) = c (some (ξ, η)) := by
    intro ξ η ξ' η' h
    have h1 := ordK_conj n hnK F (cstK n q₀) h
    rw [← cstK_map, hoq, hoq] at h1
    have h2 := ratK_conj hDa h
    simp only [c]
    rw [WithTop.coe_inj.1 h1, h2]
  have hSconj : ∀ ξ η ξ' η', some (ξ, η) ∈ S → ConjK k ξ η ξ' η' → some (ξ', η') ∈ S := by
    intro ξ η ξ' η' hS h
    obtain ⟨hZ, hpos⟩ := hSZ _ hS
    obtain ⟨ξ₀, η₀, he', hP⟩ := hZaff _ hZ
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    have hP' := onCurve_conj n F h hP
    have hc' := hcconj ξ η ξ' η' h
    refine Finset.mem_filter.2 ⟨hZmem ξ' η' hP' ?_, by rw [hc']; exact hpos⟩
    by_contra hno
    push Not at hno
    have := hoq0 ξ' η' hno.1
    rw [← hc'] at hpos
    simp only [c, this, hno.2, sub_zero, lt_irrefl] at hpos
  have hSnn : 0 ≤ ∑ P ∈ S, c P := Finset.sum_nonneg fun P hP => (hSZ P hP).2.le
  -- the points at infinity
  set R₀ : k[X] := X ^ g - C F.leadingCoeff with hR₀
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF0
  have hRK : (infDatumK1 n (F.map (algebraMap k K))).R = R₀.map (algebraMap k K) := by
    simp only [infDatumK1, hdK, hR₀, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      leadingCoeff_map]
    rfl
  have hR₀K0 : R₀.map (algebraMap k K) ≠ 0 := by
    rw [hR₀, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_ne_zero hg0 _
  set Rts := (R₀.map (algebraMap k K)).roots.toFinset with hRts
  have hmemR : ∀ u, u ∈ Rts ↔ (infDatumK1 n (F.map (algebraMap k K))).R.IsRoot u := by
    intro u; rw [hRK, hRts, Multiset.mem_toFinset, mem_roots hR₀K0]
  have hcardR : Rts.card = g := by
    have hsep : (R₀.map (algebraMap k K)).Separable := by
      rw [hR₀, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      exact separable_X_pow_sub_C _ hgK ((map_ne_zero_iff _ (algebraMap k K).injective).2 hlc)
    rw [hRts, Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      hR₀, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, natDegree_X_pow_sub_C]
  have hRne : Rts.Nonempty := Finset.card_pos.1 (by rw [hcardR]; exact hg0)
  set m := Rts.sup' hRne fun u => D (.inr u) with hm
  have hmle : ∀ u ∈ Rts, D (.inr u) ≤ m := fun u hu => Finset.le_sup' (fun u => D (.inr u)) hu
  let ci : K → ℤ := fun u => m - D (.inr u)
  have hdeg : degK3 D = degK Da + ∑ u ∈ Rts, D (.inr u) :=
    degK3_split D Rts fun u hu => (hmemR u).2 (hDc _ hu)
  have hsumci : ∑ u ∈ Rts, ci u = (g : ℤ) * m - ∑ u ∈ Rts, D (.inr u) := by
    simp only [ci, Finset.sum_sub_distrib, Finset.sum_const, hcardR, nsmul_eq_mul]
  have hdegRts : ∑ u ∈ Rts, D (.inr u) ≤ (g : ℤ) * m := by
    have := Finset.sum_le_sum fun u hu => hmle u hu
    rwa [Finset.sum_const, hcardR, nsmul_eq_mul] at this
  have hkum0 : (0 : ℤ) ≤ kumGenus n F.natDegree := Nat.cast_nonneg _
  -- the case `M < 0`
  by_cases hMneg : (e : ℤ) * q₀.natDegree + m < 0
  · refine ⟨0, Fin.elim0, linearIndependent_empty_type, fun j => j.elim0, ?_⟩
    rw [hsumS] at hSnn
    have hgm : (g : ℤ) * ((e : ℤ) * q₀.natDegree + m) ≤ -1 := by
      have : (1 : ℤ) ≤ g := by exact_mod_cast hg0
      nlinarith
    have hn' : ((n * q₀.natDegree : ℕ) : ℤ) = (g : ℤ) * ((e : ℤ) * q₀.natDegree) := by
      rw [← heg]; push_cast; ring
    rw [hdeg]
    push_cast
    nlinarith
  push Not at hMneg
  set M : ℕ := ((e : ℤ) * q₀.natDegree + m).toNat with hMdef
  have hM : (M : ℤ) = (e : ℤ) * q₀.natDegree + m := Int.toNat_of_nonneg hMneg
  -- affine classes (M2's)
  let _ : Setoid (PtK K) := conjSetoid k
  let T : Finset (Quotient (conjSetoid (K := K) k)) := S.image fun P => ⟦P⟧
  have hout : ∀ q ∈ T, q.out ∈ S := by
    intro q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
    have hr : ConjPt k (⟦P⟧ : Quotient (conjSetoid (K := K) k)).out P := Quotient.mk_out P
    obtain ⟨ξ, η, rfl⟩ := hSaff P hP
    rcases hq' : (⟦some (ξ, η)⟧ : Quotient (conjSetoid (K := K) k)).out with _ | ⟨ξ', η'⟩
    · rw [hq'] at hr; exact hr.elim
    · rw [hq'] at hr; exact hSconj ξ η ξ' η' hP (conjK_symm hr)
  have hTaff : ∀ q ∈ T, q.out = some (ptx q.out) := by
    intro q hq
    obtain ⟨ξ, η, he'⟩ := hSaff _ (hout q hq)
    rw [he']; rfl
  let L : T → IntermediateField k K := fun q => adjoin k ({(ptx q.1.out).1, (ptx q.1.out).2} : Set K)
  let cq : T → ℕ := fun q => (c q.1.out).toNat
  have hfd : ∀ q : T, FiniteDimensional k (L q) := fun q => by
    have hS := hout q.1 q.2
    rw [hTaff q.1 q.2] at hS
    obtain ⟨h1, h2⟩ := hSint _ _ hS
    exact finiteDimensional_adjoin (by rintro x (rfl | rfl); exacts [h1, h2])
  have hΦex : ∀ q : T, ∃ Φ : (Fin n → k[X]) →ₗ[k] (Fin (cq q) → L q), ∀ b, Φ b = 0 →
      ((cq q : ℤ) : WithTop ℤ) ≤ ordK n (F.map (algebraMap k (L q)))
        (fun j => (b j).map (algebraMap k (L q)))
        (some (⟨(ptx q.1.out).1, mem_adj_left k _ _⟩, ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩)) := by
    intro q
    apply exists_cond n hn0 F _ _ _ (cq q)
    intro h0
    have hη : (ptx q.1.out).2 = 0 := congrArg Subtype.val h0
    have hS := hout q.1 q.2
    rw [hTaff q.1 q.2] at hS
    obtain ⟨hZ, -⟩ := hSZ _ hS
    obtain ⟨ξ', η', he', hP⟩ := hZaff _ hZ
    simp only [Option.some.injEq] at he'
    obtain ⟨hx, hy⟩ : (ptx q.1.out).1 = ξ' ∧ (ptx q.1.out).2 = η' := by rw [he']; exact ⟨rfl, rfl⟩
    rw [← hx, ← hy, hη, zero_pow (by omega)] at hP
    apply (algebraMap (L q) K).injective
    rw [map_zero]
    have := algHom_eval_map (IsScalarTower.toAlgHom k (L q) K) F
      ⟨(ptx q.1.out).1, mem_adj_left k _ _⟩
    exact this.trans hP.symm
  choose Φ hΦ using hΦex
  -- classes at infinity
  let ciP : PtK K → ℤ := fun P => ci (ptx P).2
  have hciconj : ∀ ξ η ξ' η', ConjK k ξ η ξ' η' → ciP (some (ξ', η')) = ciP (some (ξ, η)) := by
    intro ξ η ξ' η' ⟨σ, h1, h2⟩
    have hle : adjoin k ({η} : Set K) ≤ adjoin k ({ξ, η} : Set K) :=
      adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
    have := hD.2 η (σ.comp (IntermediateField.inclusion hle))
    simp only [ciP, ci, ptx, Option.getD_some]
    rw [← h2]
    have e1 : (σ.comp (IntermediateField.inclusion hle)) ⟨η, subset_adjoin k _ (by simp)⟩ =
        σ ⟨η, mem_adj_right k ξ η⟩ := rfl
    rw [e1] at this
    rw [this]
  let Si : Finset (PtK K) := (Rts.filter fun u => 0 < ci u).image fun u => some (0, u)
  have hSi : ∀ P, P ∈ Si ↔ ∃ u, P = some (0, u) ∧ u ∈ Rts ∧ 0 < ci u := by
    intro P
    simp only [Si, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hc⟩, rfl⟩; exact ⟨u, rfl, hu, hc⟩
    · rintro ⟨u, rfl, hu, hc⟩; exact ⟨u, ⟨hu, hc⟩, rfl⟩
  have hRint : ∀ u ∈ Rts, IsIntegral k u := by
    intro u hu
    rw [hRts, Multiset.mem_toFinset, mem_roots hR₀K0, IsRoot.def, eval_map, ← aeval_def] at hu
    refine IsAlgebraic.isIntegral ⟨R₀, ?_, hu⟩
    rw [hR₀]; exact X_pow_sub_C_ne_zero hg0 _
  have hSiaff : ∀ P ∈ Si, ∃ ξ η, P = some (ξ, η) := fun P hP => by
    obtain ⟨u, rfl, -⟩ := (hSi P).1 hP; exact ⟨0, u, rfl⟩
  have hSiint : ∀ ξ η, some (ξ, η) ∈ Si → IsIntegral k ξ ∧ IsIntegral k η := by
    intro ξ η hP
    obtain ⟨u, he', hu, -⟩ := (hSi _).1 hP
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    rw [he'.1, he'.2]
    exact ⟨isIntegral_zero, hRint u hu⟩
  have hSiconj : ∀ ξ η ξ' η', some (ξ, η) ∈ Si → ConjK k ξ η ξ' η' → some (ξ', η') ∈ Si := by
    intro ξ η ξ' η' hP h
    obtain ⟨u, he', hu, hcu⟩ := (hSi _).1 hP
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨hξ0, hηu⟩ := he'
    subst hξ0; rw [hηu] at h
    have hc' := hciconj 0 u ξ' η' h
    obtain ⟨σ, h1, h2⟩ := h
    have hξ' : ξ' = 0 := by rw [← h1]; exact (map_eq_zero_iff σ σ.injective).2 rfl
    refine (hSi _).2 ⟨η', by rw [hξ'], ?_, ?_⟩
    · rw [hRts, Multiset.mem_toFinset, mem_roots hR₀K0, IsRoot.def] at hu ⊢
      have h0 : (R₀.map (algebraMap k (adjoin k ({0, u} : Set K)))).eval ⟨u, mem_adj_right k 0 u⟩ = 0 := by
        apply (algebraMap (adjoin k ({0, u} : Set K)) K).injective
        rw [map_zero]
        exact (algHom_eval_map (IsScalarTower.toAlgHom k (adjoin k ({0, u} : Set K)) K) R₀
          ⟨u, mem_adj_right k 0 u⟩).trans hu
      rw [← h2, ← algHom_eval_map σ R₀, h0, map_zero]
    · have : ciP (some (ξ', η')) = ci η' := rfl
      rw [← this, hc']; exact hcu
  -- representatives at infinity and their conditions
  let Ti : Finset (Quotient (conjSetoid (K := K) k)) := Si.image fun P => ⟦P⟧
  have houti : ∀ q ∈ Ti, q.out ∈ Si := by
    intro q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
    have hr : ConjPt k (⟦P⟧ : Quotient (conjSetoid (K := K) k)).out P := Quotient.mk_out P
    obtain ⟨ξ, η, rfl⟩ := hSiaff P hP
    rcases hq' : (⟦some (ξ, η)⟧ : Quotient (conjSetoid (K := K) k)).out with _ | ⟨ξ', η'⟩
    · rw [hq'] at hr; exact hr.elim
    · rw [hq'] at hr; exact hSiconj ξ η ξ' η' hP (conjK_symm hr)
  have hTiaff : ∀ q ∈ Ti, q.out = some (0, (ptx q.out).2) := by
    intro q hq
    obtain ⟨u, he', -⟩ := (hSi _).1 (houti q hq)
    rw [he']; rfl
  let Li : Ti → IntermediateField k K := fun q => adjoin k ({(ptx q.1.out).1, (ptx q.1.out).2} : Set K)
  let cqi : Ti → ℕ := fun q => (ciP q.1.out).toNat
  have hfdi : ∀ q : Ti, FiniteDimensional k (Li q) := fun q => by
    have hS := houti q.1 q.2
    rw [hTiaff q.1 q.2] at hS
    obtain ⟨-, h2⟩ := hSiint _ _ hS
    have e1 : (ptx q.1.out).1 = 0 := by rw [hTiaff q.1 q.2]; rfl
    exact finiteDimensional_adjoin (by
      rintro x (rfl | rfl)
      · rw [e1]; exact isIntegral_zero
      · exact h2)
  have huq : ∀ q : Ti, (ptx q.1.out).2 ∈ Rts ∧ (ptx q.1.out).2 ≠ 0 := by
    intro q
    obtain ⟨u, he', hu, -⟩ := (hSi _).1 (houti q.1 q.2)
    have : (ptx q.1.out).2 = u := by rw [he']; rfl
    rw [this]
    refine ⟨hu, fun h0 => ?_⟩
    rw [h0, hRts, Multiset.mem_toFinset, mem_roots hR₀K0, IsRoot.def, eval_map, ← aeval_def, hR₀,
      map_sub, map_pow, aeval_X, aeval_C, zero_pow hg0.ne', zero_sub, neg_eq_zero] at hu
    exact hlc ((algebraMap k K).injective (hu.trans (map_zero _).symm))
  have hΨex : ∀ q : Ti, ∃ Ψ : (Fin n → k[X]) →ₗ[k] ((r : Fin e) → Fin (costK e β M (cqi q) r) → Li q),
      ∀ b, Ψ b = 0 → ∀ r : Fin e, ((costK e β M (cqi q) r : ℤ) : WithTop ℤ) ≤
        ordK g (F.reverse.map (algebraMap k (Li q)))
          (fun m => (pieceK n e g β M b r m).map (algebraMap k (Li q)))
          (some (0, ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩)) := by
    intro q
    exact exists_cond_inf n hn0 F _ (fun h0 => (huq q).2 (congrArg Subtype.val h0)) M (cqi q)
  choose Ψ hΨ using hΨex
  -- the monomials of weight `≤ g·M`
  let u : idxW n F.natDegree (g * M) → (Fin n → k[X]) := fun x j =>
    if (j : ℕ) = x.1.1 then X ^ x.1.2 else 0
  have hu : LinearIndependent k u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha x
    have hx := x.2
    simp only [idxW, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    have h := congrArg (fun b : Fin n → k[X] => (b ⟨x.1.1, hx.1.1⟩).coeff x.1.2) ha
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, finsetSum_coeff, coeff_smul,
      smul_eq_mul, coeff_zero] at h
    rw [Finset.sum_eq_single x] at h
    · simpa [u] using h
    · intro y _ hyx
      simp only [u]
      split_ifs with h1
      · rw [coeff_X_pow, if_neg, mul_zero]
        intro h2
        exact hyx (Subtype.ext (Prod.ext h1.symm h2.symm))
      · simp
    · simp
  have : ∀ q : T, FiniteDimensional k (L q) := hfd
  have : ∀ q : Ti, FiniteDimensional k (Li q) := hfdi
  obtain ⟨r, v, hv, hspan, hker, hcard⟩ := exists_indep_ker u hu ((LinearMap.pi Φ).prod (LinearMap.pi Ψ))
  -- the weights of the span
  have hW : ∀ b ∈ Submodule.span k (Set.range u), ∀ (j : Fin n) (i : ℕ), (b j).coeff i ≠ 0 →
      n * i + F.natDegree * j ≤ g * M := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      intro j i hji
      have hy := y.2
      simp only [idxW, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
      simp only [u] at hji
      split_ifs at hji with h1
      · rw [coeff_X_pow] at hji
        split_ifs at hji with h2
        · rw [h1, h2]; exact hy.2
        · exact absurd rfl hji
      · exact absurd (Polynomial.coeff_zero i) hji
    | zero => intro j i h; simp at h
    | add x y _ _ hx hy =>
      intro j i h
      simp only [Pi.add_apply, coeff_add] at h
      by_cases hx0 : (x j).coeff i = 0
      · exact hy j i (by simpa [hx0] using h)
      · exact hx j i hx0
    | smul a x _ hx =>
      intro j i h
      simp only [Pi.smul_apply, coeff_smul, smul_eq_mul] at h
      exact hx j i (right_ne_zero_of_mul h)
  have hwt : ∀ j (i : Fin n), (v j i).map (algebraMap k K) ≠ 0 →
      e * ((v j i).map (algebraMap k K)).natDegree + β * (i : ℕ) ≤ M := by
    intro j i hi
    have hi' : v j i ≠ 0 := fun h0 => hi (by rw [h0, Polynomial.map_zero])
    have h := hW (v j) (hspan j) i _ (by rw [← leadingCoeff]; exact leadingCoeff_ne_zero.2 hi')
    rw [natDegree_map]
    have e1 : n * (v j i).natDegree + F.natDegree * i = g * (e * (v j i).natDegree + β * i) := by
      calc n * (v j i).natDegree + F.natDegree * i
          = (e * g) * (v j i).natDegree + (β * g) * i := by rw [heg, hβg]
        _ = g * (e * (v j i).natDegree + β * i) := by ring
    rw [e1] at h
    exact Nat.le_of_mul_le_mul_left h hg0
  refine ⟨r, v, hv, fun j => ?_, ?_⟩
  · -- `v j ∈ LKq3`
    intro P hP
    rcases P with ⟨ξ, η⟩ | w
    · -- affine points (M2's)
      change ordK n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) (some (ξ, η)) +
          ((-D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
        ordK n (F.map (algebraMap k K)) (fun i => (v j i).map (algebraMap k K)) (some (ξ, η))
      rw [← affDiv_some, ← hDadef, hoq, ← WithTop.coe_add]
      by_cases hPS : some (ξ, η) ∈ S
      · let q : T := ⟨⟦some (ξ, η)⟧, Finset.mem_image_of_mem _ hPS⟩
        have hb0 : Φ q (v j) = 0 := congrFun (congrArg Prod.fst (hker j)) q
        have h1 := hΦ q (v j) hb0
        rw [← ordK_adjoin n hnK F (v j)] at h1
        have hr : ConjPt k q.1.out (some (ξ, η)) := Quotient.mk_out (some (ξ, η))
        rw [hTaff q.1 q.2] at hr
        have h2 := ordK_conj n hnK F (v j) hr
        have h3 := hcconj _ _ _ _ hr
        rw [h2]
        refine le_trans (le_of_eq ?_) h1
        congr 1
        have hpos := (hSZ _ hPS).2
        have hcq' : c q.1.out = c (some (ξ, η)) := by
          have e' : c q.1.out = c (some (ptx q.1.out)) := by rw [← hTaff q.1 q.2]
          rw [e', h3]
          rfl
        simp only [cq]
        rw [hcq', Int.toNat_of_nonneg hpos.le]
        simp only [c]
        ring
      · have hc : c (some (ξ, η)) ≤ 0 := by
          by_cases hZ : some (ξ, η) ∈ Z
          · by_contra h; push Not at h; exact hPS (Finset.mem_filter.2 ⟨hZ, h⟩)
          · have hq : (q₀.map (algebraMap k K)).eval ξ ≠ 0 := fun h0 => hZ (hZmem ξ η hP (Or.inl h0))
            have hD0 : Da (some (ξ, η)) = 0 := by
              by_contra h0; exact hZ (hZmem ξ η hP (Or.inr h0))
            simp only [c, hoq0 ξ η hq, hD0, sub_zero, le_refl]
        refine le_trans (WithTop.coe_le_coe.2 ?_) (ordK_aff_nonneg _ _ _ ξ η)
        simp only [c] at hc
        omega
    · -- points at infinity
      have hwR : w ∈ Rts := (hmemR w).2 hP
      have hciw : 0 ≤ ci w := sub_nonneg.2 (hmle w hwR)
      rw [ordK3_cstK_inr hn0 _ _ hqK0 w, natDegree_map]
      have hPw : (infDatumK1 n (F.map (algebraMap k K))).R.IsRoot w := hP
      have hwtK : ∀ i : Fin n, (v j i).map (algebraMap k K) ≠ 0 →
          (n / Nat.gcd n (F.map (algebraMap k K)).natDegree) * ((v j i).map (algebraMap k K)).natDegree +
            ((F.map (algebraMap k K)).natDegree / Nat.gcd n (F.map (algebraMap k K)).natDegree) * (i : ℕ) ≤ M := by
        rw [hdK]; exact hwt j
      have hbound := ordK3_inr_ge_of_pieces n hnK (F.map (algebraMap k K)) hFK0
        (fun i => (v j i).map (algebraMap k K)) M (ci w).toNat hwtK w hPw (by
          rw [hdK]
          intro ρ
          rw [Risch.JacK.reverse_map_inj _ (algebraMap k K).injective, pieceK_map]
          by_cases hcw : 0 < ci w
          · -- the class of `(0, w)`
            have hPSi : some (0, w) ∈ Si := (hSi _).2 ⟨w, rfl, hwR, hcw⟩
            let q : Ti := ⟨⟦some (0, w)⟧, Finset.mem_image_of_mem _ hPSi⟩
            have hb0 : Ψ q (v j) = 0 := congrFun (congrArg Prod.snd (hker j)) q
            have h1 := hΨ q (v j) hb0 ρ
            have hr : ConjPt k q.1.out (some (0, w)) := Quotient.mk_out (s := conjSetoid k) (some (0, w))
            have hT' : q.1.out = some (ptx q.1.out) := by rw [hTiaff q.1 q.2]; rfl
            have hr' : ConjK k (ptx q.1.out).1 (ptx q.1.out).2 0 w := by
              have := hr; rw [hT'] at this; exact this
            have hcq : cqi q = (ci w).toNat := by
              simp only [cqi]
              rw [hT', ← hciconj _ _ _ _ hr']
              rfl
            obtain ⟨σ, -, hσu⟩ := hr'
            have hgL : (g : Li q) ≠ 0 := fun h0 => hgK (by
              have := congrArg (algebraMap (Li q) K) h0; rwa [map_natCast, map_zero] at this)
            have h2 := ordK_map σ.toRingHom g hgL (F.reverse.map (algebraMap k (Li q)))
              (fun m => (pieceK n e g β M (v j) ρ m).map (algebraMap k (Li q)))
              (some (0, ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩))
            have hcomp : σ.toRingHom.comp (algebraMap k (Li q)) = algebraMap k K := σ.comp_algebraMap
            simp only [Polynomial.map_map, hcomp, Option.map_some, Prod.map] at h2
            have e0 : σ.toRingHom 0 = 0 := map_zero _
            have eu : σ.toRingHom ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩ = w := by
              rw [← hσu]; rfl
            rw [e0, eu] at h2
            rw [h2, ← hcq]
            exact h1
          · have hc0' : (ci w).toNat = 0 := by omega
            rw [hc0']
            have : costK e β M 0 ρ = 0 := by
              unfold costK
              have := rhoK_lt he0 β M ρ
              exact Nat.div_eq_of_lt (by omega)
            rw [this]
            exact ordK_aff_nonneg _ _ _ _ _)
      refine le_trans (le_of_eq ?_) hbound
      rw [← WithTop.coe_add]
      congr 1
      rw [Int.toNat_of_nonneg hciw, hM, natDegree_map, ← hg, ← he]
      simp only [ci]
      push_cast
      ring
  · -- the count
    have hcardι := card_idxW_ge3 n F.natDegree M hn
    have hfin1 : Module.finrank k ((q : T) → (Fin (cq q) → L q)) =
        ∑ q : T, cq q * Module.finrank k (L q) := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hfin2 : Module.finrank k ((q : Ti) → (r : Fin e) → Fin (costK e β M (cqi q) r) → Li q) =
        ∑ q : Ti, cqi q * Module.finrank k (Li q) := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun r => costK e β M (cqi q) r),
        sum_costK he0 (Nat.coprime_div_gcd_div_gcd hg0) M (cqi q)]
    rw [Module.finrank_prod, hfin1, hfin2] at hcard
    have hcost1 : ((∑ q : T, cq q * Module.finrank k (L q) : ℕ) : ℤ) ≤ ∑ P ∈ S, c P :=
      class_cost S hSaff hSint hSconj c (fun P hP => (hSZ P hP).2) hcconj
    have hcost2 : ((∑ q : Ti, cqi q * Module.finrank k (Li q) : ℕ) : ℤ) ≤ ∑ P ∈ Si, ciP P :=
      class_cost Si hSiaff hSiint hSiconj ciP
        (fun P hP => by obtain ⟨u, rfl, -, hcu⟩ := (hSi P).1 hP; exact hcu) hciconj
    have hSisum : ∑ P ∈ Si, ciP P = ∑ u ∈ Rts, ci u := by
      rw [Finset.sum_image (fun u₁ _ u₂ _ h => by simpa using h)]
      show ∑ u ∈ Rts.filter (fun u => 0 < ci u), ci u = _
      rw [Finset.sum_filter_of_ne fun u hu hne => lt_of_le_of_ne (sub_nonneg.2 (hmle u hu)) (Ne.symm hne)]
    rw [hsumS] at hcost1
    rw [hSisum, hsumci] at hcost2
    rw [hdeg]
    have hgM : ((g * M : ℕ) : ℤ) = ((n * q₀.natDegree : ℕ) : ℤ) + g * m := by
      push_cast; rw [hM, ← heg]; push_cast; ring
    have hcardι' : ((g * M : ℕ) : ℤ) + 1 ≤ (idxW n F.natDegree (g * M)).card + kumGenus n F.natDegree := by
      exact_mod_cast hcardι
    have hcard' : ((idxW n F.natDegree (g * M)).card : ℤ) ≤ r + ((∑ q : T, cq q * Module.finrank k (L q) +
        ∑ q : Ti, cqi q * Module.finrank k (Li q) : ℕ) : ℤ) := by
      rw [Fintype.card_coe] at hcard
      exact_mod_cast hcard
    push_cast at hcard' hcost1 hcost2 hgM hcardι'
    linarith
end Risch.G5
end


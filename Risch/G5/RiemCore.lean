import Risch.G5.RiemAux
import Risch.G5.RiemClass

/-!
# G5c milestone 3 (C1c): E-S1, Riemann's inequality over `k`

ADR 0038 amendment E, E-S1 `riemann_core` (signed off 2026-11-19).

Proof (the ADR's sketch):
* `Z`: the affine curve points over a root of `q₀` or in `D`'s support; `c(P) = ord_P q₀ − D(P) ≥ 0`
  (`hpole`), and `Σ_Z c = n·deg q₀ − Σ_aff D` (the fibre identity, `sum_oqZ_fibre`).
* `S = {c > 0} ⊆ Z` is closed under conjugacy over `k`, its points are algebraic (`ratK_transc`), and
  `c` is constant on classes (`ratK_conj`, `ordK_conj`).
* One `k`-linear condition map per class (`exists_cond` over `k(t)` at a representative `t`), with
  `dim ≤ c(t)·[k(t):k] ≤ Σ_{class} c` (`card_conj_ge`).
* On the monomials of weight `≤ N = n·deg q₀ + D(∞)` (at least `N + 1 − g` of them, `card_idxW_ge`),
  the common kernel has dimension `≥ N + 1 − g − Σ_S c = deg D − g + 1` (`exists_indep_ker`); its
  elements lie in `LKq` (at `∞` by the weights, at `S` by the conditions and conjugacy, elsewhere since
  `c ≤ 0`).
-/

namespace Risch.G5

open Polynomial IntermediateField

/-- Proof-internal: the coordinates of a point (`(0, 0)` for `∞`). -/
def ptx {K : Type*} [Zero K] (P : PtK K) : K × K := P.getD (0, 0)

section Transfer

variable {K : Type*} [Field K] {k : Type*} [Field k] [Algebra k K]

/-- `ordK` over `K` at a point of `k(ξ, η)`, computed over `k(ξ, η)`. -/
lemma ordK_adjoin (n : ℕ) (hn : (n : K) ≠ 0) (F : k[X]) (b : Fin n → k[X]) (ξ η : K) :
    ordK n (F.map (algebraMap k K)) (fun j => (b j).map (algebraMap k K)) (some (ξ, η)) =
      ordK n (F.map (algebraMap k (adjoin k ({ξ, η} : Set K))))
        (fun j => (b j).map (algebraMap k (adjoin k ({ξ, η} : Set K))))
        (some (⟨ξ, mem_adj_left k ξ η⟩, ⟨η, mem_adj_right k ξ η⟩)) := by
  have hnA : (n : adjoin k ({ξ, η} : Set K)) ≠ 0 := fun h0 => hn (by
    have := congrArg (algebraMap (adjoin k ({ξ, η} : Set K)) K) h0
    rwa [map_natCast, map_zero] at this)
  have e2 := ordK_map (algebraMap (adjoin k ({ξ, η} : Set K)) K) n hnA
    (F.map (algebraMap k (adjoin k ({ξ, η} : Set K))))
    (fun j => (b j).map (algebraMap k (adjoin k ({ξ, η} : Set K))))
    (some (⟨ξ, mem_adj_left k ξ η⟩, ⟨η, mem_adj_right k ξ η⟩))
  have hι : (algebraMap (adjoin k ({ξ, η} : Set K)) K).comp (algebraMap k (adjoin k ({ξ, η} : Set K))) =
      algebraMap k K := (IsScalarTower.algebraMap_eq k _ K).symm
  simp only [Polynomial.map_map, hι, Option.map_some, Prod.map] at e2
  exact e2

lemma cstK_map (n : ℕ) (q : k[X]) :
    cstK n (q.map (algebraMap k K)) = fun j => (cstK n q j).map (algebraMap k K) := by
  funext j
  simp only [cstK]
  split_ifs <;> simp

end Transfer

/-- **E-S1 (C1a–C1c), Riemann's inequality over `k`, generic.** (Signed off, ADR 0038 amendment E.) -/
theorem riemann_core {K k : Type*} [Field K] [IsAlgClosed K] [Field k] [PerfectField k] [Algebra k K]
    (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (F : k[X]) (hF : (F.map (algebraMap k K)).Separable)
    (hgcd : Nat.gcd n F.natDegree = 1)
    (D : PtK K →₀ ℤ) (hD : RatK k D) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap k K)) P)
    (q₀ : k[X]) (hq₀ : q₀ ≠ 0)
    (hpole : ∀ ξ η : K, onCurveK n (F.map (algebraMap k K)) (some (ξ, η)) →
      ((D (some (ξ, η)) : ℤ) : WithTop ℤ) ≤
        ordK n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) (some (ξ, η))) :
    ∃ (r : ℕ) (v : Fin r → (Fin n → k[X])), LinearIndependent k v ∧
      (∀ j, v j ∈ LKq (K := K) k n F q₀ D) ∧
      degK D - (((n - 1) * (F.natDegree - 1) / 2 : ℕ) : ℤ) + 1 ≤ (r : ℤ) := by
  classical
  have hn0 : 0 < n := by omega
  have hd1 : 1 ≤ F.natDegree := by
    by_contra h
    have h0 : F.natDegree = 0 := by omega
    rw [h0, Nat.gcd_zero_right] at hgcd
    omega
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hd1; omega
  have hFK0 : F.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hF0
  have hqK0 : q₀.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hq₀
  -- orders of `q₀` and the excess `c`
  let oq : PtK K → ℤ := fun P => oqZ n (q₀.map (algebraMap k K)) (ptx P).1 (ptx P).2
  let c : PtK K → ℤ := fun P => oq P - D P
  have hoq : ∀ ξ η, ordK n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) (some (ξ, η)) =
      ((oq (some (ξ, η)) : ℤ) : WithTop ℤ) :=
    fun ξ η => ordK_cstK_aff n hn0 _ _ hqK0 ξ η
  have hc0 : ∀ ξ η, η ^ n = (F.map (algebraMap k K)).eval ξ → 0 ≤ c (some (ξ, η)) := by
    intro ξ η hP
    have h := hpole ξ η hP
    rw [hoq] at h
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
  let Zd : Finset (PtK K) := D.support.filter fun P => P ≠ none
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
      · exact ⟨ξ, η, rfl, hDc _ (Finsupp.mem_support_iff.1 hs)⟩
  have hZmem : ∀ ξ η, η ^ n = (F.map (algebraMap k K)).eval ξ →
      ((q₀.map (algebraMap k K)).eval ξ = 0 ∨ D (some (ξ, η)) ≠ 0) → some (ξ, η) ∈ Z := by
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
  -- `Σ_Z D = deg D − D(∞)`
  have hsumD : ∑ P ∈ Z, D P = degK D - D none := by
    have h1 : ∑ P ∈ Z, D P = ∑ P ∈ Zd, D P := by
      refine (Finset.sum_subset Finset.subset_union_right fun P hPZ hPd => ?_).symm
      obtain ⟨ξ, η, rfl, -⟩ := hZaff P hPZ
      by_contra h0
      exact hPd (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, by simp⟩)
    have h2 : degK D = ∑ P ∈ Zd, D P + D none := by
      rw [degK, Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not D.support (fun P => P ≠ none)]
      congr 1
      by_cases hN : D none = 0
      · rw [hN]
        refine Finset.sum_eq_zero fun P hP => ?_
        obtain ⟨-, hP⟩ := Finset.mem_filter.1 hP
        push Not at hP
        rw [hP, hN]
      · have : (D.support.filter fun P => ¬ P ≠ none) = {none} := by
          ext P
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_not, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro rfl; exact ⟨hN, rfl⟩
        rw [this, Finset.sum_singleton]
    rw [h1, h2]
    ring
  -- `S`
  let S := Z.filter fun P => 0 < c P
  have hsumS : ∑ P ∈ S, c P = ((n * q₀.natDegree : ℕ) : ℤ) - (degK D - D none) := by
    have : ∑ P ∈ S, c P = ∑ P ∈ Z, c P := by
      refine Finset.sum_filter_of_ne fun P hPZ hne => ?_
      obtain ⟨ξ, η, rfl, hP⟩ := hZaff P hPZ
      exact lt_of_le_of_ne (hc0 ξ η hP) (Ne.symm hne)
    rw [this]
    simp only [c, Finset.sum_sub_distrib, hsumoq, hsumD]
  have hSZ : ∀ P ∈ S, P ∈ Z ∧ 0 < c P := fun P hP => Finset.mem_filter.1 hP
  -- points of `S` are algebraic
  have hSint : ∀ ξ η, some (ξ, η) ∈ S → IsIntegral k ξ ∧ IsIntegral k η := by
    intro ξ η hS
    obtain ⟨hZ, hpos⟩ := hSZ _ hS
    obtain ⟨ξ', η', he, hP⟩ := hZaff _ hZ
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hξ : IsIntegral k ξ := by
      by_cases hq : (q₀.map (algebraMap k K)).eval ξ = 0
      · refine (IsAlgebraic.isIntegral ⟨q₀, hq₀, ?_⟩)
        rw [aeval_def, eval₂_eq_eval_map, hq]
      · have hD0 : D (some (ξ, η)) ≠ 0 := by
          intro h0
          simp only [c, hoq0 ξ η hq, h0, sub_zero, lt_irrefl] at hpos
        by_contra hni
        apply hD0
        exact ratK_transc hD n hn0 F ξ η hP fun halg => hni (halg.isIntegral)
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
    have h2 := ratK_conj hD h
    simp only [c]
    rw [WithTop.coe_inj.1 h1, h2]
  have hSconj : ∀ ξ η ξ' η', some (ξ, η) ∈ S → ConjK k ξ η ξ' η' → some (ξ', η') ∈ S := by
    intro ξ η ξ' η' hS h
    obtain ⟨hZ, hpos⟩ := hSZ _ hS
    obtain ⟨ξ₀, η₀, he, hP⟩ := hZaff _ hZ
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hP' := onCurve_conj n F h hP
    have hc' := hcconj ξ η ξ' η' h
    refine Finset.mem_filter.2 ⟨hZmem ξ' η' hP' ?_, by rw [hc']; exact hpos⟩
    by_contra hno
    push Not at hno
    have := hoq0 ξ' η' hno.1
    rw [← hc'] at hpos
    simp only [c, this, hno.2, sub_zero, lt_irrefl] at hpos
  -- the case `N < 0`
  have hSnn : 0 ≤ ∑ P ∈ S, c P := Finset.sum_nonneg fun P hP => (hSZ P hP).2.le
  have hg : (((n - 1) * (F.natDegree - 1) / 2 : ℕ) : ℤ) = (supGenus n F.natDegree : ℤ) := rfl
  rw [hg]
  by_cases hNneg : ((n * q₀.natDegree : ℕ) : ℤ) + D none < 0
  · refine ⟨0, Fin.elim0, linearIndependent_empty_type, fun j => j.elim0, ?_⟩
    rw [hsumS] at hSnn
    have : (0 : ℤ) ≤ (supGenus n F.natDegree : ℤ) := Nat.cast_nonneg _
    push_cast at hSnn hNneg ⊢
    omega
  push Not at hNneg
  set M₀ : ℕ := (((n * q₀.natDegree : ℕ) : ℤ) + D none).toNat with hM₀def
  have hM₀ : (M₀ : ℤ) = ((n * q₀.natDegree : ℕ) : ℤ) + D none := Int.toNat_of_nonneg hNneg
  -- representatives of the classes in `S`
  let _ : Setoid (PtK K) := conjSetoid k
  let T : Finset (Quotient (conjSetoid (K := K) k)) := S.image fun P => ⟦P⟧
  have hout : ∀ q ∈ T, q.out ∈ S := by
    intro q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
    have hr : ConjPt k (⟦P⟧ : Quotient (conjSetoid (K := K) k)).out P := Quotient.mk_out P
    obtain ⟨hZ, -⟩ := hSZ P hP
    obtain ⟨ξ, η, rfl, -⟩ := hZaff P hZ
    rcases hq' : (⟦some (ξ, η)⟧ : Quotient (conjSetoid (K := K) k)).out with _ | ⟨ξ', η'⟩
    · rw [hq'] at hr; exact hr.elim
    · rw [hq'] at hr; exact hSconj ξ η ξ' η' hP (conjK_symm hr)
  have hTaff : ∀ q ∈ T, q.out = some (ptx q.out) := by
    intro q hq
    obtain ⟨hZ, -⟩ := hSZ _ (hout q hq)
    obtain ⟨ξ, η, he, -⟩ := hZaff _ hZ
    rw [he]; rfl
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
    obtain ⟨ξ', η', he, hP⟩ := hZaff _ hZ
    simp only [Option.some.injEq] at he
    obtain ⟨hx, hy⟩ : (ptx q.1.out).1 = ξ' ∧ (ptx q.1.out).2 = η' := by rw [he]; exact ⟨rfl, rfl⟩
    rw [← hx, ← hy, hη, zero_pow (by omega)] at hP
    apply (algebraMap (L q) K).injective
    rw [map_zero]
    have := algHom_eval_map (IsScalarTower.toAlgHom k (L q) K) F
      ⟨(ptx q.1.out).1, mem_adj_left k _ _⟩
    exact this.trans hP.symm
  choose Φ hΦ using hΦex
  -- the monomials of weight `≤ M₀`
  let u : idxW n F.natDegree M₀ → (Fin n → k[X]) := fun x j =>
    if (j : ℕ) = x.1.1 then X ^ x.1.2 else 0
  have hu : LinearIndependent k u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hx := x.2
    simp only [idxW, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    have h := congrArg (fun b : Fin n → k[X] => (b ⟨x.1.1, hx.1.1⟩).coeff x.1.2) hg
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
  obtain ⟨r, v, hv, hspan, hker, hcard⟩ := exists_indep_ker u hu (LinearMap.pi Φ)
  -- the weights of the span
  have hW : ∀ b ∈ Submodule.span k (Set.range u), ∀ (j : Fin n) (i : ℕ), (b j).coeff i ≠ 0 →
      n * i + F.natDegree * j ≤ M₀ := by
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
  refine ⟨r, v, hv, fun j => ?_, ?_⟩
  · -- `v j ∈ LKq`
    intro P hP
    rcases P with _ | ⟨ξ, η⟩
    · -- at `∞`: the weights
      rw [ordK_cstK_inf n _ _ hqK0, natDegree_map]
      have hwt := ordK_inf_ge_of_weight n hnK (F.map (algebraMap k K)) hFK0
        (by rw [natDegree_map]; exact hgcd) (fun i => (v j i).map (algebraMap k K)) M₀ fun i hi => by
          rw [natDegree_map, natDegree_map]
          have hi' : v j i ≠ 0 := fun h0 => hi (by rw [h0, Polynomial.map_zero])
          have := hW (v j) (hspan j) i _ (by
            rw [← leadingCoeff]; exact leadingCoeff_ne_zero.2 hi')
          linarith [mul_comm (i : ℕ) F.natDegree]
      refine le_trans ?_ hwt
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by push_cast at hM₀ ⊢; omega)
    · -- affine points
      rw [hoq, ← WithTop.coe_add]
      by_cases hPS : some (ξ, η) ∈ S
      · let q : T := ⟨⟦some (ξ, η)⟧, Finset.mem_image_of_mem _ hPS⟩
        have hb0 : Φ q (v j) = 0 := congrFun (hker j) q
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
          have e : c q.1.out = c (some (ptx q.1.out)) := by rw [← hTaff q.1 q.2]
          rw [e, h3]
          rfl
        simp only [cq]
        rw [hcq', Int.toNat_of_nonneg hpos.le]
        simp only [c]
        ring
      · have hc : c (some (ξ, η)) ≤ 0 := by
          by_cases hZ : some (ξ, η) ∈ Z
          · by_contra h; push Not at h; exact hPS (Finset.mem_filter.2 ⟨hZ, h⟩)
          · have hq : (q₀.map (algebraMap k K)).eval ξ ≠ 0 := fun h0 => hZ (hZmem ξ η hP (Or.inl h0))
            have hD0 : D (some (ξ, η)) = 0 := by
              by_contra h0; exact hZ (hZmem ξ η hP (Or.inr h0))
            simp only [c, hoq0 ξ η hq, hD0, sub_zero, le_refl]
        refine le_trans (WithTop.coe_le_coe.2 ?_) (ordK_aff_nonneg _ _ _ ξ η)
        simp only [c] at hc
        omega
  · -- the count
    have hcardι := card_idxW_ge n F.natDegree M₀ hn0 hgcd
    have hfin : Module.finrank k ((q : T) → (Fin (cq q) → L q)) =
        ∑ q : T, cq q * Module.finrank k (L q) := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    -- the cost of each class
    have hcost : (∑ q : T, cq q * Module.finrank k (L q) : ℕ) ≤ ∑ P ∈ S, c P := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k)))
        (t := T) (fun P hP => Finset.mem_image_of_mem _ hP), Nat.cast_sum,
        ← Finset.sum_coe_sort T]
      refine Finset.sum_le_sum fun q _ => ?_
      have hS := hout q.1 q.2
      have hpos := (hSZ _ hS).2
      have hcq : (cq q : ℤ) = c q.1.out := Int.toNat_of_nonneg hpos.le
      -- the fibre of `q` is the class of `q.out`, where `c` is constant
      have hfib : ∀ P ∈ S.filter fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k)) = q.1,
          c P = c q.1.out := by
        intro P hP
        obtain ⟨hPS, hPq⟩ := Finset.mem_filter.1 hP
        have hr : ConjPt k q.1.out P := by
          have := Quotient.exact (hPq.trans (Quotient.out_eq q.1).symm)
          exact (conjSetoid k).iseqv.symm this
        obtain ⟨hZ, -⟩ := hSZ _ hPS
        obtain ⟨ξ, η, rfl, -⟩ := hZaff _ hZ
        rw [hTaff q.1 q.2] at hr ⊢
        exact hcconj _ _ _ _ hr
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
      push_cast
      rw [hcq, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hpos.le
      have hsub : (S.filter fun Q => ConjPt k (some (ptx q.1.out)) Q) ⊆
          S.filter fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k)) = q.1 := by
        intro Q hQ
        obtain ⟨hQS, hQ⟩ := Finset.mem_filter.1 hQ
        refine Finset.mem_filter.2 ⟨hQS, ?_⟩
        rw [← hTaff q.1 q.2] at hQ
        exact (Quotient.sound ((conjSetoid k).iseqv.symm hQ)).trans (Quotient.out_eq q.1)
      have hS' := hS
      rw [hTaff q.1 q.2] at hS'
      obtain ⟨h1, h2⟩ := hSint _ _ hS'
      have := card_conj_ge (ptx q.1.out).1 (ptx q.1.out).2 h1 h2 S
        (fun ξ' η' h => hSconj _ _ ξ' η' hS' h)
      exact_mod_cast this.trans (Finset.card_le_card hsub)
    rw [hfin] at hcard
    have hcardι' : ((M₀ + 1 : ℕ) : ℤ) ≤ (idxW n F.natDegree M₀).card + supGenus n F.natDegree := by
      exact_mod_cast hcardι
    have hcard' : ((idxW n F.natDegree M₀).card : ℤ) ≤ r + ∑ q : T, (cq q * Module.finrank k (L q) : ℕ) := by
      rw [Fintype.card_coe] at hcard
      exact_mod_cast hcard
    rw [hsumS] at hcost
    push_cast at hcardι' hcard' hcost hM₀
    omega

end Risch.G5

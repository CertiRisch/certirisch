import Risch.G5.RiemMap
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# G5c milestone 3 (C1c, classes): conjugate points over `k`

`(ξ', η')` is a `k`-conjugate of `(ξ, η)` (`ConjK`, proof-internal) when some `k`-embedding of
`k(ξ, η)` into `K` sends `(ξ, η)` to `(ξ', η')`. Then:
* a divisor defined over `k` takes the same value at both (`ratK_conj`, the definition of `RatK`);
* `ordK` of an element over `k` is the same at both (`ordK_conj`, from E-S3 `ordK_map`);
* conjugacy is an equivalence (`conjK_symm`, `conjK_trans`: the embedding's field range is
  `k(ξ', η')`), so the points split into classes (`conjSetoid`);
* for algebraic `(ξ, η)` over a perfect `k`, there are at least `[k(ξ, η) : k]` conjugates
  (`card_conj_ge`: the embeddings are `finSepDegree = finrank` many, and are determined by the
  point).
* a divisor defined over `k` vanishes at a point with `ξ` transcendental (`ratK_transc`): the
  embeddings `ξ ↦ ξ^m` (`m ≥ 1`) of `k(ξ)` extend to `k(ξ, η)`, giving infinitely many conjugates.
-/

namespace Risch.G5

open Polynomial IntermediateField

section Conj

variable {K : Type*} [Field K] (k : Type*) [Field k] [Algebra k K]

lemma mem_adj_left (ξ η : K) : ξ ∈ adjoin k ({ξ, η} : Set K) := subset_adjoin k _ (by simp)
lemma mem_adj_right (ξ η : K) : η ∈ adjoin k ({ξ, η} : Set K) := subset_adjoin k _ (by simp)

/-- Proof-internal: `(ξ', η')` is a `k`-conjugate of `(ξ, η)`. -/
def ConjK (ξ η ξ' η' : K) : Prop :=
  ∃ σ : adjoin k ({ξ, η} : Set K) →ₐ[k] K,
    σ ⟨ξ, mem_adj_left k ξ η⟩ = ξ' ∧ σ ⟨η, mem_adj_right k ξ η⟩ = η'

variable {k}

lemma conjK_refl (ξ η : K) : ConjK k ξ η ξ η := ⟨(adjoin k ({ξ, η} : Set K)).val, rfl, rfl⟩

/-- The field range of an embedding of `k(ξ, η)` is `k(σξ, ση)`. -/
lemma fieldRange_conj {ξ η : K} (σ : adjoin k ({ξ, η} : Set K) →ₐ[k] K) :
    σ.fieldRange = adjoin k ({σ ⟨ξ, mem_adj_left k ξ η⟩, σ ⟨η, mem_adj_right k ξ η⟩} : Set K) := by
  apply le_antisymm
  · -- the elements of `k(ξ, η)` mapped into `k(σξ, ση)`
    have hT : adjoin k ({ξ, η} : Set K) ≤
        ((adjoin k ({σ ⟨ξ, mem_adj_left k ξ η⟩, σ ⟨η, mem_adj_right k ξ η⟩} : Set K)).comap σ).map
          (adjoin k ({ξ, η} : Set K)).val := by
      rw [adjoin_le_iff]
      rintro x (rfl | rfl)
      · exact ⟨⟨_, mem_adj_left k _ η⟩, subset_adjoin k _ (by simp), rfl⟩
      · exact ⟨⟨_, mem_adj_right k ξ _⟩, subset_adjoin k _ (by simp), rfl⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hT x.2
    have : y = x := Subtype.ext hyx
    subst this
    exact hy
  · rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

lemma conjK_symm {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η') : ConjK k ξ' η' ξ η := by
  obtain ⟨σ, h1, h2⟩ := h
  have hR := fieldRange_conj σ
  rw [h1, h2] at hR
  let e : adjoin k ({ξ, η} : Set K) ≃ₐ[k] σ.fieldRange := AlgEquiv.ofInjectiveField σ
  let τ : adjoin k ({ξ', η'} : Set K) →ₐ[k] K :=
    (adjoin k ({ξ, η} : Set K)).val.comp (e.symm.toAlgHom.comp (equivOfEq hR.symm).toAlgHom)
  refine ⟨τ, ?_, ?_⟩
  · have : (equivOfEq hR.symm) ⟨ξ', mem_adj_left k ξ' η'⟩ = e ⟨ξ, mem_adj_left k ξ η⟩ :=
      Subtype.ext h1.symm
    change ((e.symm ((equivOfEq hR.symm) ⟨ξ', mem_adj_left k ξ' η'⟩) : adjoin k ({ξ, η} : Set K)) : K) = ξ
    rw [this, AlgEquiv.symm_apply_apply]
  · have : (equivOfEq hR.symm) ⟨η', mem_adj_right k ξ' η'⟩ = e ⟨η, mem_adj_right k ξ η⟩ :=
      Subtype.ext h2.symm
    change ((e.symm ((equivOfEq hR.symm) ⟨η', mem_adj_right k ξ' η'⟩) : adjoin k ({ξ, η} : Set K)) : K) = η
    rw [this, AlgEquiv.symm_apply_apply]

lemma conjK_trans {ξ η ξ' η' ξ'' η'' : K} (h : ConjK k ξ η ξ' η') (h' : ConjK k ξ' η' ξ'' η'') :
    ConjK k ξ η ξ'' η'' := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h1', h2'⟩ := h'
  have hR := fieldRange_conj σ
  rw [h1, h2] at hR
  let e : adjoin k ({ξ, η} : Set K) ≃ₐ[k] σ.fieldRange := AlgEquiv.ofInjectiveField σ
  let ρ : adjoin k ({ξ, η} : Set K) →ₐ[k] K :=
    τ.comp ((equivOfEq hR).toAlgHom.comp e.toAlgHom)
  refine ⟨ρ, ?_, ?_⟩
  · have : (equivOfEq hR) (e ⟨ξ, mem_adj_left k ξ η⟩) = ⟨ξ', mem_adj_left k ξ' η'⟩ :=
      Subtype.ext h1
    change τ ((equivOfEq hR) (e ⟨ξ, mem_adj_left k ξ η⟩)) = ξ''
    rw [this, h1']
  · have : (equivOfEq hR) (e ⟨η, mem_adj_right k ξ η⟩) = ⟨η', mem_adj_right k ξ' η'⟩ :=
      Subtype.ext h2
    change τ ((equivOfEq hR) (e ⟨η, mem_adj_right k ξ η⟩)) = η''
    rw [this, h2']

variable (k) in
/-- Proof-internal: conjugacy of points (`∞` alone in its class). -/
def ConjPt : PtK K → PtK K → Prop
  | some (ξ, η), some (ξ', η') => ConjK k ξ η ξ' η'
  | none, none => True
  | _, _ => False

variable (k) in
/-- Proof-internal: the classes of conjugate points. -/
def conjSetoid : Setoid (PtK K) where
  r := ConjPt k
  iseqv := by
    refine ⟨fun P => ?_, fun {P Q} h => ?_, fun {P Q R} h h' => ?_⟩
    · rcases P with _ | ⟨ξ, η⟩
      · trivial
      · exact conjK_refl ξ η
    · rcases P with _ | ⟨ξ, η⟩ <;> rcases Q with _ | ⟨ξ', η'⟩
      · trivial
      · exact h.elim
      · exact h.elim
      · exact conjK_symm h
    · rcases P with _ | ⟨ξ, η⟩ <;> rcases Q with _ | ⟨ξ', η'⟩ <;> rcases R with _ | ⟨ξ'', η''⟩ <;>
        first | trivial | exact conjK_trans h h'

/-- A divisor defined over `k` is constant on classes. -/
lemma ratK_conj {D : PtK K →₀ ℤ} (hD : RatK k D) {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η') :
    D (some (ξ', η')) = D (some (ξ, η)) := by
  obtain ⟨σ, h1, h2⟩ := h
  have := hD ξ η σ
  rw [h1, h2] at this
  exact this

/-- `k`-algebra homs commute with evaluating polynomials over `k`. -/
lemma algHom_eval_map {A B : Type*} [Field A] [Field B] [Algebra k A] [Algebra k B] (σ : A →ₐ[k] B)
    (F : k[X]) (x : A) : σ ((F.map (algebraMap k A)).eval x) = (F.map (algebraMap k B)).eval (σ x) := by
  rw [eval_map, eval_map]
  have := Polynomial.hom_eval₂ F (algebraMap k A) (σ : A →+* B) x
  rw [σ.comp_algebraMap] at this
  exact this

/-- `ordK` of an element over `k` is constant on classes. -/
lemma ordK_conj (n : ℕ) (hn : (n : K) ≠ 0) (F : k[X]) (b : Fin n → k[X]) {ξ η ξ' η' : K}
    (h : ConjK k ξ η ξ' η') :
    ordK n (F.map (algebraMap k K)) (fun j => (b j).map (algebraMap k K)) (some (ξ', η')) =
      ordK n (F.map (algebraMap k K)) (fun j => (b j).map (algebraMap k K)) (some (ξ, η)) := by
  obtain ⟨σ, h1, h2⟩ := h
  have hnA : (n : adjoin k ({ξ, η} : Set K)) ≠ 0 := fun h0 => hn (by
    have := congrArg (algebraMap (adjoin k ({ξ, η} : Set K)) K) h0
    rwa [map_natCast, map_zero] at this)
  have e1 := ordK_map (σ : adjoin k ({ξ, η} : Set K) →+* K) n hnA
    (F.map (algebraMap k (adjoin k ({ξ, η} : Set K))))
    (fun j => (b j).map (algebraMap k (adjoin k ({ξ, η} : Set K))))
    (some (⟨ξ, mem_adj_left k ξ η⟩, ⟨η, mem_adj_right k ξ η⟩))
  have e2 := ordK_map (algebraMap (adjoin k ({ξ, η} : Set K)) K) n hnA
    (F.map (algebraMap k (adjoin k ({ξ, η} : Set K))))
    (fun j => (b j).map (algebraMap k (adjoin k ({ξ, η} : Set K))))
    (some (⟨ξ, mem_adj_left k ξ η⟩, ⟨η, mem_adj_right k ξ η⟩))
  have hσ : (σ : adjoin k ({ξ, η} : Set K) →+* K).comp (algebraMap k (adjoin k ({ξ, η} : Set K))) =
      algebraMap k K := σ.comp_algebraMap
  have hι : (algebraMap (adjoin k ({ξ, η} : Set K)) K).comp (algebraMap k (adjoin k ({ξ, η} : Set K))) =
      algebraMap k K := (IsScalarTower.algebraMap_eq k _ K).symm
  simp only [Polynomial.map_map, hσ, hι, Option.map_some, Prod.map] at e1 e2
  have h1' : (σ : adjoin k ({ξ, η} : Set K) →+* K) ⟨ξ, mem_adj_left k ξ η⟩ = ξ' := h1
  have h2' : (σ : adjoin k ({ξ, η} : Set K) →+* K) ⟨η, mem_adj_right k ξ η⟩ = η' := h2
  rw [h1', h2'] at e1
  exact e1.trans e2.symm

/-- Conjugates of a point on the curve are on the curve. -/
lemma onCurve_conj (n : ℕ) (F : k[X]) {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η')
    (hP : η ^ n = (F.map (algebraMap k K)).eval ξ) : η' ^ n = (F.map (algebraMap k K)).eval ξ' := by
  obtain ⟨σ, h1, h2⟩ := h
  have hA : (⟨η, mem_adj_right k ξ η⟩ : adjoin k ({ξ, η} : Set K)) ^ n =
      (F.map (algebraMap k (adjoin k ({ξ, η} : Set K)))).eval ⟨ξ, mem_adj_left k ξ η⟩ := by
    apply (algebraMap (adjoin k ({ξ, η} : Set K)) K).injective
    rw [map_pow]
    have := algHom_eval_map (IsScalarTower.toAlgHom k (adjoin k ({ξ, η} : Set K)) K) F
      ⟨ξ, mem_adj_left k ξ η⟩
    exact hP.trans this.symm
  have := congrArg σ hA
  rw [map_pow, h2, algHom_eval_map σ F, h1] at this
  exact this

end Conj

section Count

variable {K : Type*} [Field K] [IsAlgClosed K] {k : Type*} [Field k] [PerfectField k] [Algebra k K]

open Classical in
/-- **At least `[k(ξ, η) : k]` conjugates** of an algebraic point. -/
lemma card_conj_ge (ξ η : K) (hξ : IsIntegral k ξ) (hη : IsIntegral k η) (S : Finset (PtK K))
    (hS : ∀ ξ' η', ConjK k ξ η ξ' η' → some (ξ', η') ∈ S) :
    Module.finrank k (adjoin k ({ξ, η} : Set K)) ≤ (S.filter fun Q => ConjPt k (some (ξ, η)) Q).card := by
  classical
  set A := adjoin k ({ξ, η} : Set K)
  have : FiniteDimensional k A := finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    · exact hξ
    · exact hη)
  have : Algebra.IsAlgebraic k A := Algebra.IsAlgebraic.of_finite k A
  let _ : Fintype (A →ₐ[k] K) := Fintype.ofFinite _
  have hcard : Module.finrank k A = Fintype.card (A →ₐ[k] K) := by
    rw [← Field.finSepDegree_eq_finrank_of_isSeparable, Field.finSepDegree_eq_of_isAlgClosed k A K,
      Nat.card_eq_fintype_card]
  rw [hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun σ : A →ₐ[k] K => (some (σ ⟨ξ, mem_adj_left k ξ η⟩, σ ⟨η, mem_adj_right k ξ η⟩) : PtK K))
    (fun σ _ => ?_)
    (fun σ₁ _ σ₂ _ he => ?_)
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hS _ _ ⟨σ, rfl, rfl⟩, ⟨σ, rfl, rfl⟩⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    refine algHom_ext_of_eq_adjoin k (S := A) (s := {ξ, η}) rfl fun x hx => ?_
    rcases hx with rfl | rfl
    · exact he.1
    · exact he.2

end Count

section Transc

variable {K : Type*} [Field K] [IsAlgClosed K] {k : Type*} [Field k] [Algebra k K]

/-- For transcendental `ξ` and `m ≥ 1`, an embedding of `k(ξ, η)` with `ξ ↦ ξ^m` (`η` algebraic
over `k(ξ)`). -/
lemma exists_conj_pow (ξ η : K) (hξ : Transcendental k ξ) (hη : IsIntegral (k⟮ξ⟯) η) (m : ℕ)
    (hm : 0 < m) : ∃ η' : K, ConjK k ξ η (ξ ^ m) η' := by
  have hξm : Transcendental k (ξ ^ m) := hξ.pow hm
  -- `k(ξ) ≃ k(ξ^m)`, `ξ ↦ ξ^m`
  let e : k⟮ξ⟯ ≃ₐ[k] k⟮ξ ^ m⟯ :=
    (RatFunc.algEquivOfTranscendental ξ hξ).symm.trans (RatFunc.algEquivOfTranscendental (ξ ^ m) hξm)
  let f : k⟮ξ⟯ →ₐ[k] K := (k⟮ξ ^ m⟯).val.comp e.toAlgHom
  have hf : f (AdjoinSimple.gen k ξ) = ξ ^ m := by
    change ((RatFunc.algEquivOfTranscendental (ξ ^ m) hξm
      ((RatFunc.algEquivOfTranscendental ξ hξ).symm (AdjoinSimple.gen k ξ)) : k⟮ξ ^ m⟯) : K) = ξ ^ m
    rw [RatFunc.algEquivOfTranscendental_symm_gen]
    exact RatFunc.algEquivOfTranscendental_X (ξ ^ m) hξm
  obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits' (S := ({η} : Set K)) f fun s hs => by
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨hη, IsAlgClosed.splits _⟩
  have hle : adjoin k ({ξ, η} : Set K) ≤ (adjoin (k⟮ξ⟯) ({η} : Set K)).restrictScalars k := by
    rw [adjoin_simple_adjoin_simple]
  let σ : adjoin k ({ξ, η} : Set K) →ₐ[k] K := φ.comp (inclusion hle)
  refine ⟨σ ⟨η, mem_adj_right k ξ η⟩, σ, ?_, rfl⟩
  have e1 : σ ⟨ξ, mem_adj_left k ξ η⟩ = (φ.domRestrict (k⟮ξ⟯)) (AdjoinSimple.gen k ξ) := rfl
  rw [e1, hφ, hf]

/-- **A divisor defined over `k` vanishes at points with `ξ` transcendental.** -/
lemma ratK_transc {D : PtK K →₀ ℤ} (hD : RatK k D) (n : ℕ) (hn : 0 < n) (F : k[X]) (ξ η : K)
    (hP : η ^ n = (F.map (algebraMap k K)).eval ξ) (hξ : Transcendental k ξ) :
    D (some (ξ, η)) = 0 := by
  by_contra h0
  -- `η` is algebraic over `k(ξ)`
  have hη : IsIntegral (k⟮ξ⟯) η := by
    have hc : (F.map (algebraMap k K)).eval ξ ∈ k⟮ξ⟯ := by
      rw [eval_map, ← aeval_def]
      exact IntermediateField.algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton k ξ)
    refine IsIntegral.of_pow hn ?_
    rw [hP]
    exact isIntegral_algebraMap (x := (⟨_, hc⟩ : k⟮ξ⟯))
  choose η' hη' using fun m : ℕ => exists_conj_pow ξ η hξ hη (m + 1) (Nat.succ_pos m)
  have hmem : ∀ m : ℕ, some (ξ ^ (m + 1), η' m) ∈ (D.support : Set (PtK K)) := fun m => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ratK_conj hD (hη' m)]
    exact h0
  have hinj : Function.Injective fun m : ℕ => (some (ξ ^ (m + 1), η' m) : PtK K) := by
    intro a b hab
    simp only [Option.some.injEq, Prod.mk.injEq] at hab
    by_contra hne
    apply hξ
    refine ⟨X ^ (a + 1) - X ^ (b + 1), fun hz => hne ?_, by simp [hab.1]⟩
    have := congrArg (natDegree) (sub_eq_zero.1 hz)
    simp only [natDegree_X_pow] at this
    omega
  exact Set.infinite_of_injective_forall_mem hinj hmem D.support.finite_toSet

end Transc

end Risch.G5

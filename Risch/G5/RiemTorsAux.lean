import Risch.G5.RiemCore
import Risch.G5.RiemProd
import Risch.G5.RiemFrob

/-!
# G5c milestone 3 (C3c, auxiliaries): Frobenius over `F_p`, the degree of a divisor of a function

Over an algebraically closed `K` that is an `F_p`-algebra:
* `frobPt_iterate`: `Frobⁱ(ξ, η) = (ξ^{pⁱ}, η^{pⁱ})`;
* `ordK_frob`: `ordK` of an element over `F_p` is Frobenius-invariant (E-S3 with `σ = Frob`);
* `ratK_of_frob`: a Frobenius-stable divisor with algebraic support is defined over `F_p`
  (`RatK (ZMod p)`): every `F_p`-embedding of a finite field `F_p(ξ, η) ⊆ K` maps it onto itself
  (its elements are the roots of `X^q − X`), so is a power of Frobenius
  (`FiniteField.exists_forall_apply_eq_pow`);
* `ordK_affine_zero`, `sum_ordK_fibres`: for `N(b) ≠ 0`, the orders of `b` vanish off the fibres
  over the roots of `N(b)`, and add up there to `deg N(b) = −ord_∞ b` (`deg div b = 0`).
-/

namespace Risch.G5

open Polynomial IntermediateField

section Iter

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p]

lemma frobPt_iterate (i : ℕ) (ξ η : K) :
    (frobPt p)^[i] (some (ξ, η)) = some (ξ ^ p ^ i, η ^ p ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [frobPt, frobenius_def, ← pow_mul, ← pow_succ]

lemma frobPt_iterate_none (i : ℕ) : (frobPt (K := K) p)^[i] none = none := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma iterate_frob_stable {α : Type*} (D : PtK K → α) (hD : ∀ P, D (frobPt p P) = D P) (i : ℕ)
    (P : PtK K) : D ((frobPt p)^[i] P) = D P := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', hD, ih]

end Iter

section Frob

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p]

lemma frobenius_algebraMap (c : ZMod p) : frobenius K p (algebraMap (ZMod p) K c) = algebraMap (ZMod p) K c := by
  rw [frobenius_def, ← map_pow, ZMod.pow_card]

lemma map_frobenius_zmod (P : (ZMod p)[X]) :
    (P.map (algebraMap (ZMod p) K)).map (frobenius K p) = P.map (algebraMap (ZMod p) K) := by
  rw [Polynomial.map_map]
  congr 1
  ext c
  exact frobenius_algebraMap p c

/-- **`ordK` of an element over `F_p` is Frobenius-invariant.** -/
lemma ordK_frob (n : ℕ) (hn : (n : K) ≠ 0) (F : (ZMod p)[X]) (b : Fin n → (ZMod p)[X]) (P : PtK K) :
    ordK n (F.map (algebraMap (ZMod p) K)) (fun j => (b j).map (algebraMap (ZMod p) K)) (frobPt p P) =
      ordK n (F.map (algebraMap (ZMod p) K)) (fun j => (b j).map (algebraMap (ZMod p) K)) P := by
  have h := ordK_map (frobenius K p) n hn (F.map (algebraMap (ZMod p) K))
    (fun j => (b j).map (algebraMap (ZMod p) K)) P
  simp only [map_frobenius_zmod] at h
  rw [← h]
  congr 1
  rcases P with _ | ⟨ξ, η⟩ <;> rfl

variable [IsAlgClosed K]

omit [ExpChar K p] [IsAlgClosed K] in
/-- An `F_p`-embedding of a finite field `F_p(ξ, η) ⊆ K` is a power of Frobenius on it. -/
lemma exists_pow_of_algHom (ξ η : K) (hξ : IsIntegral (ZMod p) ξ) (hη : IsIntegral (ZMod p) η)
    (σ : adjoin (ZMod p) ({ξ, η} : Set K) →ₐ[ZMod p] K) :
    ∃ i : ℕ, ∀ x : adjoin (ZMod p) ({ξ, η} : Set K), σ x = (x : K) ^ p ^ i := by
  classical
  let A := adjoin (ZMod p) ({ξ, η} : Set K)
  have : FiniteDimensional (ZMod p) A := finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    · exact hξ
    · exact hη)
  have : Finite A := Module.finite_of_finite (ZMod p)
  let _ : Fintype A := Fintype.ofFinite A
  set q := Fintype.card A
  have hq1 : 1 < q := Fintype.one_lt_card
  -- the elements of `A` are all the roots of `X^q − X` in `K`
  set R := ((X ^ q - X : K[X])).roots.toFinset
  have hR0 : (X ^ q - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq1
  have hAR : ∀ x : A, (x : K) ∈ R := fun x => by
    rw [Multiset.mem_toFinset, mem_roots hR0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    have := FiniteField.pow_card x
    exact congrArg Subtype.val this
  have hcardR : R.card ≤ q := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq1]
  have himg : (Finset.univ.image fun x : A => (x : K)) = R := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy; exact hAR x
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]; exact hcardR
  have hmem : ∀ x : A, σ x ∈ A := by
    intro x
    have hy : σ x ∈ R := by
      rw [Multiset.mem_toFinset, mem_roots hR0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero,
        ← map_pow, FiniteField.pow_card]
    rw [← himg] at hy
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hy
    rw [← hy]; exact y.2
  let σ' : A →ₐ[ZMod p] A := σ.codRestrict A.toSubalgebra hmem
  have hinj : Function.Injective σ' := fun x y h => σ.injective (congrArg Subtype.val h)
  let g : A ≃ₐ[ZMod p] A := AlgEquiv.ofBijective σ' (Finite.injective_iff_bijective.1 hinj)
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p A g
  refine ⟨i, fun x => ?_⟩
  have h1 := congrArg Subtype.val (hi x)
  rw [Nat.card_zmod] at h1
  calc σ x = ((g x : A) : K) := rfl
    _ = ((x ^ p ^ i : A) : K) := h1
    _ = (x : K) ^ p ^ i := by simp

omit [IsAlgClosed K] in
/-- **A Frobenius-stable divisor with algebraic support is defined over `F_p`.** -/
lemma ratK_of_frob (D : PtK K →₀ ℤ) (hD : ∀ P, D (frobPt p P) = D P)
    (halg : ∀ ξ η, D (some (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η) :
    RatK (ZMod p) D := by
  intro ξ η σ
  by_cases hint : IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η
  · obtain ⟨i, hi⟩ := exists_pow_of_algHom p ξ η hint.1 hint.2 σ
    rw [hi, hi]
    rw [← frobPt_iterate]
    exact iterate_frob_stable p D hD i _
  · -- neither point is in the support
    have h0 : D (some (ξ, η)) = 0 := by
      by_contra h; exact hint (halg ξ η h)
    rw [h0]
    by_contra h
    obtain ⟨h1, h2⟩ := halg _ _ h
    apply hint
    have hv : Function.Injective (σ : adjoin (ZMod p) ({ξ, η} : Set K) →ₐ[ZMod p] K) := σ.injective
    have hval : Function.Injective ((adjoin (ZMod p) ({ξ, η} : Set K)).val) := Subtype.val_injective
    refine ⟨?_, ?_⟩
    · have e1 := (isIntegral_algHom_iff σ hv).1 h1
      exact (isIntegral_algHom_iff _ hval).2 e1
    · have e2 := (isIntegral_algHom_iff σ hv).1 h2
      exact (isIntegral_algHom_iff _ hval).2 e2

end Frob

section DegDiv

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- Proof-internal: the affine points over the roots of `N`. -/
noncomputable def fibOver (n : ℕ) (F N : K[X]) : Finset (PtK K) :=
  N.roots.toFinset.biUnion fun ξ => (nthRoots n (F.eval ξ)).toFinset.image fun η => (some (ξ, η) : PtK K)

omit [IsAlgClosed K] in
lemma mem_fibOver (n : ℕ) (hn : 0 < n) (F N : K[X]) (hN : N ≠ 0) (P : PtK K) :
    P ∈ fibOver n F N ↔ ∃ ξ η, P = some (ξ, η) ∧ η ^ n = F.eval ξ ∧ N.eval ξ = 0 := by
  simp only [fibOver, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image, mem_roots hN,
    IsRoot.def, mem_nthRoots hn]
  constructor
  · rintro ⟨ξ, hξ, η, hη, rfl⟩; exact ⟨ξ, η, rfl, hη, hξ⟩
  · rintro ⟨ξ, η, rfl, hη, hξ⟩; exact ⟨ξ, hξ, η, hη, rfl⟩

/-- **The orders over the roots of the norm add up to its degree** (`deg div b = 0` with `∞`). -/
lemma sum_ordK_fibOver (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X])
    (hN : nrmK n F b ≠ 0) :
    ∑ P ∈ fibOver n F (nrmK n F b), ordK n F b P = (((nrmK n F b).natDegree : ℤ) : WithTop ℤ) := by
  rw [fibOver, Finset.sum_biUnion]
  · have : ∀ ξ ∈ (nrmK n F b).roots.toFinset,
        ∑ P ∈ (nthRoots n (F.eval ξ)).toFinset.image (fun η => (some (ξ, η) : PtK K)), ordK n F b P =
          (((nrmK n F b).rootMultiplicity ξ : ℤ) : WithTop ℤ) := by
      intro ξ _
      rw [Finset.sum_image fun η₁ _ η₂ _ h => by simpa using h]
      exact sum_fibre n hn F b hN ξ
    rw [Finset.sum_congr rfl this, ← WithTop.coe_sum, ← Nat.cast_sum]
    congr 2
    rw [show (∑ ξ ∈ (nrmK n F b).roots.toFinset, (nrmK n F b).rootMultiplicity ξ) =
        ∑ ξ ∈ (nrmK n F b).roots.toFinset, (nrmK n F b).roots.count ξ from
        Finset.sum_congr rfl fun ξ _ => (count_roots _).symm,
      Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]
  · intro ξ₁ _ ξ₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P h₁ h₂
    obtain ⟨η₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨η₂, -, h⟩ := Finset.mem_image.1 h₂
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hne h.1.symm

end DegDiv

section Periodic

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [ExpChar K p] [DecidableEq K]

/-- The points fixed by `Frob^m` (`m ≥ 1`) are finitely many. -/
lemma finite_fixed (m : ℕ) (hm : 0 < m) : {P : PtK K | (frobPt p)^[m] P = P}.Finite := by
  set R := ((X ^ p ^ m - X : K[X])).roots.toFinset
  have hq : 1 < p ^ m := Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt
  have hR0 : (X ^ p ^ m - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  refine (Finset.finite_toSet (insert none ((R ×ˢ R).image some))).subset fun P hP => ?_
  rcases P with _ | ⟨ξ, η⟩
  · exact Finset.mem_insert_self _ _
  · simp only [Set.mem_setOf_eq, frobPt_iterate, Option.some.injEq, Prod.mk.injEq] at hP
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(ξ, η), ?_, rfl⟩)
    simp only [Finset.mem_product, R, Multiset.mem_toFinset, mem_roots hR0, IsRoot.def, eval_sub,
      eval_pow, eval_X, sub_eq_zero]
    exact hP

omit [Fact p.Prime] in
/-- **The orbit bound.** If `E ≥ 0` is Frobenius-invariant and sums to at most `g` over a finite
set containing its support, every point with `E ≥ 1` is fixed by `Frob^{g!}`. -/
lemma fixed_of_bound (E : PtK K → ℤ) (hE0 : ∀ P, 0 ≤ E P) (hEf : ∀ P, E (frobPt p P) = E P)
    (T : Finset (PtK K)) (hT : ∀ P, E P ≠ 0 → P ∈ T) (g : ℕ) (hsum : ∑ P ∈ T, E P ≤ g)
    (P : PtK K) (hP : 1 ≤ E P) : (frobPt p)^[g.factorial] P = P := by
  by_contra hne
  -- the points `Frobⁱ P`, `i ≤ g`, are distinct
  have key : ∀ a b, a < b → b ≤ g → (frobPt p)^[a] P = (frobPt p)^[b] P → False := by
    intro a b hlt hb hab
    have hper : Function.IsPeriodicPt (frobPt p) (b - a) P := by
      have h1 : (frobPt p)^[a] ((frobPt p)^[b - a] P) = (frobPt p)^[a] P := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hab.symm
      exact (frobPt_injective p).iterate a h1
    have hdvd : (b - a) ∣ g.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨c, hc⟩ := hdvd
    exact hne (by rw [hc]; exact hper.mul_const c)
  have hinj : Set.InjOn (fun i => (frobPt p)^[i] P) ↑(Finset.range (g + 1)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    by_contra hab'
    rcases lt_or_gt_of_ne hab' with hlt | hlt
    · exact key a b hlt (by omega) hab
    · exact key b a hlt (by omega) hab.symm
  have hsub : (Finset.range (g + 1)).image (fun i => (frobPt p)^[i] P) ⊆ T := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    apply hT
    rw [iterate_frob_stable p E hEf i P]
    omega
  have h1 : ∑ Q ∈ (Finset.range (g + 1)).image (fun i => (frobPt p)^[i] P), E Q ≤ ∑ Q ∈ T, E Q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun Q _ _ => hE0 Q
  rw [Finset.sum_image hinj] at h1
  have h2 : ∑ i ∈ Finset.range (g + 1), E ((frobPt p)^[i] P) = (g + 1) * E P := by
    rw [Finset.sum_congr rfl fun i _ => iterate_frob_stable p E hEf i P, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  rw [h2] at h1
  nlinarith

end Periodic

end Risch.G5

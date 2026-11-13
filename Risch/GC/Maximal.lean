import Risch.GC.OrderGlue

/-!
# General curves: maximality (ADR 0025 S3, S4; stage G1b)

`checkMaxAt` (G1-E4) read in the function field `FF C`:
* the basis elements `bⱼ = yval(numⱼ) / denⱼ`, their products (`m`), and `1` (`one`);
* `b` is a `ℚ(x)`-basis of `FF C` (`det N ≠ 0`), and its `ℚ[x]`-span is a subalgebra `O`;
* traces and the discriminant (`T` from `m`), the trace radical in coordinates;
* the Smith witnesses, (c4) and (c5) give the hypotheses of `Maximal.mem_of_local`.
Then S3 (`mem_span_of_checkMaxAt`) and S4 (`span_eq_integralClosure`).
-/

open Polynomial CompPoly

namespace Risch.GC

section Field

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma toPolyK_ne_zero : C.toPolyK ≠ 0 := (Fact.out : Irreducible C.toPolyK).ne_zero

noncomputable instance instFiniteDimensionalFF : FiniteDimensional (RatFunc ℚ) (FF C) :=
  (AdjoinRoot.powerBasis (toPolyK_ne_zero C)).finite

end Field

/-! ## Products as lists -/

lemma foldl_mul_eq {α M : Type*} [CommMonoid M] (f : α → M) (l : List α) (a : M) :
    l.foldl (fun x k => x * f k) a = a * (l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

lemma toPoly_denExcept (B : OrderBasis) (n j : ℕ) :
    CPolynomial.toPoly (denExcept B n j) =
      (((List.range n).filter (· ≠ j)).map fun k => CPolynomial.toPoly (lget B.den k)).prod := by
  rw [denExcept, foldl_mul_eq (fun k => lget B.den k), one_mul]
  exact (map_list_prod (CPolynomial.ringEquiv (R := ℚ)) _).trans (by rw [List.map_map]; rfl)

lemma filter_range_eq_singleton (n k : ℕ) (hk : k < n) :
    (List.range n).filter (fun x => decide ¬(x ≠ k)) = [k] := by
  have : (List.range n).filter (fun x => decide ¬(x ≠ k)) = (List.range n).filter (· = k) := by
    congr 1; funext x; simp
  rw [this, List.filter_eq, List.count_eq_one_of_mem (List.nodup_range) (List.mem_range.2 hk)]
  rfl

lemma toPoly_denAll (B : OrderBasis) (n : ℕ) :
    CPolynomial.toPoly (denExcept B n n) =
      ((List.range n).map fun k => CPolynomial.toPoly (lget B.den k)).prod := by
  rw [toPoly_denExcept, List.filter_eq_self.2 (fun k hk => by simp at hk ⊢; omega)]

lemma toPoly_denExcept_mul (B : OrderBasis) (n k : ℕ) (hk : k < n) :
    CPolynomial.toPoly (denExcept B n k) * CPolynomial.toPoly (lget B.den k) =
      CPolynomial.toPoly (denExcept B n n) := by
  rw [toPoly_denExcept, toPoly_denAll]
  conv_rhs => rw [← List.prod_map_filter_mul_prod_map_filter_not (· ≠ k), filter_range_eq_singleton n k hk]
  simp

section Elements

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma algebraMap_injective : Function.Injective ιA := by
  rw [IsScalarTower.algebraMap_eq (Polynomial ℚ) (RatFunc ℚ) (FF C)]
  exact (algebraMap (RatFunc ℚ) (FF C)).injective.comp (IsFractionRing.injective _ _)

/-- `bⱼ = yval(numⱼ) / denⱼ`. -/
noncomputable def bE (j : ℕ) : FF C :=
  yval C (B.num.getD j []) * (ιA (CPolynomial.toPoly (lget B.den j)))⁻¹

lemma yval_eq_sum (u : List PQ) (N : ℕ) (hu : u.length ≤ N) :
    yval C u = ∑ i ∈ Finset.range N, ιA (CPolynomial.toPoly (lget u i)) * yF C ^ i := by
  rw [yval, toPolyY, Polynomial.eval₂_finset_sum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  refine Finset.sum_subset (Finset.range_mono hu) fun i _ hi => ?_
  rw [lget_eq_zero (by simpa using hi), CPolynomial.toPoly_zero, map_zero, zero_mul]

lemma elem_eq (j : Fin C.n) (hlen : (B.num.getD j []).length ≤ C.n) :
    B.elem C j = bE C B j := by
  rw [OrderBasis.elem, bE, yval_eq_sum C _ C.n hlen]
  simp only [← IsScalarTower.algebraMap_apply]

lemma yval_foldl_ladd (g : ℕ → List PQ) (n : ℕ) :
    yval C ((List.range n).foldl (fun acc k => ladd acc (g k)) []) =
      ∑ k ∈ Finset.range n, yval C (g k) := by
  induction n with
  | zero => simp [yval, toPolyY]
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, yval_ladd,
      ih, Finset.sum_range_succ]

variable {C B}

/-- The facts the order checks give in the function field. -/
structure OrderFacts (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (c : MaxCert) :
    Prop where
  valid : C.low.length = C.n ∧ 2 ≤ C.n
  len : ∀ j < C.n, (B.num.getD j []).length ≤ C.n
  den_ne : ∀ j < C.n, lget B.den j ≠ 0
  mul : ∀ i < C.n, ∀ j < C.n,
    bE C B i * bE C B j = ∑ k ∈ Finset.range C.n,
      algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (m3 c i j k)) * bE C B k
  one : 1 = ∑ j ∈ Finset.range C.n,
      algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (lget c.one j)) * bE C B j

end Elements

section Facts

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma checkMaxAt_order (h : checkMaxAt C B c = true) : OrderFacts C B c := by
  simp only [checkMaxAt, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hlow⟩, -⟩, -⟩, hden⟩, -⟩, hone⟩, hclos⟩, -⟩, -⟩ := h
  have hv : C.low.length = C.n := hlow
  have hD : ∀ k < C.n, ιA (CPolynomial.toPoly (lget B.den k)) ≠ 0 := fun k hk h0 =>
    (hden k hk).1 (CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_zero]; exact (algebraMap_injective C) (by rw [h0, map_zero])))
  set Dall := ιA (CPolynomial.toPoly (denExcept B C.n C.n)) with hDall
  have hE : ∀ k < C.n, ιA (CPolynomial.toPoly (denExcept B C.n k)) =
      Dall * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹ := fun k hk => by
    rw [hDall, ← toPoly_denExcept_mul B C.n k hk, map_mul, mul_assoc, mul_inv_cancel₀ (hD k hk),
      mul_one]
  have hDall0 : Dall ≠ 0 := by
    rw [hDall, toPoly_denAll, map_list_prod, List.map_map]
    exact List.prod_ne_zero (by
      simp only [List.mem_map, List.mem_range, Function.comp_apply, not_exists, not_and]
      exact fun k hk h0 => hD k hk h0)
  refine ⟨⟨hv, hn2⟩, fun j hj => (hden j hj).2, fun j hj => (hden j hj).1, ?_, ?_⟩
  · intro i hi j hj
    have e := yval_eq_of_leqN C (hclos i hi j hj)
    rw [yval_lscale, yval_yreduce C hv, yval_lmul, yval_lscale, yval_foldl_ladd] at e
    simp only [yval_lscale, CPolynomial.toPoly_mul, map_mul] at e
    rw [Finset.sum_congr rfl fun k hk => by rw [hE k (Finset.mem_range.1 hk)], ← hDall] at e
    simp only [bE]
    set S := ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (m3 c i j k)) *
      (Dall * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹) * yval C (B.num.getD k []) with hS
    have hsum : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (m3 c i j k)) *
        (yval C (B.num.getD k []) * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹) = Dall⁻¹ * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc _ = ιA (CPolynomial.toPoly (m3 c i j k)) * yval C (B.num.getD k []) *
            (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹ * (Dall⁻¹ * Dall) := by
            rw [inv_mul_cancel₀ hDall0]; ring
        _ = _ := by ring
    have hi' := hD i hi
    have hj' := hD j hj
    rw [hsum]
    have hS' : S = (ιA (CPolynomial.toPoly (lget B.den i)) * ιA (CPolynomial.toPoly (lget B.den j)))⁻¹ *
        (Dall * (yval C (B.num.getD i []) * yval C (B.num.getD j []))) := by
      rw [e, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hi' hj'), one_mul]
    rw [hS']
    field_simp
  · have e := yval_eq_of_leqN C hone
    rw [yval_foldl_ladd] at e
    simp only [yval_lscale, CPolynomial.toPoly_mul, map_mul] at e
    have h1 : yval C [denExcept B C.n C.n] = Dall := by
      simp [yval, toPolyY, lget, hDall]
    rw [h1, Finset.sum_congr rfl fun k hk => by rw [hE k (Finset.mem_range.1 hk)]] at e
    simp only [bE]
    have hsum : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c.one k)) *
        (yval C (B.num.getD k []) * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹) =
        Dall⁻¹ * ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c.one k)) *
          (Dall * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹) * yval C (B.num.getD k []) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc _ = ιA (CPolynomial.toPoly (lget c.one k)) * yval C (B.num.getD k []) *
            (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹ * (Dall⁻¹ * Dall) := by
            rw [inv_mul_cancel₀ hDall0]; ring
        _ = _ := by ring
    rw [hsum, e, inv_mul_cancel₀ hDall0]

end Facts

/-! ## Linear independence: a `ℚ(x)`-basis of the function field -/

section Indep

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma natDegree_toPolyK (hv : C.low.length = C.n) : C.toPolyK.natDegree = C.n := by
  rw [Curve.toPolyK, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    natDegree_curve C hv]

lemma finrank_FF (hv : C.low.length = C.n) : Module.finrank (RatFunc ℚ) (FF C) = C.n := by
  rw [(AdjoinRoot.powerBasis (toPolyK_ne_zero C)).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_toPolyK C hv]

/-- `1, y, …, y^(n−1)` are linearly independent over `ℚ(x)`. -/
lemma powers_indep (hv : C.low.length = C.n) (g : ℕ → RatFunc ℚ)
    (hg : ∑ i ∈ Finset.range C.n, g i • yF C ^ i = 0) : ∀ i < C.n, g i = 0 := by
  set pb := AdjoinRoot.powerBasis (toPolyK_ne_zero C)
  have hdim : pb.dim = C.n := by rw [AdjoinRoot.powerBasis_dim, natDegree_toPolyK C hv]
  have hli := pb.basis.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun i => g i) (by
    simp only [PowerBasis.basis_eq_pow, pb, AdjoinRoot.powerBasis_gen]
    rw [Fin.sum_univ_eq_sum_range (fun i => g i • AdjoinRoot.root C.toPolyK ^ i) _,
      AdjoinRoot.powerBasis_dim, natDegree_toPolyK C hv]
    exact hg)
  intro i hi
  exact this ⟨i, hdim ▸ hi⟩

lemma mget_numMat (B : OrderBasis) (n i j : ℕ) (hi : i < n) (hj : j < n) :
    mget ((List.range n).map fun i => (List.range n).map fun j => lget (B.num.getD j []) i) i j =
      lget (B.num.getD j []) i := by
  simp [mget, hi, hj]

/-- The basis elements are linearly independent over `ℚ(x)` (`det N ≠ 0`). -/
lemma bE_indep {B : OrderBasis} {c : MaxCert} (h : checkMaxAt C B c = true) :
    LinearIndependent (RatFunc ℚ) (fun j : Fin C.n => bE C B j) := by
  have hf := checkMaxAt_order h
  have hdet : mdet ((List.range C.n).map fun i => (List.range C.n).map fun j =>
      lget (B.num.getD j []) i) C.n ≠ 0 := by
    simp only [checkMaxAt, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hdet⟩, -⟩, -⟩, -⟩, -⟩ := h
    exact hdet
  set κ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- expand in powers of y
  have hexp : ∑ j : Fin C.n, g j • bE C B j = ∑ i ∈ Finset.range C.n,
      (∑ j : Fin C.n, g j * κ (CPolynomial.toPoly (lget (B.num.getD j []) i)) *
        (κ (CPolynomial.toPoly (lget B.den j)))⁻¹) • yF C ^ i := by
    simp only [bE, yval_eq_sum C _ C.n (hf.len _ (Fin.is_lt _)), Finset.sum_mul, Finset.smul_sum,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C),
      IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C) (CPolynomial.toPoly _),
      Algebra.smul_def, Algebra.smul_def, ← map_inv₀, map_mul, map_mul]
    ring
  rw [hexp] at hg
  have hcoef := powers_indep C hf.valid.1 _ hg
  -- the matrix equation N' v = 0
  set M : Matrix (Fin C.n) (Fin C.n) (RatFunc ℚ) := κ.mapMatrix (toMat ((List.range C.n).map
    fun i => (List.range C.n).map fun j => lget (B.num.getD j []) i) C.n)
  set v : Fin C.n → RatFunc ℚ := fun j => g j * (κ (CPolynomial.toPoly (lget B.den j)))⁻¹
  have hMv : M.mulVec v = 0 := by
    funext i
    have := hcoef i i.2
    simp only [M, v, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, toMat,
      Matrix.of_apply, Pi.zero_apply, mget_numMat B C.n i _ i.2 (Fin.is_lt _)]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdetM : M.det ≠ 0 := by
    rw [← RingHom.map_det, ← toPoly_mdet]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (fun h0 => hdet (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))
  have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hdetM hMv
  intro j
  have hj := congrFun hv0 j
  simp only [v, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at hj
  rcases hj with hj | hj
  · exact hj
  · exact absurd hj ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (fun h0 =>
      hf.den_ne j j.2 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))))


end Indep

/-! ## The order `O` and its bases -/

section Order

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}
  (h : checkMaxAt C B c = true)
include h

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- The basis vectors. -/
noncomputable def bv (B : OrderBasis) (C : Curve) [Fact (Irreducible C.toPolyK)] :
    Fin C.n → FF C := fun j => bE C B j

lemma bv_eq_elem : bv B C = B.elem C := by
  funext j; exact (elem_eq C B j ((checkMaxAt_order h).len j j.2)).symm

lemma bv_mul_mem (i j : Fin C.n) :
    bv B C i * bv B C j ∈ Submodule.span (Polynomial ℚ) (Set.range (bv B C)) := by
  rw [bv, bv, (checkMaxAt_order h).mul i i.2 j j.2]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)

lemma one_mem_span : (1 : FF C) ∈ Submodule.span (Polynomial ℚ) (Set.range (bv B C)) := by
  rw [(checkMaxAt_order h).one]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)

/-- The order `O`: the `ℚ[x]`-span of the basis, a subalgebra. -/
noncomputable def ord : Subalgebra (Polynomial ℚ) (FF C) where
  carrier := Submodule.span (Polynomial ℚ) (Set.range (bv B C))
  mul_mem' {x y} hx hy := by
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨u, ⟨i, rfl⟩, v, ⟨j, rfl⟩, rfl⟩
    exact bv_mul_mem h i j
  add_mem' := Submodule.add_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_span h)

lemma ord_toSubmodule : Subalgebra.toSubmodule (ord h) = B.span C := by
  rw [OrderBasis.span, ← bv_eq_elem h]; rfl

lemma bv_indepA : LinearIndependent (Polynomial ℚ) (bv B C) :=
  (bE_indep C h).restrict_scalars' (Polynomial ℚ)

/-- The `ℚ(x)`-basis of `FF C`. -/
noncomputable def bK : Module.Basis (Fin C.n) (RatFunc ℚ) (FF C) :=
  haveI : Nonempty (Fin C.n) := ⟨⟨0, by have := (checkMaxAt_order h).valid.2; omega⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (bE_indep C h)
    (by rw [Fintype.card_fin, finrank_FF C (checkMaxAt_order h).valid.1])

lemma bK_apply (i : Fin C.n) : bK h i = bv B C i := by
  simp [bK, bv]

/-- The `ℚ[x]`-basis of `O`. -/
noncomputable def bO : Module.Basis (Fin C.n) (Polynomial ℚ) (ord h) :=
  Module.Basis.span (bv_indepA h)

lemma bO_apply (i : Fin C.n) : (bO h i : FF C) = bv B C i :=
  congrArg Subtype.val (Module.Basis.span_apply (bv_indepA h) i)

end Order

/-! ## Traces and the discriminant -/

section TraceDefs

variable {c : MaxCert}

/-- The structure constants as polynomials. -/
noncomputable def mm (c : MaxCert) (i j k : ℕ) : Polynomial ℚ := CPolynomial.toPoly (m3 c i j k)

/-- `Tr(b_k)` as the checker computes it. -/
noncomputable def trb (c : MaxCert) (n k : ℕ) : Polynomial ℚ := ∑ j ∈ Finset.range n, mm c k j j

/-- The checker's trace matrix (the list in (c2)). -/
def Tlist (c : MaxCert) (n : ℕ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    ((List.range n).map fun k => m3 c i j k *
      lget ((List.range n).map fun k => ((List.range n).map fun j => m3 c k j j).sum) k).sum

lemma toMat_Tlist (c : MaxCert) (n : ℕ) (i j : Fin n) :
    toMat (Tlist c n) n i j = ∑ k ∈ Finset.range n, mm c i j k * trb c n k := by
  simp only [toMat, Matrix.of_apply, Tlist, mget]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
    List.getElem?_range j.2, Option.map_some, Option.getD_some]
  rw [toPoly_list_sum, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, mm, trb, lget, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hk', Option.map_some, Option.getD_some]
  rw [toPoly_list_sum, List.map_map, list_sum_range]
  rfl

end TraceDefs


section Trace

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}
  (h : checkMaxAt C B c = true)
include h

local notation "κ" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

lemma bO_mul (i j : Fin C.n) :
    bO h i * bO h j = ∑ k : Fin C.n, mm c i j k • bO h k := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finset_sum]
  simp only [SetLike.val_smul, bO_apply]
  rw [bv, bv, (checkMaxAt_order h).mul i i.2 j j.2,
    ← Fin.sum_univ_eq_sum_range (fun k => algebraMap (Polynomial ℚ) (FF C)
      (CPolynomial.toPoly (m3 c i j k)) * bE C B k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mm, bv]

lemma bK_mul (i j : Fin C.n) :
    bK h i * bK h j = ∑ k : Fin C.n, κ (mm c i j k) • bK h k := by
  simp only [bK_apply]
  rw [bv, bv, (checkMaxAt_order h).mul i i.2 j j.2,
    ← Fin.sum_univ_eq_sum_range (fun k => algebraMap (Polynomial ℚ) (FF C)
      (CPolynomial.toPoly (m3 c i j k)) * bE C B k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mm, bv, ← IsScalarTower.algebraMap_apply]

lemma traceA_bO (k : Fin C.n) :
    Algebra.trace (Polynomial ℚ) (ord h) (bO h k) = trb c C.n k := by
  rw [Algebra.trace_eq_matrix_trace (bO (C := C) h), Matrix.trace, trb,
    ← Fin.sum_univ_eq_sum_range (fun j => mm c k j j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, bO_mul (C := C) h, Module.Basis.repr_sum_self]

lemma traceK_bK (k : Fin C.n) :
    Algebra.trace (RatFunc ℚ) (FF C) (bK h k) = κ (trb c C.n k) := by
  rw [Algebra.trace_eq_matrix_trace (bK (C := C) h), Matrix.trace, trb, map_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => κ (mm c k j j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, bK_mul (C := C) h, Module.Basis.repr_sum_self]

lemma traceA_mul (i j : Fin C.n) :
    Algebra.trace (Polynomial ℚ) (ord h) (bO h i * bO h j) = toMat (Tlist c C.n) C.n i j := by
  rw [bO_mul (C := C) h, map_sum, toMat_Tlist c, ← Fin.sum_univ_eq_sum_range (fun k => mm c i j k * trb c C.n k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, traceA_bO (C := C) h, smul_eq_mul]

lemma discr_bK :
    Algebra.discr (RatFunc ℚ) (bK h) = κ (CPolynomial.toPoly (mdet (Tlist c C.n) C.n)) := by
  rw [Algebra.discr_def, toPoly_mdet, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, bK_mul (C := C) h, map_sum, RingHom.mapMatrix_apply,
    Matrix.map_apply, toMat_Tlist c, map_sum, ← Fin.sum_univ_eq_sum_range
      (fun k => κ (mm c i j k * trb c C.n k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, traceK_bK (C := C) h, smul_eq_mul, map_mul]

end Trace

/-! ## Elements from coordinate lists -/

section Coords

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}

/-- The element with coordinate list `u` (in the basis `b`). -/
noncomputable def vecL (B : OrderBasis) (C : Curve) [Fact (Irreducible C.toPolyK)] (u : List PQ) :
    FF C :=
  ∑ i : Fin C.n, CPolynomial.toPoly (lget u i) • bv B C i

lemma list_sum_flatMap_range {M : Type*} [AddCommMonoid M] (g : ℕ → List M) (n : ℕ) :
    ((List.range n).flatMap g).sum = ∑ i ∈ Finset.range n, (g i).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma cmul_coord (u v : List PQ) (s : ℕ) (hs : s < C.n) :
    CPolynomial.toPoly (lget (cmul c C.n u v) s) =
      ∑ i : Fin C.n, ∑ j : Fin C.n,
        CPolynomial.toPoly (lget u i) * CPolynomial.toPoly (lget v j) * mm c i j s := by
  simp only [cmul, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs,
    Option.map_some, Option.getD_some]
  rw [toPoly_list_sum, List.map_flatMap, list_sum_flatMap_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rw [list_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [CPolynomial.toPoly_mul, mm, lget, List.getD_eq_getElem?_getD]

variable (h : checkMaxAt C B c = true)
include h

lemma bv_mul (i j : Fin C.n) : bv B C i * bv B C j = ∑ k : Fin C.n, mm c i j k • bv B C k := by
  have := congrArg Subtype.val (bO_mul h i j)
  rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum] at this
  simpa only [SetLike.val_smul, bO_apply] using this

lemma vecL_cmul (u v : List PQ) : vecL B C (cmul c C.n u v) = vecL B C u * vecL B C v := by
  have lhs : vecL B C (cmul c C.n u v) = ∑ s : Fin C.n, ∑ i : Fin C.n, ∑ j : Fin C.n,
      (CPolynomial.toPoly (lget u i) * CPolynomial.toPoly (lget v j) * mm c i j s) • bv B C s := by
    simp only [vecL]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [cmul_coord u v s s.2, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_smul ..
  have rhs : vecL B C u * vecL B C v = ∑ i : Fin C.n, ∑ j : Fin C.n, ∑ s : Fin C.n,
      (CPolynomial.toPoly (lget u i) * CPolynomial.toPoly (lget v j) * mm c i j s) • bv B C s := by
    simp only [vecL, Finset.sum_mul_sum, smul_mul_smul_comm, bv_mul h, Finset.smul_sum, smul_smul]
  rw [lhs, rhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

/-- (c2)'s Bézout pair `s·p + t·p′ = 1` excludes `p = 0`. -/
lemma p_ne_zero : CPolynomial.toPoly c.p ≠ 0 := by
  intro h0
  simp only [checkMaxAt, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hst⟩, -⟩, -⟩, -⟩⟩, -⟩ := h
  have := congrArg CPolynomial.toPoly hst
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, h0, Polynomial.derivative_zero, mul_zero, mul_zero, add_zero,
    CPolynomial.toPoly_one] at this
  exact zero_ne_one this

lemma vecL_one : vecL B C c.one = 1 := by
  rw [vecL, (checkMaxAt_order h).one, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, bv]

lemma vecL_mem (u : List PQ) : vecL B C u ∈ ord h :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)) _

/-- Coordinates divisible by `p`: the element is `p` times an element of `O`. -/
lemma vecL_dvd (u : List PQ) (hu : ∀ x ∈ u, x % c.p = 0) :
    ∃ o ∈ ord h, vecL B C u = algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly c.p) * o := by
  have hdv : ∀ i, CPolynomial.toPoly c.p ∣ CPolynomial.toPoly (lget u i) := by
    intro i
    by_cases hi : i < u.length
    · have h0 := hu (u[i]) (List.getElem_mem hi)
      have := congrArg CPolynomial.toPoly h0
      rw [show (u[i] % c.p) = u[i].mod c.p from rfl, CPolynomial.mod_toPoly_eq_smul_mod,
        CPolynomial.toPoly_zero, smul_eq_zero] at this
      have hl : lget u i = u[i] := by simp [lget, List.getD_eq_getElem?_getD, hi]
      rw [hl]
      rcases this with h1 | h1
      · rw [inv_eq_zero, CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff_eq_zero] at h1
        exact absurd h1 (p_ne_zero h)
      · exact (EuclideanDomain.mod_eq_zero).1 h1
    · rw [lget_eq_zero (by omega)]; exact ⟨0, by rw [CPolynomial.toPoly_zero, mul_zero]⟩
  choose q hq using hdv
  refine ⟨∑ i : Fin C.n, q i • bv B C i, Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)) _, ?_⟩
  rw [vecL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq i, mul_smul, Algebra.smul_def (CPolynomial.toPoly c.p)]

end Coords

end Risch.GC

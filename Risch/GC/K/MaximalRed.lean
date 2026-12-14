import Risch.GC.K.Maximal

/-!
# L2: `checkMax` soundness for `AdjoinRoot C.toPolyK` with no irreducibility (ADR 0065, C1, D-C1-3)

`span_eq_integralClosure_red`: if `checkMax C B c`, the `K[x]`-span of `B.elemR C` is the integral closure of
`K[x]` in `FF C = AdjoinRoot C.toPolyK`, **without** `Fact (Irreducible C.toPolyK)`. `FF C` is then a finite free
`RatFunc K`-algebra (a product of fields when the discriminant is nonzero), not necessarily a field.

A copy of `Risch/GC/K/Maximal.lean`'s chain with three changes: the `Fact` binders are gone; inverses of the
denominators are `Ring.inverse` (they are units: images of nonzero elements of `RatFunc K`); and the abstract core
(`Round2.lean`'s `Maximal.mem_of_local`, `DiscBound.discr_smul_mem_span`) is the generalized one (any commutative
`K`-algebra, ADR 0065 §11.6a). The field-case lemmas stay in `Risch.GC.K`; `elemR_eq_elem` relates the two.
-/

open Polynomial CompPoly

namespace Risch.GC

/-- **D-C1-3 (signed off).** `b_j` in `FF C` with the denominator inverted in `RatFunc K` before mapping (no
irreducibility needed). -/
noncomputable def OrderBasis.elemR {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K)
    (j : Fin C.n) : FF C :=
  (∑ i ∈ Finset.range C.n, algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K)
      (CPolynomial.toPoly (lget (B.num.getD j []) i))) * yF C ^ i) *
    algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) (CPolynomial.toPoly (lget B.den j)))⁻¹

/-- The `K[x]`-span of `elemR`. -/
noncomputable def OrderBasis.spanR {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) :
    Submodule (Polynomial K) (FF C) :=
  Submodule.span (Polynomial K) (Set.range (B.elemR C))

end Risch.GC

namespace Risch.GC.KR

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K]

section Field

variable (C : Curve K)

lemma toPolyK_ne_zero' : C.toPolyK ≠ 0 := by
  rw [Curve.toPolyK]; exact (Polynomial.Monic.map _ (Risch.GC.K.toPoly_monic C)).ne_zero

noncomputable instance instFiniteDimensionalFF' : FiniteDimensional (RatFunc K) (FF C) :=
  (AdjoinRoot.powerBasis (toPolyK_ne_zero' C)).finite

lemma natDegree_toPolyK'' (hv : C.low.length = C.n) : C.toPolyK.natDegree = C.n := by
  rw [Curve.toPolyK, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    natDegree_curve C hv]

lemma nontrivial_FF (hv : C.low.length = C.n) (hn : 1 ≤ C.n) : Nontrivial (FF C) := by
  refine AdjoinRoot.nontrivial _ ?_
  have hm : C.toPolyK.Monic := Polynomial.Monic.map _ (Risch.GC.K.toPoly_monic C)
  rw [Polynomial.degree_eq_natDegree hm.ne_zero, natDegree_toPolyK'' C hv]
  exact_mod_cast (show C.n ≠ 0 by omega)

/-- The inverse of a polynomial, taken in `RatFunc K` and mapped: no field structure on `FF C` is needed. -/
noncomputable def invA (q : Polynomial K) : FF C :=
  algebraMap (RatFunc K) (FF C) ((algebraMap (Polynomial K) (RatFunc K) q)⁻¹)

lemma mul_invA {q : Polynomial K} (hq : q ≠ 0) : algebraMap (Polynomial K) (FF C) q * invA C q = 1 := by
  rw [invA, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C), ← map_mul,
    mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hq), map_one]

lemma invA_mul (q r : Polynomial K) : invA C (q * r) = invA C q * invA C r := by
  rw [invA, invA, invA, map_mul, mul_inv, map_mul]

end Field

section Elements

variable (C : Curve K) [Nontrivial (FF C)] (B : OrderBasis K)

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma algebraMap_injective : Function.Injective ιA := by
  rw [IsScalarTower.algebraMap_eq (Polynomial K) (RatFunc K) (FF C)]
  exact (algebraMap (RatFunc K) (FF C)).injective.comp (IsFractionRing.injective _ _)

/-- `bⱼ = yval(numⱼ) / denⱼ`. -/
noncomputable def bE (j : ℕ) : FF C :=
  yval C (B.num.getD j []) * (invA C (CPolynomial.toPoly (lget B.den j)))

lemma yval_eq_sum (u : List (Poly K)) (N : ℕ) (hu : u.length ≤ N) :
    yval C u = ∑ i ∈ Finset.range N, ιA (CPolynomial.toPoly (lget u i)) * yF C ^ i := by
  rw [yval, toPolyY, Polynomial.eval₂_finset_sum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  refine Finset.sum_subset (Finset.range_mono hu) fun i _ hi => ?_
  rw [lget_eq_zero (by simpa using hi), CPolynomial.toPoly_zero, map_zero, zero_mul]

lemma elem_eq (j : Fin C.n) (hlen : (B.num.getD j []).length ≤ C.n) :
    B.elemR C j = bE C B j := by
  rw [OrderBasis.elemR, bE, yval_eq_sum C _ C.n hlen]
  simp only [← IsScalarTower.algebraMap_apply]
  rfl

lemma yval_foldl_ladd (g : ℕ → List (Poly K)) (n : ℕ) :
    yval C ((List.range n).foldl (fun acc k => ladd acc (g k)) []) =
      ∑ k ∈ Finset.range n, yval C (g k) := by
  induction n with
  | zero => simp [yval, toPolyY]
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, yval_ladd,
      ih, Finset.sum_range_succ]

variable {C B}

/-- The facts the order checks give in the function field. -/
structure OrderFacts (C : Curve K) [Nontrivial (FF C)] (B : OrderBasis K) (c : MaxCert K) :
    Prop where
  valid : C.low.length = C.n ∧ 2 ≤ C.n
  len : ∀ j < C.n, (B.num.getD j []).length ≤ C.n
  den_ne : ∀ j < C.n, lget B.den j ≠ 0
  mul : ∀ i < C.n, ∀ j < C.n,
    bE C B i * bE C B j = ∑ k ∈ Finset.range C.n,
      algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (m3 c i j k)) * bE C B k
  one : 1 = ∑ j ∈ Finset.range C.n,
      algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (lget c.one j)) * bE C B j

/-- The facts Round-2's (c0) and (c1) give: the order facts and `det N ≠ 0`. The lemmas below that
need no more than these take this hypothesis, so a basis checked by (c0)–(c1) alone (ADR 0054's
closed-form bases) reaches them; `checkMaxAt_basis` gives it from `checkMaxAt`. -/
structure BasisFacts (C : Curve K) [Nontrivial (FF C)] (B : OrderBasis K) (c : MaxCert K) :
    Prop where
  order : OrderFacts C B c
  det : mdet ((List.range C.n).map fun i => (List.range C.n).map fun j =>
      lget (B.num.getD j []) i) C.n ≠ 0

end Elements

section Facts

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K} {c : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma checkMaxAt_order (h : checkMaxAt C B c = true) : OrderFacts C B c := by
  simp only [checkMaxAt, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hlow⟩, -⟩, -⟩, hden⟩, -⟩, hone⟩, hclos⟩, -⟩, -⟩ := h
  have hv : C.low.length = C.n := hlow
  have hD : ∀ k < C.n, CPolynomial.toPoly (lget B.den k) ≠ 0 := fun k hk h0 =>
    (hden k hk).1 (CPolynomial.toPoly_injective (by rw [CPolynomial.toPoly_zero]; exact h0))
  have hdall0 : CPolynomial.toPoly (denExcept B C.n C.n) ≠ 0 := by
    rw [toPoly_denAll]
    exact List.prod_ne_zero (by
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      exact fun k hk h0 => hD k hk h0)
  set Dall := ιA (CPolynomial.toPoly (denExcept B C.n C.n)) with hDall
  set id := invA C (CPolynomial.toPoly (denExcept B C.n C.n)) with hid
  have ud : Dall * id = 1 := mul_invA C hdall0
  have hE : ∀ k < C.n, ιA (CPolynomial.toPoly (denExcept B C.n k)) =
      Dall * (invA C (CPolynomial.toPoly (lget B.den k))) := fun k hk => by
    rw [hDall, ← toPoly_denExcept_mul B C.n k hk, map_mul, mul_assoc, mul_invA C (hD k hk), mul_one]
  refine ⟨⟨hv, hn2⟩, fun j hj => (hden j hj).2, fun j hj => (hden j hj).1, ?_, ?_⟩
  · intro i hi j hj
    have e := yval_eq_of_leqN C (hclos i hi j hj)
    rw [yval_lscale, yval_yreduce C hv, yval_lmul, yval_lscale, yval_foldl_ladd] at e
    simp only [yval_lscale, CPolynomial.toPoly_mul, map_mul] at e
    rw [Finset.sum_congr rfl fun k hk => by rw [hE k (Finset.mem_range.1 hk)], ← hDall] at e
    simp only [bE]
    set S := ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (m3 c i j k)) *
      (yval C (B.num.getD k []) * invA C (CPolynomial.toPoly (lget B.den k))) with hS
    have hsumD : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (m3 c i j k)) *
        (Dall * invA C (CPolynomial.toPoly (lget B.den k))) * yval C (B.num.getD k []) = Dall * S := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsumD] at e
    have ui := mul_invA C (hD i hi)
    have uj := mul_invA C (hD j hj)
    set ii := invA C (CPolynomial.toPoly (lget B.den i))
    set ij := invA C (CPolynomial.toPoly (lget B.den j))
    set di := ιA (CPolynomial.toPoly (lget B.den i))
    set dj := ιA (CPolynomial.toPoly (lget B.den j))
    linear_combination (ii * ij * id) * e - yval C (B.num.getD i []) * ii * yval C (B.num.getD j []) * ij * ud +
      S * ((dj * ij) * (Dall * id) * ui + (Dall * id) * uj + ud)
  · have e := yval_eq_of_leqN C hone
    rw [yval_foldl_ladd] at e
    simp only [yval_lscale, CPolynomial.toPoly_mul, map_mul] at e
    have h1 : yval C [denExcept B C.n C.n] = Dall := by
      simp [yval, toPolyY, lget, hDall]
    rw [h1, Finset.sum_congr rfl fun k hk => by rw [hE k (Finset.mem_range.1 hk)]] at e
    simp only [bE]
    set S := ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c.one k)) *
        (yval C (B.num.getD k []) * invA C (CPolynomial.toPoly (lget B.den k))) with hS
    have hsumD : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c.one k)) *
        (Dall * invA C (CPolynomial.toPoly (lget B.den k))) * yval C (B.num.getD k []) = Dall * S := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsumD] at e
    linear_combination (-id) * e + (S - 1) * ud

lemma checkMaxAt_basis (h : checkMaxAt C B c = true) : BasisFacts C B c := by
  refine ⟨checkMaxAt_order h, ?_⟩
  simp only [checkMaxAt, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hdet⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact hdet

end Facts

/-! ## Linear independence: a `ℚ(x)`-basis of the function field -/

section Indep

variable (C : Curve K) [Nontrivial (FF C)]

lemma natDegree_toPolyK (hv : C.low.length = C.n) : C.toPolyK.natDegree = C.n := by
  rw [Curve.toPolyK, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    natDegree_curve C hv]

lemma finrank_FF (hv : C.low.length = C.n) : Module.finrank (RatFunc K) (FF C) = C.n := by
  rw [(AdjoinRoot.powerBasis (toPolyK_ne_zero' C)).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_toPolyK C hv]

/-- `1, y, …, y^(n−1)` are linearly independent over `ℚ(x)`. -/
lemma powers_indep (hv : C.low.length = C.n) (g : ℕ → RatFunc K)
    (hg : ∑ i ∈ Finset.range C.n, g i • yF C ^ i = 0) : ∀ i < C.n, g i = 0 := by
  set pb := AdjoinRoot.powerBasis (toPolyK_ne_zero' C)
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

lemma mget_numMat (B : OrderBasis K) (n i j : ℕ) (hi : i < n) (hj : j < n) :
    mget ((List.range n).map fun i => (List.range n).map fun j => lget (B.num.getD j []) i) i j =
      lget (B.num.getD j []) i := by
  simp [mget, hi, hj]

/-- The basis elements are linearly independent over `ℚ(x)` (`det N ≠ 0`). -/
lemma bE_indep_of {B : OrderBasis K} {c : MaxCert K} (h : BasisFacts C B c) :
    LinearIndependent (RatFunc K) (fun j : Fin C.n => bE C B j) := by
  have hf := h.order
  have hdet := h.det
  set κ := algebraMap (Polynomial K) (RatFunc K)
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
    rw [Algebra.smul_def, Algebra.smul_def, invA, map_mul, map_mul,
      IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C)]
    ring
  rw [hexp] at hg
  have hcoef := powers_indep C hf.valid.1 _ hg
  -- the matrix equation N' v = 0
  set M : Matrix (Fin C.n) (Fin C.n) (RatFunc K) := κ.mapMatrix (toMat ((List.range C.n).map
    fun i => (List.range C.n).map fun j => lget (B.num.getD j []) i) C.n)
  set v : Fin C.n → RatFunc K := fun j => g j * (κ (CPolynomial.toPoly (lget B.den j)))⁻¹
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


lemma bE_indep {B : OrderBasis K} {c : MaxCert K} (h : checkMaxAt C B c = true) :
    LinearIndependent (RatFunc K) (fun j : Fin C.n => bE C B j) :=
  bE_indep_of C (checkMaxAt_basis h)

end Indep

/-! ## The order `O` and its bases -/

section Order

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K} {c : MaxCert K}
  (h : BasisFacts C B c)
include h

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- The basis vectors. -/
noncomputable def bv (B : OrderBasis K) (C : Curve K) [Nontrivial (FF C)] :
    Fin C.n → FF C := fun j => bE C B j

lemma bv_eq_elem : bv B C = B.elemR C := by
  funext j; exact (elem_eq C B j (h.order.len j j.2)).symm

lemma bv_mul_mem (i j : Fin C.n) :
    bv B C i * bv B C j ∈ Submodule.span (Polynomial K) (Set.range (bv B C)) := by
  rw [bv, bv, h.order.mul i i.2 j j.2]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)

lemma one_mem_span : (1 : FF C) ∈ Submodule.span (Polynomial K) (Set.range (bv B C)) := by
  rw [h.order.one]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)

/-- The order `O`: the `ℚ[x]`-span of the basis, a subalgebra. -/
noncomputable def ord : Subalgebra (Polynomial K) (FF C) where
  carrier := Submodule.span (Polynomial K) (Set.range (bv B C))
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

lemma ord_toSubmodule : Subalgebra.toSubmodule (ord h) = B.spanR C := by
  rw [OrderBasis.spanR, ← bv_eq_elem h]; rfl

lemma bv_indepA : LinearIndependent (Polynomial K) (bv B C) :=
  (bE_indep_of C h).restrict_scalars' (Polynomial K)

/-- The `ℚ(x)`-basis of `FF C`. -/
noncomputable def bK : Module.Basis (Fin C.n) (RatFunc K) (FF C) :=
  haveI : Nonempty (Fin C.n) := ⟨⟨0, by have := h.order.valid.2; omega⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (bE_indep_of C h)
    (by rw [Fintype.card_fin, finrank_FF C h.order.valid.1])

lemma bK_apply (i : Fin C.n) : bK h i = bv B C i := by
  simp [bK, bv]

/-- The `ℚ[x]`-basis of `O`. -/
noncomputable def bO : Module.Basis (Fin C.n) (Polynomial K) (ord h) :=
  Module.Basis.span (bv_indepA h)

lemma bO_apply (i : Fin C.n) : (bO h i : FF C) = bv B C i :=
  congrArg Subtype.val (Module.Basis.span_apply (bv_indepA h) i)

end Order

/-! ## Traces and the discriminant -/

section TraceDefs

variable {c : MaxCert K}

/-- The structure constants as polynomials. -/
noncomputable def mm (c : MaxCert K) (i j k : ℕ) : Polynomial K := CPolynomial.toPoly (m3 c i j k)

/-- `Tr(b_k)` as the checker computes it. -/
noncomputable def trb (c : MaxCert K) (n k : ℕ) : Polynomial K := ∑ j ∈ Finset.range n, mm c k j j

/-- The checker's trace matrix (the list in (c2)). -/
def Tlist (c : MaxCert K) (n : ℕ) : Mat K :=
  (List.range n).map fun i => (List.range n).map fun j =>
    ((List.range n).map fun k => m3 c i j k *
      lget ((List.range n).map fun k => ((List.range n).map fun j => m3 c k j j).sum) k).sum

lemma toMat_Tlist (c : MaxCert K) (n : ℕ) (i j : Fin n) :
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

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K} {c : MaxCert K}
  (h : BasisFacts C B c)
include h

local notation "κ" => algebraMap (Polynomial K) (RatFunc K)

lemma bO_mul (i j : Fin C.n) :
    bO h i * bO h j = ∑ k : Fin C.n, mm c i j k • bO h k := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finset_sum]
  simp only [SetLike.val_smul, bO_apply]
  rw [bv, bv, h.order.mul i i.2 j j.2,
    ← Fin.sum_univ_eq_sum_range (fun k => algebraMap (Polynomial K) (FF C)
      (CPolynomial.toPoly (m3 c i j k)) * bE C B k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mm, bv]

lemma bK_mul (i j : Fin C.n) :
    bK h i * bK h j = ∑ k : Fin C.n, κ (mm c i j k) • bK h k := by
  simp only [bK_apply]
  rw [bv, bv, h.order.mul i i.2 j j.2,
    ← Fin.sum_univ_eq_sum_range (fun k => algebraMap (Polynomial K) (FF C)
      (CPolynomial.toPoly (m3 c i j k)) * bE C B k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mm, bv, ← IsScalarTower.algebraMap_apply]

lemma traceA_bO (k : Fin C.n) :
    Algebra.trace (Polynomial K) (ord h) (bO h k) = trb c C.n k := by
  rw [Algebra.trace_eq_matrix_trace (bO (C := C) h), Matrix.trace, trb,
    ← Fin.sum_univ_eq_sum_range (fun j => mm c k j j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, bO_mul (C := C) h, Module.Basis.repr_sum_self]

lemma traceK_bK (k : Fin C.n) :
    Algebra.trace (RatFunc K) (FF C) (bK h k) = κ (trb c C.n k) := by
  rw [Algebra.trace_eq_matrix_trace (bK (C := C) h), Matrix.trace, trb, map_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => κ (mm c k j j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, bK_mul (C := C) h, Module.Basis.repr_sum_self]

lemma traceA_mul (i j : Fin C.n) :
    Algebra.trace (Polynomial K) (ord h) (bO h i * bO h j) = toMat (Tlist c C.n) C.n i j := by
  rw [bO_mul (C := C) h, map_sum, toMat_Tlist c, ← Fin.sum_univ_eq_sum_range (fun k => mm c i j k * trb c C.n k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, traceA_bO (C := C) h, smul_eq_mul]

lemma discr_bK :
    Algebra.discr (RatFunc K) (bK h) = κ (CPolynomial.toPoly (mdet (Tlist c C.n) C.n)) := by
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

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K} {c : MaxCert K}

/-- The element with coordinate list `u` (in the basis `b`). -/
noncomputable def vecL (B : OrderBasis K) (C : Curve K) [Nontrivial (FF C)] (u : List (Poly K)) :
    FF C :=
  ∑ i : Fin C.n, CPolynomial.toPoly (lget u i) • bv B C i

lemma list_sum_flatMap_range {M : Type*} [AddCommMonoid M] (g : ℕ → List M) (n : ℕ) :
    ((List.range n).flatMap g).sum = ∑ i ∈ Finset.range n, (g i).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma cmul_coord (u v : List (Poly K)) (s : ℕ) (hs : s < C.n) :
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

variable (h : BasisFacts C B c)
include h

lemma bv_mul (i j : Fin C.n) : bv B C i * bv B C j = ∑ k : Fin C.n, mm c i j k • bv B C k := by
  have := congrArg Subtype.val (bO_mul h i j)
  rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum] at this
  simpa only [SetLike.val_smul, bO_apply] using this

lemma vecL_cmul (u v : List (Poly K)) : vecL B C (cmul c C.n u v) = vecL B C u * vecL B C v := by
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

lemma vecL_one : vecL B C c.one = 1 := by
  rw [vecL, h.order.one, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, bv]

lemma vecL_mem (u : List (Poly K)) : vecL B C u ∈ ord h :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)) _

end Coords

section CoordsCert

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K} {c : MaxCert K}
  (h : checkMaxAt C B c = true)
include h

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

/-- Coordinates divisible by `p`: the element is `p` times an element of `O`. -/
lemma vecL_dvd (u : List (Poly K)) (hu : ∀ x ∈ u, x % c.p = 0) :
    ∃ o ∈ ord (checkMaxAt_basis h), vecL B C u = algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly c.p) * o := by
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

end CoordsCert

/-! ## The certificate's (c2)–(c5) over `ℚ[x]` -/

section CertDefs

/-- The generator lists `G_j` of (c4) and (c5): column `j` of `V`, times `h_j`. -/
def Glist (c : MaxCert K) (n j : ℕ) : List (Poly K) := (List.range n).map fun r => mget c.V r j * lget c.h j

/-- `Φ` of (c5). -/
def PhiL (c : MaxCert K) (n : ℕ) : Mat K := (List.range (n * n)).map fun jl =>
  (List.range n).map fun mm => lget ((c.Cw.getD (jl / n) []).getD mm []) (jl % n)

/-- `diag d` of (c3). -/
def diagL (d : List (Poly K)) (n : ℕ) : Mat K :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then lget d i else 0

/-- `1 + p R` of (c5). -/
def idpR (c : MaxCert K) (n : ℕ) : Mat K :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (if i = j then (1 : (Poly K)) else 0) + c.p * mget c.R i j

/-- The facts (c2)–(c5), as the checker states them. -/
structure CertFacts (n : ℕ) (c : MaxCert K) : Prop where
  disc : mdet (Tlist c n) n = c.a * c.w
  aa : c.a * c.a₂ = c.p ^ c.e
  cop : c.al' * c.w + c.be' * c.p = 1
  st : c.s * c.p + c.t * CPolynomial.derivative c.p = 1
  smith : meq (mmul (mmul c.U (Tlist c n) n n n) c.V n n n) (diagL c.d n) n n = true
  vi : meq (mmul c.Vi c.V n n n) (mid n) n n = true
  gh : ∀ i < n, c.p = lget c.g i * lget c.h i ∧
    lget c.al i * c.p + lget c.be i * lget c.d i = lget c.g i
  c4 : checkChain c c.k c.ch c.chW n ((List.range n).map fun j => Glist c n j) = true
  cw : ∀ j < n, ∀ mm < n, leqN n (cmul c n ((List.range n).map fun t => if t = mm then (1 : (Poly K)) else 0)
      (Glist c n j)) ((List.range n).map fun r => ((List.range n).map fun l =>
        mget c.V r l * lget c.h l * lget ((c.Cw.getD j []).getD mm []) l).sum) = true
  psi : meq (mmul c.Psi (PhiL c n) n (n * n) n) (idpR c n) n n = true

lemma checkMaxAt_cert {C : Curve K} {B : OrderBasis K} {c : MaxCert K} (h : checkMaxAt C B c = true) :
    CertFacts C.n c := by
  simp only [checkMaxAt, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨-, ⟨⟨⟨⟨⟨⟨hdisc, haa⟩, hcop⟩, hst⟩, hUTV⟩, hViV⟩, hgh⟩⟩, ⟨hc4, hcw⟩, hpsi⟩ := h
  exact ⟨hdisc, haa, hcop, hst, hUTV, hViV, hgh, hc4, hcw, hpsi⟩

lemma toMat_diagL (d : List (Poly K)) (n : ℕ) :
    toMat (diagL d n) n = Matrix.diagonal fun i : Fin n => CPolynomial.toPoly (lget d (i : ℕ)) := by
  refine Matrix.ext fun i j => ?_
  simp only [toMat, Matrix.of_apply, Matrix.diagonal_apply, diagL, mget]
  simp [i.2, j.2, Fin.ext_iff]
  split_ifs <;> simp [CPolynomial.toPoly_zero]

lemma toMatR_idpR (c : MaxCert K) (n : ℕ) :
    toMatR (idpR c n) n n = 1 + CPolynomial.toPoly c.p • toMat c.R n := by
  refine Matrix.ext fun i j => ?_
  simp only [toMatR, toMat, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, idpR, mget]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
    List.getElem?_range j.2, Option.map_some, Option.getD_some, CPolynomial.toPoly_add,
    CPolynomial.toPoly_mul, Fin.ext_iff]
  split_ifs <;> simp [CPolynomial.toPoly_zero, CPolynomial.toPoly_one]

lemma mget_PhiL (c : MaxCert K) (n jl m : ℕ) (hjl : jl < n * n) (hm : m < n) :
    mget (PhiL c n) jl m = lget ((c.Cw.getD (jl / n) []).getD m []) (jl % n) := by
  simp [PhiL, mget, hjl, hm]

lemma lget_Glist (c : MaxCert K) (n j r : ℕ) (hr : r < n) :
    lget (Glist c n j) r = mget c.V r j * lget c.h j := by
  simp [Glist, lget, hr]

end CertDefs

section CertFacts

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K} {c : MaxCert K}
  (h : BasisFacts C B c)
include h

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K
local notation "P" => algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly c.p)

/-- The element with coordinate vector `x`. -/
noncomputable def elt (B : OrderBasis K) (C : Curve K) [Nontrivial (FF C)] (x : Fin C.n → A) :
    FF C :=
  ∑ i, x i • bv B C i

omit h in
lemma vecL_eq_elt (u : List (Poly K)) : vecL B C u = elt B C fun i => tp (lget u i) := rfl

lemma elt_injective {x y : Fin C.n → A} (he : elt B C x = elt B C y) : x = y := by
  simp only [elt] at he
  have hli : LinearIndependent A (bv B C) := bv_indepA h
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (x - y) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, he, sub_self])
  funext i; exact sub_eq_zero.1 (this i)

lemma mem_ord_iff (z : FF C) : z ∈ ord h ↔ ∃ x, elt B C x = z :=
  Submodule.mem_span_range_iff_exists_fun A

lemma elt_mem (x : Fin C.n → A) : elt B C x ∈ ord h := (mem_ord_iff h _).2 ⟨x, rfl⟩

omit h in
lemma elt_smul (a : A) (x : Fin C.n → A) :
    elt B C (fun i => a * x i) = algebraMap A (FF C) a * elt B C x := by
  simp only [elt, Finset.mul_sum, mul_smul, Algebra.smul_def a]

/-- The checker's matrices over `ℚ[x]`. -/
noncomputable abbrev Tm (c : MaxCert K) (n : ℕ) := toMat (Tlist c n) n

lemma Tm_symm (i j : Fin C.n) : Tm c C.n i j = Tm c C.n j i := by
  rw [Tm, ← traceA_mul h, ← traceA_mul h, mul_comm]

lemma elt_coe (x : Fin C.n → A) :
    (⟨elt B C x, elt_mem h x⟩ : ord h) = ∑ i, x i • bO h i := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [SetLike.val_smul, bO_apply, elt]

/-- The trace radical in coordinates: `z = elt x` with `T x ∈ (p)ⁿ`. -/
lemma traceRad_coords {z : FF C} (hz : z ∈ Maximal.traceRad (ord h) (tp c.p)) :
    ∃ x, z = elt B C x ∧ Bridge.InP (tp c.p) (Matrix.mulVec (Tm c C.n) x) := by
  obtain ⟨hzO, htr⟩ := hz
  obtain ⟨x, rfl⟩ := (mem_ord_iff h z).1 hzO
  refine ⟨x, rfl, fun j => ?_⟩
  have := htr (bO h j)
  rw [show (⟨elt B C x, hzO⟩ : ord h) = ∑ i, x i • bO h i from elt_coe h x, Finset.sum_mul,
    map_sum] at this
  simp only [smul_mul_assoc, map_smul, traceA_mul h, smul_eq_mul] at this
  rw [Ideal.mem_span_singleton] at this
  simpa only [Matrix.mulVec, dotProduct, Tm_symm h j, mul_comm] using this

end CertFacts

/-! ## Digit codes for (c4) -/

section Codes

/-- `Σ σ t · nᵗ`, built from the lowest digit up. -/
def codeOf (n : ℕ) : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, σ => σ 0 + n * codeOf n (Fin.tail σ)

lemma codeOf_lt {n : ℕ} : ∀ {k : ℕ} (σ : Fin k → ℕ), (∀ t, σ t < n) → codeOf n σ < n ^ k
  | 0, _, _ => by simp [codeOf]
  | k + 1, σ, hσ => by
    have h1 := codeOf_lt (Fin.tail σ) (fun t => hσ t.succ)
    have h0 := hσ 0
    have h2 : n * (codeOf n (Fin.tail σ) + 1) ≤ n * n ^ k := Nat.mul_le_mul_left n h1
    simp only [codeOf, pow_succ]
    nlinarith

lemma codeOf_digit {n : ℕ} (hn : 0 < n) : ∀ {k : ℕ} (σ : Fin k → ℕ), (∀ t, σ t < n) →
    ∀ t : Fin k, codeOf n σ / n ^ (t : ℕ) % n = σ t
  | 0, _, _, t => t.elim0
  | k + 1, σ, hσ, t => by
    refine Fin.cases ?_ (fun t => ?_) t
    · simp only [codeOf, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hσ 0)]
    · simp only [codeOf, Fin.val_succ, pow_succ]
      rw [mul_comm (n ^ (t : ℕ)) n, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
        Nat.div_eq_of_lt (hσ 0), zero_add]
      exact codeOf_digit hn (Fin.tail σ) (fun t => hσ t.succ) t

lemma list_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).prod = ∏ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

end Codes

section Local

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K} {c : MaxCert K}
  (h : checkMaxAt C B c = true)
include h

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K
local notation "P" => algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly c.p)

/-- The generators `G_l = Σ_r V_rl h_l b_r`. -/
noncomputable def Gel (B : OrderBasis K) (C : Curve K) [Nontrivial (FF C)] (c : MaxCert K)
    (l : ℕ) : FF C :=
  vecL B C (Glist c C.n l)

omit h in
lemma Gel_eq (l : ℕ) : Gel B C c l = elt B C fun r => tp (mget c.V r l) * tp (lget c.h l) := by
  simp only [Gel, vecL_eq_elt]
  congr 1; funext r; rw [lget_Glist c C.n l r r.2, CPolynomial.toPoly_mul]

omit h in
lemma elt_V (y : Fin C.n → A) :
    elt B C (Matrix.mulVec (toMat c.V C.n) fun l => tp (lget c.h l) * y l) =
      ∑ l : Fin C.n, y l • Gel B C c l := by
  rw [elt]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Gel_eq, elt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul]
  exact congrArg (· • bv B C r) (by simp only [toMat, Matrix.of_apply]; ring)

lemma hUT : toMat c.U C.n * Tm c C.n * toMat c.V C.n =
    Matrix.diagonal fun i : Fin C.n => tp (lget c.d (i : ℕ)) := by
  have := toMat_eq_of_meq (checkMaxAt_cert h).smith
  rwa [toMat_mmul, toMat_mmul, toMat_diagL] at this

lemma hViV : toMat c.Vi C.n * toMat c.V C.n = 1 := by
  have := toMat_eq_of_meq (checkMaxAt_cert h).vi
  rwa [toMat_mmul, toMat_mid] at this

lemma hph (i : Fin C.n) : tp c.p = tp (lget c.g i) * tp (lget c.h i) := by
  rw [← CPolynomial.toPoly_mul]; exact congrArg _ ((checkMaxAt_cert h).gh i i.2).1

lemma hbez (i : Fin C.n) : tp (lget c.al i) * tp c.p + tp (lget c.be i) * tp (lget c.d i) =
    tp (lget c.g i) := by
  rw [← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_add]
  exact congrArg _ ((checkMaxAt_cert h).gh i i.2).2

lemma h_ne (i : Fin C.n) : tp (lget c.h i) ≠ 0 := fun h0 =>
  p_ne_zero h (by rw [hph h i, h0, mul_zero])

/-- The Smith step: the trace radical lies in the span of the generators. -/
lemma traceRad_eq_V {z : FF C} (hz : z ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p)) :
    ∃ y : Fin C.n → A, z = ∑ l, y l • Gel B C c l := by
  obtain ⟨x, rfl, hx⟩ := traceRad_coords (checkMaxAt_basis h) hz
  obtain ⟨y, hy⟩ := Bridge.smith_traceRad (p_ne_zero h) (Tm c C.n) (toMat c.U C.n) (toMat c.V C.n)
    (toMat c.Vi C.n) (fun i => tp (lget c.d i)) (fun i => tp (lget c.g i)) (fun i => tp (lget c.h i))
    (fun i => tp (lget c.al i)) (fun i => tp (lget c.be i)) (hUT h) (hViV h) (hph h) (hbez h) x hx
  exact ⟨y, by rw [hy, elt_V]⟩

lemma traceRad_sub {z : FF C} (hz : z ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p)) :
    z ∈ Submodule.span A (Set.range fun l : Fin C.n => Gel B C c l) := by
  obtain ⟨y, rfl⟩ := traceRad_eq_V h hz
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

/-- The generators are independent over `A`. -/
lemma Gel_indep {y y' : Fin C.n → A}
    (he : ∑ l, y l • Gel B C c l = ∑ l, y' l • Gel B C c l) : y = y' := by
  rw [← elt_V, ← elt_V] at he
  have h1 := congrArg (Matrix.mulVec (toMat c.Vi C.n)) (elt_injective (checkMaxAt_basis h) he)
  simp only [Matrix.mulVec_mulVec, hViV h, Matrix.one_mulVec] at h1
  funext l
  exact mul_left_cancel₀ (h_ne h l) (congrFun h1 l)

/-- `(p)` is radical: `s p + t p′ = 1` makes `p` squarefree. -/
lemma hrad : (Ideal.span {tp c.p}).IsRadical := by
  refine isRadical_iff_span_singleton.1 (Squarefree.isRadical (Polynomial.Separable.squarefree ?_))
  rw [Polynomial.separable_def]
  refine ⟨tp c.s, tp c.t, ?_⟩
  have := congrArg CPolynomial.toPoly (checkMaxAt_cert h).st
  rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this

/-- `p O` as an `A`-submodule. -/
noncomputable def pO : Submodule A (FF C) where
  carrier := {x | ∃ o ∈ ord (checkMaxAt_basis h), x = P * o}
  add_mem' := by
    rintro _ _ ⟨o, ho, rfl⟩ ⟨o', ho', rfl⟩; exact ⟨o + o', add_mem ho ho', by ring⟩
  zero_mem' := ⟨0, zero_mem _, by ring⟩
  smul_mem' := by
    rintro r _ ⟨o, ho, rfl⟩
    exact ⟨r • o, Subalgebra.smul_mem _ ho r, by rw [Algebra.smul_def, Algebra.smul_def]; ring⟩

lemma vecL_foldl (l : List ℕ) (acc : List (Poly K)) :
    vecL B C (l.foldl (fun acc j => cmul c C.n acc (Glist c C.n j)) acc) =
      vecL B C acc * (l.map fun j => Gel B C c j).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, vecL_cmul (checkMaxAt_basis h), List.map_cons, List.prod_cons, mul_assoc]; rfl

omit h in
lemma vecL_nilC4 : vecL B C [] = 0 := by simp [vecL, lget]

omit h in
lemma vecL_eq_of_leqN' {u v : List (Poly K)} (he : leqN C.n u v = true) : vecL B C u = vecL B C v := by
  simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at he
  simp only [vecL]
  exact Finset.sum_congr rfl fun i _ => by rw [he.1.1 i i.2]

omit h in
lemma getD_mem' {α : Type*} {L : List α} {i : ℕ} (hi : i < L.length) (d : α) : L.getD i d ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

omit h in
lemma vecL_laddC4 (u v : List (Poly K)) : vecL B C (ladd u v) = vecL B C u + vecL B C v := by
  simp only [vecL, lget_ladd, CPolynomial.toPoly_add, add_smul, Finset.sum_add_distrib]

omit h in
lemma vecL_lscaleC4 (a : Poly K) (u : List (Poly K)) : vecL B C (lscale a u) = tp a • vecL B C u := by
  simp only [vecL, lget_lscale, CPolynomial.toPoly_mul, mul_smul, Finset.smul_sum]

omit h in
lemma vecL_foldl_sumC4 (L' : List (List (Poly K))) (wt : List (Poly K)) (m : ℕ) :
    vecL B C ((List.range m).foldl (fun acc t => ladd acc (lscale (lget wt t) (L'.getD t []))) []) =
      ∑ t ∈ Finset.range m, tp (lget wt t) • vecL B C (L'.getD t []) := by
  induction m with
  | zero => simp [vecL_nilC4]
  | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, vecL_laddC4,
      vecL_lscaleC4, ih, Finset.sum_range_succ]

/-- The `A`-span of the elements of a chain level. -/
noncomputable def lvlSpan (L : List (List (Poly K))) : Submodule A (FF C) :=
  Submodule.span A {z | ∃ v ∈ L, z = vecL B C v}

/-- (c4′), first part: a product of `j + 1` generators lies in the span of level `j + 1`. -/
lemma prod_G_lvl : ∀ j < c.k, ∀ σ : Fin (j + 1) → Fin C.n,
    ∏ t, Gel B C c (σ t) ∈
      lvlSpan (B := B) (C := C) (chLevel c.ch ((List.range C.n).map fun j => Glist c C.n j) j) := by
  have hch := (checkMaxAt_cert h).c4
  simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hch
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hstep⟩, -⟩ := hch
  set Gs := (List.range C.n).map fun j => Glist c C.n j with hGs
  have hGa : ∀ a : Fin C.n, Gs.getD a [] = Glist c C.n a := fun a => by
    simp [hGs, List.getD_eq_getElem?_getD, a.2]
  intro j
  induction j with
  | zero =>
    intro _ σ
    rw [Fin.prod_univ_one]
    refine Submodule.subset_span ⟨Gs.getD (σ 0) [], ?_, ?_⟩
    · simp only [chLevel]
      exact getD_mem' (by simp [hGs, (σ 0).2]) _
    · rw [hGa]; rfl
  | succ j ih =>
    intro hj σ
    rw [Fin.prod_univ_succ]
    have htail := ih (by omega) (fun t => σ t.succ)
    -- multiplication by `Gel a` maps level `j + 1` into level `j + 2`
    have key : ∀ z ∈ lvlSpan (B := B) (C := C) (chLevel c.ch Gs j),
        Gel B C c (σ 0) * z ∈ lvlSpan (B := B) (C := C) (chLevel c.ch Gs (j + 1)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨v, hv, rfl⟩ := hz
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hv
        have hs := hstep j (by omega) (σ 0) (σ 0).2 b hb
        have hv' : (chLevel c.ch Gs j)[b] = (chLevel c.ch Gs j).getD b [] := by
          simp [List.getD_eq_getElem?_getD, hb]
        rw [hv', show Gel B C c (σ 0) = vecL B C (Gs.getD (σ 0) []) by rw [hGa]; rfl,
          ← vecL_cmul (checkMaxAt_basis h), vecL_eq_of_leqN' hs.2, vecL_foldl_sumC4]
        refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨(chLevel c.ch Gs (j + 1)).getD t [], ?_, rfl⟩
        exact getD_mem' (Finset.mem_range.1 ht) _
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    exact key _ htail

/-- (c4′): every `k`-fold product of generators is in `p O`. -/
lemma prod_G (σ : Fin c.k → Fin C.n) : ∏ j, Gel B C c (σ j) ∈ pO h := by
  have hch := (checkMaxAt_cert h).c4
  simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hch
  obtain ⟨⟨⟨⟨hk1, -⟩, -⟩, -⟩, hlast⟩ := hch
  have hk : c.k - 1 + 1 = c.k := by omega
  have := prod_G_lvl h (c.k - 1) (by omega) (fun t => σ (Fin.cast hk t))
  rw [Fin.prod_congr' (fun j => Gel B C c (σ j)) hk] at this
  refine (Submodule.span_le.2 ?_) this
  rintro _ ⟨v, hv, rfl⟩
  have hv' := hlast v hv
  exact vecL_dvd h v fun x hx => hv'.2 x hx

lemma Gel_mem (l : ℕ) : Gel B C c l ∈ ord (checkMaxAt_basis h) := vecL_mem (checkMaxAt_basis h) _

/-- Each generator lies in the trace radical (its `k`-th power is in `p O`). -/
lemma Gel_traceRad (l : Fin C.n) : Gel B C c l ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p) := by
  obtain ⟨o, ho, he⟩ := prod_G h fun _ => l
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  refine ⟨Gel_mem h l, fun w => ?_⟩
  exact TraceRad.trace_mem_of_pow_mem (bO (checkMaxAt_basis h)) (hrad h) (z := ⟨_, Gel_mem h l⟩) (o := ⟨o, ho⟩)
    (m := c.k) (by apply Subtype.ext; simpa using he) w

/-- The hypothesis `hk` of `Maximal.mem_of_local`. -/
lemma hk (f : Fin c.k → FF C) (hf : ∀ j, f j ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p)) :
    ∃ o ∈ ord (checkMaxAt_basis h), ∏ j, f j = P * o := by
  have := Bridge.prod_mem_of_gen (fun l : Fin C.n => Gel B C c l) (pO h) c.k 1
    (fun σ => by rw [one_mul]; exact prod_G h σ) f (fun j => traceRad_sub h (hf j))
  rw [one_mul] at this
  exact this

end Local

/-! ## Injectivity from (c5) -/

section Inj

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K} {c : MaxCert K}
  (h : checkMaxAt C B c = true)
include h

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K
local notation "P" => algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly c.p)

/-- The multiplication witnesses `Cw` as polynomials. -/
noncomputable def Cw' (c : MaxCert K) (j m l : ℕ) : A := tp (lget ((c.Cw.getD j []).getD m []) l)

omit h in
lemma vecL_eq_of_leqN {u v : List (Poly K)} (he : leqN C.n u v = true) : vecL B C u = vecL B C v := by
  simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at he
  simp only [vecL]
  exact Finset.sum_congr rfl fun i _ => by rw [he.1.1 i i.2]

omit h in
lemma vecL_unit (m : Fin C.n) :
    vecL B C ((List.range C.n).map fun t => if t = (m : ℕ) then (1 : (Poly K)) else 0) = bv B C m := by
  simp only [vecL]
  rw [Finset.sum_eq_single m]
  · simp [lget, m.2, CPolynomial.toPoly_one]
  · intro i _ hi
    have : (i : ℕ) ≠ m := fun e => hi (Fin.ext e)
    simp [lget, i.2, this, CPolynomial.toPoly_zero]
  · simp

lemma bv_mul_Gel (j m : Fin C.n) :
    bv B C m * Gel B C c j = ∑ l : Fin C.n, Cw' c j m l • Gel B C c l := by
  have e := vecL_eq_of_leqN (B := B) ((checkMaxAt_cert h).cw j j.2 m m.2)
  rw [vecL_cmul (checkMaxAt_basis h), vecL_unit] at e
  rw [Gel, e, vecL_eq_elt, ← elt_V]
  congr 1; funext r
  simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
    Option.map_some, Option.getD_some]
  rw [toPoly_list_sum, List.map_map, list_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, CPolynomial.toPoly_mul, toMat,
    Matrix.of_apply, Cw', lget, List.getD_eq_getElem?_getD]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma hPsi : toMatR c.Psi C.n (C.n * C.n) * toMatR (PhiL c C.n) (C.n * C.n) C.n =
    1 + tp c.p • toMat c.R C.n := by
  have := toMatR_eq_of_meq (checkMaxAt_cert h).psi
  rwa [toMatR_mmul, toMatR_idpR] at this

/-- The hypothesis `hinj` of `Maximal.mem_of_local`. -/
lemma hinj (o : FF C) (ho : o ∈ ord (checkMaxAt_basis h))
    (hyp : ∀ i ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p),
      ∃ i' ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p), o * i = P * i') :
    ∃ o' ∈ ord (checkMaxAt_basis h), o = P * o' := by
  have hn : 0 < C.n := by have := (checkMaxAt_order h).valid.2; omega
  obtain ⟨x, rfl⟩ := (mem_ord_iff (checkMaxAt_basis h) o).1 ho
  have key : ∀ j l : Fin C.n, tp c.p ∣ ∑ m, x m * Cw' c j m l := by
    intro j
    obtain ⟨i', hi', he⟩ := hyp _ (Gel_traceRad h j)
    obtain ⟨y, rfl⟩ := traceRad_eq_V h hi'
    have h1 : elt B C x * Gel B C c j =
        ∑ l : Fin C.n, (∑ m : Fin C.n, x m * Cw' c j m l) • Gel B C c l := by
      rw [elt, Finset.sum_mul]
      simp_rw [smul_mul_assoc, bv_mul_Gel h, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
    have h2 : P * ∑ l : Fin C.n, y l • Gel B C c l =
        ∑ l : Fin C.n, (tp c.p * y l) • Gel B C c l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [mul_smul, Algebra.smul_def (tp c.p)]
    have := Gel_indep h ((h1.symm.trans he).trans h2)
    exact fun l => ⟨y l, congrFun this l⟩
  have hPhi : Bridge.InP (tp c.p) (Matrix.mulVec (toMatR (PhiL c C.n) (C.n * C.n) C.n) x) := by
    intro jl
    have hj : (jl : ℕ) / C.n < C.n := Nat.div_lt_of_lt_mul jl.2
    have hl : (jl : ℕ) % C.n < C.n := Nat.mod_lt _ hn
    have := key ⟨_, hj⟩ ⟨_, hl⟩
    simp only [Matrix.mulVec, dotProduct, toMatR, Matrix.of_apply]
    simp only [Cw'] at this
    obtain ⟨q, hq⟩ := this
    refine ⟨q, ?_⟩
    rw [← hq]
    exact Finset.sum_congr rfl fun m _ => by rw [mget_PhiL c C.n jl m jl.2 m.2]; exact mul_comm _ _
  have hx := Bridge.inj_of_psi _ _ _ (hPsi h) x hPhi
  choose q hq using hx
  refine ⟨elt B C q, elt_mem (checkMaxAt_basis h) q, ?_⟩
  rw [← elt_smul]; exact congrArg _ (funext hq)

end Inj

/-! ## S3 and S4 -/

section Statements

variable (C : Curve K) [Nontrivial (FF C)]

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

lemma bv_mem {B : OrderBasis K} {c : MaxCert K} (h : checkMaxAt C B c = true) (i : Fin C.n) :
    bv B C i ∈ ord (checkMaxAt_basis h) :=
  Submodule.subset_span (Set.mem_range_self i)

/-- **S3 (G1).** Local maximality: an integral element that a power of `p` brings into the span is
in the span. -/
theorem mem_span_of_checkMaxAt (B : OrderBasis K) (c : MaxCert K) (h : checkMaxAt C B c = true)
    (z : FF C) (hz : IsIntegral (Polynomial K) z)
    (hk : ∃ k : ℕ, (CPolynomial.toPoly c.p) ^ k • z ∈ B.spanR C) : z ∈ B.spanR C := by
  rw [← ord_toSubmodule (checkMaxAt_basis h), Subalgebra.mem_toSubmodule]
  obtain ⟨m, hm⟩ := hk
  rw [← ord_toSubmodule (checkMaxAt_basis h), Subalgebra.mem_toSubmodule, Algebra.smul_def, map_pow] at hm
  have cf := checkMaxAt_cert h
  exact Maximal.mem_of_local (ord (checkMaxAt_basis h)) (bO (checkMaxAt_basis h)) (bK (checkMaxAt_basis h)) (fun i => by rw [bK_apply, bO_apply])
    (tp c.p) (tp c.a) (tp c.a₂) (tp c.w) (tp c.al') (tp c.be') c.e c.k (p_ne_zero h)
    (by rw [discr_bK (checkMaxAt_basis h), cf.disc, CPolynomial.toPoly_mul])
    (by rw [← CPolynomial.toPoly_mul, cf.aa, CPolynomial.toPoly_pow])
    (by rw [← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_add, cf.cop,
      CPolynomial.toPoly_one])
    (hrad h) (Risch.GC.KR.hk h) (hinj h) z hz ⟨m, hm⟩

/-- **S4 (G1).** Global maximality: the span is the integral closure of `ℚ[x]`. -/
theorem span_eq_integralClosure_red' (B : OrderBasis K) (c : MaxCert K) (h : checkMax C B c = true) :
    B.spanR C = (integralClosure (Polynomial K) (FF C)).toSubmodule := by
  simp only [checkMax, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h, hw0⟩, hw⟩ := h
  have cf := checkMaxAt_cert h
  have : Module.Finite A (ord (checkMaxAt_basis h)) := Module.Finite.of_basis (bO (checkMaxAt_basis h))
  have hOint : ∀ x ∈ ord (checkMaxAt_basis h), IsIntegral A x := fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := A) (⟨x, hx⟩ : ord (checkMaxAt_basis h))).map (ord (checkMaxAt_basis h)).val
  apply le_antisymm
  · rw [← ord_toSubmodule (checkMaxAt_basis h)]
    intro z hz
    exact hOint z hz
  · intro z hz
    have hz' : IsIntegral A z := hz
    refine mem_span_of_checkMaxAt C B c h z hz' ⟨c.e, ?_⟩
    rw [← ord_toSubmodule (checkMaxAt_basis h), Subalgebra.mem_toSubmodule]
    have hBint : ∀ i, IsIntegral A (bK (checkMaxAt_basis h) i) := fun i => by
      rw [bK_apply]; exact hOint _ (bv_mem C h i)
    -- the discriminant is `a·w ≠ 0` (ADR 0065 C1, D-C1-4: no separability or characteristic assumption)
    have hd : Algebra.discr (RatFunc K) (bK (checkMaxAt_basis h)) ≠ 0 := by
      rw [discr_bK (checkMaxAt_basis h), cf.disc, CPolynomial.toPoly_mul]
      refine (map_ne_zero_iff _ (IsFractionRing.injective A (RatFunc K))).mpr (mul_ne_zero ?_ ?_)
      · intro ha
        have := congrArg CPolynomial.toPoly cf.aa
        rw [CPolynomial.toPoly_mul, ha, zero_mul, CPolynomial.toPoly_pow] at this
        exact p_ne_zero h (pow_eq_zero_iff'.mp this.symm).1
      · intro h0; apply hw; exact CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])
    have hmem := DiscBound.discr_smul_mem_span (bK (checkMaxAt_basis h)) hd hBint hz'
    have hspan : Submodule.span A (Set.range (bK (checkMaxAt_basis h))) ≤ Subalgebra.toSubmodule (ord (checkMaxAt_basis h)) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [bK_apply]; exact bv_mem C h i
    have h1 : algebraMap A (FF C) (tp c.a * tp c.w) * z ∈ ord (checkMaxAt_basis h) := by
      have := hspan hmem
      rwa [discr_bK (checkMaxAt_basis h), cf.disc, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        CPolynomial.toPoly_mul, Subalgebra.mem_toSubmodule] at this
    -- `w` is a nonzero constant
    set w0 := (tp c.w).coeff 0 with hw0def
    have hwC : tp c.w = Polynomial.C w0 :=
      Polynomial.eq_C_of_natDegree_eq_zero (by rw [CPolynomial.toPoly_natDegree]; exact hw0)
    have hw00 : w0 ≠ 0 := by
      intro h0
      apply hw
      apply CPolynomial.toPoly_injective
      rw [hwC, h0, map_zero, CPolynomial.toPoly_zero]
    have hu : algebraMap A (FF C) (Polynomial.C w0⁻¹) * algebraMap A (FF C) (Polynomial.C w0) = 1 := by
      rw [← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hw00, Polynomial.C_1, map_one]
    have h2 : algebraMap A (FF C) (tp c.a) * z ∈ ord (checkMaxAt_basis h) := by
      have := (ord (checkMaxAt_basis h)).mul_mem ((ord (checkMaxAt_basis h)).algebraMap_mem (Polynomial.C w0⁻¹)) h1
      convert this using 1
      rw [hwC, map_mul]
      linear_combination (-(algebraMap A (FF C) (tp c.a) * z)) * hu
    have : CPolynomial.toPoly c.p ^ c.e • z =
        algebraMap A (FF C) (tp c.a₂) * (algebraMap A (FF C) (tp c.a) * z) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm (tp c.a₂), ← CPolynomial.toPoly_mul,
        cf.aa, CPolynomial.toPoly_pow]
    rw [this]
    exact (ord (checkMaxAt_basis h)).mul_mem ((ord (checkMaxAt_basis h)).algebraMap_mem _) h2

end Statements

/-- **L2 (ADR 0065 D-C1-3, signed off).** `checkMax` is sound for `FF C = AdjoinRoot C.toPolyK` with **no
irreducibility assumed**: the `K[x]`-span of `elemR` is the integral closure of `K[x]`. -/
theorem span_eq_integralClosure_red (C : Curve K) (B : OrderBasis K) (c : MaxCert K)
    (h : checkMax C B c = true) :
    B.spanR C = (integralClosure (Polynomial K) (FF C)).toSubmodule := by
  have hv : C.Valid = true := by
    simp only [checkMax, checkMaxAt, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have := nontrivial_FF C hv.2 (by omega)
  exact span_eq_integralClosure_red' C B c h

/-- In the field case `elemR` is `OrderBasis.elem` (so `spanR` is `OrderBasis.span`). -/
theorem elemR_eq_elem (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) :
    B.elemR C = B.elem C := by
  funext j
  rw [OrderBasis.elemR, OrderBasis.elem, map_inv₀]

theorem spanR_eq_span (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) :
    B.spanR C = B.span C := by
  rw [OrderBasis.spanR, OrderBasis.span, elemR_eq_elem]



end Risch.GC.KR

import Risch.GK.C4.Value

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S1/S2, the polynomial step (§15.3)

Ported from `Risch/GC/C4/PolyC.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

Over an algebraically closed `Ck` of characteristic 0, with `V` monic:
* `matZ α`: the matrix `Z·V′(α)·I − M_A(α)` over `Ck[Z]`; `PC = Π_{V(α)=0} det(matZ α)`;
* `rFinC_map`: the sampled value `rFinC z` is `PC(z)` (`resGE_eq`, `resultant_eq_prod_eval`);
* `resFinC_map`: `R_fin` maps to `PC / lc(PC)`, so **the roots of `R_fin` in `Ck` are those of `PC`**.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding PC PC_deg det_matZ eval_det_inner matZ matZ_eq rFinC_map resFinC_map resFinC_root_iff


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt
open Risch.GC hiding hinj toMat toPoly_mdet

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

/-- `Z·V′(α)·I − M_A(α)` over `Ck[Z]`. -/
noncomputable def matZ (n : ℕ) (c : MaxCert K) (r : BElt K) (α : Ck) : Matrix (Fin n) (Fin n) Ck[X] :=
  Matrix.of fun i j => (if i = j then Polynomial.C (Polynomial.aeval α (derivative (tp r.d))) * X else 0) -
    Polynomial.C (Polynomial.aeval α (tp (mget (multMat c n r.c) i j)))

/-- `PC = Π_{V(α)=0} det(Z·V′(α)·I − M_A(α))`. -/
noncomputable def PC (n : ℕ) (c : MaxCert K) (r : BElt K) : Ck[X] :=
  ((((tp r.d).map (algebraMap K Ck)).roots).map fun α => (matZ n c r α).det).prod

/-- The inner determinant, evaluated at `x = α`, is `det(matZ α)` evaluated at `z`. -/
lemma eval_det_inner (n : ℕ) (c : MaxCert K) (r : BElt K) (z : K) (α : Ck) :
    ((tp (mdet ((List.range n).map fun i => (List.range n).map fun j =>
      (if i = j then pCK z * CPolynomial.derivative r.d else 0) - mget (multMat c n r.c) i j) n)).map
        (algebraMap K Ck)).eval α = ((matZ n c r α).det).eval (algebraMap K Ck z) := by
  rw [toPoly_mdet, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, RingHom.map_det,
    ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, toMat, Matrix.of_apply, matZ, mget,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2,
    Option.map_some, Option.getD_some, Polynomial.coe_evalRingHom, Polynomial.coe_eval₂RingHom]
  by_cases h : i = j
  · subst h
    simp only [if_true, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly,
      CPolynomial.derivative_toPoly, eval₂_sub, eval₂_mul, eval₂_C, eval_sub, eval_mul, eval_C, eval_X,
      Polynomial.aeval_def]
    ring
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp only [h, h', if_false, CPolynomial.toPoly_sub, CPolynomial.toPoly_zero, eval₂_sub, eval₂_zero,
      eval_sub, eval_zero, eval_C, Polynomial.aeval_def]

/-- **`rFinC z = PC(z)`** over `Ck`, for `V` monic. -/
theorem rFinC_map (n : ℕ) (c : MaxCert K) (r : BElt K) (hVm : (tp r.d).Monic) (z : K) :
    algebraMap K Ck (rFinC n c r z) = (PC (Ck := Ck) n c r).eval (algebraMap K Ck z) := by
  set N := mdet ((List.range n).map fun i => (List.range n).map fun j =>
    (if i = j then pCK z * CPolynomial.derivative r.d else 0) - mget (multMat c n r.c) i j) n
  have hc : ∀ p : (Poly K), p.coeff = (tp p).coeff := fun p => funext (CPolynomial.coeff_toPoly p)
  rw [rFinC, hc, hc, resGE_eq, ← Polynomial.resultant_map_map]
  have hdV : r.d.natDegree = ((tp r.d).map (algebraMap K Ck)).natDegree := by
    rw [hVm.natDegree_map, CPolynomial.natDegree_toPoly]
  have key := Polynomial.resultant_eq_prod_eval ((tp r.d).map (algebraMap K Ck)) ((tp N).map (algebraMap K Ck))
    N.natDegree (by rw [natDegree_map, CPolynomial.natDegree_toPoly]) (IsAlgClosed.splits _)
  rw [(hVm.map _).leadingCoeff, one_pow, one_mul] at key
  rw [hdV, key, PC, Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  exact eval_det_inner n c r z α

/-- `matZ α = V′(α) • charmatrix(V′(α)⁻¹ • M_A(α))`. -/
lemma matZ_eq (n : ℕ) (c : MaxCert K) (r : BElt K) (α : Ck) (hs : Polynomial.aeval α (derivative (tp r.d)) ≠ 0) :
    matZ n c r α = Polynomial.C (Polynomial.aeval α (derivative (tp r.d))) •
      Matrix.charmatrix ((Polynomial.aeval α (derivative (tp r.d)))⁻¹ •
        Matrix.of fun i j : Fin n => Polynomial.aeval α (tp (mget (multMat c n r.c) i j))) := by
  ext i j
  simp only [matZ, Matrix.of_apply, Matrix.smul_apply, Matrix.charmatrix_apply, smul_eq_mul,
    Matrix.diagonal_apply, Matrix.smul_of]
  by_cases h : i = j
  · subst h
    simp only [if_true, mul_sub, ← Polynomial.C_mul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hs]
  · simp only [h, if_false, zero_sub, mul_neg, ← Polynomial.C_mul, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hs]

lemma det_matZ (n : ℕ) (c : MaxCert K) (r : BElt K) (α : Ck) (hs : Polynomial.aeval α (derivative (tp r.d)) ≠ 0) :
    (matZ n c r α).det.natDegree = n ∧
      (matZ n c r α).det.leadingCoeff = (Polynomial.aeval α (derivative (tp r.d))) ^ n := by
  classical
  rw [matZ_eq n c r α hs, Matrix.det_smul, Fintype.card_fin, ← Matrix.charpoly, ← Polynomial.C_pow]
  set M := (Polynomial.aeval α (derivative (tp r.d)))⁻¹ •
    Matrix.of fun i j : Fin n => Polynomial.aeval α (tp (mget (multMat c n r.c) i j))
  have hm := Matrix.charpoly_monic M
  have hd := Matrix.charpoly_natDegree_eq_dim M
  rw [Fintype.card_fin] at hd
  have hs' : (Polynomial.aeval α (derivative (tp r.d))) ^ n ≠ 0 := pow_ne_zero _ hs
  refine ⟨by rw [Polynomial.natDegree_C_mul hs', hd], by rw [Polynomial.leadingCoeff_C_mul_of_isUnit
    (isUnit_iff_ne_zero.2 hs'), hm.leadingCoeff, mul_one]⟩

/-- `PC` has degree `n·deg V` and is nonzero, for `V` separable. -/
lemma PC_deg (n : ℕ) (c : MaxCert K) (r : BElt K) (hVs : (tp r.d).Separable) (hVm : (tp r.d).Monic) :
    (PC (Ck := Ck) n c r).natDegree = n * r.d.natDegree ∧ (PC (Ck := Ck) n c r).leadingCoeff ≠ 0 := by
  classical
  have hs : ∀ α ∈ ((tp r.d).map (algebraMap K Ck)).roots, Polynomial.aeval α (derivative (tp r.d)) ≠ 0 := by
    intro α hα
    refine hVs.aeval_derivative_ne_zero ?_
    rw [Polynomial.mem_roots (hVm.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hα
    exact hα
  have h0 : (0 : Ck[X]) ∉ (((tp r.d).map (algebraMap K Ck)).roots.map fun α => (matZ n c r α).det) := by
    intro h
    obtain ⟨α, hα, h0⟩ := Multiset.mem_map.1 h
    have := (det_matZ n c r α (hs α hα)).2
    rw [h0, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero n (hs α hα) this.symm
  refine ⟨?_, ?_⟩
  · rw [PC, Polynomial.natDegree_multiset_prod _ h0, Multiset.map_map]
    rw [Multiset.map_congr rfl (f := Polynomial.natDegree ∘ fun α => (matZ n c r α).det) (g := fun _ => n)
      fun α hα => (det_matZ n c r α (hs α hα)).1, Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul, IsAlgClosed.card_roots_eq_natDegree, hVm.natDegree_map,
      CPolynomial.natDegree_toPoly, mul_comm]
  · rw [PC, Polynomial.leadingCoeff_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨α, hα, h0⟩ := Multiset.mem_map.1 h
    simp only [Function.comp_apply, (det_matZ n c r α (hs α hα)).2] at h0
    exact pow_ne_zero n (hs α hα) h0

/-- **`R_fin` over `Ck`** is `PC` made monic (`V` monic and separable). -/
theorem resFinC_map (n : ℕ) (c : MaxCert K) (r : BElt K) (hVs : (tp r.d).Separable) (hVm : (tp r.d).Monic) :
    (tp (resFinC n c r)).map (algebraMap K Ck) =
      Polynomial.C ((PC (Ck := Ck) n c r).leadingCoeff)⁻¹ * PC (Ck := Ck) n c r := by
  classical
  obtain ⟨hPd, hPl⟩ := PC_deg (Ck := Ck) n c r hVs hVm
  set D := n * r.d.natDegree
  have hinj : Set.InjOn (fun i : ℕ => (i : K)) (Finset.range (D + 1)) := fun a _ b _ h => Nat.cast_injective h
  set I := Lagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : K)) (fun i => rFinC n c r (i : K))
  have hI : tp (CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : K))
      (fun i => rFinC n c r (i : K))) = I := CompPoly.CPolynomial.CLagrange.cinterpolate_eq_interpolate
  have hIdeg : I.degree < (D + 1 : ℕ) := by
    have := Lagrange.degree_interpolate_lt (s := Finset.range (D + 1)) (v := fun i : ℕ => (i : K))
      (fun i => rFinC n c r (i : K)) hinj
    rwa [Finset.card_range] at this
  have hQ : I.map (algebraMap K Ck) = PC (Ck := Ck) n c r := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq ((Finset.range (D + 1)).image fun i : ℕ => (i : Ck))
      ?_ fun x hx => ?_
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · rw [degree_map]; exact hIdeg
      · rw [degree_eq_natDegree (fun h => hPl (by rw [h, leadingCoeff_zero])), hPd]
        exact_mod_cast Nat.lt_succ_self D
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Polynomial.eval_natCast_map, Lagrange.eval_interpolate_at_node _ hinj hi]
      have := rFinC_map (Ck := Ck) n c r hVm (i : K)
      rw [map_natCast] at this
      exact this
  rw [resFinC, CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly, hI, Polynomial.map_mul, Polynomial.map_C, hQ,
    CPolynomial.leadingCoeff_toPoly, hI, map_inv₀, ← Polynomial.leadingCoeff_map_of_injective
      (algebraMap K Ck).injective, hQ]

/-- The roots of `R_fin` in `Ck` are those of `PC`. -/
theorem resFinC_root_iff (n : ℕ) (c : MaxCert K) (r : BElt K) (hVs : (tp r.d).Separable) (hVm : (tp r.d).Monic)
    (z : Ck) : Polynomial.aeval z (tp (resFinC n c r)) = 0 ↔ (PC (Ck := Ck) n c r).eval z = 0 := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, resFinC_map n c r hVs hVm, Polynomial.eval_mul,
    Polynomial.eval_C, mul_eq_zero, or_iff_right (inv_ne_zero (PC_deg (Ck := Ck) n c r hVs hVm).2)]

end Risch.GK.C4

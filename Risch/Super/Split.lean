import Risch.Super.Liouville
import Risch.Hyp.Split

/-!
# ADR 0019 S3: H4′, the eigen-splitting

**H4′** (`hasElementaryIntegral_comp_iff`, signed off): on a checked curve, `Σ_{k<n} a_k·y^k` has an
elementary integral iff every component `a_k·y^k`, `k = 1 … n−1`, has one; with and without new
constants.
- `σ_ω : y ↦ ω·y` (`ωⁿ = 1`) is a differential automorphism of `L` fixing `C(x)` (S2); a Liouville
  form of `f` maps to one of `σ_ω f`, so each component `(1/n)·Σ_j ζ^{−jk}·σ_{ζ^j} f` has one;
- the rational component `a₀ ∈ C(x)` always has a Liouville form in `L` (ADR 0011's R3, as
  stage 2a's `hasLF_psi`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.RT Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SupInput}

/-- **The rational part** (ADR 0011's R3, stage 2a's `hasLF_psi` for this realization): every
`r ∈ C(x)` has a Liouville form in `L`. -/
lemma SupRealization.hasLF_psi (R : SupRealization inp C L)
    (r : RatFunc C) : HasLF L (R.psi r) := by
  classical
  obtain ⟨g, h, hr, hsq, -, -⟩ := exists_hermite_aux r.denom r.denom_ne_zero r.num
  rw [RatFunc.num_div_denom] at hr
  set D := h.denom
  have hD0 : D ≠ 0 := h.denom_ne_zero
  set A := h.num % D
  set q := h.num / D
  have hh : h = algebraMap C[X] (RatFunc C) q + algebraMap C[X] (RatFunc C) A /
      algebraMap C[X] (RatFunc C) D := by
    have hDι := RatFunc.algebraMap_ne_zero hD0
    have e := RatFunc.num_div_denom h
    rw [show h.num = D * q + A from (EuclideanDomain.div_add_mod h.num D).symm, map_add,
      map_mul] at e
    rw [← e]
    change _ / algebraMap C[X] (RatFunc C) D = _
    field_simp
  -- the log part: `A/D = Σ a·G_a′/G_a` over the algebraically closed `C`
  have hlog : ∃ s : Finset C, algebraMap C[X] (RatFunc C) A / algebraMap C[X] (RatFunc C) D =
      ∑ a ∈ s, RatFunc.C a * (algebraMap C[X] (RatFunc C) (derivative (logArg A D a)) /
        algebraMap C[X] (RatFunc C) (logArg A D a)) := by
    by_cases hA0 : A = 0
    · exact ⟨∅, by rw [hA0, map_zero, zero_div, Finset.sum_empty]⟩
    have hdeg : A.natDegree < D.natDegree :=
      natDegree_lt_natDegree hA0 (EuclideanDomain.mod_lt _ hD0)
    have hcop : IsCoprime A D := by
      have := (RatFunc.isCoprime_num_denom h).add_mul_left_left (-(h.num / D))
      rwa [show h.num + D * -(h.num / D) = A by
        show _ = h.num % D
        rw [EuclideanDomain.mod_eq_sub_mul_div]; ring] at this
    have hR0 : rtResultantMath A D ≠ 0 :=
      rtResultantMath_ne_zero hD0 (EuclideanDomain.mod_lt _ hD0) hcop
    refine ⟨(rtResultantMath A D).roots.toFinset, rt_identity hD0 hsq hdeg _ fun r' hr' => ?_⟩
    obtain ⟨a, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C)
      (K := AlgebraicClosure C)).2 r'
    refine ⟨a, ?_, rfl⟩
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply,
      map_eq_zero_iff _ (algebraMap C _).injective, Polynomial.coe_aeval_eq_eval] at hr'
    rw [Multiset.mem_toFinset, mem_roots hR0]
    exact hr'
  obtain ⟨s, hs⟩ := hlog
  obtain ⟨Q, hQ⟩ := exists_derivative_eq q
  have hrr : r = ratDeriv (g + algebraMap C[X] (RatFunc C) Q) +
      ∑ a ∈ s, RatFunc.C a * (ratDeriv (algebraMap C[X] (RatFunc C) (logArg A D a)) /
        algebraMap C[X] (RatFunc C) (logArg A D a)) := by
    rw [hr, hh, hs, ratDeriv_add, ratDeriv_algebraMap, hQ, add_assoc]
    congr 2
    apply Finset.sum_congr rfl; intro a _; rw [ratDeriv_algebraMap]
  set e := s.equivFin
  refine ⟨Fin s.card, inferInstance, fun i => algebraMap C L (e.symm i), fun i => R.const _,
    fun i => R.psi (algebraMap C[X] (RatFunc C) (logArg A D (e.symm i))),
    R.psi (g + algebraMap C[X] (RatFunc C) Q), ?_⟩
  rw [hrr, map_add, R.psi_deriv, add_comm, map_sum]
  congr 1
  rw [← Finset.sum_coe_sort s]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  simp only [Equiv.symm_apply_apply]
  rw [map_mul, R.psi_C, map_div₀, ← R.psi_deriv]
  rfl


lemma hasLF_zero : HasLF L 0 :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => by simp, fun _ => 1, 0, by simp⟩

lemma hasLF_sum {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, HasLF L (f i)) :
    HasLF L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasLF_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section Sig

variable {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)
include hc

lemma ne_zero_of_pow_eq_one {ω : C} (hω : ω ^ inp.n = 1) : ω ≠ 0 := by
  rintro rfl; rw [zero_pow (by have := n_ge hc; omega)] at hω; exact zero_ne_one hω

lemma inv_pow_eq_one {ω : C} (hω : ω ^ inp.n = 1) : ω⁻¹ ^ inp.n = 1 := by
  rw [inv_pow, hω, inv_one]

lemma SupRealization.sig_sig_inv (ω : C) (hω : ω ^ inp.n = 1) (z : L) :
    R.sig hc ω hω (R.sig hc ω⁻¹ (inv_pow_eq_one hc hω) z) = z := by
  have h := R.ringHom_ext hc (f := (R.sig hc ω hω).comp (R.sig hc ω⁻¹ (inv_pow_eq_one hc hω)))
    (g := RingHom.id L) (fun a => by simp [R.sig_psi]) (by
      rw [RingHom.comp_apply, R.sig_y, map_mul, R.sig_algebraMap, R.sig_y, RingHom.id_apply,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (ne_zero_of_pow_eq_one hc hω), map_one, one_mul])
  exact congrArg (fun φ : L →+* L => φ z) h

/-- `σ_ω` as a ring automorphism. -/
noncomputable def SupRealization.sigEquiv (ω : C) (hω : ω ^ inp.n = 1) : L ≃+* L where
  toFun := R.sig hc ω hω
  invFun := R.sig hc ω⁻¹ (inv_pow_eq_one hc hω)
  left_inv z := by
    have := R.sig_sig_inv hc ω⁻¹ (inv_pow_eq_one hc hω) z
    simp only [inv_inv] at this
    exact this
  right_inv z := R.sig_sig_inv hc ω hω z
  map_mul' := map_mul _
  map_add' := map_add _

end Sig

/-- **H4′** (ADR 0019, signed off; the eigen-splitting). On a checked curve, `Σ_{k<n} a_k·y^k` has
an elementary integral iff every component `a_k·y^k`, `k = 1 … n−1`, has one; with and without new
constants. (The proof uses `y ↦ ζ·y`, `ζ ∈ C` a primitive `n`-th root of unity.) -/
theorem hasElementaryIntegral_comp_iff {inp : SupInput} {c : SupCert}
    (hc : checkCurve inp c = true) (R : SupRealization inp C L) (a : List (Lvl 0)) :
    (HasElementaryIntegral L ((List.range inp.n).map fun k => R.ev (a.getD k 0) * R.y ^ k).sum ↔
      ∀ k ∈ ks inp, HasElementaryIntegral L (R.ev (a.getD k 0) * R.y ^ k)) ∧
    (HasElementaryIntegralAnyConstants L
        ((List.range inp.n).map fun k => R.ev (a.getD k 0) * R.y ^ k).sum ↔
      ∀ k ∈ ks inp, HasElementaryIntegralAnyConstants L (R.ev (a.getD k 0) * R.y ^ k)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hn3 := n_ge hc
  have hks : ∀ k, k ∈ ks inp ↔ 1 ≤ k ∧ k < inp.n := fun k => by
    simp only [ks, List.mem_range'_1]; omega
  set g : ℕ → L := fun k => R.ev (a.getD k 0) * R.y ^ k
  set f := ((List.range inp.n).map g).sum
  have hf : f = ∑ k ∈ Finset.range inp.n, R.psi (iota (a.getD k 0)) * R.y ^ k := by
    simp only [f, g, list_sum_range, R.ev_eq]
  -- the coordinates of `f`
  have hco : ∀ k < inp.n, R.co hc f k = iota (a.getD k 0) :=
    R.decomp_unique hc ((R.decomp hc f).symm.trans hf)
  have key1 : HasLF L f → ∀ k ∈ ks inp, HasLF L (g k) := fun hF k hk => by
    have hk' := (hks k).mp hk
    have hσ : ∀ j : ℕ, ∀ hω : (zeta C inp.n ^ j) ^ inp.n = 1,
        HasLF L (R.sig hc (zeta C inp.n ^ j) hω f) := fun j hω =>
      liouvilleForm_map (R.sigEquiv hc _ hω) (fun z => R.sig_deriv hc _ hω z) hF
    have hS := hasLF_sum (Finset.range inp.n) _ fun j _ =>
      (hσ j (by rw [← pow_mul, mul_comm, pow_mul, (zeta_prim (by omega)).pow_eq_one,
        one_pow])).const_mul (k := algebraMap C L (zeta C inp.n ^ ((inp.n - k) * j))) (R.const _)
    rw [← R.proj_eq_sum hc f hk'.2, hco k hk'.2] at hS
    have hn0 : (inp.n : C) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 := hS.const_mul (k := algebraMap C L ((inp.n : C)⁻¹)) (R.const _)
    convert h2 using 1
    rw [← mul_assoc, ← map_natCast (algebraMap C L), ← map_mul, inv_mul_cancel₀ hn0, map_one,
      one_mul]
    simp only [g, R.ev_eq]
  have key2 : (∀ k ∈ ks inp, HasLF L (g k)) → HasLF L f := fun hg => by
    rw [hf]
    apply hasLF_sum
    intro k hk
    rw [Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, mul_one]; exact R.hasLF_psi _
    · have := hg k ((hks k).mpr ⟨hk0, hk⟩)
      simpa [g, R.ev_eq] using this
  constructor
  · exact ⟨fun h k hk => hasElementaryIntegral_of_hasLF (key1 (hasLF_of_hasElementaryIntegral h) k hk),
      fun h => hasElementaryIntegral_of_hasLF
        (key2 fun k hk => hasLF_of_hasElementaryIntegral (h k hk))⟩
  · exact ⟨fun h k hk => (hasElementaryIntegral_of_hasLF
        (key1 (liouville_anyConstants R.constantsAlgClosed h) k hk)).anyConstants,
      fun h => (hasElementaryIntegral_of_hasLF
        (key2 fun k hk => liouville_anyConstants R.constantsAlgClosed (h k hk))).anyConstants⟩

end Risch.Super

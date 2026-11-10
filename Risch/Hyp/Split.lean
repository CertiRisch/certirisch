import Risch.Hyp.Bound
import Risch.Rational.Hermite
import Risch.Rational.LogPart
import Risch.Rational.RothsteinTrager

/-!
# ADR 0011 S3: H4, the even part splits off

**H4** (`hasElementaryIntegral_odd_iff`, signed off): with a checked curve, `A + B·y` has an
elementary integral iff `B·y` does, with and without new constants.
- `σ : y ↦ −y` (`liftH`) is a differential automorphism of `L` fixing `C(x)`; a Liouville form of
  `f` maps to one of `σ f`, so the odd part `(f − σ f)/2` has one;
- the even part `A ∈ C(x)` always has a Liouville form in `L` (review R3): Hermite reduction over
  `C` (`exists_hermite_aux`) leaves a polynomial (a derivative) and `A/D` with `D` squarefree,
  and `rt_identity` (Bronstein SI-I Thm 2.4.1, p.47) writes `A/D = Σ a·G_a′/G_a` over the
  algebraically closed `C`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Risch.RT Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : HypInput}

/-- `f` has a Liouville form in `L` (the statement shape of `liouville`). -/
def HasLF (L : Type u) [Field L] [Differential L] (f : L) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (_ : ∀ i, (c i)′ = 0) (u : ι → L) (v : L),
    f = ∑ i, c i * Differential.logDeriv (u i) + v′

lemma HasLF.add {f g : L} (hf : HasLF L f) (hg : HasLF L g) : HasLF L (f + g) := by
  obtain ⟨ι, _, c, hc, u, v, rfl⟩ := hf
  obtain ⟨ι', _, c', hc', u', v', rfl⟩ := hg
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', fun i => by cases i <;> simp [hc, hc'],
    Sum.elim u u', v + v', ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Derivation.map_add]
  ring

lemma HasLF.const_mul {f k : L} (hk : k′ = 0) (hf : HasLF L f) : HasLF L (k * f) := by
  obtain ⟨ι, _, c, hc, u, v, rfl⟩ := hf
  refine ⟨ι, inferInstance, fun i => k * c i, fun i => by
    rw [Derivation.leibniz, hk, hc i, smul_zero, smul_zero, add_zero], u, k * v, ?_⟩
  rw [Derivation.leibniz, hk, smul_zero, add_zero, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _; ring

lemma hasLF_of_hasElementaryIntegral [CharZero L] {f : L} (h : HasElementaryIntegral L f) :
    HasLF L f := liouville h

lemma hasElementaryIntegral_of_hasLF [CharZero L] {f : L} (h : HasLF L f) :
    HasElementaryIntegral L f := hasElementaryIntegral_of_liouville h

/-! ## The even part -/

/-- Every polynomial over a field of characteristic 0 is a derivative. -/
lemma exists_derivative_eq {K : Type*} [Field K] [CharZero K] (q : K[X]) :
    ∃ Q : K[X], derivative Q = q := by
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.C (q.coeff i / (i + 1)) * X ^ (i + 1), ?_⟩
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [derivative_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
  congr 2
  push_cast
  field_simp

/-- **The even part** (review R3): every `r ∈ C(x)` has a Liouville form in `L`, from Hermite
reduction over `C` and the Rothstein–Trager identity over the algebraically closed `C`. -/
lemma hasLF_psi (R : HypRealization inp C L)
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

/-! ## `σ : y ↦ −y` -/

section Sigma

variable {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

/-- The conjugation `a + b·y ↦ a − b·y`. -/
noncomputable def HypRealization.sigma : L →+* L :=
  R.liftH hc R.psi (-R.y) (by rw [neg_sq, R.y_sq])

lemma HypRealization.sigma_psi (a : RatFunc C) : R.sigma hc (R.psi a) = R.psi a :=
  R.liftH_psi hc _ _ _ a

lemma HypRealization.sigma_y : R.sigma hc R.y = -R.y := R.liftH_y hc _ _ _

lemma HypRealization.sigma_sigma (z : L) : R.sigma hc (R.sigma hc z) = z := by
  rw [R.co_spec hc z]
  simp only [map_add, map_mul, R.sigma_psi, R.sigma_y, map_neg]
  ring

/-- `σ` commutes with the derivation. -/
lemma HypRealization.sigma_deriv (z : L) : R.sigma hc (z′) = (R.sigma hc z)′ := by
  rw [R.co_spec hc z]
  set a := (R.co hc z).1
  set b := (R.co hc z).2
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, R.sigma_psi,
    R.sigma_y, Derivation.map_neg, R.psi_deriv, R.y_deriv hc]
  ring

/-- `σ` as a ring automorphism. -/
noncomputable def HypRealization.sigmaEquiv : L ≃+* L where
  toFun := R.sigma hc
  invFun := R.sigma hc
  left_inv z := R.sigma_sigma hc z
  right_inv z := R.sigma_sigma hc z
  map_mul' := map_mul _
  map_add' := map_add _

end Sigma

/-! ## H4 -/

/-- **H4** (ADR 0011, signed off). The odd part decides: with a checked curve, `A + B·y` has an
elementary integral iff `B·y` does (the rational part always has one; `y ↦ −y` is a differential
automorphism). -/
theorem hasElementaryIntegral_odd_iff {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) :
    (HasElementaryIntegral L (R.ev inp.A + R.ev inp.B * R.y) ↔
      HasElementaryIntegral L (R.ev inp.B * R.y)) ∧
    (HasElementaryIntegralAnyConstants L (R.ev inp.A + R.ev inp.B * R.y) ↔
      HasElementaryIntegralAnyConstants L (R.ev inp.B * R.y)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hA : HasLF L (R.ev inp.A) := by rw [R.ev_eq]; exact hasLF_psi R _
  set f := R.ev inp.A + R.ev inp.B * R.y
  set g := R.ev inp.B * R.y
  have hσf : HypRealization.sigmaEquiv hc R f = R.ev inp.A - g := by
    change R.sigma hc f = _
    simp only [f, g, R.ev_eq, map_add, map_mul, R.sigma_psi, R.sigma_y]
    ring
  have key1 : HasLF L f → HasLF L g := fun hf => by
    have hσ : HasLF L (HypRealization.sigmaEquiv hc R f) :=
      liouvilleForm_map (HypRealization.sigmaEquiv hc R) (fun z => R.sigma_deriv hc z) hf
    rw [hσf] at hσ
    have hm := hσ.const_mul (k := -1) (by simp)
    have h2 := (hf.add hm).const_mul (k := algebraMap C L (1 / 2)) (R.const _)
    convert h2 using 1
    rw [map_div₀, map_one, map_ofNat]
    field_simp
    ring
  have key2 : HasLF L g → HasLF L f := fun hg => by
    have := hA.add hg
    simpa [f, g] using this
  constructor
  · exact ⟨fun h => hasElementaryIntegral_of_hasLF (key1 (hasLF_of_hasElementaryIntegral h)),
      fun h => hasElementaryIntegral_of_hasLF (key2 (hasLF_of_hasElementaryIntegral h))⟩
  · exact ⟨fun h => (hasElementaryIntegral_of_hasLF
        (key1 (liouville_anyConstants R.constantsAlgClosed h))).anyConstants,
      fun h => (hasElementaryIntegral_of_hasLF
        (key2 (liouville_anyConstants R.constantsAlgClosed h))).anyConstants⟩

end Risch.Hyp

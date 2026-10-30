import Risch.DifferentialAlgebra.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Specializing constants (ADR 0004, T14)

The algebra behind Bronstein Thm 5.5.2 (H7, `Risch/Monomial/AnyConstants.lean`).
`L` is a differential extension of `F`.

* `exists_const_dependence`, `eq_zero_of_sum_const_mul`: elements of `F`
  linearly independent over `Const(F)` stay independent over `Const(L)`
  (Bronstein Cor. 3.3.2, p.89). The proof is by induction on the support
  (normalize, differentiate, recurse), not by the Wronskian of Lemma 3.3.5.
* `exists_const_specialization`: **Bronstein Lemma 3.3.6** (p.89) for one
  equation and one inequation. If constants of `L` satisfy `h = 0`, `g ≠ 0`
  (`g, h ∈ F[X₁, …, Xₘ]`) and `Const(F)` is algebraically closed, then so do
  constants of `F`. The polynomials are split along a `Const(F)`-basis of the
  span of their coefficients (`basisComponent`), and the Nullstellensatz
  (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`) is applied over
  `Const(F)`.
* `mvCoeffDeriv`, `deriv_aeval_of_const`: at constants, evaluation commutes
  with the derivation through the coefficient derivation.
* `exists_liouville_form_of_const`: a Liouville identity whose data are
  quotients of polynomials in constants of `L` specializes to one over `F`
  (the core of the proof of Thm 5.5.2, p.145).
-/

namespace Risch

open scoped Differential

section Disjoint

variable {F L : Type*} [Field F] [Field L] [Differential F] [Differential L] [Algebra F L]
  [DifferentialAlgebra F L]

omit [Differential F] in
lemma deriv_div_eq_zero {K : Type*} [Field K] [Differential K] {x y : K} (hx : x′ = 0)
    (hy : y′ = 0) : (x / y)′ = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]
  simp

/-- A dependence over the constants of `L` among elements of `F` gives one
over the constants of `F` (Bronstein Cor. 3.3.2, p.89, proved by induction on
the support instead of by the Wronskian). -/
theorem exists_const_dependence {ι : Type*} [DecidableEq ι] (T : Finset ι) :
    ∀ (s : ι → F) (c : ι → L), (∀ i, (c i)′ = 0) → (∃ i ∈ T, c i ≠ 0) →
      ∑ i ∈ T, c i * algebraMap F L (s i) = 0 →
      ∃ d : ι → F, (∀ i, (d i)′ = 0) ∧ (∃ i ∈ T, d i ≠ 0) ∧ ∑ i ∈ T, d i * s i = 0 := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro s c hc ⟨i₀, hi₀, hci₀⟩ hsum
  by_cases hs : s i₀ = 0
  · refine ⟨fun i => if i = i₀ then 1 else 0, fun i => by dsimp only; split_ifs <;> simp,
      ⟨i₀, hi₀, by simp⟩, ?_⟩
    simp [hi₀, hs]
  set T' := T.erase i₀
  have hs' : algebraMap F L (s i₀) ≠ 0 := by simpa using hs
  -- normalize: `1 + Σ_{T'} c'ᵢ·tᵢ = 0`
  have hrel : 1 + ∑ i ∈ T', c i / c i₀ * algebraMap F L (s i / s i₀) = 0 := by
    rw [← Finset.add_sum_erase _ _ hi₀] at hsum
    have := congrArg (· / (c i₀ * algebraMap F L (s i₀))) hsum
    simp only [zero_div, add_div, Finset.sum_div] at this
    rw [div_self (mul_ne_zero hci₀ hs')] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_div₀]
    field_simp
  have hc' : ∀ i, (c i / c i₀)′ = 0 := fun i => deriv_div_eq_zero (hc i) (hc i₀)
  have hne : ∃ i ∈ T', c i / c i₀ ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_mul], add_zero] at hrel
    exact one_ne_zero hrel
  -- differentiate
  have hder : ∑ i ∈ T', c i / c i₀ * algebraMap F L (s i / s i₀)′ = 0 := by
    have := congrArg Differential.deriv hrel
    rw [Derivation.map_add, Derivation.map_one_eq_zero, zero_add, map_sum,
      Derivation.map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, hc', smul_zero, add_zero, smul_eq_mul, deriv_algebraMap, mul_comm]
  obtain ⟨d, hd, ⟨j, hj, hdj⟩, hdsum⟩ :=
    ih T' (Finset.erase_ssubset hi₀) (fun i => (s i / s i₀)′) _ hc' hne hder
  set e := ∑ i ∈ T', d i * (s i / s i₀)
  have he : e′ = 0 := by
    rw [map_sum, ← hdsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul, mul_comm]
  refine ⟨fun i => if i = i₀ then -e else d i, fun i => by dsimp only; split_ifs <;> simp [he, hd],
    ⟨j, Finset.mem_of_mem_erase hj, by simpa [Finset.ne_of_mem_erase hj] using hdj⟩, ?_⟩
  rw [← Finset.add_sum_erase _ _ hi₀, Finset.sum_congr rfl (g := fun i => d i * s i)
    fun i hi => by simp [Finset.ne_of_mem_erase hi]]
  simp only [↓reduceIte]
  have : ∑ i ∈ T', d i * s i = e * s i₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [this]
  ring

/-- Elements of `F` independent over `Const(F)` stay independent over
`Const(L)` (Bronstein Cor. 3.3.2, p.89). -/
theorem eq_zero_of_sum_const_mul {ι : Type*} [Fintype ι] {b : ι → F}
    (hb : LinearIndependent (Constants F) b) (c : ι → L) (hc : ∀ i, (c i)′ = 0)
    (h : ∑ i, c i * algebraMap F L (b i) = 0) (i : ι) : c i = 0 := by
  classical
  by_contra hci
  obtain ⟨d, hd, ⟨j, -, hdj⟩, hsum⟩ :=
    exists_const_dependence Finset.univ b c hc ⟨i, Finset.mem_univ _, hci⟩ h
  have := Fintype.linearIndependent_iff.mp hb (fun i => ⟨d i, hd i⟩) hsum j
  exact hdj (congrArg Subtype.val this)

end Disjoint

section Specialize

open MvPolynomial

variable {F : Type*} [Field F] [Differential F] {σ : Type*}

lemma repr_mk_zero {ι : Type*} {W : Submodule (Constants F) F}
    (B : Module.Basis ι (Constants F) W) (β : ι) (h : (0 : F) ∈ W) : B.repr ⟨0, h⟩ β = 0 := by
  rw [show (⟨0, h⟩ : W) = 0 from rfl, map_zero, Finsupp.zero_apply]

open Classical in
/-- The `β`-th component of `p` along a basis `B` of a `Const(F)`-subspace
`W ⊆ F` containing the coefficients of `p`. -/
noncomputable def basisComponent {ι : Type*} {W : Submodule (Constants F) F}
    (B : Module.Basis ι (Constants F) W) (β : ι) (p : MvPolynomial σ F) :
    MvPolynomial σ (Constants F) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange
    (fun c => if hc : c ∈ W then B.repr ⟨c, hc⟩ β else 0)
    (by simp only [Submodule.zero_mem, ↓reduceDIte]; exact repr_mk_zero B β _)
    (AddMonoidAlgebra.coeff p))

lemma coeff_basisComponent {ι : Type*} {W : Submodule (Constants F) F}
    (B : Module.Basis ι (Constants F) W) (β : ι) {p : MvPolynomial σ F} (d : σ →₀ ℕ)
    (hd : p.coeff d ∈ W) : (basisComponent B β p).coeff d = B.repr ⟨p.coeff d, hd⟩ β := by
  classical
  unfold basisComponent
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
  exact dite_eq_left_of_eq_true (eq_true hd)

/-- Evaluation splits along the basis. -/
lemma aeval_eq_sum_basisComponent {ι : Type*} [Fintype ι] {W : Submodule (Constants F) F}
    (B : Module.Basis ι (Constants F) W) {p : MvPolynomial σ F} (hW : ∀ d, p.coeff d ∈ W)
    {K : Type*} [CommRing K] [Algebra F K] (e : σ → K) :
    aeval e p = ∑ β, algebraMap F K (B β) *
      eval₂ ((algebraMap F K).comp (Constants F).subtype) e (basisComponent B β p) := by
  have hcomp : ∀ β, eval₂ ((algebraMap F K).comp (Constants F).subtype) e (basisComponent B β p) =
      ∑ d ∈ p.support, algebraMap F K (B.repr ⟨p.coeff d, hW d⟩ β) * ∏ j ∈ d.support, e j ^ d j := by
    intro β
    rw [eval₂_eq, Finset.sum_congr rfl fun d _ => by rw [coeff_basisComponent B β d (hW d)]]
    refine Finset.sum_subset (fun d hd => ?_) (fun d _ hd => ?_)
    · rw [mem_support_iff] at hd ⊢
      intro h0
      apply hd
      rw [coeff_basisComponent B β d (hW d)]
      simp only [h0]
      exact repr_mk_zero B β _
    · rw [notMem_support_iff, coeff_basisComponent B β d (hW d)] at hd
      simp [hd]
  have hsum : ∀ d, p.coeff d = ∑ β, (B β : F) * (B.repr ⟨p.coeff d, hW d⟩ β : F) := by
    intro d
    conv_lhs => rw [show p.coeff d = ((⟨p.coeff d, hW d⟩ : W) : F) from rfl,
      ← B.sum_repr ⟨p.coeff d, hW d⟩]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Submodule.coe_smul, Subfield.smul_def, smul_eq_mul, mul_comm]
  simp_rw [hcomp, Finset.mul_sum]
  rw [Finset.sum_comm, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show algebraMap F K (p.coeff d) = algebraMap F K (∑ β, (B β : F) *
    (B.repr ⟨p.coeff d, hW d⟩ β : F)) from congrArg _ (hsum d), map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_mul, mul_assoc]

variable {L : Type*} [Field L] [Differential L] [Algebra F L] [DifferentialAlgebra F L]

/-- **Bronstein Lemma 3.3.6** (p.89), for one equation and one inequation:
if constants of `L` satisfy `h = 0`, `g ≠ 0`, so do constants of `F`, when
`Const(F)` is algebraically closed. -/
theorem exists_const_specialization [Finite σ] [IsAlgClosed (Constants F)]
    (g h : MvPolynomial σ F) (a : σ → L) (ha : ∀ j, (a j)′ = 0) (hg : aeval a g ≠ 0)
    (hh : aeval a h = 0) : ∃ b : σ → F, (∀ j, (b j)′ = 0) ∧ aeval b g ≠ 0 ∧ aeval b h = 0 := by
  classical
  set C := Constants F
  set W : Submodule C F := Submodule.span C ↑(g.coeffs ∪ h.coeffs)
  have hWg : ∀ d, g.coeff d ∈ W := fun d => by
    by_cases h0 : g.coeff d = 0
    · rw [h0]; exact W.zero_mem
    · exact Submodule.subset_span (Finset.mem_union_left _ (coeff_mem_coeffs d h0))
  have hWh : ∀ d, h.coeff d ∈ W := fun d => by
    by_cases h0 : h.coeff d = 0
    · rw [h0]; exact W.zero_mem
    · exact Submodule.subset_span (Finset.mem_union_right _ (coeff_mem_coeffs d h0))
  have : FiniteDimensional C W := FiniteDimensional.span_finset C _
  set B := Module.finBasis C W
  have hB : LinearIndependent C fun β => (B β : F) := B.linearIndependent.map' W.subtype W.ker_subtype
  set φ : C →+* L := (algebraMap F L).comp C.subtype
  -- the components evaluate to constants of `L`
  have hconst : ∀ q : MvPolynomial σ C, (eval₂ φ a q)′ = 0 := fun q => by
    change eval₂ φ a q ∈ Constants L
    refine eval₂_mem (fun d _ => ?_) fun j => ha j
    change (algebraMap F L (q.coeff d : F))′ = 0
    rw [deriv_algebraMap, (q.coeff d).2, map_zero]
  -- 1. the components of `h` vanish at `a`
  have hcomp : ∀ β, eval₂ φ a (basisComponent B β h) = 0 := by
    intro β
    refine eq_zero_of_sum_const_mul hB (fun β => eval₂ φ a (basisComponent B β h))
      (fun β => hconst _) ?_ β
    rw [← hh, aeval_eq_sum_basisComponent B hWh]
    exact Finset.sum_congr rfl fun β _ => by rw [mul_comm]
  set I : Ideal (MvPolynomial σ C) := Ideal.span (Set.range fun β => basisComponent B β h)
  have hI : ∀ r ∈ I, eval₂ φ a r = 0 := by
    intro r hr
    have hle : I ≤ RingHom.ker (eval₂Hom φ a) := Ideal.span_le.mpr (by
      rintro _ ⟨β, rfl⟩
      exact hcomp β)
    exact hle hr
  -- evaluation at a point of `C^σ`
  have heval : ∀ (x : σ → C) (p : MvPolynomial σ F) (hW : ∀ d, p.coeff d ∈ W),
      aeval (fun j => (x j : F)) p = ∑ β, (B β : F) * (aeval x (basisComponent B β p) : F) := by
    intro x p hW
    rw [aeval_eq_sum_basisComponent B hW]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.algebraMap_self, RingHom.id_apply, aeval_eq_eval₂Hom, coe_eval₂Hom]
    change _ = _ * C.subtype (eval₂ (RingHom.id C) x _)
    rw [eval₂_comp_left]
    rfl
  -- 2. a point of the zero locus of `I` where `g ≠ 0`
  obtain ⟨x, hx, hgx⟩ : ∃ x ∈ zeroLocus C I, aeval (fun j => (x j : F)) g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hrad : ∀ β, basisComponent B β g ∈ I.radical := by
      intro β
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := C), mem_vanishingIdeal_iff]
      intro x hx
      have h0 := hcon x hx
      rw [heval x g hWg] at h0
      have h1 : ∑ β, aeval x (basisComponent B β g) • (B β : F) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Subfield.smul_def, smul_eq_mul, mul_comm]
      exact Fintype.linearIndependent_iff.mp hB _ h1 β
    apply hg
    rw [aeval_eq_sum_basisComponent B hWg]
    refine Finset.sum_eq_zero fun β _ => ?_
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hrad β)
    have := hI _ hn
    rw [eval₂_pow] at this
    rw [show eval₂ ((algebraMap F L).comp C.subtype) a (basisComponent B β g) = 0 from
      eq_zero_of_pow_eq_zero this, mul_zero]
  refine ⟨fun j => (x j : F), fun j => (x j).2, hgx, ?_⟩
  rw [heval x h hWh]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [(mem_zeroLocus_iff.mp hx) _ (Ideal.subset_span ⟨β, rfl⟩), ZeroMemClass.coe_zero,
    mul_zero]

end Specialize

section CoeffDeriv

open MvPolynomial

variable {F : Type*} [Field F] [Differential F] {σ : Type*}

/-- Differentiate the coefficients of `p` (Bronstein's `κ_D`, on several
variables). -/
noncomputable def mvCoeffDeriv (p : MvPolynomial σ F) : MvPolynomial σ F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun c => c′) (map_zero _) (AddMonoidAlgebra.coeff p))

lemma coeff_mvCoeffDeriv (p : MvPolynomial σ F) (d : σ →₀ ℕ) :
    (mvCoeffDeriv p).coeff d = (p.coeff d)′ := by
  unfold mvCoeffDeriv
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]

variable {K : Type*} [Field K] [Differential K] [Algebra F K] [DifferentialAlgebra F K]

/-- At constants, evaluation commutes with the derivation through `κ_D`. -/
lemma deriv_aeval_of_const (p : MvPolynomial σ F) {e : σ → K} (he : ∀ j, (e j)′ = 0) :
    (aeval e p)′ = aeval e (mvCoeffDeriv p) := by
  classical
  have hm : ∀ d : σ →₀ ℕ, (∏ j ∈ d.support, e j ^ d j)′ = 0 := fun d => by
    change _ ∈ Constants K
    exact prod_mem fun j _ => pow_mem (he j) _
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, map_sum, aeval_eq_eval₂Hom, coe_eval₂Hom,
    eval₂_eq]
  symm
  rw [Finset.sum_subset (s₁ := (mvCoeffDeriv p).support) (s₂ := p.support) (fun d hd => ?_)
    (fun d _ hd => ?_)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Derivation.leibniz, hm, smul_zero, zero_add, smul_eq_mul, deriv_algebraMap,
      coeff_mvCoeffDeriv, mul_comm]
  · rw [mem_support_iff, coeff_mvCoeffDeriv] at hd
    rw [mem_support_iff]
    intro h0
    exact hd (by rw [h0, Derivation.map_zero])
  · rw [notMem_support_iff, coeff_mvCoeffDeriv] at hd
    rw [coeff_mvCoeffDeriv, hd, map_zero, zero_mul]

end CoeffDeriv

section Transfer

open MvPolynomial

variable {F : Type*} [Field F] [Differential F] {σ : Type*}
variable {K : Type*} [Field K] [Differential K] [Algebra F K] [DifferentialAlgebra F K]

/-- The polynomial whose vanishing at constants `e` (with `P i`, `W` nonzero
there) is the Liouville identity
`f = Σ e(k i)·(P i)′/(P i) + (V/W)′`. -/
noncomputable def liouvillePoly {ι : Type*} [Fintype ι] [DecidableEq ι] (f : F) (k : ι → σ)
    (P : ι → MvPolynomial σ F) (V W : MvPolynomial σ F) : MvPolynomial σ F :=
  C f * (W ^ 2 * ∏ i, P i) -
    ∑ i, X (k i) * mvCoeffDeriv (P i) * W ^ 2 * ∏ j ∈ Finset.univ.erase i, P j -
    (mvCoeffDeriv V * W - V * mvCoeffDeriv W) * ∏ i, P i

lemma aeval_liouvillePoly {ι : Type*} [Fintype ι] [DecidableEq ι] (f : F) (k : ι → σ)
    (P : ι → MvPolynomial σ F) (V W : MvPolynomial σ F) {e : σ → K} (he : ∀ j, (e j)′ = 0)
    (hP : ∀ i, aeval e (P i) ≠ 0) (hW : aeval e W ≠ 0) :
    aeval e (liouvillePoly f k P V W) = aeval e (W ^ 2 * ∏ i, P i) *
      (algebraMap F K f - (∑ i, e (k i) * Differential.logDeriv (aeval e (P i)) +
        (aeval e V / aeval e W)′)) := by
  simp only [liouvillePoly, map_sub, map_mul, map_sum, map_pow, map_prod, aeval_C, aeval_X,
    ← deriv_aeval_of_const _ he]
  set w := aeval e W
  set v := aeval e V
  set p := fun i => aeval e (P i)
  have hprod : ∀ i, ∏ j, p j = p i * ∏ j ∈ Finset.univ.erase i, p j :=
    fun i => (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hsum : (w ^ 2 * ∏ i, p i) * ∑ i, e (k i) * Differential.logDeriv (p i) =
      ∑ i, e (k i) * (p i)′ * w ^ 2 * ∏ j ∈ Finset.univ.erase i, p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : p i ≠ 0 := hP i
    rw [Differential.logDeriv, hprod i]
    field_simp
  have hv : (w ^ 2 * ∏ i, p i) * (v / w)′ = ((v)′ * w - v * (w)′) * ∏ i, p i := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [mul_sub, mul_add, hsum, hv]
  ring

variable {L : Type*} [Field L] [Differential L] [Algebra F L] [DifferentialAlgebra F L]

/-- Specialize the constants of a Liouville identity from `L` to `F`
(the core of Bronstein Thm 5.5.2, p.145). -/
theorem exists_liouville_form_of_const [IsAlgClosed (Constants F)] [Finite σ] {ι : Type*}
    [Fintype ι] (f : F) (a : σ → L) (ha : ∀ j, (a j)′ = 0) (k : ι → σ)
    (P : ι → MvPolynomial σ F) (V W : MvPolynomial σ F) (hP : ∀ i, aeval a (P i) ≠ 0)
    (hW : aeval a W ≠ 0)
    (h : algebraMap F L f = ∑ i, a (k i) * Differential.logDeriv (aeval a (P i)) +
      (aeval a V / aeval a W)′) :
    ∃ (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′ := by
  classical
  have hN : aeval a (W ^ 2 * ∏ i, P i) ≠ 0 := by
    rw [map_mul, map_pow, map_prod]
    exact mul_ne_zero (pow_ne_zero _ hW) (Finset.prod_ne_zero_iff.mpr fun i _ => hP i)
  obtain ⟨b, hb, hbN, hbH⟩ := exists_const_specialization (W ^ 2 * ∏ i, P i)
    (liouvillePoly f k P V W) a ha hN (by
      rw [aeval_liouvillePoly f k P V W ha hP hW, ← h, sub_self, mul_zero])
  rw [map_mul, map_pow, map_prod] at hbN
  have hbW : aeval b W ≠ 0 := fun h0 => hbN (by rw [h0]; simp)
  have hbP : ∀ i, aeval b (P i) ≠ 0 := fun i h0 =>
    hbN (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])
  rw [aeval_liouvillePoly f k P V W hb hbP hbW, Algebra.algebraMap_self, RingHom.id_apply] at hbH
  refine ⟨fun i => b (k i), fun i => hb _, fun i => aeval b (P i), aeval b V / aeval b W, ?_⟩
  rw [map_mul, map_pow, map_prod] at hbH
  exact sub_eq_zero.mp ((mul_eq_zero.mp hbH).resolve_left hbN)

end Transfer

end Risch

import Risch.GK.C6c.SemLiouEmb
import Risch.Algebraic.Generic.GC.C6c.SemLiouDescA

/-!
# ADR 0065 GK group 5 (over a constant field `K`): S7, an antiderivative in `L` gives one in `FF C`

Ported from `Risch/GC/C6c/SemLiouDesc.lean` (`antideriv_descentC`) and `Risch/AlgC/M1/Descent.lean`
(`exists_decomp`), over `K` for `AlgRealK` through `phiK` (ADR 0065 §28.49–§28.52, route R). The functional is
`K`-linear (`λ : Ck →ₗ[K] K`, `λ(1) = 1`, a left inverse of `K → Ck`), and the decomposition is over a `K`-basis of
`Ck` (`exists_decompK`); the rest is the ℚ proof (the pole argument `exists_clear` is generic). Internal, unsigned.
The ℚ files are unchanged.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.Hyp
open Risch.GC.C6c (exists_clear)
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSLD (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-- A `K`-linear functional `λ : Ck → K` with `λ(1) = 1`. -/
lemma exists_lam_oneK (Ck : Type) [Field Ck] [Algebra K Ck] : ∃ lam : Ck →ₗ[K] K, lam 1 = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K Ck)
    (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective K Ck))
  refine ⟨g, ?_⟩
  have := LinearMap.congr_fun hg 1
  simpa using this

section Descent

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

local notation "tp" => CPolynomial.toPoly
local notation "ιC" => algebraMap Ck[X] (RatFunc Ck)

/-! ### `FF C`: polynomial coordinates over a common denominator -/

lemma exists_common_denom {κ : Type*} [Fintype κ] (r : κ → RatFunc K) :
    ∃ d : K[X], d ≠ 0 ∧ ∀ i, ∃ a : K[X], algebraMap K[X] (RatFunc K) d * r i = algebraMap K[X] (RatFunc K) a := by
  classical
  refine ⟨∏ i, (r i).denom, Finset.prod_ne_zero_iff.2 fun i _ => RatFunc.denom_ne_zero _,
    fun i => ⟨(r i).num * ∏ j ∈ Finset.univ.erase i, (r j).denom, ?_⟩⟩
  have hd : algebraMap K[X] (RatFunc K) (r i).denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (RatFunc.denom_ne_zero _)
  have key : algebraMap K[X] (RatFunc K) (r i).denom * r i = algebraMap K[X] (RatFunc K) (r i).num := by
    rw [mul_comm, ← eq_div_iff hd, RatFunc.num_div_denom]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_mul, mul_right_comm, key]

section Helpers

variable [Fact (Irreducible inp.C.toPolyK)]

local notation "ιA" => algebraMap K[X] (FF inp.C)

/-- **Polynomial coordinates in `FF C`** for a finite family, over one common denominator. -/
lemma ff_coords_fam (hC : CHypK inp.C) {ι : Type*} [Fintype ι] (u : ι → FF inp.C) :
    ∃ d : K[X], d ≠ 0 ∧ ∃ a : ι → Fin inp.C.n → K[X], ∀ i,
      ιA d * u i = ∑ k : Fin inp.C.n, ιA (a i k) * yF inp.C ^ (k : ℕ) := by
  classical
  set pb := AdjoinRoot.powerBasis' (Risch.GK.GCInt.monic_toPolyK inp.C)
  have hdim : pb.dim = inp.C.n := by
    rw [AdjoinRoot.powerBasis'_dim, Risch.GC.K.natDegree_toPolyK (C := inp.C) hC.hl]
  set r : ι × Fin inp.C.n → RatFunc K := fun ik => pb.basis.repr (u ik.1) (Fin.cast hdim.symm ik.2)
  obtain ⟨d, hd0, ha⟩ := exists_common_denom r
  choose a ha using ha
  refine ⟨d, hd0, fun i k => a (i, k), fun i => ?_⟩
  have hu : u i = ∑ k : Fin inp.C.n, r (i, k) • yF inp.C ^ (k : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr (u i)]
    rw [← (finCongr hdim).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
    rfl
  rw [hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF inp.C), ← map_mul,
    ha (i, k), ← IsScalarTower.algebraMap_apply]

/-! ### `L`: the basis `yᵏ` over `Ck(x)` -/

lemma natDegree_minpoly_y (hC : CHypK inp.C) (R : AlgRealK inp Ck L) :
    (minpoly R.Kx R.y).natDegree = inp.C.n := by
  rw [← minpoly.eq_of_irreducible_of_monic (fK_irreducible_K R hC) R.aeval_y_fK R.fK_monic, AlgRealK.fK,
    (Risch.GC.K.toPoly_monic inp.C).natDegree_map, Risch.GK.GCInt.toPoly_natDegree' inp.C]

/-- The basis `1, y, …, y^{n−1}` of `L` over `Ck(x)`. -/
lemma nonempty_fin_n (hC : CHypK inp.C) : Nonempty (Fin inp.C.n) := ⟨⟨0, by have := hC.hn; omega⟩⟩

noncomputable def yBasis (hC : CHypK inp.C) (R : AlgRealK inp Ck L) : Module.Basis (Fin inp.C.n) R.Kx L :=
  @basisOfLinearIndependentOfCardEqFinrank _ _ _ _ _ _ _ (nonempty_fin_n hC) _
    ((linearIndependent_pow R.y).comp (Fin.cast (natDegree_minpoly_y hC R).symm) (Fin.cast_injective _))
    (by rw [Fintype.card_fin, deg_K R hC])

lemma yBasis_apply (hC : CHypK inp.C) (R : AlgRealK inp Ck L) (k : Fin inp.C.n) :
    yBasis hC R k = R.y ^ (k : ℕ) := by
  have := nonempty_fin_n hC
  rw [yBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- **Coordinates in `L`**: every `v` is `Σ_k ψ(W_k)·yᵏ`. -/
lemma L_coords (hC : CHypK inp.C) (R : AlgRealK inp Ck L) (v : L) :
    ∃ W : Fin inp.C.n → RatFunc Ck, v = ∑ k, R.ψ (W k) * R.y ^ (k : ℕ) := by
  refine ⟨fun k => R.eψ.symm ((yBasis hC R).repr v k), ?_⟩
  conv_lhs => rw [← (yBasis hC R).sum_repr v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [yBasis_apply, Algebra.smul_def, ← AlgRealK.eψ_apply, RingEquiv.apply_symm_apply]
  rfl

/-- **Uniqueness of coordinates.** -/
lemma L_coords_unique (hC : CHypK inp.C) (R : AlgRealK inp Ck L) {a : Fin inp.C.n → RatFunc Ck}
    (h : ∑ k, R.ψ (a k) * R.y ^ (k : ℕ) = 0) : ∀ k, a k = 0 := by
  have hli := Fintype.linearIndependent_iff.1 (yBasis hC R).linearIndependent (fun k => R.eψ (a k)) (by
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [yBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply, AlgRealK.eψ_apply])
  intro k
  exact (map_eq_zero_iff _ R.eψ.injective).1 (hli k)

/-! ### The maps -/

lemma ψ_deriv_C (R : AlgRealK inp Ck L) (g : RatFunc Ck) : (R.ψ g)′ = R.ψ (ratDeriv g) := by
  rw [ratFunc_deriv_eq R.ψ (fun z => z′) (fun a b => Derivation.map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun c => by rw [R.ψ_C, R.const]), R.ψ_X, R.x_deriv, mul_one]

lemma embR_deriv (hC : CHypK inp.C) (R : AlgRealK inp Ck L) (z : FF inp.C) :
    phiK R hC (z′) = (phiK R hC z)′ := phiK_deriv R hC z

lemma embR_ιA_eq (hC : CHypK inp.C) (R : AlgRealK inp Ck L) (q : K[X]) :
    phiK R hC (ιA q) = R.ψ (ιC (q.map (algebraMap K Ck))) := by
  rw [phiK_alg, R.ψ_algebraMap, aeval_map_algebraMap]

lemma deriv_K_ff (hC : CHypK inp.C) (R : AlgRealK inp Ck L) (q : K) : (algebraMap K (FF inp.C) q)′ = 0 := by
  apply (phiK R hC).injective
  rw [embR_deriv hC R, phiK_K, map_zero, R.const]

lemma ιA_ne_zero {q : K[X]} (hq : q ≠ 0) : ιA q ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF inp.C)]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hq)

/-! ### Linear disjointness through a functional -/

/-- **A relation over `Ck` gives one over `ℚ` through any `ℚ`-linear `λ`.** -/
lemma lam_disjoint (hC : CHypK inp.C) (R : AlgRealK inp Ck L) (lam : Ck →ₗ[K] K) {ι : Type*} [Fintype ι]
    (γ : ι → Ck) (u : ι → FF inp.C) (h : ∑ i, algebraMap Ck L (γ i) * phiK R hC (u i) = 0) :
    ∑ i, algebraMap K (FF inp.C) (lam (γ i)) * u i = 0 := by
  classical
  obtain ⟨d, hd0, a, ha⟩ := ff_coords_fam hC u
  -- the coordinates of the relation vanish
  have h1 : ∑ k : Fin inp.C.n, R.ψ (ιC (∑ i, Polynomial.C (γ i) * (a i k).map (algebraMap K Ck))) *
      R.y ^ (k : ℕ) = 0 := by
    have e := congrArg (fun z => phiK R hC (ιA d) * z) h
    simp only [mul_zero, Finset.mul_sum] at e
    rw [← e]
    simp_rw [map_sum, Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← map_mul, ha i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, phiK_yF R hC, embR_ιA_eq hC R, R.ψ_algebraMap, aeval_C]
    ring
  have h2 := L_coords_unique hC R h1
  have h3 : ∀ k, ∑ i, Polynomial.C (lam (γ i)) * a i k = 0 := by
    intro k
    have hk := (map_eq_zero_iff _ (RatFunc.algebraMap_injective Ck)).1 (h2 k)
    ext m
    have hm := congrArg (fun p => Polynomial.coeff p m) hk
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at hm ⊢
    have := congrArg lam hm
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (γ i), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]
  apply (mul_right_injective₀ (ιA_ne_zero (inp := inp) hd0))
  simp only [mul_zero, Finset.mul_sum]
  calc ∑ i, ιA d * (algebraMap K (FF inp.C) (lam (γ i)) * u i)
      = ∑ i, ∑ k : Fin inp.C.n, ιA (Polynomial.C (lam (γ i)) * a i k) * yF inp.C ^ (k : ℕ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ha i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, ← mul_assoc, ← Polynomial.algebraMap_eq (R := K), ← IsScalarTower.algebraMap_apply]
    _ = ∑ k : Fin inp.C.n, ιA (∑ i, Polynomial.C (lam (γ i)) * a i k) * yF inp.C ^ (k : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum, Finset.sum_mul]
    _ = 0 := by simp [h3]

end Helpers

local notation "ιA" => algebraMap K[X] (FF inp.C)


/-- **The `K`-basis decomposition** (M1-S25-6 over `K`): `Σ bₖ(x) yᵏ` with `bₖ ∈ Ck[x]` is `Σⱼ βⱼ·wⱼ` with
`wⱼ ∈ K[x][y]` (through `phiK`). -/
lemma exists_decompK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) (R : AlgRealK inp Ck L)
    (b : Fin inp.C.n → Ck[X]) :
    ∃ (r : ℕ) (β : Fin r → Ck) (c : Fin r → Fin inp.C.n → K[X]),
      ∑ k, aeval R.x (b k) * R.y ^ (k : ℕ) = ∑ j, algebraMap Ck L (β j) *
        phiK R hC (∑ k, algebraMap (RatFunc K) (FF inp.C) (algebraMap K[X] (RatFunc K) (c j k)) *
          yF inp.C ^ (k : ℕ)) := by
  classical
  set hb := Module.Basis.ofVectorSpace K Ck
  set supp : Finset (Module.Basis.ofVectorSpaceIndex K Ck) := Finset.univ.biUnion fun k =>
    (b k).support.biUnion fun i => (hb.repr ((b k).coeff i)).support with hsupp
  set e : Fin supp.card ≃ supp := supp.equivFin.symm
  set β : Fin supp.card → Ck := fun j => hb (e j)
  set c : Fin supp.card → Fin inp.C.n → K[X] := fun j k =>
    ∑ i ∈ (b k).support, Polynomial.C (hb.repr ((b k).coeff i) (e j)) * X ^ i
  have hexp : ∀ k i, (b k).coeff i = ∑ j, (hb.repr ((b k).coeff i) (e j)) • β j := by
    intro k i
    by_cases hi : i ∈ (b k).support
    · conv_lhs => rw [← hb.linearCombination_repr ((b k).coeff i), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset _ (s := supp) ?_ (fun a r => r • hb a) (fun _ _ => zero_smul _ _)]
      · rw [← Finset.sum_coe_sort supp]
        exact (Equiv.sum_comp e (fun a : supp => (hb.repr ((b k).coeff i) a) • hb a)).symm
      · intro a ha
        exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, hi, ha⟩⟩
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero]; simp
  have hcc : ∀ j k m, (c j k).coeff m =
      if m ∈ (b k).support then hb.repr ((b k).coeff m) (e j) else 0 := by
    intro j k m
    simp only [c, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_ite_eq (b k).support m _
  have hbk : ∀ k, b k = ∑ j, Polynomial.C (β j) * (c j k).map (algebraMap K Ck) := by
    intro k
    ext m
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, hcc]
    by_cases hm : m ∈ (b k).support
    · conv_lhs => rw [hexp k m]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos hm, Algebra.smul_def]; ring
    · rw [Polynomial.notMem_support_iff.1 hm]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg hm, map_zero, mul_zero]
  refine ⟨supp.card, β, c, ?_⟩
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hbk k, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul (phiK R hC), map_pow, phiK_yF, ← IsScalarTower.algebraMap_apply, phiK_alg, map_mul (aeval R.x),
    aeval_C, aeval_map_algebraMap]
  ring

/-! ### S7 -/

/-- **C6c-6-S7 `antideriv_descentC`.** An element of `FF C` with an antiderivative in a realization has one in `FF C`
(`L` is spanned over the constants `Ck` by `FF C`, linearly disjoint over ℚ by C6-3's `deg_C`). -/
theorem antideriv_descentK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) (R : AlgRealK inp Ck L)
    (z : FF inp.C) (h : ∃ v : L, v′ = phiK R hC z) : ∃ w : FF inp.C, w′ = z := by
  classical
  obtain ⟨v, hv⟩ := h
  obtain ⟨W, hW⟩ := L_coords hC R v
  -- polynomial coordinates of `z` and of the `(yᵏ)′`, over one denominator `d`
  obtain ⟨d, hd0, a, ha⟩ := ff_coords_fam hC
    (fun i : Option (Fin inp.C.n) => i.elim z fun k => (yF inp.C ^ (k : ℕ))′)
  set Dp := d.map (algebraMap K Ck) with hDp
  set M : Fin inp.C.n → Fin inp.C.n → Ck[X] := fun k j => (a (some k) j).map (algebraMap K Ck) with hM
  set Zc : Fin inp.C.n → Ck[X] := fun j => (a none j).map (algebraMap K Ck) with hZ
  have hz : R.ψ (ιC Dp) * phiK R hC z = ∑ j, R.ψ (ιC (Zc j)) * R.y ^ (j : ℕ) := by
    have e := congrArg (phiK R hC) (ha none)
    rw [map_mul, embR_ιA_eq hC R] at e
    rw [show phiK R hC z = phiK R hC ((none : Option (Fin inp.C.n)).elim z fun k => (yF inp.C ^ (k : ℕ))′) from rfl,
      e, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, phiK_yF R hC, embR_ιA_eq hC R]
  have hyk : ∀ k : Fin inp.C.n, R.ψ (ιC Dp) * (R.y ^ (k : ℕ))′ = ∑ j, R.ψ (ιC (M k j)) * R.y ^ (j : ℕ) := by
    intro k
    have e := congrArg (phiK R hC) (ha (some k))
    rw [map_mul, embR_ιA_eq hC R] at e
    simp only [Option.elim_some] at e
    rw [embR_deriv hC R, map_pow, phiK_yF R hC] at e
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, phiK_yF R hC, embR_ιA_eq hC R]
  -- the equation of the coordinates
  have hode : ∀ j, ιC Dp * ratDeriv (W j) + ∑ k, W k * ιC (M k j) = ιC (Zc j) := by
    have hsum : ∑ j, R.ψ (ιC Dp * ratDeriv (W j) + ∑ k, W k * ιC (M k j) - ιC (Zc j)) * R.y ^ (j : ℕ) = 0 := by
      have e1 : R.ψ (ιC Dp) * v′ = ∑ j, R.ψ (ιC Dp * ratDeriv (W j) + ∑ k, W k * ιC (M k j)) * R.y ^ (j : ℕ) := by
        have hk : ∀ k : Fin inp.C.n, R.ψ (ιC Dp) * (R.ψ (W k) * R.y ^ (k : ℕ))′ =
            R.ψ (ιC Dp * ratDeriv (W k)) * R.y ^ (k : ℕ) + ∑ j, R.ψ (W k * ιC (M k j)) * R.y ^ (j : ℕ) := by
          intro k
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ψ_deriv_C]
          have h2 : R.ψ (ιC Dp) * (R.ψ (W k) * (R.y ^ (k : ℕ))′) =
              ∑ j, R.ψ (W k * ιC (M k j)) * R.y ^ (j : ℕ) := by
            rw [mul_left_comm, hyk k, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul]; ring
          rw [mul_add, h2, map_mul]; ring
        rw [hW, map_sum, Finset.mul_sum, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib,
          Finset.sum_comm (f := fun k j => R.ψ (W k * ιC (M k j)) * R.y ^ (j : ℕ)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, add_mul, map_sum, Finset.sum_mul]
      have e2 := hz
      rw [← hv] at e2
      rw [e1] at e2
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, e2, sub_self]
    intro j
    exact sub_eq_zero.1 (L_coords_unique hC R hsum j)
  -- a power of `D` clears the coordinates
  have hDp0 : Dp ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K Ck).injective).2 hd0
  obtain ⟨N, hP⟩ := exists_clear W Dp hDp0 M Zc hode
  choose P hP using hP
  obtain ⟨r, β, c, hdec⟩ := exists_decompK hC R P
  set e : Fin r → FF inp.C := fun j => ∑ k, algebraMap (RatFunc K) (FF inp.C) (algebraMap K[X] (RatFunc K) (c j k)) *
    yF inp.C ^ (k : ℕ) with he
  set δ : FF inp.C := ιA (d ^ N) with hδ
  have hδ0 : δ ≠ 0 := ιA_ne_zero (pow_ne_zero _ hd0)
  have hδL : phiK R hC δ = R.ψ (ιC (Dp ^ N)) := by
    rw [hδ, embR_ιA_eq hC R, Polynomial.map_pow]
  -- `v = Σ_j β_j·(e_j/δ)`
  have hvdec : v = ∑ j, algebraMap Ck L (β j) * phiK R hC (e j / δ) := by
    have hδne : phiK R hC δ ≠ 0 := (_root_.map_ne_zero _).2 hδ0
    apply mul_left_cancel₀ hδne
    rw [Finset.mul_sum]
    have e1 : phiK R hC δ * v = ∑ k, aeval R.x (P k) * R.y ^ (k : ℕ) := by
      rw [hδL, hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← map_mul, hP k, R.ψ_algebraMap]
    rw [e1, hdec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_div₀, mul_left_comm, mul_div_cancel₀ _ hδne]
  have hv' : v′ = ∑ j, algebraMap Ck L (β j) * phiK R hC ((e j / δ)′) := by
    rw [hvdec, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, R.const, smul_zero, add_zero, smul_eq_mul, embR_deriv hC R]
  -- a `K`-linear functional with `λ(1) = 1`
  obtain ⟨lam, hlam1⟩ := exists_lam_oneK (K := K) Ck
  have hrel := lam_disjoint hC R lam (fun i : Option (Fin r) => i.elim 1 fun j => -β j)
    (fun i : Option (Fin r) => i.elim z fun j => (e j / δ)′) (by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, map_one, one_mul, map_neg, neg_mul, Finset.sum_neg_distrib]
      rw [← hv, hv']
      exact add_neg_cancel _)
  rw [Fintype.sum_option] at hrel
  simp only [Option.elim_none, Option.elim_some, hlam1, map_one, one_mul, map_neg, neg_mul,
    Finset.sum_neg_distrib] at hrel
  refine ⟨∑ j, algebraMap K (FF inp.C) (lam (β j)) * (e j / δ), ?_⟩
  rw [map_sum]
  have hsum : ∑ j, (algebraMap K (FF inp.C) (lam (β j)) * (e j / δ))′ =
      ∑ j, algebraMap K (FF inp.C) (lam (β j)) * (e j / δ)′ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, deriv_K_ff hC R, smul_zero, add_zero, smul_eq_mul]
  rw [hsum]
  exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact hrel)).symm

end Descent

end Risch.GK.C6c

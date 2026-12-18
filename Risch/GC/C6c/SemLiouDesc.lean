import Risch.GC.C6c.SemLiouDescA

/-!
# ADR 0065 C6c-6: S7 `antideriv_descentC` (an antiderivative in `L` gives one in `FF C`)

Statement verbatim from the signed-off draft v2 (§28.19).

* `L` has the `Ck(x)`-basis `1, y, …, y^{n−1}` (`yBasis`; C6-3's `deg_C`), and `FF C` has polynomial coordinates
  after clearing one common denominator (`ff_coords_fam`).
* The coordinates `W` of an antiderivative `v` of `z` satisfy `D·W_j′ + Σ_k W_k·M_kj = Z_j` with polynomials over
  `ℚ`, so a power `δ = Dᴺ` clears them (`exists_clear`, the pole argument): `δ·v = Σ_k P_k(x) yᵏ` with `P_k ∈ Ck[x]`.
* M1's `exists_decomp` writes this as `Σ_j β_j·e_j` with `e_j ∈ FF C`; so `v′ = Σ_j β_j·(e_j/δ)′`.
* For a `ℚ`-linear `λ : Ck → ℚ` with `λ(1) = 1`, a relation `Σ γ_i·u_i = 0` (`u_i ∈ FF C`) gives
  `Σ λ(γ_i)·u_i = 0` (`lam_disjoint`: coordinates, then coefficients); applied to `z − Σ β_j (e_j/δ)′ = 0` it gives
  `z = (Σ_j λ(β_j)·e_j/δ)′`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.Hyp Risch.AlgC Risch.AlgC.M2
open scoped Differential Risch

section Descent

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "ιC" => algebraMap Ck[X] (RatFunc Ck)

local instance instFactMonicSD (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-! ### `FF C`: polynomial coordinates over a common denominator -/

lemma exists_common_denom {κ : Type*} [Fintype κ] (r : κ → RatFunc ℚ) :
    ∃ d : ℚ[X], d ≠ 0 ∧ ∀ i, ∃ a : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) d * r i = algebraMap ℚ[X] (RatFunc ℚ) a := by
  classical
  refine ⟨∏ i, (r i).denom, Finset.prod_ne_zero_iff.2 fun i _ => RatFunc.denom_ne_zero _,
    fun i => ⟨(r i).num * ∏ j ∈ Finset.univ.erase i, (r j).denom, ?_⟩⟩
  have hd : algebraMap ℚ[X] (RatFunc ℚ) (r i).denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 (RatFunc.denom_ne_zero _)
  have key : algebraMap ℚ[X] (RatFunc ℚ) (r i).denom * r i = algebraMap ℚ[X] (RatFunc ℚ) (r i).num := by
    rw [mul_comm, ← eq_div_iff hd, RatFunc.num_div_denom]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_mul, mul_right_comm, key]

section Helpers

variable [Fact (Irreducible inp.C.toPolyK)]

local notation "ιA" => algebraMap ℚ[X] (FF inp.C)

/-- **Polynomial coordinates in `FF C`** for a finite family, over one common denominator. -/
lemma ff_coords_fam (hC : CHyp inp.C) {ι : Type*} [Fintype ι] (u : ι → FF inp.C) :
    ∃ d : ℚ[X], d ≠ 0 ∧ ∃ a : ι → Fin inp.C.n → ℚ[X], ∀ i,
      ιA d * u i = ∑ k : Fin inp.C.n, ιA (a i k) * yF inp.C ^ (k : ℕ) := by
  classical
  set pb := AdjoinRoot.powerBasis' (Risch.GCInt.monic_toPolyK inp.C)
  have hdim : pb.dim = inp.C.n := by
    rw [AdjoinRoot.powerBasis'_dim, Risch.GC.natDegree_toPolyK inp.C hC.hl]
  set r : ι × Fin inp.C.n → RatFunc ℚ := fun ik => pb.basis.repr (u ik.1) (Fin.cast hdim.symm ik.2)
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
  rw [Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF inp.C), ← map_mul,
    ha (i, k), ← IsScalarTower.algebraMap_apply]

/-! ### `L`: the basis `yᵏ` over `Ck(x)` -/

lemma natDegree_minpoly_y (hC : CHyp inp.C) (R : AlgReal inp Ck L) :
    (minpoly R.Kx R.y).natDegree = inp.C.n := by
  rw [← minpoly.eq_of_irreducible_of_monic (fK_irreducible_C R hC) R.aeval_y_fK R.fK_monic, AlgReal.fK,
    (toPoly_monic' inp.C).natDegree_map, toPoly_natDegree']

/-- The basis `1, y, …, y^{n−1}` of `L` over `Ck(x)`. -/
lemma nonempty_fin_n (hC : CHyp inp.C) : Nonempty (Fin inp.C.n) := ⟨⟨0, by have := hC.hn; omega⟩⟩

noncomputable def yBasis (hC : CHyp inp.C) (R : AlgReal inp Ck L) : Module.Basis (Fin inp.C.n) R.Kx L :=
  @basisOfLinearIndependentOfCardEqFinrank _ _ _ _ _ _ _ (nonempty_fin_n hC) _
    ((linearIndependent_pow R.y).comp (Fin.cast (natDegree_minpoly_y hC R).symm) (Fin.cast_injective _))
    (by rw [Fintype.card_fin, deg_C R hC])

lemma yBasis_apply (hC : CHyp inp.C) (R : AlgReal inp Ck L) (k : Fin inp.C.n) :
    yBasis hC R k = R.y ^ (k : ℕ) := by
  have := nonempty_fin_n hC
  rw [yBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- **Coordinates in `L`**: every `v` is `Σ_k ψ(W_k)·yᵏ`. -/
lemma L_coords (hC : CHyp inp.C) (R : AlgReal inp Ck L) (v : L) :
    ∃ W : Fin inp.C.n → RatFunc Ck, v = ∑ k, R.ψ (W k) * R.y ^ (k : ℕ) := by
  refine ⟨fun k => R.eψ.symm ((yBasis hC R).repr v k), ?_⟩
  conv_lhs => rw [← (yBasis hC R).sum_repr v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [yBasis_apply, Algebra.smul_def, ← AlgReal.eψ_apply, RingEquiv.apply_symm_apply]
  rfl

/-- **Uniqueness of coordinates.** -/
lemma L_coords_unique (hC : CHyp inp.C) (R : AlgReal inp Ck L) {a : Fin inp.C.n → RatFunc Ck}
    (h : ∑ k, R.ψ (a k) * R.y ^ (k : ℕ) = 0) : ∀ k, a k = 0 := by
  have hli := Fintype.linearIndependent_iff.1 (yBasis hC R).linearIndependent (fun k => R.eψ (a k)) (by
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [yBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply, AlgReal.eψ_apply])
  intro k
  exact (map_eq_zero_iff _ R.eψ.injective).1 (hli k)

/-! ### The maps -/

lemma ψ_deriv_C (R : AlgReal inp Ck L) (g : RatFunc Ck) : (R.ψ g)′ = R.ψ (ratDeriv g) := by
  rw [ratFunc_deriv_eq R.ψ (fun z => z′) (fun a b => Derivation.map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun c => by rw [R.ψ_C, R.const]), R.ψ_X, R.x_deriv, mul_one]

lemma embR_eq_phiC_D (hC : CHyp inp.C) (R : AlgReal inp Ck L) : M1.embR R = phiC R hC :=
  ffHom_ext (by rw [M1.embR_x]; exact ((toGC R hC).toFF_xF).symm) (by rw [M1.embR_y, phiC_yF])

lemma embR_deriv (hC : CHyp inp.C) (R : AlgReal inp Ck L) (z : FF inp.C) :
    M1.embR R (z′) = (M1.embR R z)′ := by
  rw [embR_eq_phiC_D hC R, phiC_deriv]

lemma embR_ιA_eq (R : AlgReal inp Ck L) (q : ℚ[X]) :
    M1.embR R (ιA q) = R.ψ (ιC (q.map (algebraMap ℚ Ck))) := by
  rw [M1.embR_ιA, R.ψ_algebraMap, aeval_map_algebraMap]

lemma embR_rat (R : AlgReal inp Ck L) (q : ℚ) : M1.embR R (algebraMap ℚ (FF inp.C) q) = algebraMap ℚ L q :=
  RingHom.congr_fun (Subsingleton.elim ((M1.embR R).comp (algebraMap ℚ (FF inp.C))) (algebraMap ℚ L)) q

lemma deriv_rat_ff (hC : CHyp inp.C) (R : AlgReal inp Ck L) (q : ℚ) : (algebraMap ℚ (FF inp.C) q)′ = 0 := by
  apply (M1.embR R).injective
  rw [embR_deriv hC R, embR_rat, map_zero, eq_ratCast]
  exact deriv_ratCast_L q

lemma ιA_ne_zero {q : ℚ[X]} (hq : q ≠ 0) : ιA q ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF inp.C)]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 hq)

/-! ### Linear disjointness through a functional -/

/-- **A relation over `Ck` gives one over `ℚ` through any `ℚ`-linear `λ`.** -/
lemma lam_disjoint (hC : CHyp inp.C) (R : AlgReal inp Ck L) (lam : Ck →ₗ[ℚ] ℚ) {ι : Type*} [Fintype ι]
    (γ : ι → Ck) (u : ι → FF inp.C) (h : ∑ i, algebraMap Ck L (γ i) * M1.embR R (u i) = 0) :
    ∑ i, algebraMap ℚ (FF inp.C) (lam (γ i)) * u i = 0 := by
  classical
  obtain ⟨d, hd0, a, ha⟩ := ff_coords_fam hC u
  -- the coordinates of the relation vanish
  have h1 : ∑ k : Fin inp.C.n, R.ψ (ιC (∑ i, Polynomial.C (γ i) * (a i k).map (algebraMap ℚ Ck))) *
      R.y ^ (k : ℕ) = 0 := by
    have e := congrArg (fun z => M1.embR R (ιA d) * z) h
    simp only [mul_zero, Finset.mul_sum] at e
    rw [← e]
    simp_rw [map_sum, Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← map_mul, ha i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, M1.embR_y, embR_ιA_eq, R.ψ_algebraMap, aeval_C]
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
  calc ∑ i, ιA d * (algebraMap ℚ (FF inp.C) (lam (γ i)) * u i)
      = ∑ i, ∑ k : Fin inp.C.n, ιA (Polynomial.C (lam (γ i)) * a i k) * yF inp.C ^ (k : ℕ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ha i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, ← mul_assoc, ← Polynomial.algebraMap_eq (R := ℚ), ← IsScalarTower.algebraMap_apply]
    _ = ∑ k : Fin inp.C.n, ιA (∑ i, Polynomial.C (lam (γ i)) * a i k) * yF inp.C ^ (k : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum, Finset.sum_mul]
    _ = 0 := by simp [h3]

end Helpers

local notation "ιA" => algebraMap ℚ[X] (FF inp.C)

/-! ### S7 -/

/-- **C6c-6-S7 `antideriv_descentC`.** An element of `FF C` with an antiderivative in a realization has one in `FF C`
(`L` is spanned over the constants `Ck` by `FF C`, linearly disjoint over ℚ by C6-3's `deg_C`). -/
theorem antideriv_descentC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) (R : AlgReal inp Ck L)
    (z : FF inp.C) (h : ∃ v : L, v′ = M1.embR R z) : ∃ w : FF inp.C, w′ = z := by
  classical
  obtain ⟨v, hv⟩ := h
  obtain ⟨W, hW⟩ := L_coords hC R v
  -- polynomial coordinates of `z` and of the `(yᵏ)′`, over one denominator `d`
  obtain ⟨d, hd0, a, ha⟩ := ff_coords_fam hC
    (fun i : Option (Fin inp.C.n) => i.elim z fun k => (yF inp.C ^ (k : ℕ))′)
  set Dp := d.map (algebraMap ℚ Ck) with hDp
  set M : Fin inp.C.n → Fin inp.C.n → Ck[X] := fun k j => (a (some k) j).map (algebraMap ℚ Ck) with hM
  set Zc : Fin inp.C.n → Ck[X] := fun j => (a none j).map (algebraMap ℚ Ck) with hZ
  have hz : R.ψ (ιC Dp) * M1.embR R z = ∑ j, R.ψ (ιC (Zc j)) * R.y ^ (j : ℕ) := by
    have e := congrArg (M1.embR R) (ha none)
    rw [map_mul, embR_ιA_eq] at e
    rw [show M1.embR R z = M1.embR R ((none : Option (Fin inp.C.n)).elim z fun k => (yF inp.C ^ (k : ℕ))′) from rfl,
      e, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, M1.embR_y, embR_ιA_eq]
  have hyk : ∀ k : Fin inp.C.n, R.ψ (ιC Dp) * (R.y ^ (k : ℕ))′ = ∑ j, R.ψ (ιC (M k j)) * R.y ^ (j : ℕ) := by
    intro k
    have e := congrArg (M1.embR R) (ha (some k))
    rw [map_mul, embR_ιA_eq] at e
    simp only [Option.elim_some] at e
    rw [embR_deriv hC R, map_pow, M1.embR_y] at e
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, M1.embR_y, embR_ιA_eq]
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
  have hDp0 : Dp ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 hd0
  obtain ⟨N, hP⟩ := exists_clear W Dp hDp0 M Zc hode
  choose P hP using hP
  obtain ⟨r, β, hβ, c, hdec⟩ := M1.exists_decomp R P
  set e : Fin r → FF inp.C := fun j => ∑ k, algebraMap (RatFunc ℚ) (FF inp.C) (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) *
    yF inp.C ^ (k : ℕ) with he
  set δ : FF inp.C := ιA (d ^ N) with hδ
  have hδ0 : δ ≠ 0 := ιA_ne_zero (pow_ne_zero _ hd0)
  have hδL : M1.embR R δ = R.ψ (ιC (Dp ^ N)) := by
    rw [hδ, embR_ιA_eq, Polynomial.map_pow]
  -- `v = Σ_j β_j·(e_j/δ)`
  have hvdec : v = ∑ j, algebraMap Ck L (β j) * M1.embR R (e j / δ) := by
    have hδne : M1.embR R δ ≠ 0 := (_root_.map_ne_zero _).2 hδ0
    apply mul_left_cancel₀ hδne
    rw [Finset.mul_sum]
    have e1 : M1.embR R δ * v = ∑ k, aeval R.x (P k) * R.y ^ (k : ℕ) := by
      rw [hδL, hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← map_mul, hP k, R.ψ_algebraMap]
    rw [e1, hdec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_div₀, mul_left_comm, mul_div_cancel₀ _ hδne]
  have hv' : v′ = ∑ j, algebraMap Ck L (β j) * M1.embR R ((e j / δ)′) := by
    rw [hvdec, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, R.const, smul_zero, add_zero, smul_eq_mul, embR_deriv hC R]
  -- a functional with `λ(1) = 1`
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ Ck, φ 1 ≠ 0 := by
    by_contra hno
    push Not at hno
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ (1 : Ck)).1 hno)
  set lam : Ck →ₗ[ℚ] ℚ := (φ 1)⁻¹ • φ with hlam
  have hlam1 : lam 1 = 1 := by
    rw [hlam, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]
  have hrel := lam_disjoint hC R lam (fun i : Option (Fin r) => i.elim 1 fun j => -β j)
    (fun i : Option (Fin r) => i.elim z fun j => (e j / δ)′) (by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, map_one, one_mul, map_neg, neg_mul, Finset.sum_neg_distrib]
      rw [← hv, hv']
      exact add_neg_cancel _)
  rw [Fintype.sum_option] at hrel
  simp only [Option.elim_none, Option.elim_some, hlam1, map_one, one_mul, map_neg, neg_mul,
    Finset.sum_neg_distrib] at hrel
  refine ⟨∑ j, algebraMap ℚ (FF inp.C) (lam (β j)) * (e j / δ), ?_⟩
  rw [map_sum]
  have hsum : ∑ j, (algebraMap ℚ (FF inp.C) (lam (β j)) * (e j / δ))′ =
      ∑ j, algebraMap ℚ (FF inp.C) (lam (β j)) * (e j / δ)′ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, deriv_rat_ff hC R, smul_zero, add_zero, smul_eq_mul]
  rw [hsum]
  exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact hrel)).symm

end Descent

end Risch.GC.C6c

import Risch.Route.BridgeSq

/-!
# ADR 0017, T3: N7 for Sq (`routed_model_sq`)

The model: ADR 0016's `C(x, y₀, …, y_{k−1})` (`exists_sqRealization`), then the logarithms
`ℓᵢ` (`ℓᵢ′ = Pᵢ′/Pᵢ`) as `k` primitive monomials over it (`MonomialExt`), and the exp/log
structure from the family `(ℓᵢ/2, yᵢ)` (`ofFamilies`).

No new constants at each log step: `Pₘ′/Pₘ − Σ_{j<m} cⱼ·Pⱼ′/Pⱼ` (any constants `cⱼ`) is not a
derivative in `C(x, y)` (`SqRealization.not_deriv_comb`: its coordinate at `y_∅` would be a
derivative in `C(x)`, and the residue at a root of `Pₘ`, coprime to the other `Pⱼ`, is `1`:
`not_deriv_logDeriv_comb`), and adjoining a primitive keeps this for the later steps
(Rosenlicht's lemma: `v′ ∈ K` in `K(t)` gives `v = c·t + b`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.Sqrt Polynomial
open IsDedekindDomain WithZero
open scoped Differential

/-! ## The residue argument in `C(x)` -/

section Residue

variable {C : Type*} [Field C] [CharZero C]

/-- In `C(x)`, `pₘ′/pₘ − Σ cⱼ·pⱼ′/pⱼ` is not a derivative when `pₘ` is not constant and coprime to
every `pⱼ` (the residue at a root of `pₘ`). -/
theorem not_deriv_logDeriv_comb {m : ℕ} (pm : C[X]) (hpm : ¬ IsUnit pm) (hpm0 : pm ≠ 0)
    (pj : Fin m → C[X]) (hcop : ∀ j, IsCoprime pm (pj j)) (hj0 : ∀ j, pj j ≠ 0)
    (c : Fin m → C) (r : RatFunc C) :
    ratDeriv r ≠ ratDeriv (algebraMap C[X] (RatFunc C) pm) / algebraMap C[X] (RatFunc C) pm -
      ∑ j, RatFunc.C (c j) *
        (ratDeriv (algebraMap C[X] (RatFunc C) (pj j)) / algebraMap C[X] (RatFunc C) (pj j)) := by
  intro h
  let _ : Differential C := ⟨0⟩
  have hnc : ModelNoNewConstants (Polynomial.C (1 : C)) :=
    modelNoNewConstants_of_primitive (1 : C) (fun y h => one_ne_zero (h.symm.trans rfl))
  set φ := algebraMap C[X] (RatFunc C)
  set Δ := monomialDerivation (φ (Polynomial.C 1)) with hΔdef
  have hΔ : ∀ z, Δ z = ratDeriv z := by
    intro z
    rw [hΔdef, Polynomial.C_1, map_one, monomialDerivation_apply, ← ratDeriv_eq_monomialDeriv]
  have hΔ' : ∀ z, monomialDerivation (algebraMap C[X] (RatFunc C) (Polynomial.C 1)) z =
      ratDeriv z := hΔ
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hpm hpm0
  have hn := not_dvd_implicitDeriv_of_primitive (1 : C) hnc hq
  set ν := valuationAt hq
  have hpm0' : φ pm ≠ 0 := RatFunc.algebraMap_ne_zero hpm0
  have hpj0' : ∀ j, φ (pj j) ≠ 0 := fun j => RatFunc.algebraMap_ne_zero (hj0 j)
  -- `r` has no pole at `q`
  have hr : ν r ≤ 1 := by
    refine valuation_le_one_of_eq hq hn (0 : C)
      (fun x : Option (Fin m) => x.elim (-1) c) (fun x => x.elim (φ pm) (fun j => φ (pj j))) r ?_
    rw [Fintype.sum_option, map_zero]
    simp only [Option.elim, hΔ']
    simp only [RatFunc.algebraMap_eq_C, map_neg, map_one]
    rw [h]; ring
  have hΔr : ν (ratDeriv r) ≤ 1 := by
    rw [← hΔ]; exact valuation_deriv_le_one hq _ hr
  -- the order `e ≥ 1` of `pₘ` at `q`
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hq hpm0'
  have he0 : e ≠ 0 := by
    rintro rfl
    have hlt : ν (φ pm) < 1 := (valuation_algebraMap_lt_one_iff hq pm).mpr hqd
    rw [he, neg_zero, exp_zero] at hlt
    exact lt_irrefl _ hlt
  have hA := valuation_logDeriv_sub_le_one hq (Polynomial.C 1) hpm0' he
  -- the `pⱼ` have no zero at `q`
  have hj : ∀ j, ν (ratDeriv (φ (pj j)) / φ (pj j)) ≤ 1 := by
    intro j
    have hqj : ¬ q ∣ pj j := fun hd =>
      hq.not_isUnit ((hcop j).isUnit_of_dvd' hqd hd)
    have h1 : ν (φ (pj j)) = 1 := (valuation_algebraMap_eq_one_iff hq _).mpr hqj
    rw [map_div₀, h1, div_one, ← hΔ]
    exact valuation_deriv_le_one hq _ h1.le
  -- so `e·q′/q` has no pole at `q`
  have hkey : ν ((e : RatFunc C) * (Δ (φ q) / φ q)) ≤ 1 := by
    have heq : (e : RatFunc C) * (Δ (φ q) / φ q) =
        (ratDeriv r + ∑ j, RatFunc.C (c j) * (ratDeriv (φ (pj j)) / φ (pj j))) -
          (Δ (φ pm) / φ pm - (e : RatFunc C) * (Δ (φ q) / φ q)) := by
      rw [hΔ (φ pm), h]; ring
    rw [heq]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ hΔr ?_) hA
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    exact mul_le_one' (by rw [← RatFunc.algebraMap_eq_C]; exact valuationAt_algebraMap_le_one hq _)
      (hj j)
  -- but it is a simple pole
  have hq1 : ν (Δ (φ q)) = 1 := by
    rw [monomialDerivation_algebraMap_eq_implicitDeriv]
    exact (valuation_algebraMap_eq_one_iff hq _).mpr hn
  have hqq : ν (φ q) = exp (-1 : ℤ) := valuation_algebraMap_self hq
  have hev : ν (e : RatFunc C) = 1 := by
    rw [show (e : RatFunc C) = algebraMap C (RatFunc C) (e : C) by simp]
    exact valuation_algebraMap_const hq (by exact_mod_cast he0)
  rw [map_mul, map_div₀, hev, hq1, hqq, one_mul, one_div, ← exp_neg, neg_neg,
    ← exp_zero, exp_le_exp] at hkey
  omega

end Residue

/-! ## The base: no combination of the `Pᵢ′/Pᵢ` is a derivative in `C(x, y)` -/

section Base

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)

/-- The derivation of a realization on `C(x)` is `d/dX`. -/
lemma sqPsi_deriv (g : RatFunc C) : (R.psi g)′ = R.psi (ratDeriv g) := by
  rw [ratFunc_deriv_eq R.psi (fun z => z′) (fun a b => Derivation.map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun c => by rw [R.psi_C, R.const]), R.psi_X, SqRealization.x, R.x_deriv, mul_one]

include R in
lemma sqIota_D0 (g : Lvl 0) : iota (C := C) (D0 g) = ratDeriv (iota g) := by
  apply (RingHom.injective R.psi)
  rw [← R.ev_eq, ← sqPsi_deriv R, ← R.ev_eq, R.ev_deriv]

/-- `y_S′ = ψ(φ)·y_S` for some `φ ∈ C(x)`. -/
lemma sqYS_deriv (hq : NoSq C inp.P) (n : ℕ) :
    ∃ φ : RatFunc C, (R.yS n)′ = R.psi φ * R.yS n := by
  unfold SqRealization.yS
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < inp.P.length) → ∃ φ : RatFunc C,
      ((l.map fun i => if n.testBit i then R.y i else 1).prod)′ =
        R.psi φ * (l.map fun i => if n.testBit i then R.y i else 1).prod := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons i l ih =>
      intro hl
      obtain ⟨φ, hφ⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      have hi := hl i (List.mem_cons_self ..)
      obtain ⟨φi, hφi⟩ : ∃ φi : RatFunc C, (if n.testBit i then R.y i else 1)′ =
          R.psi φi * (if n.testBit i then R.y i else 1) := by
        split_ifs
        · exact ⟨iota (D0 (inp.P.getD i 1) / (2 * inp.P.getD i 1)), by
            rw [R.y_deriv hq hi, R.ev_eq]⟩
        · exact ⟨0, by simp⟩
      refine ⟨φi + φ, ?_⟩
      rw [List.map_cons, List.prod_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hφ, hφi,
        map_add]
      ring
  exact key _ (fun i hi => List.mem_range.mp hi)

/-- **The base case.** With independence, `Pₘ′/Pₘ − Σ_{j<m} cⱼ·Pⱼ′/Pⱼ` (any constants `cⱼ`) is
not a derivative in `C(x, y₀, …, y_{k−1})`: its coordinate at `y_∅` would be a derivative in
`C(x)` (`coord_unique`), against `not_deriv_logDeriv_comb`. -/
theorem sq_not_deriv_comb {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    {m : ℕ} (hm : m < inp.P.length) (c : ℕ → C) (w : L) :
    w′ ≠ R.ev (D0 (inp.P.getD m 1)) / R.ev (inp.P.getD m 1) -
      ∑ j ∈ Finset.range m, algebraMap C L (c j) *
        (R.ev (D0 (inp.P.getD j 1)) / R.ev (inp.P.getD j 1)) := by
  intro hw
  have hq := noSq_of_checkIndep (C := C) hi
  obtain ⟨hrad, hcop⟩ := checkIndep_facts hi
  set k := inp.P.length
  choose φ hφ using sqYS_deriv R hq
  set r := R.coord w
  have hwc := R.coord_spec w
  have hw' : w′ = ∑ n ∈ Finset.range (2 ^ k), R.psi (ratDeriv (r n) + r n * φ n) * R.yS n := by
    conv_lhs => rw [hwc]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hφ, sqPsi_deriv R, map_add, map_mul]
    ring
  set P := fun j => iota (C := C) (inp.P.getD j 1)
  set G : RatFunc C := ratDeriv (P m) / P m -
    ∑ j ∈ Finset.range m, RatFunc.C (c j) * (ratDeriv (P j) / P j) with hGdef
  have hG : R.ev (D0 (inp.P.getD m 1)) / R.ev (inp.P.getD m 1) -
      ∑ j ∈ Finset.range m, algebraMap C L (c j) *
        (R.ev (D0 (inp.P.getD j 1)) / R.ev (inp.P.getD j 1)) = R.psi G := by
    simp only [hGdef, P, map_sub, map_sum, map_mul, map_div₀, R.psi_C, R.ev_eq, sqIota_D0 R]
  have hG' : R.psi G = ∑ n ∈ Finset.range (2 ^ k), R.psi (if n = 0 then G else 0) * R.yS n := by
    rw [← R.single_eq (Nat.two_pow_pos _) G, R.yS_zero, mul_one]
  have h1 := R.coord_unique hq _ hw' 0 (Nat.two_pow_pos _)
  have h2 := R.coord_unique hq _ (hw.trans (hG.trans hG')) 0 (Nat.two_pow_pos _)
  rw [h1] at h2
  simp only [↓reduceIte] at h2
  have hφ0 : φ 0 = 0 := by
    have h0 := hφ 0
    rw [R.yS_zero, Derivation.map_one_eq_zero, mul_one] at h0
    exact (RingHom.injective R.psi) (by rw [← h0, map_zero])
  rw [hφ0, mul_zero, add_zero] at h2
  -- the polynomials
  have hpoly : ∀ j < k, P j = algebraMap C[X] (RatFunc C) (radK C (inp.P.getD j 1)) :=
    fun j hj => iota_radK (hrad j hj).1
  have hdeg : ∀ j < k, 1 ≤ (radK C (inp.P.getD j 1)).natDegree := by
    intro j hj
    simp only [radK, natDegree_map_eq_of_injective (algebraMap ℚ C).injective, ← pdeg_eq]
    exact (hrad j hj).2.1
  have hne : ∀ j < k, radK C (inp.P.getD j 1) ≠ 0 := by
    intro j hj h0
    have := hdeg j hj
    rw [h0, natDegree_zero] at this
    omega
  refine not_deriv_logDeriv_comb (radK C (inp.P.getD m 1))
    (fun hu => by have := natDegree_eq_zero_of_isUnit hu; have := hdeg m hm; omega)
    (hne m hm) (fun j : Fin m => radK C (inp.P.getD j 1))
    (fun j => by
      obtain ⟨u, v, hu, hv, hb⟩ := hcop j m j.2 hm
      exact (radK_coprime (hrad j (by omega)).1 (hrad m hm).1 hu hv hb).symm)
    (fun j => hne j (by omega)) (fun j => c j) (r 0) ?_
  rw [h2, hGdef, Finset.sum_range, hpoly m hm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hpoly j (by omega)]

end Base

/-! ## The log steps -/

section Stages

variable (C : Type) [Field C] (L₀ : Type) [Field L₀] [Differential L₀] [Algebra C L₀]
  (u : ℕ → L₀) (k : ℕ)

/-- `m` primitive monomials `ℓⱼ` (`ℓⱼ′ = uⱼ`) over `L₀`, with constants `C`, generated over `L₀`
by the `ℓⱼ`, in which no `uᵢ − Σ_{j<i} cⱼ·uⱼ` (`m ≤ i < k`, any constants) is a derivative. -/
structure LogStage (m : ℕ) : Type 1 where
  M : Type
  [fld : Field M]
  [dif : Differential M]
  [alg : Algebra C M]
  ι : L₀ →+* M
  deriv_ι : ∀ z, (ι z)′ = ι z′
  algebraMap_eq : ∀ c : C, algebraMap C M c = ι (algebraMap C L₀ c)
  ℓ : ℕ → M
  deriv_ℓ : ∀ j < m, (ℓ j)′ = ι (u j)
  constants : ∀ z : M, z′ = 0 → z ∈ (algebraMap C M).range
  gen : Subfield.closure (Set.range ι ∪ ℓ '' Set.Iio m) = ⊤
  noDeriv : ∀ i, m ≤ i → i < k → ∀ (c : ℕ → C) (w : M),
    w′ ≠ ι (u i - ∑ j ∈ Finset.range i, algebraMap C L₀ (c j) * u j)

variable {C L₀ u k}

/-- The base stage: `L₀` itself. -/
def logStage0 (hC : ∀ z : L₀, z′ = 0 → z ∈ (algebraMap C L₀).range)
    (hnd : ∀ i < k, ∀ (c : ℕ → C) (w : L₀),
      w′ ≠ u i - ∑ j ∈ Finset.range i, algebraMap C L₀ (c j) * u j) :
    LogStage C L₀ u k 0 where
  M := L₀
  ι := RingHom.id L₀
  deriv_ι _ := rfl
  algebraMap_eq _ := rfl
  ℓ _ := 0
  deriv_ℓ j hj := absurd hj (Nat.not_lt_zero _)
  constants := hC
  gen := by
    rw [eq_top_iff]; intro z _
    exact Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  noDeriv i _ hi c w := hnd i hi c w

/-- One log step: `M(ℓₘ)`, `ℓₘ′ = uₘ`, a primitive monomial (`MonomialExt`). -/
theorem logStage_succ [CharZero C] {m : ℕ} (hm : m < k) (S : LogStage C L₀ u k m) :
    Nonempty (LogStage C L₀ u k (m + 1)) := by
  let _ := S.fld; let _ := S.dif; let _ := S.alg
  have : CharZero S.M := charZero_of_injective_algebraMap (R := C) (algebraMap C S.M).injective
  set a := S.ι (u m) with ha
  have hnd : ∀ v : S.M, v′ ≠ a := fun v hv => S.noDeriv m le_rfl hm 0 v (by simpa using hv)
  have hnc : ModelNoNewConstants (Polynomial.C a) := modelNoNewConstants_of_primitive a hnd
  let M' := MonomialExt S.M (Polynomial.C a)
  let κ : S.M →+* M' := algebraMap S.M M'
  have hκD : ∀ z, (κ z)′ = κ z′ := fun z => DifferentialAlgebra.deriv_algebraMap z
  have hκC : ∀ c : C, algebraMap C M' c = κ (algebraMap C S.M c) := fun c =>
    IsScalarTower.algebraMap_apply C S.M M' c
  let t : M' := MonomialExt.t
  have ht : t′ = κ a := MonomialExt.deriv_t_of_eq_C rfl
  refine ⟨{
    M := M'
    ι := κ.comp S.ι
    deriv_ι := fun z => by simp only [RingHom.comp_apply, hκD, S.deriv_ι]
    algebraMap_eq := fun c => by rw [hκC, S.algebraMap_eq]; rfl
    ℓ := fun j => if j < m then κ (S.ℓ j) else t
    deriv_ℓ := fun j hj => by
      by_cases hjm : j < m
      · simp only [hjm, ↓reduceIte, hκD, S.deriv_ℓ j hjm, RingHom.comp_apply]
      · have : j = m := by omega
        subst this
        simp only [lt_irrefl, ↓reduceIte, ht, ha, RingHom.comp_apply]
    constants := fun z hz => by
      obtain ⟨w, hw⟩ := hnc z hz
      have hw' : κ w = z := hw
      have hw0 : w′ = 0 := by
        apply κ.injective
        rw [← hκD, hw', hz, map_zero]
      obtain ⟨c, hc⟩ := S.constants w hw0
      exact ⟨c, by rw [hκC, hc, hw']⟩
    gen := by
      set F := Subfield.closure (Set.range (κ.comp S.ι) ∪
        (fun j => if j < m then κ (S.ℓ j) else t) '' Set.Iio (m + 1))
      have hκF : ∀ z : S.M, κ z ∈ F := by
        have hle : Subfield.closure (Set.range S.ι ∪ S.ℓ '' Set.Iio m) ≤ F.comap κ := by
          rw [Subfield.closure_le]
          rintro w (⟨z, rfl⟩ | ⟨j, hj, rfl⟩)
          · exact Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
          · have hj' : j < m := hj
            refine Subfield.subset_closure (Or.inr ⟨j, Nat.lt_succ_of_lt hj', ?_⟩)
            simp [hj']
        intro z
        exact hle (by rw [S.gen]; trivial)
      have htF : t ∈ F := Subfield.subset_closure (Or.inr ⟨m, Nat.lt_succ_self m, by simp⟩)
      exact subfield_eq_top_of_C_X (K := S.M) (show Subfield (RatFunc S.M) from F)
        (fun z => hκF z) htF
    noDeriv := fun i hi hik c w hw => by
      have hmi : m < i := hi
      set A := S.ι (u i - ∑ j ∈ Finset.range i, algebraMap C L₀ (c j) * u j) with hA
      have hw' : algebraMap S.M (RatFunc S.M) A = ∑ x : Fin 0,
          algebraMap S.M (RatFunc S.M) ((Fin.elim0 x : S.M)) *
            (monomialDerivation (algebraMap S.M[X] (RatFunc S.M) (Polynomial.C a))
              ((Fin.elim0 x : RatFunc S.M)) / (Fin.elim0 x : RatFunc S.M)) +
          monomialDerivation (algebraMap S.M[X] (RatFunc S.M) (Polynomial.C a)) w := by
        rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
        change κ A = w′
        rw [hw]; rfl
      obtain ⟨c₁, c₀, hc₁, hwe⟩ := exists_eq_mul_X_add_of_liouville_eq_log hnc A
        (fun x : Fin 0 => (Fin.elim0 x : S.M)) (fun x : Fin 0 => (Fin.elim0 x : RatFunc S.M)) w hw'
      obtain ⟨γ, hγ⟩ := S.constants c₁ hc₁
      have hwe' : w = κ c₁ * t + κ c₀ := hwe
      have hder : w′ = κ (c₁ * a + c₀′) := by
        rw [hwe', Derivation.map_add, Derivation.leibniz, hκD, hκD, ht, hc₁, map_zero, smul_zero,
          add_zero, smul_eq_mul, map_add, map_mul]
      have h0 : c₀′ = S.ι (u i - ∑ j ∈ Finset.range i,
          algebraMap C L₀ (c j + if j = m then γ else 0) * u j) := by
        have h1 : κ (c₁ * a + c₀′) = κ A := by rw [← hder, hw]; rfl
        have h2 := κ.injective h1
        have hsum : ∑ j ∈ Finset.range i, algebraMap C L₀ (c j + if j = m then γ else 0) * u j =
            ∑ j ∈ Finset.range i, algebraMap C L₀ (c j) * u j + algebraMap C L₀ γ * u m := by
          have hj : ∀ j, algebraMap C L₀ (c j + if j = m then γ else 0) * u j =
              algebraMap C L₀ (c j) * u j + (if j = m then algebraMap C L₀ γ * u m else 0) := by
            intro j
            split_ifs with hj
            · subst hj; rw [map_add]; ring
            · rw [add_zero, add_zero]
          rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [hmi]
        rw [hsum, map_sub, map_add, map_mul, ← S.algebraMap_eq, hγ, ← ha]
        rw [hA, map_sub] at h2
        linear_combination h2
      exact S.noDeriv i (Nat.le_of_succ_le hi) hik _ c₀ h0 }⟩

end Stages

/-! ## N7 -/

section N7

/-- `toXYk`'s data, unpacked. -/
theorem toXYk_unpack {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) :
    ∃ rads, sqRadicands e = some rads ∧ p.P.length = rads.length ∧
      (∀ i (hi : i < rads.length),
        toLvl0 (some (Lvl.x 0)) (fun _ => none) rads[i] = some (p.P.getD i 1)) ∧
      trk rads e = some p.src := by
  unfold toXYk at hp
  simp only [bind, Option.bind_eq_some_iff] at hp
  obtain ⟨rads, hrads, hp⟩ := hp
  split_ifs at hp with hlt
  simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨P, hP, src, hsrc, rfl⟩ := hp
  obtain ⟨hlen, hget⟩ := mapM_getElem? _ rads P hP
  refine ⟨rads, hrads, hlen, fun i hi => ?_, hsrc⟩
  have hPi := hget i
  rw [List.getElem?_eq_getElem hi, Option.bind_some] at hPi
  have hiP : i < P.length := by rw [hlen]; exact hi
  rw [List.getElem?_eq_getElem hiP] at hPi
  simp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiP]
  exact hPi.symm

theorem toMQ_add {P : List (Lvl 0)} {a b : XYkExpr} {w : List (Lvl 0)}
    (h : toMQ P (.add a b) = some w) : (∃ u, toMQ P a = some u) ∧ ∃ v, toMQ P b = some v := by
  simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, v, hv, -⟩ := h
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

theorem toMQ_mul {P : List (Lvl 0)} {a b : XYkExpr} {w : List (Lvl 0)}
    (h : toMQ P (.mul a b) = some w) : (∃ u, toMQ P a = some u) ∧ ∃ v, toMQ P b = some v := by
  simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, v, hv, -⟩ := h
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

theorem toMQ_neg {P : List (Lvl 0)} {a : XYkExpr} {w : List (Lvl 0)}
    (h : toMQ P (.neg a) = some w) : ∃ u, toMQ P a = some u := by
  simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, -⟩ := h
  exact ⟨u, hu⟩

theorem toMQ_pow {P : List (Lvl 0)} {a : XYkExpr} {n : ℕ} {w : List (Lvl 0)}
    (h : toMQ P (.pow a n) = some w) : ∃ u, toMQ P a = some u := by
  simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, -⟩ := h
  exact ⟨u, hu⟩

theorem toMQ_inv {P : List (Lvl 0)} {a : XYkExpr} {w : List (Lvl 0)}
    (h : toMQ P (.inv a) = some w) : ∃ u, toMQ P a = some u ∧ ∃ v, mqInv? P u = some v := by
  simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, hv⟩ := h
  exact ⟨u, hu, w, hv⟩

/-- A checked inverse is of a nonzero value. -/
theorem valMQ_ne_zero_of_inv {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)
    {u v : List (Lvl 0)} (h : mqInv? inp.P u = some v) : R.valMQ u ≠ 0 := by
  unfold mqInv? at h
  simp only at h
  split_ifs at h with h0 h1
  cases h
  intro hz
  have := congrArg R.valMQ h1
  rw [R.valMQ_mul, R.valMQ_const, map_one, hz, zero_mul] at this
  exact zero_ne_one this

/-- An `XYkExpr` whose `toMQ` succeeds has a nonzero value under every checked inverse. -/
theorem eval_ne_zero_of_toMQ_inv {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)
    {a : XYkExpr} {w : List (Lvl 0)} (h : toMQ inp.P (.inv a) = some w) :
    a.eval (R.ev (Lvl.x 0)) R.y ≠ 0 := by
  obtain ⟨u, hu, v, hv⟩ := toMQ_inv h
  rw [R.toMQ_sound hu]
  exact valMQ_ne_zero_of_inv R hv

/-- N7 over any algebraically closed `C` of characteristic 0 (in `Type`). -/
theorem routed_model_sq_of (C : Type) [Field C] [IsAlgClosed C] [CharZero C] {e : Expr}
    {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)
    {c : SqCert} (hi : checkIndep p.P c.indep = true) (hs : checkSrcQ (p.toSq s) = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : C, (algebraMap C L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  obtain ⟨rads, hrads, hlen, hP, hsrc⟩ := toXYk_unpack hp
  set inp := p.toSq s with hinp
  have hiP : checkIndep inp.P c.indep = true := hi
  have hq : NoSq C inp.P := noSq_of_checkIndep hiP
  obtain ⟨L₀, _, _, _, ⟨R⟩⟩ := exists_sqRealization hiP C
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap C L₀).injective
  set k := p.P.length with hk
  have hkP : inp.P.length = k := rfl
  -- the radicands are nonzero in `L₀`
  have hPne : ∀ i < k, R.ev (p.P.getD i 1) ≠ 0 := by
    intro i hi' h0
    apply hq (2 ^ i) (by positivity) (Nat.pow_lt_pow_right (by norm_num) hi') 0
    rw [radProd_eq_bitProd, bitProd_two_pow (show i < inp.P.length from hi')]
    apply RingHom.injective R.psi
    rw [← R.ev_eq, map_pow, map_zero, zero_pow two_ne_zero]
    exact h0.symm
  set u : ℕ → L₀ := fun j => R.ev (D0 (p.P.getD j 1)) / R.ev (p.P.getD j 1) with hu
  have hnd : ∀ i < k, ∀ (c : ℕ → C) (w : L₀),
      w′ ≠ u i - ∑ j ∈ Finset.range i, algebraMap C L₀ (c j) * u j :=
    fun i hi' c w => sq_not_deriv_comb R hiP hi' c w
  -- the `k` log steps
  have hst : ∀ m ≤ k, Nonempty (LogStage C L₀ u k m) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨logStage0 R.constants hnd⟩
    | succ m ih => exact fun hm => logStage_succ hm (ih (by omega)).some
  obtain ⟨St⟩ := hst k le_rfl
  let _ := St.fld; let _ := St.dif; let _ := St.alg
  have : CharZero St.M := charZero_of_injective_algebraMap (algebraMap C St.M).injective
  set ι := St.ι
  have hιD := St.deriv_ι
  set X : St.M := ι (R.ev (Lvl.x 0)) with hXdef
  -- independence of the `uᵢ`
  have hindep : ∀ m ≤ k, ∀ kk : ℕ → ℤ, ∑ j ∈ Finset.range m, (kk j : L₀) * u j = 0 →
      ∀ j < m, kk j = 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ j hj; omega
    | succ m ih =>
      intro hm kk hsum
      rw [Finset.sum_range_succ] at hsum
      have hkm : kk m = 0 := by
        by_contra hkm
        have hkm' : (kk m : L₀) ≠ 0 := by exact_mod_cast hkm
        apply hnd m (by omega) (fun j => -(kk j : C) / (kk m : C)) 0
        rw [Derivation.map_zero]
        have : ∀ j, algebraMap C L₀ (-(kk j : C) / (kk m : C)) = -(kk j : L₀) / (kk m : L₀) := by
          intro j; rw [map_div₀, map_neg, map_intCast, map_intCast]
        simp only [this]
        rw [eq_comm, sub_eq_zero]
        have hs' : ∑ x ∈ Finset.range m, -(kk x : L₀) / (kk m : L₀) * u x =
            -(∑ x ∈ Finset.range m, (kk x : L₀) * u x) / (kk m : L₀) := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro x _
          ring
        rw [hs', eq_div_iff hkm']
        linear_combination hsum
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [hkm, Int.cast_zero, zero_mul, add_zero] at hsum
        exact ih (by omega) kk hsum j hj
      · exact hkm
  -- the families `(ℓᵢ/2, yᵢ)`
  have hy0 : ∀ i < k, R.y i ≠ 0 := by
    intro i hi' h0
    apply hPne i hi'
    rw [show R.ev (p.P.getD i 1) = R.ev (inp.P.getD i 1) from rfl, ← R.rad i hi', h0,
      zero_pow two_ne_zero]
  let θF : Fin k → St.M := fun i => St.ℓ i / 2
  let ρF : Fin k → St.M := fun i => ι (R.y i)
  have hρF : ∀ j, ρF j ≠ 0 := fun j => (map_ne_zero ι).mpr (hy0 j j.2)
  have h2inv : ((2 : St.M)⁻¹)′ = 0 := by
    rw [show ((2 : St.M)⁻¹) = ((((2 : ℚ))⁻¹ : ℚ) : St.M) by push_cast; rfl]
    exact derivation_ratCast _ _
  have hθD : ∀ j : Fin k, (θF j)′ = ι (u j) / 2 := by
    intro j
    show (St.ℓ j / 2)′ = _
    rw [div_eq_mul_inv, Derivation.leibniz, h2inv, smul_zero, zero_add, smul_eq_mul,
      St.deriv_ℓ j j.2, div_eq_mul_inv]
    ring
  have hDF : ∀ j : Fin k, (ρF j)′ = (θF j)′ * ρF j := by
    intro j
    show (ι (R.y j))′ = _ * ι (R.y j)
    rw [hιD, R.y_deriv hq j.2, map_mul, hθD]
    congr 1
    have hP0 := hPne j j.2
    have e1 : R.ev (D0 (p.P.getD j 1) / (2 * p.P.getD j 1)) = u j / 2 := by
      simp only [hu, map_div₀, map_mul, map_ofNat]
      field_simp
    change ι (R.ev (D0 (p.P.getD j 1) / (2 * p.P.getD j 1))) = ι (u j) / 2
    rw [e1, map_div₀, map_ofNat]
  have hw : ∀ kk : Fin k → ℤ, (zcomb kk θF)′ = 0 → kk = 0 := by
    intro kk hk0
    set kk' : ℕ → ℤ := fun i => if h : i < k then kk ⟨i, h⟩ else 0 with hkk'
    have hz : (zcomb kk θF)′ = ι (∑ j ∈ Finset.range k, (kk' j : L₀) * u j) / 2 := by
      unfold zcomb
      rw [map_sum, Finset.sum_range, map_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [Derivation.leibniz, deriv_intCast, smul_zero, add_zero, smul_eq_mul, hθD]
      simp only [hkk', j.2, ↓reduceDIte, map_mul, map_intCast]
      ring
    rw [hz, div_eq_zero_iff, map_eq_zero_iff _ ι.injective] at hk0
    have hsum : ∑ j ∈ Finset.range k, (kk' j : L₀) * u j = 0 := by
      rcases hk0 with h | h
      · exact h
      · exact absurd h two_ne_zero
    funext j
    have := hindep k le_rfl kk' hsum j j.2
    simpa [hkk', j.2] using this
  have hθi := zcomb_injective_of hw
  have hρi := zprod_injective_of hρF hDF hw
  let S : ExpLog St.M := ofFamilies θF ρF hρF hDF hθi hρi
  have hKA : ∀ (j : Fin k) (K : ℤ), (K : St.M) * θF j ∈ S.A ∧
      S.E ((K : St.M) * θF j) = ρF j ^ K := fun j K => by
    have h1 := ofFamilies_mem_A (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single j K)
    have h2 := ofFamilies_E (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single j K)
    rw [zcomb_single] at h1 h2
    rw [zprod_single] at h2
    exact ⟨h1, h2⟩
  have hP2 : ∀ j : Fin k, ρF j ^ 2 ∈ S.P ∧ S.Lg (ρF j ^ 2) = St.ℓ j := by
    intro j
    have h1 := ofFamilies_mem_P (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single j ((2 : ℕ) : ℤ))
    have h2 := ofFamilies_Lg (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single j ((2 : ℕ) : ℤ))
    rw [zprod_single, zpow_natCast] at h1 h2
    rw [zcomb_single] at h2
    refine ⟨h1, ?_⟩
    rw [h2]
    show ((((2 : ℕ) : ℤ)) : St.M) * (St.ℓ j / 2) = St.ℓ j
    push_cast
    ring
  -- the radicands' values
  let evL : Lvl 0 →+* St.M := ι.comp R.ev
  have hrv : ∀ i (hi' : i < rads.length), rads[i].Defined S X ∧
      rads[i].eval S X = ρF ⟨i, (show i < k by rw [hlen]; exact hi')⟩ ^ 2 := by
    intro i hi'
    obtain ⟨d, e'⟩ := plain_defined S X evL rfl rads[i] (p.P.getD i 1) (hP i hi')
    refine ⟨d, ?_⟩
    rw [e']
    show ι (R.ev (inp.P.getD i 1)) = ι (R.y i) ^ 2
    rw [← R.rad i ((show i < k by rw [hlen]; exact hi')), map_pow]
  -- every translated subterm is defined, with the realization's value
  have claim : ∀ (t : Expr) (v : XYkExpr), trk rads t = some v → (∃ w, toMQ p.P v = some w) →
      t.Defined S X ∧ t.eval S X = ι (v.eval (R.ev (Lvl.x 0)) R.y) := by
    intro t
    induction t with
    | x => intro v h _; cases h; exact ⟨trivial, rfl⟩
    | rat q => intro v h _; cases h; exact ⟨trivial, by simp [Expr.eval, XYkExpr.eval]⟩
    | add a b iha ihb =>
      intro v h hm
      simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      obtain ⟨w, hw'⟩ := hm
      obtain ⟨hwa, hwb⟩ := toMQ_add hw'
      obtain ⟨d1, e1⟩ := iha va ha hwa
      obtain ⟨d2, e2⟩ := ihb vb hb hwb
      exact ⟨⟨d1, d2⟩, by simp [Expr.eval, XYkExpr.eval, e1, e2]⟩
    | mul a b iha ihb =>
      intro v h hm
      simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      obtain ⟨w, hw'⟩ := hm
      obtain ⟨hwa, hwb⟩ := toMQ_mul hw'
      obtain ⟨d1, e1⟩ := iha va ha hwa
      obtain ⟨d2, e2⟩ := ihb vb hb hwb
      exact ⟨⟨d1, d2⟩, by simp [Expr.eval, XYkExpr.eval, e1, e2]⟩
    | neg a iha =>
      intro v h hm
      simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      obtain ⟨w, hw'⟩ := hm
      obtain ⟨d1, e1⟩ := iha va ha (toMQ_neg hw')
      exact ⟨d1, by simp [Expr.eval, XYkExpr.eval, e1]⟩
    | inv a iha =>
      intro v h hm
      simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      obtain ⟨w, hw'⟩ := hm
      obtain ⟨ua, hua, -⟩ := toMQ_inv hw'
      obtain ⟨d1, e1⟩ := iha va ha ⟨ua, hua⟩
      have hne := eval_ne_zero_of_toMQ_inv R (a := va) hw'
      refine ⟨⟨d1, by rw [e1]; exact (map_ne_zero ι).mpr hne⟩, ?_⟩
      simp [Expr.eval, XYkExpr.eval, e1, map_inv₀]
    | zpow a kz iha =>
      intro v h hm
      simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      obtain ⟨w, hw'⟩ := hm
      unfold zpowXYk at hw' ⊢
      split_ifs at hw' ⊢ with hk0
      · obtain ⟨d1, e1⟩ := iha va ha (toMQ_pow hw')
        refine ⟨⟨d1, fun h => absurd h (by omega)⟩, ?_⟩
        simp only [Expr.eval, XYkExpr.eval, e1, map_pow]
        rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
      · obtain ⟨u', hu', -⟩ := toMQ_inv hw'
        obtain ⟨d1, e1⟩ := iha va ha (toMQ_pow hu')
        have hne := eval_ne_zero_of_toMQ_inv R (a := .pow va (-kz).toNat) hw'
        have hne' : va.eval (R.ev (Lvl.x 0)) R.y ≠ 0 := fun h0 => hne (by
          simp only [XYkExpr.eval, h0]
          exact zero_pow (by omega))
        refine ⟨⟨d1, fun _ => by rw [e1]; exact (map_ne_zero ι).mpr hne'⟩, ?_⟩
        simp only [Expr.eval, XYkExpr.eval, e1, map_inv₀, map_pow]
        rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
    | exp b _ =>
      intro v h _
      obtain ⟨cc, a, i, rfl, hidx, h2, rfl⟩ := trk_exp h
      obtain ⟨hil, hia⟩ := idxOf?_spec hidx
      subst hia
      have hik : i < k := by rw [hlen]; exact hil
      obtain ⟨da, ea⟩ := hrv i hil
      obtain ⟨hP', hLg⟩ := hP2 ⟨i, hik⟩
      have h2c : (((2 * cc).num : ℤ) : St.M) = 2 * (cc : St.M) := by
        have := congrArg (fun r : ℚ => (r : St.M)) (two_c_num h2); push_cast at this; exact this
      have harg : (Expr.mul (.rat cc) (.log rads[i])).eval S X =
          (((2 * cc).num : ℤ) : St.M) * θF ⟨i, hik⟩ := by
        simp only [Expr.eval]
        rw [ea, hLg, h2c]
        show (cc : St.M) * St.ℓ i = 2 * (cc : St.M) * (St.ℓ i / 2)
        ring
      obtain ⟨hA, hE⟩ := hKA ⟨i, hik⟩ (2 * cc).num
      refine ⟨⟨⟨trivial, da, ea ▸ hP'⟩, harg ▸ hA⟩, ?_⟩
      show S.E ((Expr.mul (.rat cc) (.log rads[i])).eval S X) = _
      rw [harg, hE, zpowXYk_eval]
      simp only [XYkExpr.eval, ρF, map_zpow₀]
    | log a _ => intro v h; cases h
  have hmq : ∃ w, toMQ p.P p.src = some w := by
    unfold checkSrcQ at hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨-, hs⟩ := hs
    split at hs
    · next w hw' => exact ⟨w, hw'⟩
    · cases hs
  obtain ⟨hdef, -⟩ := claim e p.src hsrc hmq
  -- generation
  set Fd := IntermediateField.adjoin C (insert X {z | ∃ t ∈ e.subterms, z = t.eval S X}) with hFd
  have hsubF : ∀ z ∈ subField S X e, z ∈ Fd := by
    intro z hz
    have hle : subField S X e ≤ Fd.toSubfield := by
      unfold subField
      rw [Subfield.closure_le]
      rintro w (rfl | hw')
      · exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ hw')
    exact hle hz
  have hXF : X ∈ Fd := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hrf := sqRad_facts S X hrads hdef
  have hρFd : ∀ j : Fin k, ρF j ∈ Fd := by
    intro j
    have hj' : (j : ℕ) < rads.length := (by rw [← hlen]; exact j.2)
    obtain ⟨-, -, -, -, hE⟩ := hrf _ (List.getElem_mem hj')
    have hh : halfLg S X rads[(j : ℕ)] = ((1 : ℤ) : St.M) * θF j := by
      simp only [halfLg]
      rw [(hrv j hj').2, (hP2 j).2]
      show _ = ((1 : ℤ) : St.M) * (St.ℓ j / 2)
      push_cast
      ring
    rw [hh, (hKA j 1).2, zpow_one] at hE
    exact hsubF _ hE
  have hℓFd : ∀ j : Fin k, St.ℓ j ∈ Fd := by
    intro j
    have hj' : (j : ℕ) < rads.length := (by rw [← hlen]; exact j.2)
    obtain ⟨hlog, -⟩ := hrf _ (List.getElem_mem hj')
    have : (Expr.log rads[(j : ℕ)]).eval S X = St.ℓ j := by
      show S.Lg (rads[(j : ℕ)].eval S X) = _
      rw [(hrv j hj').2, (hP2 j).2]
    rw [← this]
    exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨_, hlog, rfl⟩)
  have hιF : ∀ z : L₀, ι z ∈ Fd := by
    have hle : (IntermediateField.adjoin C (Set.range R.ev ∪
        (fun i => R.y i) '' {i | i < inp.P.length})).toSubfield ≤ Fd.toSubfield.comap ι := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨c', rfl⟩ | ⟨g, rfl⟩ | ⟨i, hi', rfl⟩)
      · show ι (algebraMap C L₀ c') ∈ Fd
        rw [← St.algebraMap_eq]; exact Fd.algebraMap_mem c'
      · exact ev_mem (ι.comp R.ev) Fd.toSubfield hXF g
      · exact hρFd ⟨i, hi'⟩
    intro z
    exact hle (by rw [R.gen]; trivial)
  have htop : Fd = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : Subfield.closure (Set.range ι ∪ St.ℓ '' Set.Iio k) ≤ Fd.toSubfield := by
      rw [Subfield.closure_le]
      rintro w (⟨z, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hιF z
      · exact hℓFd ⟨j, hj⟩
    exact hle (by rw [St.gen]; trivial)
  refine ⟨St.M, inferInstance, inferInstance, inferInstance, S, X, ?_, fun c' => ?_, St.constants,
    htop, hdef⟩
  · rw [hXdef, hιD, R.x_deriv, map_one]
  · rw [St.algebraMap_eq, hιD, R.const, map_zero]

/-- **N7 (models, Sq).** -/
theorem routed_model_sq {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)
    {c : SqCert} (hi : checkIndep p.P c.indep = true) (hs : checkSrcQ (p.toSq s) = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X := by
  exact routed_model_sq_of (AlgebraicClosure ℚ) hp s hi hs

end N7

end Risch.Route

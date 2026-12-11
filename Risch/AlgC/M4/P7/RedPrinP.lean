import Risch.AlgC.M4.P7.SpecGlobP
import Risch.AlgC.M4.P7.ReducedP
import Risch.G5.K.RedPrim

/-!
# ADR 0062 P7 (A3, step 10): reduction of principal divisors on P (`linEqP_redDivσP`)

`PrincipalRel C D₁ D₂ a` over `K` gives `D̄₁ ∼ D̄₂` on `C̄` (`LinEqP` on `redBivσ σ C.toPoly`). Write `a = (Σ bₖyᵏ)/q`
with `b`, `q` primitive at `σ` (milestone 2's `primBσ`), so `b̄ ≠ 0`, `q̄ ≠ 0`. At each point `P̄` of `C̄`, `spec_eq`
gives `ord_{P̄}(b̄) = Σ_{P ↦ P̄} ord_P(b)` and likewise for `q`. At each `𝕂`-point `P` over a place `v`,
`ord_P(b) − ord_P(q) = ord_v(a)` (the bridges, `untop_ordP_over`). Summing over the points over `P̄` gives `redDivσP`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.GC Risch.GC.K IsDedekindDomain Risch.JacK Risch.G5 Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M3

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma psi_toZp (c : K) (hc : ‖σ c‖ ≤ 1) : ψ (toZp (σ c)) = embσ σ c := by
  show algebraMap ℤ_[p] 𝕂 (toZp (σ c)) = algebraMap ℚ_[p] 𝕂 (σ c)
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂]
  congr 1
  exact toZp_coe _ hc

/-- `bivσ` through `ψ` is the map through `σ`. -/
lemma bivσ_map_psi (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    (bivσ σ a).map (mapRingHom ψ) = a.map (mapRingHom (embσ σ)) := by
  ext i j
  simp only [coeff_map, coe_mapRingHom, coeff_bivσ]
  exact psi_toZp σ _ (ha i j)

/-- `bivσ` reduced is `redBivσ`. -/
lemma bivσ_map_red (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    (bivσ σ a).map (mapRingHom (zmodK.comp red)) = redBivσ σ a := by
  ext i j
  simp only [coeff_map, coe_mapRingHom, coeff_bivσ, coeff_coeff_redBivσ, RingHom.comp_apply]
  rw [← Risch.JacK.Unram.rd_psi, psi_toZp σ _ (ha i j)]

lemma psi_injective : Function.Injective ψ := by
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] 𝕂]
  exact (algebraMap ℚ_[p] 𝕂).injective.comp (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])

lemma toZp_ne_zero {c : K} (h : toZp (σ c) ≠ 0) : c ≠ 0 := by
  rintro rfl
  apply h
  simp [toZp]
  rfl

/-- `bivσ` keeps the shape `i + j ≤ m`. -/
lemma bivσ_sh (m : ℕ) (a : K[X][X]) (ha : ∀ i j, (a.coeff i).coeff j ≠ 0 → i + j ≤ m) :
    ∀ i j, ((bivσ σ a).coeff i).coeff j ≠ 0 → i + j ≤ m := fun i j h => by
  rw [coeff_bivσ] at h; exact ha i j (toZp_ne_zero σ h)

lemma coeff_redBivσ' (P : K[X][X]) (k : ℕ) : (redBivσ σ P).coeff k = redPolyσ σ (P.coeff k) := by
  ext j
  rw [coeff_coeff_redBivσ, redPolyσ, coeff_redP, toKKσ, coeff_map]

lemma bivOfVec_int {n : ℕ} (b : Fin n → K[X]) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) :
    ∀ i j, ‖σ (((bivOfVec b).coeff i).coeff j)‖ ≤ 1 := fun i j => by
  classical
  by_cases hi : i < n
  · rw [show i = ((⟨i, hi⟩ : Fin n) : ℕ) from rfl, coeff_bivOfVec]; exact hb _ j
  · rw [coeff_bivOfVec_ge b i (by omega)]; simp

lemma vecOf_bivσ_psi {n : ℕ} (b : Fin n → K[X]) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) :
    vecOf n ((bivσ σ (bivOfVec b)).map (mapRingHom ψ)) = fun k => (b k).map (embσ σ) := by
  classical
  rw [bivσ_map_psi σ _ (bivOfVec_int σ b hb)]
  funext k
  rw [vecOf, coeff_map, coe_mapRingHom, coeff_bivOfVec]

lemma vecOf_bivσ_red {n : ℕ} (b : Fin n → K[X]) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) :
    vecOf n ((bivσ σ (bivOfVec b)).map (mapRingHom (zmodK.comp red))) = fun k => redPolyσ σ (b k) := by
  classical
  rw [bivσ_map_red σ _ (bivOfVec_int σ b hb)]
  funext k
  rw [vecOf, coeff_redBivσ', coeff_bivOfVec]

lemma C_int (q : K[X]) (hq : ∀ j, ‖σ (q.coeff j)‖ ≤ 1) : ∀ i j, ‖σ (((Polynomial.C q).coeff i).coeff j)‖ ≤ 1 :=
  fun i j => by
    rw [coeff_C]; split_ifs
    · exact hq j
    · simp

lemma vecOf_bivσ_C_psi (n : ℕ) (q : K[X]) (hq : ∀ j, ‖σ (q.coeff j)‖ ≤ 1) :
    vecOf n ((bivσ σ (Polynomial.C q)).map (mapRingHom ψ)) = cstK n (q.map (embσ σ)) := by
  rw [bivσ_map_psi σ _ (C_int σ q hq)]
  funext k
  rw [vecOf, Polynomial.map_C, coeff_C, cstK, coe_mapRingHom]

lemma vecOf_bivσ_C_red (n : ℕ) (q : K[X]) (hq : ∀ j, ‖σ (q.coeff j)‖ ≤ 1) :
    vecOf n ((bivσ σ (Polynomial.C q)).map (mapRingHom (zmodK.comp red))) = cstK n (redPolyσ σ q) := by
  rw [bivσ_map_red σ _ (C_int σ q hq)]
  funext k
  rw [vecOf, coeff_redBivσ', coeff_C, cstK]
  split_ifs
  · rfl
  · ext j
    rw [redPolyσ, coeff_redP, toKKσ, Polynomial.map_zero, coeff_zero, coeff_zero]
    exact (rd_eq_zero_iff (by simp)).2 (by simp)

section Main

variable [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The function of a coordinate vector. -/
noncomputable def fnOf (b : Fin C.n → K[X]) : FF C :=
  ∑ k, algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) (b k)) * yF C ^ (k : ℕ)

/-- **The valuations of the primitive numerator and denominator differ by `a`'s.** -/
theorem val_prim (hC : ClassPShape C) (D₁ D₂ : Divisor C) (a : FF C) (ha : PrincipalRel C D₁ D₂ a) :
    ∃ (b : Fin C.n → K[X]) (q : K[X]), q ≠ 0 ∧ (∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) ∧ (∀ j, ‖σ (q.coeff j)‖ ≤ 1) ∧
      (∃ k i, ‖σ ((b k).coeff i)‖ = 1) ∧ (∃ i, ‖σ (q.coeff i)‖ = 1) ∧ fnOf C b ≠ 0 ∧
      ∀ v : Place C, -WithZero.log (Place.val C v (fnOf C b)) =
        -WithZero.log (Place.val C v (algebraMap K[X] (FF C) q)) + (D₁ v - D₂ v) := by
  classical
  obtain ⟨ha0, hav⟩ := ha
  obtain ⟨q₀, b₀, hq₀, hb₀⟩ := exists_coords_clear C hC a
  have hqa : algebraMap K[X] (FF C) q₀ * a ≠ 0 := by
    refine mul_ne_zero ?_ ha0
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq₀)
  have hb₀0 : b₀ ≠ 0 := by
    rintro rfl
    apply hqa
    rw [hb₀]; simp
  have hq₀v : (fun _ : Fin 1 => q₀) ≠ 0 := fun h => hq₀ (congrFun h 0)
  set c₁ : K := (p : K) ^ (-pContσ σ b₀)
  set c₂ : K := (p : K) ^ (-pContσ σ (fun _ : Fin 1 => q₀))
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc₁ : c₁ ≠ 0 := zpow_ne_zero _ hp0
  have hc₂ : c₂ ≠ 0 := zpow_ne_zero _ hp0
  set b := primBσ σ b₀
  set q := primBσ σ (fun _ : Fin 1 => q₀) 0
  have hq : q = Polynomial.C c₂ * q₀ := rfl
  have hN : fnOf C b = algebraMap K (FF C) c₁ * (algebraMap K[X] (FF C) q₀ * a) := by
    rw [hb₀, fnOf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [b, primBσ, map_mul, ← mul_assoc]
    congr 2
  have hw : algebraMap K[X] (FF C) q = algebraMap K (FF C) c₂ * algebraMap K[X] (FF C) q₀ := by
    rw [hq, map_mul, show (Polynomial.C c₂ : K[X]) = algebraMap K K[X] c₂ from rfl,
      ← IsScalarTower.algebraMap_apply]
  have hq0 : q ≠ 0 := by rw [hq]; exact mul_ne_zero (Polynomial.C_ne_zero.2 hc₂) hq₀
  have hN0 : fnOf C b ≠ 0 := by rw [hN]; exact mul_ne_zero ((_root_.map_ne_zero _).2 hc₁) hqa
  refine ⟨b, q, hq0, fun k j => primB_intσ σ b₀ k j, fun j => primB_intσ σ _ 0 j, primB_unitσ σ b₀ hb₀0,
    ?_, hN0, fun v => ?_⟩
  · obtain ⟨k, i, h⟩ := primB_unitσ σ _ hq₀v
    exact ⟨i, by rw [Subsingleton.elim k 0] at h; exact h⟩
  · have hq₀F : algebraMap K[X] (FF C) q₀ ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
      exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq₀)
    have hqv := Place.val_ne_zero'K C v hq₀F
    rw [hN, hw, Place.val_mul'K, Place.val_mul'K, Place.val_mul'K, Place.val_rat_eq_one C v hc₁,
      Place.val_rat_eq_one C v hc₂, one_mul, one_mul, hav v, WithZero.log_mul hqv (by simp),
      WithZero.log_exp]
    ring

open Classical in
lemma ptsRedσP_apply' (u : Place C) (hfin : {P : PtK3 𝕂 | OverPlσP (embσ σ) C u P}.Finite) (Pb : PtK3 𝓀[𝕂]) :
    ptsRedσP σ C u Pb = ((hfin.toFinset.filter fun P => redPtP P = Pb).card : ℤ) := by
  classical
  rw [ptsRedσP, dif_pos hfin, Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

lemma redDivσP_apply' (D : Divisor C) (Pb : PtK3 𝓀[𝕂]) (U : Finset (Place C)) (hU : D.support ⊆ U) :
    redDivσP σ C D Pb = ∑ v ∈ U, D v * ptsRedσP σ C v Pb := by
  rw [redDivσP, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_subset hU (fun v _ hv => by rw [Finsupp.notMem_support_iff.1 hv, zero_smul,
    Finsupp.zero_apply])]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]

open Classical in
/-- **Counting points over places.** -/
theorem sum_vOf_eq_redDiv (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (D₁ D₂ : Divisor C) (Z : Finset (PtK3 𝕂)) (vOf : PtK3 𝕂 → Place C)
    (hvOf : ∀ P ∈ Z, OverPlσP (embσ σ) C (vOf P) P)
    (hZ : ∀ v P, D₁ v - D₂ v ≠ 0 → OverPlσP (embσ σ) C v P → P ∈ Z) (Pb : PtK3 𝓀[𝕂]) :
    ∑ P ∈ Z.filter (fun P => redPtP P = Pb), (D₁ (vOf P) - D₂ (vOf P)) =
      redDivσP σ C D₁ Pb - redDivσP σ C D₂ Pb := by
  set U := D₁.support ∪ D₂.support
  set f : Place C → ℤ := fun v => D₁ v - D₂ v
  have hfU : ∀ v, f v ≠ 0 → v ∈ U := fun v hv => by
    by_contra h
    simp only [U, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at h
    exact hv (by simp [f, h.1, h.2])
  rw [redDivσP_apply' σ C D₁ Pb U Finset.subset_union_left, redDivσP_apply' σ C D₂ Pb U Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  set Zf := Z.filter fun P => redPtP P = Pb
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_fiberwise_of_maps_to (s := Zf.filter fun P => f (vOf P) ≠ 0)
    (t := U) (g := vOf) (fun P hP => hfU _ (Finset.mem_filter.1 hP).2)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hfin := finite_over C σ hC hsm v
  rw [ptsRedσP_apply' σ C v hfin, ← sub_mul]
  by_cases hfv : f v = 0
  · rw [show D₁ v - D₂ v = f v from rfl, hfv, zero_mul]
    exact Finset.sum_eq_zero fun P hP => by rw [(Finset.mem_filter.1 hP).2]; exact hfv
  · rw [show D₁ v - D₂ v = f v from rfl, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    rw [Finset.sum_congr (g := fun _ => f v) rfl fun P hP => by rw [(Finset.mem_filter.1 hP).2]]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext P
    simp only [Zf, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨⟨hPZ, hred⟩, -⟩, rfl⟩
      exact ⟨hvOf P hPZ, hred⟩
    · rintro ⟨hover, hred⟩
      have hPZ := hZ v P hfv hover
      have hv : vOf P = v := place_unique C σ hC hsq hsm v (vOf P) P hover (hvOf P hPZ)
      exact ⟨⟨⟨hPZ, hred⟩, by rw [hv]; exact hfv⟩, hv⟩

/-- At a point of the curve where `B` vanishes, its order is positive. -/
lemma ordAff_ne_zero_of_eval {E : Type} [Field E] (F B : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0)
    (hsm : evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) (hB : evalAt B ξ η = 0) :
    ordAff F B ξ η ≠ 0 := by
  intro h
  rw [ordAff] at h
  have h1 : (1 : ℕ∞) ≤ (evalSerL B (parP F ξ η).1 (parP F ξ η).2).order := by
    refine PowerSeries.le_order _ _ fun i hi => ?_
    have hi0 : i = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hi)
    subst hi0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_evalSerL, cc_parP_fst F ξ η h0 hsm,
      cc_parP_snd F ξ η h0]
    exact hB
  rw [h] at h1
  exact absurd h1 (by simp)

lemma rd_ne_zero_of_norm_one {x : 𝕂} (h : ‖x‖ = 1) : rd x ≠ 0 := by
  rw [Ne, rd_eq_zero_iff h.le, h]; exact lt_irrefl _

/-- **Reduction of principal divisors on P** (A3). -/
theorem linEqP_redDivσP (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsm𝕂 : SmoothProjP C.n (C.toPoly.map (mapRingHom (embσ σ))))
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmC : SmoothCp (bivσ σ C.toPoly))
    (hsmCI : SmoothCp (bivσ σ C.atInf.toPoly))
    (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) (hsepb : (topF C.n (redBivσ σ C.toPoly)).Separable)
    (D₁ D₂ : Divisor C) (a : FF C) (ha : PrincipalRel C D₁ D₂ a) :
    LinEqP C.n (redBivσ σ C.toPoly) (redDivσP σ C D₁) (redDivσP σ C D₂) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  obtain ⟨b, q, hq0, hbint, hqint, hbunit, hqunit, hN0, hval⟩ := val_prim σ C hC D₁ D₂ a ha
  set F := bivσ σ C.toPoly with hFdef
  set B := bivσ σ (bivOfVec b) with hBdef
  set Bq := bivσ σ (Polynomial.C q) with hBqdef
  have hF' : F.map (mapRingHom ψ) = C.toPoly.map (mapRingHom (embσ σ)) := bivσ_map_psi σ _ hint
  have hFb : F.map (mapRingHom (zmodK.comp red)) = redBivσ σ C.toPoly := bivσ_map_red σ _ hint
  have hdegC : C.toPoly.natDegree = C.n := by
    have := Risch.GC.K.natDegree_toPolyK C hC.2.1
    rwa [Curve.toPolyK, natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K))] at this
  have hmonC : C.toPoly.Monic := Risch.GC.K.toPoly_monic C
  have hinjψ : Function.Injective (mapRingHom ψ) := Polynomial.map_injective _ psi_injective
  have hFd : F.natDegree = C.n := by
    rw [← natDegree_map_eq_of_injective hinjψ, hF', hmonC.natDegree_map, hdegC]
  have hFm : F.Monic := by
    have h1 : (F.map (mapRingHom ψ)).leadingCoeff = 1 := by rw [hF']; exact (hmonC.map _).leadingCoeff
    rw [leadingCoeff_map_of_injective hinjψ] at h1
    exact hinjψ (by rw [h1, map_one])
  have hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ C.n := bivσ_sh σ C.n _ hC.2.2
  -- the numerator's and denominator's shapes
  set M := C.n + q.natDegree + ∑ k, (b k).natDegree with hMdef
  have hbk : ∀ k : Fin C.n, (b k).natDegree ≤ ∑ k, (b k).natDegree := fun k =>
    Finset.single_le_sum (f := fun k => (b k).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hBsh : ∀ i j, (B.coeff i).coeff j ≠ 0 → i + j ≤ M := bivσ_sh σ M _ fun i j h => by
    by_cases hi : i < C.n
    · rw [show i = ((⟨i, hi⟩ : Fin C.n) : ℕ) from rfl, coeff_bivOfVec] at h
      have := le_natDegree_of_ne_zero h
      have := hbk ⟨i, hi⟩
      omega
    · rw [coeff_bivOfVec_ge b i (by omega)] at h; simp at h
  have hBqsh : ∀ i j, (Bq.coeff i).coeff j ≠ 0 → i + j ≤ M := bivσ_sh σ M _ fun i j h => by
    rw [coeff_C] at h
    split_ifs at h with hi
    · subst hi; have := le_natDegree_of_ne_zero h; omega
    · simp at h
  have hnM : C.n ≤ M + 1 := by omega
  have hBn : B.natDegree < C.n := by
    have : B.natDegree ≤ C.n - 1 := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      ext j
      rw [coeff_bivσ, coeff_bivOfVec_ge b i (by
        have : C.n - 1 < i := by exact_mod_cast hi
        omega)]
      simp [toZp]
    omega
  have hBqn : Bq.natDegree < C.n := by
    have : Bq.natDegree ≤ 0 := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      ext j
      rw [coeff_bivσ, coeff_C, if_neg (by
        have : 0 < i := by exact_mod_cast hi
        omega)]
      simp [toZp]
    omega
  -- smoothness and separability over `𝕂` and `𝓀`
  have hsmK : SmoothProjP C.n (F.map (mapRingHom ψ)) := by rw [hF']; exact hsm𝕂
  have hsepK : (topF C.n (F.map (mapRingHom ψ))).Separable := by rw [hF', topF_mapP]; exact hsq.map
  have hsmb : SmoothProjP C.n (F.map (mapRingHom (zmodK.comp red))) := by rw [hFb]; exact hgood
  have hsepb' : (topF C.n (F.map (mapRingHom (zmodK.comp red)))).Separable := by rw [hFb]; exact hsepb
  -- nonzero reductions and resultants
  have hBb0 : B.map (mapRingHom (zmodK.comp red)) ≠ 0 := by
    obtain ⟨k, i, hu⟩ := hbunit
    rw [hBdef, bivσ_map_red σ _ (bivOfVec_int σ b hbint)]
    intro h0
    have := congrArg (fun Q => (Q.coeff k).coeff i) h0
    simp only [coeff_coeff_redBivσ, coeff_bivOfVec, coeff_zero] at this
    exact rd_ne_zero_of_norm_one (by rw [norm_embσ]; exact hu) this
  have hBqb0 : Bq.map (mapRingHom (zmodK.comp red)) ≠ 0 := by
    obtain ⟨i, hu⟩ := hqunit
    rw [hBqdef, bivσ_map_red σ _ (C_int σ q hqint)]
    intro h0
    have := congrArg (fun Q => (Q.coeff 0).coeff i) h0
    simp only [coeff_coeff_redBivσ, coeff_C_zero, coeff_zero] at this
    exact rd_ne_zero_of_norm_one (by rw [norm_embσ]; exact hu) this
  have hb0 : b ≠ 0 := by
    rintro rfl; apply hN0; simp [fnOf]
  have hBK0 : B.map (mapRingHom ψ) ≠ 0 := by
    rw [bivσ_map_psi σ _ (bivOfVec_int σ b hbint)]
    intro h0
    apply hb0
    funext k
    have := congrArg (fun Q => Q.coeff k) h0
    simp only [coeff_map, coe_mapRingHom, coeff_bivOfVec, coeff_zero] at this
    exact (Polynomial.map_eq_zero_iff (embσ σ).injective).1 this
  have hBqK0 : Bq.map (mapRingHom ψ) ≠ 0 := by
    rw [bivσ_map_psi σ _ (C_int σ q hqint), Polynomial.map_C, Ne, Polynomial.C_eq_zero, coe_mapRingHom]
    exact (Polynomial.map_ne_zero_iff (embσ σ).injective).2 hq0
  have hshb := sh_map (zmodK.comp red) C.n F hsh
  have hshK := sh_map ψ C.n F hsh
  have hFbm : (F.map (mapRingHom (zmodK.comp red))).Monic := hFm.map _
  have hFbd : (F.map (mapRingHom (zmodK.comp red))).natDegree = C.n := by rw [hFm.natDegree_map, hFd]
  have hFKm : (F.map (mapRingHom ψ)).Monic := hFm.map _
  have hFKd : (F.map (mapRingHom ψ)).natDegree = C.n := by rw [hFm.natDegree_map, hFd]
  have hresbB := resultant_ne_zero_of_lt C.n hn _ hshb hsmb hFbm hFbd _ hBb0 (lt_of_le_of_lt natDegree_map_le hBn)
  have hresbQ := resultant_ne_zero_of_lt C.n hn _ hshb hsmb hFbm hFbd _ hBqb0 (lt_of_le_of_lt natDegree_map_le hBqn)
  have hresKB := resultant_ne_zero_of_lt C.n hn _ hshK hsmK hFKm hFKd _ hBK0 (lt_of_le_of_lt natDegree_map_le hBn)
  have hresKQ := resultant_ne_zero_of_lt C.n hn _ hshK hsmK hFKm hFKd _ hBqK0 (lt_of_le_of_lt natDegree_map_le hBqn)
  -- the set `Z`
  set F' := F.map (mapRingHom ψ) with hF'def
  set R := resultant F' (B.map (mapRingHom ψ)) * resultant F' (Bq.map (mapRingHom ψ)) with hRdef
  have hR0 : R ≠ 0 := mul_ne_zero hresKB hresKQ
  have htop0 : topF C.n F' ≠ 0 := (topF_monic_int C.n F hFm hFd).1.ne_zero
  set Z : Finset (PtK3 𝕂) := (R.roots.toFinset.biUnion fun ξ =>
      (F'.map (evalRingHom ξ)).roots.toFinset.image fun η => (.inl (ξ, η) : PtK3 𝕂)) ∪
    (topF C.n F').roots.toFinset.image Sum.inr with hZdef
  have hmemA : ∀ ξ η, R.IsRoot ξ → evalAt F' ξ η = 0 → (.inl (ξ, η) : PtK3 𝕂) ∈ Z := fun ξ η hr h0 =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨ξ, Multiset.mem_toFinset.2 ((mem_roots hR0).2 hr),
      Finset.mem_image.2 ⟨η, Multiset.mem_toFinset.2 ((mem_roots (hFKm.map _).ne_zero).2 h0), rfl⟩⟩)
  have hmemI : ∀ u, (topF C.n F').IsRoot u → (.inr u : PtK3 𝕂) ∈ Z := fun u hu =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Multiset.mem_toFinset.2 ((mem_roots htop0).2 hu), rfl⟩)
  have hZ1 : ∀ P ∈ Z, onCurveP C.n F' P := fun P hP => by
    rcases Finset.mem_union.1 hP with hP | hP
    · obtain ⟨ξ, -, hP⟩ := Finset.mem_biUnion.1 hP
      obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hP
      exact (mem_roots (hFKm.map _).ne_zero).1 (Multiset.mem_toFinset.1 hη)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hP
      exact (mem_roots htop0).1 (Multiset.mem_toFinset.1 hu)
  have hZ2 : ∀ G : Biv p, G = B ∨ G = Bq → ∀ P, onCurveP C.n F' P →
      (∀ ξ η, P = .inl (ξ, η) → evalAt (G.map (mapRingHom ψ)) ξ η = 0) → P ∈ Z := by
    intro G hG P hon hvan
    rcases P with ⟨ξ, η⟩ | u
    · have hon' : evalAt F' ξ η = 0 := hon
      have hne := ordAff_ne_zero_of_eval F' _ ξ η hon' (hsmK.1 ξ η hon') (hvan ξ η rfl)
      have hr : (resultant F' (G.map (mapRingHom ψ))).IsRoot ξ := by
        by_contra hr
        rcases hG with rfl | rfl
        · exact hne (ordAff_eq_zero_of_not_root C.n F' hFKm hsmK _ hresKB ξ η hon' hr)
        · exact hne (ordAff_eq_zero_of_not_root C.n F' hFKm hsmK _ hresKQ ξ η hon' hr)
      refine hmemA ξ η ?_ hon'
      rcases hG with rfl | rfl
      · rw [hRdef, IsRoot, eval_mul, hr.eq_zero, zero_mul]
      · rw [hRdef, IsRoot, eval_mul, hr.eq_zero, mul_zero]
    · exact hmemI u hon
  -- every point of `Z` lies over a place
  have hinjE : Function.Injective (mapRingHom (embσ σ)) := Polynomial.map_injective _ (embσ σ).injective
  have hresmap : ∀ G : K[X][X], resultant (C.toPoly.map (mapRingHom (embσ σ))) (G.map (mapRingHom (embσ σ))) =
      (resultant C.toPoly G).map (embσ σ) := fun G => by
    show resultant _ _ (C.toPoly.map (mapRingHom (embσ σ))).natDegree (G.map (mapRingHom (embσ σ))).natDegree = _
    rw [natDegree_map_eq_of_injective hinjE, natDegree_map_eq_of_injective hinjE, resultant_map_map]
    rfl
  set RK := resultant C.toPoly (bivOfVec b) * resultant C.toPoly (Polynomial.C q) with hRKdef
  have hRmap : R = RK.map (embσ σ) := by
    rw [hRdef, hRKdef, Polynomial.map_mul, ← hresmap, ← hresmap, hF', hBdef, hBqdef,
      bivσ_map_psi σ _ (bivOfVec_int σ b hbint), bivσ_map_psi σ _ (C_int σ q hqint)]
  have hRK0 : RK ≠ 0 := fun h => hR0 (by rw [hRmap, h, Polynomial.map_zero])
  have hplace : ∀ P ∈ Z, ∃ v, OverPlσP (embσ σ) C v P := by
    intro P hP
    rcases Finset.mem_union.1 hP with hA | hI
    · obtain ⟨ξ, hξ, hP⟩ := Finset.mem_biUnion.1 hA
      obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hP
      have h0 : evalAt (C.toPoly.map (mapRingHom (embσ σ))) ξ η = 0 := by
        rw [← hF']; exact (mem_roots (hFKm.map _).ne_zero).1 (Multiset.mem_toFinset.1 hη)
      obtain ⟨v, hv, -⟩ := exists_place_of_pt C (embσ σ) hsm ξ η h0 RK hRK0 (by
        rw [eval₂_eq_eval_map, ← hRmap]; exact (mem_roots hR0).1 (Multiset.mem_toFinset.1 hξ))
      exact ⟨.inl v, hv⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨w, hw⟩ := exists_infPlace C (embσ σ) hC hsq hsm u (by
        rw [← hF']; exact (mem_roots htop0).1 (Multiset.mem_toFinset.1 hu))
      exact ⟨.inr w, hw⟩
  -- a place for each point
  have hdegT : (topF C.n F').natDegree = C.n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [coeff_topF_le, if_neg (by exact_mod_cast hk.not_ge)]
    · rw [coeff_topF_le, if_pos le_rfl, Nat.sub_self, ← hFKd, ← leadingCoeff, hFKm.leadingCoeff]; simp
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root (topF C.n F') (by
    rw [degree_eq_natDegree htop0, hdegT]; exact_mod_cast (show C.n ≠ 0 by omega))
  haveI : Nonempty (Place C) := ⟨(hplace _ (hmemI u₀ hu₀)).choose⟩
  set vOf : PtK3 𝕂 → Place C := fun P => Classical.epsilon fun v => OverPlσP (embσ σ) C v P with hvOfdef
  have hvOf : ∀ P ∈ Z, OverPlσP (embσ σ) C (vOf P) P := fun P hP => Classical.epsilon_spec (hplace P hP)
  -- the bridge at a point over a place
  have hqF : algebraMap K[X] (FF C) q ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq0)
  have hqR : InRK C (algebraMap K[X] (FF C) q) (cstK C.n q) := by
    have := inRK_vecX C hn q
    rw [← IsScalarTower.algebraMap_apply] at this
    exact this
  have hcst : ∀ k j, ‖σ ((cstK C.n q k).coeff j)‖ ≤ 1 := fun k j => by
    simp only [cstK]; split_ifs
    · exact hqint j
    · simp
  have hbr : ∀ v P, OverPlσP (embσ σ) C v P →
      (ordP C.n F' (vecOf C.n (B.map (mapRingHom ψ))) P).untopD 0 =
        (ordP C.n F' (vecOf C.n (Bq.map (mapRingHom ψ))) P).untopD 0 + (D₁ v - D₂ v) := by
    intro v P hv
    have h1 := untop_ordP_over C σ hC hsq hint hsmC hsmCI (fnOf C b) hN0 b rfl hbint v P hv
    have h2 := untop_ordP_over C σ hC hsq hint hsmC hsmCI _ hqF (cstK C.n q) hqR hcst v P hv
    rw [hF', hBdef, hBqdef, vecOf_bivσ_psi σ b hbint, vecOf_bivσ_C_psi σ C.n q hqint, ← cstK_map, h1, h2,
      hval v]
  -- per point of `Z`
  have hBKn : (B.map (mapRingHom ψ)).natDegree < C.n := lt_of_le_of_lt natDegree_map_le hBn
  have hBqKn : (Bq.map (mapRingHom ψ)).natDegree < C.n := lt_of_le_of_lt natDegree_map_le hBqn
  have hfinB : ∀ P ∈ Z, ordP C.n F' (vecOf C.n (B.map (mapRingHom ψ))) P ≠ ⊤ := fun P hP =>
    ordP_ne_top C.n F' hshK hFKm hFKd hsmK hsepK _ (by rw [bivOfVec_vecOf _ _ hBKn]; exact hresKB) P (hZ1 P hP)
  have hfinQ : ∀ P ∈ Z, ordP C.n F' (vecOf C.n (Bq.map (mapRingHom ψ))) P ≠ ⊤ := fun P hP =>
    ordP_ne_top C.n F' hshK hFKm hFKd hsmK hsepK _ (by rw [bivOfVec_vecOf _ _ hBqKn]; exact hresKQ) P (hZ1 P hP)
  have heqP : ∀ P ∈ Z, ordP C.n F' (vecOf C.n (B.map (mapRingHom ψ))) P =
      ordP C.n F' (vecOf C.n (Bq.map (mapRingHom ψ))) P + ((D₁ (vOf P) - D₂ (vOf P) : ℤ) : WithTop ℤ) :=
    fun P hP => by
      rw [← coe_untopD_eq (hfinB P hP), ← coe_untopD_eq (hfinQ P hP), hbr _ P (hvOf P hP), WithTop.coe_add]
  -- every point over a place where `D₁ − D₂ ≠ 0` is in `Z`
  have hZc : ∀ v P, D₁ v - D₂ v ≠ 0 → OverPlσP (embσ σ) C v P → P ∈ Z := by
    intro v P hne hv
    have hon : onCurveP C.n F' P := by
      rw [hF']; exact onCurve_of_over C (embσ σ) v P hv
    rcases P with ⟨ξ, η⟩ | u
    · by_contra hPZ
      have hon' : evalAt F' ξ η = 0 := hon
      have hvan : ∀ G : Biv p, (G = B ∨ G = Bq) → evalAt (G.map (mapRingHom ψ)) ξ η ≠ 0 := fun G hG h =>
        hPZ (hZ2 G hG _ hon fun ξ' η' he => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective he); exact h)
      have h0 : ∀ G : Biv p, (G = B ∨ G = Bq) → (G.map (mapRingHom ψ)).natDegree < C.n →
          ordP C.n F' (vecOf C.n (G.map (mapRingHom ψ))) (.inl (ξ, η)) = 0 := fun G hG hGn => by
        show ofENat (ordAff F' (bivOfVec (vecOf C.n (G.map (mapRingHom ψ)))) ξ η) = 0
        rw [bivOfVec_vecOf _ _ hGn, ordAff_eq_zero_of_ne F' _ ξ η hon' (hsmK.1 ξ η hon') (hvan G hG)]
        rfl
      have := hbr v _ hv
      rw [h0 B (Or.inl rfl) hBKn, h0 Bq (Or.inr rfl) hBqKn] at this
      simp at this
      exact hne this.symm
    · exact hZ2 B (Or.inl rfl) _ hon fun ξ η he => absurd he Sum.inr_ne_inl
  -- the reduced function
  refine ⟨vecOf C.n (B.map (mapRingHom (zmodK.comp red))), redPolyσ σ q, ?_, ?_, ?_⟩
  · obtain ⟨i, hu⟩ := hqunit
    intro h0
    have := congrArg (fun r => r.coeff i) h0
    simp only [redPolyσ, coeff_redP, toKKσ, coeff_map, coeff_zero] at this
    exact rd_ne_zero_of_norm_one (by rw [norm_embσ]; exact hu) this
  · intro Pb hPb
    rw [Finsupp.coe_sub, Pi.sub_apply] at hPb
    have hon : ∀ D : Divisor C, redDivσP σ C D Pb ≠ 0 → onCurveP C.n (redBivσ σ C.toPoly) Pb := by
      intro D hD
      rw [redDivσP_apply' σ C D Pb D.support subset_rfl] at hD
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
      have hpts := (mul_ne_zero_iff.1 hv).2
      rw [ptsRedσP_apply' σ C v (finite_over C σ hC hsm v), Nat.cast_ne_zero] at hpts
      obtain ⟨P, hP⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hpts)
      obtain ⟨hPv, hred⟩ := Finset.mem_filter.1 hP
      rw [Set.Finite.mem_toFinset] at hPv
      rw [← hFb, ← hred]
      exact onCurve_redPtP C.n F hsh hFm hFd P (by
        show onCurveP C.n F' P
        rw [hF']; exact onCurve_of_over C (embσ σ) v P hPv)
    by_cases h1 : redDivσP σ C D₁ Pb = 0
    · exact hon D₂ fun h2 => hPb (by rw [h1, h2, sub_zero])
    · exact hon D₁ h1
  · intro Pb hPb
    rw [← hFb] at hPb ⊢
    rw [← vecOf_bivσ_C_red σ C.n q hqint,
      spec_eq C.n M hn hnM F B hsmC hsh hFm hFd hBsh hBn hsmK hsepK hsmb hsepb' hresbB Z hZ1
        (hZ2 B (Or.inl rfl)) hresKB Pb hPb,
      spec_eq C.n M hn hnM F Bq hsmC hsh hFm hFd hBqsh hBqn hsmK hsepK hsmb hsepb' hresbQ Z hZ1
        (hZ2 Bq (Or.inr rfl)) hresKQ Pb hPb,
      Finset.sum_congr rfl fun P hP => heqP P (Finset.mem_filter.1 hP).1, Finset.sum_add_distrib,
      ← WithTop.coe_sum, sum_vOf_eq_redDiv σ C hC hsq hsm D₁ D₂ Z vOf hvOf hZc Pb, Finsupp.coe_sub, Pi.sub_apply]

end Main

end Risch.AlgC.M4.P7

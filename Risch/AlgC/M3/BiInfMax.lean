import Risch.AlgC.M3.PlaceInf3
import Risch.AlgC.M3.FibreInf3Arith
import Risch.AlgC.M3.ResDivInfAlg3

/-!
# ADR 0060 stage S3: M1-S4b (`biInf_max`) on K1 — local maximality of `biInf` at `t`

**Cyclic-specific** (ADR 0060 §6.2, option (b)). For a curve `E : wⁿ = U(t)` over a field `K` of
characteristic 0 with `U = tʳ·V`, `V(0) ≠ 0` (`g = gcd(n, r)`, `e = n/g`, `r' = r/g`), the basis
`bⱼ = wʲ/t^{⌊jr/n⌋}` is integral and locally maximal at `t`: an integral `z` with `tᵏ·z` in its span is
in its span. The proof embeds `FF E` into `Ck⸨s⸩` by `t ↦ sᵉ`, `w ↦ s^{r'}·W_ω(sᵉ)` (`W_ω(0) = ω`, any
`n`-th root of `V(0)`): `bⱼ ↦ s^{vⱼ}·W_ωʲ` with `vⱼ = j·r' mod e`, and an integral element has order
`≥ 0`; the classes `j mod e` do not interfere (`W_ω` is a series in `sᵉ`), and the `g` values `ωᵉ`
annihilate each class's polynomial of degree `< g`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.Hyp Risch.Super Risch.GC

section Embed

variable {K : Type} [Field K] {Ck : Type} [Field Ck] [Algebra K Ck]

/-- The expansion `K(t) → Ck⸨s⸩`, `t ↦ σ` (`σ` transcendental). -/
noncomputable def expandK (σ : LaurentSeries Ck) (hσ : IsTransc σ) : RatFunc K →+* LaurentSeries Ck :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp (algebraMap K Ck)) σ)
    fun p hp => by
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, Polynomial.coe_eval₂RingHom] at hp ⊢
      rw [← Polynomial.eval₂_map]
      have hm : p.map (algebraMap K Ck) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K Ck).injective).2 hp
      have := hσ _ hm
      rw [Polynomial.aeval_def] at this; convert this using 2; exact RingHom.ext fun c => Risch.GCInt.C_eq_algebraMap' c

lemma expandK_algebraMap (σ : LaurentSeries Ck) (hσ : IsTransc σ) (p : K[X]) :
    expandK σ hσ (algebraMap K[X] (RatFunc K) p) =
      p.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp (algebraMap K Ck)) σ := by
  rw [expandK, ← div_one (algebraMap K[X] (RatFunc K) p), ← map_one (algebraMap K[X] _),
    RatFunc.liftRingHom_apply_div, map_one, div_one]
  rfl

end Embed

section Order

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- A root of a monic polynomial over `Ck⟦s⟧` has order `≥ 0` (`Ck⟦s⟧` is integrally closed). -/
lemma orderTop_nonneg_of_root (x : LaurentSeries Ck) (p : (PowerSeries Ck)[X]) (hp : p.Monic)
    (hx : p.eval₂ (algebraMap (PowerSeries Ck) (LaurentSeries Ck)) x = 0) : 0 ≤ x.orderTop := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨p, hp, hx⟩ : IsIntegral (PowerSeries Ck) x)
  by_cases hy : (algebraMap (PowerSeries Ck) (LaurentSeries Ck) y) = 0
  · rw [hy, HahnSeries.orderTop_zero]; exact le_top
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy]
    exact_mod_cast (Risch.Hyp.order_ofPowerSeries_nonneg y)
end Order

section Series

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

lemma T_pow_single (k : ℕ) : (T : LaurentSeries Ck) ^ k = HahnSeries.single (k : ℤ) (1 : Ck) := by
  rw [show (T : LaurentSeries Ck) = HahnSeries.single (1 : ℤ) (1 : Ck) from rfl, HahnSeries.single_pow, one_pow,
    nsmul_eq_mul, mul_one]

lemma single_one_inv (a : ℤ) :
    (HahnSeries.single a (1 : Ck) : LaurentSeries Ck)⁻¹ = HahnSeries.single (-a) (1 : Ck) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl

/-- The coefficient extraction of one class: `(s^{vⱼ−e}·powN e (Pʲ))` at `s^{v−e}`. -/
lemma coeff_class {e : ℕ} (he : 0 < e) (P : PowerSeries Ck) (j v vj : ℕ) (hv : v < e) (hvj : vj < e) :
    (HahnSeries.single ((vj : ℤ) - e) (1 : Ck) * powN he (HahnSeries.ofPowerSeries ℤ Ck (P ^ j))).coeff
      ((v : ℤ) - e) = if vj = v then PowerSeries.constantCoeff P ^ j else 0 := by
  rw [show ((v : ℤ) - e) = ((v : ℤ) - vj) + ((vj : ℤ) - e) by ring, HahnSeries.coeff_single_mul_add, one_mul]
  split_ifs with h
  · rw [h, sub_self, show (0 : ℤ) = (e : ℤ) * 0 by ring, powN_coeff_mul, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      Risch.GC.coeff_ofPS_nat, PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  · apply powN_coeff_not_dvd
    rintro ⟨k, hk⟩
    have h1 : k = 0 := by
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · nlinarith
      · exact hk0
      · nlinarith
    rw [h1, mul_zero] at hk
    omega

end Series

section Max

lemma nthRoots_facts' {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] {n : ℕ} (hn : 0 < n) {c : Ck}
    (hc : c ≠ 0) : (nthRoots n c).Nodup ∧ (nthRoots n c).card = n := by
  have hsep : (X ^ n - Polynomial.C c).Separable :=
    separable_X_pow_sub_C c (by exact_mod_cast hn.ne') hc
  refine ⟨nodup_roots hsep, ?_⟩
  rw [nthRoots, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {E : Curve K} [Fact (Irreducible E.toPolyK)]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

/-- `σ = sᵉ` is transcendental. -/
lemma isTransc_Tpow {e : ℕ} (he : 0 < e) : IsTransc ((T : LaurentSeries Ck) ^ e) := by
  intro p hp h0
  rw [← powN_kap he, kap_eq] at h0
  have h1 : HahnSeries.ofPowerSeries ℤ Ck (p : PowerSeries Ck) = 0 := by
    have hinj : Function.Injective (powN (C := Ck) he) := HahnSeries.embDomain_injective
    exact hinj (h0.trans (map_zero _).symm)
  rw [← map_zero (HahnSeries.ofPowerSeries ℤ Ck)] at h1
  exact hp (Polynomial.coe_eq_zero_iff.1 (HahnSeries.ofPowerSeries_injective h1))

/-- **The embedding at infinity** `t ↦ sᵉ`, `w ↦ s^{r'}·W` with `W = powN e (κ·H)`, `H = V(s)^{1/n}`,
`W(0) = ω`, for any `ω` with `ωⁿ = V(0)`. -/
theorem exists_embed_inf {n r e r' : ℕ} {U V : K[X]} (hE : E.toPolyK = X ^ n - Polynomial.C (algebraMap K[X] (RatFunc K) U))
    (hUV : U = X ^ r * V) (hV0 : V.coeff 0 ≠ 0) (hn0 : 0 < n) (he : 0 < e) (hrn : r' * n = e * r)
    (ω : Ck) (hω : ω ^ n = algebraMap K Ck (V.coeff 0)) :
    ∃ (φ : FF E →+* LaurentSeries Ck) (P : PowerSeries Ck),
      φ (xF E) = (T : LaurentSeries Ck) ^ e ∧
      φ (yF E) = (T : LaurentSeries Ck) ^ r' * powN he (HahnSeries.ofPowerSeries ℤ Ck P) ∧
      PowerSeries.constantCoeff P = ω ∧
      ∀ a : K[X], φ (algebraMap K[X] (FF E) a) =
        a.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp (algebraMap K Ck)) ((T : LaurentSeries Ck) ^ e) := by
  classical
  set σ : LaurentSeries Ck := (T : LaurentSeries Ck) ^ e with hσ
  have hσT : IsTransc σ := isTransc_Tpow he
  set Vc : Ck[X] := V.map (algebraMap K Ck) with hVc
  have hVc0 : PowerSeries.constantCoeff (Vc : PowerSeries Ck) = algebraMap K Ck (V.coeff 0) := by
    rw [ofPS_coe_constantCoeff, hVc, Polynomial.coeff_map]
  have hne : PowerSeries.constantCoeff (Vc : PowerSeries Ck) ≠ 0 := by
    rw [hVc0]; exact (_root_.map_ne_zero _).2 hV0
  set H := rootPS hn0 (Vc : PowerSeries Ck) hne with hH
  have hHn : H ^ n = (Vc : PowerSeries Ck) := rootPS_pow hn0 _ hne
  set h₀ := PowerSeries.constantCoeff H with hh₀
  have hh₀ne : h₀ ≠ 0 := rootPS_constantCoeff hn0 _ hne
  have hh₀n : h₀ ^ n = algebraMap K Ck (V.coeff 0) := by rw [hh₀, ← map_pow, hHn, hVc0]
  set κ := ω / h₀ with hκ
  have hκn : κ ^ n = 1 := by rw [hκ, div_pow, hω, hh₀n, div_self ((_root_.map_ne_zero _).2 hV0)]
  set P : PowerSeries Ck := PowerSeries.C κ * H with hP
  have hP0 : PowerSeries.constantCoeff P = ω := by
    rw [hP, map_mul, PowerSeries.constantCoeff_C, ← hh₀, hκ, div_mul_cancel₀ _ hh₀ne]
  set W : LaurentSeries Ck := powN he (HahnSeries.ofPowerSeries ℤ Ck P) with hW
  set Y : LaurentSeries Ck := (T : LaurentSeries Ck) ^ r' * W with hY
  have hWn : W ^ n = Polynomial.aeval σ Vc := by
    rw [hW, ← map_pow, ← map_pow, hP, mul_pow, ← map_pow, hκn, map_one, one_mul, hHn, ← kap_eq, powN_kap]
  have hCa : (HahnSeries.C : Ck →+* LaurentSeries Ck) = algebraMap Ck (LaurentSeries Ck) :=
    RingHom.ext fun c => Risch.GCInt.C_eq_algebraMap' c
  have hVe : Polynomial.aeval σ Vc = V.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp (algebraMap K Ck)) σ := by
    rw [Polynomial.aeval_def, hVc, Polynomial.eval₂_map, hCa]
  have h0 : E.toPolyK.eval₂ (expandK σ hσT) Y = 0 := by
    rw [hE, eval₂_sub, eval₂_X_pow, eval₂_C, expandK_algebraMap, hUV, eval₂_mul, eval₂_X_pow, hY,
      mul_pow, hWn, hVe, hσ, ← pow_mul, ← pow_mul, hrn, sub_self]
  refine ⟨AdjoinRoot.lift (expandK σ hσT) Y h0, P, ?_, AdjoinRoot.lift_root _, hP0, fun a => ?_⟩
  · rw [xF, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, ← RatFunc.algebraMap_X, expandK_algebraMap,
      eval₂_X]
  · rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF E), AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
      expandK_algebraMap]

/-- An integral element has order `≥ 0` under an embedding `t ↦ sᵉ`. -/
lemma orderTop_nonneg_of_integral (φ : FF E →+* LaurentSeries Ck) {e : ℕ}
    (hφ : ∀ a : K[X], φ (algebraMap K[X] (FF E) a) =
      a.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp (algebraMap K Ck)) ((T : LaurentSeries Ck) ^ e))
    (z : FF E) (hz : IsIntegral K[X] z) : 0 ≤ (φ z).orderTop := by
  obtain ⟨p, hpm, hpz⟩ := hz
  set f : K[X] →+* PowerSeries Ck :=
    Polynomial.eval₂RingHom ((PowerSeries.C : Ck →+* PowerSeries Ck).comp (algebraMap K Ck)) (PowerSeries.X ^ e)
    with hfdef
  have hf : (algebraMap (PowerSeries Ck) (LaurentSeries Ck)).comp f = φ.comp (algebraMap K[X] (FF E)) := by
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, hφ, hfdef, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    congr 1
    · refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply]
      rw [HahnSeries.algebraMap_apply', Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
    · rw [map_pow, HahnSeries.algebraMap_apply', Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_X]; rfl
  apply orderTop_nonneg_of_root (φ z) (p.map f) (hpm.map f)
  rw [Polynomial.eval₂_map, hf, ← Polynomial.hom_eval₂, hpz, map_zero]

/-- **The constant step.** If `t⁻¹·Σⱼ cⱼ bⱼ` (constants `cⱼ ∈ K`) is integral, every `cⱼ` is `0`. -/
theorem consts_zero {n r e r' : ℕ} {U V : K[X]}
    (hE : E.toPolyK = X ^ n - Polynomial.C (algebraMap K[X] (RatFunc K) U))
    (hUV : U = X ^ r * V) (hV0 : V.coeff 0 ≠ 0) (hn0 : 0 < n) (he : 0 < e) (hrn : r' * n = e * r)
    (c : ℕ → K)
    (hint : IsIntegral K[X] ((∑ j ∈ Finset.range n,
      algebraMap K (FF E) (c j) * (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹)) * (xF E)⁻¹)) :
    ∀ j < n, c j = 0 := by
  classical
  let Ck := AlgebraicClosure K
  have hV0' : algebraMap K Ck (V.coeff 0) ≠ 0 := (_root_.map_ne_zero _).2 hV0
  -- the class sums vanish at every `n`-th root of `V(0)`
  have key : ∀ ω ∈ (nthRoots n (algebraMap K Ck (V.coeff 0))).toFinset, ∀ v < e,
      (∑ j ∈ Finset.range n, if j * r' % e = v then algebraMap K Ck (c j) * ω ^ j else 0) = 0 := by
    intro ω hω v hv
    have hωn : ω ^ n = algebraMap K Ck (V.coeff 0) := by
      rw [Multiset.mem_toFinset, mem_nthRoots hn0] at hω; exact hω
    obtain ⟨φ, P, hx, hy, hP0, hφ⟩ := exists_embed_inf (Ck := Ck) hE hUV hV0 hn0 he hrn ω hωn
    have h0 := orderTop_nonneg_of_integral φ hφ _ hint
    have hc := (Risch.GC.le_orderTop_iff_coeff _ 0).1 h0 ((v : ℤ) - e) (by omega)
    have hconst : ∀ a : K, φ (algebraMap K (FF E) a) = HahnSeries.C (algebraMap K Ck a) := by
      intro a
      rw [IsScalarTower.algebraMap_apply K K[X] (FF E), hφ, Polynomial.algebraMap_apply,
        Polynomial.eval₂_C]; rfl
    have hterm : ∀ j, φ (algebraMap K (FF E) (c j) * (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹) * (xF E)⁻¹) =
        HahnSeries.C (algebraMap K Ck (c j)) * (HahnSeries.single (((j * r' % e : ℕ) : ℤ) - e) (1 : Ck) *
          powN he (HahnSeries.ofPowerSeries ℤ Ck (P ^ j))) := by
      intro j
      rw [map_mul, map_mul, map_mul, map_pow, map_inv₀, map_pow, map_inv₀, hconst, hx, hy, mul_pow, ← map_pow,
        ← map_pow]
      simp only [show (T : LaurentSeries Ck) = HahnSeries.single (1 : ℤ) (1 : Ck) from rfl, HahnSeries.single_pow,
        one_pow, single_one_inv]
      have hsplit : (j • ((r' : ℕ) • (1 : ℤ))) + -((j * r' / e) • ((e : ℕ) • (1 : ℤ))) + -((e : ℕ) • (1 : ℤ)) =
          ((j * r' % e : ℕ) : ℤ) - e := by
        have := Nat.div_add_mod (j * r') e
        simp only [nsmul_eq_mul, mul_one]
        push_cast; nlinarith
      calc _ = HahnSeries.C (algebraMap K Ck (c j)) * ((HahnSeries.single (j • ((r' : ℕ) • (1 : ℤ))) (1 : Ck) *
            HahnSeries.single (-((j * r' / e) • ((e : ℕ) • (1 : ℤ)))) (1 : Ck) *
            HahnSeries.single (-((e : ℕ) • (1 : ℤ))) (1 : Ck)) *
            powN he (HahnSeries.ofPowerSeries ℤ Ck (P ^ j))) := by ring
        _ = _ := by rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one, hsplit]
    have hsum : φ ((∑ j ∈ Finset.range n,
        algebraMap K (FF E) (c j) * (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹)) * (xF E)⁻¹) =
        ∑ j ∈ Finset.range n, HahnSeries.C (algebraMap K Ck (c j)) *
          (HahnSeries.single (((j * r' % e : ℕ) : ℤ) - e) (1 : Ck) * powN he (HahnSeries.ofPowerSeries ℤ Ck (P ^ j))) := by
      rw [Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun j _ => hterm j
    rw [hsum, HahnSeries.coeff_sum] at hc
    refine Eq.trans ?_ hc
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_class he P j v _ hv (Nat.mod_lt _ he), hP0, smul_eq_mul]
    split_ifs <;> simp
  -- each class polynomial has `n` roots and degree `< n`
  intro j₀ hj₀
  set v := j₀ * r' % e with hv
  set Q : Ck[X] := ∑ j ∈ Finset.range n, if j * r' % e = v then Polynomial.C (algebraMap K Ck (c j)) * X ^ j else 0
    with hQ
  have hQe : ∀ ω ∈ (nthRoots n (algebraMap K Ck (V.coeff 0))).toFinset, Q.eval ω = 0 := by
    intro ω hω
    rw [← key ω hω v (Nat.mod_lt _ he), hQ, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hdeg : Q.natDegree < (nthRoots n (algebraMap K Ck (V.coeff 0))).toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup (nthRoots_facts' hn0 hV0').1, (nthRoots_facts' hn0 hV0').2]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun j hj => ?_) (by omega)
    split_ifs
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hj; omega)
    · simp
  have hQ0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q _ hQe hdeg
  have hcoef := congrArg (fun p => Polynomial.coeff p j₀) hQ0
  simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoef
  rw [Finset.sum_eq_single j₀] at hcoef
  · rw [if_pos rfl, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at hcoef
    exact (_root_.map_eq_zero_iff _ (algebraMap K Ck).injective).1 hcoef
  · intro j _ hj
    split_ifs
    · rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 hj₀) h

/-- `yⁿ = U(x)` in `FF E`. -/
lemma yF_pow_eq {n : ℕ} {U : K[X]} (hE : E.toPolyK = X ^ n - Polynomial.C (algebraMap K[X] (RatFunc K) U)) :
    yF E ^ n = algebraMap K[X] (FF E) U := by
  have h : AdjoinRoot.mk E.toPolyK (X ^ n - Polynomial.C (algebraMap K[X] (RatFunc K) U)) = 0 := by
    rw [← hE]; exact AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  rw [yF, h, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF E), AdjoinRoot.algebraMap_eq]

/-- **The basis elements are integral.** -/
lemma b_integral {n r e r' : ℕ} {U V : K[X]}
    (hE : E.toPolyK = X ^ n - Polynomial.C (algebraMap K[X] (RatFunc K) U))
    (hUV : U = X ^ r * V) (hn0 : 0 < n) (he : 0 < e) (hrn : r' * n = e * r) (j : ℕ) :
    IsIntegral K[X] (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹) := by
  have hle : n * (j * r' / e) ≤ r * j := by
    have h1 : e * (j * r' / e) ≤ j * r' := Nat.mul_div_le _ _
    have h2 : n * (e * (j * r' / e)) ≤ n * (j * r') := Nat.mul_le_mul_left _ h1
    have h3 : e * (n * (j * r' / e)) ≤ e * (r * j) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 he
  refine ⟨X ^ n - Polynomial.C (X ^ (r * j - n * (j * r' / e)) * V ^ j), monic_X_pow_sub_C _ hn0.ne', ?_⟩
  have hx0 := Risch.GC.K.xF_ne_zero E
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, mul_pow, ← pow_mul, mul_comm j n, pow_mul, yF_pow_eq hE, hUV,
    inv_pow, ← pow_mul, map_mul, map_pow, ← Risch.GC.K.xF_eq_algebraMap, map_mul, map_pow, map_pow,
    ← Risch.GC.K.xF_eq_algebraMap]
  field_simp
  rw [← pow_add, mul_comm (j * r' / e) n, Nat.add_sub_cancel' hle, mul_pow, ← pow_mul, mul_comm r j]

/-- **Local maximality at `t`** (generic form of M1-S4b on K1). -/
theorem local_max {r e r' : ℕ} {U V : K[X]}
    (hE : E.toPolyK = X ^ E.n - Polynomial.C (algebraMap K[X] (RatFunc K) U))
    (hUV : U = X ^ r * V) (hV0 : V.coeff 0 ≠ 0) (hn0 : 0 < E.n) (he : 0 < e) (hrn : r' * E.n = e * r)
    (B : OrderBasis K) (hB : ∀ j : Fin E.n, B.elem E j = yF E ^ (j : ℕ) * ((xF E) ^ ((j : ℕ) * r' / e))⁻¹) :
    (∀ j, IsIntegral K[X] (B.elem E j)) ∧
    ∀ z : FF E, IsIntegral K[X] z → (∃ k : ℕ, (X : K[X]) ^ k • z ∈ B.span E) → z ∈ B.span E := by
  classical
  have hbI : ∀ j, IsIntegral K[X] (B.elem E j) := fun j => by
    rw [hB]; exact b_integral hE hUV hn0 he hrn j
  refine ⟨hbI, ?_⟩
  -- the step `X • z ∈ span → z ∈ span`
  have step : ∀ z : FF E, IsIntegral K[X] z → (X : K[X]) • z ∈ B.span E → z ∈ B.span E := by
    intro z hz hXz
    rw [OrderBasis.span, Submodule.mem_span_range_iff_exists_fun] at hXz
    obtain ⟨f, hf⟩ := hXz
    set c : ℕ → K := fun j => if h : j < E.n then (f ⟨j, h⟩).coeff 0 else 0 with hc
    set z' := ∑ j : Fin E.n, (f j).divX • B.elem E j with hz'
    have hdec : ∀ j : Fin E.n, f j • B.elem E j =
        (X : K[X]) • ((f j).divX • B.elem E j) + algebraMap K (FF E) (c j) * B.elem E j := by
      intro j
      have h1 := Polynomial.X_mul_divX_add (f j)
      conv_lhs => rw [← h1]
      rw [add_smul, smul_smul, Algebra.smul_def (Polynomial.C _)]
      simp only [hc, dif_pos j.2]
      rw [IsScalarTower.algebraMap_apply K K[X] (FF E)]
      rfl
    have hXinv : ∀ w : FF E, (X : K[X]) • w = xF E * w := fun w => by
      rw [Algebra.smul_def, Risch.GC.K.xF_eq_algebraMap]
    have hx0 := Risch.GC.K.xF_ne_zero E
    have hy : (∑ j ∈ Finset.range E.n, algebraMap K (FF E) (c j) * (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹)) *
        (xF E)⁻¹ = z - z' := by
      have hsum : xF E * z = xF E * z' + ∑ j : Fin E.n, algebraMap K (FF E) (c j) * B.elem E j := by
        rw [← hXinv, ← hf, hz', Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hdec j, hXinv]
      have h2 : ∑ j : Fin E.n, algebraMap K (FF E) (c j) * B.elem E j =
          ∑ j ∈ Finset.range E.n, algebraMap K (FF E) (c j) * (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by rw [hB]
      have h4 : ∑ j : Fin E.n, algebraMap K (FF E) (c j) * B.elem E j = xF E * (z - z') := by
        rw [mul_sub, hsum]; ring
      rw [← h2, h4, mul_comm, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    have hint : IsIntegral K[X] ((∑ j ∈ Finset.range E.n,
        algebraMap K (FF E) (c j) * (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹)) * (xF E)⁻¹) := by
      rw [hy]
      exact hz.sub (IsIntegral.sum _ fun j _ => (hbI j).smul _)
    have hc0 := consts_zero hE hUV hV0 hn0 he hrn c hint
    have hzz : z = z' := by
      have h0 : (∑ j ∈ Finset.range E.n,
          algebraMap K (FF E) (c j) * (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hc0 j (Finset.mem_range.1 hj), map_zero, zero_mul]
      rw [h0, zero_mul] at hy
      exact (sub_eq_zero.1 hy.symm)
    rw [hzz, hz']
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  intro z hz ⟨k, hk⟩
  induction k generalizing z with
  | zero => rwa [pow_zero, one_smul] at hk
  | succ k ih =>
    refine step z hz (ih _ (hz.smul _) ?_)
    rwa [pow_succ, mul_smul] at hk

end Max

section K1

open CompPoly Risch.G5 Risch.AlgC.M1

local notation "tp" => CPolynomial.toPoly

/-- **M1-S4b (`biInf_max`) on K1** (ADR 0060 §6.2, option (b); cyclic-specific): the basis at
infinity `bⱼ = wʲ/t^{⌊jr/n⌋}` is integral and locally maximal at `t`. M1-S4b's signed text with
`superM1` → `kumSqf`. -/
theorem biInf_max3 (C : Curve) [Fact (Irreducible C.atInf.toPolyK)] (h : kumSqf C = true) :
    (∀ j, IsIntegral (Polynomial ℚ) ((biInf C).elem C.atInf j)) ∧
    ∀ z : FF C.atInf, IsIntegral (Polynomial ℚ) z →
      (∃ k : ℕ, (Polynomial.X : Polynomial ℚ) ^ k • z ∈ (biInf C).span C.atInf) →
      z ∈ (biInf C).span C.atInf := by
  classical
  obtain ⟨hn2, hDn, he1, heg, hrg, -, -, hU, hUr, hℓ, -, -, hsU, hdenT, -, -, -⟩ := inf3_ctx h
  set D := infData3 C with hD
  -- `U = tʳ·V`, `V(0) = ℓ`
  have hdvd : (X : ℚ[X]) ^ D.r ∣ tp D.U := Polynomial.X_pow_dvd_iff.2 hU
  obtain ⟨V, hV⟩ := hdvd
  have hV0 : V.coeff 0 ≠ 0 := by
    have := congrArg (fun p => Polynomial.coeff p D.r) hV
    simp only [Polynomial.coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at this
    rw [← this, hUr]; exact hℓ
  have hE : C.atInf.toPolyK = X ^ C.atInf.n - Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) (tp D.U)) := by
    rw [Curve.toPolyK, toPoly_of_superF C.atInf hsU, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
  have hnC : C.atInf.n = C.n := rfl
  have hrn : D.r' * C.atInf.n = D.e * D.r := by rw [hnC, ← hDn, ← heg, ← hrg]; ring
  have hg0 : 0 < D.g := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at heg; omega
  refine local_max (E := C.atInf) (r := D.r) (e := D.e) (r' := D.r') hE hV hV0 (by rw [hnC]; omega) (by omega) hrn
    (biInf C) fun j => ?_
  have hj : (j : ℕ) < C.n := j.2
  haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf_kum C h)⟩
  rw [biInf_elem j _ (hdenT j hj)]
  congr 3
  rw [← hDn, ← heg, ← hrg, ← mul_assoc, Nat.mul_div_mul_right _ _ hg0]

end K1

end Risch.AlgC.M3

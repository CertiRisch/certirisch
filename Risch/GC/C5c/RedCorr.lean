import Risch.GC.C5c.ZqPID
import Risch.GC.C5c.RedIneq

/-!
# ADR 0065 C5c-3, S1: places under a field isomorphism (§19.24)

Generic (`corrHOS`, `val_corrHOS`): two Dedekind domains `R₁ ⊆ L₁`, `R₂ ⊆ L₂` with fraction fields linked by a ring
isomorphism `ψ : L₁ ≃+* L₂`. If `ψ` maps `R₁` into the valuation ring of a height-one prime `Q` of `R₂`, then
`P = {y ∈ R₁ | v_Q(ψ y) < 1}` is a height-one prime of `R₁` and `v_P = v_Q ∘ ψ` on all of `L₁`.

Applied with `ψ = φ` (a prime of `OC C.atInf` not over `t` gives a finite place of `C`) and `ψ = φ⁻¹` (a finite place
with `x ≠ 0` gives a prime of `OC C.atInf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open IsDedekindDomain

section Generic

variable {R₁ R₂ L₁ L₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁] [Field L₁] [Algebra R₁ L₁] [IsFractionRing R₁ L₁]
  [CommRing R₂] [IsDedekindDomain R₂] [Field L₂] [Algebra R₂ L₂] [IsFractionRing R₂ L₂]
  (ψ : L₁ ≃+* L₂) (Q : HeightOneSpectrum R₂)
  (hint : ∀ y : R₁, Q.valuation L₂ (ψ (algebraMap R₁ L₁ y)) ≤ 1)

/-- `{y ∈ R₁ | v_Q(ψ y) < 1}`. -/
def corrIdeal : Ideal R₁ where
  carrier := {y | Q.valuation L₂ (ψ (algebraMap R₁ L₁ y)) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c y hy := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    calc _ ≤ 1 * Q.valuation L₂ (ψ (algebraMap R₁ L₁ y)) := by gcongr; exact hint c
      _ < 1 := by rwa [one_mul]

include hint in
lemma corrIdeal_isPrime : (corrIdeal ψ Q hint).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : R₁) ∈ corrIdeal ψ Q hint := by rw [h]; trivial
    change Q.valuation L₂ (ψ (algebraMap R₁ L₁ 1)) < 1 at this
    simp at this
  · change Q.valuation L₂ (ψ (algebraMap R₁ L₁ (a * b))) < 1 at hab
    rw [map_mul, map_mul, map_mul] at hab
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    have ha' : ¬ Q.valuation L₂ (ψ (algebraMap R₁ L₁ a)) < 1 := ha
    have hb' : ¬ Q.valuation L₂ (ψ (algebraMap R₁ L₁ b)) < 1 := hb
    have ha1 := le_antisymm (hint a) (not_lt.1 ha')
    have hb1 := le_antisymm (hint b) (not_lt.1 hb')
    rw [ha1, hb1, one_mul] at hab
    exact lt_irrefl _ hab

include hint in
lemma corrIdeal_ne_bot : corrIdeal ψ Q hint ≠ ⊥ := by
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Q.ne_bot
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₁) (ψ.symm (algebraMap R₂ L₂ q))
  simp only at hs
  have hs0 : (s : R₁) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hdiv : IsLocalization.mk' L₁ a s = algebraMap R₁ L₁ a / algebraMap R₁ L₁ s := IsFractionRing.mk'_eq_div s
  have hsL : algebraMap R₁ L₁ s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R₁ L₁)).2 hs0
  have ha : ψ (algebraMap R₁ L₁ a) = algebraMap R₂ L₂ q * ψ (algebraMap R₁ L₁ s) := by
    rw [← ψ.apply_symm_apply (algebraMap R₂ L₂ q), ← hs, hdiv, ← map_mul, div_mul_cancel₀ _ hsL]
  intro hbot
  have hmem : a ∈ corrIdeal ψ Q hint := by
    change Q.valuation L₂ _ < 1
    rw [ha, map_mul]
    calc _ ≤ Q.valuation L₂ (algebraMap R₂ L₂ q) * 1 := by gcongr; exact hint s
      _ < 1 := by rw [mul_one, HeightOneSpectrum.valuation_of_algebraMap]; exact (Q.intValuation_lt_one_iff_mem q).2 hq
  rw [hbot, Ideal.mem_bot] at hmem
  apply hq0
  have h0 : algebraMap R₂ L₂ q = 0 := by
    have : ψ (algebraMap R₁ L₁ a) = 0 := by rw [hmem, map_zero, map_zero]
    rw [ha] at this
    exact (mul_eq_zero.1 this).resolve_right fun h => hsL (ψ.injective (h.trans (map_zero ψ).symm))
  exact (map_eq_zero_iff _ (IsFractionRing.injective R₂ L₂)).1 h0

/-- The height-one prime of `R₁` under `Q`. -/
noncomputable def corrHOS : HeightOneSpectrum R₁ :=
  ⟨corrIdeal ψ Q hint, corrIdeal_isPrime ψ Q hint, corrIdeal_ne_bot ψ Q hint⟩

include hint in
lemma val_le_one_of_corr {z : L₁} (hz : (corrHOS ψ Q hint).valuation L₁ z ≤ 1) :
    Q.valuation L₂ (ψ z) ≤ 1 := by
  obtain ⟨n, d, hnd⟩ := (corrHOS ψ Q hint).exists_primeCompl_mul_eq_of_integer z hz
  have hd : Q.valuation L₂ (ψ (algebraMap R₁ L₁ d)) = 1 :=
    le_antisymm (hint d) (not_lt.1 d.2)
  have := congrArg (fun w => Q.valuation L₂ (ψ w)) hnd
  simp only [map_mul, hd, mul_one] at this
  rw [this]; exact hint n

include hint in
lemma val_eq_one_of_corr {z : L₁} (hz : (corrHOS ψ Q hint).valuation L₁ z = 1) :
    Q.valuation L₂ (ψ z) = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := val_le_one_of_corr ψ Q hint hz.le
  have h2 := val_le_one_of_corr ψ Q hint (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])
  rw [map_inv₀, map_inv₀] at h2
  have hne : Q.valuation L₂ (ψ z) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact fun h => hz0 (ψ.injective (h.trans (map_zero ψ).symm))
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)

include hint in
/-- **`v_P = v_Q ∘ ψ`.** -/
theorem val_corrHOS (z : L₁) : (corrHOS ψ Q hint).valuation L₁ z = Q.valuation L₂ (ψ z) := by
  set P := corrHOS ψ Q hint
  have hψ0 : ∀ w : L₁, w ≠ 0 → Q.valuation L₂ (ψ w) ≠ 0 := fun w hw => by
    rw [Ne, map_eq_zero]; exact fun h => hw (ψ.injective (h.trans (map_zero ψ).symm))
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L₁
  have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hexp1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  -- `v_Q(ψ π) < 1`
  have hπlt : Q.valuation L₂ (ψ π) < 1 := by
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer π (by rw [hπ]; exact hexp1.le)
    have hd : Q.valuation L₂ (ψ (algebraMap R₁ L₁ d)) = 1 := le_antisymm (hint d) (not_lt.1 d.2)
    have hdP : P.valuation L₁ (algebraMap R₁ L₁ d) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact (P.intValuation_eq_one_iff).2 d.2
    have hn : n ∈ P.asIdeal := by
      have h' : P.valuation L₁ (algebraMap R₁ L₁ n) < 1 := by rw [← hnd, map_mul, hπ, hdP, mul_one]; exact hexp1
      exact (P.valuation_lt_one_iff_mem n).1 h'
    have := congrArg (fun w => Q.valuation L₂ (ψ w)) hnd
    simp only [map_mul, hd, mul_one] at this
    rw [this]; exact hn
  set k : ℤ := -WithZero.log (Q.valuation L₂ (ψ π))
  have hk : Q.valuation L₂ (ψ π) = WithZero.exp (-k) := by rw [neg_neg, WithZero.exp_log (hψ0 π hπ0)]
  -- every `z ≠ 0` is `π^n·unit`
  have hform : ∀ z : L₁, z ≠ 0 →
      WithZero.log (Q.valuation L₂ (ψ z)) = k * WithZero.log (P.valuation L₁ z) := by
    intro z hz
    have hPz : P.valuation L₁ z ≠ 0 := by rwa [Ne, map_eq_zero]
    set n : ℤ := -WithZero.log (P.valuation L₁ z)
    have hunit : P.valuation L₁ (z * π ^ (-n)) = 1 := by
      rw [map_mul, map_zpow₀, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_log hPz, ← WithZero.exp_add,
        ← WithZero.exp_zero, WithZero.exp_inj]
      simp only [n, smul_eq_mul]; ring
    have h1 := val_eq_one_of_corr ψ Q hint hunit
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, hk, ← WithZero.exp_zsmul, ← WithZero.exp_log (hψ0 z hz),
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at h1
    simp only [smul_eq_mul, n] at h1
    linarith
  -- `k = 1`, from a uniformizer of `Q`
  obtain ⟨ρ, hρ⟩ := Q.valuation_exists_uniformizer L₂
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [map_zero] at hρ; exact WithZero.exp_ne_zero hρ.symm
  have hk1 : k = 1 := by
    have hσ : ψ.symm ρ ≠ 0 := fun h => hρ0 (by rw [← ψ.apply_symm_apply ρ, h, map_zero])
    have h := hform (ψ.symm ρ) hσ
    rw [RingEquiv.apply_symm_apply, hρ, WithZero.log_exp] at h
    have hkpos : 0 < k := by
      have : WithZero.exp (-k) < 1 := hk ▸ hπlt
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at this; omega
    have : k * (-WithZero.log (P.valuation L₁ (ψ.symm ρ))) = 1 := by linarith
    exact Int.eq_one_of_mul_eq_one_right hkpos.le this
  -- conclusion
  by_cases hz : z = 0
  · rw [hz, map_zero, map_zero, map_zero]
  · have hPz : P.valuation L₁ z ≠ 0 := by rwa [Ne, map_eq_zero]
    rw [← WithZero.exp_log hPz, ← WithZero.exp_log (hψ0 z hz), hform z hz, hk1, one_mul]

end Generic

/-! ## Roots of monic polynomials with integral coefficients -/

lemma val_le_one_of_root {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    {p : Polynomial L} (hp : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1) {z : L} (hz : p.eval z = 0) : v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set n := p.natDegree
  have hz0 : v z ≠ 0 := (zero_lt_one.trans hlt).ne'
  have hn : 0 < n := by
    by_contra h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp (by omega)
    rw [this, Polynomial.eval_one] at hz
    exact one_ne_zero hz
  have heval : z ^ n = -∑ i ∈ Finset.range n, p.coeff i * z ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hp, one_mul] at hz
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hz
  have hbound : v (∑ i ∈ Finset.range n, p.coeff i * z ^ i) ≤ v z ^ (n - 1) := by
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (p.coeff i) * v z ^ i ≤ 1 * v z ^ i := by gcongr; exact hc i
      _ = v z ^ i := one_mul _
      _ ≤ v z ^ (n - 1) := pow_le_pow_right₀ hlt.le (by rw [Finset.mem_range] at hi; omega)
  have := congrArg v heval
  rw [Valuation.map_neg, map_pow] at this
  have h2 : v z ^ n ≤ v z ^ (n - 1) := this ▸ hbound
  have h3 : v z ^ (n - 1) < v z ^ n := pow_lt_pow_right₀ hlt (by omega)
  exact absurd h2 (not_le.2 h3)

/-! ## The two GC/K instances -/

section GCK

open Polynomial Risch.GC Risch.GC.K

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

local notation "tI" => algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X
local notation "xI" => algebraMap (Polynomial F) (K.OC C) Polynomial.X

/-- `φ⁻¹(c(t)) = c(1/x)`. -/
lemma phiInv_poly_eq (c : Polynomial F) :
    (K.phiInf C).symm (algebraMap (Polynomial F) (FF C.atInf) c) = eval₂ (algebraMap F (FF C)) (xF C)⁻¹ c := by
  apply (K.phiInf C).injective
  rw [RingEquiv.apply_symm_apply]
  have h := Polynomial.hom_eval₂ c (algebraMap F (FF C)) (K.phiInf C : FF C →+* FF C.atInf) (xF C)⁻¹
  simp only [RingHom.coe_coe] at h
  rw [h, map_inv₀, K.phiInf_xF, inv_inv, algebraMap_eq_eval₂ (FF C.atInf) c, ← xF_atInf_eq C]
  congr 1
  ext a
  exact (K.phiInf_const C a).symm

lemma val_x_of_not_mem (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) : v.valuation (FF C) (xF C) = 1 := by
  rw [xF_eq_algebraMap, IsScalarTower.algebraMap_apply (Polynomial F) (K.OC C) (FF C),
    HeightOneSpectrum.valuation_of_algebraMap]
  exact (v.intValuation_eq_one_iff).2 hx

lemma val_phiInv_poly_le (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) (c : Polynomial F) :
    v.valuation (FF C) ((K.phiInf C).symm (algebraMap (Polynomial F) (FF C.atInf) c)) ≤ 1 := by
  rw [phiInv_poly_eq, Polynomial.eval₂_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow, map_inv₀, val_x_of_not_mem v hx, inv_one, one_pow, mul_one,
    IsScalarTower.algebraMap_apply F (Polynomial F) (FF C), IsScalarTower.algebraMap_apply (Polynomial F) (K.OC C) (FF C)]
  exact v.valuation_le_one _

/-- `φ(OC C)` is integral at every prime of `OC C.atInf` not over `t`. -/
lemma hint_phi (Q : HeightOneSpectrum (K.OC C.atInf)) (ht : tI ∉ Q.asIdeal) (y : K.OC C) :
    Q.valuation (FF C.atInf) (K.phiInf C (algebraMap (K.OC C) (FF C) y)) ≤ 1 := by
  obtain ⟨p, hp, hpy⟩ := y.2
  refine val_le_one_of_root _ (hp.map ((K.phiInf C : FF C →+* FF C.atInf).comp (algebraMap (Polynomial F) (FF C))))
    (fun i => ?_) (z := K.phiInf C y) ?_
  · rw [Polynomial.coeff_map, RingHom.comp_apply, RingHom.coe_coe]
    exact val_phi_poly_le Q ht _
  · rw [Polynomial.eval_map, show (K.phiInf C) (y : FF C) = (K.phiInf C : FF C →+* FF C.atInf) (y : FF C) from rfl,
      ← Polynomial.hom_eval₂]
    have : Polynomial.eval₂ (algebraMap (Polynomial F) (FF C)) (y : FF C) p = 0 := hpy
    rw [this, map_zero]

/-- `φ⁻¹(OC C.atInf)` is integral at every finite place with `x ≠ 0`. -/
lemma hint_phiInv (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) (z : K.OC C.atInf) :
    v.valuation (FF C) ((K.phiInf C).symm (algebraMap (K.OC C.atInf) (FF C.atInf) z)) ≤ 1 := by
  obtain ⟨p, hp, hpz⟩ := z.2
  refine val_le_one_of_root _
    (hp.map (((K.phiInf C).symm : FF C.atInf →+* FF C).comp (algebraMap (Polynomial F) (FF C.atInf))))
    (fun i => ?_) (z := (K.phiInf C).symm z) ?_
  · rw [Polynomial.coeff_map, RingHom.comp_apply, RingHom.coe_coe]
    exact val_phiInv_poly_le v hx _
  · rw [Polynomial.eval_map, show (K.phiInf C).symm (z : FF C.atInf) =
        ((K.phiInf C).symm : FF C.atInf →+* FF C) (z : FF C.atInf) from rfl, ← Polynomial.hom_eval₂]
    have : Polynomial.eval₂ (algebraMap (Polynomial F) (FF C.atInf)) (z : FF C.atInf) p = 0 := hpz
    rw [this, map_zero]

variable (C) in
/-- The finite place of `C` under a prime of `OC C.atInf` not over `t`. -/
noncomputable def finOfInf (Q : HeightOneSpectrum (K.OC C.atInf)) (ht : tI ∉ Q.asIdeal) :
    HeightOneSpectrum (K.OC C) :=
  corrHOS (K.phiInf C) Q (hint_phi Q ht)

lemma val_finOfInf (Q : HeightOneSpectrum (K.OC C.atInf)) (ht : tI ∉ Q.asIdeal) (z : FF C) :
    (finOfInf C Q ht).valuation (FF C) z = Q.valuation (FF C.atInf) (K.phiInf C z) :=
  val_corrHOS _ _ _ z

variable (C) in
/-- The prime of `OC C.atInf` over a finite place with `x ≠ 0`. -/
noncomputable def infOfFin (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) :
    HeightOneSpectrum (K.OC C.atInf) :=
  corrHOS (K.phiInf C).symm v (hint_phiInv v hx)

lemma val_infOfFin (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) (z : FF C.atInf) :
    (infOfFin C v hx).valuation (FF C.atInf) z = v.valuation (FF C) ((K.phiInf C).symm z) :=
  val_corrHOS _ _ _ z

/-- A height-one prime is determined by its valuation. -/
lemma HOS_eq_of_val {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
    {v w : HeightOneSpectrum R} (h : ∀ z : L, v.valuation L z = w.valuation L z) : v = w := by
  ext y
  rw [← v.valuation_lt_one_iff_mem (K := L), ← w.valuation_lt_one_iff_mem (K := L), h]

lemma t_not_mem_infOfFin (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) : tI ∉ (infOfFin C v hx).asIdeal := by
  rw [← (infOfFin C v hx).valuation_lt_one_iff_mem (K := FF C.atInf), not_lt]
  change 1 ≤ (infOfFin C v hx).valuation (FF C.atInf) (algebraMap (K.OC C.atInf) (FF C.atInf) tI)
  rw [← IsScalarTower.algebraMap_apply, ← xF_atInf_eq C, val_infOfFin]
  have : (K.phiInf C).symm (xF C.atInf) = (xF C)⁻¹ := by
    apply (K.phiInf C).injective
    rw [RingEquiv.apply_symm_apply, map_inv₀, K.phiInf_xF, inv_inv]
  rw [this, map_inv₀, val_x_of_not_mem v hx, inv_one]

lemma finOfInf_infOfFin (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) :
    finOfInf C (infOfFin C v hx) (t_not_mem_infOfFin v hx) = v :=
  HOS_eq_of_val fun z => by rw [val_finOfInf, val_infOfFin, RingEquiv.symm_apply_apply]

lemma x_not_mem_finOfInf (Q : HeightOneSpectrum (K.OC C.atInf)) (ht : tI ∉ Q.asIdeal) :
    xI ∉ (finOfInf C Q ht).asIdeal := by
  rw [← (finOfInf C Q ht).valuation_lt_one_iff_mem (K := FF C), not_lt]
  change 1 ≤ (finOfInf C Q ht).valuation (FF C) (algebraMap (K.OC C) (FF C) xI)
  rw [← IsScalarTower.algebraMap_apply, ← xF_eq_algebraMap, val_finOfInf, K.phiInf_xF, map_inv₀,
    val_xF_atInf_of_not_mem Q ht, inv_one]

lemma infOfFin_finOfInf (Q : HeightOneSpectrum (K.OC C.atInf)) (ht : tI ∉ Q.asIdeal) :
    infOfFin C (finOfInf C Q ht) (x_not_mem_finOfInf Q ht) = Q :=
  HOS_eq_of_val fun z => by rw [val_infOfFin, val_finOfInf, RingEquiv.apply_symm_apply]

end GCK

end Risch.GC.C5c

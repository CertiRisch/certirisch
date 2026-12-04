import Risch.AlgC.M3.DescInf3
import Risch.AlgC.M3.PlaceInf3
import Risch.AlgC.M3.ResDivInfAlgK3
import Risch.AlgC.M2.RB.DescKCL

/-!
# ADR 0060 stage S3: a `DPlace` over each infinite `K`-place, per embedding (K1; for `cl_infK3`)

**Cyclic-specific.** For an infinite place `w` of `C_K = C.baseChange K` and a ring hom `σ` of its residue
field into `Ck` extending `τ`: with `θ = σ(ū)` (`u = wᵉ/t^{r'}`, `θᵍ = ℓ`) and `w₀ᵉ = θ`, the place of
`exists_dplace_inf3'` (`x ↦ s^{−e}`) reads every `c ∈ OC(C_K at ∞)` by its constant coefficient, a ring hom
(`orderTop_nonneg_of_integral`) agreeing with `σ` on `K`, on `t` and on `u`, hence equal to `σ`
(`ringHom_eq_of_u`); so it lies over `w` (`dplace_of_embK_inf3`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Polynomial IsDedekindDomain
open scoped Differential

local notation "tp" => CPolynomial.toPoly

section Data

variable (K : Type) [Field K] [DecidableEq K] [CharZero K] {C : Curve} [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (C.baseChange K).toPolyK)] [Fact (Irreducible (C.baseChange K).atInf.toPolyK)]

/-- **The K1 curve at infinity over `K`:** `wⁿ = tʳ·V(t)`, `V(0) = ℓ`, and `biInf`'s shape. -/
lemma infK_data (h : kumSqf C = true) :
    ∃ V : K[X], (C.baseChange K).atInf.toPolyK = X ^ (C.baseChange K).atInf.n -
        Polynomial.C (algebraMap K[X] (RatFunc K) (X ^ (infData3 C).r * V)) ∧
      V.coeff 0 = algebraMap ℚ K (infData3 C).ℓ ∧
      (∀ j : Fin (C.baseChange K).atInf.n, (OrderBasis.bc (K := K) (biInf C)).elem (C.baseChange K).atInf j =
        yF (C.baseChange K).atInf ^ (j : ℕ) * ((xF (C.baseChange K).atInf) ^ ((j : ℕ) * (infData3 C).r' / (infData3 C).e))⁻¹) ∧
      (infData3 C).r' * (C.baseChange K).atInf.n = (infData3 C).e * (infData3 C).r ∧
      Nat.Coprime (infData3 C).e (infData3 C).r' ∧ 0 < (infData3 C).e ∧ 2 ≤ (C.baseChange K).atInf.n := by
  classical
  obtain ⟨hn2, hDn, he1, heg, hrg, hinv, he1a, hU, hUr, hℓ, -, -, hsU, hdenT, -, -, -⟩ := inf3_ctx h
  set D := infData3 C with hD
  have hdvd : (X : ℚ[X]) ^ D.r ∣ tp D.U := Polynomial.X_pow_dvd_iff.2 hU
  obtain ⟨V, hV⟩ := hdvd
  have hV0 : V.coeff 0 = D.ℓ := by
    have := congrArg (fun p => Polynomial.coeff p D.r) hV
    simp only [Polynomial.coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at this
    rw [← this, hUr]
  have hnC : (C.baseChange K).atInf.n = C.n := rfl
  have hg0 : 0 < D.g := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at heg; omega
  refine ⟨V.map (algebraMap ℚ K), ?_, by rw [Polynomial.coeff_map, hV0], fun j => ?_, ?_, ?_, by omega,
    by rw [hnC]; omega⟩
  · haveI : Fact (Irreducible (C.atInf.baseChange K).toPolyK) := by rw [← atInf_baseChange]; infer_instance
    rw [Curve.toPolyK, atInf_baseChange, Risch.G5.K.toPoly_of_superFK (C.atInf.baseChange K) (cb_superF_bc K C.atInf hsU),
      ebc_toPoly_mapP, hV,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rfl
  · have hj : (j : ℕ) < C.n := j.2
    rw [biInf_elemK j _ (hdenT j hj)]
    congr 3
    rw [← hDn, ← heg, ← hrg, ← mul_assoc, Nat.mul_div_mul_right _ _ hg0]
  · rw [hnC, ← hDn, ← heg, ← hrg]; ring
  · rcases Nat.lt_or_ge D.e 2 with he2 | he2
    · have : D.e = 1 := by omega
      rw [this]; exact Nat.coprime_one_left _
    · obtain ⟨-, hab⟩ := hinv he2
      refine Nat.coprime_of_dvd' fun k hk hke hkr => ?_
      have h1 : k ∣ D.a * D.r' := Dvd.dvd.mul_left hkr _
      rw [hab] at h1
      exact (Nat.dvd_add_right (Dvd.dvd.mul_left hke _)).1 h1

end Data

section Place

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible inp.C.toPolyK)]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)] [Fact (Irreducible (inp.C.baseChange K).atInf.toPolyK)]

local notation "CK" => inp.C.baseChange K

/-- The reading of `FF(C_K at ∞)` at a place of `L`: `φ ∘ embRK ∘ phiInf⁻¹`. -/
noncomputable def readInf (R : AlgReal inp Ck L) (τ : K →+* Ck) (q : DPlace Ck L) :
    FF (CK).atInf →+* LaurentSeries Ck :=
  q.φ.comp ((embRK K R τ).comp ((Risch.GC.K.phiInf (CK)).symm : FF (CK).atInf →+* FF (CK)))

lemma readInf_apply (R : AlgReal inp Ck L) (τ : K →+* Ck) (q : DPlace Ck L) (z : FF (CK).atInf) :
    readInf K R τ q z = q.φ (embRK K R τ ((Risch.GC.K.phiInf (CK)).symm z)) := rfl

lemma phiInf_symm_C (c : K) :
    (Risch.GC.K.phiInf (CK)).symm (algebraMap K[X] (FF (CK).atInf) (Polynomial.C c)) =
      algebraMap K[X] (FF (CK)) (Polynomial.C c) := by
  rw [RingEquiv.symm_apply_eq]
  have h1 : algebraMap K[X] (FF (CK)) (Polynomial.C c) = algebraMap K (FF (CK)) c := by
    rw [IsScalarTower.algebraMap_apply K K[X] (FF (CK)), Polynomial.algebraMap_eq]
  have h2 : algebraMap K[X] (FF (CK).atInf) (Polynomial.C c) = algebraMap K (FF (CK).atInf) c := by
    rw [IsScalarTower.algebraMap_apply K K[X] (FF (CK).atInf), Polynomial.algebraMap_eq]
  rw [h1, h2, Risch.GC.K.phiInf_const]

lemma phiInf_symm_X :
    (Risch.GC.K.phiInf (CK)).symm (algebraMap K[X] (FF (CK).atInf) X) = (xF (CK))⁻¹ := by
  rw [RingEquiv.symm_apply_eq, map_inv₀, Risch.GC.K.phiInf_xF, inv_inv, Risch.GC.K.xF_eq_algebraMap]

lemma coeff0_eq_zero_iff {s : LaurentSeries Ck} (hs : s ≠ 0) {e' : ℕ} {j : ℤ} (he : 1 ≤ e')
    (hord : s.order = e' * j) (hnn : 0 ≤ s.order) : s.coeff 0 = 0 ↔ 0 < j := by
  have he' : (1 : ℤ) ≤ e' := by exact_mod_cast he
  constructor
  · intro h0
    by_contra hle
    push Not at hle
    have hj0 : j = 0 := by
      have : 0 ≤ (e' : ℤ) * j := by rw [← hord]; exact hnn
      nlinarith
    have : s.coeff s.order ≠ 0 := fun h => hs (HahnSeries.coeff_order_eq_zero.1 h)
    rw [hord, hj0, mul_zero] at this
    exact this h0
  · intro hjp
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [hord]; nlinarith

/-- At a place over the infinite `K`-place `w'`, an integral element lies in `w'` iff its reading has
constant coefficient `0`. -/
lemma mem_iff_coeff0 (R : AlgReal inp Ck L) (τ : K →+* Ck) (q : DPlace Ck L) (w' : Risch.GC.K.InfPlace (CK))
    {e' : ℕ} (hPe : DOverK K R τ q (.inr w') e') (ρ : Risch.GC.K.OC (CK).atInf →+* Ck)
    (hρa : ∀ c, ρ c = (readInf K R τ q c).coeff 0)
    (hnn : ∀ c : Risch.GC.K.OC (CK).atInf, (0 : WithTop ℤ) ≤ (readInf K R τ q c).orderTop)
    (c : Risch.GC.K.OC (CK).atInf) : c ∈ w'.1.asIdeal ↔ ρ c = 0 := by
  by_cases hc : c = 0
  · subst hc; simp only [Submodule.zero_mem, map_zero]
  have hcF : (c : FF (CK).atInf) ≠ 0 := fun h0 => hc (Subtype.ext h0)
  obtain ⟨a, ha⟩ : ∃ a, a = (Risch.GC.K.phiInf (CK)).symm (c : FF (CK).atInf) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by rw [ha]; exact (RingEquiv.map_ne_zero_iff _).2 hcF
  have hva : Risch.GC.K.Place.val (CK) (.inr w') a = w'.1.valuation (FF (CK).atInf) (c : FF (CK).atInf) := by
    simp only [Risch.GC.K.Place.val, ha, RingEquiv.apply_symm_apply]
  have hvne : Risch.GC.K.Place.val (CK) (.inr w') a ≠ 0 := by
    simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0)
  obtain ⟨j, hj⟩ : ∃ j, j = -WithZero.log (Risch.GC.K.Place.val (CK) (.inr w') a) := ⟨_, rfl⟩
  have hord := hPe.2 a j ha0 (by rw [hj, neg_neg, WithZero.exp_log hvne])
  have hR0 : readInf K R τ q c ≠ 0 := by
    rw [readInf_apply, ← ha]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
  have hordR : (readInf K R τ q c).order = (e' : ℤ) * j := by rw [readInf_apply, ← ha]; exact hord
  have hnnc := hnn c
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hR0] at hnnc
  have hnnc' : 0 ≤ (readInf K R τ q c).order := by exact_mod_cast hnnc
  rw [hρa, coeff0_eq_zero_iff hR0 hPe.1 hordR hnnc', ← w'.1.valuation_lt_one_iff_mem (K := FF (CK).atInf)]
  show w'.1.valuation (FF (CK).atInf) (c : FF (CK).atInf) < 1 ↔ _
  rw [← hva, ← WithZero.exp_log hvne, ← WithZero.exp_zero, WithZero.exp_lt_exp, hj]
  omega

/-- **A `DPlace` over each infinite `K`-place, per embedding** (cyclic-specific). -/
theorem dplace_of_embK_inf3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (w : Risch.GC.K.InfPlace (CK))
    (σ : (Risch.GC.K.OC (CK).atInf ⧸ w.1.asIdeal) →+* Ck)
    (hστ : ∀ c : K, σ (Ideal.Quotient.mk w.1.asIdeal
      (algebraMap K[X] (Risch.GC.K.OC (CK).atInf) (Polynomial.C c))) = τ c) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inr w) e ∧
      ∀ c : Risch.GC.K.OC (CK).atInf, (0 : WithTop ℤ) ≤ (readInf K R τ q c).orderTop ∧
        (readInf K R τ q c).coeff 0 = σ (Ideal.Quotient.mk w.1.asIdeal c) := by
  classical
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hS
  obtain ⟨T', hT', hn2, hd2, hdk, hD3⟩ := infData3_facts hS
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  obtain ⟨V, hEK, hV0, hB, hrn, hcop, he0, hn2K⟩ := infK_data K hS
  have hDe : (infData3 inp.C).e = inp.C.n / Nat.gcd inp.C.n T'.natDegree := by rw [hD3]
  have hDg : (infData3 inp.C).g = Nat.gcd inp.C.n T'.natDegree := by rw [hD3]
  have hDℓ : (infData3 inp.C).ℓ = T'.leadingCoeff := by rw [hD3]
  obtain ⟨-, hDn, -, heg, -⟩ := inf3_ctx hS
  have hnK : (CK).atInf.n = inp.C.n := rfl
  set D := infData3 inp.C with hD
  -- `u` in `OC`
  set uF : FF (CK).atInf := yF (CK).atInf ^ D.e * ((xF (CK).atInf) ^ D.r')⁻¹ with huF
  have huI : IsIntegral K[X] uF := by
    have := b_integral (E := (CK).atInf) hEK rfl (by omega) he0 hrn D.e
    rwa [Nat.mul_div_cancel_left _ he0] at this
  set u : Risch.GC.K.OC (CK).atInf := ⟨uF, huI⟩ with hu
  set mk := Ideal.Quotient.mk w.1.asIdeal
  have hmkX : mk (algebraMap K[X] (Risch.GC.K.OC (CK).atInf) X) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 w.2
  set θ := σ (mk u) with hθ
  -- `θᵍ = ℓ`
  have hug : u ^ D.g = algebraMap K[X] (Risch.GC.K.OC (CK).atInf) V := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    show uF ^ D.g = algebraMap K[X] (FF (CK).atInf) V
    have hy := yF_pow_eq hEK
    have hx0 := Risch.GC.K.xF_ne_zero (CK).atInf
    rw [huF, mul_pow, ← pow_mul, heg, hDn, ← hnK, hy, inv_pow, ← pow_mul, map_mul, map_pow,
      ← Risch.GC.K.xF_eq_algebraMap]
    have hr : D.r' * D.g = D.r := by obtain ⟨-, -, -, -, h, -⟩ := inf3_ctx hS; exact h
    rw [hr]; field_simp
  have hθg : θ ^ D.g = algebraMap ℚ Ck D.ℓ := by
    rw [hθ, ← map_pow, ← map_pow, hug]
    have := ringHom_poly (σ.comp mk) (by rw [RingHom.comp_apply, hmkX, map_zero]) V
    simp only [RingHom.comp_apply] at this
    rw [this, hστ, hV0]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (τ.comp (algebraMap ℚ K)) (algebraMap ℚ Ck))) _
  -- `w₀`
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq θ he0
  have hw₀n : w₀ ^ inp.C.n = algebraMap ℚ Ck T'.leadingCoeff := by
    rw [← hDn, ← heg, pow_mul, hw₀, hθg, hDℓ]
  obtain ⟨q, hqo, hqu, hqx, -⟩ := exists_dplace_inf3' hS hT' R w₀ hw₀n
  rw [← hDe] at hqo hqu hqx
  rw [← hDg] at hqu
  have hx0 : xF (CK) ≠ 0 := Risch.GC.K.xF_ne_zero _
  have hex : embRK K R τ (xF (CK)) = R.x := by rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]
  have hT0 : (Risch.Hyp.T : LaurentSeries Ck) ≠ 0 := Risch.Hyp.T_ne_zero
  letI : Algebra K Ck := τ.toAlgebra
  have hτa : ∀ c : K, algebraMap K Ck c = τ c := fun c => rfl
  have hΦ : ∀ a : K[X], readInf K R τ q (algebraMap K[X] (FF (CK).atInf) a) =
      a.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp (algebraMap K Ck)) ((Risch.Hyp.T : LaurentSeries Ck) ^ D.e) := by
    intro a
    have : (readInf K R τ q).comp (algebraMap K[X] (FF (CK).atInf)) =
        Polynomial.eval₂RingHom ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp (algebraMap K Ck))
          ((Risch.Hyp.T : LaurentSeries Ck) ^ D.e) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · rw [RingHom.comp_apply, readInf_apply, phiInf_symm_C, embRK_C, q.φ_C, coe_eval₂RingHom, eval₂_C,
          RingHom.comp_apply, hτa]
      · rw [RingHom.comp_apply, readInf_apply, phiInf_symm_X, map_inv₀, hex, map_inv₀, hqx, coe_eval₂RingHom,
          eval₂_X, ← inv_pow, inv_inv]
    exact congrArg (fun f : K[X] →+* LaurentSeries Ck => f a) this
  have hnn : ∀ c : Risch.GC.K.OC (CK).atInf, (0 : WithTop ℤ) ≤ (readInf K R τ q c).orderTop :=
    fun c => orderTop_nonneg_of_integral (readInf K R τ q) hΦ c c.2
  -- the reading `ρ`
  obtain ⟨ρ, hρa⟩ : ∃ ρ : Risch.GC.K.OC (CK).atInf →+* Ck, ∀ c, ρ c = (readInf K R τ q c).coeff 0 := ⟨
    { toFun := fun c => (readInf K R τ q c).coeff 0
      map_one' := by
        show (readInf K R τ q 1).coeff 0 = 1
        rw [map_one, HahnSeries.coeff_one]; simp
      map_mul' := fun a b => by
        show (readInf K R τ q (a * b : Risch.GC.K.OC (CK).atInf)).coeff 0 = _
        rw [Subalgebra.coe_mul, map_mul]
        exact coeff_zero_mul (hnn a) (hnn b)
      map_zero' := by
        show (readInf K R τ q 0).coeff 0 = 0
        rw [map_zero, HahnSeries.coeff_zero]
      map_add' := fun a b => by
        show (readInf K R τ q (a + b : Risch.GC.K.OC (CK).atInf)).coeff 0 = _
        rw [Subalgebra.coe_add, map_add, HahnSeries.coeff_add] }, fun _ => rfl⟩
  have hρK : ∀ c : K, ρ (algebraMap K[X] (Risch.GC.K.OC (CK).atInf) (Polynomial.C c)) =
      (σ.comp mk) (algebraMap K[X] (Risch.GC.K.OC (CK).atInf) (Polynomial.C c)) := by
    intro c
    rw [hρa, Subalgebra.coe_algebraMap, hΦ, eval₂_C, RingHom.comp_apply, RingHom.comp_apply, hστ, hτa,
      HahnSeries.C_apply, HahnSeries.coeff_single_same]
  have hρX : ρ (algebraMap K[X] (Risch.GC.K.OC (CK).atInf) X) = 0 := by
    rw [hρa, Subalgebra.coe_algebraMap, hΦ, eval₂_X, T_pow_single, HahnSeries.coeff_single_of_ne]
    exact_mod_cast he0.ne
  have hσX : (σ.comp mk) (algebraMap K[X] (Risch.GC.K.OC (CK).atInf) X) = 0 := by
    rw [RingHom.comp_apply, hmkX, map_zero]
  have hρu : ρ u = (σ.comp mk) u := by
    rw [hρa, RingHom.comp_apply, ← hθ, ← hw₀, ← hqu]
    have hsym : (Risch.GC.K.phiInf (CK)).symm uF =
        yF (CK) ^ D.e * ((xF (CK)) ^ (T'.natDegree / D.g))⁻¹ := by
      rw [RingEquiv.symm_apply_eq, phiInf_uK hS hT']
    show (readInf K R τ q uF).coeff 0 = _
    rw [readInf_apply, hsym, map_mul, map_pow, map_inv₀, map_pow, embRK_y, hex, map_mul, map_pow, map_inv₀, map_pow,
      zpow_neg, zpow_natCast]
  have hV0' : V.coeff 0 ≠ 0 := by
    rw [hV0]; obtain ⟨-, -, -, -, -, -, -, -, -, hℓ, -⟩ := inf3_ctx hS
    exact (_root_.map_ne_zero _).2 hℓ
  have hρ : ρ = σ.comp mk :=
    ringHom_eq_of_u hEK rfl hV0' (by omega) he0 hrn hcop _ hB ρ (σ.comp mk) hρK hρX hσX u rfl hρu
  -- `x` has order `−e` at `q`
  have hxo : (q.φ R.x).order < 0 := by rw [hqo]; have : (1 : ℤ) ≤ D.e := by exact_mod_cast he0
                                       omega
  have hφx0 : q.φ R.x ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at hxo; exact lt_irrefl _ hxo
  obtain ⟨P, e', hPe⟩ := dplace_overK K R τ q ⟨xF (CK), hx0, by rw [hex]; omega⟩
  rcases P with v | w'
  · exfalso
    have hxv : v.valuation (FF (CK)) (xF (CK)) ≤ 1 := by
      rw [Risch.GC.K.xF_eq_algebraMap, IsScalarTower.algebraMap_apply K[X]
        (Risch.GC.K.OC (CK)) (FF (CK))]
      exact v.valuation_le_one _
    have h := orderTop_nonneg_of_DOverK K R τ q v hPe _ hxv
    rw [hex, ← HahnSeries.order_eq_orderTop_of_ne_zero hφx0] at h
    have := WithTop.coe_le_coe.1 h
    omega
  -- the place is `w`
  have hmax := w.1.isMaximal
  letI : Field (Risch.GC.K.OC (CK).atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have hmem : ∀ c : Risch.GC.K.OC (CK).atInf, c ∈ w'.1.asIdeal ↔ c ∈ w.1.asIdeal := fun c =>
    (mem_iff_coeff0 K R τ q w' hPe ρ hρa hnn c).trans (by
      rw [hρ, RingHom.comp_apply, map_eq_zero_iff σ σ.injective, Ideal.Quotient.eq_zero_iff_mem])
  have hww : w' = w := Subtype.ext (HeightOneSpectrum.ext (Ideal.ext hmem))
  subst hww
  refine ⟨q, e', hPe, fun c => ⟨hnn c, ?_⟩⟩
  rw [← hρa, hρ, RingHom.comp_apply]

set_option synthInstance.maxHeartbeats 200000 in
/-- **M1-S25-4 over `K` on K1 (CL at an infinite place)**: `cl_finK`'s argument at `w`, through the
places `dplace_of_embK_inf3` gives for each embedding of `w`'s residue field (cyclic-specific only there). -/
theorem cl_infK3_gen (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K))
    {r : ℕ} (β : Fin r → Ck) (hβ : ∀ c : Fin r → K, ∑ j, τ (c j) * β j = 0 → ∀ j, c j = 0)
    (a : Fin r → FF (inp.C.baseChange K)) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inr w) e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (a j))).order) :
    ∀ j, Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j) ≤ WithZero.exp (-k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1⟩ := hcon
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j1, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ
    (fun j => Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j)) hne
  have hlt0 : WithZero.exp (-k) < Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j0) :=
    lt_of_lt_of_le hj1 (hj0 j1 (Finset.mem_univ _))
  have ha0 : a j0 ≠ 0 := by
    intro h0; rw [h0] at hlt0; simp only [Risch.GC.K.Place.val, map_zero] at hlt0
    exact absurd hlt0 (not_lt.2 zero_le)
  have hv0 : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j0) ≠ 0 := by
    simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0)
  set m : ℤ := -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j0)) with hm
  have hvm : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j0) = WithZero.exp (-m) := by
    rw [hm, neg_neg, WithZero.exp_log hv0]
  have hmk : m < k := by
    rw [hvm, WithZero.exp_lt_exp] at hlt0; omega
  set b : Fin r → FF (inp.C.baseChange K) := fun j => a j / a j0 with hb
  have hbv : ∀ j, w.1.valuation (FF (inp.C.baseChange K).atInf) (Risch.GC.K.phiInf (inp.C.baseChange K) (b j)) ≤ 1 :=
    fun j => by
    have h1 := hj0 j (Finset.mem_univ _)
    simp only [Risch.GC.K.Place.val] at h1 hv0
    rw [hb, map_div₀, map_div₀]
    exact div_le_one_of_le₀ h1 zero_le
  choose n d hnd using fun j => w.1.exists_primeCompl_mul_eq_of_integer (K := FF (inp.C.baseChange K).atInf)
    (Risch.GC.K.phiInf (inp.C.baseChange K) (b j)) (hbv j)
  have := w.1.isMaximal
  let _ : Field (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K).atInf) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC (inp.C.baseChange K).atInf) inferInstance inferInstance
  have : Module.Finite K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal)
  let _ : Algebra K Ck := τ.toAlgebra
  set mk := Ideal.Quotient.mk w.1.asIdeal
  have hd0 : ∀ j, mk (d j : Risch.GC.K.OC (inp.C.baseChange K).atInf) ≠ 0 := fun j h0 =>
    (d j).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  set γ : Fin r → Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal := fun j => mk (n j) / mk (d j) with hγ
  -- at each embedding, the residues cancel
  have hσ : ∀ σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →ₐ[K] Ck, ∑ j, β j * σ (γ j) = 0 := by
    intro σ
    have hστ : ∀ c : K, (σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →+* Ck)
        (mk (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) (Polynomial.C c))) = τ c := by
      intro c
      have e1 : mk (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) (Polynomial.C c)) =
          algebraMap K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X]
          (Risch.GC.K.OC (inp.C.baseChange K).atInf), Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, hval⟩ := dplace_of_embK_inf3 K hS R τ w σ hστ
    have hrd : ∀ j, q.φ (embRK K R τ (b j)) = readInf K R τ q (Risch.GC.K.phiInf (inp.C.baseChange K) (b j)) :=
      fun j => by rw [readInf_apply, RingEquiv.symm_apply_apply]
    have hbj : ∀ j, (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ (b j))).orderTop ∧
        (q.φ (embRK K R τ (b j))).coeff 0 = σ (γ j) := fun j => by
      rw [hrd j]
      have hm' : readInf K R τ q (Risch.GC.K.phiInf (inp.C.baseChange K) (b j)) *
          readInf K R τ q ((d j : Risch.GC.K.OC (inp.C.baseChange K).atInf) : FF (inp.C.baseChange K).atInf) =
          readInf K R τ q ((n j : Risch.GC.K.OC (inp.C.baseChange K).atInf) : FF (inp.C.baseChange K).atInf) := by
        rw [← map_mul]; exact congrArg (readInf K R τ q) (hnd j)
      obtain ⟨h1, h2⟩ := hval (d j)
      obtain ⟨h3, h4⟩ := hval (n j)
      have hσd : σ (mk (d j)) ≠ 0 := fun h0 => hd0 j (σ.toRingHom.injective (by
        rw [map_zero]; exact h0))
      obtain ⟨h5, h6⟩ := nn_div_of_mul hm' h1 (by rw [h2]; exact hσd) h3
      exact ⟨h5, by rw [h6, h2, h4, hγ, map_div₀]; rfl⟩
    have hU : ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) =
        embRK K R τ (a j0) * ∑ j, algebraMap Ck L (β j) * embRK K R τ (b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hea : embRK K R τ (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
      rw [hb, map_div₀]; field_simp
    have hU0 : ∑ j, algebraMap Ck L (β j) * embRK K R τ (b j) ≠ 0 := by
      intro h0; rw [hU, h0, mul_zero] at hu; exact hu rfl
    have hφa : q.φ (embRK K R τ (a j0)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
    have hφU : q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (b j)) ≠ 0 := (_root_.map_ne_zero _).2 hU0
    have hord := h q e hD
    rw [hU, map_mul, HahnSeries.order_mul hφa hφU, hD.2 (a j0) m ha0 hvm] at hord
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
    have hpos : 1 ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (b j))).order := by nlinarith
    have hφsum : q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (b j)) =
        ∑ j, HahnSeries.C (β j) * q.φ (embRK K R τ (b j)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, q.φ_C]
    have hterm : ∀ j, (0 : WithTop ℤ) ≤ (HahnSeries.C (β j) * q.φ (embRK K R τ (b j))).orderTop ∧
        (HahnSeries.C (β j) * q.φ (embRK K R τ (b j))).coeff 0 = β j * σ (γ j) := fun j => by
      have hC := nn_C (β j)
      exact ⟨nonneg_mul hC.1 (hbj j).1, by rw [coeff_zero_mul hC.1 (hbj j).1, hC.2, (hbj j).2]⟩
    have hs := nn_sum Finset.univ _ fun j _ => (hterm j).1
    have hc0 : (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (b j))).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hφsum, hs.2] at hc0
    rw [← hc0]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2.symm
  -- sum over the embeddings: traces
  have htr : ∑ j, τ (Algebra.trace K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) (γ j)) * β j = 0 := by
    have h1 : ∑ σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →ₐ[K] Ck, ∑ j, β j * σ (γ j) = 0 :=
      Finset.sum_eq_zero fun σ _ => hσ σ
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← trace_eq_sum_embeddings Ck (K := K), mul_comm]
    rfl
  have hz := hβ _ htr j0
  have hγ0 : γ j0 = 1 := by
    have h1 := hnd j0
    simp only [hb, div_self ha0, map_one, one_mul] at h1
    have h2 : (d j0 : Risch.GC.K.OC (inp.C.baseChange K).atInf) = n j0 := Subtype.ext h1
    rw [hγ]; simp only; rw [← h2, div_self (hd0 j0)]
  rw [hγ0, show (1 : Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) = algebraMap K _ 1 from (map_one _).symm,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hz
  exact Module.finrank_pos.ne' hz

end Place

end Risch.AlgC.M3

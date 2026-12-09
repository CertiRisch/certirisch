import Risch.G5.K.InfBound
import Risch.GC.K.OrderGlue
import Risch.AlgC.M4.Normality
import Risch.AlgC.M4.TopDefs
import Risch.G5.K.SheetHom

/-!
# ADR 0062: Lemma 2 (the degree at infinity)

Under class P's shape (every monomial `xⁱyʲ` of `F` has `i + j ≤ n`) and H2 (`F_n(1, Y)` separable):

1. `E = 1` (`infExp_eq_one`): `phiInf` sends `u = y/x` to `w`, the `y`-coordinate of `C.atInf`, and `x` to `1/t`.
2. `G := C.atInf.toPoly` has `G(0, w) = F_n(1, w)`; at a maximal ideal of `B' = K[t][w]/(G)` over `t = 0`, `G_w`
   is outside it (H2), so `B'_𝔪` is a DVR with maximal ideal `(t)` (Lemma 1's machinery), and `v_w(t) = exp(−1)`
   at every infinite place `w`.
3. `φ(z) = t^{−cdeg}·Z` with `Z ∈ B'` and `Z ≡ c(w) (mod t)`, `c(Y) = Σ_{deg b_k + k = cdeg} lc(b_k)Yᵏ`: so
   `v_w(z) ≤ exp(cdeg)`, with equality where `c(w) ∉ w`; such a place lies over a factor `q` of `F_n(1, ·)` not
   dividing `c` (`F_n(1, ·)` is squarefree of degree `n > deg c`).
-/

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ### Part 1: `E = 1` -/

theorem foldl_le_of (g : ℕ → ℕ) (b : ℕ → Bool) (B : ℕ) :
    ∀ (l : List ℕ) (acc : ℕ), acc ≤ B → (∀ i ∈ l, b i = false → g i ≤ B) →
      l.foldl (fun acc i => if b i then acc else max acc (g i)) acc ≤ B
  | [], acc, h, _ => h
  | i :: l, acc, h, hl => by
    simp only [List.foldl_cons]
    refine foldl_le_of g b B l _ ?_ fun j hj => hl j (List.mem_cons_of_mem _ hj)
    split_ifs with hb
    · exact h
    · exact max_le h (hl i List.mem_cons_self (by simpa using hb))

theorem natDegree_low_le (C : Curve K) (hC : ClassPShape C) (i : ℕ) (hi : i < C.n) :
    (CPolynomial.toPoly (C.low.getD i 0)).natDegree ≤ C.n - i := by
  have h := coeff_toPoly_curve C hC.2.1 i
  simp only [show ¬ (i = C.n) by omega, ↓reduceIte] at h
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  by_contra hne
  have := hC.2.2 i j (by rw [h]; exact hne)
  have : (C.n - i : ℕ) < j := by exact_mod_cast hj
  omega

theorem infExp_le_one (C : Curve K) (hC : ClassPShape C) : C.infExp ≤ 1 := by
  unfold Curve.infExp
  refine foldl_le_of (fun i => ((C.low.getD i 0).natDegree + (C.n - i) - 1) / (C.n - i))
    (fun i => C.low.getD i 0 == 0) 1 (List.range C.n) 0 (Nat.zero_le _) fun i hi _ => ?_
  have hi := List.mem_range.1 hi
  have hd := natDegree_low_le C hC i hi
  rw [CPolynomial.toPoly_natDegree] at hd
  have hm : 0 < C.n - i := by omega
  have : ((C.low.getD i 0).natDegree + (C.n - i) - 1) / (C.n - i) < 2 :=
    (Nat.div_lt_iff_lt_mul hm).2 (by omega)
  omega

theorem topF_of_infExp_zero (C : Curve K) (hC : ClassPShape C) (h0 : C.infExp = 0) :
    topF C.n C.toPoly = X ^ C.n := by
  rw [topF, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_toPoly_curve C hC.2.1]
  simp only [↓reduceIte, Nat.sub_self, coeff_one_zero, monomial_one_right_eq_X_pow]
  intro i hi
  have hi := Finset.mem_range.1 hi
  rw [coeff_toPoly_curve C hC.2.1]
  simp only [show ¬ (i = C.n) by omega, ↓reduceIte]
  have hd := natDegree_le_infExp C i hi
  rw [h0, mul_zero] at hd
  rw [lget, coeff_eq_zero_of_natDegree_lt (by omega), monomial_zero_right]

theorem infExp_eq_one (C : Curve K) (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable) :
    C.infExp = 1 := by
  refine le_antisymm (infExp_le_one C hC) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  rw [topF_of_infExp_zero C hC h0] at hsq
  have hsf := hsq.squarefree
  have hX : (X : K[X]) * X ∣ X ^ C.n := by
    rw [← pow_two]; exact pow_dvd_pow _ (by have := hC.1; omega)
  exact not_isUnit_X (hsf X hX)

/-! ### Part 2: `G(0, w) = F_n(1, w)` -/

omit [CharZero K] in
theorem atInf_low_length (C : Curve K) : C.atInf.low.length = C.atInf.n := by
  simp [Curve.atInf]

omit [DecidableEq K] [CharZero K] in
theorem coeff_topF (n : ℕ) (F : K[X][X]) (i : ℕ) :
    (topF n F).coeff i = if i < n + 1 then (F.coeff i).coeff (n - i) else 0 := by
  classical
  rw [topF, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]

theorem atInf_eval_zero (C : Curve K) (hC : ClassPShape C) (hE : C.infExp = 1) :
    C.atInf.toPoly.map (evalRingHom 0) = topF C.n C.toPoly := by
  ext1 i
  rw [coeff_map, coeff_topF, coeff_toPoly_curve C.atInf (atInf_low_length C), coe_evalRingHom,
    show C.atInf.n = C.n from rfl, coeff_toPoly_curve C hC.2.1]
  rcases lt_trichotomy i C.n with hi | rfl | hi
  · simp only [show ¬ (i = C.n) by omega, ↓reduceIte, show i < C.n + 1 by omega]
    rw [lget, atInf_low C i hi, ← coeff_zero_eq_eval_zero,
      Risch.GC.K.toPoly_recip (C.low.getD i 0) ((C.n - i) * C.infExp), finsetSum_coeff, lget, hE, mul_one]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp
  · simp
  · simp only [show ¬ (i = C.n) by omega, ↓reduceIte, show ¬ (i < C.n + 1) by omega]
    rw [lget, List.getD_eq_default _ _ (by rw [atInf_low_length]; exact hi.le), CPolynomial.toPoly_zero,
      eval_zero]

/-! ### Part 3a (generic): a valuation dominating a DVR `B_𝔪` with uniformizer `π` has `v(π) = exp(−1)` -/

section ValDVR

variable {B L : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] (𝔪 : Ideal B) [𝔪.IsMaximal] (π : B)
  (hmax : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
    Ideal.span {algebraMap B (Localization.AtPrime 𝔪) π})
  [Field L] (f : B →+* L) (v : Valuation L (WithZero (Multiplicative ℤ))) (hv : ∀ b ∉ 𝔪, v (f b) = 1)
include hmax hv

omit [CharZero K] [DecidableEq K] in
theorem val_eq_pow (b : B) (hb : b ≠ 0) : ∃ n : ℕ, v (f b) = v (f π) ^ n := by
  set R := Localization.AtPrime 𝔪
  have hinj := IsLocalization.injective R 𝔪.primeCompl_le_nonZeroDivisors
  have hx : algebraMap B R b ≠ 0 := fun h => hb (hinj (by rw [h, map_zero]))
  obtain ⟨n, u, hu, hbu⟩ := exists_pow_mul_unit _ hmax _ hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl u
  have ha : a ∉ 𝔪 := fun h => (IsLocalRing.notMem_maximalIdeal.2 hu)
    ((IsLocalization.AtPrime.mk'_mem_maximal_iff R 𝔪 a s).2 h)
  have heq : b * s = π ^ n * a := by
    apply hinj
    rw [map_mul, map_mul, map_pow, hbu, mul_assoc, IsLocalization.mk'_spec]
  have h2 := congrArg (fun x => v (f x)) heq
  simp only [map_mul, map_pow] at h2
  rw [hv _ s.2, hv _ ha, mul_one, mul_one] at h2
  exact ⟨n, h2⟩

omit [CharZero K] [DecidableEq K] in
theorem val_pi_eq (hf : Function.Injective f) (hπ0 : π ≠ 0) (hlt : v (f π) < 1)
    (hfrac : ∀ z : L, ∃ b₁ b₂ : B, b₂ ≠ 0 ∧ z * f b₂ = f b₁)
    (hunif : ∃ ϖ : L, v ϖ = WithZero.exp (-1)) : v (f π) = WithZero.exp (-1) := by
  obtain ⟨ϖ, hϖ⟩ := hunif
  obtain ⟨b₁, b₂, hb₂, hz⟩ := hfrac ϖ
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hfb₂ : f b₂ ≠ 0 := fun h => hb₂ (hf (by rw [h, map_zero]))
  have hb₁ : b₁ ≠ 0 := by
    rintro rfl; rw [map_zero] at hz; exact mul_ne_zero hϖ0 hfb₂ hz
  obtain ⟨n₁, h₁⟩ := val_eq_pow 𝔪 π hmax f v hv b₁ hb₁
  obtain ⟨n₂, h₂⟩ := val_eq_pow 𝔪 π hmax f v hv b₂ hb₂
  have hne : v (f π) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact fun h => hπ0 (hf (by rw [h, map_zero]))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v (f π) = WithZero.exp k := ⟨_, (WithZero.exp_log hne).symm⟩
  have hv' := congrArg v hz
  rw [map_mul, hϖ, h₁, h₂, hk, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add,
    WithZero.exp_inj] at hv'
  have hk0 : k < 0 := by
    rw [hk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt; exact hlt
  have hprod : k * ((n₂ : ℤ) - n₁) = 1 := by simp only [nsmul_eq_mul] at hv'; linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with h | h
  · omega
  · rw [hk, h]

end ValDVR

/-! ### Part 3b: `v_w(t) = exp(−1)` at every infinite place -/

section AtInf

open Risch.G5.K

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- `w`, the `y`-coordinate of `C.atInf`, in `OC C.atInf`. -/
noncomputable def yOI : Risch.GC.K.OC C.atInf :=
  ⟨yF C.atInf, ⟨C.atInf.toPoly, Risch.GC.K.toPoly_monic _, by
    rw [← aeval_def]; exact aeval_yF_toPolyK C.atInf⟩⟩

theorem yOI_eval : eval₂ (algebraMap K[X] (Risch.GC.K.OC C.atInf)) (yOI C) C.atInf.toPoly = 0 := by
  apply IsFractionRing.injective (Risch.GC.K.OC C.atInf) (FF C.atInf)
  rw [map_zero, hom_eval₂, ← IsScalarTower.algebraMap_eq]
  change eval₂ _ (yF C.atInf) _ = 0
  rw [← aeval_def]; exact aeval_yF_toPolyK C.atInf

/-- `B' = K[t][w]/(G) → OC C.atInf`. -/
noncomputable def psiI : AdjoinRoot C.atInf.toPoly →+* Risch.GC.K.OC C.atInf :=
  AdjoinRoot.lift (algebraMap K[X] (Risch.GC.K.OC C.atInf)) (yOI C) (yOI_eval C)

theorem psiI_spec (b : AdjoinRoot C.atInf.toPoly) :
    algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf) (psiI C b) = toFFK C.atInf b := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [psiI, AdjoinRoot.lift_mk, hom_eval₂, ← IsScalarTower.algebraMap_eq, toFFK, AdjoinRoot.lift_mk]
  rfl

theorem psiI_of (a : K[X]) : psiI C (AdjoinRoot.of C.atInf.toPoly a) = algebraMap K[X] (Risch.GC.K.OC C.atInf) a := by
  rw [psiI, AdjoinRoot.lift_of]

theorem psiI_integral : (psiI C).IsIntegral := by
  intro x
  refine RingHom.IsIntegralElem.of_comp (f := AdjoinRoot.of C.atInf.toPoly) ?_
  have h : (psiI C).comp (AdjoinRoot.of C.atInf.toPoly) = algebraMap K[X] (Risch.GC.K.OC C.atInf) :=
    RingHom.ext (psiI_of C)
  rw [h]
  exact integralClosure.isIntegral x

theorem val_const_inf (w : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C.atInf)) (k : K) (hk : k ≠ 0) :
    w.valuation (FF C.atInf) (algebraMap K (FF C.atInf) k) = 1 := by
  have h : ∀ r : K, w.valuation (FF C.atInf) (algebraMap K (FF C.atInf) r) ≤ 1 := fun r => by
    rw [IsScalarTower.algebraMap_apply K (Risch.GC.K.OC C.atInf) (FF C.atInf)]
    exact w.valuation_le_one _
  refine le_antisymm (h k) ?_
  have h1 : w.valuation (FF C.atInf) (algebraMap K (FF C.atInf) k) *
      w.valuation (FF C.atInf) (algebraMap K (FF C.atInf) k⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hk, map_one, map_one]
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h1.symm
    _ ≤ w.valuation (FF C.atInf) (algebraMap K (FF C.atInf) k) * 1 := mul_le_mul_right (h _) _
    _ = _ := mul_one _

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem xF_atInf_eq : xF C.atInf = algebraMap K[X] (FF C.atInf) X := by
  rw [xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K), RatFunc.algebraMap_X]

/-- **`t` is a uniformizer at every infinite place** (class P's shape, H2). -/
theorem val_t_inf (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable) (w : Risch.GC.K.InfPlace C) :
    w.1.valuation (FF C.atInf) (xF C.atInf) = WithZero.exp (-1) := by
  have hE := infExp_eq_one C hC hsq
  set G := C.atInf.toPoly
  have hGm : G.Monic := Risch.GC.K.toPoly_monic _
  have hGd : 0 < G.natDegree := by
    rw [Risch.G5.K.natDegree_toPolyK]; exact lt_of_lt_of_le (by norm_num) hC.1
  have := w.1.isMaximal
  set 𝔪 := w.1.asIdeal.comap (psiI C)
  have h𝔪 : 𝔪.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (psiI_integral C) _
  have : IsDomain (AdjoinRoot G) := isDomain_B C.atInf
  obtain ⟨D⟩ := exists_maxData G hGm 𝔪
  have hmem : ∀ g : K[X][X], g ∈ 𝔪.comap (AdjoinRoot.mk G) ↔ psiI C (AdjoinRoot.mk G g) ∈ w.1.asIdeal :=
    fun g => by rw [Ideal.mem_comap, Ideal.mem_comap]
  have hX : Polynomial.C (X : K[X]) ∈ 𝔪.comap (AdjoinRoot.mk G) := by
    rw [hmem, AdjoinRoot.mk_C, psiI_of]; exact w.2
  have hG𝔐 : G ∈ 𝔪.comap (AdjoinRoot.mk G) := by
    rw [Ideal.mem_comap, AdjoinRoot.mk_self]; exact 𝔪.zero_mem
  have h𝔐max : (𝔪.comap (AdjoinRoot.mk G)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ AdjoinRoot.mk_surjective
  -- `G_w ∉ 𝔐`, by H2
  have hy : derivative G ∉ 𝔪.comap (AdjoinRoot.mk G) := by
    intro hG'
    obtain ⟨a, b, hab⟩ := hsq
    set E := a.map Polynomial.C * G + b.map Polynomial.C * derivative G - 1
    have hE0 : E.map (evalRingHom 0) = 0 := by
      have hc : (evalRingHom (0 : K)).comp (Polynomial.C : K →+* K[X]) = RingHom.id K :=
        RingHom.ext fun r => by simp
      simp only [E, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.map_map, hc, Polynomial.map_id]
      rw [← derivative_map, atInf_eval_zero C hC hE, hab, sub_self]
    have hEdvd : Polynomial.C (X : K[X]) ∣ E := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      have := congrArg (fun p => p.coeff i) hE0
      simpa only [coeff_map, coe_evalRingHom, coeff_zero] using this
    have hE𝔐 : E ∈ 𝔪.comap (AdjoinRoot.mk G) := by
      obtain ⟨r, hr⟩ := hEdvd; rw [hr]; exact Ideal.mul_mem_right _ _ hX
    have h1 : (1 : K[X][X]) ∈ 𝔪.comap (AdjoinRoot.mk G) := by
      have : (1 : K[X][X]) = a.map Polynomial.C * G + b.map Polynomial.C * derivative G - E := by
        simp only [E]; ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hG𝔐) (Ideal.mul_mem_left _ _ hG')) hE𝔐
    exact h𝔐max.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨π, hπ𝔐, hπF, hπm, hmax⟩ := local_maximal G hGm hGd 𝔪 D (Or.inr hy)
  have hπ := hπm hy
  -- `v(m) = exp(−1)`
  set v := w.1.valuation (FF C.atInf)
  have hv : ∀ b ∉ 𝔪, v (toFFK C.atInf b) = 1 := by
    intro b hb
    rw [← psiI_spec]
    refine le_antisymm (w.1.valuation_le_one _) (not_lt.1 fun h => hb ?_)
    exact (w.1.valuation_lt_one_iff_mem _).1 h
  have hfrac : ∀ z : FF C.atInf, ∃ b₁ b₂ : AdjoinRoot G, b₂ ≠ 0 ∧ z * toFFK C.atInf b₂ = toFFK C.atInf b₁ := by
    intro z
    let _ : Algebra (AdjoinRoot G) (FF C.atInf) := (toFFK C.atInf).toAlgebra
    have := isFractionRing_B C.atInf
    obtain ⟨x, y, hy0, hxy⟩ := IsFractionRing.div_surjective (A := AdjoinRoot G) z
    refine ⟨x, y, nonZeroDivisors.ne_zero hy0, ?_⟩
    have hy' : toFFK C.atInf y ≠ 0 := fun h => nonZeroDivisors.ne_zero hy0 (toFFK_injective C.atInf (by rw [h, map_zero]))
    rw [← hxy]; change toFFK C.atInf x / toFFK C.atInf y * toFFK C.atInf y = _
    rw [div_mul_cancel₀ _ hy']
  have hm := val_pi_eq 𝔪 (AdjoinRoot.mk G π) hmax (toFFK C.atInf) v hv (toFFK_injective C.atInf)
    (fun h => hπF (AdjoinRoot.mk_eq_zero.1 h))
    (by rw [← psiI_spec]; exact (w.1.valuation_lt_one_iff_mem _).2 hπ𝔐)
    hfrac (w.1.valuation_exists_uniformizer (FF C.atInf))
  rw [hπ, toFFK, AdjoinRoot.lift_mk, eval₂_C] at hm
  -- `m = X·unit`
  obtain ⟨c, hc⟩ := (D.hmem X).1 hX
  have hcu : IsUnit c := (irreducible_X.isUnit_or_isUnit hc).resolve_left D.hmirr.not_isUnit
  obtain ⟨k, hk, rfl⟩ := Polynomial.isUnit_iff.1 hcu
  have hCk : algebraMap K[X] (FF C.atInf) (Polynomial.C k) = algebraMap K (FF C.atInf) k := by
    rw [IsScalarTower.algebraMap_apply K K[X] (FF C.atInf), Polynomial.algebraMap_eq]
  rw [xF_atInf_eq, hc, map_mul, map_mul, hm, hCk, val_const_inf C w.1 k hk.ne_zero, mul_one]

/-- **`x` has a simple pole at every infinite place.** -/
theorem val_xF_inf (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable) (w : Risch.GC.K.InfPlace C) :
    Risch.GC.K.Place.val C (.inr w) (xF C) = WithZero.exp 1 := by
  change w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (xF C)) = _
  rw [Risch.GC.K.phiInf_xF, map_inv₀, val_t_inf C hC hsq w, ← WithZero.exp_neg, neg_neg]

end AtInf

end Risch.AlgC.M4

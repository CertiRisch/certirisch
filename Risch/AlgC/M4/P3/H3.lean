import Risch.AlgC.M4.B1
import Risch.AlgC.M4.ParAt
import Risch.AlgC.M4.PointCount
import Risch.AlgC.M4.Step234b
import Risch.AlgC.M4.Step56b

/-!
# ADR 0062 P3, H3: system (11) is uniquely solvable modulo `V` (Trager pp. 46–48)

**H3** `dvd_of_trager`: if `Zⱼ = UV·Bⱼ′ − kUV′·Bⱼ + T·Σᵢ Bᵢ Mᵢⱼ` is divisible by `V` for every `j` (system (11)'s
homogeneous form), then so is every `Bᵢ`. Through a point `P` over a root `ξ` of `V` where `φ = Σ Bᵢyⁱ` has order
`m` below `V`'s order `e` (Lemma 1, B1), along a parametrization `(X, Y)` (S7):
`Z(X, Y)·X′ = U(X)·(V(X)·Φ′ − k·V(X)′·Φ)` has order `m + e − 1` (Trager Lemma [2] in series form, `order_wronskian`),
while `Z ∈ V·OC` forces at least `e + (e − 1)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P3

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

/-! ### H3a: the leading term of `f·g′ − k·f′·g` -/

section Series

variable {L : Type*} [Field L] [CharZero L]

local notation "dS" => PowerSeries.derivative (R := L)

lemma X_mul_derivative_X_pow_mul (n : ℕ) (a : PowerSeries L) :
    PowerSeries.X * dS (PowerSeries.X ^ n * a) =
      (n : PowerSeries L) * PowerSeries.X ^ n * a + PowerSeries.X ^ (n + 1) * dS a := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_X]
  rcases n with _ | n
  · simp
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- **H3a.** If `ord f = e`, `ord g = m` and `m ≠ k·e` in `L`, then `ord (X·(f·g′ − k·f′·g)) = e + m`. -/
theorem order_wronskian (f g : PowerSeries L) (e m k : ℕ) (hf : f.order = e) (hg : g.order = m)
    (hmk : (m : L) ≠ k * e) :
    (PowerSeries.X * (f * dS g - (k : PowerSeries L) * dS f * g)).order = ((e + m : ℕ) : ℕ∞) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  set a := f.divXPowOrder
  set b := g.divXPowOrder
  have hfa : f = PowerSeries.X ^ e * a := by
    have := (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
    rw [hf] at this; simpa using this.symm
  have hgb : g = PowerSeries.X ^ m * b := by
    have := (PowerSeries.X_pow_order_mul_divXPowOrder (f := g))
    rw [hg] at this; simpa using this.symm
  have ha0 : PowerSeries.constantCoeff a ≠ 0 := fun h => hf0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h)
  have hb0 : PowerSeries.constantCoeff b ≠ 0 := fun h => hg0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h)
  have key : PowerSeries.X * (f * dS g - (k : PowerSeries L) * dS f * g) =
      PowerSeries.X ^ (e + m) * (((m : PowerSeries L) - (k : PowerSeries L) * (e : PowerSeries L)) * a * b +
        PowerSeries.X * (a * dS b - (k : PowerSeries L) * dS a * b)) := by
    have h1 := X_mul_derivative_X_pow_mul m b
    have h2 := X_mul_derivative_X_pow_mul e a
    calc PowerSeries.X * (f * dS g - (k : PowerSeries L) * dS f * g)
        = f * (PowerSeries.X * dS g) - (k : PowerSeries L) * (PowerSeries.X * dS f) * g := by ring
      _ = PowerSeries.X ^ e * a * ((m : PowerSeries L) * PowerSeries.X ^ m * b + PowerSeries.X ^ (m + 1) * dS b) -
          (k : PowerSeries L) * ((e : PowerSeries L) * PowerSeries.X ^ e * a + PowerSeries.X ^ (e + 1) * dS a) *
            (PowerSeries.X ^ m * b) := by
          rw [hfa, hgb, h1, h2]
      _ = _ := by ring
  have hQ : PowerSeries.constantCoeff (((m : PowerSeries L) - (k : PowerSeries L) * (e : PowerSeries L)) * a * b +
      PowerSeries.X * (a * dS b - (k : PowerSeries L) * dS a * b)) ≠ 0 := by
    simp only [map_add, map_mul, map_sub, map_natCast, PowerSeries.constantCoeff_X, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hmk) ha0) hb0
  rw [key, PowerSeries.order_mul, PowerSeries.order_X_pow,
    PowerSeries.order_zero_of_isUnit ((PowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 hQ)),
    add_zero]

end Series

/-! ### H3 -/

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "dS" => PowerSeries.derivative (R := ℂ_[p])

/-- `Σᵢ bᵢ yⁱ ∈ FF C`. -/
noncomputable def zOf (b : Fin C.n → K[X]) : FF C :=
  ∑ k, algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) (b k)) * yF C ^ (k : ℕ)

/-- System (11)'s left-hand side, coordinate `j`. -/
noncomputable def zCoord (B : Fin C.n → K[X]) (U V T : K[X]) (M : Fin C.n → Fin C.n → K[X]) (k : ℕ)
    (j : Fin C.n) : K[X] :=
  U * V * derivative (B j) - (k : K[X]) * U * derivative V * B j + T * ∑ i, B i * M i j

/-- The derivative matrix's defining identity, polynomially: `E·(yⁱ)′ = Σⱼ Mᵢⱼ yʲ` with `y′ = −F_x/F_y`, i.e.
`F ∣ E·i·yⁱ⁻¹·(−F_x) − (Σⱼ Mᵢⱼ yʲ)·F_y`. -/
def MatId (E : K[X]) (M : Fin C.n → Fin C.n → K[X]) : Prop :=
  ∀ i : Fin C.n, C.toPoly ∣ Polynomial.C (E * (i : K[X])) * X ^ ((i : ℕ) - 1) * (-dXL C.toPoly) -
    (∑ j, Polynomial.C (M i j) * X ^ (j : ℕ)) * derivative C.toPoly

/-- S1 (Lemma 1 and Dedekind): if `V` does not divide every `Bᵢ`, some place sees `φ` with a smaller order than `V`. -/
theorem S1_exists_place
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : Fin C.n → K[X]) (V : K[X]) (hV : V ≠ 0) (hB : ¬ ∀ i, V ∣ B i) :
    ∃ v : HeightOneSpectrum (OC C),
      v.valuation (FF C) (algebraMap K[X] (FF C) V) < v.valuation (FF C) (zOf C B) := by
  classical
  by_contra h
  push Not at h
  apply hB
  have hVF : algebraMap K[X] (FF C) V ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF C)).injective).2
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hV)
  have hw : zOf C B / algebraMap K[X] (FF C) V ∈ (algebraMap (OC C) (FF C)).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) _ fun v => ?_
    rw [map_div₀]
    have hv0 : v.valuation (FF C) (algebraMap K[X] (FF C) V) ≠ 0 := (_root_.map_ne_zero _).2 hVF
    exact (div_le_one₀ (zero_lt_iff.2 hv0)).2 (h v)
  obtain ⟨w, hw⟩ := hw
  obtain ⟨c, hc⟩ := normal_main C hsm w
  change Risch.G5.K.InRK C (algebraMap (OC C) (FF C) w) c at hc
  rw [hw] at hc
  -- `zOf B = zOf (V • c)`
  have hz : zOf C B = zOf C (fun k => V * c k) := by
    have : zOf C B = algebraMap K[X] (FF C) V * (zOf C B / algebraMap K[X] (FF C) V) := by
      field_simp
    rw [this, hc, zOf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), map_mul, map_mul]; ring
  have h1 := toFFK_bivOfVec C (zOf C B) B rfl
  have h2 := toFFK_bivOfVec C (zOf C B) (fun k => V * c k) hz
  rw [← h2] at h1
  have hmk := toFFK_injective C h1
  rw [AdjoinRoot.mk_eq_mk] at hmk
  have hdeg : (bivOfVec B - bivOfVec (fun k => V * c k)).degree < C.toPoly.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (Risch.GC.K.toPoly_monic C)), Risch.G5.K.natDegree_toPolyK,
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_bivOfVec, coeff_bivOfVec, dite_eq_right (by omega), dite_eq_right (by omega), sub_zero]
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt hmk hdeg
  intro i
  have := congrArg (fun P => P.coeff i) h0
  simp only [coeff_sub, coeff_bivOfVec, i.2, ↓reduceDIte, coeff_zero, sub_eq_zero] at this
  exact ⟨c i, this⟩

theorem bivOfVec_bConst (hn : 1 ≤ C.n) (u : K[X]) : bivOfVec (bConst C u) = Polynomial.C u := by
  ext1 i
  rw [coeff_bivOfVec, Polynomial.coeff_C]
  by_cases hi : i = 0
  · subst hi; simp [bConst, show 0 < C.n by omega]
  · split_ifs with h <;> simp_all [bConst]

/-- S2–S3: at the place of S1, a `ℂ_p`-point, a parametrization there, and the two orders (B1). -/
theorem S23_point
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (B : Fin C.n → K[X]) (hBint : ∀ k j, ‖σ ((B k).coeff j)‖ ≤ 1)
    (V : K[X]) (hVint : ∀ j, ‖σ (V.coeff j)‖ ≤ 1) (hV : V ≠ 0) (v : HeightOneSpectrum (OC C))
    (hlt : v.valuation (FF C) (algebraMap K[X] (FF C) V) < v.valuation (FF C) (zOf C B)) :
    ∃ (ξ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]), OverPlC σ C v ξ η ∧ ParAt (bivσ σ C.toPoly) ξ η Xs Ys ∧
      ∃ e m : ℕ, m < e ∧ (εK σ Xs Ys (Polynomial.C V)).order = e ∧ (εK σ Xs Ys (bivOfVec B)).order = m := by
  classical
  have hn : 1 ≤ C.n := n_pos C
  -- a point over `v`
  obtain ⟨hcard, -⟩ := ncard_overPlC C σ v hsm
  have hne : {q : ℂ_[p] × ℂ_[p] | OverPlC σ C v q.1 q.2}.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [hcard]; exact (finrank_pos_kappa C v).ne'
  obtain ⟨⟨ξ, η⟩, hP⟩ := hne
  have hFpt : evalPt (bivσ σ C.toPoly) ξ η = 0 := by
    rw [evalPt_eq_evalAt, bivσ_map σ C.toPoly hint]; exact hP.1
  obtain ⟨Xs, Ys, hpar⟩ := exists_parAt _ hsmCp ξ η hFpt
  refine ⟨ξ, η, Xs, Ys, hP, hpar, ?_⟩
  -- the elements in `OC`
  have hinj : Function.Injective (algebraMap K[X] (FF C)) := by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) (FF C)]
    exact (algebraMap (RatFunc K) (FF C)).injective.comp (IsFractionRing.injective K[X] (RatFunc K))
  have hVO : algebraMap K[X] (OC C) V ≠ 0 := fun h0 => hV (hinj (by
    rw [IsScalarTower.algebraMap_apply K[X] (OC C) (FF C), h0, map_zero, map_zero]))
  obtain ⟨e, he⟩ := exists_val_eq C v _ hVO
  rw [← IsScalarTower.algebraMap_apply] at he
  have hφ : zOf C B ∈ (algebraMap (OC C) (FF C)).range := by
    have hmem : zOf C B ∈ OC C := by
      refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (isIntegral_yF C) _)
      rw [← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ _
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := hφ
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hφ
    rw [← hφ, map_zero] at hlt
    exact absurd hlt (not_lt.2 zero_le)
  obtain ⟨m, hm⟩ := exists_val_eq C v _ hφ0
  rw [hφ] at hm
  have hoV := (b1_main σ C hint hsmCp v ξ η hP Xs Ys hpar _ (bConst C V) (inRK_bConst C hn V)
    (int_bConst C σ V hVint) e).2 he
  have hoφ := (b1_main σ C hint hsmCp v ξ η hP Xs Ys hpar _ B rfl hBint m).2 hm
  rw [evalSer_bivσ σ Xs Ys _ (int_bivOfVec σ _ (int_bConst C σ V hVint)), bivOfVec_bConst C hn] at hoV
  rw [evalSer_bivσ σ Xs Ys _ (int_bivOfVec σ _ hBint)] at hoφ
  refine ⟨e, m, ?_, hoV, hoφ⟩
  rw [he, hm] at hlt
  have := (WithZero.exp_lt_exp).1 hlt
  omega

/-! ### S4: the chain rule along `(X, Y)` and the series identity -/

/-- `q(X)` for `q ∈ K[x]`, through `σ`. -/
lemma eval₂_eq_aeval (Xs : PowerSeries ℂ_[p]) (q : K[X]) :
    q.eval₂ (PowerSeries.C.comp (embC σ)) Xs = Polynomial.aeval Xs (q.map (embC σ)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl

lemma deriv_eval₂ (Xs : PowerSeries ℂ_[p]) (q : K[X]) :
    dS (q.eval₂ (PowerSeries.C.comp (embC σ)) Xs) =
      (derivative q).eval₂ (PowerSeries.C.comp (embC σ)) Xs * dS Xs := by
  rw [eval₂_eq_aeval, eval₂_eq_aeval, Derivation.map_aeval, Polynomial.derivative_map, smul_eq_mul]

lemma εK_C (Xs Ys : PowerSeries ℂ_[p]) (q : K[X]) :
    εK σ Xs Ys (Polynomial.C q) = q.eval₂ (PowerSeries.C.comp (embC σ)) Xs := by
  simp [εK]

/-- **The chain rule** along `(X(v), Y(v))`. -/
theorem deriv_εK (Xs Ys : PowerSeries ℂ_[p]) (a : K[X][X]) :
    dS (εK σ Xs Ys a) = εK σ Xs Ys (dXL a) * dS Xs + εK σ Xs Ys (derivative a) * dS Ys := by
  induction a using Polynomial.induction_on with
  | C q => rw [εK_C, deriv_eval₂, dXL_C, εK_C, derivative_C, map_zero, zero_mul, add_zero]
  | add a b ha hb => rw [map_add, Derivation.map_add, ha, hb, dXL_add', map_add, derivative_add, map_add]; ring
  | monomial k q ih =>
    have hX : dXL (X : K[X][X]) = 0 := by simp [dXL, support_X]
    have e1 : dXL (Polynomial.C q * X ^ k * X) = dXL (Polynomial.C q * X ^ k) * X := by
      rw [dXL_mul, hX, mul_zero, add_zero]
    have eY : εK σ Xs Ys X = Ys := by simp [εK]
    have e2 : derivative (Polynomial.C q * X ^ k * X) = derivative (Polynomial.C q * X ^ k) * X +
        Polynomial.C q * X ^ k := by
      rw [derivative_mul (f := Polynomial.C q * X ^ k) (g := X), derivative_X, mul_one]
    rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, ih, e1, e2, eY]
    simp only [map_mul, map_add, eY, smul_eq_mul]
    ring

/-- The two partials of `F` do not both vanish along a parametrization: `F_y(X, Y) ≠ 0` once `X′ ≠ 0`. -/
theorem εK_Fy_ne (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (ξ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys) (hX' : dS Xs ≠ 0) :
    εK σ Xs Ys (derivative C.toPoly) ≠ 0 := by
  intro h0
  have hF : εK σ Xs Ys C.toPoly = 0 := by
    have := hpar.2.2.1; rwa [evalSer_bivσ σ Xs Ys C.toPoly hint] at this
  have hch := deriv_εK σ Xs Ys C.toPoly
  rw [hF, map_zero, h0, zero_mul, add_zero] at hch
  have hFx : εK σ Xs Ys (dXL C.toPoly) = 0 := (mul_eq_zero.1 hch.symm).resolve_right hX'
  have hpt : ∀ a : K[X][X], εK σ Xs Ys a = 0 → evalAt (a.map (mapRingHom (embC σ))) ξ η = 0 := fun a ha => by
    rw [evalAt_map_eq, ← cc_εK σ ξ η Xs Ys hpar.1 hpar.2.1, ha, map_zero]
  have hFpt : evalPt (bivσ σ C.toPoly) ξ η = 0 := by
    rw [evalPt_eq_evalAt, bivσ_map σ C.toPoly hint]; exact hpt _ hF
  rcases hsmCp ξ η hFpt with hx | hy
  · exact hx (by rw [evalPt_eq_evalAt, derivX_bivσ_map σ _ hint]; exact hpt _ hFx)
  · exact hy (by rw [evalPt_eq_evalAt, derivative_bivσ_map σ _ hint]; exact hpt _ h0)

/-- `e q := q(X)` through `σ`. -/
local notation "eX" Xs:max q:max => (Polynomial.eval₂ (PowerSeries.C.comp (embC σ)) Xs q)

/-- **The derivative matrix along the parametrization:** `E(X)·(Yⁱ)′ = X′·Σⱼ Mᵢⱼ(X) Yʲ`. -/
theorem matId_series (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (ξ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys) (hX' : dS Xs ≠ 0)
    (E : K[X]) (M : Fin C.n → Fin C.n → K[X]) (hM : MatId C E M) (i : Fin C.n) :
    eX Xs E * ((i : PowerSeries ℂ_[p]) * Ys ^ ((i : ℕ) - 1)) * dS Ys =
      dS Xs * ∑ j, eX Xs (M i j) * Ys ^ (j : ℕ) := by
  have hF : εK σ Xs Ys C.toPoly = 0 := by
    have := hpar.2.2.1; rwa [evalSer_bivσ σ Xs Ys C.toPoly hint] at this
  have hch := deriv_εK σ Xs Ys C.toPoly
  rw [hF, map_zero] at hch
  have hFy := εK_Fy_ne C σ hint hsmCp ξ η Xs Ys hpar hX'
  obtain ⟨q, hq⟩ := hM i
  have hz := congrArg (εK σ Xs Ys) hq
  rw [show εK σ Xs Ys (C.toPoly * q) = 0 by rw [map_mul, hF, zero_mul]] at hz
  have eY : εK σ Xs Ys X = Ys := by simp [εK]
  simp only [map_sub, map_mul, map_pow, map_neg, map_sum, εK_C, eY, map_natCast] at hz
  apply mul_left_cancel₀ hFy
  linear_combination (dS Xs) * hz +
    -(eX Xs E * ((i : ℕ) : PowerSeries ℂ_[p]) * Ys ^ ((i : ℕ) - 1)) * hch

/-- **S4.** `Z(X, Y)·X′ = U(X)·(V(X)·Φ′ − k·V(X)′·Φ)` along the parametrization, `Φ = φ(X, Y)`. -/
theorem S4_identity (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (ξ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys) (hX' : dS Xs ≠ 0)
    (B : Fin C.n → K[X]) (U V T E : K[X]) (M : Fin C.n → Fin C.n → K[X]) (k : ℕ) (hTE : T * E = U * V)
    (hM : MatId C E M) :
    εK σ Xs Ys (∑ j, Polynomial.C (zCoord C B U V T M k j) * X ^ (j : ℕ)) * dS Xs =
      eX Xs U * (eX Xs V * dS (εK σ Xs Ys (bivOfVec B)) -
        (k : PowerSeries ℂ_[p]) * dS (eX Xs V) * εK σ Xs Ys (bivOfVec B)) := by
  have eY : εK σ Xs Ys X = Ys := by simp [εK]
  set ev := Polynomial.eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs with hev
  have hevx : ∀ q : K[X], eX Xs q = ev q := fun q => rfl
  have hΦ : εK σ Xs Ys (bivOfVec B) = ∑ i, ev (B i) * Ys ^ (i : ℕ) := by
    simp only [bivOfVec, map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, εK_C, eY, hevx]
  have hdΦ : dS (εK σ Xs Ys (bivOfVec B)) =
      ∑ i, (ev (derivative (B i)) * dS Xs * Ys ^ (i : ℕ) +
        ev (B i) * (((i : ℕ) : PowerSeries ℂ_[p]) * Ys ^ ((i : ℕ) - 1) * dS Ys)) := by
    rw [hΦ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← hevx, deriv_eval₂, hevx, hevx]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  have hdV : dS (eX Xs V) = ev (derivative V) * dS Xs := by rw [deriv_eval₂]; rfl
  have hET : ev T * ev E = ev U * ev V := by rw [← map_mul, ← map_mul, hTE]
  have hkey : ∀ i, ev U * ev V * (ev (B i) * (((i : ℕ) : PowerSeries ℂ_[p]) * Ys ^ ((i : ℕ) - 1) * dS Ys)) =
      ev T * ev (B i) * (dS Xs * ∑ j, ev (M i j) * Ys ^ (j : ℕ)) := fun i => by
    have hm := matId_series C σ hint hsmCp ξ η Xs Ys hpar hX' E M hM i
    simp only [hevx] at hm
    rw [← hm, ← hET]; ring
  have hZ : εK σ Xs Ys (∑ j, Polynomial.C (zCoord C B U V T M k j) * X ^ (j : ℕ)) =
      ∑ j, (ev U * ev V * ev (derivative (B j)) - (k : PowerSeries ℂ_[p]) * ev U * ev (derivative V) * ev (B j) +
        ev T * ∑ i, ev (B i) * ev (M i j)) * Ys ^ (j : ℕ) := by
    simp only [map_sum, map_mul, map_pow, εK_C, eY, zCoord, hevx, map_sub, map_add, map_natCast]
  rw [hZ, hdΦ, hΦ, hdV, hevx V, hevx U]
  have hT : ∑ j, ev T * (∑ i, ev (B i) * ev (M i j)) * Ys ^ (j : ℕ) * dS Xs =
      ∑ i, ev U * ev V * (ev (B i) * (((i : ℕ) : PowerSeries ℂ_[p]) * Ys ^ ((i : ℕ) - 1) * dS Ys)) := by
    rw [Finset.sum_congr rfl fun i _ => hkey i]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsplit : (∑ j, (ev U * ev V * ev (derivative (B j)) - (k : PowerSeries ℂ_[p]) * ev U * ev (derivative V) *
      ev (B j) + ev T * ∑ i, ev (B i) * ev (M i j)) * Ys ^ (j : ℕ)) * dS Xs =
      ∑ j, (ev U * ev V * ev (derivative (B j)) * Ys ^ (j : ℕ) * dS Xs -
        (k : PowerSeries ℂ_[p]) * ev U * ev (derivative V) * ev (B j) * Ys ^ (j : ℕ) * dS Xs) +
      ∑ j, ev T * (∑ i, ev (B i) * ev (M i j)) * Ys ^ (j : ℕ) * dS Xs := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, hT, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### S5–S6 and the assembly -/

/-- `ord g′ = ord g − 1` for `1 ≤ ord g < ∞` (characteristic 0). -/
theorem order_derivative {L : Type*} [Field L] [CharZero L] (g : PowerSeries L) (e : ℕ) (he : 1 ≤ e)
    (hg : g.order = e) : (PowerSeries.derivative (R := L) g).order = (e - 1 : ℕ) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  set a := g.divXPowOrder
  have hga : g = PowerSeries.X ^ e * a := by
    have := (PowerSeries.X_pow_order_mul_divXPowOrder (f := g)); rw [hg] at this; simpa using this.symm
  have ha0 : PowerSeries.constantCoeff a ≠ 0 :=
    fun h => hg0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h)
  have key : PowerSeries.X * PowerSeries.derivative (R := L) g =
      PowerSeries.X ^ e * ((e : PowerSeries L) * a + PowerSeries.X * PowerSeries.derivative (R := L) a) := by
    rw [hga, X_mul_derivative_X_pow_mul]; ring
  have hQ : PowerSeries.constantCoeff ((e : PowerSeries L) * a + PowerSeries.X * PowerSeries.derivative (R := L) a) ≠ 0 := by
    simp only [map_add, map_mul, map_natCast, PowerSeries.constantCoeff_X, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ha0
  have h1 := congrArg PowerSeries.order key
  rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_X, PowerSeries.order_X_pow,
    PowerSeries.order_zero_of_isUnit ((PowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 hQ)),
    add_zero] at h1
  have hfin : (PowerSeries.derivative (R := L) g).order ≠ ⊤ := by
    intro htop; rw [htop] at h1; simp at h1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hn] at h1 ⊢
  have : 1 + n = e := by exact_mod_cast h1
  congr 1; omega

lemma cc_eX (ξ : ℂ_[p]) (Xs : PowerSeries ℂ_[p]) (hX : PowerSeries.constantCoeff Xs = ξ) (q : K[X]) :
    PowerSeries.constantCoeff (eX Xs q) = (q.map (embC σ)).eval ξ := by
  have := cc_εK σ ξ ξ Xs Xs hX hX (Polynomial.C q)
  rw [εK_C] at this
  rw [this, eval₂_C, Polynomial.eval_map, Polynomial.coe_eval₂RingHom]

/-- S5: at a root `ξ` of a squarefree `V`, `ord V(X) = ord (X − ξ)`. -/
theorem order_eX_root (V : K[X]) (hV : IsCoprime V (derivative V)) (ξ : ℂ_[p]) (Xs : PowerSeries ℂ_[p])
    (hX : PowerSeries.constantCoeff Xs = ξ) (hroot : (V.map (embC σ)).eval ξ = 0) :
    (eX Xs V).order = (Xs - PowerSeries.C ξ).order := by
  set Vc := V.map (embC σ)
  have hfac := (Polynomial.mul_divByMonic_eq_iff_isRoot (a := ξ) (p := Vc)).2 hroot
  set W := Vc /ₘ (X - Polynomial.C ξ)
  have hW : W.eval ξ ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := hV
    have h1 := congrArg (fun q => (q.map (embC σ)).eval ξ) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_one, Polynomial.eval_one] at h1
    have hd : ((derivative V).map (embC σ)).eval ξ = 0 := by
      rw [← Polynomial.derivative_map]
      change (derivative Vc).eval ξ = 0
      rw [← hfac, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_mul, add_zero, h0]
    rw [hroot, hd, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hev : eX Xs V = (Xs - PowerSeries.C ξ) * Polynomial.aeval Xs W := by
    rw [eval₂_eq_aeval]
    change Polynomial.aeval Xs Vc = _
    rw [← hfac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
  have hcc : PowerSeries.constantCoeff (Polynomial.aeval Xs W) ≠ 0 := by
    have : PowerSeries.constantCoeff (Polynomial.aeval Xs W) = W.eval ξ := by
      have hcomp : (PowerSeries.constantCoeff (R := ℂ_[p])).comp (algebraMap ℂ_[p] (PowerSeries ℂ_[p])) =
          RingHom.id _ := RingHom.ext fun c => by simp
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, hX]; rfl
    rw [this]; exact hW
  rw [hev, PowerSeries.order_mul,
    PowerSeries.order_zero_of_isUnit ((PowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 hcc)),
    add_zero]

/-- **H3 (Trager pp. 46–48).** If `V` (squarefree, coprime to `U`, with `TE = UV`) divides every coordinate of
system (11)'s left-hand side, it divides every `Bᵢ`: the map `B ↦ (11)` is injective on `(K[x]/V)ⁿ` for `k ≥ 1`. -/
theorem dvd_of_trager
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (B : Fin C.n → K[X]) (hBint : ∀ k j, ‖σ ((B k).coeff j)‖ ≤ 1)
    (U V T E : K[X]) (hVint : ∀ j, ‖σ (V.coeff j)‖ ≤ 1) (hV0 : V ≠ 0) (hVsq : IsCoprime V (derivative V))
    (hUV : IsCoprime U V) (hTE : T * E = U * V) (M : Fin C.n → Fin C.n → K[X]) (hM : MatId C E M)
    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ zCoord C B U V T M k j) : ∀ i, V ∣ B i := by
  by_contra hB
  obtain ⟨v, hlt⟩ := S1_exists_place C hsm B V hV0 hB
  obtain ⟨ξ, η, Xs, Ys, -, hpar, e, m, hme, he, hm⟩ :=
    S23_point C σ hsm hint hsmCp B hBint V hVint hV0 v hlt
  rw [εK_C] at he
  -- `V(ξ) = 0`, and the orders of `X − ξ`, `X′`, `U(X)`
  have hroot : (V.map (embC σ)).eval ξ = 0 := by
    rw [← cc_eX σ ξ Xs hpar.1 V]
    by_contra h0
    rw [PowerSeries.order_zero_of_isUnit ((PowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 h0))] at he
    exact absurd (by exact_mod_cast he : (0 : ℕ) = e) (by omega)
  have hXe : (Xs - PowerSeries.C ξ).order = e := by
    rw [← order_eX_root σ V hVsq ξ Xs hpar.1 hroot, he]
  have he1 : 1 ≤ e := by omega
  have hX'o : (dS Xs).order = (e - 1 : ℕ) := by
    rw [← order_derivative (Xs - PowerSeries.C ξ) e he1 hXe, map_sub, PowerSeries.derivative_C, sub_zero]
  have hX' : dS Xs ≠ 0 := by intro h0; rw [h0, PowerSeries.order_zero] at hX'o; exact ENat.top_ne_natCast _ hX'o
  have hUo : (eX Xs U).order = 0 := by
    refine PowerSeries.order_zero_of_isUnit ((PowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 ?_))
    rw [cc_eX σ ξ Xs hpar.1 U]
    intro h0
    obtain ⟨a, b, hab⟩ := hUV
    have h1 := congrArg (fun q => (q.map (embC σ)).eval ξ) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_one, Polynomial.eval_one, h0, hroot, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  -- S4 and the orders
  have hid := S4_identity C σ hint hsmCp ξ η Xs Ys hpar hX' B U V T E M k hTE hM
  have hw := order_wronskian (eX Xs V) (εK σ Xs Ys (bivOfVec B)) e m k he hm
    (by rw [← Nat.cast_mul]; exact fun h => by have := Nat.cast_injective h; nlinarith)
  -- S6: `Z ∈ V·K[x][y]`
  have hS6 : (e : ℕ∞) ≤ (εK σ Xs Ys (∑ j, Polynomial.C (zCoord C B U V T M k j) * X ^ (j : ℕ))).order := by
    choose w hw' using hZ
    have : (∑ j, Polynomial.C (zCoord C B U V T M k j) * X ^ (j : ℕ)) =
        Polynomial.C V * ∑ j, Polynomial.C (w j) * X ^ (j : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hw' j, map_mul, mul_assoc]
    rw [this, map_mul, PowerSeries.order_mul, εK_C, he]
    exact le_self_add
  have h2 := congrArg (fun f => PowerSeries.order (PowerSeries.X * f)) hid
  rw [show PowerSeries.X * (εK σ Xs Ys (∑ j, Polynomial.C (zCoord C B U V T M k j) * X ^ (j : ℕ)) * dS Xs) =
      PowerSeries.X * dS Xs * εK σ Xs Ys (∑ j, Polynomial.C (zCoord C B U V T M k j) * X ^ (j : ℕ)) by ring,
    show PowerSeries.X * (eX Xs U * (eX Xs V * dS (εK σ Xs Ys (bivOfVec B)) - (k : PowerSeries ℂ_[p]) *
      dS (eX Xs V) * εK σ Xs Ys (bivOfVec B))) = eX Xs U * (PowerSeries.X * (eX Xs V * dS (εK σ Xs Ys (bivOfVec B)) -
      (k : PowerSeries ℂ_[p]) * dS (eX Xs V) * εK σ Xs Ys (bivOfVec B))) by ring,
    PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_X, hX'o, hUo, hw,
    zero_add] at h2
  -- `1 + (e − 1) + ord Z = e + m`, with `ord Z ≥ e` and `m < e`
  have hfin : (εK σ Xs Ys (∑ j, Polynomial.C (zCoord C B U V T M k j) * X ^ (j : ℕ))).order ≠ ⊤ := by
    intro htop; rw [htop, add_top] at h2
    exact ENat.top_ne_natCast _ h2
  obtain ⟨z, hz⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hz] at h2 hS6
  have h3 : 1 + (e - 1) + z = e + m := by exact_mod_cast h2
  have h4 : e ≤ z := by exact_mod_cast hS6
  omega

end Main

end Risch.AlgC.M4.P3

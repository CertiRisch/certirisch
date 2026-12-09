import Risch.AlgC.M4.ParAt
import Risch.AlgC.M4.Recentre
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# ADR 0062: Lemma 6′'s local factors (for S3 and S4)

At a point `P = (x₁, η)` of the curve with a parametrization `(X(v), Y(v))`, `X(v) − x₁ = λ(v)ᵉ` with `λ` of order 1
(`exists_lambda`), and `v = μ(s)` with `μ = λ⁻¹` gives `X(μ(s)) = x₁ + sᵉ`. With `ζ` a primitive `e`-th root of unity,
the `e` series `y_k(s) = Y(μ(ζᵏ s))` are distinct roots of the re-centred tube factor over `ℂ_p⟦s⟧`; their product
`Π (y − y_k)` is invariant under `s ↦ ζ s`, so it descends to `ℂ_p⟦u⟧`, `u = sᵉ` (`descend`). This replaces a general
coprime-factor Hensel lifting: the local factor is built from the branch.

This file: the power-series toolkit (stage A).
-/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

local notation "PS" => PowerSeries ℂ_[p]

/-! ### Roots of unit series -/

theorem exists_pow_root (c : PS) (hc : PowerSeries.constantCoeff c ≠ 0) (e : ℕ) (he : 0 < e) :
    ∃ γ : PS, γ ^ e = c ∧ PowerSeries.constantCoeff γ ≠ 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff c) he
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_pow he.ne'] at hz; exact hc hz.symm
  set f : PS[X] := X ^ e - Polynomial.C c
  have h₁ : f.eval (PowerSeries.C z) ∈ Ideal.span {(PowerSeries.X : PS)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, hz]
  have h₂ : IsUnit (f.derivative.eval (PowerSeries.C z)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp [f, derivative_X_pow, hz0, he.ne']
  obtain ⟨γ, hγ, hγ'⟩ := exists_root_of_isAdicComplete _ f _ h₁ h₂
  refine ⟨γ, ?_, ?_⟩
  · have := hγ; simp only [IsRoot, f, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this; exact this
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
      sub_eq_zero] at hγ'
    rw [hγ']; exact hz0

/-- A series of order exactly `e ≥ 1` is the `e`-th power of a series of order 1. -/
theorem exists_lambda (τ : PS) (e : ℕ) (he : 0 < e) (hτ : τ.order = e) :
    ∃ lam : PS, lam ^ e = τ ∧ PowerSeries.constantCoeff lam = 0 ∧ PowerSeries.coeff 1 lam ≠ 0 := by
  have htn : τ.order.toNat = e := by rw [hτ]; rfl
  have hd : PowerSeries.constantCoeff τ.divXPowOrder ≠ 0 := by
    rw [PowerSeries.constantCoeff_divXPowOrder, htn]
    exact (PowerSeries.order_eq_nat.1 hτ).1
  obtain ⟨γ, hγ, hγ0⟩ := exists_pow_root _ hd e he
  refine ⟨PowerSeries.X * γ, ?_, by simp, by simpa [PowerSeries.coeff_succ_X_mul] using hγ0⟩
  rw [mul_pow, hγ, ← htn, PowerSeries.X_pow_order_mul_divXPowOrder]

/-! ### Substituting `sᵉ`, re-scaling, descent -/

theorem subst_X_pow_coeff (e : ℕ) (he : e ≠ 0) (f : PS) (n : ℕ) :
    PowerSeries.coeff n (f.subst (PowerSeries.X ^ e : PS) : PS) =
      if e ∣ n then PowerSeries.coeff (n / e) f else 0 := by
  rw [PowerSeries.coeff_subst_X_pow he]; simp

theorem subst_X_pow_injective (e : ℕ) (he : e ≠ 0) :
    Function.Injective fun f : PS => (f.subst (PowerSeries.X ^ e : PS) : PS) := by
  intro f g h
  ext n
  have := congrArg (PowerSeries.coeff (e * n)) h
  simp only [subst_X_pow_coeff e he, dvd_mul_right, if_true, Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero he)]
    at this
  exact this

theorem order_subst_X_pow (e : ℕ) (he : e ≠ 0) (f : PS) :
    PowerSeries.order (f.subst (PowerSeries.X ^ e : PS) : PS) = e * f.order := by
  by_cases hf : f = 0
  · subst hf
    rw [show ((0 : PS).subst (PowerSeries.X ^ e : PS) : PS) = 0 by
      rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow he), map_zero]]
    simp [ENat.mul_top (by exact_mod_cast he : (e : ℕ∞) ≠ 0)]
  obtain ⟨n0, hn0⟩ := ENat.ne_top_iff_exists.1 (PowerSeries.order_eq_top.not.2 hf)
  rw [← hn0, show (e : ℕ∞) * (n0 : ℕ∞) = ((e * n0 : ℕ) : ℕ∞) by push_cast; ring]
  rw [PowerSeries.order_eq_nat]
  have hn0' := PowerSeries.order_eq_nat.1 hn0.symm
  refine ⟨?_, fun i hi => ?_⟩
  · rw [subst_X_pow_coeff e he, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left n0 (Nat.pos_of_ne_zero he)]
    exact hn0'.1
  · rw [subst_X_pow_coeff e he]
    split_ifs with hd
    · obtain ⟨j, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero he)]
      exact hn0'.2 j (by nlinarith [Nat.pos_of_ne_zero he])
    · rfl

/-- `f(sᵉ) ↦ f`: keep the coefficients at multiples of `e`. -/
noncomputable def descend (e : ℕ) (f : PS) : PS := PowerSeries.mk fun n => PowerSeries.coeff (e * n) f

theorem subst_descend (e : ℕ) (he : e ≠ 0) (f : PS) (hf : ∀ n, ¬ e ∣ n → PowerSeries.coeff n f = 0) :
    ((descend e f).subst (PowerSeries.X ^ e : PS) : PS) = f := by
  ext n
  rw [subst_X_pow_coeff e he]
  split_ifs with hd
  · rw [descend, PowerSeries.coeff_mk, Nat.mul_div_cancel' hd]
  · exact (hf n hd).symm

theorem coeff_eq_zero_of_rescale (e : ℕ) (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ e) (f : PS)
    (hf : PowerSeries.rescale ζ f = f) (n : ℕ) (hn : ¬ e ∣ n) : PowerSeries.coeff n f = 0 := by
  have h := congrArg (PowerSeries.coeff n) hf
  rw [PowerSeries.coeff_rescale] at h
  have hz : ζ ^ n ≠ 1 := fun h1 => hn ((hζ.pow_eq_one_iff_dvd n).1 h1)
  have : (ζ ^ n - 1) * PowerSeries.coeff n f = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz)

theorem rescale_subst (a : ℂ_[p]) (f g : PS) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.rescale a (f.subst g : PS) = (f.subst (PowerSeries.rescale a g) : PS) := by
  have hgs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have has : PowerSeries.HasSubst (a • PowerSeries.X : PS) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hgs has]

/-! ### Stage B: the multiplicity at a point is at most the ramification `ord (X(v) − x₁)` -/

/-- `F(x, y)` at `x = x₀`, as a polynomial in `y` over `ℂ_p`. -/
noncomputable def fib (a : Biv p) (x₀ : ℂ_[p]) : ℂ_[p][X] := a.map (eval₂RingHom jz x₀)

theorem evalPt_eq_fib (a : Biv p) (x₀ η : ℂ_[p]) : evalPt a x₀ η = (fib a x₀).eval η := rfl

theorem evalSer_C_eq_fib (a : Biv p) (x₀ : ℂ_[p]) (Ys : PS) :
    evalSer a (PowerSeries.C x₀) Ys = (fib a x₀).eval₂ PowerSeries.C Ys := by
  rw [evalSer, fib, eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp

theorem derivative_swap (a : Biv p) : derivative (Bivariate.swap a) = Bivariate.swap (derivX a) := by
  induction a using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, derivative_add, derivX_add, map_add, hf, hg]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [show monomial n (f + g) = monomial n f + monomial n g from map_add _ _ _, map_add, derivative_add, hf, hg,
        derivX_add, map_add]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial, derivative_monomial, derivX_monomial, derivative_monomial,
        Bivariate.swap_monomial_monomial]
      congr 1
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, Polynomial.C_eq_natCast]
      ring

/-- Taylor in `x`: `F(x₁ + τ, Y) = F(x₁, Y) + τ·(F_x(x₁, Y) + c·τ)`. -/
theorem taylor_x (F : Biv p) (x₁ : ℂ_[p]) (τ Ys : PS) :
    ∃ c : PS, evalSer F (PowerSeries.C x₁ + τ) Ys =
      evalSer F (PowerSeries.C x₁) Ys + τ * (evalSer (derivX F) (PowerSeries.C x₁) Ys + c * τ) := by
  set G := (Bivariate.swap F).map (eval₂RingHom (PowerSeries.C.comp jz) Ys)
  have hG : ∀ X₀ : PS, evalSer F X₀ Ys = G.eval X₀ := fun X₀ => by
    rw [← evalSer_swap]; rfl
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add G (PowerSeries.C x₁) τ
  refine ⟨c, ?_⟩
  rw [hG, hG, ← hc]
  have hD : G.derivative.eval (PowerSeries.C x₁) = evalSer (derivX F) (PowerSeries.C x₁) Ys := by
    rw [derivative_map, derivative_swap, ← evalSer_swap]; rfl
  rw [hD]; ring

theorem X_pow_dvd_of_order (f : PS) (r : ℕ) (h : (r : ℕ∞) ≤ f.order) : (PowerSeries.X : PS) ^ r ∣ f :=
  PowerSeries.X_pow_dvd_iff.2 fun i hi => PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) h)

/-- **The local count.** At a point of a smooth curve, `F(x₁ + τ, y)` with a parametrization: `τ = X(v) − x₁ ≠ 0`,
and the multiplicity of `η` in `F(x₁, y)` is at most `ord τ`. -/
theorem local_mult_le (F : Biv p) (hFm : F.Monic) (hF : SmoothCp F) (x₁ η : ℂ_[p]) (Xs Ys : PS)
    (h : ParAt F x₁ η Xs Ys) :
    Xs - PowerSeries.C x₁ ≠ 0 ∧
      ((fib F x₁).rootMultiplicity η : ℕ∞) ≤ (Xs - PowerSeries.C x₁).order := by
  obtain ⟨hX, hY, hev, hvel⟩ := h
  set τ := Xs - PowerSeries.C x₁ with hτ
  have hτ0 : PowerSeries.constantCoeff τ = 0 := by simp [τ, hX]
  have hXs : Xs = PowerSeries.C x₁ + τ := by simp [τ]
  have h0 : evalPt F x₁ η = 0 := by
    have := constantCoeff_evalSer F Xs Ys; rw [hev, hX, hY, map_zero] at this; exact this.symm
  obtain ⟨c, hc⟩ := taylor_x F x₁ τ Ys
  rw [← hXs, hev] at hc
  -- `F(x₁, Y) = −τ·(F_x(x₁, Y) + c·τ)`
  set D := evalSer (derivX F) (PowerSeries.C x₁) Ys
  have hfib : evalSer F (PowerSeries.C x₁) Ys = -(τ * (D + c * τ)) := by linear_combination -hc
  have hfne : fib F x₁ ≠ 0 := (hFm.map _).ne_zero
  set r := (fib F x₁).rootMultiplicity η
  obtain ⟨q, hq, hqd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (fib F x₁) hfne η
  have hqη : q.eval η ≠ 0 := fun h' => hqd (Polynomial.dvd_iff_isRoot.2 h')
  have hfact : evalSer F (PowerSeries.C x₁) Ys = (Ys - PowerSeries.C η) ^ r * q.eval₂ PowerSeries.C Ys := by
    rw [evalSer_C_eq_fib, hq, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
  have hqY : PowerSeries.constantCoeff (q.eval₂ PowerSeries.C Ys) ≠ 0 := by
    have e1 : PowerSeries.constantCoeff (q.eval₂ PowerSeries.C Ys) =
        q.eval₂ (PowerSeries.constantCoeff.comp PowerSeries.C) (PowerSeries.constantCoeff Ys) :=
      Polynomial.hom_eval₂ _ _ _ _
    rw [e1, hY]
    convert hqη using 1
    rw [eval, show PowerSeries.constantCoeff.comp PowerSeries.C = RingHom.id ℂ_[p] from
      RingHom.ext fun a => by simp]
  -- `τ ≠ 0`: else `X'(0) = 0`, so `Y'(0) ≠ 0`, `Y ≠ η`, and `F(x₁, Y) ≠ 0`
  have hτne : τ ≠ 0 := by
    intro hτz
    have hX1 : PowerSeries.coeff 1 Xs = 0 := by
      have : Xs = PowerSeries.C x₁ := by rw [hXs, hτz, add_zero]
      rw [this]; simp [PowerSeries.coeff_C]
    have hY1 : PowerSeries.coeff 1 Ys ≠ 0 := hvel.resolve_left (fun h' => h' hX1)
    have hYne : Ys - PowerSeries.C η ≠ 0 := fun h' => hY1 (by
      have := congrArg (PowerSeries.coeff 1) h'; simpa [PowerSeries.coeff_C] using this)
    have hz : evalSer F (PowerSeries.C x₁) Ys = 0 := by rw [hfib, hτz]; simp
    rw [hfact] at hz
    exact mul_ne_zero (pow_ne_zero _ hYne) (fun h' => hqY (by rw [h', map_zero])) hz
  refine ⟨hτne, ?_⟩
  have hτ1 : (1 : ℕ∞) ≤ τ.order := Order.one_le_iff_ne_zero.mpr
    (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hτ0)
  by_cases hFx : evalPt (derivX F) x₁ η = 0
  · -- `F_y(P) ≠ 0`, so `η` is a simple root
    have hFy : evalPt (derivative F) x₁ η ≠ 0 := (hF x₁ η h0).resolve_left (fun h' => h' hFx)
    have hr : r ≤ 1 := by
      by_contra hr
      push_neg at hr
      have := ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hfne).1 hr).2
      apply hFy
      rw [evalPt_eq_fib, fib, derivative_map] at *
      exact this
    exact le_trans (by exact_mod_cast hr) hτ1
  · -- `ord F(x₁, Y) = ord τ`, and `(Y − η)ʳ` divides it
    have hDc : PowerSeries.constantCoeff (D + c * τ) ≠ 0 := by
      rw [map_add, map_mul, hτ0, mul_zero, add_zero, constantCoeff_evalSer]
      simpa [hY] using hFx
    have hord : (evalSer F (PowerSeries.C x₁) Ys).order = τ.order := by
      rw [hfib, PowerSeries.order_neg, PowerSeries.order_mul,
        (by by_contra h'; exact hDc (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 h') :
          (D + c * τ).order = 0), add_zero]
    rw [← hord]
    have hX : (PowerSeries.X : PS) ∣ Ys - PowerSeries.C η := by
      rw [PowerSeries.X_dvd_iff]; simp [hY]
    have hdvd : (PowerSeries.X : PS) ^ r ∣ evalSer F (PowerSeries.C x₁) Ys := by
      rw [hfact]; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hX r) _
    exact PowerSeries.X_pow_dvd_iff.1 hdvd |> fun h' => PowerSeries.nat_le_order _ _ h'

end Risch.AlgC.M4

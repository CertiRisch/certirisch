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

/-! ### Stage C: the conjugate branches over `x₁ + sᵉ` -/

/-- The data of a point's normalized parametrization: `τ = X(v) − x₁ = λ(v)ᵉ`, `μ = λ⁻¹`, `ζ` a primitive `e`-th root of
unity; `σ_k(s) = μ(ζᵏ s)` and `y_k(s) = Y(σ_k(s))`. -/
structure Branch (x₁ η : ℂ_[p]) (Xs Ys : PS) where
  e : ℕ
  he : 0 < e
  hord : (Xs - PowerSeries.C x₁).order = e
  μ : PS
  hμ0 : PowerSeries.constantCoeff μ = 0
  hμ1 : PowerSeries.coeff 1 μ ≠ 0
  hμ : ((Xs - PowerSeries.C x₁).subst μ : PS) = PowerSeries.X ^ e
  ζ : ℂ_[p]
  hζ : IsPrimitiveRoot ζ e

namespace Branch

variable {x₁ η : ℂ_[p]} {Xs Ys : PowerSeries ℂ_[p]} (B : Branch x₁ η Xs Ys)

/-- `σ_k(s) = μ(ζᵏ s)`. -/
noncomputable def σ (k : ℕ) : PS := PowerSeries.rescale (B.ζ ^ k) B.μ

/-- `y_k(s) = Y(σ_k(s))`. -/
noncomputable def y (k : ℕ) : PS := Ys.subst (B.σ k)

theorem σ0 (k : ℕ) : PowerSeries.constantCoeff (B.σ k) = 0 := by
  rw [σ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, B.hμ0]

theorem σ1 (k : ℕ) : PowerSeries.coeff 1 (B.σ k) ≠ 0 := by
  rw [σ, PowerSeries.coeff_rescale, pow_one]
  exact mul_ne_zero (pow_ne_zero _ (B.hζ.ne_zero B.he.ne')) B.hμ1

theorem hasSubst (k : ℕ) : PowerSeries.HasSubst (B.σ k) := PowerSeries.HasSubst.of_constantCoeff_zero' (B.σ0 k)

theorem τ_subst (k : ℕ) : ((Xs - PowerSeries.C x₁).subst (B.σ k) : PS) = PowerSeries.X ^ B.e := by
  rw [σ, ← rescale_subst _ _ _ B.hμ0, B.hμ, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, ← pow_mul,
    mul_comm k, pow_mul, B.hζ.pow_eq_one, one_pow, map_one, one_mul]

theorem X_subst (k : ℕ) : (Xs.subst (B.σ k) : PS) = PowerSeries.C x₁ + PowerSeries.X ^ B.e := by
  have h' : (Xs.subst (B.σ k) : PS) - PowerSeries.C x₁ = PowerSeries.X ^ B.e := by
    rw [← B.τ_subst k, PowerSeries.subst_sub (B.hasSubst k), PowerSeries.subst_C]; rfl
  rw [← h']; ring

theorem y0 (hY : PowerSeries.constantCoeff Ys = η) (k : ℕ) : PowerSeries.constantCoeff (B.y k) = η := by
  have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (B.σ0 k) Ys
  show PowerSeries.constantCoeff (Ys.subst (B.σ k) : PS) = η
  exact this.trans (by simpa using hY)

theorem rescale_y (k : ℕ) : PowerSeries.rescale B.ζ (B.y k) = B.y (k + 1) := by
  rw [y, rescale_subst _ _ _ (B.σ0 k), σ, PowerSeries.rescale_rescale, y, σ, pow_succ]

theorem y_add_e (k : ℕ) : B.y (k + B.e) = B.y k := by
  rw [y, y, σ, σ, pow_add, B.hζ.pow_eq_one, mul_one]

/-- Composition with a series `Z` with `Z(0) = z`, `Z′(0) ≠ 0` is injective. -/
theorem subst_injective_of (Z : PS) (z : ℂ_[p]) (hz : PowerSeries.constantCoeff Z = z)
    (hZ1 : PowerSeries.coeff 1 Z ≠ 0) (a b : PS) (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) (h : (Z.subst a : PS) = Z.subst b) : a = b := by
  have hW0 : PowerSeries.constantCoeff (Z - PowerSeries.C z) = 0 := by
    rw [map_sub, hz, PowerSeries.constantCoeff_C, sub_self]
  have hW1 : IsUnit (PowerSeries.coeff 1 (Z - PowerSeries.C z)) := by
    rw [isUnit_iff_ne_zero, map_sub, PowerSeries.coeff_C, if_neg one_ne_zero, sub_zero]; exact hZ1
  have hν := PowerSeries.subst_substInvOfIsUnit_left _ hW0 hW1
  have hWs := PowerSeries.HasSubst.of_constantCoeff_zero' hW0
  have hsa := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hsb := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  have hWa : ((Z - PowerSeries.C z).subst a : PS) = (Z - PowerSeries.C z).subst b := by
    rw [PowerSeries.subst_sub hsa, PowerSeries.subst_sub hsb, h, PowerSeries.subst_C, PowerSeries.subst_C]
  have ea := PowerSeries.subst_comp_subst_apply hWs hsa ((Z - PowerSeries.C z).substInvOfIsUnit hW1)
  have eb := PowerSeries.subst_comp_subst_apply hWs hsb ((Z - PowerSeries.C z).substInvOfIsUnit hW1)
  rw [hν, PowerSeries.subst_X hsa] at ea
  rw [hν, PowerSeries.subst_X hsb] at eb
  rw [ea, eb, hWa]

/-- **The conjugate branches are distinct.** -/
theorem y_injective (hY : PowerSeries.constantCoeff Ys = η) (hX : PowerSeries.constantCoeff Xs = x₁)
    (hvel : PowerSeries.coeff 1 Xs ≠ 0 ∨ PowerSeries.coeff 1 Ys ≠ 0) {k l : ℕ} (hk : k < B.e) (hl : l < B.e)
    (h : B.y k = B.y l) : k = l := by
  have hσ : B.σ k = B.σ l := by
    rcases hvel with hv | hv
    · exact subst_injective_of Xs x₁ hX hv _ _ (B.σ0 k) (B.σ0 l) (by rw [B.X_subst, B.X_subst])
    · exact subst_injective_of Ys η hY hv _ _ (B.σ0 k) (B.σ0 l) h
  have h1 := congrArg (PowerSeries.coeff 1) hσ
  simp only [σ, PowerSeries.coeff_rescale, pow_one] at h1
  have := mul_right_cancel₀ B.hμ1 h1
  exact B.hζ.pow_inj hk hl this

end Branch

/-- A normalized parametrization exists at every point where `τ = X(v) − x₁` is nonzero with `τ(0) = 0`. -/
theorem exists_branch (x₁ η : ℂ_[p]) (Xs Ys : PS) (hX : PowerSeries.constantCoeff Xs = x₁)
    (hτ : Xs - PowerSeries.C x₁ ≠ 0) : Nonempty (Branch x₁ η Xs Ys) := by
  set τ := Xs - PowerSeries.C x₁
  have hτ0 : PowerSeries.constantCoeff τ = 0 := by simp [τ, hX]
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 (PowerSeries.order_eq_top.not.2 hτ)
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · exfalso
      have : τ.order = 0 := by rw [← he, h0]; rfl
      exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.2 hτ0 this
    · exact h0
  obtain ⟨lam, hlam, hl0, hl1⟩ := exists_lambda τ e hepos he.symm
  have hu : IsUnit (PowerSeries.coeff 1 lam) := isUnit_iff_ne_zero.2 hl1
  haveI : NeZero (e : ℂ_[p]) := ⟨by exact_mod_cast hepos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] e
  refine ⟨⟨e, hepos, he.symm, lam.substInvOfIsUnit hu, PowerSeries.constantCoeff_substInvOfIsUnit lam hu, ?_, ?_,
    ζ, hζ⟩⟩
  · rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact Units.ne_zero _
  · show (τ.subst (lam.substInvOfIsUnit hu) : PS) = PowerSeries.X ^ e
    rw [← hlam, PowerSeries.subst_pow (PowerSeries.HasSubst.substInvOfIsUnit lam hu),
      PowerSeries.subst_substInvOfIsUnit_right lam hl0 hu]

/-! ### Stage D: the local factor -/

/-- `u ↦ sᵉ`, as a ring homomorphism `ℂ_p⟦u⟧ → ℂ_p⟦s⟧`. -/
noncomputable def psi (e : ℕ) (he : e ≠ 0) : PS →+* PS :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow he : PowerSeries.HasSubst (PowerSeries.X ^ e : PS))).toRingHom

theorem psi_apply (e : ℕ) (he : e ≠ 0) (f : PS) : psi e he f = (f.subst (PowerSeries.X ^ e : PS) : PS) := by
  simp [psi, PowerSeries.coe_substAlgHom]

theorem psi_injective (e : ℕ) (he : e ≠ 0) : Function.Injective (psi e he (p := p)) := by
  intro f g h; rw [psi_apply, psi_apply] at h; exact subst_X_pow_injective e he h

theorem constantCoeff_psi (e : ℕ) (he : e ≠ 0) (f : PS) :
    PowerSeries.constantCoeff (psi e he f) = PowerSeries.constantCoeff f := by
  rw [psi_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, subst_X_pow_coeff e he, if_pos (dvd_zero e),
    Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem descend_zero (e : ℕ) : descend e (0 : PS) = 0 := by ext n; simp [descend]

namespace Branch

variable {x₁ η : ℂ_[p]} {Xs Ys : PowerSeries ℂ_[p]} (B : Branch x₁ η Xs Ys)

/-- `Q(s, y) = Π_{k < e} (y − y_k(s))`. -/
noncomputable def Q : PS[X] := ∏ k ∈ Finset.range B.e, (X - C (B.y k))

theorem Q_monic : B.Q.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _

theorem Q_natDegree : B.Q.natDegree = B.e := by
  rw [Q, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
  simp

theorem Q_rescale : B.Q.map (PowerSeries.rescale B.ζ) = B.Q := by
  set f : ℕ → PS[X] := fun k => X - C (B.y k)
  have hshift : ∏ k ∈ Finset.range B.e, f (k + 1) = ∏ k ∈ Finset.range B.e, f k := by
    have h1 := Finset.prod_range_succ' f B.e
    have h2 := Finset.prod_range_succ f B.e
    have hfe : f B.e = f 0 := by simp only [f]; rw [show B.e = 0 + B.e from (zero_add _).symm, B.y_add_e]
    rw [h2, hfe] at h1
    exact (mul_right_cancel₀ (X_sub_C_ne_zero (B.y 0)) h1).symm
  rw [Q, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, B.rescale_y]
  exact hshift

theorem Q_coeff_zero (i n : ℕ) (hn : ¬ B.e ∣ n) : PowerSeries.coeff n (B.Q.coeff i) = 0 := by
  refine coeff_eq_zero_of_rescale B.e B.ζ B.hζ _ ?_ n hn
  have := congrArg (fun q : PS[X] => q.coeff i) B.Q_rescale
  simpa [coeff_map] using this

/-- The local factor over `ℂ_p⟦u⟧`: `Q` with `sᵉ` read as `u`. -/
noncomputable def S : PS[X] := ∑ i ∈ B.Q.support, monomial i (descend B.e (B.Q.coeff i))

theorem S_coeff (i : ℕ) : B.S.coeff i = descend B.e (B.Q.coeff i) := by
  classical
  simp only [S, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, descend_zero]

theorem S_map : B.S.map (psi B.e B.he.ne') = B.Q := by
  ext1 i
  rw [coeff_map, S_coeff, psi_apply]
  exact subst_descend B.e B.he.ne' _ (B.Q_coeff_zero i)

theorem S_natDegree : B.S.natDegree = B.e := by
  rw [← natDegree_map_eq_of_injective (psi_injective B.e B.he.ne'), S_map, Q_natDegree]

theorem S_monic : B.S.Monic := by
  have h := congrArg leadingCoeff B.S_map
  rw [leadingCoeff_map_of_injective (psi_injective B.e B.he.ne'), B.Q_monic.leadingCoeff,
    ← map_one (psi B.e B.he.ne')] at h
  exact psi_injective B.e B.he.ne' h

theorem S_reduce (hY : PowerSeries.constantCoeff Ys = η) :
    B.S.map PowerSeries.constantCoeff = (X - C η) ^ B.e := by
  have hcc : (PowerSeries.constantCoeff : PS →+* ℂ_[p]) =
      PowerSeries.constantCoeff.comp (psi B.e B.he.ne') :=
    RingHom.ext fun f => (constantCoeff_psi B.e B.he.ne' f).symm
  rw [hcc, ← Polynomial.map_map, S_map, Q, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, B.y0 hY, Finset.prod_const, Finset.card_range]

end Branch

end Risch.AlgC.M4

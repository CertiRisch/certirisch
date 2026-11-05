import Risch.P11b.Spec.ExpExec

/-!
# P11b: the exp front end at the executable level

`expND_fwd` (ParamRdeNormalDenominator, p.219): for a solution `y` in the model, `q = y·h` has
denominator `tᵉ` and solves `a·Dq + b·q = Σ cᵢ·Gᵢ` with `expND`'s `a`, `b = bnum/tᵏ`, `Gᵢ`.
-/

namespace Risch.P11b

open Polynomial WithZero Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k] (φ : Lvl n →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- What `expND` computes, unfolded. -/
theorem expND_eq_some {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m)
    (hF : expND T' b0 f g = some F) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    let fr := (ofL f).1
    let gr : Fin m → RatFn (Lvl n) := fun i => (ofL (g i)).1
    let e := lcmL fun i => (gr i).den
    let en := CPolynomial.divR e (CPolynomial.X ^ ordX e)
    let p := CPolynomial.gcdU F.dn en
    F.kf = ordX fr.den ∧ F.dn = CPolynomial.divR fr.den (CPolynomial.X ^ F.kf) ∧
      F.h = monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
        (CPolynomial.gcdU p (CPolynomial.derivative p))) ∧ F.h ≠ 0 ∧ F.a = F.dn * F.h ∧
      F.bnum = F.h * fr.num - CPolynomial.X ^ F.kf * F.dn *
        Poly.polyDM (CPolynomial.C (T'.D b0) * CPolynomial.X) F.h ∧
      ∀ i, F.G i = ⟨F.dn * F.h ^ 2 * (gr i).num, (gr i).den, (gr i).den_ne_zero⟩ := by
  unfold expND at hF
  dsimp only at hF
  split_ifs at hF with hh
  cases hF
  exact ⟨rfl, rfl, rfl, hh, rfl, rfl, fun _ => rfl⟩

/-- `pm` of the executable `h`: a unit multiple of `hNDn D E`. -/
theorem pm_hExec (dn en : Poly (Lvl n)) (hdn : dn ≠ 0) (hen : en ≠ 0) :
    let p := CPolynomial.gcdU dn en
    let hx := CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
      (CPolynomial.gcdU p (CPolynomial.derivative p))
    hx ≠ 0 ∧ pm φ hx = hNDn (pm φ dn) (pm φ en) := by
  intro p hx
  have hpm : pm φ hx = hNDn (pm φ dn) (pm φ en) := by
    simp only [hx, p, hNDn, pm_divR, pm_gcdU, pm_derivative]
  refine ⟨fun h0 => ?_, hpm⟩
  have := hNDn_ne_zero ((pm_eq_zero_iff φ dn).not.mpr hdn) ((pm_eq_zero_iff φ en).not.mpr hen)
  rw [← hpm, h0, pm_zero] at this
  exact this rfl

/-- A fraction with poles only at `t` has denominator `tᵉ`. -/
theorem denom_eq_X_pow_of_val {x : RatFunc k}
    (h : ∀ (π : k[X]) (hπ : Irreducible π), ¬ π ∣ X → valuationAt hπ x ≤ 1) :
    ∃ e : ℕ, x.denom = X ^ e := by
  obtain ⟨Q, j, hx⟩ := exists_eq_div_X_pow_of_valuation_le_one h
  have hd : x.denom ∣ X ^ j := by
    rw [hx, ← map_pow]; exact RatFunc.denom_div_dvd Q (X ^ j)
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X j).mp hd
  exact ⟨i, eq_of_monic_of_associated (RatFunc.monic_denom _) (monic_X_pow i) hi⟩

/-- **ParamRdeNormalDenominator at an exp level, executable data, in the model.** -/
theorem expND_fwd (hD : letI : Differential (Lvl n) := ⟨T'.D⟩; ∀ x, φ x′ = (φ x)′)
    (hnc : ModelNoNewConstants (C (φ (T'.D b0)) * X)) {m : ℕ} (f : Lvl (n + 1))
    (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    (hwn : IsWeaklyNormalized (C (φ (T'.D b0)) * X) (psiF φ (ofL f)))
    (c : Fin m → k) (y : RatFunc k)
    (hy : (Δ (C (φ (T'.D b0)) * X)) y + psiF φ (ofL f) * y =
      ∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (ofL (g i))) :
    (∃ e : ℕ, (y * φk (pm φ F.h)).denom = X ^ e) ∧
      φk (pm φ F.a) * (Δ (C (φ (T'.D b0)) * X)) (y * φk (pm φ F.h)) +
        (φk (pm φ F.bnum) / φk (X ^ F.kf)) * (y * φk (pm φ F.h)) =
        ∑ i, algebraMap k (RatFunc k) (c i) * rm φ (F.G i) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨hkf, hdn, hhF, hh0, haF, hbF, hGF⟩ := expND_eq_some T' b0 f g F hF
  set fr := (ofL f).1
  set gr : Fin m → RatFn (Lvl n) := fun i => (ofL (g i)).1
  set e := lcmL fun i => (gr i).den
  set en := CPolynomial.divR e (CPolynomial.X ^ ordX e)
  have he0 : e ≠ 0 := lcmL_ne_zero gr
  obtain ⟨hesplit, hXE⟩ := pm_split_X φ e he0
  have hfden0 : fr.den ≠ 0 := fr.den_ne_zero
  obtain ⟨hfsplit, hXD⟩ := pm_split_X φ fr.den hfden0
  rw [← hkf, ← hdn] at hfsplit hXD
  have hD0 : pm φ F.dn ≠ 0 := fun h0 => hXD (h0 ▸ dvd_zero X)
  have hE0 : pm φ en ≠ 0 := fun h0 => hXE (h0 ▸ dvd_zero X)
  have hdn0 : F.dn ≠ 0 := (pm_eq_zero_iff φ _).not.mp hD0
  have hen0 : en ≠ 0 := (pm_eq_zero_iff φ _).not.mp hE0
  obtain ⟨hx0, hpmx⟩ := pm_hExec φ F.dn en hdn0 hen0
  have hpmh : pm φ F.h = hNDn (pm φ F.dn) (pm φ en) *
      C (φ (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
        (CPolynomial.gcdU (CPolynomial.gcdU F.dn en)
          (CPolynomial.derivative (CPolynomial.gcdU F.dn en)))).leadingCoeff)⁻¹ := by
    rw [hhF, pm_monicP φ _ hx0, hpmx]
  have hlc0 : (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
      (CPolynomial.gcdU (CPolynomial.gcdU F.dn en)
        (CPolynomial.derivative (CPolynomial.gcdU F.dn en)))).leadingCoeff ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr ((pm_eq_zero_iff φ _).not.mpr hx0)
    rw [leadingCoeff_pm] at this
    exact fun h => this (by rw [h, map_zero])
  have hvh : ∀ (π : k[X]) (hπ : Irreducible π), ¬ π ∣ X → ∀ d e' : ℤ,
      valuationAt hπ (φk (pm φ F.dn)) = exp (-d) → valuationAt hπ (φk (pm φ en)) = exp (-e') →
      valuationAt hπ (φk (pm φ F.h)) = exp (-(max (e' - 1) 0 - max (min d e' - 1) 0)) := by
    intro π hπ _ d e' hd he'
    rw [hpmh, val_mul_C hπ (inv_ne_zero ((map_ne_zero φ).mpr hlc0))]
    exact (val_hNDn hD0 hE0 hπ hd he').1
  -- the model `f` and `gᵢ`
  have hfr := rm_num_denom_of_isReduced φ fr (ofL f).2
  have hfd : (psiF φ (ofL f)).denom = X ^ F.kf * pm φ F.dn := by
    rw [psiF_apply, hfr.2, hfsplit]
  have hgE : ∀ (π : k[X]) (hπ : Irreducible π), ¬ π ∣ X → ∀ i,
      valuationAt hπ (psiF φ (ofL (g i))) * valuationAt hπ (φk (pm φ en)) ≤ 1 := by
    intro π hπ hπX i
    have hXπ : valuationAt hπ (φk X) = 1 := (valuation_algebraMap_eq_one_iff hπ _).mpr hπX
    have hgi := rm_num_denom_of_isReduced φ (gr i) (ofL (g i)).2
    have hdvd : pm φ (gr i).den ∣ pm φ e := by
      obtain ⟨u, hu⟩ := den_dvd_lcmL gr i
      exact ⟨u.map φ, by
        show (CPolynomial.toPoly e).map φ = (CPolynomial.toPoly (gr i).den).map φ * u.map φ
        rw [hu, Polynomial.map_mul]⟩
    have hden0 : pm φ (gr i).den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr (gr i).den_ne_zero
    have hve : valuationAt hπ (φk (pm φ en)) ≤ valuationAt hπ (φk (pm φ (gr i).den)) := by
      obtain ⟨u, hu⟩ := hdvd
      have : valuationAt hπ (φk (pm φ e)) = valuationAt hπ (φk (pm φ en)) := by
        rw [hesplit, map_mul, map_mul, map_pow, map_pow, hXπ, one_pow, one_mul]
      rw [← this, hu, map_mul, map_mul]
      exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hπ _)
    have hvd0 : valuationAt hπ (φk (pm φ (gr i).den)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (RatFunc.algebraMap_ne_zero hden0)
    show valuationAt hπ (rm φ (gr i)) * _ ≤ 1
    rw [rm_eq, map_div₀]
    rw [div_eq_mul_inv]
    calc valuationAt hπ (φk (pm φ (gr i).num)) * (valuationAt hπ (φk (pm φ (gr i).den)))⁻¹ *
          valuationAt hπ (φk (pm φ en))
        ≤ 1 * (valuationAt hπ (φk (pm φ (gr i).den)))⁻¹ *
          valuationAt hπ (φk (pm φ (gr i).den)) :=
          mul_le_mul' (mul_le_mul' (valuation_algebraMap_le_one hπ _) le_rfl) hve
      _ = 1 := by rw [one_mul, inv_mul_cancel₀ hvd0]
  -- the local lemma gives the special denominator
  have hloc := nd_exp_param (φ (T'.D b0)) hnc _ hwn _ c y hy (pm φ F.dn) (pm φ en) F.kf hfd hE0
    hgE (pm φ F.h) hvh
  refine ⟨denom_eq_X_pow_of_val fun π hπ hπX => hloc π hπ hπX, ?_⟩
  -- the equation for `q = y·h`
  have hh0' : pm φ F.h ≠ 0 := (pm_eq_zero_iff φ _).not.mpr hh0
  have hND := (normalDenom_eq_iff (C (φ (T'.D b0)) * X) (psiF φ (ofL f))
    (∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (ofL (g i))) y hD0 hh0').mp hy
  have hpmη : pm φ (CPolynomial.C (T'.D b0) * CPolynomial.X) = C (φ (T'.D b0)) * X := by
    rw [pm_mul, pm_C, pm_X]
  have hXk : φk (X ^ F.kf) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hDk : φk (pm φ F.dn) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have hb : φk (pm φ F.dn * pm φ F.h) * psiF φ (ofL f) -
      φk (pm φ F.dn * Differential.implicitDeriv (C (φ (T'.D b0)) * X) (pm φ F.h)) =
      φk (pm φ F.bnum) / φk (X ^ F.kf) := by
    rw [hbF, pm_sub, pm_mul, pm_mul, pm_mul, pm_pow, pm_X, pm_polyDM φ hD, hpmη, psiF_apply,
      rm_eq, hfsplit]
    have hXk' : φk X ^ F.kf ≠ 0 := pow_ne_zero _ (RatFunc.algebraMap_ne_zero X_ne_zero)
    simp only [map_mul, map_sub, map_pow]
    rw [eq_div_iff hXk']
    field_simp
    ring
  rw [hb] at hND
  rw [haF, pm_mul]
  rw [hND, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hGF i, rm_eq, psiF_apply, rm_eq]
  simp only [pm_mul, pm_pow, map_mul, map_pow]
  ring

end Risch.P11b

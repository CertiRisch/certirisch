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

section Small

variable {K : Type} [Field K] [DecidableEq K] [Differential K]
  {k : Type*} [Field k] [DecidableEq k] (φ : K →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "νt" => valuationAt (irreducible_X : Irreducible (X : k[X]))

/-- The order at `t` of an executable polynomial is `ordX`. -/
theorem val_X_pm {A : Poly K} (hA : A ≠ 0) : νt (φk (pm φ A)) = exp (-(ordX A : ℤ)) := by
  obtain ⟨hs, hX⟩ := pm_split_X φ A hA
  rw [hs, map_mul, map_mul, map_pow, map_pow, valuation_algebraMap_self,
    (valuation_algebraMap_eq_one_iff _ _).mpr hX, mul_one, ← exp_nsmul]
  congr 1; simp

/-- `ordT (A/B) = ordX A − ordX B`. -/
theorem ordT_pm_div {A B : Poly K} (hA : A ≠ 0) (hB : B ≠ 0) :
    ordT (φk (pm φ A) / φk (pm φ B)) = (ordX A : ℤ) - ordX B := by
  have hA' : pm φ A ≠ 0 := (pm_eq_zero_iff φ A).not.mpr hA
  have hB' : pm φ B ≠ 0 := (pm_eq_zero_iff φ B).not.mpr hB
  have hx : φk (pm φ A) / φk (pm φ B) ≠ 0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero hA') (RatFunc.algebraMap_ne_zero hB')
  have h := val_X_eq_ordT hx
  rw [map_div₀, val_X_pm φ hA, val_X_pm φ hB, ← exp_sub] at h
  have := exp_injective h
  omega

/-- `t ∤ A` iff `ordX A = 0` (for `A ≠ 0`). -/
theorem not_X_dvd_pm_iff {A : Poly K} (hA : A ≠ 0) : ¬ X ∣ pm φ A ↔ ordX A = 0 := by
  have hA' : pm φ A ≠ 0 := (pm_eq_zero_iff φ A).not.mpr hA
  rw [← valuation_algebraMap_eq_one_iff irreducible_X, val_X_pm φ hA, ← exp_zero,
    exp_injective.eq_iff]
  omega

end Small

/-- `sdStage`'s bound is at most `n₀ ≤ 0`. -/
theorem sdStage_le (orc : ElemOracleFam) {m : ℕ} (F : ExpND n m) {nS : ℤ}
    {qs : List (PLDQ (T'.snoc (.exp b0)))} (h : sdStage orc T' b0 F = some (nS, qs)) :
    nS ≤ F.n0 ∧ F.n0 ≤ 0 := by
  have hn0 : F.n0 ≤ 0 := by
    unfold ExpND.n0; dsimp only; split <;> omega
  refine ⟨?_, hn0⟩
  unfold sdStage at h
  split at h
  · split at h
    · split_ifs at h; cases h; omega
    · cases h; omega
    · cases h; omega
  · cases h; omega

/-- `bdStage`'s bound is at least `n_D0`. -/
theorem bdStage_ge (orc : ElemOracleFam) {m : ℕ} (E : ExpBD n m) {nD : ℤ}
    {qs : List (PLDQ (T'.snoc (.exp b0)))} (h : bdStage orc T' b0 E = some (nD, qs)) :
    E.nD0 ≤ nD := by
  unfold bdStage at h
  split at h
  · split at h
    · split_ifs at h; cases h; omega
    · cases h; omega
    · cases h; omega
  · cases h; omega

/-- Facts about `expND`'s output in the model: `t ∤ dₙ`, `t ∤ h`, both nonzero. -/
theorem expND_facts {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m)
    (hF : expND T' b0 f g = some F) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    pm φ F.dn ≠ 0 ∧ ¬ X ∣ pm φ F.dn ∧ pm φ F.h ≠ 0 ∧ ¬ X ∣ pm φ F.h ∧
      pm φ (ofL f).1.den = X ^ F.kf * pm φ F.dn := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨hkf, hdn, hhF, hh0, -, -, -⟩ := expND_eq_some T' b0 f g F hF
  set fr := (ofL f).1
  set gr : Fin m → RatFn (Lvl n) := fun i => (ofL (g i)).1
  set e := lcmL fun i => (gr i).den
  set en := CPolynomial.divR e (CPolynomial.X ^ ordX e)
  have he0 : e ≠ 0 := lcmL_ne_zero gr
  obtain ⟨-, hXE⟩ := pm_split_X φ e he0
  obtain ⟨hfsplit, hXD⟩ := pm_split_X φ fr.den fr.den_ne_zero
  rw [← hkf, ← hdn] at hfsplit hXD
  have hD0 : pm φ F.dn ≠ 0 := fun h0 => hXD (h0 ▸ dvd_zero X)
  have hE0 : pm φ en ≠ 0 := fun h0 => hXE (h0 ▸ dvd_zero X)
  have hdn0 : F.dn ≠ 0 := (pm_eq_zero_iff φ _).not.mp hD0
  have hen0 : en ≠ 0 := (pm_eq_zero_iff φ _).not.mp hE0
  obtain ⟨hx0, hpmx⟩ := pm_hExec φ F.dn en hdn0 hen0
  have hh0' : pm φ F.h ≠ 0 := (pm_eq_zero_iff φ _).not.mpr hh0
  refine ⟨hD0, hXD, hh0', ?_, hfsplit⟩
  have hlc0 : (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
      (CPolynomial.gcdU (CPolynomial.gcdU F.dn en)
        (CPolynomial.derivative (CPolynomial.gcdU F.dn en)))).leadingCoeff ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr ((pm_eq_zero_iff φ _).not.mpr hx0)
    rw [leadingCoeff_pm] at this
    exact fun h => this (by rw [h, map_zero])
  rw [← valuation_algebraMap_eq_one_iff irreducible_X, hhF, pm_monicP φ _ hx0, hpmx,
    val_mul_C irreducible_X (inv_ne_zero ((map_ne_zero φ).mpr hlc0))]
  have hd : valuationAt irreducible_X (φk (pm φ F.dn)) = exp (-0) := by
    rw [neg_zero, exp_zero]; exact (valuation_algebraMap_eq_one_iff _ _).mpr hXD
  have he : valuationAt irreducible_X (φk (pm φ en)) = exp (-0) := by
    rw [neg_zero, exp_zero]; exact (valuation_algebraMap_eq_one_iff _ _).mpr hXE
  rw [(val_hNDn hD0 hE0 irreducible_X hd he).1]
  simp

/-- A fraction `P/tʲ` has denominator `tⁱ`. -/
theorem denom_X_pow_of_div {x : RatFunc k} {P : k[X]} {j : ℕ} (hx : x = φk P / φk (X ^ j)) :
    ∃ i : ℕ, x.denom = X ^ i := by
  have hd : x.denom ∣ X ^ j := by rw [hx]; exact RatFunc.denom_div_dvd P (X ^ j)
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X j).mp hd
  exact ⟨i, eq_of_monic_of_associated (RatFunc.monic_denom _) (monic_X_pow i) hi⟩

/-- **The special denominator of the exp front end** (p.221): `n_s ≤ −e` for the pole order `e`
of `q = y·h` at `t`. -/
theorem expSD_fwd (hD : letI : Differential (Lvl n) := ⟨T'.D⟩; ∀ x, φ x′ = (φ x)′)
    (hη : ¬ IsLogDerivRadical (φ (T'.D b0))) (orc : ElemOracleFam) {m : ℕ}
    (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    {nS : ℤ} {qs₁ : List (PLDQ (T'.snoc (.exp b0)))} (hsd : sdStage orc T' b0 F = some (nS, qs₁))
    (hSDm : ∀ α, F.alphaSD = some α → ∀ (mm : ℤ) (z : k), z ≠ 0 →
      φ α = (mm : k) * φ (T'.D b0) + z′ / z → nS ≤ mm)
    (c : Fin m → k) (q : RatFunc k) {e : ℕ} (hqe : q.denom = X ^ e)
    (hqeq : φk (pm φ F.a) * (Δ (C (φ (T'.D b0)) * X)) q +
        (φk (pm φ F.bnum) / φk (X ^ F.kf)) * q =
        ∑ i, algebraMap k (RatFunc k) (c i) * rm φ (F.G i)) :
    nS ≤ -(e : ℤ) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨-, -, -, -, haF, -, hGF⟩ := expND_eq_some T' b0 f g F hF
  obtain ⟨hD0, hXD, hh0, hXh, -⟩ := expND_facts T' b0 φ f g F hF
  obtain ⟨hnS, hn0⟩ := sdStage_le T' b0 orc F hsd
  set b : RatFunc k := φk (pm φ F.bnum) / φk (X ^ F.kf)
  obtain ⟨β, hβ⟩ := denom_X_pow_of_div (k := k) (x := b) rfl
  have ha0 : (pm φ F.a).eval 0 ≠ 0 := by
    rw [haF, pm_mul, eval_mul]
    exact mul_ne_zero (fun h => hXD (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])))
      (fun h => hXh (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])))
  -- the right side has denominator `tᵞ`
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ, (∑ i, algebraMap k (RatFunc k) (c i) * rm φ (F.G i)).denom = X ^ γ := by
    rw [← hqeq]
    have hq : q = φk q.num / φk (X ^ e) := by rw [← hqe, RatFunc.num_div_denom]
    rw [hq, map_pow, monomialDerivation_div_X_pow]
    refine denom_X_pow_of_div (P := pm φ F.a * (Differential.implicitDeriv (C (φ (T'.D b0)) * X)
      q.num - C (φ (T'.D b0) * e) * q.num) * X ^ F.kf + pm φ F.bnum * q.num)
      (j := e + F.kf) ?_
    have hX : φk X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
    simp only [b, map_mul, map_add, map_pow, map_sub, pow_add]
    field_simp
  -- `ordT b` is `F.nb`
  have hXk : φk (X ^ F.kf) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hordb : ordT b = F.nb.getD 0 := by
    unfold ExpND.nb ordNum
    by_cases hb0 : F.bnum = 0
    · simp only [hb0, ↓reduceIte, Option.getD_none, b, pm_zero, map_zero, zero_div]
      simp [ordT]
    · simp only [hb0, ↓reduceIte, Option.getD_some]
      have hbx : b ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero
        ((pm_eq_zero_iff φ _).not.mpr hb0)) hXk
      have h := val_X_eq_ordT hbx
      rw [map_div₀, val_X_pm φ hb0, map_pow, map_pow, valuation_algebraMap_self, ← exp_nsmul,
        ← exp_sub] at h
      have := exp_injective h
      simp at this
      omega
  refine sd_exp_param (φ (T'.D b0)) hη (pm φ F.a) ha0 b hβ c (fun i => rm φ (F.G i)) hγ q hqe
    hqeq F.n0 nS hn0 hnS ?_ ?_
  · -- every nonzero `Gᵢ` has `ordT Gᵢ ≥ n₀ + min(0, ordT b)`
    intro i hi
    rw [hordb]
    have hnum : (F.G i).num ≠ 0 := fun h0 => hi (by rw [rm_eq, h0, pm_zero, map_zero, zero_div])
    rw [rm_eq, ordT_pm_div φ hnum (F.G i).den_ne_zero]
    have hmem : ((ordX (F.G i).num : ℤ) - ordX (F.G i).den) ∈
        (List.finRange m).filterMap fun i => ordNum (F.G i).num (ordX (F.G i).den) := by
      refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      simp [ordNum, hnum]
    unfold ExpND.n0
    dsimp only
    split
    · rename_i hnone
      rw [List.min?_eq_none_iff] at hnone
      rw [hnone] at hmem; simp at hmem
    · rename_i nc hnc
      have := (List.min?_eq_some_iff.mp hnc).2 _ hmem
      omega
  · -- the question
    intro hb0 hbt mm z hz hal
    have hbnum : F.bnum ≠ 0 := fun h0 => hb0 (by simp [b, h0])
    have hnb : F.nb = some 0 := by
      have := hordb; rw [hbt] at this
      unfold ExpND.nb ordNum at this ⊢
      simp only [hbnum, ↓reduceIte, Option.getD_some] at this ⊢
      rw [← this]
    have hal' : F.alphaSD = some (-(F.bnum.coeff F.kf / F.a.coeff 0)) := by
      unfold ExpND.alphaSD; rw [if_pos hnb]
    refine hSDm _ hal' mm z hz ?_
    rw [← hal]
    have hok : (ordX F.bnum : ℤ) - F.kf = 0 := by
      unfold ExpND.nb ordNum at hnb; simp only [hbnum, ↓reduceIte, Option.some.injEq] at hnb
      exact hnb
    obtain ⟨hsplit, hXQ⟩ := pm_split_X φ F.bnum hbnum
    have hkf : ordX F.bnum = F.kf := by omega
    rw [hkf] at hsplit hXQ
    set Q := pm φ (CPolynomial.divR F.bnum (CPolynomial.X ^ F.kf))
    have hbQ : b = φk Q := by
      simp only [b]; rw [hsplit, map_mul, mul_div_cancel_left₀ _ hXk]
    have hcoef : Q.coeff 0 = φ (F.bnum.coeff F.kf) := by
      rw [← coeff_pm, hsplit, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    unfold alphaSD
    rw [hbQ, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, eval_one, div_one,
      ← coeff_zero_eq_eval_zero, hcoef, ← coeff_zero_eq_eval_zero, coeff_pm, map_neg, map_div₀]
    ring

/-- `expBD`'s fields, unfolded. -/
theorem expBD_fields {m : ℕ} (F : ExpND n m) (nS : ℤ) :
    let N : ℕ := (max 0 (-(F.nb.getD 0))).toNat
    let E := expBD T' b0 F nS
    let d := lcmL fun i => (E.Gs i).den
    let qp : Fin m → Poly (Lvl n) := fun i =>
      CPolynomial.divR ((E.Gs i).num * CPolynomial.divR d (E.Gs i).den) d
    E.A = F.a * CPolynomial.X ^ N ∧
      E.B = mulXz F.bnum ((N : ℤ) - F.kf) +
        CPolynomial.C ((nS : Lvl n) * T'.D b0) * F.a * CPolynomial.X ^ N ∧
      (∀ i, E.Gs i = ⟨(F.G i).num * CPolynomial.X ^ ((N : ℤ) - nS).toNat, (F.G i).den,
        (F.G i).den_ne_zero⟩) ∧
      E.H = F.h * CPolynomial.X ^ (-nS).toNat ∧
      E.nD0 = max 0 ((maxDeg qp : ℤ) - max (degZ E.B) (E.A.natDegree : ℤ)) :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- `mulXz p e`, mapped: `p·tᵉ` exactly, when `t^{−e} ∣ p` for `e < 0`. -/
theorem pm_mulXz [Differential (Lvl n)] {p : Poly (Lvl n)} {e : ℤ} (he : e < 0 → p ≠ 0 → (-e).toNat ≤ ordX p) :
    φk (pm φ (mulXz p e)) * φk (X ^ (-e).toNat) = φk (pm φ p) * φk (X ^ e.toNat) := by
  unfold mulXz
  split_ifs with h0
  · rw [pm_mul, pm_pow, pm_X, show (-e).toNat = 0 by omega, pow_zero, map_one, mul_one, map_mul]
  · rw [show e.toNat = 0 by omega, pow_zero, map_one, mul_one]
    by_cases hp : p = 0
    · subst hp; simp only [pm_divR, pm_zero, EuclideanDomain.zero_div, map_zero, zero_mul]
    obtain ⟨hs, -⟩ := pm_split_X φ p hp
    have hk := he (by omega) hp
    rw [pm_divR, pm_pow, pm_X, ← map_mul]
    congr 1
    obtain ⟨u, hu⟩ : X ^ (-e).toNat ∣ pm φ p := by
      rw [hs]; exact dvd_mul_of_dvd_left (pow_dvd_pow X hk) _
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ X_ne_zero), mul_comm]

/-- **The exp front end establishes `CoreFront`** (p.219, p.221, p.229), given the questions'
`m`-bounds (supplied by the oracle answers, `expSD_m`/`expDB_m`). -/
theorem expFront_spec (hD : letI : Differential (Lvl n) := ⟨T'.D⟩; ∀ x, φ x′ = (φ x)′)
    (hnc : ModelNoNewConstants (C (φ (T'.D b0)) * X))
    (hη : ¬ IsLogDerivRadical (φ (T'.D b0))) (orc : ElemOracleFam) {m : ℕ}
    (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    {nS : ℤ} {qs₁ : List (PLDQ (T'.snoc (.exp b0)))} (hsd : sdStage orc T' b0 F = some (nS, qs₁))
    {nD : ℤ} {qs₂ : List (PLDQ (T'.snoc (.exp b0)))}
    (hbd : bdStage orc T' b0 (expBD T' b0 F nS) = some (nD, qs₂))
    (hwn : IsWeaklyNormalized (C (φ (T'.D b0)) * X) (psiF φ (ofL f)))
    (hSDm : ∀ α, F.alphaSD = some α → ∀ (mm : ℤ) (z : k), z ≠ 0 →
      φ α = (mm : k) * φ (T'.D b0) + z′ / z → nS ≤ mm)
    (hDBm : ∀ α, (expBD T' b0 F nS).alphaDB = some α → ∀ (mm : ℤ) (z : k), z ≠ 0 →
      φ α = (mm : k) * φ (T'.D b0) + z′ / z → mm ≤ nD) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    CoreFront φ (Kind.exp.tp (T'.D b0)) (ofL f) (fun i => ofL (g i))
      ⟨(expBD T' b0 F nS).A, (expBD T' b0 F nS).B, (expBD T' b0 F nS).Gs,
        (expBD T' b0 F nS).H, nD.toNat⟩ := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hη' : pm φ (Kind.exp.tp (T'.D b0)) = C (φ (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  intro c y hc hy
  have hy' : (Δ (C (φ (T'.D b0)) * X)) y + psiF φ (ofL f) * y =
      ∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (ofL (g i)) := by
    rw [← hη']; exact hy
  simp only [hη']
  obtain ⟨⟨e, hqe⟩, hqeq⟩ := expND_fwd T' b0 φ hD hnc f g F hF hwn c y hy'
  set q := y * φk (pm φ F.h) with hqdef
  have hse := expSD_fwd T' b0 φ hD hη orc f g F hF hsd hSDm c q hqe hqeq
  obtain ⟨hD0, hXD, hh0, hXh, -⟩ := expND_facts T' b0 φ f g F hF
  obtain ⟨hnS, hn0⟩ := sdStage_le T' b0 orc F hsd
  obtain ⟨-, -, -, -, haF, -, -⟩ := expND_eq_some T' b0 f g F hF
  obtain ⟨hA, hB, hGs, hH, hnD0⟩ := expBD_fields T' b0 F nS
  set E := expBD T' b0 F nS
  set N : ℕ := (max 0 (-(F.nb.getD 0))).toNat with hN
  set s : ℕ := (-nS).toNat with hs
  have hes : e ≤ s := by omega
  have hsS : ((N : ℤ) - nS).toNat = N + s := by omega
  set p1 : k[X] := q.num * X ^ (s - e) with hp1
  have hX : φk X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hq : q = φk q.num / φk (X ^ e) := by rw [← hqe, RatFunc.num_div_denom]
  have hqs : q = φk p1 / φk (X ^ s) := by
    have hXs : (X : k[X]) ^ s = X ^ e * X ^ (s - e) := by rw [← pow_add]; congr 1; omega
    rw [hq, hp1, hXs, map_mul, map_mul]
    have : φk (X ^ (s - e)) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
    field_simp
  have hh0' : φk (pm φ F.h) ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  clear_value p1
  -- `y = p₁/H`
  have hyH : y = φk p1 / φk (pm φ E.H) := by
    have hyq : y = q / φk (pm φ F.h) := by rw [hqdef, mul_div_cancel_right₀ _ hh0']
    rw [hH, pm_mul, pm_pow, pm_X, map_mul, hyq, hqs]
    field_simp
  -- `b·tᴺ` is `mulXz bnum (N − kf)`
  have hcond : ((N : ℤ) - F.kf) < 0 → F.bnum ≠ 0 → (-((N : ℤ) - F.kf)).toNat ≤ ordX F.bnum := by
    intro _ hb
    have : F.nb = some ((ordX F.bnum : ℤ) - F.kf) := by
      unfold ExpND.nb ordNum; simp [hb]
    rw [hN, this] at *
    simp only [Option.getD_some] at *
    omega
  have hmul := pm_mulXz (k := k) φ (p := F.bnum) (e := (N : ℤ) - F.kf) hcond
  have hbX : φk (pm φ F.bnum) / φk (X ^ F.kf) * φk (X ^ N) =
      φk (pm φ (mulXz F.bnum ((N : ℤ) - F.kf))) := by
    have hXk : φk (X ^ F.kf) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
    rcases le_or_gt F.kf N with hle | hlt
    · rw [show (-((N : ℤ) - F.kf)).toNat = 0 by omega, pow_zero, map_one, mul_one,
        show ((N : ℤ) - F.kf).toNat = N - F.kf by omega] at hmul
      have hXN : (X : k[X]) ^ N = X ^ F.kf * X ^ (N - F.kf) := by
        rw [← pow_add]; congr 1; omega
      rw [hmul, hXN, map_mul]
      field_simp
    · rw [show ((N : ℤ) - F.kf).toNat = 0 by omega, pow_zero, map_one, mul_one,
        show (-((N : ℤ) - F.kf)).toNat = F.kf - N by omega] at hmul
      have hXk' : (X : k[X]) ^ F.kf = X ^ N * X ^ (F.kf - N) := by
        rw [← pow_add]; congr 1; omega
      rw [← hmul, hXk', map_mul]
      have hXN : φk (X ^ N) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
      have hXr : φk (X ^ (F.kf - N)) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
      field_simp
  -- the equation for `p₁`
  have hDq : (Δ (C (φ (T'.D b0)) * X)) q =
      φk (Differential.implicitDeriv (C (φ (T'.D b0)) * X) p1 - C (φ (T'.D b0) * s) * p1) /
        φk (X ^ s) := by
    rw [hqs, map_pow, monomialDerivation_div_X_pow]
  have hnSs : (nS : k) = -(s : k) := by
    have : nS = -(s : ℤ) := by omega
    rw [this]; push_cast; ring
  have hRHS : ∀ i, rm φ (E.Gs i) = rm φ (F.G i) * φk (X ^ (N + s)) := by
    intro i
    rw [hGs i, rm_eq, rm_eq, pm_mul, pm_pow, pm_X, hsS, map_mul]
    ring
  have heqP : φk (pm φ E.A) * (Δ (C (φ (T'.D b0)) * X)) (φk p1) + φk (pm φ E.B) * φk p1 =
      ∑ i, algebraMap k (RatFunc k) (c i) * rm φ (E.Gs i) := by
    simp only [hRHS, ← mul_assoc]
    rw [← Finset.sum_mul, ← hqeq, hDq, monomialDerivation_algebraMap_eq_implicitDeriv, hA, hB,
      pm_mul, pm_add, pm_mul, pm_mul, pm_C, pm_pow, pm_X, map_add, ← hbX, hqs, haF]
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_natCast, map_intCast, hnSs,
      RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, pm_mul]
    have hXs : φk X ^ s ≠ 0 := pow_ne_zero _ hX
    field_simp
    ring
  -- LinearConstraints on `Gs`, then the degree bound (p.229)
  have hlc := linCons_lcm E.Gs
  obtain ⟨qd', hd0, hqd, hdiv, hr⟩ := linConsCheckX_map φ _ _ _ _ _ hlc
  obtain ⟨-, -, hpoly⟩ := (linearConstraints_sound (C (φ (T'.D b0)) * X) (pm φ E.A) (pm φ E.B)
    (fun i => rm φ (E.Gs i)) _ hd0 qd' hqd _ _ hdiv hr c p1).mp ⟨hc, heqP⟩
  set qp : Fin m → Poly (Lvl n) := fun i => CPolynomial.divR ((E.Gs i).num *
    CPolynomial.divR (lcmL fun i => (E.Gs i).den) (E.Gs i).den) (lcmL fun i => (E.Gs i).den)
  have hA0 : pm φ E.A ≠ 0 := by
    rw [hA, haF, pm_mul, pm_mul, pm_pow, pm_X]
    exact mul_ne_zero (mul_ne_zero hD0 hh0) (pow_ne_zero _ X_ne_zero)
  have hnD := bdStage_ge T' b0 orc E hbd
  have hcdeg : (∑ i, C (c i) * pm φ (qp i)).natDegree ≤ maxDeg qp := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pm]
    exact Finset.le_sup (f := fun i => (qp i).natDegree) (Finset.mem_univ i)
  have hBn : (if ∑ i, C (c i) * pm φ (qp i) = 0 then 0 else max 0
      (((∑ i, C (c i) * pm φ (qp i)).natDegree : ℤ) - max ((pm φ E.A).natDegree : ℤ)
        (if pm φ E.B = 0 then 0 else ((pm φ E.B).natDegree : ℤ)))) ≤ nD := by
    rw [hnD0] at hnD
    rw [natDegree_pm, natDegree_pm]
    unfold degZ at hnD
    by_cases hc0 : ∑ i, C (c i) * pm φ (qp i) = 0
    · rw [if_pos hc0]; exact le_trans (le_max_left _ _) hnD
    rw [if_neg hc0]
    by_cases hB0 : pm φ E.B = 0
    · have hB0' : E.B = 0 := (pm_eq_zero_iff φ _).mp hB0
      rw [if_pos hB0]; rw [if_pos hB0'] at hnD
      omega
    · have hB0' : E.B ≠ 0 := fun h => hB0 (by rw [h, pm_zero])
      rw [if_neg hB0]; rw [if_neg hB0'] at hnD
      omega
  have hm : pm φ E.B ≠ 0 → (pm φ E.A).natDegree = (pm φ E.B).natDegree →
      ∀ (mm : ℤ) (z : k), z ≠ 0 →
        -(pm φ E.B).leadingCoeff / (pm φ E.A).leadingCoeff = (mm : k) * φ (T'.D b0) + z′ / z →
        mm ≤ nD := by
    intro hB hdeg mm z hz hal
    have hB' : E.B ≠ 0 := fun h0 => hB (by rw [h0, pm_zero])
    have hal' : E.alphaDB = some (-(E.B.leadingCoeff / E.A.leadingCoeff)) := by
      unfold ExpBD.alphaDB
      rw [if_pos ⟨hB', by rw [natDegree_pm, natDegree_pm] at hdeg; simp [degZ, hB', hdeg]⟩]
    refine hDBm _ hal' mm z hz ?_
    rw [← hal, map_neg, map_div₀, ← leadingCoeff_pm, ← leadingCoeff_pm]
    ring
  have hbound := degBound_exp (φ (T'.D b0)) hη (pm φ E.A) (pm φ E.B) _ hA0 nD hBn hm p1 hpoly
  refine ⟨p1, ?_, hyH, hc, heqP⟩
  rcases hbound with h0 | hle
  · exact Or.inl h0
  · exact Or.inr (by omega)

end Risch.P11b

import Risch.Tor.AJ.Local

/-!
# Abel–Jacobi, route (B): divisors at the used places (ADR 0020, U6)

* every used place has a kind (`used_kind`), and its point `ptc q` (coordinates on the model,
  `none` at `∞`);
* `HasDiv f D`: `f ≠ 0` and `ord_q f = D (ptc q)` at every used place;
* the divisors of the vertical `X − X₀` and of a line `Y − λX − ν` (`X = c₃x`, `Y = c₃y`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor.AJ

open Risch Risch.Hyp Polynomial Laurent HahnSeries Classical

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
  (R : HypRealization inp C L)

local notation "κ" => algebraMap C (LaurentSeries C)

/-! ## Kinds of the used places -/

include hc in
lemma used_kind (h3 : pdeg inp.P = 3) {q : Place inp C} (hq : IsUsed hc q) :
    (∃ α, Kind1 q.s q.yp α) ∨ (∃ α, Kind2 q.s q.yp α) ∨ Kind3 q.s q.yp := by
  have hdeg : (Pk (C := C) inp).natDegree = 3 := by rw [Pk_natDegree_eq, h3]
  have hexp : ∀ p : Place inp C, IsExplicit hc p →
      (∃ α, Kind1 p.s p.yp α) ∨ (∃ α, Kind2 p.s p.yp α) ∨ Kind3 p.s p.yp := by
    rintro p (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ | ⟨-, rfl⟩ | ⟨he, -, -, -⟩)
    · exact Or.inl ⟨α, rfl, _, rfl, sqrtPS_constantCoeff _ _⟩
    · exact Or.inr (Or.inl ⟨α, rfl, _, rfl⟩)
    · refine Or.inr (Or.inr ⟨rfl, _, ?_, sqrtPS_constantCoeff _ (revG_constantCoeff hc)⟩)
      change (T⁻¹) ^ (Pk (C := C) inp).natDegree * _ = _
      rw [hdeg]
    · exfalso; rw [h3] at he; exact absurd he (by decide)
  rcases hq with hq | ⟨p, hp, rfl⟩
  · exact hexp q hq
  · rcases hexp p hp with ⟨α, h⟩ | ⟨α, h⟩ | h
    · exact Or.inl ⟨α, kind1_neg h⟩
    · exact Or.inr (Or.inl ⟨α, kind2_neg h⟩)
    · exact Or.inr (Or.inr (kind3_neg h))

/-! ## The model's coefficients over `C` -/

/-- `c₃` over `C`. -/
noncomputable def kk (inp : HypInput) : C := (((model inp.P).c₃ : ℚ) : C)
/-- The model's `a₂, a₄, a₆` over `C`. -/
noncomputable def A2 (inp : HypInput) : C := (((model inp.P).a₂ : ℚ) : C)
noncomputable def A4 (inp : HypInput) : C := (((model inp.P).a₄ : ℚ) : C)
noncomputable def A6 (inp : HypInput) : C := (((model inp.P).a₆ : ℚ) : C)

/-- `P`'s coefficients over `C`. -/
noncomputable def cP (inp : HypInput) (i : ℕ) : C := (((numQ inp.P).coeff i : ℚ) : C)

lemma kk_eq : kk (C := C) inp = cP inp 3 := by simp [kk, cP, model, pcoeff_eq]

lemma Pk_cubic (h3 : pdeg inp.P = 3) :
    Pk (C := C) inp = Polynomial.C (cP inp 3) * X ^ 3 + Polynomial.C (cP inp 2) * X ^ 2 +
      Polynomial.C (cP inp 1) * X + Polynomial.C (cP inp 0) := by
  rw [Pk, ← cubicOf_toPoly h3]
  simp [Cubic.toPoly, cubicOf, cP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

/-- The model's cubic `X³ + a₂X² + a₄X + a₆` at `c₃·s` is `c₃²·P(s)`, in any commutative
`C`-algebra. -/
lemma model_cubic {A : Type*} [CommRing A] [Algebra C A] (s : A) :
    (algebraMap C A (kk inp) * s) ^ 3 + algebraMap C A (A2 inp) * (algebraMap C A (kk inp) * s) ^ 2 +
      algebraMap C A (A4 inp) * (algebraMap C A (kk inp) * s) + algebraMap C A (A6 inp) =
    algebraMap C A (kk inp) ^ 2 * (algebraMap C A (cP inp 3) * s ^ 3 +
      algebraMap C A (cP inp 2) * s ^ 2 + algebraMap C A (cP inp 1) * s + algebraMap C A (cP inp 0)) := by
  have e2 : A2 (C := C) inp = cP inp 2 := by simp [A2, cP, model, pcoeff_eq]
  have e4 : A4 (C := C) inp = cP inp 1 * cP inp 3 := by simp [A4, cP, model, pcoeff_eq]
  have e6 : A6 (C := C) inp = cP inp 0 * cP inp 3 ^ 2 := by simp [A6, cP, model, pcoeff_eq]
  rw [e2, e4, e6, kk_eq, map_mul, map_mul, map_pow]
  ring

include hc in
/-- At every place, `(c₃·yp)² = f(c₃·s)` (the model's equation). -/
lemma place_eqn (h3 : pdeg inp.P = 3) (q : Place inp C) :
    (κ (kk inp) * q.yp) ^ 2 = (κ (kk inp) * q.s) ^ 3 + κ (A2 inp) * (κ (kk inp) * q.s) ^ 2 +
      κ (A4 inp) * (κ (kk inp) * q.s) + κ (A6 inp) := by
  rw [model_cubic, mul_pow, q.hy, Pc_eq' hc, expand_algebraMap, Pk_cubic h3]
  simp [Polynomial.aeval_def]

/-! ## Coefficient `0` of products of series without negative coefficients -/

lemma coeff0_mul {f g : LaurentSeries C} (hf : NN f) (hg : NN g) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  set f' := f - κ (f.coeff 0)
  set g' := g - κ (g.coeff 0)
  have hf' : NN f' := nn_sub hf (nn_C _)
  have hg' : NN g' := nn_sub hg (nn_C _)
  have h0 : ∀ {h : LaurentSeries C}, NN h → h.coeff 0 = 0 → ∀ n : ℤ, n < 1 → h.coeff n = 0 :=
    fun {h} hh h0 n hn => by
      rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hn | rfl
      · exact hh n hn
      · exact h0
  have hf0 : f'.coeff 0 = 0 := by simp [f', HahnSeries.coeff_sub, coeff_lC_zero]
  have hg0 : g'.coeff 0 = 0 := by simp [g', HahnSeries.coeff_sub, coeff_lC_zero]
  have hfg : (f' * g').coeff 0 = 0 := by
    by_cases hz : f' = 0
    · rw [hz, zero_mul]; rfl
    by_cases hz' : g' = 0
    · rw [hz', mul_zero]; rfl
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_mul hz hz']
    have := le_order_of hz (h0 hf' hf0)
    have := le_order_of hz' (h0 hg' hg0)
    omega
  have e : f * g = κ (f.coeff 0 * g.coeff 0) + κ (f.coeff 0) * g' + κ (g.coeff 0) * f' + f' * g' := by
    simp only [f', g', map_mul]; ring
  rw [e]
  simp only [HahnSeries.coeff_add, coeff_lC_mul, coeff_lC_zero, hf0, hg0, hfg]
  ring

/-! ## The point of a place -/

/-- The place's point on the model: `(c₃·s(0), c₃·yp(0))`, or `none` (`O`) when `s` has a pole. -/
noncomputable def ptc (inp : HypInput) (q : Place inp C) : Option (C × C) :=
  if q.s.order < 0 then none else some (kk inp * q.s.coeff 0, kk inp * q.yp.coeff 0)

lemma kind1_nn {s yp : LaurentSeries C} {α : C} (h : Kind1 s yp α) : NN s ∧ NN yp := by
  obtain ⟨hs, G, hy, -⟩ := h
  exact ⟨by rw [hs]; exact nn_add (nn_C α) nn_T, by rw [hy]; exact nn_ofPS G⟩

lemma kind2_nn {s yp : LaurentSeries C} {α : C} (h : Kind2 s yp α) : NN s ∧ NN yp := by
  obtain ⟨hs, G, hy⟩ := h
  exact ⟨by rw [hs]; exact nn_sq2 (nn_add (nn_C α) nn_T),
    by rw [hy]; exact nn_mul nn_T (nn_sq2 (nn_ofPS G))⟩

lemma kind1_s0 {s yp : LaurentSeries C} {α : C} (h : Kind1 s yp α) : s.coeff 0 = α := by
  rw [h.1, HahnSeries.coeff_add, coeff_lC_zero, T_eq, HahnSeries.coeff_single]; simp

lemma kind2_s0 {s yp : LaurentSeries C} {α : C} (h : Kind2 s yp α) : s.coeff 0 = α := by
  rw [h.1, sq2_shift]; simp

lemma kind2_y0 {s yp : LaurentSeries C} {α : C} (h : Kind2 s yp α) : yp.coeff 0 = 0 := by
  obtain ⟨-, G, hy⟩ := h
  rw [hy, coeff_T_mul]; exact nn_sq2 (nn_ofPS G) (0 - 1) (by norm_num)

lemma kind1_y0 {s yp : LaurentSeries C} {α : C} (h : Kind1 s yp α) : yp.coeff 0 ≠ 0 := by
  obtain ⟨-, G, hy, hG⟩ := h
  rw [hy, ofPS_coeff_zero]; exact hG

lemma order_nonneg_of_nn {f : LaurentSeries C} (hf : NN f) : ¬ f.order < 0 := by
  rcases nn_iff.mp hf with rfl | h
  · simp
  · omega

lemma ptc_kind1 {q : Place inp C} {α : C} (h : Kind1 q.s q.yp α) :
    ptc inp q = some (kk inp * α, kk inp * q.yp.coeff 0) := by
  rw [ptc, ite_eq_right (order_nonneg_of_nn (kind1_nn h).1), kind1_s0 h]

lemma ptc_kind2 {q : Place inp C} {α : C} (h : Kind2 q.s q.yp α) :
    ptc inp q = some (kk inp * α, kk inp * q.yp.coeff 0) := by
  rw [ptc, ite_eq_right (order_nonneg_of_nn (kind2_nn h).1), kind2_s0 h]

lemma ptc_kind3 {q : Place inp C} (h : Kind3 q.s q.yp) : ptc inp q = none := by
  rw [ptc, ite_eq_left]
  rw [h.1, sq2_T_inv, HahnSeries.order_single one_ne_zero]; norm_num

include hc in
/-- At a finite place, the constant terms lie on the model. -/
lemma place_eqn0 (h3 : pdeg inp.P = 3) {q : Place inp C} (hs : NN q.s) (hy : NN q.yp) :
    (kk inp * q.yp.coeff 0) ^ 2 = (kk inp * q.s.coeff 0) ^ 3 + A2 inp * (kk inp * q.s.coeff 0) ^ 2 +
      A4 inp * (kk inp * q.s.coeff 0) + A6 inp := by
  have e := congrArg (fun f : LaurentSeries C => f.coeff 0) (place_eqn hc h3 q)
  have hks : NN (κ (kk inp) * q.s) := nn_mul (nn_C _) hs
  have hky : NN (κ (kk inp) * q.yp) := nn_mul (nn_C _) hy
  simp only [pow_succ, pow_zero, one_mul] at e
  simp only [HahnSeries.coeff_add, coeff0_mul hky hky, coeff0_mul (nn_mul hks hks) hks,
    coeff0_mul hks hks, coeff0_mul (nn_C _) (nn_mul hks hks), coeff0_mul (nn_C _) hks,
    coeff_lC_mul, coeff_lC_zero] at e
  linear_combination e

/-! ## Divisors -/

/-- `δ p`: the divisor `[p]` (`p : Option (C × C)`, `none` for `O`). -/
noncomputable def δ (p : Option (C × C)) : Option (C × C) → ℤ := fun r => if r = p then 1 else 0

/-- `f ≠ 0` has divisor `D` at the used places. -/
def HasDiv (f : L) (D : Option (C × C) → ℤ) : Prop :=
  f ≠ 0 ∧ ∀ q : Place inp C, IsUsed hc q → (q.phi hc R f).order = D (ptc inp q)

variable {hc R}

lemma hasDiv_one : HasDiv hc R (1 : L) 0 :=
  ⟨one_ne_zero, fun q _ => by rw [map_one, HahnSeries.order_one]; rfl⟩

lemma hasDiv_mul {f g : L} {D E : Option (C × C) → ℤ} (hf : HasDiv hc R f D)
    (hg : HasDiv hc R g E) : HasDiv hc R (f * g) (D + E) :=
  ⟨mul_ne_zero hf.1 hg.1, fun q hq => by
    rw [map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).mpr hf.1) ((_root_.map_ne_zero _).mpr hg.1),
      hf.2 q hq, hg.2 q hq]; rfl⟩

lemma hasDiv_div {f g : L} {D E : Option (C × C) → ℤ} (hf : HasDiv hc R f D)
    (hg : HasDiv hc R g E) : HasDiv hc R (f / g) (D - E) :=
  ⟨div_ne_zero hf.1 hg.1, fun q hq => by
    rw [map_div₀, order_div ((_root_.map_ne_zero _).mpr hf.1) ((_root_.map_ne_zero _).mpr hg.1),
      hf.2 q hq, hg.2 q hq]; rfl⟩

lemma hasDiv_congr {f : L} {D E : Option (C × C) → ℤ} (hf : HasDiv hc R f D) (h : D = E) :
    HasDiv hc R f E := h ▸ hf

lemma hasDiv_zpow {f : L} {D : Option (C × C) → ℤ} (hf : HasDiv hc R f D) (n : ℤ) :
    HasDiv hc R (f ^ n) (n • D) := by
  induction n using Int.induction_on with
  | zero => simpa using hasDiv_one
  | succ n ih =>
    have := hasDiv_mul ih hf
    rw [← zpow_add_one₀ hf.1] at this
    exact hasDiv_congr this (by rw [add_smul, one_smul])
  | pred n ih =>
    have := hasDiv_div ih hf
    rw [div_eq_mul_inv, ← zpow_sub_one₀ hf.1] at this
    exact hasDiv_congr this (by rw [sub_smul, one_smul])

/-! ## Functions in `L`: the model's coordinates, verticals and lines -/

variable (hc R) in
lemma phi_x (q : Place inp C) : q.phi hc R R.x = q.s := by
  rw [← R.psi_X, Place.phi_psi, Hyp.expand_X]

variable (hc R) in
lemma phi_C (q : Place inp C) (a : C) : q.phi hc R (algebraMap C L a) = κ a := by
  rw [← R.psi_C, Place.phi_psi, Hyp.expand_C]

lemma kk_ne_zero (h3 : pdeg inp.P = 3) : kk (C := C) inp ≠ 0 := by
  rw [kk_eq, cP, Rat.cast_ne_zero]
  have hd : (numQ inp.P).natDegree = 3 := by rw [← pdeg_eq, h3]
  rw [← hd, Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega)

include hc in
lemma place3_used (h3 : pdeg inp.P = 3) : IsUsed hc (place3 (C := C) hc) := by
  left; right; right; left
  refine ⟨?_, rfl⟩
  rw [Pk_natDegree_eq, h3]; decide

include hc in
lemma place3_kind (h3 : pdeg inp.P = 3) : Kind3 (place3 (C := C) hc).s (place3 hc).yp := by
  refine ⟨rfl, _, ?_, sqrtPS_constantCoeff _ (revG_constantCoeff hc)⟩
  change (T⁻¹) ^ (Pk (C := C) inp).natDegree * _ = _
  rw [Pk_natDegree_eq, h3]

/-- `X = c₃x` in `L`. -/
noncomputable def Xf (inp : HypInput) (R : HypRealization inp C L) : L :=
  algebraMap C L (kk inp) * R.x
/-- `Y = c₃y` in `L`. -/
noncomputable def Yf (inp : HypInput) (R : HypRealization inp C L) : L :=
  algebraMap C L (kk inp) * R.y

variable (hc R) in
lemma phi_Xf (q : Place inp C) : q.phi hc R (Xf inp R) = κ (kk inp) * q.s := by
  rw [Xf, map_mul, phi_C, phi_x]

variable (hc R) in
lemma phi_Yf (q : Place inp C) : q.phi hc R (Yf inp R) = κ (kk inp) * q.yp := by
  rw [Yf, map_mul, phi_C, Place.phi_y]

lemma δ_some (a b x y : C) :
    δ (some (x, y)) (some (a, b)) = if x = a ∧ y = b then 1 else 0 := by
  simp only [δ, Option.some.injEq, Prod.mk.injEq]
  by_cases h : x = a ∧ y = b
  · rw [ite_eq_left ⟨h.1.symm, h.2.symm⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), ite_eq_right h]

lemma δ_none_some (a b : C) : δ none (some (a, b)) = 0 := by simp [δ]
lemma δ_some_none (x y : C) : δ (some (x, y)) none = 0 := by simp [δ]
lemma δ_none_none : δ (C := C) none none = 1 := by simp [δ]

/-- **The vertical** `X − X₀` through `Q₀ = (X₀, Y₀)`: divisor `[Q₀] + [−Q₀] − 2[O]`. -/
theorem hasDiv_vert (h3 : pdeg inp.P = 3) {X₀ Y₀ : C}
    (hY : Y₀ ^ 2 = X₀ ^ 3 + A2 inp * X₀ ^ 2 + A4 inp * X₀ + A6 inp) :
    HasDiv hc R (Xf inp R - algebraMap C L X₀)
      (δ (some (X₀, Y₀)) + δ (some (X₀, -Y₀)) - 2 • δ none) := by
  have hk := kk_ne_zero (C := C) h3
  have key : ∀ q : Place inp C, IsUsed hc q →
      (q.phi hc R (Xf inp R - algebraMap C L X₀)).order =
        (δ (some (X₀, Y₀)) + δ (some (X₀, -Y₀)) - 2 • δ none : Option (C × C) → ℤ)
          (ptc inp q) := by
    intro q hq
    rw [map_sub, phi_Xf, phi_C]
    rcases used_kind hc h3 hq with ⟨α, hK⟩ | ⟨α, hK⟩ | hK
    · rw [hK.1, vert1 hk, ptc_kind1 hK]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, δ_some, δ_none_some, smul_zero,
        sub_zero]
      have e0 := place_eqn0 hc h3 (kind1_nn hK).1 (kind1_nn hK).2
      rw [kind1_s0 hK] at e0
      have hy0 : kk inp * q.yp.coeff 0 ≠ 0 := mul_ne_zero hk (kind1_y0 hK)
      by_cases hX : X₀ = kk inp * α
      · rw [ite_eq_left hX]
        subst hX
        have : (kk inp * q.yp.coeff 0 - Y₀) * (kk inp * q.yp.coeff 0 + Y₀) = 0 := by
          linear_combination e0 - hY
        rcases mul_eq_zero.mp this with h | h
        · have h1 : Y₀ = kk inp * q.yp.coeff 0 := by linear_combination -h
          have h2 : ¬ (-(kk inp * q.yp.coeff 0) = kk inp * q.yp.coeff 0) := by
            intro h'; apply hy0; linear_combination -h' / 2
          simp [h1, h2]
        · have h1 : -Y₀ = kk inp * q.yp.coeff 0 := by linear_combination -h
          have h2 : ¬ (Y₀ = kk inp * q.yp.coeff 0) := by
            intro h'; apply hy0; linear_combination -(h' + h1) / 2
          simp [h1, h2]
      · rw [ite_eq_right hX]; simp [hX]
    · rw [hK.1, vert2 hk, ptc_kind2 hK]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, δ_some, δ_none_some, smul_zero,
        sub_zero]
      have e0 := place_eqn0 hc h3 (kind2_nn hK).1 (kind2_nn hK).2
      rw [kind2_s0 hK, kind2_y0 hK] at e0
      rw [kind2_y0 hK, mul_zero]
      by_cases hX : X₀ = kk inp * α
      · rw [ite_eq_left hX]
        subst hX
        have : Y₀ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hY - e0)
        simp [this]
      · rw [ite_eq_right hX]; simp [hX]
    · rw [hK.1, vert3 hk, ptc_kind3 hK]
      simp [δ_some_none, δ_none_none]
  refine ⟨fun h0 => ?_, key⟩
  have := key _ (place3_used h3)
  rw [h0, map_zero, HahnSeries.order_zero, ptc_kind3 (place3_kind h3)] at this
  simp [δ_some_none, δ_none_none] at this

lemma δ_some' (a b x y : C) :
    δ (some (x, y)) (some (a, b)) = if x = a ∧ b = y then 1 else 0 := by
  rw [δ_some]; simp only [eq_comm (a := y)]

/-- **The line** `Y − λX − ν` meeting the model at `X₁, X₂, X₃` (Vieta): divisor
`Σᵢ [(Xᵢ, λXᵢ + ν)] − 3[O]`. -/
theorem hasDiv_line (h3 : pdeg inp.P = 3) {l ν X₁ X₂ X₃ : C}
    (e1 : X₁ + X₂ + X₃ = l ^ 2 - A2 inp) (e2 : X₁ * X₂ + X₁ * X₃ + X₂ * X₃ = A4 inp - 2 * l * ν)
    (e3 : X₁ * X₂ * X₃ = ν ^ 2 - A6 inp) :
    HasDiv hc R (Yf inp R - algebraMap C L l * Xf inp R - algebraMap C L ν)
      (δ (some (X₁, l * X₁ + ν)) + δ (some (X₂, l * X₂ + ν)) + δ (some (X₃, l * X₃ + ν)) -
        3 • δ none) := by
  have hk := kk_ne_zero (C := C) h3
  have key : ∀ q : Place inp C, IsUsed hc q →
      (q.phi hc R (Yf inp R - algebraMap C L l * Xf inp R - algebraMap C L ν)).order =
        (δ (some (X₁, l * X₁ + ν)) + δ (some (X₂, l * X₂ + ν)) + δ (some (X₃, l * X₃ + ν)) -
          3 • δ none : Option (C × C) → ℤ) (ptc inp q) := by
    intro q hq
    rw [map_sub, map_sub, map_mul, phi_Xf, phi_Yf, phi_C, phi_C]
    have hp : LineProd (kk inp) l ν X₁ X₂ X₃ q.s q.yp := by
      have he := place_eqn hc h3 q
      have k1 := congrArg κ e1
      have k2 := congrArg κ e2
      have k3 := congrArg κ e3
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at k1 k2 k3
      unfold LineProd
      set S := κ (kk inp) * q.s
      linear_combination -he - S ^ 2 * k1 + S * k2 - k3
    rcases used_kind hc h3 hq with ⟨α, hK⟩ | ⟨α, hK⟩ | hK
    · rw [line1 hk hK hp, ptc_kind1 hK]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, δ_some', δ_none_some, smul_zero,
        sub_zero]
    · rw [line2 hk hK hp, ptc_kind2 hK]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, δ_some', δ_none_some, smul_zero,
        sub_zero]
    · rw [line3 hk hK, ptc_kind3 hK]
      simp [δ_some_none, δ_none_none]
  refine ⟨fun h0 => ?_, key⟩
  have := key _ (place3_used h3)
  rw [h0, map_zero, HahnSeries.order_zero, ptc_kind3 (place3_kind h3)] at this
  simp [δ_some_none, δ_none_none] at this

end Risch.Tor.AJ

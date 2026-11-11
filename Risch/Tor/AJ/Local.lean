import Risch.Tor.Model

/-!
# Abel–Jacobi, route (B): orders at the explicit places (ADR 0020, U6)

The explicit places of `y² = P` (`deg P = 3`) come in three kinds:
* **kind 1** (over `x = α`, `P(α) ≠ 0`): `s = α + t`, `yp` a power series with `yp(0) ≠ 0`;
* **kind 2** (over a root `α` of `P`): `s = α + t²`, `yp = t·G(t²)`;
* **kind 3** (over `∞`): `s = t⁻²`, `yp = t⁻³·G(t²)`, `G(0) ≠ 0`.
Every used place (the explicit places and their sign changes) is of one kind (`used_kind`).
On the model `Y² = X³ + a₂X² + a₄X + a₆` (`X = c₃x`, `Y = c₃y`), this file computes the orders
of the vertical `X − X₀` and of a line `Y − λX − ν` at each kind, in terms of the place's point
`ptc q` (the constant terms `(c₃s(0), c₃yp(0))`, or `none` at `∞`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor.AJ

open Risch Risch.Hyp Polynomial Laurent HahnSeries

open Classical

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-! ## Laurent-series helpers -/

lemma order_eq_of {f : LaurentSeries C} {k : ℤ} (hk : f.coeff k ≠ 0)
    (h : ∀ n : ℤ, n < k → f.coeff n = 0) : f.order = k := by
  have hf : f ≠ 0 := by rintro rfl; exact hk rfl
  exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hk) (le_order_of hf h)

lemma order_congr {f g : LaurentSeries C} (h : ∀ n, f.coeff n = 0 ↔ g.coeff n = 0) :
    f.order = g.order := by
  by_cases hf : f = 0
  · have hg : g = 0 := by
      ext n; have := (h n).mp (by simp [hf]); simpa using this
    rw [hf, hg]
  have hg : g ≠ 0 := fun hg => hf (by
    ext n; have := (h n).mpr (by simp [hg]); simpa using this)
  symm
  apply order_eq_of
  · intro h0; exact HahnSeries.coeff_order_eq_zero.not.mpr hf ((h _).mpr h0)
  · intro n hn; exact (h n).mp (HahnSeries.coeff_eq_zero_of_lt_order hn)

lemma lC (a : C) : algebraMap C (LaurentSeries C) a = single 0 a := by
  rw [algebraMap_laurent]; rfl

lemma T_eq : (T : LaurentSeries C) = single 1 1 := rfl

lemma ofPS_coeff_neg (G : PowerSeries C) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ C G).coeff n = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨m, rfl⟩; simp at hn; omega

lemma ofPS_coeff_zero (G : PowerSeries C) :
    (ofPowerSeries ℤ C G).coeff 0 = PowerSeries.constantCoeff G := by
  have := LaurentSeries.coeff_coe_powerSeries G 0
  simpa using this

/-- `a + b tᵐ` (`m > 0`, `b ≠ 0`) has order `m` if `a = 0`, else `0`. -/
lemma order_single_add_single {a b : C} {m : ℤ} (hm : 0 < m) (hb : b ≠ 0) :
    (single 0 a + single m b : LaurentSeries C).order = if a = 0 then m else 0 := by
  split_ifs with ha
  · subst ha; rw [HahnSeries.single_eq_zero, zero_add]; exact HahnSeries.order_single hb
  · apply order_eq_of
    · simp [HahnSeries.coeff_single, hm.ne, ha]
    · intro n hn
      have h1 : n ≠ m := by omega
      simp [HahnSeries.coeff_single, hn.ne, h1]

/-- `b tᵐ + a` (`m < 0`, `b ≠ 0`) has order `m`. -/
lemma order_single_neg_add {a b : C} {m : ℤ} (hm : m < 0) (hb : b ≠ 0) :
    (single m b + single 0 a : LaurentSeries C).order = m := by
  apply order_eq_of
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single, if_pos rfl,
      if_neg hm.ne, add_zero]; exact hb
  · intro n hn
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single, if_neg hn.ne,
      if_neg (by omega), add_zero]

/-! ## The three kinds of place -/

/-- Kind 1: `s = α + t`, `yp = G(t)` with `G(0) ≠ 0`. -/
def Kind1 (s yp : LaurentSeries C) (α : C) : Prop :=
  s = algebraMap C _ α + T ∧ ∃ G : PowerSeries C, yp = ofPowerSeries ℤ C G ∧
    PowerSeries.constantCoeff G ≠ 0

/-- Kind 2: `s = α + t²`, `yp = t·G(t²)`. -/
def Kind2 (s yp : LaurentSeries C) (α : C) : Prop :=
  s = sq2 (algebraMap C _ α + T) ∧ ∃ G : PowerSeries C, yp = T * sq2 (ofPowerSeries ℤ C G)

/-- Kind 3: `s = t⁻²`, `yp = t⁻³·G(t²)` with `G(0) ≠ 0`. -/
def Kind3 (s yp : LaurentSeries C) : Prop :=
  s = sq2 T⁻¹ ∧ ∃ G : PowerSeries C, yp = T⁻¹ ^ 3 * sq2 (ofPowerSeries ℤ C G) ∧
    PowerSeries.constantCoeff G ≠ 0

lemma kind1_neg {s yp : LaurentSeries C} {α : C} (h : Kind1 s yp α) : Kind1 s (-yp) α := by
  obtain ⟨hs, G, rfl, hG⟩ := h
  exact ⟨hs, -G, by rw [map_neg], by rw [map_neg]; exact neg_ne_zero.mpr hG⟩

lemma kind2_neg {s yp : LaurentSeries C} {α : C} (h : Kind2 s yp α) : Kind2 s (-yp) α := by
  obtain ⟨hs, G, rfl⟩ := h
  exact ⟨hs, -G, by rw [map_neg, map_neg, mul_neg]⟩

lemma kind3_neg {s yp : LaurentSeries C} (h : Kind3 s yp) : Kind3 s (-yp) := by
  obtain ⟨hs, G, rfl, hG⟩ := h
  exact ⟨hs, -G, by rw [map_neg, map_neg, mul_neg], by rw [map_neg]; exact neg_ne_zero.mpr hG⟩

lemma sq2_shift (α : C) :
    sq2 (algebraMap C (LaurentSeries C) α + T) = single 0 α + single 2 1 := by
  rw [map_add, sq2_algebraMap, sq2_T, lC, T_eq, single_pow, one_pow]; rfl

lemma sq2_T_inv : sq2 (T⁻¹ : LaurentSeries C) = single (-2) 1 := by
  rw [map_inv₀, sq2_T, ← inv_pow, T_inv_pow_eq]; rfl

/-! ## The vertical `X − X₀` (`X = k·s`) -/

lemma vert1 {k α X₀ : C} (hk : k ≠ 0) :
    (algebraMap C _ k * (algebraMap C _ α + T) - algebraMap C (LaurentSeries C) X₀).order =
      if X₀ = k * α then 1 else 0 := by
  have e : algebraMap C _ k * (algebraMap C _ α + T) - algebraMap C (LaurentSeries C) X₀ =
      single 0 (k * α - X₀) + single 1 k := by
    rw [lC, lC, lC, T_eq]
    simp only [mul_add, single_mul_single, zero_add, mul_one]
    ext n
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  rw [e, order_single_add_single one_pos hk]
  simp only [sub_eq_zero, eq_comm]

lemma vert2 {k α X₀ : C} (hk : k ≠ 0) :
    (algebraMap C _ k * sq2 (algebraMap C _ α + T) - algebraMap C (LaurentSeries C) X₀).order =
      if X₀ = k * α then 2 else 0 := by
  have e : algebraMap C _ k * sq2 (algebraMap C _ α + T) - algebraMap C (LaurentSeries C) X₀ =
      single 0 (k * α - X₀) + single 2 k := by
    rw [sq2_shift, lC, lC]
    simp only [mul_add, single_mul_single, zero_add, mul_one]
    ext n
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  rw [e, order_single_add_single two_pos hk]
  simp only [sub_eq_zero, eq_comm]

lemma vert3 {k X₀ : C} (hk : k ≠ 0) :
    (algebraMap C _ k * sq2 (T⁻¹ : LaurentSeries C) - algebraMap C (LaurentSeries C) X₀).order =
      -2 := by
  rw [sq2_T_inv, lC, lC, single_mul_single, zero_add, mul_one, sub_eq_add_neg,
    ← HahnSeries.single_neg]
  exact order_single_neg_add (by norm_num) hk

/-! ## Series without negative coefficients -/

/-- No negative coefficients. -/
def NN (f : LaurentSeries C) : Prop := ∀ n : ℤ, n < 0 → f.coeff n = 0

lemma nn_iff {f : LaurentSeries C} : NN f ↔ f = 0 ∨ 0 ≤ f.order := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · exact Or.inr (le_order_of hf h)
  · rintro (rfl | h) n hn
    · rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

lemma nn_add {f g : LaurentSeries C} (hf : NN f) (hg : NN g) : NN (f + g) := fun n hn => by
  rw [HahnSeries.coeff_add, hf n hn, hg n hn, add_zero]

lemma nn_neg {f : LaurentSeries C} (hf : NN f) : NN (-f) := fun n hn => by
  rw [HahnSeries.coeff_neg, hf n hn, neg_zero]

lemma nn_sub {f g : LaurentSeries C} (hf : NN f) (hg : NN g) : NN (f - g) := by
  rw [sub_eq_add_neg]; exact nn_add hf (nn_neg hg)

lemma nn_mul {f g : LaurentSeries C} (hf : NN f) (hg : NN g) : NN (f * g) := by
  rcases nn_iff.mp hf with rfl | hf'
  · rw [zero_mul]; exact fun _ _ => rfl
  rcases nn_iff.mp hg with rfl | hg'
  · rw [mul_zero]; exact fun _ _ => rfl
  by_cases hfz : f = 0
  · rw [hfz, zero_mul]; exact fun _ _ => rfl
  by_cases hgz : g = 0
  · rw [hgz, mul_zero]; exact fun _ _ => rfl
  apply nn_iff.mpr; right
  rw [HahnSeries.order_mul hfz hgz]; omega

lemma nn_C (a : C) : NN (algebraMap C (LaurentSeries C) a) := fun n hn => by
  rw [lC, HahnSeries.coeff_single, if_neg hn.ne]

lemma nn_ofPS (G : PowerSeries C) : NN (ofPowerSeries ℤ C G) := fun _ hn => ofPS_coeff_neg G hn

lemma nn_T : NN (T : LaurentSeries C) := fun n hn => by
  rw [T_eq, HahnSeries.coeff_single, if_neg (by omega)]

lemma nn_sq2 {f : LaurentSeries C} (hf : NN f) : NN (sq2 f) := by
  rcases nn_iff.mp hf with rfl | h
  · rw [map_zero]; exact fun _ _ => rfl
  by_cases hz : f = 0
  · rw [hz, map_zero]; exact fun _ _ => rfl
  apply nn_iff.mpr; right; rw [order_sq2 hz]; omega

/-- A series without negative coefficients and with `f(0) ≠ 0` has order `0`. -/
lemma order_zero_of_nn {f : LaurentSeries C} (hf : NN f) (h0 : f.coeff 0 ≠ 0) : f.order = 0 :=
  order_eq_of h0 hf

lemma one_le_order_of_nn {f : LaurentSeries C} (hf : NN f) (hne : f ≠ 0) (h0 : f.coeff 0 = 0) :
    1 ≤ f.order := by
  have := le_order_of hne hf
  rcases this.lt_or_eq with h | h
  · omega
  · exfalso; apply HahnSeries.coeff_order_eq_zero.not.mpr hne; rw [← h]; exact h0

lemma coeff_lC_mul (a : C) (f : LaurentSeries C) (n : ℤ) :
    (algebraMap C (LaurentSeries C) a * f).coeff n = a * f.coeff n := by
  rw [lC]; simpa using HahnSeries.coeff_single_mul_add (r := a) (x := f) (a := n) (b := 0)

lemma coeff_T_mul (f : LaurentSeries C) (n : ℤ) : (T * f).coeff n = f.coeff (n - 1) := by
  have := HahnSeries.coeff_single_mul_add (r := (1 : C)) (x := f) (a := n - 1) (b := 1)
  rw [sub_add_cancel, one_mul] at this
  rw [T_eq]; exact this

lemma coeff_lC_zero (a : C) : (algebraMap C (LaurentSeries C) a).coeff 0 = a := by
  rw [lC, HahnSeries.coeff_single, if_pos rfl]

lemma ind_line {k α y₀ l ν : C} (hl : k * y₀ = l * (k * α) + ν) (X : C) :
    (if X = k * α then (1 : ℤ) else 0) = if X = k * α ∧ k * y₀ = l * X + ν then 1 else 0 := by
  by_cases hX : X = k * α
  · rw [if_pos hX, if_pos ⟨hX, by rw [hX]; exact hl⟩]
  · rw [if_neg hX, if_neg (fun h => hX h.1)]

/-! ## The line `Y − λX − ν` (`X = k·s`, `Y = k·yp`) -/

section Line

variable {k l ν X₁ X₂ X₃ : C} {s yp : LaurentSeries C}

local notation "κ" => algebraMap C (LaurentSeries C)

/-- The line's two conjugates multiply to the cubic: `(Y − λX − ν)(−Y − λX − ν) = −∏(X − Xᵢ)`. -/
def LineProd (k l ν X₁ X₂ X₃ : C) (s yp : LaurentSeries C) : Prop :=
  (κ k * yp - κ l * (κ k * s) - κ ν) * (-(κ k * yp) - κ l * (κ k * s) - κ ν) =
    -((κ k * s - κ X₁) * (κ k * s - κ X₂) * (κ k * s - κ X₃))

/-- Kind 1: the order of the line is the number of `i` with `(Xᵢ, λXᵢ + ν)` the place's point. -/
theorem line1 {α : C} (hk : k ≠ 0) (hK : Kind1 s yp α) (hp : LineProd k l ν X₁ X₂ X₃ s yp) :
    (κ k * yp - κ l * (κ k * s) - κ ν).order =
      (if X₁ = k * α ∧ k * yp.coeff 0 = l * X₁ + ν then 1 else 0) +
      (if X₂ = k * α ∧ k * yp.coeff 0 = l * X₂ + ν then 1 else 0) +
      (if X₃ = k * α ∧ k * yp.coeff 0 = l * X₃ + ν then 1 else 0) := by
  obtain ⟨hs, G, hy, hG⟩ := hK
  set u := κ k * yp - κ l * (κ k * s) - κ ν
  set v := -(κ k * yp) - κ l * (κ k * s) - κ ν
  have hsn : NN s := by rw [hs]; exact nn_add (nn_C α) nn_T
  have hyn : NN yp := by rw [hy]; exact nn_ofPS G
  have hun : NN u := nn_sub (nn_sub (nn_mul (nn_C k) hyn) (nn_mul (nn_C l) (nn_mul (nn_C k) hsn)))
    (nn_C ν)
  have hvn : NN v := nn_sub (nn_sub (nn_neg (nn_mul (nn_C k) hyn))
    (nn_mul (nn_C l) (nn_mul (nn_C k) hsn))) (nn_C ν)
  have hs0 : s.coeff 0 = α := by
    rw [hs, HahnSeries.coeff_add, lC, T_eq, HahnSeries.coeff_single, HahnSeries.coeff_single]
    simp
  have hy0 : yp.coeff 0 ≠ 0 := by rw [hy, ofPS_coeff_zero]; exact hG
  have hu0 : u.coeff 0 = k * yp.coeff 0 - l * (k * α) - ν := by
    simp only [u, HahnSeries.coeff_sub, coeff_lC_mul, hs0, coeff_lC_zero]
  have hv0 : v.coeff 0 = -(k * yp.coeff 0) - l * (k * α) - ν := by
    simp only [v, HahnSeries.coeff_sub, HahnSeries.coeff_neg, coeff_lC_mul, hs0, coeff_lC_zero]
  have hfac : ∀ X₀ : C, (κ k * s - κ X₀).order = if X₀ = k * α then 1 else 0 := fun X₀ => by
    rw [hs]; exact vert1 hk
  have hfac0 : ∀ X₀ : C, κ k * s - κ X₀ ≠ 0 := fun X₀ h0 => by
    have := congrArg (fun f : LaurentSeries C => f.coeff 1) h0
    simp only [hs, HahnSeries.coeff_sub, coeff_lC_mul, HahnSeries.coeff_add, lC, T_eq,
      HahnSeries.coeff_single, HahnSeries.coeff_zero] at this
    simp at this; exact hk this
  have hR0 : (κ k * s - κ X₁) * (κ k * s - κ X₂) * (κ k * s - κ X₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hfac0 _) (hfac0 _)) (hfac0 _)
  have huv0 : u * v ≠ 0 := by rw [hp]; exact neg_ne_zero.mpr hR0
  have hu : u ≠ 0 := left_ne_zero_of_mul huv0
  have hv : v ≠ 0 := right_ne_zero_of_mul huv0
  have hsum : u.order + v.order =
      (if X₁ = k * α then 1 else 0) + (if X₂ = k * α then 1 else 0) +
        (if X₃ = k * α then 1 else 0) := by
    rw [← HahnSeries.order_mul hu hv, hp, HahnSeries.order_neg,
      HahnSeries.order_mul (mul_ne_zero (hfac0 _) (hfac0 _)) (hfac0 _),
      HahnSeries.order_mul (hfac0 _) (hfac0 _), hfac, hfac, hfac]
  by_cases hc : u.coeff 0 = 0
  · have hv0' : v.coeff 0 ≠ 0 := by
      rw [hv0]; intro h; rw [hu0] at hc
      exact hy0 (by have : 2 * k * yp.coeff 0 = 0 := by linear_combination hc - h
                    simpa [hk] using this)
    rw [order_zero_of_nn hvn hv0', add_zero] at hsum
    rw [hsum]
    have hl : k * yp.coeff 0 = l * (k * α) + ν := by rw [hu0] at hc; linear_combination hc
    rw [ind_line hl X₁, ind_line hl X₂, ind_line hl X₃]
  · rw [order_zero_of_nn hun hc]
    have hne : ∀ X : C, ¬ (X = k * α ∧ k * yp.coeff 0 = l * X + ν) := by
      rintro X ⟨rfl, h⟩; apply hc; rw [hu0, h]; ring
    simp [hne]

lemma sq2_coeff_even (f : LaurentSeries C) (m : ℤ) : (sq2 f).coeff (2 * m) = f.coeff m := by
  change (HahnSeries.embDomain _ f).coeff (2 * m) = _
  rw [show 2 * m = (⟨⟨AddMonoidHom.mulLeft (2 : ℤ), mul_right_injective₀ two_ne_zero⟩,
    fun {a b} => by simp only [Function.Embedding.coeFn_mk, AddMonoidHom.coe_mulLeft]; omega⟩ :
      ℤ ↪o ℤ) m from rfl, HahnSeries.embDomain_coeff]

/-- Kind 2 (ramified): the line and its conjugate have the same order (an even part plus an odd
part), so the line's order is half the cubic's. -/
theorem line2 {α : C} (hk : k ≠ 0) (hK : Kind2 s yp α) (hp : LineProd k l ν X₁ X₂ X₃ s yp) :
    (κ k * yp - κ l * (κ k * s) - κ ν).order =
      (if X₁ = k * α ∧ k * yp.coeff 0 = l * X₁ + ν then 1 else 0) +
      (if X₂ = k * α ∧ k * yp.coeff 0 = l * X₂ + ν then 1 else 0) +
      (if X₃ = k * α ∧ k * yp.coeff 0 = l * X₃ + ν then 1 else 0) := by
  obtain ⟨hs, G, hy⟩ := hK
  set u := κ k * yp - κ l * (κ k * s) - κ ν
  set v := -(κ k * yp) - κ l * (κ k * s) - κ ν
  have hsn : NN s := by rw [hs]; exact nn_sq2 (nn_add (nn_C α) nn_T)
  have hyn : NN yp := by rw [hy]; exact nn_mul nn_T (nn_sq2 (nn_ofPS G))
  have hun : NN u := nn_sub (nn_sub (nn_mul (nn_C k) hyn) (nn_mul (nn_C l) (nn_mul (nn_C k) hsn)))
    (nn_C ν)
  have hy0 : yp.coeff 0 = 0 := by
    rw [hy, coeff_T_mul]; exact nn_sq2 (nn_ofPS G) (0 - 1) (by norm_num)
  have hs0 : s.coeff 0 = α := by rw [hs, sq2_shift]; simp [HahnSeries.coeff_single]
  -- parity: `s`, constants even; `yp` odd
  have hse : ∀ n : ℤ, Odd n → s.coeff n = 0 := fun n hn => by rw [hs]; exact sq2_coeff_odd _ hn
  have hyo : ∀ n : ℤ, Even n → yp.coeff n = 0 := fun n hn => by
    rw [hy, coeff_T_mul]; exact sq2_coeff_odd _ (by rcases hn with ⟨m, rfl⟩; exact ⟨m - 1, by ring⟩)
  have hcn : ∀ (a : C) (n : ℤ), Odd n → (κ a).coeff n = 0 := fun a n hn => by
    rw [lC, HahnSeries.coeff_single, if_neg]; rintro rfl; simp at hn
  have huv : u.order = v.order := by
    apply order_congr
    intro n
    rcases Int.even_or_odd n with hn | hn
    · simp only [u, v, HahnSeries.coeff_sub, HahnSeries.coeff_neg, coeff_lC_mul, hyo n hn]
      simp
    · simp only [u, v, HahnSeries.coeff_sub, HahnSeries.coeff_neg, coeff_lC_mul, hse n hn,
        hcn _ n hn]
      simp [hk]
  have hfac : ∀ X₀ : C, (κ k * s - κ X₀).order = if X₀ = k * α then 2 else 0 := fun X₀ => by
    rw [hs]; exact vert2 hk
  have hfac0 : ∀ X₀ : C, κ k * s - κ X₀ ≠ 0 := fun X₀ h0 => by
    rw [hs, sq2_shift] at h0
    have := congrArg (fun f : LaurentSeries C => f.coeff 2) h0
    simp only [HahnSeries.coeff_sub, coeff_lC_mul, HahnSeries.coeff_add, lC,
      HahnSeries.coeff_single, HahnSeries.coeff_zero] at this
    simp at this; exact hk this
  have hR0 : (κ k * s - κ X₁) * (κ k * s - κ X₂) * (κ k * s - κ X₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hfac0 _) (hfac0 _)) (hfac0 _)
  have huv0 : u * v ≠ 0 := by rw [hp]; exact neg_ne_zero.mpr hR0
  have hu : u ≠ 0 := left_ne_zero_of_mul huv0
  have hv : v ≠ 0 := right_ne_zero_of_mul huv0
  have hsum : u.order + v.order =
      (if X₁ = k * α then 2 else 0) + (if X₂ = k * α then 2 else 0) +
        (if X₃ = k * α then 2 else 0) := by
    rw [← HahnSeries.order_mul hu hv, hp, HahnSeries.order_neg,
      HahnSeries.order_mul (mul_ne_zero (hfac0 _) (hfac0 _)) (hfac0 _),
      HahnSeries.order_mul (hfac0 _) (hfac0 _), hfac, hfac, hfac]
  have hu2 : u.order = (if X₁ = k * α then 1 else 0) + (if X₂ = k * α then 1 else 0) +
      (if X₃ = k * α then 1 else 0) := by
    rw [← huv] at hsum
    split_ifs at hsum ⊢ <;> omega
  have hu0 : u.coeff 0 = k * yp.coeff 0 - l * (k * α) - ν := by
    simp only [u, HahnSeries.coeff_sub, coeff_lC_mul, hs0, coeff_lC_zero]
  by_cases hc : u.coeff 0 = 0
  · have hl : k * yp.coeff 0 = l * (k * α) + ν := by rw [hu0] at hc; linear_combination hc
    rw [hu2, ind_line hl X₁, ind_line hl X₂, ind_line hl X₃]
  · rw [order_zero_of_nn hun hc] at hu2
    have h1 : ¬ X₁ = k * α := fun h => by rw [if_pos h] at hu2; split_ifs at hu2 <;> omega
    have h2 : ¬ X₂ = k * α := fun h => by rw [if_pos h] at hu2; split_ifs at hu2 <;> omega
    have h3 : ¬ X₃ = k * α := fun h => by rw [if_pos h] at hu2; split_ifs at hu2 <;> omega
    rw [order_zero_of_nn hun hc]
    simp [h1, h2, h3]

/-- Kind 3 (`∞`): the line has order `−3`. -/
theorem line3 (hk : k ≠ 0) (hK : Kind3 s yp) :
    (κ k * yp - κ l * (κ k * s) - κ ν).order = -3 := by
  obtain ⟨hs, G, hy, hG⟩ := hK
  have hTi : (T⁻¹ : LaurentSeries C) ^ 3 = single (-3) 1 := by
    rw [T_inv_pow_eq]; rfl
  have hc : ∀ n : ℤ, (κ k * yp - κ l * (κ k * s) - κ ν).coeff n =
      k * (sq2 (ofPowerSeries ℤ C G)).coeff (n + 3) - l * (k * (single (-2) (1 : C)).coeff n) -
        (single 0 ν).coeff n := fun n => by
    simp only [HahnSeries.coeff_sub, coeff_lC_mul, hy, hs, sq2_T_inv, hTi]
    have := HahnSeries.coeff_single_mul_add (r := (1 : C)) (x := sq2 (ofPowerSeries ℤ C G))
      (a := n + 3) (b := -3)
    rw [show n + 3 + -3 = n by ring, one_mul] at this
    rw [this, lC]
  apply order_eq_of
  · rw [hc, show (-3 : ℤ) + 3 = 2 * 0 by norm_num, sq2_coeff_even, ofPS_coeff_zero]
    simp [hk, hG, HahnSeries.coeff_single]
  · intro n hn
    rw [hc, nn_sq2 (nn_ofPS G) (n + 3) (by omega)]
    simp [HahnSeries.coeff_single, show n ≠ -2 by omega, show n ≠ 0 by omega]

end Line

end Risch.Tor.AJ

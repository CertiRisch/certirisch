import Risch.Tor.AJ.Core

/-!
# Abel–Jacobi, one direction (ADR 0020, U6; route (B))

If `w ≠ 0` has order `m·nᵢ` at `(aᵢ, bᵢ)`, `−m·nᵢ` at `(aᵢ, −bᵢ)` (the `aᵢ` distinct) and `0` at
every other used place, then `m·Σᵢ 2nᵢ·ψ(aᵢ, bᵢ) = O` (`abel_jacobi`):
* `div w = Σ m nᵢ([Pᵢ] − [−Pᵢ])` with `Pᵢ = ψ(aᵢ, bᵢ)` (`hasDiv_w`);
* the verticals turn it into `Σ 2m nᵢ([Pᵢ] − [O])`, and the group-law steps into
  `[S] − [O]` with `S = Σ 2m nᵢ Pᵢ`;
* `L(O) = C` (`no_simple_pole`) forces `S = O`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Tor.AJ Polynomial Laurent HahnSeries
  WeierstrassCurve
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

namespace AJ

local notation "κ" => algebraMap C (LaurentSeries C)

variable {inp : HypInput} {c : HypCert} {hc : checkCurve inp c = true}

lemma coeff_shift0 (a : C) : (κ a + T).coeff 0 = a := by
  simp [lC, T_eq]
lemma coeff_shift1 (a : C) : (κ a + T).coeff 1 = 1 := by
  simp [lC, T_eq]
lemma coeff_shiftm2 (a : C) : (κ a + T).coeff (-2) = 0 := by
  simp [lC, T_eq]

/-- A used place with `s = a + t` is `place1 a` or its sign change. -/
lemma used_of_s (h3 : pdeg inp.P = 3) {q : Place inp C} (hq : IsUsed hc q) {a : C}
    (hs : q.s = κ a + T) :
    ∃ hα : (Pk (C := C) inp).eval a ≠ 0, q = place1 hc a hα ∨ q = (place1 hc a hα).neg := by
  have hexp : ∀ p : Place inp C, IsExplicit hc p → p.s = κ a + T →
      ∃ hα : (Pk (C := C) inp).eval a ≠ 0, p = place1 hc a hα := by
    rintro p (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ | ⟨-, rfl⟩ | ⟨he, -, -, -⟩) hps
    · have h0 := congrArg (fun f : LaurentSeries C => f.coeff 0) hps
      change (κ α + T).coeff 0 = _ at h0
      rw [coeff_shift0, coeff_shift0] at h0
      subst h0; exact ⟨hα, rfl⟩
    · have h1 := congrArg (fun f : LaurentSeries C => f.coeff 1) hps
      change (sq2 (κ α + T)).coeff 1 = _ at h1
      rw [sq2_coeff_odd _ (by decide), coeff_shift1] at h1; exact absurd h1 zero_ne_one
    · have h1 := congrArg (fun f : LaurentSeries C => f.coeff (-2)) hps
      change (sq2 (T⁻¹ : LaurentSeries C)).coeff (-2) = _ at h1
      rw [sq2_T_inv, coeff_shiftm2, HahnSeries.coeff_single, ite_eq_left rfl] at h1
      exact absurd h1 one_ne_zero
    · exfalso; rw [h3] at he; exact absurd he (by decide)
  rcases hq with hq | ⟨p, hp, rfl⟩
  · obtain ⟨hα, rfl⟩ := hexp q hq hs; exact ⟨hα, Or.inl rfl⟩
  · obtain ⟨hα, rfl⟩ := hexp p hp hs; exact ⟨hα, Or.inr rfl⟩

/-- A list sum where only the entry with key `x.1` contributes (keys distinct). -/
lemma sum_single_key {α β : Type*} (l : List (α × β)) (hnd : (l.map (·.1)).Nodup)
    {x : α × β} (hx : x ∈ l) (F : α × β → ℤ) (hF : ∀ y ∈ l, y.1 ≠ x.1 → F y = 0) :
    (l.map F).sum = F x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have : (ys.map F).sum = 0 := by
        rw [List.sum_eq_zero]
        intro z hz
        obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hz
        exact hF y' (List.mem_cons_of_mem _ hy') (fun h => hnd.1 (h ▸ List.mem_map_of_mem hy'))
      rw [this, add_zero]
    · have hy : y.1 ≠ x.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx')
      rw [hF y (List.mem_cons_self ..) hy, zero_add]
      exact ih hnd.2 hx' (fun z hz => hF z (List.mem_cons_of_mem _ hz))

lemma sum_apply_list {α : Type*} (l : List α) (F : α → Option (C × C) → ℤ) (r : Option (C × C)) :
    (l.map F).sum r = (l.map fun x => F x r).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

end AJ

namespace AJ

variable {inp : HypInput} {c : HypCert} {hc : checkCurve inp c = true}
  {R : HypRealization inp C L}

lemma hasDiv_prod {α : Type*} (l : List α) (f : α → L) (D : α → Option (C × C) → ℤ)
    (h : ∀ x ∈ l, HasDiv hc R (f x) (D x)) : HasDiv hc R (l.map f).prod (l.map D).sum := by
  induction l with
  | nil => simpa using hasDiv_one
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact hasDiv_mul (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma sum3 {α : Type*} (l : List α) (f g h : α → ℤ) :
    (l.map f).sum + (l.map g).sum - (l.map h).sum = (l.map fun x => f x + g x - h x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

lemma sum3' {α : Type*} (l : List α) (f g h : α → ℤ) (a b : ℤ) :
    (l.map f).sum + (l.map g).sum - (a + (l.map h).sum - b) =
      (l.map fun x => f x + g x - h x).sum - a + b := by
  rw [← sum3]; ring

lemma isElliptic_WC (hc : checkCurve inp c = true) (h3 : pdeg inp.P = 3) :
    (WC inp C).IsElliptic := by
  let c' : TorCert := ⟨c, 0, 0, 0, [], 0, ⟨0, 0, 0⟩⟩
  have hΔ := (model_spec (inp := inp) (c := c') (by simp [checkTorCurve, c', hc, h3]) C).1
  exact ⟨by
    rw [WC, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (isUnit_iff_ne_zero.mpr hΔ).map _⟩

lemma eqn_pt (h3 : pdeg inp.P = 3) {a b : C} (hb : b ^ 2 = (Pk (C := C) inp).eval a) :
    (kk inp * b) ^ 2 = (kk inp * a) ^ 3 + A2 inp * (kk inp * a) ^ 2 + A4 inp * (kk inp * a) +
      A6 inp := by
  have := model_cubic (C := C) (inp := inp) (A := C) a
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
  rw [this, mul_pow, hb, Pk_cubic h3]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]

lemma nonsingular_pt (hc : checkCurve inp c = true) (h3 : pdeg inp.P = 3) {x y : C}
    (h : y ^ 2 = x ^ 3 + A2 inp * x ^ 2 + A4 inp * x + A6 inp) :
    (WC inp C).toAffine.Nonsingular x y := by
  have := isElliptic_WC (C := C) hc h3
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  simp only [WC_a₁, WC_a₃, WC_a₂, WC_a₄, WC_a₆]
  linear_combination h

lemma cd_mkPt (hc : checkCurve inp c = true) (h3 : pdeg inp.P = 3) {x y : C}
    (h : y ^ 2 = x ^ 3 + A2 inp * x ^ 2 + A4 inp * x + A6 inp) :
    cd (mkPt (WC inp C) x y) = some (x, y) := by
  rw [mkPt, dite_eq_left (nonsingular_pt hc h3 h)]; rfl

end AJ

namespace AJ

open Classical

variable {inp : HypInput} {c : HypCert} {hc : checkCurve inp c = true}
  {R : HypRealization inp C L}

local notation "κ" => algebraMap C (LaurentSeries C)

/-- The divisor of `w`, `Σᵢ m nᵢ([Pᵢ] − [−Pᵢ])`, from U6's hypotheses. -/
theorem hasDiv_w (h3 : pdeg inp.P = 3) (pts : List (C × C × ℤ))
    (hpts : ∀ q ∈ pts, q.2.1 ^ 2 = Polynomial.eval q.1 (Pk (C := C) inp) ∧ q.2.1 ≠ 0)
    (hnd : (pts.map (·.1)).Nodup)
    {m : ℕ} {w : L} (hw : w ≠ 0)
    (hord : ∀ q ∈ pts, ordAt hc R q.1 q.2.1 w = m * q.2.2 ∧ ordAt hc R q.1 (-q.2.1) w = -(m * q.2.2))
    (hrest : ∀ q : Place inp C, IsUsed hc q →
      (∀ r ∈ pts, q.s ≠ algebraMap C (LaurentSeries C) r.1 + T) → (q.phi hc R w).order = 0) :
    HasDiv hc R w (pts.map fun q => ((m : ℤ) * q.2.2) •
      (δ (some (kk inp * q.1, kk inp * q.2.1)) - δ (some (kk inp * q.1, -(kk inp * q.2.1))))).sum := by
  have hk := kk_ne_zero (C := C) h3
  refine ⟨hw, fun qq hqq => ?_⟩
  rw [sum_apply_list]
  by_cases hs : ∃ q ∈ pts, qq.s = κ q.1 + T
  · obtain ⟨q, hq, hsq⟩ := hs
    obtain ⟨hb2, hb0⟩ := hpts q hq
    obtain ⟨hα, hqq'⟩ := used_of_s h3 hqq hsq
    have hsn : NN qq.s := by rw [hsq]; exact nn_add (nn_C _) nn_T
    have hK : Kind1 qq.s qq.yp q.1 := by
      rcases hqq' with rfl | rfl
      · exact ⟨rfl, _, rfl, sqrtPS_constantCoeff _ _⟩
      · exact kind1_neg ⟨rfl, _, rfl, sqrtPS_constantCoeff _ _⟩
    set y0 := qq.yp.coeff 0
    have hptc : ptc inp qq = some (kk inp * q.1, kk inp * y0) := by
      rw [ptc, ite_eq_right (order_nonneg_of_nn hsn), hsq, coeff_shift0]
    have hy : y0 = q.2.1 ∨ y0 = -q.2.1 := by
      have e0 := place_eqn0 hc h3 hsn (kind1_nn hK).2
      rw [hsq, coeff_shift0, ← eqn_pt h3 hb2] at e0
      have : (kk inp) ^ 2 * ((y0 - q.2.1) * (y0 + q.2.1)) = 0 := by linear_combination e0
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hk
      rcases mul_eq_zero.mp h with h | h
      · left; linear_combination h
      · right; linear_combination h
    rw [hptc, sum_single_key pts hnd hq _ (fun y _ hy1 => by
      have : kk inp * y.1 ≠ kk inp * q.1 := fun h => hy1 (mul_left_cancel₀ hk h)
      simp [δ_some, this])]
    simp only [Pi.smul_apply, Pi.sub_apply, δ_some, true_and, smul_eq_mul]
    have hkb : kk inp * q.2.1 ≠ 0 := mul_ne_zero hk hb0
    have hkb' : ¬ (-(kk inp * q.2.1) = kk inp * q.2.1) := fun h => hkb (by linear_combination -h / 2)
    have hkb'' : ¬ (kk inp * q.2.1 = -(kk inp * q.2.1)) := fun h => hkb (by linear_combination h / 2)
    -- the order of `w` at `qq` is the matching `ordAt`
    set r0 := PowerSeries.constantCoeff (sqrtPS ((taylor q.1 (Pk (C := C) inp) : C[X]) :
      PowerSeries C) (by rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα))
    have hmatch : ∀ b' : C, b' ≠ 0 → y0 = b' → (qq.phi hc R w).order = ordAt hc R q.1 b' w := by
      intro b' hb' hyb
      unfold ordAt
      rw [dite_eq_left hα]
      have hy1 : (place1 hc q.1 hα).yp.coeff 0 = r0 := ofPS_coeff_zero _
      rcases hqq' with rfl | rfl
      · have : r0 = b' := by rw [← hy1]; exact hyb
        rw [ite_eq_left this]
      · have hyn : y0 = -r0 := by
          change (-(place1 hc q.1 hα).yp).coeff 0 = -r0
          rw [HahnSeries.coeff_neg, hy1]
        have : ¬ r0 = b' := fun h => hb' (by linear_combination (hyb.symm.trans hyn - h) / 2 + h - h)
        rw [ite_eq_right this]
    have hbn : -q.2.1 ≠ 0 := neg_ne_zero.mpr hb0
    rcases hy with hy | hy
    · rw [hmatch _ hb0 hy, (hord q hq).1, hy, ite_eq_left rfl, ite_eq_right hkb']; ring
    · rw [hmatch _ hbn hy, (hord q hq).2, hy, mul_neg, ite_eq_right hkb'', ite_eq_left rfl]
      ring
  · push Not at hs
    rw [hrest qq hqq hs, List.sum_eq_zero]
    intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    have hb0 := (hpts q hq).2
    have hkb : kk inp * q.2.1 ≠ 0 := mul_ne_zero hk hb0
    rcases used_kind hc h3 hqq with ⟨α, hK⟩ | ⟨α, hK⟩ | hK
    · rw [ptc_kind1 hK]
      have hne : ¬ (kk inp * q.1 = kk inp * α) := fun h => by
        apply hs q hq; rw [hK.1, mul_left_cancel₀ hk h]
      simp [δ_some, hne]
    · rw [ptc_kind2 hK, kind2_y0 hK, mul_zero]
      simp [δ_some, hkb, neg_eq_zero]
    · rw [ptc_kind3 hK]; simp [δ]

end AJ

section U6

open Classical

/-- **U6 (Abel–Jacobi, one direction; AEC III.3.5; guarded by T2).** In a realization over `C`:
if `w ≠ 0` has order `m·nᵢ` at `(aᵢ, bᵢ)`, `−m·nᵢ` at `(aᵢ, −bᵢ)` and `0` at every other place,
then `m·Σᵢ 2nᵢ·ψ(aᵢ, bᵢ) = O` on the model over `C`. The `aᵢ` are distinct (`hnd`; amended
during the build, 2026-11-11: without it the statement is false). -/
theorem abel_jacobi {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (h3 : pdeg inp.P = 3) (R : HypRealization inp C L)
    (pts : List (C × C × ℤ))
    (hpts : ∀ q ∈ pts, q.2.1 ^ 2 = Polynomial.eval q.1 (Pk (C := C) inp) ∧ q.2.1 ≠ 0)
    (hnd : (pts.map (·.1)).Nodup)
    {m : ℕ} {w : L} (hw : w ≠ 0)
    (hord : ∀ q ∈ pts, ordAt hc R q.1 q.2.1 w = m * q.2.2 ∧ ordAt hc R q.1 (-q.2.1) w = -(m * q.2.2))
    (hrest : ∀ q : Place inp C, IsUsed hc q →
      (∀ r ∈ pts, q.s ≠ algebraMap C (LaurentSeries C) r.1 + T) → (q.phi hc R w).order = 0) :
    m • (pts.map fun q => (2 * q.2.2) • mkPt ((model inp.P).toW.baseChange C)
        ((model inp.P).c₃ * q.1) ((model inp.P).c₃ * q.2.1)).sum = 0 := by
  have hk := kk_ne_zero (C := C) h3
  have heq : ∀ q ∈ pts, (kk inp * q.2.1) ^ 2 = (kk inp * q.1) ^ 3 + A2 inp * (kk inp * q.1) ^ 2 +
      A4 inp * (kk inp * q.1) + A6 inp := fun q hq => eqn_pt h3 (hpts q hq).1
  have hDw := hasDiv_w (hc := hc) (R := R) h3 pts hpts hnd hw hord hrest
  have hVV := hasDiv_prod (hc := hc) (R := R) pts
    (fun q => (Xf inp R - algebraMap C L (kk inp * q.1)) ^ ((m : ℤ) * q.2.2))
    (fun q => ((m : ℤ) * q.2.2) • (δ (some (kk inp * q.1, kk inp * q.2.1)) +
      δ (some (kk inp * q.1, -(kk inp * q.2.1))) - 2 • δ none))
    (fun q hq => hasDiv_zpow (hasDiv_vert h3 (heq q hq)) _)
  set Ls := pts.map fun q => (mkPt (WC inp C) (kk inp * q.1) (kk inp * q.2.1), 2 * (m : ℤ) * q.2.2)
  obtain ⟨G, hG⟩ := list_rel hc R h3 Ls 0
  set S := (Ls.map fun p => p.2 • p.1).sum with hSd
  have hh := hasDiv_div (hasDiv_mul hDw hVV) hG
  rw [zero_add, cd_zero] at hh
  have hLs : (Ls.map fun p => p.2 • (δ (cd p.1) - δ none)).sum =
      (pts.map fun q => (2 * (m : ℤ) * q.2.2) •
        (δ (some (kk inp * q.1, kk inp * q.2.1)) - δ none)).sum := by
    simp only [Ls, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q hq
    simp only [Function.comp_apply, cd_mkPt hc h3 (heq q hq)]
  rw [hLs] at hh
  have hh' : HasDiv hc R _ (δ (cd S) - δ none) := hasDiv_congr hh (by
    funext r
    simp only [Pi.add_apply, Pi.sub_apply, sum_apply_list]
    rw [sum3', List.sum_eq_zero (fun z hz => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hz
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring)]
    ring)
  -- `S = O`
  have hS : S = 0 := by
    by_contra hS
    rcases hSe : S with _ | ⟨x, y, hxy⟩
    · exact hS (by rw [hSe, Affine.Point.zero_def])
    rw [hSe] at hh'
    exact no_simple_pole h3 hh' (fun p => by simp [cd, δ]; split_ifs <;> simp)
      (by simp [cd, δ])
  -- `S = m • Σ 2nᵢ Pᵢ`
  rw [hSd] at hS
  simp only [Ls, List.map_map] at hS
  rw [← hS, List.smul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]
  rw [← natCast_zsmul, smul_smul]
  congr 1
  ring

end U6

end Risch.Tor

import Risch.AlgC.M3.ResInfAt3
import Risch.GCInt.Nil
import Risch.AlgC.M1.ResInf
import Risch.AlgC.M3.ResRoot3

/-!
# ADR 0060 stage S4: M3-S9 `holo3_holomorphic`, verbatim

Every `holoIdx` differential `xⁱy^{−j}dx` is holomorphic at every `DPlace` of a realization of a K1 curve
(`holo_order`): where `x` has no pole, `T` squarefree gives `n·ord y ≤ ord w + 1` (GI2's `order_aeval_le`,
`w = ld(φ x)` from `x′ = 1`), and `j < n`; at a pole of `x` of order `E`, `n·ord y = −E·deg T`, `ord w = −E − 1`,
and `n·i + n + 1 ≤ j·deg T` makes the integer `−E(i+1) − j·ord y` positive. A place that sees nothing of the
curve is covered: `φ` is any ring hom, and only `ld(φ x) = w ≠ 0` is used.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField
open scoped Differential

set_option quotPrecheck false in
local notation "tp" => CompPoly.CPolynomial.toPoly

section Holo

open Polynomial Risch.GCInt Risch.Hyp.Laurent

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] {inp : AlgInput}

/-- Membership in `holoIdx`: `1 ≤ j < n`, `n·i + n + 1 ≤ j·d`. -/
lemma holoIdx_mem {n d i j : ℕ} (h : (i, j) ∈ holoIdx n d) : 1 ≤ j ∧ j < n ∧ n * i + n + 1 ≤ j * d := by
  simp only [holoIdx, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨j', hj', i', -, hi'⟩ := h
  split_ifs at hi' with hc
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    exact ⟨by omega, by omega, hc⟩

lemma order_div_mul {a b c : LaurentSeries Ck} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b * c).order = a.order - b.order + c.order := by
  have hbi : b⁻¹ ≠ 0 := inv_ne_zero hb
  have hinv : b⁻¹.order = -b.order := by
    have := HahnSeries.order_mul hb hbi
    rw [mul_inv_cancel₀ hb, HahnSeries.order_one] at this; omega
  rw [div_eq_mul_inv, HahnSeries.order_mul (mul_ne_zero ha hbi) hc, HahnSeries.order_mul ha hbi, hinv]; ring

/-- **The order bound at one place** (cyclic-specific): on `yⁿ = T` with `T` squarefree, at every `DPlace`,
`ord(φ(xⁱ/yʲ)·w) ≥ 0` when `1 ≤ j < n` and `n·i + n + 1 ≤ j·deg T`. At a place where `x` has no pole, the
squarefree bound `n·ord y ≤ ord w + 1` (`order_aeval_le`); at a pole of `x` (`ord x = −E`), `n·ord y = −E·deg T`
and `ord w = −E − 1`. -/
theorem holo_order (R : AlgReal inp Ck L) (p : DPlace Ck L) (T : PQ) (hT : superF inp.C = some T)
    (hsq : Squarefree (tp T)) (i j : ℕ) (hj1 : 1 ≤ j) (hjn : j < inp.C.n)
    (hidx : inp.C.n * i + inp.C.n + 1 ≤ j * T.natDegree) :
    0 ≤ (p.φ (R.x ^ i / R.y ^ j) * p.w).order := by
  set n := inp.C.n with hn
  set X := p.φ R.x with hX
  set Y := p.φ R.y with hY
  have hw : p.w = ld X := by
    have := p.deriv R.x
    rw [R.x_deriv, map_one, one_mul] at this; exact this.symm
  have hld : ld X ≠ 0 := by rw [← hw]; exact p.w_ne
  have hcurve : Y ^ n = aeval X (tp T) := by
    have h := y_pow3 hT R
    rw [AlgReal.vx, ← aeval_def] at h
    rw [hY, hX, ← map_pow, h, map_aeval_rat]
  obtain ⟨u, v, huv⟩ : ∃ u v : ℚ[X], u * tp T + v * derivative (tp T) = 1 :=
    (PerfectField.separable_iff_squarefree.2 hsq)
  have hT0 : aeval X (tp T) ≠ 0 := by
    intro h0
    have e := congrArg (aeval X) huv
    rw [map_add, map_mul, map_mul, h0, mul_zero, zero_add, map_one] at e
    have hl := ld_aeval (Ck := Ck) (tp T) X
    rw [h0] at hl
    have : ld (0 : LaurentSeries Ck) = 0 := map_zero _
    rw [this] at hl
    have hd' : aeval X (derivative (tp T)) ≠ 0 := right_ne_zero_of_mul_eq_one e
    exact hld ((mul_eq_zero.1 hl.symm).resolve_left hd')
  have hY0 : Y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hcurve; exact hT0 hcurve.symm
  have hX0 : X ≠ 0 := by
    intro h0; apply hld; rw [h0]; exact map_zero _
  have hYn : n * Y.order = (aeval X (tp T)).order := by
    rw [← hcurve, HahnSeries.order_pow]; simp
  rw [map_div₀, map_pow, map_pow, ← hX, ← hY, hw,
    order_div_mul (pow_ne_zero _ hX0) (pow_ne_zero _ hY0) hld, HahnSeries.order_pow, HahnSeries.order_pow]
  simp only [nsmul_eq_mul]
  have hn1 : j + 1 ≤ n := hjn
  by_cases hXn : 0 ≤ X.order
  · -- no pole of `x`
    have hNN : NN X := Or.inr hXn
    have hb := order_aeval_le huv hNN hT0 hld
    have hL0 := order_ld_nonneg hNN hld
    have hY0' : 0 ≤ Y.order := by
      rcases NN_aeval hNN (tp T) with h | h
      · exact absurd h hT0
      · have : (0 : ℤ) ≤ n * Y.order := by rw [hYn]; exact h
        by_contra hneg; push Not at hneg
        have : (n : ℤ) * Y.order < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < n by omega)) hneg
        linarith
    have hiX : (0 : ℤ) ≤ i * X.order := mul_nonneg (by positivity) hXn
    rcases eq_or_lt_of_le hY0' with h0 | hpos
    · rw [← h0, mul_zero, sub_zero]; linarith
    · have : (j : ℤ) * Y.order ≤ (ld X).order := by
        have h1 : ((j : ℤ) + 1) * Y.order ≤ n * Y.order :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn1) hY0'
        nlinarith
      linarith
  · -- a pole of `x`
    push Not at hXn
    have hd1 : 1 ≤ T.natDegree := by
      rcases Nat.eq_zero_or_pos T.natDegree with h | h
      · rw [h, mul_zero] at hidx; omega
      · exact h
    obtain ⟨-, hL⟩ := order_ld hX0 (by omega)
    have hTord : (aeval X (tp T)).order = X.order * T.natDegree := by
      have hq0 : (tp T).map (algebraMap ℚ Ck) ≠ 0 := by
        refine (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 ?_
        intro h0
        have := CPolynomial.natDegree_toPoly T
        rw [h0, natDegree_zero] at this; omega
      have hXo : X.orderTop = ((-(-X.order) : ℤ) : WithTop ℤ) := by
        rw [neg_neg]; exact (HahnSeries.order_eq_orderTop_of_ne_zero hX0).symm
      have h := Risch.AlgC.M1.orderTop_aeval_neg (by omega) hXo hq0
      have hmap : aeval X ((tp T).map (algebraMap ℚ Ck)) = aeval X (tp T) := by
        rw [aeval_def, aeval_def, eval₂_map]; congr 1; exact RingHom.ext_rat _ _
      rw [hmap, natDegree_map, ← HahnSeries.order_eq_orderTop_of_ne_zero hT0] at h
      have h' := WithTop.coe_injective h
      rw [h', CPolynomial.natDegree_toPoly]; ring
    rw [hTord] at hYn
    rw [hL]
    have key : (n : ℤ) * (X.order * (i + 1) - j * Y.order) =
        (-X.order) * ((j : ℤ) * T.natDegree - n * (i + 1)) := by linear_combination (-(j : ℤ)) * hYn
    have hc : (1 : ℤ) ≤ (j : ℤ) * T.natDegree - n * (i + 1) := by
      have : n * i + n + 1 ≤ j * T.natDegree := hidx
      zify at this; linarith
    have hpos : (1 : ℤ) ≤ (n : ℤ) * (X.order * (i + 1) - j * Y.order) := by
      rw [key]; nlinarith
    have hS : (1 : ℤ) ≤ X.order * (i + 1) - j * Y.order := by
      by_contra hlt; push Not at hlt
      have : (n : ℤ) * (X.order * (i + 1) - j * Y.order) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      omega
    linarith

end Holo

/-- **M3-S9. Every `holoIdx3` differential is holomorphic** in every realization of a K1 curve: at
every `DPlace`, `ord(xⁱ·y^{−j}) + ord(dx) ≥ 0` (`ord(dx)` read off the place's derivation factor). -/
theorem holo3_holomorphic {inp : AlgInput} (hk : kumSqf inp.C = true)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) (ij : ℕ × ℕ)
    (hij : ij ∈ holoIdx inp.C.n ((superF inp.C).getD 0).natDegree) :
    0 ≤ (p.φ (R.x ^ ij.1 / R.y ^ ij.2) * p.w).order := by
  classical
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hk
  rw [hT, Option.getD_some] at hij
  obtain ⟨i, j⟩ := ij
  obtain ⟨hj1, hjn, hidx⟩ := holoIdx_mem hij
  exact holo_order R p T hT hsq i j hj1 hjn hidx

end Risch.AlgC.M3

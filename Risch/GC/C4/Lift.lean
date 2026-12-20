import Risch.GC.C3.HermC
import Risch.GCInt5.Defs
import Risch.GC.C2.SupportC2
import Risch.K0.CompatPl
import Risch.AlgC.M4.P6.PrinColP

/-!
# ADR 0065 C6c-2's Newton lift of place witnesses, below C4 (§28.21, fix (a1))

`liftW1`, `liftWN` (C6c-2-D6c, signed off with C6c-2) and their spec (one Newton step keeps `checkPlaceK`, and names
the same place), moved verbatim from `Risch.GC.C6c.Defs` and `Risch.GC.C6c.PrinLift` so that C4's `readInfC` can lift
its place at infinity before reading (the lead's decision (a1), 2026-12-18). Names and namespace are unchanged.

New here: `liftU` (the lift as a record update, so that `μ`, `α`, `e`, `c` stay definitionally the witness's own),
`liftWN_eq_liftU`, and `eps_liftWN`: an expansion through any `ι : K(θ) → L` that reads the witness's `ys` and `z₀`
also reads the lifted witness's (the Newton value is the next coefficient).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

section Defs

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-- **C6c-2-D6c. One Newton step on a place witness** (generic; class P's `liftYs` for any checked witness):
`y_N := z₀`, `M := M + 1`, the next `z₀ = −[t^{M+1}] G′(t, 0)·dinv` (`G′` with `ys ++ [z₀]`; `[t^{M+1}] G′` is linear in
`Z` with slope `h′(z₀)`, so `dinv` is kept). -/
def liftW1 (D : Curve K) (w : Risch.GC.K.PlaceWK K W) : Risch.GC.K.PlaceWK K W :=
  let w1 : Risch.GC.K.PlaceWK K W := { w with ys := w.ys ++ [w.z0], M := w.M + 1 }
  let G := w1.G D (w1.M + 2)
  { w1 with z0 := nred w.μ (-(lget (G.getD 0 []) w1.M) * w.dinv) }

/-- `k` Newton steps. -/
def liftWN (D : Curve K) : Risch.GC.K.PlaceWK K W → ℕ → Risch.GC.K.PlaceWK K W
  | w, 0 => w
  | w, k + 1 => liftWN D (liftW1 D w) k

end Defs

/-! ## The algebra of one Newton step -/

section Newton

variable {k : Type*} [Field k]

local notation "cc" => (PowerSeries.constantCoeff : PowerSeries k →+* k)

lemma cc_eval (Ft : (PowerSeries k)[X]) (x : PowerSeries k) :
    cc (Ft.eval x) = (Ft.map cc).eval (cc x) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]

/-- **The Newton step, algebraically.** If `h = F̃ mod t` has the root `c`, then `F̃(c + tZ) = t·F̃₂(Z)` with
`F̃₂ mod t = a + h′(c)·Z`. -/
lemma newton_core (Ft : (PowerSeries k)[X]) (c : k) (hroot : (Ft.map cc).eval c = 0) :
    ∃ (Ft2 : (PowerSeries k)[X]) (a : k),
      Ft.comp (C (PowerSeries.C c) + C PowerSeries.X * X) = C PowerSeries.X * Ft2 ∧
      Ft2.map cc = C a + C ((derivative (Ft.map cc)).eval c) * X := by
  obtain ⟨q, hq⟩ := binomExpansion (Ft.map (C : PowerSeries k →+* (PowerSeries k)[X])) (C (PowerSeries.C c))
    (C PowerSeries.X * X)
  have h1 : (Ft.map (C : PowerSeries k →+* (PowerSeries k)[X])).eval (C (PowerSeries.C c) + C PowerSeries.X * X) =
      Ft.comp (C (PowerSeries.C c) + C PowerSeries.X * X) := by rw [Polynomial.eval_map]; rfl
  have h2 : (Ft.map (C : PowerSeries k →+* (PowerSeries k)[X])).eval (C (PowerSeries.C c)) = C (Ft.eval (PowerSeries.C c)) := by
    rw [Polynomial.eval_map_apply]
  have h3 : (derivative (Ft.map (C : PowerSeries k →+* (PowerSeries k)[X]))).eval (C (PowerSeries.C c)) =
      C ((derivative Ft).eval (PowerSeries.C c)) := by
    rw [derivative_map, Polynomial.eval_map_apply]
  have hc0 : cc (Ft.eval (PowerSeries.C c)) = 0 := by
    rw [cc_eval, PowerSeries.constantCoeff_C]; exact hroot
  obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.2 hc0
  rw [h1, h2, h3, hr] at hq
  refine ⟨C r + C ((derivative Ft).eval (PowerSeries.C c)) * X + q * C PowerSeries.X * X ^ 2, cc r, ?_, ?_⟩
  · rw [hq]; simp only [map_mul]; ring
  · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
      PowerSeries.constantCoeff_X, map_zero, mul_zero, zero_mul, add_zero]
    congr 2
    rw [cc_eval, PowerSeries.constantCoeff_C, derivative_map]

end Newton

/-! ## The Hensel conjuncts read through an approximation -/

section Hensel

variable {K : Type} [Field K] [DecidableEq K]

variable {μ : Poly K} (hμ : (tp μ).Monic) {T M : ℕ} (hMT : M < T) {G : SZ K}
  {P Fq : (PowerSeries (Risch.GC.K.Kμ μ))[X]} (hG : Risch.GC.K.ZApprox μ T G P) (hP : P = C (PowerSeries.X ^ M) * Fq)

include hMT hG hP in
lemma coeff_hZ (i : ℕ) : Risch.GC.K.ev μ (lget (G.map fun s => lget s M) i) = (Fq.map PowerSeries.constantCoeff).coeff i := by
  rw [Risch.GC.K.lget_map_lget, hG i M hMT, hP, Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    if_pos (le_refl M), Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_map]

include hMT hG hP in
lemma coeff_hZ_ge (i : ℕ) (hi : (G.map fun s => lget s M).length ≤ i) :
    (Fq.map PowerSeries.constantCoeff).coeff i = 0 := by
  rw [← coeff_hZ hMT hG hP i, Risch.GC.K.lget_eq_zero hi, map_zero]

include hMT hG hP in
/-- The computed `h(z)` is `(F̃ mod t)(z)`. -/
lemma ev_hv (z : Poly K) :
    Risch.GC.K.ev μ ((List.range (G.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G.map fun s => lget s M) i * z ^ i) 0) =
      (Fq.map PowerSeries.constantCoeff).eval (Risch.GC.K.ev μ z) := by
  rw [Risch.GC.K.eval_eq_sum_of_coeff _ _ (coeff_hZ_ge hMT hG hP), Risch.GC.K.foldl_add_range, zero_add,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, coeff_hZ hMT hG hP]

include hMT hG hP in
/-- The computed `h′(z)` is `(F̃ mod t)′(z)`. -/
lemma ev_hd (z : Poly K) :
    Risch.GC.K.ev μ ((List.range (G.map fun s => lget s M).length).foldl
      (fun a (i : ℕ) => a + pCK (i : K) * lget (G.map fun s => lget s M) i * z ^ (i - 1)) 0) =
      (derivative (Fq.map PowerSeries.constantCoeff)).eval (Risch.GC.K.ev μ z) := by
  rw [Risch.GC.K.derivative_eval_eq_sum_of_coeff _ _ (coeff_hZ_ge hMT hG hP), Risch.GC.K.foldl_add_range,
    zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, coeff_hZ hMT hG hP, Risch.GC.K.ev_pC, map_natCast]
  ring

include hμ hMT hG hP in
/-- The coefficients below `M` vanish. -/
lemma low_of_factor : ∀ s ∈ G, ∀ j < M, nred μ (lget s j) = 0 := by
  intro s hs j hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have hz : zget G i = G[i] := by
    simp only [zget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [← Risch.GC.K.ev_nred_eq_zero hμ, Risch.GC.K.ev_nred hμ, ← hz, hG i j (by omega), hP,
    Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

include hμ in
lemma nred_eq_one_of_ev {q1 a : Poly K} (hq1 : nred μ q1 = 1) (ha : Risch.GC.K.ev μ a = 1) : nred μ a = 1 := by
  have h1 : Risch.GC.K.ev μ q1 = 1 := by rw [← Risch.GC.K.ev_nred hμ, hq1, map_one]
  rw [← hq1]
  exact Risch.AlgC.M4.P6.nred_eq_of_ev' hμ (by rw [ha, h1])

end Hensel

/-! ## Readings at two precisions of the same series -/

section Transfer

variable {K : Type} [Field K] [DecidableEq K] {μ : Poly K} (hμ : (tp μ).Monic)

include hμ in
/-- A `sord` reading below both precisions is read again by any other approximation of the same series. -/
lemma sord_eq_transfer {s s' : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)} {L L' T T' : ℕ}
    (h : Risch.GC.K.Approx μ L s S) (h' : Risch.GC.K.Approx μ L' s' S) (hL : sord μ T s < L)
    (hT : sord μ T s < T) (hL' : sord μ T s < L') (hT' : sord μ T s < T') : sord μ T' s' = sord μ T s := by
  obtain ⟨h0, h1⟩ := Risch.GC.K.sord_approx (T := T) hμ h
  obtain ⟨h0', h1'⟩ := Risch.GC.K.sord_approx (T := T') hμ h'
  rcases lt_trichotomy (sord μ T' s') (sord μ T s) with hlt | heq | hgt
  · exact absurd (h0 _ hlt (by omega)) (h1' (by omega) (by omega))
  · exact heq
  · exact absurd (h0' _ hgt hL') (h1 hT hL)

include hμ in
/-- A vanishing range below both precisions is read again. -/
lemma lt_sord_transfer {s s' : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)} {L L' T T' j : ℕ}
    (h : Risch.GC.K.Approx μ L s S) (h' : Risch.GC.K.Approx μ L' s' S) (hj : j < sord μ T s) (hjL : j < L)
    (hjL' : j < L') (hjT' : j < T') : j < sord μ T' s' := by
  obtain ⟨h0, -⟩ := Risch.GC.K.sord_approx (T := T) hμ h
  obtain ⟨-, h1'⟩ := Risch.GC.K.sord_approx (T := T') hμ h'
  by_contra hc
  exact h1' (by omega) (by omega) (h0 _ (by omega) (by omega))

include hμ in
lemma nred_sub_eq_zero_transfer {a b a' b' : Poly K} (ha : Risch.GC.K.ev μ a' = Risch.GC.K.ev μ a)
    (hb : Risch.GC.K.ev μ b' = Risch.GC.K.ev μ b) (h : nred μ (a - pXK * b) = 0) : nred μ (a' - pXK * b') = 0 := by
  rw [← Risch.GC.K.ev_nred_eq_zero hμ, Risch.GC.K.ev_nred hμ] at h ⊢
  rw [map_sub, map_mul, ha, hb]
  rwa [map_sub, map_mul] at h

end Transfer

/-! ## One step on a witness -/

section Step

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

open Risch.GC.K in
/-- The witness before its new `z₀`. -/
abbrev preLift (w : PlaceWK K W) : PlaceWK K W := { w with ys := w.ys ++ [w.z0], M := w.M + 1 }

variable (D : Curve K) (w : Risch.GC.K.PlaceWK K W)

@[simp] lemma liftW1_ys : (liftW1 D w).ys = w.ys ++ [w.z0] := rfl
@[simp] lemma liftW1_M : (liftW1 D w).M = w.M + 1 := rfl
@[simp] lemma liftW1_μ : (liftW1 D w).μ = w.μ := rfl
@[simp] lemma liftW1_α : (liftW1 D w).α = w.α := rfl
@[simp] lemma liftW1_e : (liftW1 D w).e = w.e := rfl
@[simp] lemma liftW1_c : (liftW1 D w).c = w.c := rfl
@[simp] lemma liftW1_cinv : (liftW1 D w).cinv = w.cinv := rfl
@[simp] lemma liftW1_dinv : (liftW1 D w).dinv = w.dinv := rfl
@[simp] lemma liftW1_unif : (liftW1 D w).unif = w.unif := rfl
@[simp] lemma liftW1_resgen : (liftW1 D w).resgen = w.resgen := rfl
@[simp] lemma liftW1_πIrr : (liftW1 D w).πIrr = w.πIrr := rfl
@[simp] lemma liftW1_μIrr : (liftW1 D w).μIrr = w.μIrr := rfl
lemma liftW1_z0 : (liftW1 D w).z0 =
    nred w.μ (-(lget (((preLift w).G D (w.M + 3)).getD 0 []) (w.M + 1)) * w.dinv) := rfl
/-- `liftW1` with reducible fields. -/
abbrev liftW1' : Risch.GC.K.PlaceWK K W :=
  { preLift w with z0 := nred w.μ (-(lget (((preLift w).G D (w.M + 3)).getD 0 []) (w.M + 1)) * w.dinv) }

lemma liftW1_eq' : liftW1 D w = liftW1' D w := rfl

lemma liftW1_G (T : ℕ) : (liftW1 D w).G D T = (preLift w).G D T := rfl
lemma liftW1_xPS : Risch.GC.K.xPS (liftW1 D w) = Risch.GC.K.xPS w := rfl
lemma liftW1_xs (T : ℕ) : (liftW1 D w).xs T = w.xs T := rfl

lemma lget_append_single (l : List (Poly K)) (a : Poly K) (k : ℕ) :
    lget (l ++ [a]) k = if k < l.length then lget l k else if k = l.length then a else 0 := by
  unfold lget
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  · rw [List.getD_eq_default]; simp; omega

lemma yPS_preLift : Risch.GC.K.yPS (preLift w) =
    Risch.GC.K.yPS w + PowerSeries.C (Risch.GC.K.ev w.μ w.z0) * PowerSeries.X ^ w.ys.length := by
  ext k
  rw [map_add, PowerSeries.coeff_C_mul_X_pow]
  simp only [Risch.GC.K.yPS, PowerSeries.coeff_mk]
  rw [lget_append_single]
  rcases lt_trichotomy k w.ys.length with h | h | h
  · rw [if_pos h, if_neg (by omega), add_zero]
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl, if_pos rfl, Risch.GC.K.lget_eq_zero le_rfl, map_zero, zero_add]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Risch.GC.K.lget_eq_zero (by omega), add_zero]

lemma yPS_liftW1 : Risch.GC.K.yPS (liftW1 D w) =
    Risch.GC.K.yPS w + PowerSeries.C (Risch.GC.K.ev w.μ w.z0) * PowerSeries.X ^ w.ys.length :=
  yPS_preLift w

/-- **The series of one step:** `f(x(t), Y_{N+1} + t^{N+1}Z) = F(z₀ + tZ)`. -/
lemma fPS_preLift : Risch.GC.K.fPS D (preLift w) =
    (Risch.GC.K.fPS D w).comp (C (PowerSeries.C (Risch.GC.K.ev w.μ w.z0)) + C PowerSeries.X * X) := by
  have hyZ : Risch.GC.K.yZ (preLift w) = (Risch.GC.K.yZ w).comp
      (C (PowerSeries.C (Risch.GC.K.ev w.μ w.z0)) + C PowerSeries.X * X) := by
    simp only [Risch.GC.K.yZ, add_comp, C_comp, mul_comp, X_comp, yPS_preLift]
    rw [show (preLift w).ys.length = w.ys.length + 1 by simp]
    simp only [map_add, map_mul, map_pow, pow_succ]
    ring
  simp only [Risch.GC.K.fPS, Risch.GC.list_sum_range, sum_comp, mul_comp, C_comp, pow_comp, hyZ]
  rfl

lemma fPS_liftW1 : Risch.GC.K.fPS D (liftW1 D w) = Risch.GC.K.fPS D (preLift w) := rfl

end Step

/-! ## The lifted witness passes `checkPlaceK` -/

section CheckLift

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W] (S : IrrCertSystem K W)
  (D : Curve K) (B : OrderBasis K) (π : Poly K)

/-- `checkPlaceK` from its conjuncts (the converse of `placeCheck_of` with the Hensel conjuncts). -/
lemma checkPlaceK_mk {w : Risch.GC.K.PlaceWK K W} (pc : Risch.GC.K.PlaceCheck S D B π w)
    (hNM : w.ys.length ≤ w.M)
    (hz : ∀ s ∈ w.G D (max (w.M + 1) (w.ys.length + 1)), ∀ j < w.M, nred w.μ (lget s j) = 0)
    (hv : nred w.μ ((List.range ((w.G D (max (w.M + 1) (w.ys.length + 1))).map fun s => lget s w.M).length).foldl
      (fun a i => a + lget ((w.G D (max (w.M + 1) (w.ys.length + 1))).map fun s => lget s w.M) i * w.z0 ^ i) 0) = 0)
    (hd : nred w.μ ((List.range ((w.G D (max (w.M + 1) (w.ys.length + 1))).map fun s => lget s w.M).length).foldl
      (fun a (i : ℕ) => a + pCK (i : K) * lget ((w.G D (max (w.M + 1) (w.ys.length + 1))).map fun s => lget s w.M) i *
        w.z0 ^ (i - 1)) 0 * w.dinv) = 1) :
    Risch.GC.K.checkPlaceK S D B π w = true := by
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pc.πlc, pc.μlc⟩, pc.πIrr⟩, pc.μIrr⟩, pc.e_pos⟩, pc.α_root⟩, pc.c_unit⟩, hNM⟩,
    hz, hv, hd⟩, pc.unif⟩, pc.resgen⟩

variable {S D B π}

/-- The Hensel data of a passing witness: `F = t^M·F̃`, `h(z₀) = 0`, `h′(z₀)·dinv = 1`, a root `Y`. -/
lemma hensel_data {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true) :
    (tp w.μ).Monic ∧ w.ys.length ≤ w.M ∧
    ∃ Ft : (PowerSeries (Risch.GC.K.Kμ w.μ))[X],
      Risch.GC.K.fPS D w = C (PowerSeries.X ^ w.M) * Ft ∧
      (Ft.map PowerSeries.constantCoeff).eval (Risch.GC.K.ev w.μ w.z0) = 0 ∧
      (derivative (Ft.map PowerSeries.constantCoeff)).eval (Risch.GC.K.ev w.μ w.z0) *
        Risch.GC.K.ev w.μ w.dinv = 1 ∧
      ∃ q1 : Poly K, nred w.μ q1 = 1 := by
  have pc := Risch.GC.K.placeCheck_of hc
  have hμ := Risch.GC.K.monic_of_lc pc.μlc
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hNM⟩, ⟨hz, hv, hd⟩⟩, _⟩, _⟩ := hc
  refine ⟨hμ, hNM, ?_⟩
  set T := max (w.M + 1) (w.ys.length + 1)
  have hMT : w.M < T := by omega
  obtain ⟨Ft, hFt⟩ : C (PowerSeries.X ^ w.M) ∣ Risch.GC.K.fPS D w :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i =>
      PowerSeries.X_pow_dvd_iff.2 fun j hj => Risch.GC.K.fPS_coeff_low hμ hMT hz i j hj
  have hG := Risch.GC.K.zapprox_G D w hμ T
  refine ⟨Ft, hFt, ?_, ?_, _, hd⟩
  · rw [← ev_hv hMT hG hFt, ← Risch.GC.K.ev_nred hμ, hv, map_zero]
  · rw [← ev_hd hMT hG hFt, ← map_mul, ← Risch.GC.K.ev_nred hμ, hd, map_one]

/-- The true `y`-series of a passing witness (its Hensel root). -/
lemma exists_Y {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true) :
    ∃ Y : PowerSeries (Risch.GC.K.Kμ w.μ),
      (∀ k < w.ys.length, Risch.GC.K.ev w.μ (lget w.ys k) = PowerSeries.coeff k Y) ∧
      (∀ k < w.ys.length + 1, Risch.GC.K.ev w.μ (lget (w.ys ++ [w.z0]) k) = PowerSeries.coeff k Y) := by
  have pc := Risch.GC.K.placeCheck_of hc
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμ := Risch.GC.K.monic_of_lc pc.μlc
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, ⟨hz, hv, hd⟩⟩, _⟩, _⟩ := hc
  obtain ⟨Z, -, hZ0⟩ := Risch.GC.K.exists_hensel_root (C := D) hμ (by omega) hz hv hd
  have hcoef : ∀ k < w.ys.length + 1, PowerSeries.coeff k (Risch.GC.K.yPS w + PowerSeries.X ^ w.ys.length * Z) =
      Risch.GC.K.ev w.μ (lget (w.ys ++ [w.z0]) k) := fun k hk => by
    rw [map_add, PowerSeries.coeff_X_pow_mul', Risch.GC.K.yPS, PowerSeries.coeff_mk, lget_append_single]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with h | h
    · rw [if_neg (by omega), if_pos h, add_zero]
    · subst h
      rw [if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hZ0, if_neg (lt_irrefl _),
        if_pos rfl, Risch.GC.K.lget_eq_zero le_rfl, map_zero, zero_add]
  refine ⟨_, fun k hk => ?_, fun k hk => (hcoef k hk).symm⟩
  rw [hcoef k (by omega), lget_append_single, if_pos hk]

set_option maxHeartbeats 1600000 in
/-- **One Newton step keeps `checkPlaceK`.** -/
theorem checkPlaceK_liftW1 {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true) :
    Risch.GC.K.checkPlaceK S D B π (liftW1 D w) = true := by
  rw [liftW1_eq']
  have pc := Risch.GC.K.placeCheck_of hc
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨hμ, hNM, Ft, hFt, hroot, hder, q1, hq1⟩ := hensel_data hc
  obtain ⟨Y, hY, hY'⟩ := exists_Y hc
  obtain ⟨hu1, hu2⟩ := pc.unif
  obtain ⟨⟨hr1, hr2⟩, hr3⟩ := pc.resgen
  set N := w.ys.length with hN
  set T := max (w.M + 1) (N + 1) with hT
  set T' := max ((liftW1' D w).M + 1) ((liftW1' D w).ys.length + 1) with hT'
  have hlen' : (liftW1' D w).ys.length = N + 1 := by simp [N]
  have hT'v : T' = max (w.M + 2) (N + 2) := by rw [hT', hlen']
  -- the readings of the old and the new witness approximate the same series
  have hn : ∀ u, Risch.GC.K.Approx w.μ N (w.elemSeries D B T u).1
      (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget (numPolyL B D.n u) i)) * Y ^ i) :=
    fun u => Risch.GC.K.approx_elem_num hμ (by omega) hY u
  have hn' : ∀ u, Risch.GC.K.Approx w.μ (N + 1) ((liftW1' D w).elemSeries D B T' u).1
      (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget (numPolyL B D.n u) i)) * Y ^ i) :=
    fun u => Risch.GC.K.approx_elem_num (w := liftW1 D w) hμ (N := N + 1) (by omega)
      (fun k hk => hY' k hk) u
  have hd : ∀ u, Risch.GC.K.Approx w.μ T (w.elemSeries D B T u).2
      (Polynomial.aeval (Risch.GC.K.xPS w) (tp (denExcept B D.n D.n))) :=
    fun u => Risch.GC.K.approx_elem_den hμ T u
  have hd' : ∀ u, Risch.GC.K.Approx w.μ T' ((liftW1' D w).elemSeries D B T' u).2
      (Polynomial.aeval (Risch.GC.K.xPS w) (tp (denExcept B D.n D.n))) :=
    fun u => Risch.GC.K.approx_elem_den (w := liftW1 D w) hμ T' u
  -- uniformizer
  have hou : sord w.μ T' ((liftW1' D w).elemSeries D B T' w.unif).2 = sord w.μ T (w.elemSeries D B T w.unif).2 :=
    sord_eq_transfer hμ (hd _) (hd' _) (by omega) (by omega) (by omega) (by omega)
  have hnu : sord w.μ T' ((liftW1' D w).elemSeries D B T' w.unif).1 = sord w.μ T (w.elemSeries D B T w.unif).1 :=
    sord_eq_transfer hμ (hn _) (hn' _) (by omega) (by omega) (by omega) (by omega)
  have u1 : sord w.μ T' ((liftW1' D w).elemSeries D B T' w.unif).2 + 1 < (liftW1' D w).ys.length := by
    rw [hou, hlen']; omega
  have u2 : sord w.μ T' ((liftW1' D w).elemSeries D B T' w.unif).1 =
      sord w.μ T' ((liftW1' D w).elemSeries D B T' w.unif).2 + 1 := by rw [hou, hnu]; exact hu2
  -- residue generator
  have hor : sord w.μ T' ((liftW1' D w).elemSeries D B T' w.resgen).2 =
      sord w.μ T (w.elemSeries D B T w.resgen).2 :=
    sord_eq_transfer hμ (hd _) (hd' _) (by omega) (by omega) (by omega) (by omega)
  have r1 : sord w.μ T' ((liftW1' D w).elemSeries D B T' w.resgen).2 < (liftW1' D w).ys.length := by
    rw [hor, hlen']; omega
  have r2 : sord w.μ T' ((liftW1' D w).elemSeries D B T' w.resgen).1 ≥
      sord w.μ T' ((liftW1' D w).elemSeries D B T' w.resgen).2 := by
    rw [hor]
    rcases Nat.eq_zero_or_pos (sord w.μ T (w.elemSeries D B T w.resgen).2) with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · have := lt_sord_transfer hμ (hn w.resgen) (hn' w.resgen) (j := sord w.μ T (w.elemSeries D B T w.resgen).2 - 1)
        (T := T) (T' := T') (by omega) (by omega) (by omega) (by omega)
      omega
  have r3 : nred w.μ (lget ((liftW1' D w).elemSeries D B T' w.resgen).1
      (sord w.μ T' ((liftW1' D w).elemSeries D B T' w.resgen).2) -
      pXK * lget ((liftW1' D w).elemSeries D B T' w.resgen).2
        (sord w.μ T' ((liftW1' D w).elemSeries D B T' w.resgen).2)) = 0 := by
    rw [hor]
    refine nred_sub_eq_zero_transfer hμ ?_ ?_ hr3
    · rw [hn' _ _ (by omega), hn _ _ hr1]
    · rw [hd' _ _ (by omega), hd _ _ (by omega)]
  have pc' : Risch.GC.K.PlaceCheck S D B π (liftW1' D w) :=
    ⟨pc.πlc, pc.μlc, pc.πIrr, pc.μIrr, pc.e_pos, pc.α_root, pc.c_unit, ⟨u1, u2⟩, ⟨⟨r1, r2⟩, r3⟩⟩
  -- the Hensel conjuncts
  obtain ⟨Ft2, a, hcomp, hmap⟩ := newton_core Ft (Risch.GC.K.ev w.μ w.z0) hroot
  have hF' : Risch.GC.K.fPS D (liftW1' D w) = C (PowerSeries.X ^ (w.M + 1)) * Ft2 := by
    rw [show Risch.GC.K.fPS D (liftW1' D w) = Risch.GC.K.fPS D (preLift w) from rfl, fPS_preLift, hFt, mul_comp, C_comp, hcomp, pow_succ, map_mul, mul_assoc]
  have hMT' : w.M + 1 < T' := by omega
  have hG' : Risch.GC.K.ZApprox w.μ T' ((liftW1' D w).G D T') (Risch.GC.K.fPS D (liftW1' D w)) :=
    Risch.GC.K.zapprox_G D (liftW1' D w) hμ T'
  have hG3 : Risch.GC.K.ZApprox w.μ (w.M + 3) ((preLift w).G D (w.M + 3)) (Risch.GC.K.fPS D (liftW1' D w)) :=
    Risch.GC.K.zapprox_G D (preLift w) hμ (w.M + 3)
  have hc0 : Risch.GC.K.ev w.μ (lget (((preLift w).G D (w.M + 3)).getD 0 []) (w.M + 1)) = a := by
    have h := hG3 0 (w.M + 1) (by omega)
    rw [hF', Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff] at h
    have h2 := congrArg (fun p => p.coeff 0) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
      if_neg (zero_ne_one), add_zero] at h2
    exact h.trans h2
  have hz0 : Risch.GC.K.ev w.μ (liftW1' D w).z0 = -a * Risch.GC.K.ev w.μ w.dinv := by
    rw [Risch.GC.K.ev_nred hμ, map_mul, map_neg, hc0]
  have hH : ∀ x, (Ft2.map PowerSeries.constantCoeff).eval x =
      a + (derivative (Ft.map PowerSeries.constantCoeff)).eval (Risch.GC.K.ev w.μ w.z0) * x := fun x => by
    rw [hmap]; simp
  have hH' : ∀ x, (derivative (Ft2.map PowerSeries.constantCoeff)).eval x =
      (derivative (Ft.map PowerSeries.constantCoeff)).eval (Risch.GC.K.ev w.μ w.z0) := fun x => by
    rw [hmap]; simp
  refine checkPlaceK_mk S D B π pc' (by simp; omega) (low_of_factor hμ hMT' hG' hF') ?_ ?_
  · rw [← Risch.GC.K.ev_nred_eq_zero hμ, Risch.GC.K.ev_nred hμ]
    erw [ev_hv hMT' hG' hF' (liftW1' D w).z0]
    rw [hH, hz0]
    linear_combination (-a) * hder
  · refine nred_eq_one_of_ev hμ hq1 ?_
    erw [map_mul, ev_hd hMT' hG' hF' (liftW1' D w).z0, hH']
    exact hder

/-- The readings of a passing witness and of its lift approximate the same series. -/
lemma approx_pair {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true) :
    (tp w.μ).Monic ∧ ∃ Y : PowerSeries (Risch.GC.K.Kμ w.μ), ∀ u : List (Poly K),
      Risch.GC.K.Approx w.μ w.ys.length (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).1
        (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget (numPolyL B D.n u) i)) * Y ^ i) ∧
      Risch.GC.K.Approx w.μ (w.ys.length + 1) ((liftW1 D w).elemSeries D B
          (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) u).1
        (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget (numPolyL B D.n u) i)) * Y ^ i) ∧
      Risch.GC.K.Approx w.μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).2
        (Polynomial.aeval (Risch.GC.K.xPS w) (tp (denExcept B D.n D.n))) ∧
      Risch.GC.K.Approx w.μ (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1))
        ((liftW1 D w).elemSeries D B (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) u).2
        (Polynomial.aeval (Risch.GC.K.xPS w) (tp (denExcept B D.n D.n))) := by
  obtain ⟨hμ, -, -⟩ := hensel_data hc
  obtain ⟨Y, hY, hY'⟩ := exists_Y hc
  refine ⟨hμ, Y, fun u => ⟨Risch.GC.K.approx_elem_num hμ (by omega) hY u, ?_,
    Risch.GC.K.approx_elem_den hμ _ u, Risch.GC.K.approx_elem_den (w := liftW1 D w) hμ _ u⟩⟩
  rw [liftW1_eq']
  exact Risch.GC.K.approx_elem_num (w := liftW1' D w) hμ (N := w.ys.length + 1) (by simp; omega)
    (fun k hk => hY' k hk) u

/-- A separator read at its own place keeps its reading after a lift. -/
lemma sepA_liftW1 {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true)
    (u : List (Poly K))
    (h1 : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).2 + 1 < w.ys.length)
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).2 <
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).1) :
    sord (liftW1 D w).μ (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1))
      ((liftW1 D w).elemSeries D B (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) u).2 + 1 <
        (liftW1 D w).ys.length ∧
    sord (liftW1 D w).μ (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1))
      ((liftW1 D w).elemSeries D B (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) u).2 <
    sord (liftW1 D w).μ (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1))
      ((liftW1 D w).elemSeries D B (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) u).1 := by
  obtain ⟨hμ, Y, hA⟩ := approx_pair hc
  obtain ⟨hn, hn', hd, hd'⟩ := hA u
  have hlen' : (liftW1 D w).ys.length = w.ys.length + 1 := by simp
  have hT' : max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1) = max (w.M + 2) (w.ys.length + 2) := by
    simp
  have ho := sord_eq_transfer hμ hd hd' (T := max (w.M + 1) (w.ys.length + 1))
    (T' := max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) (by omega) (by omega) (by omega) (by rw [hT']; omega)
  have hl := lt_sord_transfer hμ hn hn' h2
    (T' := max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) (by omega) (by omega) (by rw [hT']; omega)
  refine ⟨?_, ?_⟩
  · show sord w.μ _ _ + 1 < _
    rw [ho, hlen']; omega
  · show sord w.μ _ _ < sord w.μ _ _
    rw [ho]; exact hl

/-- A separator read as a unit at the other place keeps its reading after a lift. -/
lemma sepB_liftW1 {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true)
    (u : List (Poly K))
    (h1 : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).2 < w.ys.length)
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).2) :
    sord (liftW1 D w).μ (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1))
      ((liftW1 D w).elemSeries D B (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) u).2 <
        (liftW1 D w).ys.length ∧
    sord (liftW1 D w).μ (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1))
      ((liftW1 D w).elemSeries D B (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) u).1 =
    sord (liftW1 D w).μ (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1))
      ((liftW1 D w).elemSeries D B (max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) u).2 := by
  obtain ⟨hμ, Y, hA⟩ := approx_pair hc
  obtain ⟨hn, hn', hd, hd'⟩ := hA u
  have hlen' : (liftW1 D w).ys.length = w.ys.length + 1 := by simp
  have hT' : max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1) = max (w.M + 2) (w.ys.length + 2) := by
    simp
  have ho := sord_eq_transfer hμ hd hd' (T := max (w.M + 1) (w.ys.length + 1))
    (T' := max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) (by omega) (by omega) (by omega) (by rw [hT']; omega)
  have hn2 := sord_eq_transfer hμ hn hn' (T := max (w.M + 1) (w.ys.length + 1))
    (T' := max ((liftW1 D w).M + 1) ((liftW1 D w).ys.length + 1)) (by rw [h2]; omega) (by rw [h2]; omega) (by rw [h2]; omega)
    (by rw [hT', h2]; omega)
  refine ⟨?_, ?_⟩
  · show sord w.μ _ _ < _
    rw [ho, hlen']; omega
  · show sord w.μ _ _ = sord w.μ _ _
    rw [ho, hn2, h2]

lemma getD_map_liftW1 (l : List (Risch.GC.K.PlaceWK K W)) {i : ℕ} (hi : i < l.length) :
    (l.map (liftW1 D)).getD i default = liftW1 D (l.getD i default) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

/-- **One Newton step on every place of a fibre keeps `checkFibreK`.** -/
theorem checkFibreK_liftF1 {fw : Risch.GC.K.FibreWK K W} (hf : Risch.GC.K.checkFibreK S D B fw = true) :
    Risch.GC.K.checkFibreK S D B { fw with places := fw.places.map (liftW1 D) } = true := by
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt] at hf ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
  refine ⟨⟨⟨fun w hw => ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw
    exact ⟨checkPlaceK_liftW1 (h1 w0 hw0).1, (h1 w0 hw0).2⟩
  · rw [List.map_map]; exact h2
  · simpa using h3
  · intro x hx
    rw [List.length_map] at hx
    have hold := h4 x hx
    obtain ⟨⟨i, j⟩, u⟩ := x
    have hp := (List.of_mem_zip hx).1
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Prod.mk.injEq] at hp
    obtain ⟨i', hi', j', ⟨hj', hij'⟩, rfl, rfl⟩ := hp
    simp only at hold ⊢
    rw [getD_map_liftW1 (D := D) _ hi', getD_map_liftW1 (D := D) _ hj']
    have hmi : fw.places.getD i' default ∈ fw.places := by
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
    have hmj : fw.places.getD j' default ∈ fw.places := by
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _
    obtain ⟨⟨⟨a1, a2⟩, b1⟩, b2⟩ := hold
    have hA := sepA_liftW1 (h1 _ hmi).1 u a1 a2
    have hB := sepB_liftW1 (h1 _ hmj).1 u b1 b2
    exact ⟨⟨hA, hB.1⟩, hB.2⟩

end CheckLift

/-! ## The lifted witness names the same places -/

section Places

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)] {B : OrderBasis K}
  {π : Poly K}

/-- The curve equation through an expansion: `Σᵢ aᵢ(x(t))·Yⁱ = 0`. -/
lemma sum_coefA_eq_zero {w : Risch.GC.K.PlaceWK K W} {ε : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)}
    (hε : Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε) (Y : PowerSeries (Risch.GC.K.Kμ w.μ))
    (hY : ε (yF D) = HahnSeries.ofPowerSeries ℤ _ Y) :
    ∑ i ∈ Finset.range (D.n + 1), Polynomial.aeval (Risch.GC.K.xPS w) (tp (Risch.GC.K.coefA D i)) * Y ^ i = 0 := by
  have h := congrArg ε (Risch.GC.K.eval₂_curve_yF D)
  rw [map_zero, Polynomial.hom_eval₂, hY] at h
  have hcomp : ε.comp (algebraMap (Polynomial K) (FF D)) =
      (HahnSeries.ofPowerSeries ℤ (Risch.GC.K.Kμ w.μ)).comp (Risch.GC.K.rhoW w) :=
    RingHom.ext fun p => Risch.GC.K.eps_algebraMap hε p
  rw [hcomp, ← Polynomial.hom_eval₂] at h
  have h0 : Polynomial.eval₂ (Risch.GC.K.rhoW w) Y D.toPoly = 0 :=
    HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
  refine Eq.trans ?_ h0
  rw [Curve.toPoly, Finset.sum_range_succ (fun i => Polynomial.aeval (Risch.GC.K.xPS w)
    (tp (Risch.GC.K.coefA D i)) * Y ^ i) D.n]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  rw [add_comm]
  congr 1
  · simp only [Risch.GC.K.coefA, if_true, CPolynomial.toPoly_one, map_one, one_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Risch.GC.K.coefA, if_neg (Finset.mem_range.1 hi).ne]; rfl

/-- An expansion for the lifted witness is one for the witness. -/
lemma isExpansion_of_liftW1 {w : Risch.GC.K.PlaceWK K W} {ε : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)}
    (h : Risch.GC.K.IsExpansion D (liftW1' D w) (RingEquiv.refl _) ε) :
    Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε := by
  obtain ⟨hx, hys, hz, hK⟩ := h
  refine ⟨hx, fun i hi => ?_, ?_, hK⟩
  · have := hys i (by simp; omega)
    rwa [lget_append_single, if_pos hi] at this
  · have := hys w.ys.length (by simp)
    rwa [lget_append_single, if_neg (lt_irrefl _), if_pos rfl] at this

set_option maxHeartbeats 1600000 in
/-- **The Newton value is the next coefficient:** an expansion for a passing witness is one for its lift. -/
lemma isExpansion_liftW1 {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true)
    {ε : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (h : Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε) :
    Risch.GC.K.IsExpansion D (liftW1' D w) (RingEquiv.refl _) ε := by
  have pc := Risch.GC.K.placeCheck_of hc
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨hμ, hNM, Ft, hFt, hroot, hder, -⟩ := hensel_data hc
  obtain ⟨hx, hys, hz, hK⟩ := h
  obtain ⟨Y, hYe⟩ := Risch.GC.K.exists_ps_of_integral ε (Risch.GC.K.rhoW w) (Risch.GC.K.eps_algebraMap ⟨hx, hys, hz, hK⟩)
    (Risch.GC.K.isIntegral_yF D)
  have hYc : ∀ k, PowerSeries.coeff k Y = (ε (yF D)).coeff (k : ℤ) := fun k => by
    rw [hYe, HahnSeries.ofPowerSeries_apply_coeff]
  have hcurve := sum_coefA_eq_zero ⟨hx, hys, hz, hK⟩ Y hYe
  -- `Y = Y_N + t^w.ys.length Z`, `Z = z₀ + t Z₁`
  set Z1 : PowerSeries (Risch.GC.K.Kμ w.μ) := PowerSeries.mk fun k => PowerSeries.coeff (w.ys.length + 1 + k) Y with hZ1
  have hYsplit : Y = Risch.GC.K.yPS w + PowerSeries.X ^ w.ys.length *
      (PowerSeries.C (Risch.GC.K.ev w.μ w.z0) + PowerSeries.X * Z1) := by
    ext k
    rw [map_add, PowerSeries.coeff_X_pow_mul', Risch.GC.K.yPS, PowerSeries.coeff_mk]
    rcases lt_trichotomy k w.ys.length with hk | hk | hk
    · rw [if_neg (by omega), add_zero, hYc, hys k hk]; rfl
    · subst hk
      rw [if_pos le_rfl, Nat.sub_self, Risch.GC.K.lget_eq_zero le_rfl, map_zero, zero_add, map_add,
        PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_X_mul, add_zero, hYc, hz]; rfl
    · rw [if_pos hk.le, Risch.GC.K.lget_eq_zero hk.le, map_zero, zero_add, map_add, PowerSeries.coeff_C,
        if_neg (by omega), zero_add]
      obtain ⟨j, hj⟩ : ∃ j, k - w.ys.length = j + 1 := ⟨k - w.ys.length - 1, by omega⟩
      rw [hj, PowerSeries.coeff_succ_X_mul, hZ1, PowerSeries.coeff_mk]
      rw [show w.ys.length + 1 + j = k by omega]
  have hFZ : (Risch.GC.K.fPS D (preLift w)).eval Z1 = 0 := by
    rw [fPS_preLift, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    rw [← hcurve, Risch.GC.K.fPS, Risch.GC.list_sum_range, Polynomial.eval_finsetSum, hYsplit]
    simp only [Risch.GC.K.yZ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
  obtain ⟨Ft2, a, hcomp, hmap⟩ := newton_core Ft (Risch.GC.K.ev w.μ w.z0) hroot
  have hF' : Risch.GC.K.fPS D (preLift w) = C (PowerSeries.X ^ (w.M + 1)) * Ft2 := by
    rw [fPS_preLift, hFt, mul_comp, C_comp, hcomp, pow_succ, map_mul, mul_assoc]
  have hG3 : Risch.GC.K.ZApprox w.μ (w.M + 3) ((preLift w).G D (w.M + 3)) (Risch.GC.K.fPS D (preLift w)) :=
    Risch.GC.K.zapprox_G D (preLift w) hμ (w.M + 3)
  have hc0 : Risch.GC.K.ev w.μ (lget (((preLift w).G D (w.M + 3)).getD 0 []) (w.M + 1)) = a := by
    have h := hG3 0 (w.M + 1) (by omega)
    rw [hF', Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff] at h
    have h2 := congrArg (fun p => p.coeff 0) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
      if_neg (zero_ne_one), add_zero] at h2
    exact h.trans h2
  have hz0 : Risch.GC.K.ev w.μ (liftW1' D w).z0 = -a * Risch.GC.K.ev w.μ w.dinv := by
    rw [Risch.GC.K.ev_nred hμ, map_mul, map_neg, hc0]
  have hroot2 : (Ft2.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff Z1) = 0 := by
    have h0 : Ft2.eval Z1 = 0 := by
      rw [hF', Polynomial.eval_mul, Polynomial.eval_C] at hFZ
      exact (mul_eq_zero.1 hFZ).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    rw [← cc_eval, h0, map_zero]
  rw [hmap] at hroot2
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hroot2
  have hZ10 : PowerSeries.constantCoeff Z1 = Risch.GC.K.ev w.μ (liftW1' D w).z0 := by
    rw [hz0]
    linear_combination (Risch.GC.K.ev w.μ w.dinv) * hroot2 - (PowerSeries.constantCoeff Z1) * hder
  refine ⟨hx, fun i hi => ?_, ?_, hK⟩
  · rw [lget_append_single]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using hi : i < w.ys.length + 1)) with h1 | h1
    · rw [if_pos h1]; exact hys i h1
    · subst h1; rw [if_neg (lt_irrefl _), if_pos rfl]; exact hz
  · rw [show (liftW1' D w).ys.length = w.ys.length + 1 by simp, ← hYc]
    show _ = Risch.GC.K.ev w.μ (liftW1' D w).z0
    rw [← hZ10, hZ1, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, add_zero]

/-- **A lift names the same place.** -/
lemma placeIs_liftW1_iff {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true)
    (P : Ideal (Risch.GC.K.OC D)) : Risch.GC.K.PlaceIs D (liftW1 D w) P ↔ Risch.GC.K.PlaceIs D w P := by
  rw [liftW1_eq']
  constructor
  · rintro ⟨ε, h1, h2⟩; exact ⟨ε, isExpansion_of_liftW1 h1, h2⟩
  · rintro ⟨ε, h1, h2⟩; exact ⟨ε, isExpansion_liftW1 hc h1, h2⟩

end Places

/-! ## `N` steps -/

section LiftN

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {B : OrderBasis K} {π : Poly K}

lemma liftWN_succ (D : Curve K) (w : Risch.GC.K.PlaceWK K W) (N : ℕ) :
    liftWN D w (N + 1) = liftWN D (liftW1 D w) N := rfl

lemma liftWN_fields (D : Curve K) (w : Risch.GC.K.PlaceWK K W) (N : ℕ) :
    (liftWN D w N).μ = w.μ ∧ (liftWN D w N).α = w.α ∧ (liftWN D w N).e = w.e ∧ (liftWN D w N).c = w.c ∧
      (liftWN D w N).ys.length = w.ys.length + N := by
  induction N generalizing w with
  | zero => simp [liftWN]
  | succ N ih =>
    rw [liftWN_succ]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (liftW1 D w)
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h5]; simp; omega

lemma checkPlaceK_liftWN (D : Curve K) {w : Risch.GC.K.PlaceWK K W}
    (hc : Risch.GC.K.checkPlaceK S D B π w = true) (N : ℕ) :
    Risch.GC.K.checkPlaceK S D B π (liftWN D w N) = true := by
  induction N generalizing w with
  | zero => exact hc
  | succ N ih => rw [liftWN_succ]; exact ih (checkPlaceK_liftW1 hc)

lemma placeIs_liftWN_iff (D : Curve K) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]
    {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true) (N : ℕ)
    (P : Ideal (Risch.GC.K.OC D)) : Risch.GC.K.PlaceIs D (liftWN D w N) P ↔ Risch.GC.K.PlaceIs D w P := by
  induction N generalizing w with
  | zero => exact Iff.rfl
  | succ N ih => rw [liftWN_succ, ih (checkPlaceK_liftW1 hc), placeIs_liftW1_iff hc]

/-- The fibre lifted by `N` steps. -/
abbrev liftFN (D : Curve K) (fw : Risch.GC.K.FibreWK K W) (N : ℕ) : Risch.GC.K.FibreWK K W :=
  { fw with places := fw.places.map fun w => liftWN D w N }

lemma checkFibreK_liftFN (D : Curve K) {fw : Risch.GC.K.FibreWK K W}
    (hf : Risch.GC.K.checkFibreK S D B fw = true) (N : ℕ) : Risch.GC.K.checkFibreK S D B (liftFN D fw N) = true := by
  induction N generalizing fw with
  | zero => simpa [liftFN, liftWN] using hf
  | succ N ih =>
    have h := ih (checkFibreK_liftF1 hf)
    have e : liftFN D fw (N + 1) = liftFN D { fw with places := fw.places.map (liftW1 D) } N := by
      simp only [liftFN, List.map_map]; rfl
    rw [e]; exact h


end LiftN

/-! ## The lift as a record update, and expansions through `ι` (ADR 0065 §28.21) -/

section LiftU

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-- `n` Newton steps as a record update of `w` (only `ys`, `M`, `z₀` change), so that `μ`, `α`, `e`, `c` are
definitionally `w`'s. Equal to `liftWN` (`liftWN_eq_liftU`). -/
abbrev liftU (D : Curve K) (w : Risch.GC.K.PlaceWK K W) (n : ℕ) : Risch.GC.K.PlaceWK K W :=
  { w with ys := (liftWN D w n).ys, M := (liftWN D w n).M, z0 := (liftWN D w n).z0 }

lemma liftWN_succ' (D : Curve K) (w : Risch.GC.K.PlaceWK K W) (n : ℕ) :
    liftWN D w (n + 1) = liftW1 D (liftWN D w n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih (liftW1 D w)

lemma liftWN_eq_liftU (D : Curve K) (w : Risch.GC.K.PlaceWK K W) (n : ℕ) : liftWN D w n = liftU D w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : liftWN D w (n + 1) = liftW1 D (liftU D w n) := by rw [liftWN_succ', ih]
    rw [h]
    simp only [liftU, h]
    rfl

lemma liftW1_liftU (D : Curve K) (w : Risch.GC.K.PlaceWK K W) (n : ℕ) :
    liftW1 D (liftU D w n) = liftU D w (n + 1) := by
  rw [← liftWN_eq_liftU, ← liftWN_eq_liftU, liftWN_succ']

end LiftU

section CheckU

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {D : Curve K} {B : OrderBasis K} {π : Poly K}

lemma checkPlaceK_liftU {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true) (n : ℕ) :
    Risch.GC.K.checkPlaceK S D B π (liftU D w n) = true := by
  rw [← liftWN_eq_liftU]; exact checkPlaceK_liftWN D hc n

end CheckU

section Eps

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)] {B : OrderBasis K}
  {π : Poly K}

/-- `ε` on `K[x]` through `ι`, from `ε(x)` and `K`-linearity. -/
lemma eps_poly_iota {w : Risch.GC.K.PlaceWK K W} {L : Type} [Field L] (ι : Risch.GC.K.Kμ w.μ →+* L)
    {ε : FF D →+* LaurentSeries L}
    (hK : ∀ a : K, ε (algebraMap K (FF D) a) = HahnSeries.C (ι (algebraMap K (Risch.GC.K.Kμ w.μ) a)))
    (hx : ε (xF D) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι (Risch.GC.K.xPS w))) (a : K[X]) :
    ε (algebraMap K[X] (FF D) a) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι (Risch.GC.K.rhoW w a)) := by
  have := Polynomial.ringHom_ext (f := ε.comp (algebraMap K[X] (FF D)))
    (g := (HahnSeries.ofPowerSeries ℤ L).comp ((PowerSeries.map ι).comp (Risch.GC.K.rhoW w)))
    (fun b => by
      simp only [RingHom.comp_apply, Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show algebraMap K[X] (FF D) (Polynomial.C b) = algebraMap K (FF D) b from
          (IsScalarTower.algebraMap_apply K K[X] (FF D) b).symm, hK b,
        PowerSeries.algebraMap_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C])
    (by
      simp only [RingHom.comp_apply, Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [← hx, xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF D), RatFunc.algebraMap_X])
  exact RingHom.congr_fun this a

set_option maxHeartbeats 1600000 in
/-- **The Newton value is the next coefficient, through any `ι`:** if `ε : FF D → L((t))` reads `x` as `ι(x(t))` and
`y`'s first coefficients as `ι(ys ++ [z₀])`, it reads the one-step lift's `ys ++ [z₀]` too. -/
lemma eps_liftW1 {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true)
    {L : Type} [Field L] (ι : Risch.GC.K.Kμ w.μ →+* L) {ε : FF D →+* LaurentSeries L}
    (hK : ∀ a : K, ε (algebraMap K (FF D) a) = HahnSeries.C (ι (algebraMap K (Risch.GC.K.Kμ w.μ) a)))
    (hx : ε (xF D) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι (Risch.GC.K.xPS w)))
    (hy : ∀ k < w.ys.length + 1, (ε (yF D)).coeff (k : ℤ) = ι (Risch.GC.K.ev w.μ (lget (w.ys ++ [w.z0]) k))) :
    ∀ k < w.ys.length + 2, (ε (yF D)).coeff (k : ℤ) =
      ι (Risch.GC.K.ev w.μ (lget ((liftW1 D w).ys ++ [(liftW1 D w).z0]) k)) := by
  have pc := Risch.GC.K.placeCheck_of hc
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨hμ, hNM, Ft, hFt, hroot, hder, -⟩ := hensel_data hc
  have hρ := eps_poly_iota ι hK hx
  obtain ⟨Y, hYe⟩ := Risch.GC.K.exists_ps_of_integral ε ((PowerSeries.map ι).comp (Risch.GC.K.rhoW w)) hρ
    (Risch.GC.K.isIntegral_yF D)
  have hYc : ∀ k, PowerSeries.coeff k Y = (ε (yF D)).coeff (k : ℤ) := fun k => by
    rw [hYe, HahnSeries.ofPowerSeries_apply_coeff]
  -- the curve equation through `ε`
  have hcurve : ∑ i ∈ Finset.range (D.n + 1),
      PowerSeries.map ι (Polynomial.aeval (Risch.GC.K.xPS w) (tp (Risch.GC.K.coefA D i))) * Y ^ i = 0 := by
    have h := congrArg ε (Risch.GC.K.eval₂_curve_yF D)
    rw [map_zero, Polynomial.hom_eval₂, hYe] at h
    have hcomp : ε.comp (algebraMap (Polynomial K) (FF D)) =
        (HahnSeries.ofPowerSeries ℤ L).comp ((PowerSeries.map ι).comp (Risch.GC.K.rhoW w)) :=
      RingHom.ext fun p => hρ p
    rw [hcomp, ← Polynomial.hom_eval₂] at h
    have h0 : Polynomial.eval₂ ((PowerSeries.map ι).comp (Risch.GC.K.rhoW w)) Y D.toPoly = 0 :=
      HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
    refine Eq.trans ?_ h0
    rw [Curve.toPoly, Finset.sum_range_succ (fun i => PowerSeries.map ι (Polynomial.aeval (Risch.GC.K.xPS w)
      (tp (Risch.GC.K.coefA D i))) * Y ^ i) D.n]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [add_comm]
    congr 1
    · simp only [Risch.GC.K.coefA, if_true, CPolynomial.toPoly_one, map_one, one_mul]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Risch.GC.K.coefA, if_neg (Finset.mem_range.1 hi).ne]; rfl
  set N := w.ys.length with hN
  set Z1 : PowerSeries L := PowerSeries.mk fun k => PowerSeries.coeff (N + 1 + k) Y with hZ1
  have hYsplit : Y = PowerSeries.map ι (Risch.GC.K.yPS (preLift w)) + PowerSeries.X ^ (N + 1) * Z1 := by
    ext k
    rw [map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_map, Risch.GC.K.yPS, PowerSeries.coeff_mk]
    rcases Nat.lt_or_ge k (N + 1) with hk | hk
    · rw [if_neg (by omega), add_zero, hYc, hy k hk]
    · rw [if_pos hk, Risch.GC.K.lget_eq_zero (by simp [preLift]; omega), map_zero, map_zero, zero_add, hZ1,
        PowerSeries.coeff_mk, show N + 1 + (k - (N + 1)) = k by omega]
  have hFZ : (Risch.GC.K.fPS D (preLift w)).eval₂ (PowerSeries.map ι) Z1 = 0 := by
    rw [← hcurve, Risch.GC.K.fPS, Risch.GC.list_sum_range, Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, hYsplit]
    congr 2
    simp only [Risch.GC.K.yZ, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      map_pow, PowerSeries.map_X]
    rw [show (preLift w).ys.length = N + 1 by simp [preLift, N]]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_C, PowerSeries.map_X]
  obtain ⟨Ft2, a, hcomp, hmap⟩ := newton_core Ft (Risch.GC.K.ev w.μ w.z0) hroot
  have hF' : Risch.GC.K.fPS D (preLift w) = C (PowerSeries.X ^ (w.M + 1)) * Ft2 := by
    rw [fPS_preLift, hFt, mul_comp, C_comp, hcomp, pow_succ, map_mul, mul_assoc]
  have hG3 : Risch.GC.K.ZApprox w.μ (w.M + 3) ((preLift w).G D (w.M + 3)) (Risch.GC.K.fPS D (preLift w)) :=
    Risch.GC.K.zapprox_G D (preLift w) hμ (w.M + 3)
  have hc0 : Risch.GC.K.ev w.μ (lget (((preLift w).G D (w.M + 3)).getD 0 []) (w.M + 1)) = a := by
    have h := hG3 0 (w.M + 1) (by omega)
    rw [hF', Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff] at h
    have h2 := congrArg (fun p => p.coeff 0) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
      if_neg (zero_ne_one), add_zero] at h2
    exact h.trans h2
  have hz0 : Risch.GC.K.ev w.μ (liftW1 D w).z0 = -a * Risch.GC.K.ev w.μ w.dinv := by
    rw [liftW1_eq', Risch.GC.K.ev_nred hμ, map_mul, map_neg, hc0]
  -- the root of `F̃₂` over `L`
  have h0 : Ft2.eval₂ (PowerSeries.map ι) Z1 = 0 := by
    rw [hF', Polynomial.eval₂_mul, Polynomial.eval₂_C] at hFZ
    exact (mul_eq_zero.1 hFZ).resolve_left (by
      rw [map_pow, PowerSeries.map_X]; exact pow_ne_zero _ PowerSeries.X_ne_zero)
  have hcc : (PowerSeries.constantCoeff : PowerSeries L →+* L).comp (PowerSeries.map ι) =
      ι.comp PowerSeries.constantCoeff := by
    refine RingHom.ext fun f => ?_
    simp only [RingHom.comp_apply]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hroot2 : (Ft2.map PowerSeries.constantCoeff).eval₂ ι (PowerSeries.constantCoeff Z1) = 0 := by
    have h1 := congrArg PowerSeries.constantCoeff h0
    rw [map_zero, Polynomial.hom_eval₂, hcc] at h1
    rw [Polynomial.eval₂_map]; exact h1
  rw [hmap] at hroot2
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hroot2
  have hZ10 : PowerSeries.constantCoeff Z1 = ι (Risch.GC.K.ev w.μ (liftW1 D w).z0) := by
    rw [hz0, map_mul, map_neg]
    have hder' := congrArg ι hder
    rw [map_mul, map_one] at hder'
    linear_combination (ι (Risch.GC.K.ev w.μ w.dinv)) * hroot2 - (PowerSeries.constantCoeff Z1) * hder'
  intro k hk
  rw [liftW1_ys, lget_append_single]
  rcases Nat.lt_or_ge k (N + 1) with h1 | h1
  · rw [if_pos (by simpa using h1)]; exact hy k h1
  · obtain rfl : k = N + 1 := by omega
    rw [if_neg (by simp; omega), if_pos (by simp; omega), ← hYc, hYsplit, map_add, PowerSeries.coeff_map,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ10,
      Risch.GC.K.yPS, PowerSeries.coeff_mk, Risch.GC.K.lget_eq_zero (by simp [preLift]; omega), map_zero, map_zero,
      zero_add]

/-- **The lifted witness names the same place** (S7's `placeIs_liftWN_iff`, for `liftU`). -/
lemma placeIs_liftU_iff {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true) (n : ℕ)
    (P : Ideal (Risch.GC.K.OC D)) : Risch.GC.K.PlaceIs D (liftU D w n) P ↔ Risch.GC.K.PlaceIs D w P := by
  rw [← liftWN_eq_liftU]; exact placeIs_liftWN_iff D hc n P

/-- **`n` Newton steps, through any `ι`** (`liftU`, whose `μ` is `w`'s). -/
lemma eps_liftU {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B π w = true)
    {L : Type} [Field L] (ι : Risch.GC.K.Kμ w.μ →+* L) {ε : FF D →+* LaurentSeries L}
    (hK : ∀ a : K, ε (algebraMap K (FF D) a) = HahnSeries.C (ι (algebraMap K (Risch.GC.K.Kμ w.μ) a)))
    (hx : ε (xF D) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι (Risch.GC.K.xPS w)))
    (hy : ∀ k < w.ys.length + 1, (ε (yF D)).coeff (k : ℤ) = ι (Risch.GC.K.ev w.μ (lget (w.ys ++ [w.z0]) k)))
    (n : ℕ) :
    ∀ k < (liftU D w n).ys.length + 1, (ε (yF D)).coeff (k : ℤ) =
      ι (Risch.GC.K.ev w.μ (lget ((liftU D w n).ys ++ [(liftU D w n).z0]) k)) := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    have h := eps_liftW1 (w := liftU D w n) (checkPlaceK_liftU hc n) ι hK hx ih
    rw [liftW1_liftU] at h
    intro k hk
    exact h k (by
      have := (liftWN_fields D w (n + 1)).2.2.2.2
      have h2 := (liftWN_fields D w n).2.2.2.2
      simp only [liftU] at hk ⊢
      omega)

end Eps

end Risch.GC.C6c

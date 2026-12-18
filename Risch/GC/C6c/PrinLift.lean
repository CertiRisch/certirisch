import Risch.GC.C6c.Defs

/-!
# ADR 0065 C6c-2: the Newton lift of place witnesses (S7 `liftSuppC_spec`)

One Newton step (`liftW1`) on a witness that passes `checkPlaceK`:
* **algebra** (`newton_core`): with `F = t^M·F̃` and `h = F̃ mod t`, `h(z₀) = 0`, the shifted `F̃(z₀ + tZ)` is
  `t·F̃₂(Z)` with `F̃₂ mod t = a + h′(z₀)·Z` (`binomExpansion`);
* **the series** (`fPS_liftW1`): `f(x(t), Y_{N+1} + t^{N+1}Z) = F(z₀ + tZ)`;
* **the checks** (`hensel_checks_of`): the computed `G` of the lifted witness passes the Hensel conjuncts, and the
  uniformizer, residue-generator and separator conjuncts read the same true series at a higher precision
  (`sord_eq_transfer`, `lt_sord_transfer`);
* **the places** (`placeIs_liftW1_iff`): an expansion of the lifted witness is one of the old witness, and
  conversely (the next coefficient of `y` is the Newton value, `newton_coeff`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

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

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] (S : IrrCertSystem K W)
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

end CheckLift

end Risch.GC.C6c

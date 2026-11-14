import Mathlib.Algebra.Order.Star.Int
import Risch.Jac.Disc.Spec

/-!
# Tiny Abel, part 6 (J2, one disc): the residue theorem through the trace

`φ = (a + b y) / D` on the disc `U` (`a, b ∈ ℤ_p[t]`, `D` distinguished of degree `e`), and a
holomorphic differential `ω = H(x) dx / y` with `deg H ≤ g - 1`. Hypotheses:
* `φ` regular at `∞`: `deg a ≤ e`, `deg b ≤ e - g - 1` (from `deg(A² - B² f) ≤ 2e` by parity,
  `deg_bounds`);
* `φ` regular on `ιU`: `a - b Y = D v` (the branch of `y` on `ιU` is `-Y`).

**Theorem (`residue_one_disc`).** `res_{D^j} (ω (a + b Y)^j) = 0` for every `j ≥ 1`: the residue
theorem for `φ^j ω`, over the one disc where `φ` has poles.

Proof (the trace to `P¹`): `(a ± b y)^j = P_j ± Q_j y` with `P_j, Q_j ∈ ℤ_p[t]` (`y² = f`). So
`ω (a + bY)^j = ω (a - bY)^j + 2 H Q_j = H Y⁻¹ v^j D^j + 2 H Q_j`. The first term has no residue
(`res_mul_self`). The second is a polynomial of degree `≤ deg H + deg Q_j ≤ je - 2` over `D^j`, of
degree `je`: no residue (the residue theorem on `P¹` for a polynomial numerator, `resP` of a
low-degree numerator). The degree bound is the weight count `w(P + Q y) = max(2 deg P, 2 deg Q + 2g+1)`.

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/Trace.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

/-! ### Degree bounds with integer bounds (`Dle P k`: no coefficient beyond `k`) -/

section Dle

variable {R : Type*} [CommRing R]

/-- `P` has no coefficient beyond index `k` (`k < 0` means `P = 0`). -/
def Dle (P : R[X]) (k : ℤ) : Prop := ∀ i : ℕ, k < i → P.coeff i = 0

lemma Dle.mono {P : R[X]} {k l : ℤ} (h : Dle P k) (hkl : k ≤ l) : Dle P l :=
  fun i hi => h i (lt_of_le_of_lt hkl hi)

lemma dle_zero (k : ℤ) : Dle (0 : R[X]) k := fun _ _ => coeff_zero _

lemma Dle.add {P Q : R[X]} {k : ℤ} (hP : Dle P k) (hQ : Dle Q k) : Dle (P + Q) k :=
  fun i hi => by rw [coeff_add, hP i hi, hQ i hi, add_zero]

lemma Dle.neg {P : R[X]} {k : ℤ} (hP : Dle P k) : Dle (-P) k :=
  fun i hi => by rw [coeff_neg, hP i hi, neg_zero]

lemma Dle.sub {P Q : R[X]} {k : ℤ} (hP : Dle P k) (hQ : Dle Q k) : Dle (P - Q) k := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

lemma Dle.mul {P Q : R[X]} {k l : ℤ} (hP : Dle P k) (hQ : Dle Q l) : Dle (P * Q) (k + l) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  have hx : x.1 + x.2 = i := by simpa using hx
  by_cases h1 : k < (x.1 : ℤ)
  · rw [hP _ h1, zero_mul]
  · rw [hQ x.2 (by push_cast [← hx] at hi; omega), mul_zero]

lemma dle_of_natDegree_le {P : R[X]} {n : ℕ} (h : P.natDegree ≤ n) : Dle P n :=
  fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)

lemma dle_one : Dle (1 : R[X]) 0 := dle_of_natDegree_le (by simp)

lemma dle_C (c : R) : Dle (C c) 0 := dle_of_natDegree_le (by simp)

lemma Dle.C_mul {P : R[X]} {k : ℤ} (h : Dle P k) (c : R) : Dle (C c * P) k := by
  simpa using (dle_C c).mul h

/-- A numerator with no coefficient beyond `deg W - 2` has no residue. -/
lemma resP_eq_zero_of_dle [Nontrivial R] {W N : R[X]} (hW : W.Monic) (hpos : 1 ≤ W.natDegree)
    (hN : Dle N ((W.natDegree : ℤ) - 2)) : resP W N = 0 := by
  have hdeg : N.degree < W.degree := by
    rw [degree_eq_natDegree hW.ne_zero, degree_lt_iff_coeff_zero]
    intro m hm
    exact hN m (by exact_mod_cast (show (W.natDegree : ℤ) - 2 < m by
      have : (W.natDegree : ℤ) ≤ m := by exact_mod_cast hm
      omega))
  rw [resP_def, (modByMonic_eq_self_iff hW).2 hdeg]
  exact hN _ (by omega)

end Dle

/-! ### The weight `max(2 deg P, 2 deg Q + 2g + 1)` -/

section Weight

variable {R : Type*} [CommRing R]

/-- `P + Q y` has weight at most `2μ` at `∞`: `deg P ≤ μ`, `deg Q ≤ μ - g - 1`. -/
def Bnd (g : ℕ) (μ : ℤ) (P Q : R[X]) : Prop := Dle P μ ∧ Dle Q (μ - g - 1)

/-- The weight is subadditive: `(P₁ + Q₁ y)(P₂ + Q₂ y) = (P₁P₂ + Q₁Q₂ f) + (P₁Q₂ + Q₁P₂) y`. -/
lemma Bnd.mul {g : ℕ} {f : R[X]} (hf : Dle f (2 * g + 1)) {μ ν : ℤ} {P₁ Q₁ P₂ Q₂ : R[X]}
    (h₁ : Bnd g μ P₁ Q₁) (h₂ : Bnd g ν P₂ Q₂) :
    Bnd g (μ + ν) (P₁ * P₂ + Q₁ * Q₂ * f) (P₁ * Q₂ + Q₁ * P₂) := by
  refine ⟨(h₁.1.mul h₂.1).add (((h₁.2.mul h₂.2).mul hf).mono (by omega)),
    ((h₁.1.mul h₂.2).mono (by omega)).add ((h₁.2.mul h₂.1).mono (by omega))⟩

/-- `(a + b y)^j = P_j + Q_j y`. -/
noncomputable def tr (a b f : R[X]) : ℕ → R[X] × R[X]
  | 0 => (1, 0)
  | j + 1 => (a * (tr a b f j).1 + b * (tr a b f j).2 * f, a * (tr a b f j).2 + b * (tr a b f j).1)

lemma tr_bnd {g : ℕ} {a b f : R[X]} (hf : Dle f (2 * g + 1)) {e : ℤ} (hab : Bnd g e a b)
    (j : ℕ) : Bnd g (j * e) (tr a b f j).1 (tr a b f j).2 := by
  induction j with
  | zero => exact ⟨(dle_one (R := R)).mono (by simp), dle_zero _⟩
  | succ j ih =>
    have := Bnd.mul hf hab ih
    exact ⟨this.1.mono (by push_cast; linarith), this.2.mono (by push_cast; linarith)⟩

end Weight

/-! ### The branches -/

variable {p : ℕ} [hp : Fact p.Prime]

lemma pow_branch (a b f : ℤ_[p][X]) {Y : PowerSeries ℤ_[p]} (hY : Y ^ 2 = (f : PowerSeries ℤ_[p]))
    (s : PowerSeries ℤ_[p]) (hs : s ^ 2 = 1) (j : ℕ) :
    ((a : PowerSeries ℤ_[p]) + s * (b : PowerSeries ℤ_[p]) * Y) ^ j =
      ((tr a b f j).1 : PowerSeries ℤ_[p]) + s * ((tr a b f j).2 : PowerSeries ℤ_[p]) * Y := by
  induction j with
  | zero => simp [tr]
  | succ j ih =>
    rw [pow_succ, ih]
    simp only [tr, Polynomial.coe_add, Polynomial.coe_mul]
    linear_combination (↑(tr a b f j).2 * ↑b * Y ^ 2) * hs + (↑(tr a b f j).2 * ↑b) * hY

lemma res_ps {W : ℤ_[p][X]} (hW : Dist W) (N : ℤ_[p][X]) : res W (ps N) = resP W N := by
  have := (res_mul_ps hW (integral_one (p := p)).growth N).2
  rw [one_mul] at this
  rw [this, tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_one, ite_eq_right hn, zero_mul])]
  simp

/-- **The residue theorem, one disc, through the trace.** -/
theorem residue_one_disc {g : ℕ} {f a b H D : ℤ_[p][X]} {Y Yinv v : PowerSeries ℤ_[p]} {e : ℕ}
    (hf : Dle f (2 * g + 1)) (hY : Y ^ 2 = (f : PowerSeries ℤ_[p])) (hYi : Y * Yinv = 1)
    (hab : Bnd g e a b) (hH : Dle H ((g : ℤ) - 1))
    (hD : Dist D) (hDe : D.natDegree = e)
    (hι : (a : PowerSeries ℤ_[p]) - (b : PowerSeries ℤ_[p]) * Y = (D : PowerSeries ℤ_[p]) * v) (j : ℕ) (hj : 1 ≤ j) :
    res (D ^ j) (toQ ((H : PowerSeries ℤ_[p]) * Yinv) *
      toQ ((a : PowerSeries ℤ_[p]) + (b : PowerSeries ℤ_[p]) * Y) ^ j) = 0 := by
  set P := (tr a b f j).1
  set Q := (tr a b f j).2
  have hp := pow_branch a b f hY 1 (by ring) j
  have hm := pow_branch a b f hY (-1) (by ring) j
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hp hm
  rw [hι] at hm
  -- `H Y⁻¹ (a + bY)^j = H Y⁻¹ v^j D^j + 2 H Q`
  have key : (H : PowerSeries ℤ_[p]) * Yinv * ((a : PowerSeries ℤ_[p]) + (b : PowerSeries ℤ_[p]) * Y) ^ j =
      ((H : PowerSeries ℤ_[p]) * Yinv * v ^ j) * ((D ^ j : ℤ_[p][X]) : PowerSeries ℤ_[p]) + ((C 2 * H * Q : ℤ_[p][X]) : PowerSeries ℤ_[p]) := by
    rw [hp, Polynomial.coe_pow]
    have : ((D : PowerSeries ℤ_[p]) * v) ^ j = (P : PowerSeries ℤ_[p]) - Q * Y := hm
    simp only [Polynomial.coe_mul, Polynomial.coe_C]
    rw [show (PowerSeries.C (2 : ℤ_[p])) = 2 from map_ofNat _ 2]
    linear_combination (-(H : PowerSeries ℤ_[p]) * Yinv) * this +
      (2 * (H : PowerSeries ℤ_[p]) * Q) * hYi
  have hD' := hD.pow j
  rw [← map_pow, ← map_mul, key, map_add, map_mul, toQ_coe,
    toQ_coe, res_add hD' ((integral_toQ _).growth.mul_integral (integral_ps _))
      (integral_ps _).growth, res_mul_self hD' (integral_toQ _).growth, zero_add, res_ps hD']
  -- the polynomial part: degree `≤ je - 2`
  suffices hz : resP (D ^ j) (C 2 * H * Q) = 0 by rw [hz]; simp
  rcases Nat.eq_zero_or_pos e with he | he
  · rw [resP_of_natDegree_eq_zero hD'.1 (by rw [hD.1.natDegree_pow, hDe, he, mul_zero])]
  apply resP_eq_zero_of_dle hD'.1 (by rw [hD.1.natDegree_pow, hDe]; nlinarith)
  rw [hD.1.natDegree_pow, hDe]
  have hQ := (tr_bnd hf hab j).2
  have := ((hH.C_mul 2).mul hQ)
  refine this.mono ?_
  push_cast; nlinarith

/-! ### Composition: the one-disc tiny Abel theorem with no residue hypothesis -/

/-- Regularity at `∞` by parity: `deg(A² - B² f) ≤ 2e` gives `deg A ≤ e`, `deg B ≤ e - g - 1`. -/
lemma deg_bounds {g e : ℕ} {f A B : ℤ_[p][X]} (hf : f.natDegree = 2 * g + 1)
    (h : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * e) : Bnd g e A B := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  rcases eq_or_ne B 0 with rfl | hB
  · refine ⟨dle_of_natDegree_le (n := e) ?_ |>.mono le_rfl, dle_zero _⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      natDegree_pow] at h
    omega
  have h1 : (B ^ 2 * f).natDegree = 2 * B.natDegree + (2 * g + 1) := by
    rw [natDegree_mul (pow_ne_zero 2 hB) hf0, natDegree_pow, hf]
  have h2 : (A ^ 2).natDegree = 2 * A.natDegree := natDegree_pow A 2
  have hne : (A ^ 2).natDegree ≠ (B ^ 2 * f).natDegree := by rw [h1, h2]; omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, h1] at h
    rw [h1, h2] at hlt
    exact ⟨(dle_of_natDegree_le le_rfl).mono (by omega),
      (dle_of_natDegree_le le_rfl).mono (by omega)⟩
  · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, h2] at h
    rw [h1, h2] at hlt
    exact ⟨(dle_of_natDegree_le le_rfl).mono (by omega),
      (dle_of_natDegree_le le_rfl).mono (by omega)⟩

/-- `c = A.coeff e` is a unit (from `A + B Y = Z u` with `u` a unit, and `spec_lift`). -/
lemma spec_coeff_isUnit {f A B : ℤ_[p][X]} {Y : PowerSeries ℤ_[p]} {e : ℕ}
    (h : SpecHyp f A B Y e) {Z : ℤ_[p][X]} {u v : PowerSeries ℤ_[p]} (hZ : Dist Z)
    (hZe : Z.natDegree = e) (hZu : (A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y = Z * u)
    (huv : u * v = 1) : IsUnit (A.coeff e) := by
  -- read it off `spec_disc`'s `uu = c⁻¹ u` being integral with an integral inverse
  obtain ⟨⟨B₁, hB₁⟩, ⟨A₁, hA₁⟩⟩ := spec_lift h
  by_contra hnu
  have hc0 : (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (A.coeff e) = 0 := by
    rw [toZMod_eq_zero_iff]
    show A.coeff e ∈ Ideal.span {(p : ℤ_[p])}
    rw [← PadicInt.maximalIdeal_eq_span_p]; exact (IsLocalRing.mem_maximalIdeal _).2 hnu
  have hred := congrArg (PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) hZu
  rw [map_add, map_mul, map_mul, ← Polynomial.polynomial_map_coe,
    ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, hZ.map_red, hZe, hB₁,
    hA₁] at hred
  have hp0 : (C (p : ℤ_[p])).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) = 0 := by
    rw [map_C, map_natCast, ZMod.natCast_self, C_0]
  have hcm : (C (A.coeff e)).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) = 0 := by
    rw [map_C, hc0, C_0]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hp0,
    hcm] at hred
  simp only [zero_mul, add_zero, Polynomial.coe_zero, Polynomial.coe_pow,
    Polynomial.coe_X] at hred
  have hX : (PowerSeries.X : PowerSeries (ZMod p)) ^ e ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hu0 := (mul_eq_zero.1 hred.symm).resolve_left hX
  have := congrArg (PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) huv
  rw [map_mul, hu0, zero_mul, map_one] at this
  exact zero_ne_one this

/-- **The one-disc tiny Abel theorem, J2 + J3.** For `y² = f` (`deg f = 2g + 1`), a base point with
`ȳ₀ ≠ 0`, `φ₀ = (A + B y) / D` with the divisor facts, and `ω = H(x) dx / y` holomorphic
(`deg H ≤ g - 1`) with integral `F` (`F' = ω`): `∑_{zeros} F = ∑_{poles} F`. The residue theorem is
now proved (`residue_one_disc`), not assumed. Remaining inputs: the divisor facts (`SpecHyp`, with
`hιD` its precise form `A - B Y = D u'`), the Weierstrass data `A + B Y = Z u`, and the branch `Y`
(`Y² = f`). -/
theorem tiny_abel_one_disc {g : ℕ} {f A B H : ℤ_[p][X]} {Y Yinv : PowerSeries ℤ_[p]} {e : ℕ}
    (h : SpecHyp f A B Y e) (hf : f.natDegree = 2 * g + 1)
    (hY : Y ^ 2 = (f : PowerSeries ℤ_[p])) (hYi : Y * Yinv = 1)
    {Z D : ℤ_[p][X]} {u v u' : PowerSeries ℤ_[p]} (hZ : Dist Z)
    (hZe : Z.natDegree = e) (hZu : (A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y = Z * u)
    (huv : u * v = 1) (hD : Dist D) (hDe : D.natDegree = e)
    (hιD : (A : PowerSeries ℤ_[p]) - (B : PowerSeries ℤ_[p]) * Y = (D : PowerSeries ℤ_[p]) * u')
    (hH : Dle H ((g : ℤ) - 1)) {F : PowerSeries ℚ_[p]}
    (hF : PowerSeries.derivative F = toQ ((H : PowerSeries ℤ_[p]) * Yinv)) :
    res Z (F * ps (derivative Z)) - res D (F * ps (derivative D)) = 0 := by
  obtain ⟨ci, hci⟩ := (spec_coeff_isUnit h hZ hZe hZu huv).exists_right_inv
  set c := A.coeff e
  set a : ℤ_[p][X] := C ci * A - D
  set b : ℤ_[p][X] := C ci * B
  have hAB := deg_bounds hf h.hinf
  have hab : Bnd g e a b :=
    ⟨(hAB.1.C_mul ci).sub (dle_of_natDegree_le hDe.le), hAB.2.C_mul ci⟩
  have hfd : Dle f (2 * g + 1) := dle_of_natDegree_le (n := 2 * g + 1) hf.le |>.mono (by push_cast; rfl)
  have hι : (a : PowerSeries ℤ_[p]) - (b : PowerSeries ℤ_[p]) * Y =
      (D : PowerSeries ℤ_[p]) * (PowerSeries.C ci * u' - 1) := by
    simp only [a, b, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]
    linear_combination PowerSeries.C ci * hιD
  have hcq : ((ci : ℤ_[p]) : ℚ_[p]) = (c : ℚ_[p])⁻¹ := by
    have hm : (c : ℚ_[p]) * (ci : ℚ_[p]) = 1 := by
      rw [← PadicInt.coe_mul, hci, PadicInt.coe_one]
    exact (inv_eq_of_mul_eq_one_right hm).symm
  refine tiny_abel_of_spec h hZ hZe hZu huv hD hDe (integral_toQ _) hF (fun j hj => ?_)
  have heq : (c : ℚ_[p])⁻¹ • toQ ((A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y) - ps D =
      toQ ((a : PowerSeries ℤ_[p]) + (b : PowerSeries ℤ_[p]) * Y) := by
    simp only [a, b, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, map_add, map_sub,
      map_mul, toQ_coe, PowerSeries.map_C, PowerSeries.smul_eq_C_mul]
    rw [show PadicInt.Coe.ringHom ci = (c : ℚ_[p])⁻¹ from hcq]
    ring
  rw [heq]
  exact residue_one_disc hfd hY hYi hab hH hD hDe hι j hj

end Risch.Jac.Padic

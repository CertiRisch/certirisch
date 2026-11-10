import Risch.Hyp.Defs
import Risch.G0.Param
import Risch.Rational.LogResultant

/-!
# ADR 0011 S1: the checks (H1, H2, H3, H7, H9)

The signed-off statements of ADR 0011 (Appendix A, draft v2) about the checks alone:
- **H1** `checkCurve_irreducible`: a checked curve is squarefree of degree `≥ 3` over every field
  of characteristic 0, and `Y² − P` is irreducible over `K(x)`;
- **H2** `toH_sound`: the meaning of `toH`;
- **H3** `HypRealization.deriv`: the derivation in a realization;
- **H7** `checkLin_incons_sound`: an accepted inconsistency vector excludes every bounded
  polynomial solution over `C` (on a checked curve);
- **H9** `rischHyp_refused_iff`: the refusal reasons.
-/

universe u

namespace Risch.Hyp

open Risch Risch.Run Risch.G0 Polynomial
open scoped Differential

local notation "τ" => CompPoly.CPolynomial.toPoly

/-! ## Polynomials in `ℚ(x)` -/

/-- A level-0 element as a reduced fraction. -/
abbrev asFrac (g : Lvl 0) : Frac ℚ := g

/-- The polynomial over `ℚ` a reduced fraction's numerator denotes. -/
noncomputable def numQ (g : Lvl 0) : ℚ[X] := τ (asFrac g).1.num

/-- The signed-off statements' `Frac.toRFEquiv g` is `toR0 g`. -/
lemma toRFEquiv_eq (g : Lvl 0) : Frac.toRFEquiv g = toR0 g := rfl

/-- A reduced fraction's `toRF` has its representative's numerator and denominator. -/
lemma toRF_num_den (g : Lvl 0) :
    (toR0 g).num = numQ g ∧ (toR0 g).denom = τ (asFrac g).1.den := by
  have hcop := Risch.Poly.isCoprime_of_gcdMonic_eq_one (asFrac g).2.2
  have hmon := (CompPoly.CPolynomial.monic_toPoly_iff (asFrac g).1.den).mp (asFrac g).2.1
  exact num_denom_div_of_isCoprime (K := ℚ) hcop hmon

lemma toRF_num (g : Lvl 0) : (toR0 g).num = numQ g := (toRF_num_den g).1

lemma pcoeff_eq (g : Lvl 0) (i : ℕ) : pcoeff g i = (numQ g).coeff i :=
  CompPoly.CPolynomial.coeff_toPoly _ _

lemma pdeg_eq (g : Lvl 0) : pdeg g = (numQ g).natDegree :=
  CompPoly.CPolynomial.natDegree_toPoly _

/-- A fraction with `isPoly` denotes its numerator. -/
lemma toRF_of_isPoly {g : Lvl 0} (h : isPoly g = true) :
    toR0 g = algebraMap ℚ[X] (RatFunc ℚ) (numQ g) := by
  have hmon : (τ (asFrac g).1.den).Monic :=
    (CompPoly.CPolynomial.monic_toPoly_iff _).mp (asFrac g).2.1
  have h0 : (τ (asFrac g).1.den).natDegree = 0 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]
    simpa [isPoly] using h
  have h1 : τ (asFrac g).1.den = 1 := Polynomial.Monic.natDegree_eq_zero hmon |>.mp h0
  rw [← RatFunc.num_div_denom (toR0 g), (toRF_num_den g).1, (toRF_num_den g).2, h1,
    map_one, div_one]

/-- `d/dx` on `ℚ(x)` is `d/dX` on `RatFunc ℚ`. -/
lemma toR0_D0 (g : Lvl 0) : toR0 (D0 g) = ratDeriv (toR0 g) := by
  have h := chain_rule0 (M := RatFunc ℚ) toR0 g
  have hx : (toR0 (Lvl.x 0))′ = 1 := by
    rw [toR0_x]
    change ratDeriv _ = 1
    rw [← RatFunc.algebraMap_X, ratDeriv_algebraMap]; simp
  rw [hx, mul_one] at h
  exact h.symm

/-- `D0` on a polynomial is its derivative. -/
lemma toR0_D0_of_isPoly {g : Lvl 0} (h : isPoly g = true) :
    toR0 (D0 g) = algebraMap ℚ[X] (RatFunc ℚ) (derivative (numQ g)) := by
  rw [toR0_D0, toRF_of_isPoly h, ratDeriv_algebraMap]

/-- A squarefree polynomial of positive degree is not a square in `K(x)`. -/
lemma not_sq_of_squarefree {K : Type*} [Field K] {p : K[X]} (hp : Squarefree p)
    (hd : 1 ≤ p.natDegree) (f : RatFunc K) : f ^ 2 ≠ algebraMap K[X] (RatFunc K) p := by
  intro hf
  have hden : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hmul : algebraMap K[X] (RatFunc K) (f.num ^ 2) =
      algebraMap K[X] (RatFunc K) (p * f.denom ^ 2) := by
    have hd0 : algebraMap K[X] (RatFunc K) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hden
    have e := RatFunc.num_div_denom f
    rw [← e, div_pow, div_eq_iff (pow_ne_zero 2 hd0)] at hf
    rw [map_mul, map_pow, map_pow, hf]
  have heq := RatFunc.algebraMap_injective K hmul
  have hcop : IsCoprime (f.num ^ 2) (f.denom ^ 2) :=
    (RatFunc.isCoprime_num_denom f).pow
  have hu : IsUnit (f.denom ^ 2) :=
    hcop.isUnit_of_dvd' ⟨p, by rw [heq]; ring⟩ dvd_rfl
  have hd1 : f.denom = 1 :=
    (RatFunc.monic_denom f).isUnit_iff.mp (isUnit_pow_iff (by norm_num) |>.mp hu)
  rw [hd1, one_pow, mul_one] at heq
  have hn : IsUnit f.num := hp f.num ⟨1, by rw [← heq]; ring⟩
  have : p.natDegree = 0 := by
    rw [← heq, natDegree_pow, natDegree_eq_zero_of_isUnit hn, mul_zero]
  omega

/-- A checked curve's `P` is separable of degree `≥ 3` over every field of characteristic 0. -/
lemma checkCurve_separable {inp : HypInput} {c : HypCert} (h : checkCurve inp c = true)
    (K : Type*) [Field K] [CharZero K] :
    ((numQ inp.P).map (algebraMap ℚ K)).Separable ∧
      3 ≤ ((numQ inp.P).map (algebraMap ℚ K)).natDegree := by
  simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hP, hdeg⟩, hs⟩, ht⟩, hb⟩ := h
  have hb' := congrArg toR0 hb
  rw [map_add, map_mul, map_mul, map_one, toR0_D0_of_isPoly hP,
    toRF_of_isPoly hP, toRF_of_isPoly hs, toRF_of_isPoly ht, ← map_mul, ← map_mul,
    ← map_add, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hb'
  have hbq := RatFunc.algebraMap_injective ℚ hb'
  refine ⟨⟨(numQ c.s).map (algebraMap ℚ K), (numQ c.t).map (algebraMap ℚ K), ?_⟩, ?_⟩
  · rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add,
      hbq, Polynomial.map_one]
  · rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, ← pdeg_eq]; exact hdeg

/-- **H1** (ADR 0011, signed off). A checked curve: `P` squarefree of degree `≥ 3`, so `Y² − P` is
irreducible over `C(x)` for every field `C` of characteristic 0. -/
theorem checkCurve_irreducible {inp : HypInput} {c : HypCert} (h : checkCurve inp c = true)
    (K : Type) [Field K] [CharZero K] :
    let Pk : Polynomial K := (Frac.toRFEquiv inp.P).num.map (algebraMap ℚ K)
    Squarefree Pk ∧ 3 ≤ Pk.natDegree ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) Pk)) := by
  intro Pk
  have hPk : Pk = (numQ inp.P).map (algebraMap ℚ K) := by
    simp only [Pk, toRFEquiv_eq, toRF_num]
  obtain ⟨hsep, h3⟩ := checkCurve_separable h K
  rw [← hPk] at hsep h3
  refine ⟨hsep.squarefree, h3, ?_⟩
  exact X_pow_sub_C_irreducible_of_prime Nat.prime_two
    (not_sq_of_squarefree hsep.squarefree (by omega))

/-! ## H2: the meaning of `toH` -/

section Real

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The value `a + b·y` of an element of `ℚ(x)[y]/(y² − P)` in a realization. -/
def HElt.val {inp : HypInput} (R : HypRealization inp C L) (u : HElt) : L :=
  R.ev u.a + R.ev u.b * R.y

set_option linter.unusedSectionVars false in
lemma HElt.val_mul {inp : HypInput} (R : HypRealization inp C L) (u v : HElt) :
    HElt.val R (HElt.mul inp.P u v) = HElt.val R u * HElt.val R v := by
  simp only [HElt.val, HElt.mul, map_add, map_mul]
  linear_combination (-(R.ev u.b * R.ev v.b)) * R.rad

set_option linter.unusedSectionVars false in
lemma HElt.val_pow {inp : HypInput} (R : HypRealization inp C L) (u : HElt) (k : ℕ) :
    HElt.val R (HElt.pow inp.P u k) = HElt.val R u ^ k := by
  induction k with
  | zero => simp [HElt.val, HElt.pow]
  | succ k ih => rw [HElt.pow, HElt.val_mul, ih, pow_succ]

set_option linter.unusedSectionVars false in
lemma HElt.val_inv {inp : HypInput} (R : HypRealization inp C L) {u v : HElt}
    (h : HElt.inv? inp.P u = some v) : HElt.val R v = (HElt.val R u)⁻¹ := by
  simp only [HElt.inv?] at h
  split_ifs at h with hn
  cases h
  have hN : R.ev (u.a ^ 2 - u.b ^ 2 * inp.P) ≠ 0 := (map_ne_zero R.ev).mpr hn
  have hN' : R.ev u.a ^ 2 - R.ev u.b ^ 2 * R.y ^ 2 ≠ 0 := by
    simpa [map_sub, map_mul, map_pow, R.rad] using hN
  symm
  apply inv_eq_of_mul_eq_one_right
  simp only [HElt.val, map_div₀, map_neg, map_sub, map_mul, map_pow, ← R.rad]
  field_simp
  ring

set_option linter.unusedSectionVars false in
/-- **H2** (ADR 0011, signed off). The meaning of `toH`: in a realization, a source expression's
value is `a + b·y`. -/
theorem toH_sound {inp : HypInput} (R : HypRealization inp C L) {e : XYExpr} {u : HElt}
    (h : toH inp.P e = some u) :
    e.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0) = R.ev u.a + R.ev u.b * R.y := by
  change _ = HElt.val R u
  induction e generalizing u with
  | x => cases h; simp [HElt.val, XYExpr.eval]
  | y => cases h; simp [HElt.val, XYExpr.eval]
  | gen i => cases h
  | rat q => cases h; simp [HElt.val, XYExpr.eval]
  | add a b iha ihb =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    simp only [XYExpr.eval, iha ha, ihb hb, HElt.val, HElt.add, map_add]; ring
  | neg a iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    simp only [XYExpr.eval, iha ha, HElt.val, HElt.neg, map_neg]; ring
  | mul a b iha ihb =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    rw [XYExpr.eval, iha ha, ihb hb, HElt.val_mul]
  | inv a iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, hv⟩ := h
    rw [XYExpr.eval, iha ha, HElt.val_inv R hv]
  | pow a k iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    rw [XYExpr.eval, iha ha, HElt.val_pow]

/-! ## H3: the derivation in a realization -/

set_option linter.unusedSectionVars false in
/-- **H3** (ADR 0011, signed off). The derivation in a realization: `ev` intertwines `d/dx`, and
`y′ = (P′/(2P))·y`. -/
theorem HypRealization.deriv {inp : HypInput} (R : HypRealization inp C L)
    (hP : inp.P ≠ 0) (g : Lvl 0) :
    (R.ev g)′ = R.ev (D0 g) ∧ R.y′ = R.ev (D0 inp.P / (2 * inp.P)) * R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hD : ∀ g, (R.ev g)′ = R.ev (D0 g) := fun g => by
    rw [chain_rule0 R.ev g, R.x_deriv, mul_one]; rfl
  refine ⟨hD g, ?_⟩
  have hPe : R.ev inp.P ≠ 0 := (map_ne_zero R.ev).mpr hP
  have hy : R.y ≠ 0 := by
    rintro h0; apply hPe; rw [← R.rad, h0]; ring
  have h2 : (2 : L) * R.y * R.y′ = R.ev (D0 inp.P) := by
    rw [← hD, ← R.rad, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have h2' : (2 : L) ≠ 0 := two_ne_zero
  rw [map_div₀, map_mul, map_ofNat, ← h2, ← R.rad]
  field_simp

end Real

/-! ## H7: the inconsistency vector -/

/-- `numQ (2·g) = 2·numQ g`. -/
lemma numQ_two_mul (g : Lvl 0) : numQ (2 * g) = 2 * numQ g := by
  rw [← toRF_num, ← toRF_num]
  set f := toR0 g
  have hf : toR0 (2 * g) = algebraMap ℚ[X] (RatFunc ℚ) (2 * f.num) /
      algebraMap ℚ[X] (RatFunc ℚ) f.denom := by
    rw [map_mul, map_mul, mul_div_assoc, RatFunc.num_div_denom, map_ofNat, map_ofNat]
  have h2 : IsUnit (2 : ℚ[X]) := by
    have e : Polynomial.C (2 : ℚ) = 2 := map_ofNat Polynomial.C 2
    exact e ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr two_ne_zero)
  have hcop : IsCoprime (2 * f.num) f.denom :=
    (isCoprime_mul_unit_left_left h2 _ _).mpr (RatFunc.isCoprime_num_denom f)
  rw [hf, (num_denom_div_of_isCoprime hcop (RatFunc.monic_denom f)).1]

/-- The columns: `Lop P xʲ` is the polynomial `2P·(xʲ)′ + P′·xʲ`. -/
lemma numQ_Lop_xpow {P : Lvl 0} (hP : isPoly P = true) (j : ℕ) :
    numQ (Lop P (xpow j)) = 2 * numQ P * derivative (X ^ j) + derivative (numQ P) * X ^ j := by
  have hx : toR0 (xpow j) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ j) := by
    rw [xpow, map_pow, toR0_x, map_pow, RatFunc.algebraMap_X]
  have h : toR0 (Lop P (xpow j)) = algebraMap ℚ[X] (RatFunc ℚ)
      (2 * numQ P * derivative (X ^ j) + derivative (numQ P) * X ^ j) := by
    rw [Lop, map_add, map_mul, map_mul, map_mul, toR0_D0, toR0_D0, hx,
      toRF_of_isPoly hP, ratDeriv_algebraMap, ratDeriv_algebraMap, map_ofNat]
    simp only [map_add, map_mul, map_ofNat]
  rw [← toRF_num, h, RatFunc.num_algebraMap]

section Lin

variable {C : Type u} [Field C] [CharZero C]

/-- The linear form of an inconsistency vector, on `C[X]`. -/
noncomputable def linForm (l : List (ℚ × ℕ)) : C[X] →+ C where
  toFun f := (l.map fun p => algebraMap ℚ C p.1 * f.coeff p.2).sum
  map_zero' := by simp
  map_add' f g := by simp [mul_add, List.sum_map_add]

lemma linForm_C_mul (l : List (ℚ × ℕ)) (a : C) (f : C[X]) :
    linForm l (Polynomial.C a * f) = a * linForm l f := by
  simp only [linForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_C_mul]
  rw [← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro p _; ring

lemma linForm_map (l : List (ℚ × ℕ)) (q : ℚ[X]) :
    linForm (C := C) l (q.map (algebraMap ℚ C)) =
      algebraMap ℚ C ((l.map fun p => p.1 * q.coeff p.2).sum) := by
  simp only [linForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_map, map_list_sum,
    List.map_map]
  congr 1; apply List.map_congr_left; intro p _; simp

omit [CharZero C] in
/-- The operator `b ↦ 2P·b′ + P′·b` over `C`. -/
noncomputable def lopC (P : C[X]) : C[X] →+ C[X] where
  toFun b := 2 * P * derivative b + derivative P * b
  map_zero' := by simp
  map_add' f g := by simp only [derivative_add]; ring

omit [CharZero C] in
lemma lopC_C_mul (P : C[X]) (a : C) (f : C[X]) :
    lopC P (Polynomial.C a * f) = Polynomial.C a * lopC P f := by
  simp only [lopC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, derivative_C_mul]; ring

end Lin

set_option linter.unusedSectionVars false in
/-- **H7** (ADR 0011, signed off, with `hc`). On a checked curve, an inconsistency vector
excludes every polynomial solution over `C`, of the bounded degree. -/
theorem checkLin_incons_sound {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {inp : HypInput} {c : HypCert} {lam : List ℚ}
    (hc : checkCurve inp c = true)
    (hl : c.lin = .incons lam) (hlin : checkLin inp c = true) (b : Polynomial C)
    (hb : b = 0 ∨ (b.natDegree : ℤ) ≤ degBound inp c) :
    2 * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * Polynomial.derivative b
      + Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * b
      ≠ 2 * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv (crOf inp c)).num := by
  have hP : isPoly inp.P = true := by
    simp only [checkCurve, Bool.and_eq_true] at hc; exact hc.1.1.1.1
  simp only [checkLin, hl, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hlin
  obtain ⟨hcol, hrhs⟩ := hlin
  set l := lam.zipIdx
  set N := degBound inp c
  rw [toRFEquiv_eq, toRFEquiv_eq, toRF_num, toRF_num]
  set PC := (numQ inp.P).map (algebraMap ℚ C)
  have hlop : ∀ f, 2 * PC * derivative f + derivative PC * f = lopC PC f := fun _ => rfl
  rw [hlop]
  intro heq
  -- the right side is not killed
  have hR : linForm l (2 * (numQ (crOf inp c)).map (algebraMap ℚ C)) ≠ 0 := by
    have : (2 : C[X]) * (numQ (crOf inp c)).map (algebraMap ℚ C) =
        (numQ (2 * crOf inp c)).map (algebraMap ℚ C) := by
      rw [numQ_two_mul, Polynomial.map_mul, Polynomial.map_ofNat]
    rw [this, linForm_map]
    simp_rw [← pcoeff_eq]
    exact (map_ne_zero (algebraMap ℚ C)).mpr hrhs
  -- every column is killed
  have hcolC : ∀ j : ℕ, (j : ℤ) ≤ N → linForm l (lopC PC (X ^ j)) = 0 := by
    intro j hj
    have hj' : j < N.toNat.succ := by omega
    rcases hcol j hj' with hneg | h0
    · omega
    have : lopC PC (X ^ j) = (numQ (Lop inp.P (xpow j))).map (algebraMap ℚ C) := by
      rw [numQ_Lop_xpow hP]
      simp only [lopC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PC, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_ofNat, derivative_map, Polynomial.map_pow, map_X]
      simp [derivative_X_pow]
    rw [this, linForm_map]
    simp_rw [← pcoeff_eq]
    rw [h0, map_zero]
  apply hR
  rw [← heq]
  rcases hb with rfl | hb
  · simp
  rw [b.as_sum_range_C_mul_X_pow, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [lopC_C_mul, linForm_C_mul, hcolC j (by
    have := Finset.mem_range.mp hj; omega), mul_zero]

/-! ## H9: the refusal reasons -/

/-- **H9** (ADR 0011, signed off). Each refusal reason occurs exactly when the run's checks fail
in order. -/
theorem rischHyp_refused_iff (prod : HypInput → Option HypCert) (inp : HypInput) :
    (rischHyp prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (∀ c, prod inp = some c →
      (rischHyp prod inp = .refused .notCurve ↔ checkCurve inp c = false) ∧
      (rischHyp prod inp = .refused .sourceMismatch ↔
        checkCurve inp c = true ∧ checkSrcH inp = false) ∧
      (rischHyp prod inp = .refused .hermiteRejected ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = false) ∧
      (rischHyp prod inp = .refused .residueAtInfinity ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = true ∧
        checkInf inp c = false) ∧
      (rischHyp prod inp = .refused .linRejected ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = true ∧
        checkInf inp c = true ∧ checkLin inp c = false)) := by
  refine ⟨?_, fun c hc => ?_⟩
  · unfold rischHyp
    cases h : prod inp with
    | none => simp
    | some c =>
      simp only [reduceCtorEq, iff_false]
      split_ifs <;> (try split) <;> simp
  · simp only [rischHyp, hc]
    split_ifs with h1 h2 h3 h4 h5 <;> (try split) <;> simp_all

end Risch.Hyp

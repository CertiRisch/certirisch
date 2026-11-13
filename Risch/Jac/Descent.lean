import Risch.Jac.Rep

/-!
# Descent to `ℚ(√d)` (ADR 0023 V6, `principal_descent`; stage J5j)

If `N·(E − B)` is principal over `C`, it is the divisor of `(A + B₁·y)/u_B^N` with `A, B₁` over
`ℚ(√d)`, in every realization. The route (statement as signed off; the proof differs from the ADR's
sketch, see its build record):
* **functions over `ℚ(√d)`** (`Fn`): `(a + b·y)/den`, with products and inverses, and their image
  `Fn.ev` in any realization;
* **the chain with its functions**: V2 (`(y + v)/u`) and V3 (`d(x)`) give, for Cantor's
  `R = red(N·E + N·ιB)`, a function `Φ` over `ℚ(√d)` with `div Φ = N·E + N·ιB − div R` in every
  realization;
* **reduced representatives are unique** (`reduced_principal`): a principal reduced `R` is `0`;
* so `div(Φ/u_B^N) = N·(E − B)` everywhere; `Φ` has no finite poles, so it is `A + B₁·y` (J5b), and
  `A, B₁` are over `ℚ(√d)` because the divisibility `den ∣ a` descends along `σ`;
* **the rational clause**, by conjugation: the normalized solution is `star`-fixed.
-/

namespace Risch.Jac

open Risch Risch.Hyp Risch.Tor.AJ Polynomial HahnSeries Kinds Places CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-! ## Functions `(a + b·y)/den` over a field -/

/-- A function `(a + b·y)/den`, as polynomial data. -/
structure Fn (K : Type) [Field K] where
  a : K[X]
  b : K[X]
  den : K[X]

namespace Fn

variable {K : Type} [Field K]

/-- `1`. -/
noncomputable def one : Fn K := ⟨1, 0, 1⟩

/-- A polynomial in `x`. -/
noncomputable def ofPoly (p : K[X]) : Fn K := ⟨p, 0, 1⟩

/-- The product, with `y² = P`. -/
noncomputable def mul (P : K[X]) (f g : Fn K) : Fn K :=
  ⟨f.a * g.a + f.b * g.b * P, f.a * g.b + f.b * g.a, f.den * g.den⟩

/-- The inverse `den·(a − b·y)/(a² − b²·P)`. -/
noncomputable def inv (P : K[X]) (f : Fn K) : Fn K := ⟨f.den * f.a, -(f.den * f.b), f.a ^ 2 - f.b ^ 2 * P⟩

end Fn

section Ev

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
  {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C)

/-- The image of `(a + b·y)/den` in a realization, through `σ`. -/
noncomputable def Fn.ev (f : Fn (QF d)) : L :=
  (xr R (f.a.map σ) + xr R (f.b.map σ) * R.y) / xr R (f.den.map σ)

include hc in
lemma y_sq_PQ : R.y ^ 2 = xr R ((tp (polyQF d inp.P)).map σ) := by
  rw [R.rad, HypRealization.ev_eq, show iota inp.P = Pc (C := C) inp from rfl, Pc_eq' hc,
    tp_polyQF_map σ inp]; rfl

lemma Fn.ev_one : (Fn.one : Fn (QF d)).ev R σ = 1 := by
  simp [Fn.ev, Fn.one]

lemma Fn.ev_ofPoly (p : (QF d)[X]) : (Fn.ofPoly p).ev R σ = xr R (p.map σ) := by
  simp [Fn.ev, Fn.ofPoly]

include hc in
lemma Fn.ev_mul (f g : Fn (QF d)) :
    (Fn.mul (tp (polyQF d inp.P)) f g).ev R σ = f.ev R σ * g.ev R σ := by
  have hY := y_sq_PQ hc R σ
  simp only [Fn.ev, Fn.mul, Polynomial.map_add, Polynomial.map_mul, map_add, map_mul]
  rw [div_mul_div_comm, ← hY]
  ring

include hc in
/-- `a − b·y = 0` only for `a = b = 0`. -/
lemma xr_sub_y_eq_zero {a b : C[X]} (h : xr R a - xr R b * R.y = 0) : a = 0 ∧ b = 0 := by
  have h' : R.psi (algebraMap C[X] (RatFunc C) a) + R.psi (algebraMap C[X] (RatFunc C) (-b)) * R.y =
      R.psi 0 + R.psi 0 * R.y := by
    rw [map_zero, zero_mul, add_zero, map_neg, map_neg, neg_mul, ← sub_eq_add_neg]; exact h
  obtain ⟨h1, h2⟩ := R.decomp_unique hc h'
  refine ⟨IsFractionRing.injective C[X] (RatFunc C) (h1.trans (map_zero _).symm), ?_⟩
  have := IsFractionRing.injective C[X] (RatFunc C) (h2.trans (map_zero _).symm)
  exact neg_eq_zero.1 this

include hc in
lemma Fn.ev_inv (f : Fn (QF d)) :
    (Fn.inv (tp (polyQF d inp.P)) f).ev R σ = (f.ev R σ)⁻¹ := by
  have hY := y_sq_PQ hc R σ
  simp only [Fn.ev, Fn.inv, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg,
    Polynomial.map_pow, map_sub, map_mul, map_neg, map_pow]
  set A := xr R (f.a.map σ); set B := xr R (f.b.map σ); set D := xr R (f.den.map σ)
  by_cases h0 : A - B * R.y = 0
  · obtain ⟨ha, hb⟩ := xr_sub_y_eq_zero hc R h0
    simp only [A, B, ha, hb, map_zero]; simp
  · rw [← hY, show A ^ 2 - B ^ 2 * R.y ^ 2 = (A + B * R.y) * (A - B * R.y) by ring, inv_div]
    by_cases h1 : A + B * R.y = 0
    · rw [h1]; simp
    field_simp
    ring

end Ev

/-! ## Explicit divisors -/

section Div

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

lemma hasDivG_one : HasDivG hc R (1 : L) 0 :=
  ⟨one_ne_zero, fun q _ => by rw [map_one, HahnSeries.order_one]; rfl⟩

lemma hasDivG_mul {w₁ w₂ : L} {D₁ D₂ : Option (C × C) → ℤ} (h₁ : HasDivG hc R w₁ D₁)
    (h₂ : HasDivG hc R w₂ D₂) : HasDivG hc R (w₁ * w₂) (D₁ + D₂) := by
  refine ⟨mul_ne_zero h₁.1 h₂.1, fun q hq => ?_⟩
  rw [map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 h₁.1) ((_root_.map_ne_zero _).2 h₂.1),
    h₁.2 q hq, h₂.2 q hq]; rfl

lemma hasDivG_inv {w : L} {D : Option (C × C) → ℤ} (h : HasDivG hc R w D) :
    HasDivG hc R w⁻¹ (-D) := by
  refine ⟨inv_ne_zero h.1, fun q hq => ?_⟩
  have h1 : q.phi hc R w * q.phi hc R w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h.1, map_one]
  have h2 := congrArg HahnSeries.order h1
  rw [HahnSeries.order_mul ((_root_.map_ne_zero _).2 h.1)
    ((_root_.map_ne_zero _).2 (inv_ne_zero h.1)), HahnSeries.order_one, h.2 q hq] at h2
  show _ = -D (ptcG q); omega

lemma hasDivG_congr {w w' : L} {D D' : Option (C × C) → ℤ} (hw : w = w') (hD : D = D')
    (h : HasDivG hc R w D) : HasDivG hc R w' D' := hw ▸ hD ▸ h

lemma hasDivG_div {w₁ w₂ : L} {D₁ D₂ : Option (C × C) → ℤ} (h₁ : HasDivG hc R w₁ D₁)
    (h₂ : HasDivG hc R w₂ D₂) : HasDivG hc R (w₁ / w₂) (D₁ - D₂) :=
  hasDivG_congr hc R (div_eq_mul_inv _ _).symm (sub_eq_add_neg _ _).symm
    (hasDivG_mul hc R h₁ (hasDivG_inv hc R h₂))

lemma hasDivG_pow {w : L} {D : Option (C × C) → ℤ} (h : HasDivG hc R w D) (N : ℕ) :
    HasDivG hc R (w ^ N) ((N : ℤ) • D) := by
  induction N with
  | zero => exact hasDivG_congr hc R (pow_zero _).symm (by simp) (hasDivG_one hc R)
  | succ N ih =>
    exact hasDivG_congr hc R (pow_succ _ _).symm (by rw [Nat.cast_succ, add_smul, one_smul])
      (hasDivG_mul hc R ih h)

end Div

/-! ## The chain, with its functions -/

section ChainFn

variable {d : ℚ} [Fact (¬ IsSquare d)]

/-- The function of one reduction step, `(y + v)/u`. -/
noncomputable def redFn (D : MP (QF d)) : Fn (QF d) := ⟨tp D.v, 1, tp D.u⟩

/-- The function of `reduce`: the product of the steps' functions. -/
noncomputable def reduceFn (g : ℕ) (P : Poly (QF d)) : ℕ → MP (QF d) → Fn (QF d)
  | 0, _ => Fn.one
  | n + 1, D => if D.u.natDegree ≤ g then Fn.one else
      Fn.mul (tp P) (redFn D) (reduceFn g P n (reduceStep P D))

/-- The function of `cadd`: `d(x)` over the reduction's function. -/
noncomputable def caddFn (g : ℕ) (P : Poly (QF d)) (D₁ D₂ : MP (QF d)) : Fn (QF d) :=
  Fn.mul (tp P) (Fn.ofPoly (tp (composeD D₁ D₂)))
    (Fn.inv (tp P) (reduceFn g P (D₁.u.natDegree + D₂.u.natDegree + 1) (compose P D₁ D₂)))

/-- One double-and-add step, with its function. -/
noncomputable def nstep (g : ℕ) (P : Poly (QF d)) (B : MP (QF d)) (b : Bool)
    (acc : MP (QF d) × Fn (QF d)) : MP (QF d) × Fn (QF d) :=
  let a2 := cadd g P acc.1 acc.1
  let f2 := Fn.mul (tp P) (Fn.mul (tp P) acc.2 acc.2) (caddFn g P acc.1 acc.1)
  if b then (cadd g P a2 B, Fn.mul (tp P) f2 (caddFn g P a2 B)) else (a2, f2)

/-- `cnsmul`, with its function. -/
noncomputable def cnsmulFn (g : ℕ) (P : Poly (QF d)) (B : MP (QF d)) (n : ℕ) :
    MP (QF d) × Fn (QF d) :=
  (Nat.bits n).foldr (nstep g P B) (MP.zero, Fn.one)

lemma cnsmulFn_fst (g : ℕ) (P : Poly (QF d)) (B : MP (QF d)) (n : ℕ) :
    (cnsmulFn g P B n).1 = cnsmul g P B n := by
  unfold cnsmulFn cnsmul
  induction (Nat.bits n) with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    cases b <;> rfl

/-- `compose D (−D)` has `gcd`-part `u`. -/
lemma composeD_neg (D : MP (QF d)) : tp (composeD D D.neg) = tp D.u := by
  rw [composeD, CPolynomial.xgcd_toPoly_eq_gcd, CPolynomial.xgcd_toPoly_eq_gcd, MP.neg,
    CPolynomial.toPoly_add, CPolynomial.toPoly_neg, add_neg_cancel, EuclideanDomain.gcd_self,
    EuclideanDomain.gcd_zero_right]

end ChainFn

section ChainDiv

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (hodd : Odd (pdeg inp.P))
  (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C)

local notation "PQ" => polyQF d inp.P
local notation "gg" => genus inp.P

lemma ev_redFn (D : MP (QF d)) :
    (redFn D).ev R σ = red_fn R ((tp D.v).map σ) ((tp D.u).map σ) := by
  simp only [Fn.ev, redFn, red_fn, xr, RingHom.comp_apply, Polynomial.map_one, map_one, one_mul,
    add_comm]

include hc hodd in
lemma reduce_fn : ∀ (n : ℕ) (D : MP (QF d)), D.Valid PQ →
    HasDivG hc R ((reduceFn gg PQ n D).ev R σ) (mpDiv σ (reduce gg PQ n D) - mpDiv σ D) := by
  intro n
  induction n with
  | zero =>
    intro D _
    exact hasDivG_congr hc R (Fn.ev_one R σ).symm (by simp [reduce]) (hasDivG_one hc R)
  | succ n ih =>
    intro D hD
    by_cases hg : D.u.natDegree ≤ gg
    · have e : reduce gg PQ (n + 1) D = D := by simp [reduce, hg]
      have ef : reduceFn gg PQ (n + 1) D = Fn.one := by simp [reduceFn, hg]
      rw [e, ef]
      exact hasDivG_congr hc R (Fn.ev_one R σ).symm (by simp) (hasDivG_one hc R)
    · have e : reduce gg PQ (n + 1) D = reduce gg PQ n (reduceStep PQ D) := by simp [reduce, hg]
      have ef : reduceFn gg PQ (n + 1) D =
          Fn.mul (tp PQ) (redFn D) (reduceFn gg PQ n (reduceStep PQ D)) := by simp [reduceFn, hg]
      rw [e, ef, Fn.ev_mul hc R σ]
      have hg' : gg < (tp D.u).natDegree := by rw [← CPolynomial.natDegree_toPoly]; omega
      obtain ⟨hv, -⟩ := reduceStep_valid (deg_PQ (d := d) hodd) hD hg'
      have h1 := reduceStep_div_fn hc hodd R σ D hD (by omega)
      rw [← ev_redFn] at h1
      exact hasDivG_congr hc R rfl (by abel) (hasDivG_mul hc R h1 (ih _ hv))

include hodd in
lemma cadd_fn {D₁ D₂ : MP (QF d)} (h₁ : D₁.Valid PQ) (h₂ : D₂.Valid PQ) :
    HasDivG hc R ((caddFn gg PQ D₁ D₂).ev R σ)
      (mpDiv σ D₁ + mpDiv σ D₂ - mpDiv σ (cadd gg PQ D₁ D₂)) := by
  have h1 := compose_div_fn hc hodd R σ D₁ D₂ h₁ h₂
  have h2 := reduce_fn hc hodd R σ (D₁.u.natDegree + D₂.u.natDegree + 1) _
    (compose_valid h₁ h₂).1
  rw [← Fn.ev_ofPoly R σ] at h1
  rw [caddFn, Fn.ev_mul hc R σ, Fn.ev_inv hc R σ]
  exact hasDivG_congr hc R rfl (by simp only [cadd]; abel) (hasDivG_mul hc R h1 (hasDivG_inv hc R h2))

include hodd in
lemma cnsmul_fn {B : MP (QF d)} (hB : B.Valid PQ) (n : ℕ) :
    (cnsmulFn gg PQ B n).1.Valid PQ ∧
      HasDivG hc R ((cnsmulFn gg PQ B n).2.ev R σ)
        ((n : ℤ) • mpDiv σ B - mpDiv σ (cnsmulFn gg PQ B n).1) := by
  have hP := deg_PQ (d := d) hodd
  induction n using Nat.binaryRec' with
  | zero =>
    refine ⟨zero_valid _, ?_⟩
    simp only [cnsmulFn, Nat.zero_bits, List.foldr_nil]
    exact hasDivG_congr hc R (Fn.ev_one R σ).symm (by rw [mpDiv_zero]; simp) (hasDivG_one hc R)
  | bit bt n hn ih =>
    have e : cnsmulFn gg PQ B (Nat.bit bt n) = nstep gg PQ B bt (cnsmulFn gg PQ B n) := by
      simp only [cnsmulFn, Nat.bits_append_bit n bt hn, List.foldr_cons]
    rw [e]
    obtain ⟨hv, hd⟩ := ih
    set X := cnsmulFn gg PQ B n
    have hv2 := (cadd_valid hP hv hv).1
    have hd2 := hasDivG_mul hc R (hasDivG_mul hc R hd hd) (cadd_fn hc hodd R σ hv hv)
    rw [← Fn.ev_mul hc R σ, ← Fn.ev_mul hc R σ] at hd2
    rw [Nat.bit_val]
    cases bt
    · refine ⟨hv2, hasDivG_congr hc R rfl ?_ hd2⟩
      simp only [Bool.toNat_false, Nat.cast_mul, Nat.cast_ofNat, add_zero, mul_smul, two_smul]
      abel
    · refine ⟨(cadd_valid hP hv2 hB).1, ?_⟩
      have hd3 := hasDivG_mul hc R hd2 (cadd_fn hc hodd R σ hv2 hB)
      rw [← Fn.ev_mul hc R σ] at hd3
      refine hasDivG_congr hc R rfl ?_ hd3
      simp only [Bool.toNat_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        add_smul, mul_smul, two_smul, one_smul]
      abel

include hodd in
/-- `div(u(x)) = div(D) + div(−D)`. -/
lemma neg_fn {D : MP (QF d)} (h : D.Valid PQ) :
    HasDivG hc R (xr R ((tp D.u).map σ)) (mpDiv σ D + mpDiv σ D.neg) := by
  have h1 := compose_div_fn hc hodd R σ D D.neg h (neg_valid h)
  rw [mpDiv_of_u_one σ (compose_neg_u h), sub_zero, composeD_neg] at h1
  exact h1

end ChainDiv

/-! ## Reduced representatives are unique -/

section Unique

open Classical

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (hodd : Odd (pdeg inp.P))
  (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C)

local notation "PQ" => polyQF d inp.P
local notation "gg" => genus inp.P

omit [IsAlgClosed C] [CharZero C] in
lemma mpDiv_some_nonneg (D : MP (QF d)) (a b : C) : 0 ≤ mpDiv σ D (some (a, b)) := by
  simp only [mpDiv]; split_ifs <;> positivity

include hc hodd in
/-- **Reduced representatives are unique:** a valid `R` with `deg u ≤ g` whose divisor is principal
is `0`. On `L(g·∞)`: `f = A + B·y` (J5b); `B = 0` at `∞` (`ord_∞(B·y)` is odd and `≤ −(2g + 1)`);
a root `α` of `A` gives orders `≥ 1` at both places over `α` (or `≥ 2` at a Weierstrass place),
which a semi-reduced divisor never has. -/
theorem reduced_principal {Rr : MP (QF d)} (hv : Rr.Valid PQ) (hdeg : Rr.u.natDegree ≤ gg) {f : L}
    (hf : HasDivG hc R f (mpDiv σ Rr)) : tp Rr.u = 1 := by
  have hv' := hv
  rw [valid_iff] at hv'
  have hPk := tp_polyQF_map σ inp
  have hinj : Function.Injective σ := σ.injective
  set uC := (tp Rr.u).map σ with huC
  set vC := (tp Rr.v).map σ with hvC
  have hu0 : uC ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hv'.1.ne_zero
  have hdvd : uC ∣ Pk (C := C) inp - vC ^ 2 := by
    rw [← hPk]; simpa [Polynomial.map_sub, Polynomial.map_pow] using Polynomial.map_dvd σ hv'.2.2
  have hoddk : Odd (Pk (C := C) inp).natDegree := by rw [Pk_natDegree_eq]; exact hodd
  -- `f = A + B·y`
  obtain ⟨A, B, hAB⟩ := exists_AB hc R (w := f) fun q hq hpt => by
    rw [hf.2 q hq]
    obtain ⟨⟨a, b⟩, hab⟩ := Option.ne_none_iff_exists'.1 hpt
    rw [hab]; exact mpDiv_some_nonneg σ Rr a b
  rw [← R.psi_algebraMap, ← R.psi_algebraMap] at hAB
  -- `∞`
  have hK3 : KInf inp (place3 (C := C) hc) _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _⟩
  have hu3 : IsUsed hc (place3 (C := C) hc) := Or.inl (Or.inr (Or.inr (Or.inl ⟨hoddk, rfl⟩)))
  have h3 := hf.2 _ hu3
  rw [ptcG_inf hK3] at h3
  change _ = -(Rr.u.natDegree : ℤ) at h3
  set n := (Pk (C := C) inp).natDegree with hn
  have hn' : n = 2 * gg + 1 := by
    rw [hn, Pk_natDegree_eq]; obtain ⟨k, hk⟩ := hodd; simp only [genus, hk]; omega
  have hinv : ∀ {q : C[X]}, q ≠ 0 →
      (Polynomial.aeval (T⁻¹ : LaurentSeries C) q).order = -(q.natDegree : ℤ) := by
    intro q hq
    have := order_expand_inv_poly (C := C) hq
    rwa [expand_algebraMap] at this
  have hinv0 : ∀ {q : C[X]}, q ≠ 0 → Polynomial.aeval (T⁻¹ : LaurentSeries C) q ≠ 0 := by
    intro q hq h0; exact isTransc_inv q hq h0
  set G := sqrtPS _ (revG_constantCoeff (C := C) hc)
  have ephi : (place3 (C := C) hc).phi hc R f =
      sq2 (Polynomial.aeval T⁻¹ A) +
        sq2 (Polynomial.aeval T⁻¹ B) * (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G)) := by
    rw [hAB, map_add, map_mul, phi_poly, phi_poly, Place.phi_y, hK3.1, hK3.2.1, aeval_sq2,
      aeval_sq2]
  have hG0 : PowerSeries.constantCoeff G ≠ 0 := sqrtPS_constantCoeff _ _
  have hYo : (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G)).order = -(n : ℤ) := by
    rw [HahnSeries.order_mul (pow_ne_zero _ (inv_ne_zero T_ne_zero))
      ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0)), order_T_inv_pow,
      order_sq2 (ofPS_ne_zero hG0), order_ofPS_unit hG0]; simp
  have hY0 : T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero T_ne_zero)) ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0))
  have hB : B = 0 := by
    by_contra hB
    have hBo : (sq2 (Polynomial.aeval T⁻¹ B) * (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G))).order =
        -2 * (B.natDegree : ℤ) - n := by
      rw [HahnSeries.order_mul ((_root_.map_ne_zero _).mpr (hinv0 hB)) hY0, order_sq2 (hinv0 hB),
        hinv hB, hYo]; ring
    have hB0 : sq2 (Polynomial.aeval T⁻¹ B) * (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G)) ≠ 0 :=
      mul_ne_zero ((_root_.map_ne_zero _).mpr (hinv0 hB)) hY0
    have hle : ((place3 (C := C) hc).phi hc R f).order ≤ -2 * (B.natDegree : ℤ) - n := by
      rw [ephi]
      by_cases hA : A = 0
      · rw [hA, map_zero, map_zero, zero_add, hBo]
      · have hAo : (sq2 (Polynomial.aeval (T⁻¹ : LaurentSeries C) A)).order =
            -2 * (A.natDegree : ℤ) := by
          rw [order_sq2 (hinv0 hA), hinv hA]; ring
        rw [order_add_of_ne ((_root_.map_ne_zero _).mpr (hinv0 hA)) hB0 (by
          rw [hAo, hBo]; intro h'; omega), hBo]
        exact min_le_right _ _
    rw [h3] at hle
    omega
  simp only [hB, map_zero, zero_mul, add_zero] at hAB ephi
  have hA0 : A ≠ 0 := by
    intro hA; rw [hA, map_zero, map_zero] at hAB; exact hf.1 hAB
  have hdA : 2 * A.natDegree = Rr.u.natDegree := by
    rw [ephi, order_sq2 (hinv0 hA0), hinv hA0] at h3; omega
  -- no root of `A`
  have hA1 : A.natDegree = 0 := by
    by_contra hA1
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root A (by
      rw [Polynomial.degree_eq_natDegree hA0]; exact_mod_cast hA1)
    have hmA : 1 ≤ rootMultiplicity α A := (rootMultiplicity_pos hA0).2 hα
    by_cases hP : (Pk (C := C) inp).eval α = 0
    · -- Weierstrass: order `2·mult ≥ 2`, but the divisor is `≤ 1` there
      have hK : KWei inp (place2 hc α hP) α _ := ⟨hP, rfl, rfl, sqrtPS_constantCoeff _ _⟩
      have h2 := hf.2 _ (Or.inl (Or.inr (Or.inl ⟨α, hP, rfl⟩)))
      rw [ptcG_wei hK, hAB, phi_poly, hK.2.1, aeval_sq2, aeval_shift,
        order_sq2 (kap_ne_zero (fun h0 => hA0 ((taylor_injective α) (by rw [h0, map_zero])))),
        order_kap_taylor hA0] at h2
      have hle : mpDiv σ Rr (some (α, 0)) ≤ 1 := by
        simp only [mpDiv]
        rw [← huC, ← hvC, wei_mult hP hdvd]
        have hPv := Pk_sub_sq_ne (inp := inp) hoddk vC
        have := rootMultiplicity_le_rootMultiplicity_of_dvd hPv hdvd α
        have hsep : (Pk (C := C) inp).Separable := (checkCurve_separable hc C).1
        rw [mult_wei hsep hP hPv] at this
        split_ifs at this <;> omega
      omega
    · -- ordinary: orders `≥ 1` at both `(α, ±β)`
      have hK : KOrd inp (place1 hc α hP) α _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _, sqrtPS_sq _ _⟩
      have hKn := kord_neg hK
      have hord : ∀ (q : Place inp C) (G : PowerSeries C), KOrd inp q α G → IsUsed hc q →
          (rootMultiplicity α A : ℤ) = mpDiv σ Rr (some (α, PowerSeries.constantCoeff G)) := by
        intro q G hk hq
        have := hf.2 q hq
        rw [ptcG_ord hk, hAB, phi_poly, hk.1, aeval_shift, order_kap_taylor hA0] at this
        exact this
      have e1 := hord _ _ hK (Or.inl (Or.inl ⟨α, hP, rfl⟩))
      have e2 := hord _ _ hKn (Or.inr ⟨_, Or.inl ⟨α, hP, rfl⟩, rfl⟩)
      set β := PowerSeries.constantCoeff (sqrtPS ((taylor α (Pk (C := C) inp) : C[X]) :
        PowerSeries C) _)
      have hβ : β ≠ 0 := hK.2.2.1
      rw [map_neg] at e2
      simp only [mpDiv] at e1 e2
      split_ifs at e1 e2 with h1 h2
      · exact hβ (by linear_combination (h1.2.symm.trans h2.2) / 2)
      all_goals omega
  have hu1 : (tp Rr.u).natDegree = 0 := by
    rw [← CPolynomial.natDegree_toPoly]; omega
  exact Polynomial.eq_one_of_monic_natDegree_zero hv'.1 hu1

end Unique

end Risch.Jac

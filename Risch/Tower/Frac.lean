import Risch.Rational.FastDiv
import Risch.Rational.Squarefree
import Risch.Rational.Henrici
import Risch.DifferentialAlgebra.MonomialDerivation

/-!
# Reduced fractions over a computable field (ADR 0005, D3, S11)

`Risch.Frac K` is the type of reduced `RatFn K`: monic denominator, coprime to the
numerator. Every operation normalizes, by `RatFn.normalizeR`, which is equal to
`RatFn.normalize` (`Risch/Rational/FastDiv.lean`). Reduced representatives are
unique (`toRF_injective`), so `=` is semantic.

* `instField`: a computable `Field`. Its data fields are the operations on
  representatives; each axiom is proved through `toRF_injective`.
  `Function.Injective.field` is not usable here, because it takes the
  noncomputable `toRF` as data (ADR 0005, "P1 results").
* `CharZero (Frac K)` when `CharZero K`; `Frac.C : K →+* Frac K`; `Frac.X`.
* `Frac.derivation tp`: for a field `K` with a derivation (a `Differential K`,
  supplied locally by the caller), the derivation of `K(t)` with `t′ = tp`. It is
  computable, and `toRF_derivation` shows it is Phase 2's `monomialDeriv`
  (`Risch/DifferentialAlgebra/MonomialDerivation.lean`) on representatives.
-/

open CompPoly CPolynomial

namespace Risch


variable {K : Type} [Field K] [DecidableEq K]

variable (K) in
/-- Reduced fractions over `Poly K`. -/
def Frac : Type := {f : RatFn K // f.IsReduced}

namespace Frac

instance : DecidableEq (Frac K) := inferInstanceAs (DecidableEq {f : RatFn K // f.IsReduced})

/-- Normalize a representative (by `RatFn.normalizeR`, equal to `RatFn.normalize`). -/
def mk (f : RatFn K) : Frac K := ⟨f.normalizeR, f.normalizeR_eq ▸ f.normalize_isReduced⟩

/-- The rational function it denotes. -/
noncomputable def toRF (f : Frac K) : RatFunc K := f.1.toRatFunc

@[simp] lemma toRF_mk (f : RatFn K) : toRF (mk f) = f.toRatFunc := by
  simp only [toRF, mk, RatFn.normalizeR_eq, RatFn.toRatFunc_normalize]

/-- Reduced representatives are unique. -/
theorem toRF_injective : Function.Injective (toRF (K := K)) := by
  rintro ⟨⟨n₁, d₁, hd₁⟩, hm₁, hg₁⟩ ⟨⟨n₂, d₂, hd₂⟩, hm₂, hg₂⟩ h
  have he := (RatFn.equiv_iff _ _).mpr h
  change n₁ * d₂ = n₂ * d₁ at he
  have hP := congrArg CPolynomial.toPoly he
  rw [toPoly_mul, toPoly_mul] at hP
  have c₁ := Risch.Poly.isCoprime_of_gcdMonic_eq_one hg₁
  have c₂ := Risch.Poly.isCoprime_of_gcdMonic_eq_one hg₂
  have M₁ := (monic_toPoly_iff d₁).mp hm₁
  have M₂ := (monic_toPoly_iff d₂).mp hm₂
  -- `d₁ ∣ n₁·d₂` and `d₁` is coprime to `n₁`, so `d₁ ∣ d₂`; symmetrically.
  have h12 : (d₁ : Polynomial K) ∣ d₂ :=
    c₁.symm.dvd_of_dvd_mul_left ⟨_, hP.trans (mul_comm _ _)⟩
  have h21 : (d₂ : Polynomial K) ∣ d₁ :=
    c₂.symm.dvd_of_dvd_mul_left ⟨_, hP.symm.trans (mul_comm _ _)⟩
  have hdd : (d₁ : Polynomial K) = d₂ :=
    Polynomial.eq_of_monic_of_associated M₁ M₂ (associated_of_dvd_dvd h12 h21)
  have hd : d₁ = d₂ := toPoly_injective hdd
  subst hd
  have hnn : (n₁ : Polynomial K) = n₂ :=
    mul_right_cancel₀ M₁.ne_zero hP
  have hn : n₁ = n₂ := toPoly_injective hnn
  subst hn
  rfl

/-- A polynomial over denominator `1` is reduced. (The same statement as
`RatFn.ofPoly_isReduced` in `Risch/Structure/Check.lean`, which this file cannot import.) -/
theorem ofPoly_isReduced (p : Poly K) : (RatFn.ofPoly p).IsReduced := by
  refine ⟨?_, ?_⟩
  · show (1 : Poly K).monic = true
    rw [CompPoly.CPolynomial.monic_toPoly_iff, CompPoly.CPolynomial.toPoly_one]
    exact Polynomial.monic_one
  · show CompPoly.CPolynomial.gcdMonic p 1 = 1
    exact Poly.gcdMonic_eq_one_of_bezout (u := 0) (v := 1) (by simp)

/-- A polynomial, as a reduced fraction **without normalizing**: `p/1` is already reduced, so
`mk` would return the same value (`ofP_eq_mk`). `0`, `1`, `cst` and `X` use it, so building a
level's instances computes no gcd (ADR 0005 D3, amendment of 2026-11-09). -/
def ofP (p : Poly K) : Frac K := ⟨RatFn.ofPoly p, ofPoly_isReduced p⟩

@[simp] lemma toRF_ofP (p : Poly K) : toRF (ofP p) = (RatFn.ofPoly p).toRatFunc := rfl

lemma ofP_eq_mk (p : Poly K) : ofP p = mk (RatFn.ofPoly p) :=
  toRF_injective (by rw [toRF_ofP, toRF_mk])

/-- A constant. -/
def cst (c : K) : Frac K := ofP (C c)

@[simp] lemma toRF_cst (c : K) : toRF (cst c) = RatFunc.C c := by
  simp only [cst, ofP_eq_mk, toRF_mk, RatFn.toRatFunc_ofPoly, C_toPoly]
  rfl

instance : Zero (Frac K) := ⟨ofP 0⟩
instance : One (Frac K) := ⟨ofP 1⟩
instance : Add (Frac K) := ⟨fun f g => mk (f.1 + g.1)⟩
instance : Neg (Frac K) := ⟨fun f => mk (-f.1)⟩
instance : Sub (Frac K) := ⟨fun f g => mk (f.1 - g.1)⟩
instance : Mul (Frac K) := ⟨fun f g => mk (f.1 * g.1)⟩
instance : Inv (Frac K) := ⟨fun f => mk f.1⁻¹⟩
instance : Div (Frac K) := ⟨fun f g => mk (f.1 * g.1⁻¹)⟩
instance : SMul ℕ (Frac K) := ⟨fun n f => cst (n : K) * f⟩
instance : SMul ℤ (Frac K) := ⟨fun n f => cst (n : K) * f⟩
instance : SMul ℚ≥0 (Frac K) := ⟨fun q f => cst (q : K) * f⟩
instance : SMul ℚ (Frac K) := ⟨fun q f => cst (q : K) * f⟩
instance : NatCast (Frac K) := ⟨fun n => cst n⟩
instance : IntCast (Frac K) := ⟨fun n => cst n⟩
instance : NNRatCast (Frac K) := ⟨fun q => cst q⟩
instance : RatCast (Frac K) := ⟨fun q => cst q⟩
instance : Pow (Frac K) ℕ := ⟨fun f n => npowRec n f⟩
instance : Pow (Frac K) ℤ := ⟨fun f n => zpowRec npowRec n f⟩

/-! ### Compiled fast paths (ADR 0051, FQ fix (B))

`@[csimp]` lemmas, each a proved equality, so compiled code runs Henrici's product and sum
(`Risch/Rational/Henrici.lean`) instead of normalizing the full product or sum. The definitions
above are unchanged and are what proofs see. They come before any code in this file that uses
the instances, so that code is compiled with the fast versions too. -/

/-- Henrici's product of reduced representatives. -/
def mulH (f g : Frac K) : Frac K := ⟨RatFn.mulH f.1 g.1, (RatFn.mulH_spec f.2 g.2).1⟩

/-- Henrici's sum of reduced representatives. -/
def addH (f g : Frac K) : Frac K := ⟨RatFn.addH f.1 g.1, (RatFn.addH_spec f.2 g.2).1⟩

/-- Negation without normalizing: `-(a/b) = (-a)/b` is reduced when `a/b` is. -/
def negH (f : Frac K) : Frac K := ⟨-f.1, RatFn.neg_isReduced f.2⟩

/-- Henrici's sum with the negation. -/
def subH (f g : Frac K) : Frac K :=
  ⟨RatFn.addH f.1 (-g.1), (RatFn.addH_spec f.2 (RatFn.neg_isReduced g.2)).1⟩

theorem mk_mul_eq_mulH (f g : Frac K) : mk (f.1 * g.1) = mulH f g :=
  toRF_injective (by
    rw [toRF_mk]; exact ((RatFn.equiv_iff _ _).mp (RatFn.mulH_spec f.2 g.2).2).symm)

theorem mk_add_eq_addH (f g : Frac K) : mk (f.1 + g.1) = addH f g :=
  toRF_injective (by
    rw [toRF_mk]; exact ((RatFn.equiv_iff _ _).mp (RatFn.addH_spec f.2 g.2).2).symm)

theorem mk_neg_eq_negH (f : Frac K) : mk (-f.1) = negH f :=
  toRF_injective (by rw [toRF_mk]; rfl)

theorem mk_sub_eq_subH (f g : Frac K) : mk (f.1 - g.1) = subH f g :=
  toRF_injective (by
    rw [toRF_mk]
    exact ((RatFn.equiv_iff _ _).mp
      (RatFn.addH_spec f.2 (RatFn.neg_isReduced g.2)).2).symm)

/-- `Mul` through `mulH`. -/
@[instance_reducible] def instMulH : Mul (Frac K) := ⟨mulH⟩
/-- `Add` through `addH`. -/
@[instance_reducible] def instAddH : Add (Frac K) := ⟨addH⟩
/-- `Neg` through `negH`. -/
@[instance_reducible] def instNegH : Neg (Frac K) := ⟨negH⟩
/-- `Sub` through `subH`. -/
@[instance_reducible] def instSubH : Sub (Frac K) := ⟨subH⟩

@[csimp] theorem instMul_eq_instMulH : @Frac.instMul = @Frac.instMulH := by
  funext K _ _; show Mul.mk _ = Mul.mk _; congr; funext f g; exact mk_mul_eq_mulH f g

@[csimp] theorem instAdd_eq_instAddH : @Frac.instAdd = @Frac.instAddH := by
  funext K _ _; show Add.mk _ = Add.mk _; congr; funext f g; exact mk_add_eq_addH f g

@[csimp] theorem instNeg_eq_instNegH : @Frac.instNeg = @Frac.instNegH := by
  funext K _ _; show Neg.mk _ = Neg.mk _; congr; funext f; exact mk_neg_eq_negH f

@[csimp] theorem instSub_eq_instSubH : @Frac.instSub = @Frac.instSubH := by
  funext K _ _; show Sub.mk _ = Sub.mk _; congr; funext f g; exact mk_sub_eq_subH f g

@[simp] lemma toRF_zero : toRF (0 : Frac K) = 0 := by
  change toRF (ofP 0) = 0; rw [ofP_eq_mk]; simp
@[simp] lemma toRF_one : toRF (1 : Frac K) = 1 := by
  change toRF (ofP 1) = 1; rw [ofP_eq_mk]; simp
@[simp] lemma toRF_add (f g : Frac K) : toRF (f + g) = toRF f + toRF g := by
  change toRF (mk _) = _; rw [toRF_mk]; simp [toRF]
@[simp] lemma toRF_neg (f : Frac K) : toRF (-f) = -toRF f := by
  change toRF (mk _) = _; rw [toRF_mk]; simp [toRF]
@[simp] lemma toRF_sub (f g : Frac K) : toRF (f - g) = toRF f - toRF g := by
  change toRF (mk _) = _; rw [toRF_mk]; simp [toRF]
@[simp] lemma toRF_mul (f g : Frac K) : toRF (f * g) = toRF f * toRF g := by
  change toRF (mk _) = _; rw [toRF_mk]; simp [toRF]
@[simp] lemma toRF_inv (f : Frac K) : toRF f⁻¹ = (toRF f)⁻¹ := by
  change toRF (mk _) = _; rw [toRF_mk]; simp [toRF]
@[simp] lemma toRF_div (f g : Frac K) : toRF (f / g) = toRF f / toRF g := by
  change toRF (mk _) = _; rw [toRF_mk]; simp [toRF, div_eq_mul_inv]

lemma toRF_npow (f : Frac K) (n : ℕ) : toRF (f ^ n) = toRF f ^ n := by
  change toRF (npowRec n f) = _
  induction n with
  | zero => simp [npowRec]
  | succ n ih => rw [npowRec, toRF_mul, ih, pow_succ]

lemma toRF_zpow (f : Frac K) (n : ℤ) : toRF (f ^ n) = toRF f ^ n := by
  change toRF (zpowRec npowRec n f) = _
  cases n with
  | ofNat n => exact toRF_npow f n
  | negSucc n =>
    rw [zpowRec, toRF_inv, zpow_negSucc]
    exact congrArg _ (toRF_npow f (n + 1))

/-! ### Compiled fast powers (fastpow F1; the lead, 2026-12-22)

`@[csimp]` lemmas, each a proved equality, so compiled code raises the numerator and the denominator to the power
separately (CompPoly's `powBySq`), with no gcd: powers of coprime polynomials are coprime and a power of a monic
polynomial is monic. The `Pow` instances above (`npowRec`, `zpowRec`) are unchanged and are what proofs see. These
come before `instField`, whose `npow` and `zpow` fields are compiled against them, and before any code that uses
`^` on `Frac` (the builder's `visitOne`, the re-check's `buildC`, `Lvl`). Measured on the Integration Bee's
big exponents (`~/scratch/intbee/prof/REPORT.md`): `(1 − x)^400` 3,610 ms → 31 ms;
`((1 − x)/(1 + x²))^100` > 120 s → 6 ms. -/

lemma powH_den_ne_zero (f : Frac K) (n : ℕ) : f.1.den ^ n ≠ 0 := fun h => by
  have h' := congrArg CPolynomial.toPoly h
  rw [toPoly_pow, toPoly_zero] at h'
  exact pow_ne_zero n (fun h0 => f.1.den_ne_zero (toPoly_injective (h0.trans toPoly_zero.symm))) h'

lemma powH_isReduced (f : Frac K) (n : ℕ) :
    (⟨f.1.num ^ n, f.1.den ^ n, powH_den_ne_zero f n⟩ : RatFn K).IsReduced := by
  refine ⟨?_, ?_⟩
  · show (f.1.den ^ n).monic = true
    rw [monic_toPoly_iff, toPoly_pow]
    exact ((monic_toPoly_iff _).mp f.2.1).pow n
  · show gcdMonic (f.1.num ^ n) (f.1.den ^ n) = 1
    apply Poly.gcdMonic_eq_one_of_isCoprime
    rw [toPoly_pow, toPoly_pow]
    exact (Risch.Poly.isCoprime_of_gcdMonic_eq_one f.2.2).pow

/-- `fⁿ` without a gcd: `numⁿ / denⁿ` (CompPoly's `powBySq`). -/
def powH (f : Frac K) (n : ℕ) : Frac K :=
  ⟨⟨f.1.num ^ n, f.1.den ^ n, powH_den_ne_zero f n⟩, powH_isReduced f n⟩

lemma toRF_powH (f : Frac K) (n : ℕ) : toRF (powH f n) = toRF f ^ n := by
  simp only [toRF, powH, RatFn.toRatFunc_def, toPoly_pow, map_pow, div_pow]

/-! #### Monomials raised directly (fastpow F2; the lead, 2026-12-22)

`powM p n`: a monomial `c·Xᵈ` (`x`, and `xᵏ` of the expanded answers) is raised to `cⁿ·Xᵈⁿ` directly, not by repeated
squaring. `powH_eq_powHM` (`@[csimp]`): compiled `powH` raises numerator and denominator by `powM`; placed before
`zpowH` and `instPowH`, `powH`'s compiled callers. -/

/-- `pⁿ`, with a monomial `c·Xᵈ` raised directly to `cⁿ·Xᵈⁿ`. -/
def powM (p : CPolynomial K) (n : ℕ) : CPolynomial K :=
  if p = monomial p.natDegree p.leadingCoeff then monomial (p.natDegree * n) (p.leadingCoeff ^ n) else p ^ n

theorem powM_eq (p : CPolynomial K) (n : ℕ) : powM p n = p ^ n := by
  unfold powM
  split_ifs with h
  · apply toPoly_injective
    conv_rhs => rw [h]
    rw [toPoly_pow, monomial_toPoly, monomial_toPoly, Polynomial.monomial_pow]
  · rfl

/-- `powH` through `powM`. -/
def powHM (f : Frac K) (n : ℕ) : Frac K :=
  ⟨⟨powM f.1.num n, powM f.1.den n, by rw [powM_eq]; exact powH_den_ne_zero f n⟩,
    by simpa only [powM_eq] using powH_isReduced f n⟩

@[csimp] theorem powH_eq_powHM : @powH = @powHM := by
  funext K _ _ f n
  unfold powH powHM
  congr 2 <;> exact (powM_eq _ _).symm

/-- `fᶻ` through `powH`: a negative power inverts first (one normalization of `f⁻¹`), then raises. -/
def zpowH (f : Frac K) : ℤ → Frac K
  | .ofNat n => powH f n
  | .negSucc n => powH f⁻¹ (n + 1)

theorem npowRec_eq_powH (f : Frac K) (n : ℕ) : npowRec n f = powH f n :=
  toRF_injective (by rw [toRF_powH]; exact toRF_npow f n)

theorem zpowRec_eq_zpowH (f : Frac K) (n : ℤ) : zpowRec npowRec n f = zpowH f n :=
  toRF_injective (by
    cases n with
    | ofNat n => rw [zpowH, toRF_powH]; exact toRF_npow f n
    | negSucc n =>
      rw [zpowH, toRF_powH, toRF_inv, inv_pow]
      exact (toRF_zpow f (.negSucc n)).trans (by rw [zpow_negSucc]))

/-- `Pow ℕ` through `powH`. -/
@[instance_reducible] def instPowH : Pow (Frac K) ℕ := ⟨fun f n => powH f n⟩
/-- `Pow ℤ` through `zpowH`. -/
@[instance_reducible] def instZPowH : Pow (Frac K) ℤ := ⟨fun f n => zpowH f n⟩

@[csimp] theorem instPowNat_eq_instPowH : @Frac.instPowNat = @Frac.instPowH := by
  funext K _ _; show Pow.mk _ = Pow.mk _; congr; funext f n; exact npowRec_eq_powH f n

@[csimp] theorem instPowInt_eq_instZPowH : @Frac.instPowInt = @Frac.instZPowH := by
  funext K _ _; show Pow.mk _ = Pow.mk _; congr; funext f n; exact zpowRec_eq_zpowH f n

lemma toRF_nsmul (n : ℕ) (f : Frac K) : toRF (n • f) = n • toRF f := by
  change toRF (cst _ * f) = _; simp [nsmul_eq_mul]
lemma toRF_zsmul (n : ℤ) (f : Frac K) : toRF (n • f) = n • toRF f := by
  change toRF (cst _ * f) = _; simp [zsmul_eq_mul]
@[simp] lemma toRF_natCast (n : ℕ) : toRF (n : Frac K) = n := by
  change toRF (cst _) = _; simp
@[simp] lemma toRF_intCast (n : ℤ) : toRF (n : Frac K) = n := by
  change toRF (cst _) = _; simp
@[simp] lemma toRF_nnratCast (q : ℚ≥0) : toRF (q : Frac K) = q := by
  change toRF (cst _) = _; simp
@[simp] lemma toRF_ratCast (q : ℚ) : toRF (q : Frac K) = q := by
  change toRF (cst _) = _; simp

/-- Prove an identity in `Frac K` by mapping it into `RatFunc K`. -/
local macro "frac_tac" : tactic => `(tactic| (apply toRF_injective; simp only
  [toRF_zero, toRF_one, toRF_add, toRF_neg, toRF_sub, toRF_mul, toRF_inv, toRF_div, toRF_nsmul,
    toRF_zsmul, toRF_npow, toRF_zpow, toRF_natCast, toRF_intCast,
    toRF_nnratCast, toRF_ratCast]))

/-- The computable field. Data fields are the `Frac` operations; each axiom is
proved through `toRF_injective`, so no noncomputable term appears in data. -/
instance instField : Field (Frac K) where
  add_assoc a b c := by frac_tac; ring
  zero_add a := by frac_tac; ring
  add_zero a := by frac_tac; ring
  nsmul n f := n • f
  nsmul_zero a := by frac_tac; simp
  nsmul_succ n a := by frac_tac; simp [add_smul]
  zsmul n f := n • f
  zsmul_zero' a := by frac_tac; simp
  zsmul_succ' n a := by frac_tac; simp [add_smul]
  zsmul_neg' n a := by frac_tac; simp [Int.negSucc_eq, add_smul]
  neg_add_cancel a := by frac_tac; ring
  sub_eq_add_neg a b := by frac_tac; ring
  add_comm a b := by frac_tac; ring
  left_distrib a b c := by frac_tac; ring
  right_distrib a b c := by frac_tac; ring
  zero_mul a := by frac_tac; ring
  mul_zero a := by frac_tac; ring
  mul_assoc a b c := by frac_tac; ring
  one_mul a := by frac_tac; ring
  mul_one a := by frac_tac; ring
  npow n f := f ^ n
  npow_zero a := by frac_tac; ring
  npow_succ n a := by frac_tac; ring
  natCast_zero := by frac_tac; simp
  natCast_succ n := by frac_tac; simp
  intCast_ofNat n := by frac_tac; simp
  intCast_negSucc n := by frac_tac; simp
  mul_comm a b := by frac_tac; ring
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg toRF h; simp only [toRF_zero, toRF_one] at this; exact zero_ne_one this⟩
  mul_inv_cancel a ha := by
    apply toRF_injective
    simp only [toRF_mul, toRF_inv, toRF_one]
    exact mul_inv_cancel₀ fun h => ha (toRF_injective (h.trans toRF_zero.symm))
  inv_zero := by frac_tac; simp
  div_eq_mul_inv a b := by frac_tac; ring
  zpow n f := f ^ n
  zpow_zero' a := by frac_tac; simp
  zpow_succ' n a := by frac_tac; norm_cast
  zpow_neg' n a := by frac_tac; simp [zpow_negSucc]; norm_cast
  nnratCast_def q := by frac_tac; exact NNRat.cast_def q
  nnqsmul q f := q • f
  nnqsmul_def q a := rfl
  ratCast_def q := by frac_tac; exact Rat.cast_def q
  qsmul q f := q • f
  qsmul_def q a := rfl

end Frac



namespace Frac

variable {K : Type} [Field K] [DecidableEq K]

/-- `toRF` as a ring hom. -/
noncomputable def toRFHom : Frac K →+* RatFunc K where
  toFun := toRF
  map_one' := toRF_one
  map_mul' := toRF_mul
  map_zero' := toRF_zero
  map_add' := toRF_add

theorem toRFHom_injective : Function.Injective (toRFHom (K := K)) := toRF_injective

instance [CharZero K] : CharZero (Frac K) :=
  ⟨fun a b h => by
    have := congrArg toRF h
    simp only [toRF_natCast] at this
    exact Nat.cast_injective this⟩

/-- The constants, as a ring hom. -/
def C : K →+* Frac K where
  toFun := cst
  map_one' := toRF_injective (by simp)
  map_mul' a b := toRF_injective (by simp)
  map_zero' := toRF_injective (by simp)
  map_add' a b := toRF_injective (by simp)

@[simp] lemma toRF_C (c : K) : toRF (C c) = RatFunc.C c := toRF_cst c

/-- The variable `t`. -/
def X : Frac K := ofP CPolynomial.X

@[simp] lemma toRF_X : toRF (X : Frac K) = RatFunc.X := by
  simp only [X, ofP_eq_mk, toRF_mk, RatFn.toRatFunc_ofPoly, X_toPoly]
  rfl

@[simp] lemma toRFHom_apply (f : Frac K) : toRFHom f = toRF f := rfl

theorem X_ne_C (c : K) : (X : Frac K) ≠ C c := fun h => by
  have := congrArg toRF h
  rw [toRF_X, toRF_C, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C] at this
  exact Polynomial.X_ne_C c (RatFunc.algebraMap_injective K this)

theorem X_ne_zero : (X : Frac K) ≠ 0 := by
  simpa using X_ne_C (K := K) 0

/-! ### The derivation -/

section Deriv

open scoped Differential

variable [Differential K]

/-- `D` on `K[t]` with `t′ = tp`: the coefficients' derivatives plus `tp · p′`. -/
def polyD (tp : Poly K) (p : Poly K) : Poly K :=
  CPolynomial.ofArray (p.val.map (·′)) + CPolynomial.derivative p * tp

/-- The derivation on reduced fractions, by the quotient rule (normalized). -/
def derivFun (tp : Poly K) (f : Frac K) : Frac K :=
  mk ⟨polyD tp f.1.num * f.1.den - f.1.num * polyD tp f.1.den, f.1.den * f.1.den,
    Poly.mul_ne_zero f.1.den_ne_zero f.1.den_ne_zero⟩

/-- `t′` as a rational function. -/
noncomputable def tpRF (tp : Poly K) : RatFunc K := algebraMap (Polynomial K) (RatFunc K) tp.toPoly

lemma toPoly_map_deriv (p : Poly K) :
    (CPolynomial.ofArray (p.val.map (·′))).toPoly = Differential.mapCoeffs p.toPoly := by
  ext i
  rw [Differential.coeff_mapCoeffs, ← coeff_toPoly, ← coeff_toPoly, coeff_ofArray]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases h : p.val[i]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    have : p.coeff i = 0 := by
      simp [CPolynomial.coeff, CPolynomial.Raw.coeff, Array.getD_eq_getD_getElem?, h]
    exact (Derivation.map_zero _).symm
  | some c =>
    simp only [Option.map_some, Option.getD_some]

lemma algebraMap_toPoly_polyD (tp p : Poly K) :
    algebraMap (Polynomial K) (RatFunc K) (polyD tp p).toPoly = monomialPolyDeriv (tpRF tp) p.toPoly := by
  rw [polyD, toPoly_add, toPoly_mul, toPoly_map_deriv, derivative_toPoly, map_add, map_mul,
    monomialPolyDeriv, tpRF]
  ring

/-- **Spec.** On representatives, `derivFun tp` is Phase 2's `monomialDeriv (t′)`. -/
theorem toRF_derivFun (tp : Poly K) (f : Frac K) :
    toRF (derivFun tp f) = monomialDeriv (tpRF tp) (toRF f) := by
  have hden : (f.1.den : Polynomial K) ≠ 0 := fun h0 =>
    f.1.den_ne_zero (toPoly_injective (h0.trans toPoly_zero.symm))
  have hrep : toRF f = RatFunc.mk f.1.num.toPoly f.1.den.toPoly := by
    rw [RatFunc.mk_eq_div]; rfl
  rw [hrep, monomialDeriv_mk, derivFun, toRF_mk]
  change algebraMap (Polynomial K) (RatFunc K) (polyD tp f.1.num * f.1.den - f.1.num * polyD tp f.1.den :
      Poly K).toPoly / algebraMap (Polynomial K) (RatFunc K) (f.1.den * f.1.den : Poly K).toPoly = _
  rw [toPoly_sub, toPoly_mul, toPoly_mul, toPoly_mul, map_sub, map_mul, map_mul, map_mul,
    algebraMap_toPoly_polyD, algebraMap_toPoly_polyD, monomialDerivAux, sq]

/-- **The derivation of `K(t)` with `t′ = tp`**, computable. -/
def derivation (tp : Poly K) : Derivation ℤ (Frac K) (Frac K) :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := derivFun tp
        map_zero' := toRF_injective (by rw [toRF_derivFun, toRF_zero, monomialDeriv_zero])
        map_add' := fun a b => toRF_injective (by
          rw [toRF_derivFun, toRF_add, toRF_add, monomialDeriv_add, toRF_derivFun,
            toRF_derivFun]) })
    (fun a b => toRF_injective (by
      change toRF (derivFun tp (a * b)) = toRF (a * derivFun tp b + b * derivFun tp a)
      rw [toRF_derivFun, toRF_mul, monomialDeriv_mul, toRF_add, toRF_mul, toRF_mul,
        toRF_derivFun, toRF_derivFun]
      ring))

theorem toRF_derivation (tp : Poly K) (f : Frac K) :
    toRF (derivation tp f) = monomialDeriv (tpRF tp) (toRF f) := toRF_derivFun tp f

end Deriv


/-! ### Values on constants and on `t` -/

section DerivValues

open scoped Differential

variable [Differential K]

lemma monomialDeriv_X' (w : RatFunc K) : monomialDeriv w RatFunc.X = w := by
  rw [← RatFunc.algebraMap_X, monomialDeriv_algebraMap, monomialPolyDeriv,
    Differential.mapCoeffs_X, Polynomial.derivative_X]
  simp

lemma monomialDeriv_C' (w : RatFunc K) (c : K) : monomialDeriv w (RatFunc.C c) = RatFunc.C c′ := by
  rw [← RatFunc.algebraMap_C, monomialDeriv_algebraMap, monomialPolyDeriv,
    Differential.mapCoeffs_C, Polynomial.derivative_C]
  simp

@[simp] lemma tpRF_C (c : K) : tpRF (CompPoly.CPolynomial.C c) = RatFunc.C c := by
  rw [tpRF, C_toPoly, RatFunc.algebraMap_C]

@[simp] lemma tpRF_C_mul_X (c : K) :
    tpRF (CompPoly.CPolynomial.C c * CompPoly.CPolynomial.X) = RatFunc.C c * RatFunc.X := by
  rw [tpRF, toPoly_mul, C_toPoly, X_toPoly, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- `D t = t′`. -/
theorem derivation_X (tp : Poly K) : derivation tp X = mk (RatFn.ofPoly tp) :=
  toRF_injective (by rw [toRF_derivation, toRF_X, monomialDeriv_X', toRF_mk,
    RatFn.toRatFunc_ofPoly]; rfl)

/-- `D` extends the derivation of `K`. -/
theorem derivation_C (tp : Poly K) (c : K) : derivation tp (C c) = C c′ :=
  toRF_injective (by rw [toRF_derivation, toRF_C, toRF_C, monomialDeriv_C'])

/-- `D t = c` when `t′ = c` is a constant. -/
theorem derivation_X_of_C (c : K) : derivation (CompPoly.CPolynomial.C c) X = C c :=
  toRF_injective (by rw [toRF_derivation, toRF_X, monomialDeriv_X', tpRF_C, toRF_C])

/-- `D t = c·t` when `t′ = c·t`. -/
theorem derivation_X_of_C_mul_X (c : K) :
    derivation (CompPoly.CPolynomial.C c * CompPoly.CPolynomial.X) X = C c * X :=
  toRF_injective (by rw [toRF_derivation, toRF_X, monomialDeriv_X', tpRF_C_mul_X, toRF_mul,
    toRF_C, toRF_X])

end DerivValues

end Frac

end Risch

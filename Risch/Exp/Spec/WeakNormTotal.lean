import Risch.Exp.Spec.BaseLevelSpec
import Risch.Exp.Spec.OracleNo
import Risch.Rational.IntegrateSound
import Risch.Rational.NoRootMod
import Risch.S2b.OpsCore

/-!
# Totality of the weak-normalization producer (Bronstein SI-I Thm 6.1.1, p.182)

`weakNormWitG tp split f` returns `q` and the witness for `f − Dq/q`; this file proves that witness
always passes `WeakNormEvX.check` (so the drivers' `err` exit after weak normalization is never
taken), at `ℚ(x)`, at log levels and at exp levels of a regular tower.

* `good_and_check`: every structural part of the check holds for the producer's witness (any `f`),
  so the check reduces to `noPosIntRootX r₀`. Needs only: the splitting producer passes its check,
  and the rational reader reads every constant (soundly).
* `Good.residue` / `Good.of_residue` / `Good.root`: a positive integer root `m` of `r₀` is exactly
  a residue `m` of `f` at a normal irreducible `p` (`ν_p(f − m·Dp/p) ≤ 1`, valuations).
* `mem_allRoots`: the producer's root list (`fast ++ slow`) is complete (`r₀(0) ≠ 0`).
* `weakNorm_total_gen`: one round removes every positive integer residue: if `m` were a residue
  of `f − Dq/q` at `p`, with `q = pᴱ·w`, then `m + E` is a residue of `f`, hence a listed root, and
  the `p`-part of `q` is `p^(m+E)`, so `m = 0`.
* `splitWitExp_check` (new): the exp-level splitting passes its check (Thm 5.1.2 via
  `hN_exp_model`).
* `weakNorm_total_base`, `weakNorm_total_log`, `weakNorm_total_exp`: the drivers' forms.
-/

namespace Risch.Exp.WN

open Polynomial Risch Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Model

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

lemma deriv_pow_succ_mul (η p m : k[X]) (j : ℕ) :
    (𝒟 η) (p ^ (j + 1) * m) = p ^ j * (((j : k[X]) + 1) * (𝒟 η) p * m + p * (𝒟 η) m) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

lemma natCast_add_one_isUnit (j : ℕ) : IsUnit ((j : k[X]) + 1) := by
  have : ((j : k[X]) + 1) = C ((j : k) + 1) := by simp
  rw [this]
  exact isUnit_C.mpr (IsUnit.mk0 _ (by exact_mod_cast Nat.succ_ne_zero j))

/-- **The structure of `d₁`** at a normal irreducible factor `p` of `d_n`. -/
theorem struct_d1 (η : k[X]) {dn g1g g1qa g1qb g1s g1t g2g d₁ g2qb g2s g2t p : k[X]}
    (hdn0 : dn ≠ 0) (e1 : dn = g1g * g1qa) (e2 : (𝒟 η) dn = g1g * g1qb)
    (e3 : g1s * dn + g1t * (𝒟 η) dn = g1g) (e4 : g1qa = g2g * d₁) (e5 : g1g = g2g * g2qb)
    (e6 : g2s * g1qa + g2t * g1g = g2g) (hp : Irreducible p) (hpn : ¬ p ∣ (𝒟 η) p)
    (hpd : p ∣ dn) :
    (p ∣ d₁ ↔ ¬ p ^ 2 ∣ dn) ∧
      (p ∣ d₁ → (∃ w, d₁ = p * w ∧ ¬ p ∣ w) ∧ ¬ p ∣ g1g ∧ ¬ p ∣ g2g) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨m, hm, hpm⟩ :=
    (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hdn0).exists_eq_pow_mul_and_not_dvd
  obtain ⟨j, hj⟩ : ∃ j, multiplicity p dn = j + 1 := by
    rcases h : multiplicity p dn with _ | j
    · rw [h, pow_zero, one_mul] at hm
      exact absurd (hm ▸ hpd) hpm
    · exact ⟨j, rfl⟩
  rw [hj] at hm
  have hD : (𝒟 η) dn = p ^ j * (((j : k[X]) + 1) * (𝒟 η) p * m + p * (𝒟 η) m) := by
    rw [hm]; exact deriv_pow_succ_mul η p m j
  have hpj : p ^ j ∣ g1g := by
    rw [← e3]
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
    · rw [hm]; exact dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.le_succ j)) m
    · rw [hD]; exact dvd_mul_right _ _
  have hpj1 : ¬ p ^ (j + 1) ∣ g1g := by
    intro h
    have h1 : p ^ (j + 1) ∣ (𝒟 η) dn := by rw [e2]; exact dvd_mul_of_dvd_left h _
    rw [hD, pow_succ] at h1
    have h2 := (mul_dvd_mul_iff_left (pow_ne_zero j hp0)).mp h1
    have h3 : p ∣ ((j : k[X]) + 1) * (𝒟 η) p * m := (dvd_add_left (dvd_mul_right p _)).mp h2
    rcases hp.prime.dvd_or_dvd h3 with h4 | h4
    · rcases hp.prime.dvd_or_dvd h4 with h5 | h5
      · exact hp.not_isUnit (isUnit_of_dvd_unit h5 (natCast_add_one_isUnit j))
      · exact hpn h5
    · exact hpm h4
  obtain ⟨m₁, hm₁⟩ := hpj
  have hpm₁ : ¬ p ∣ m₁ := fun ⟨x, hx⟩ => hpj1 ⟨x, by rw [hm₁, hx, pow_succ, mul_assoc]⟩
  have e1' : p * m = m₁ * g1qa := by
    have : p ^ j * (p * m) = p ^ j * (m₁ * g1qa) := by
      rw [← mul_assoc, ← pow_succ, ← hm, e1, hm₁, mul_assoc]
    exact mul_left_cancel₀ (pow_ne_zero j hp0) this
  have hpq : p ∣ g1qa := by
    have : p ∣ m₁ * g1qa := by rw [← e1']; exact dvd_mul_right p m
    exact (hp.prime.dvd_or_dvd this).resolve_left hpm₁
  obtain ⟨m₂, hm₂⟩ := hpq
  have hmm : m = m₁ * m₂ := by
    have : p * m = p * (m₁ * m₂) := by rw [e1', hm₂]; ring
    exact mul_left_cancel₀ hp0 this
  have hpm₂ : ¬ p ∣ m₂ := fun h => hpm (by rw [hmm]; exact dvd_mul_of_dvd_right h _)
  rcases j with _ | j
  · have hg1 : ¬ p ∣ g1g := by rw [hm₁, pow_zero, one_mul]; exact hpm₁
    have hg2 : ¬ p ∣ g2g := fun h => hg1 (by rw [e5]; exact dvd_mul_of_dvd_left h _)
    have hpd1 : p ∣ d₁ := by
      have : p ∣ g2g * d₁ := by rw [← e4, hm₂]; exact dvd_mul_right p m₂
      exact (hp.prime.dvd_or_dvd this).resolve_left hg2
    obtain ⟨w, hw⟩ := hpd1
    have hm₂' : m₂ = g2g * w := by
      have : p * m₂ = p * (g2g * w) := by rw [← hm₂, e4, hw]; ring
      exact mul_left_cancel₀ hp0 this
    have hpw : ¬ p ∣ w := fun h => hpm₂ (by rw [hm₂']; exact dvd_mul_of_dvd_right h _)
    have hsq : ¬ p ^ 2 ∣ dn := by
      rw [hm, zero_add, pow_one]
      rintro ⟨x, hx⟩
      exact hpm ⟨x, mul_left_cancel₀ hp0 (by rw [hx]; ring)⟩
    exact ⟨⟨fun _ => hsq, fun _ => ⟨w, hw⟩⟩, fun _ => ⟨⟨w, hw, hpw⟩, hg1, hg2⟩⟩
  · have hg1 : p ∣ g1g := by
      rw [hm₁]; exact dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero j)) _
    have hg2 : p ∣ g2g := by
      rw [← e6]
      exact dvd_add (dvd_mul_of_dvd_right (by rw [hm₂]; exact dvd_mul_right p m₂) _)
        (dvd_mul_of_dvd_right hg1 _)
    obtain ⟨g', hg'⟩ := hg2
    have hm₂' : m₂ = g' * d₁ := by
      have : p * m₂ = p * (g' * d₁) := by rw [← hm₂, e4, hg']; ring
      exact mul_left_cancel₀ hp0 this
    have hpd1 : ¬ p ∣ d₁ := fun h => hpm₂ (by rw [hm₂']; exact dvd_mul_of_dvd_right h _)
    have hsq : p ^ 2 ∣ dn := by
      rw [hm]; exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) m
    exact ⟨⟨fun h => absurd h hpd1, fun h => absurd hsq h⟩, fun h => absurd h hpd1⟩

omit [CharZero k] in
/-- The monic gcd of a squarefree `P` and `κP` has constant coefficients. -/
theorem mapCoeffs_eq_zero_of_gcd {P g : k[X]} (hP : Squarefree P) (hg : g.Monic) (h1 : g ∣ P)
    (h2 : g ∣ Differential.mapCoeffs P) : Differential.mapCoeffs g = 0 := by
  obtain ⟨h, rfl⟩ := h1
  have hcop : IsCoprime g h := by
    refine isCoprime_of_irreducible_dvd (fun h0 => hg.ne_zero h0.1) fun z hz hzg hzh => ?_
    exact hz.not_isUnit (hP z (mul_dvd_mul hzg hzh))
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have h3 : g ∣ h * Differential.mapCoeffs g := (dvd_add_right (dvd_mul_right g _)).mp h2
  have h4 : g ∣ Differential.mapCoeffs g := hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at h3)
  apply eq_zero_of_dvd_of_degree_lt h4
  rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
  intro i hi
  rw [Differential.coeff_mapCoeffs]
  rcases eq_or_lt_of_le (show g.natDegree ≤ i by exact_mod_cast hi) with h | h
  · rw [← h, hg.coeff_natDegree, Derivation.map_one_eq_zero]
  · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]

omit [CharZero k] in
theorem pow_mul_exponent_unique {p w w' : k[X]} (hp : Irreducible p) {a b : ℕ}
    (h : p ^ a * w = p ^ b * w') (hw : ¬ p ∣ w) (hw' : ¬ p ∣ w') : a = b := by
  have hp0 : p ≠ 0 := hp.ne_zero
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have : w = p ^ (c + 1) * w' := by
      apply mul_left_cancel₀ (pow_ne_zero a hp0)
      rw [h, pow_add, pow_add, pow_add]; ring
    exact hw (by rw [this]; exact dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero c)) _)
  · exact hab
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have : w' = p ^ (c + 1) * w := by
      apply mul_left_cancel₀ (pow_ne_zero b hp0)
      rw [← h, pow_add, pow_add, pow_add]; ring
    exact hw' (by rw [this]; exact dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero c)) _)

section Val

open WithZero

local notation "ι" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

variable {p : k[X]} (hp : Irreducible p)

local notation "ν" => valuationAt hp

include hp

omit [CharZero k] [Differential k] in
lemma val_div_le_one (b c : k[X]) (hc : ¬ p ∣ c) : ν (ι b / ι c) ≤ 1 := by
  rw [map_div₀, (valuation_algebraMap_eq_one_iff hp c).mpr hc, div_one]
  exact valuation_algebraMap_le_one hp b

omit [CharZero k] in
lemma val_logDeriv_p (η : k[X]) (hpn : ¬ p ∣ (𝒟 η) p) {c : k} (hc : c ≠ 0) :
    ν (algebraMap k (RatFunc k) c * ((Δ η) (ι p) / ι p)) = exp (1 : ℤ) := by
  rw [map_mul, valuation_algebraMap_const hp hc, one_mul,
    monomialDerivation_algebraMap_eq_implicitDeriv, map_div₀,
    (valuation_algebraMap_eq_one_iff hp _).mpr hpn, valuation_algebraMap_self hp, one_div,
    ← exp_neg, neg_neg]

omit [CharZero k] [Differential k] in
lemma val_eq_of_sub {x y : RatFunc k} (h : ν (x - y) ≤ 1) (hy : ν y = exp (1 : ℤ)) :
    ν x = exp (1 : ℤ) := by
  have hlt : ν (x - y) < ν y := by
    rw [hy]; exact lt_of_le_of_lt h (by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num))
  have := Valuation.map_add_eq_of_lt_left ν hlt
  rw [add_sub_cancel] at this
  rw [this, hy]

omit [CharZero k] [Differential k] in
lemma denom_of_val_eq_exp_one {F : RatFunc k} (h : ν F = exp (1 : ℤ)) :
    p ∣ F.denom ∧ ¬ p ^ 2 ∣ F.denom := by
  have hpd : p ∣ F.denom := by
    by_contra hn
    have := (valuation_le_one_iff hp F).mpr hn
    rw [h, ← exp_zero] at this
    exact absurd (exp_le_exp.mp this) (by norm_num)
  refine ⟨hpd, ?_⟩
  rintro ⟨h', hh'⟩
  have hnum : ¬ p ∣ F.num := fun hn =>
    hp.not_isUnit ((RatFunc.isCoprime_num_denom F).isUnit_of_dvd' hn hpd)
  have hF : ν F = (ν (ι F.denom))⁻¹ := by
    conv_lhs => rw [← RatFunc.num_div_denom F]
    rw [map_div₀, (valuation_algebraMap_eq_one_iff hp _).mpr hnum, one_div]
  have hden : ν (ι F.denom) ≤ exp (-2 : ℤ) := by
    rw [hh', map_mul, map_mul, map_pow, map_pow, valuation_algebraMap_self hp]
    calc exp (-1 : ℤ) ^ 2 * ν (ι h') ≤ exp (-1 : ℤ) ^ 2 * 1 :=
          mul_le_mul_right (valuation_algebraMap_le_one hp h') _
      _ = exp (-2 : ℤ) := by rw [mul_one, ← exp_nsmul]; rfl
  have h0 : ν (ι F.denom) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero F))
  have he : ν (ι F.denom) = exp (-1 : ℤ) := by
    rw [h] at hF
    rw [← inv_inv (ν (ι F.denom)), ← hF, ← exp_neg]
  rw [he] at hden
  exact absurd (exp_le_exp.mp hden) (by norm_num)

end Val

end Model

section Gen

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]
  [ToRat K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

lemma pm_id (p : Poly K) : pm (RingHom.id K) p = τ p := by simp [pm]

lemma tp_ne_zero {p : Poly K} (h : p ≠ 0) : τ p ≠ 0 :=
  (CompPoly.CPolynomial.toPoly_eq_zero_iff p).not.mpr h

lemma gcdWit_tp (a b : Poly K) :
    τ a = τ (gcdWit a b).g * τ (gcdWit a b).qa ∧ τ b = τ (gcdWit a b).g * τ (gcdWit a b).qb ∧
      τ (gcdWit a b).s * τ a + τ (gcdWit a b).t * τ b = τ (gcdWit a b).g := by
  have h := (gcdWit_check a b).1
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 := congrArg CompPoly.CPolynomial.toPoly h1
  have e2 := congrArg CompPoly.CPolynomial.toPoly h2
  have e3 := congrArg CompPoly.CPolynomial.toPoly h3
  rw [CompPoly.CPolynomial.toPoly_mul] at e1 e2
  rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.toPoly_mul] at e3
  exact ⟨e1, e2, e3⟩

lemma split_tp (tp : Poly K) (e : SplitEvX K) (d : Poly K) (h : e.check tp d = true) :
    τ d = τ e.ds * τ e.dn ∧ τ e.ds ≠ 0 ∧ IsSpecialPoly (τ tp) (τ e.ds) ∧
      ∀ p : K[X], Irreducible p → p ∣ τ e.dn → ¬ p ∣ (𝒟 (τ tp)) p := by
  have hm := SplitEvX.check_map (RingHom.id K) (fun _ => rfl) tp d e h
  have hs := SplitEv.sound hm
  obtain ⟨h1, -, -, -, -, h6⟩ := hm
  simp only [SplitEvX.toModel, pm_id] at h1 h6 hs
  exact ⟨h1, h6, hs.2, fun p hp hpd => not_dvd_implicitDeriv_self hp (hs.1 p hp hpd)⟩

lemma tp_dz (P : Poly K) : τ (dz P) = Differential.mapCoeffs (τ P) := by
  rw [dz, Poly.toPoly_polyDM, CompPoly.CPolynomial.toPoly_zero]
  simp [Differential.implicitDeriv]

lemma readMonic_of_const
    (hsome : ∀ x : K, x′ = 0 → ∃ q : ℚ, ToRat.toRat? x = some q)
    (hsound : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K)) (R : Poly K)
    (hR : R.leadingCoeff = 1) (hc : ∀ i, (R.coeff i)′ = 0) :
    ∃ r, readMonic R = some r ∧ toK K r = R := by
  cases h : readMonic R with
  | none =>
    exfalso
    unfold readMonic at h
    simp only at h
    split_ifs at h with hn
    obtain ⟨c, hc', hcn⟩ := List.any_eq_true.mp hn
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc'
    rw [hR, div_one] at hcn
    obtain ⟨q, hq⟩ := hsome _ (hc i)
    rw [hq] at hcn
    exact absurd hcn (by simp)
  | some r =>
    refine ⟨r, rfl, ?_⟩
    rw [readMonic_spec hsound R r h, hR, inv_one]
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, map_one, one_mul]

/-- What a weak-normalization witness produced for `f` satisfies (computed from `f`). -/
structure Good (tp : Poly K) (f : Frac K) (e : WeakNormEvX K) : Prop where
  d1ne : τ e.g2.qa ≠ 0
  den : τ f.1.den = τ e.g2.qa * τ e.c
  num : τ f.1.num = τ e.a * τ e.c + τ e.b * τ e.g2.qa
  pd1 : ∀ p : K[X], Irreducible p → p ∣ τ e.g2.qa →
    ¬ p ∣ (𝒟 (τ tp)) p ∧ (∃ w, τ e.g2.qa = p * w ∧ ¬ p ∣ w) ∧ ¬ p ∣ τ e.c
  sq1 : ∀ p : K[X], Irreducible p → ¬ p ∣ (𝒟 (τ tp)) p → p ∣ τ f.1.den → ¬ p ^ 2 ∣ τ f.1.den →
    p ∣ τ e.g2.qa
  res : τ (e.res tp) = monoRTResultant (τ tp) (τ e.a) (τ e.g2.qa)
  cop : IsCoprime (τ e.a) (τ e.g2.qa)
  rsc : GcdEv.Check (τ (e.res tp)) (derivative (τ (e.res tp)))
    ⟨τ e.rs.g, τ e.rs.qa, τ e.rs.qb, τ e.rs.s, τ e.rs.t⟩
  r0a : τ (toK K e.r₀) = τ e.A * τ e.rs.qa + τ e.B * Differential.mapCoeffs (τ e.rs.qa)
  r0b : ∃ q, τ e.rs.qa = τ (toK K e.r₀) * q
  r0ne : τ e.r₀ ≠ 0

end Gen

section Res

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

omit [CharZero k] in
/-- `r(z₀) = 0` iff `d` and `a − z₀·Dd` have a common factor. -/
theorem eval_monoRTResultant_eq_zero_iff (η a d : k[X]) (hd : d ≠ 0) (z : k) :
    (monoRTResultant η a d).eval z = 0 ↔ ¬ IsCoprime d (a - C z * (𝒟 η) d) := by
  have hle : (a - C z * (𝒟 η) d).natDegree ≤ (rtPoly η a d).natDegree := by
    have : (rtPoly η a d).map (evalRingHom z) = a - C z * (𝒟 η) d := by
      have hid : (evalRingHom z).comp (C : k →+* k[X]) = RingHom.id k := by ext; simp
      rw [rtPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, hid,
        Polynomial.map_id, Polynomial.map_map, hid, Polynomial.map_id, Polynomial.map_C,
        coe_evalRingHom, eval_X]
    rw [← this]
    exact natDegree_map_le
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [eval_monoRTResultant, hj, resultant_add_right_deg _ _ _ _ j le_rfl, coeff_natDegree,
    mul_eq_zero, resultant_eq_zero_iff]
  have hl : d.leadingCoeff ^ j ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hd)
  constructor
  · rintro (h | h)
    · exact absurd h hl
    · exact h.2
  · intro h; exact Or.inr ⟨Or.inl hd, h⟩

end Res

section Gen2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]
  [ToRat K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "Δ" η => monomialDerivation (algebraMap K[X] (RatFunc K) η)

lemma toRF_eq (f : Frac K) : Frac.toRF f = ι (τ f.1.num) / ι (τ f.1.den) := rfl

lemma toRF_denom (f : Frac K) : (Frac.toRF f).denom = τ f.1.den := by
  have h := rm_denom_of_reduced (RingHom.id K) f
  rw [pm_id] at h
  have e : rm (RingHom.id K) f.1 = Frac.toRF f := by rw [rm_eq, pm_id, pm_id]; rfl
  rwa [e] at h

/-! ### The weak normalizer over `K₀` (`weakNormEvForGK ops`, `r₀ ∈ K₀[z]`; ADR 0051 E2-c)

`good_and_check`, `Good` and the lemmas on it, generalized in place: `GoodC` (no reader), `GoodK`
along `ρ : K₀ →+* K`, for any `ops`; `ℚ`'s `Good` is `GoodK` along `Rat.castHom K` (`Good.toK`). -/

section GenKCore

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

open Risch.S2b (ExpOps WeakNormEvXG weakNormEvForGK)

/-- The resultant a witness over `K₀` is about, computed (`WeakNormEvX.res`). -/
def resG (tp : Poly K) (e : WeakNormEvXG K₀ K) : Poly K :=
  rtResultantF e.a (Poly.polyDM tp e.g2.qa) e.g2.qa

/-- What the producer's witness for `f` satisfies, for any reader (`Good` without `r₀`). -/
structure GoodC (tp : Poly K) (f : Frac K) (e : WeakNormEvXG K₀ K) : Prop where
  d1ne : τ e.g2.qa ≠ 0
  den : τ f.1.den = τ e.g2.qa * τ e.c
  num : τ f.1.num = τ e.a * τ e.c + τ e.b * τ e.g2.qa
  pd1 : ∀ p : K[X], Irreducible p → p ∣ τ e.g2.qa →
    ¬ p ∣ (𝒟 (τ tp)) p ∧ (∃ w, τ e.g2.qa = p * w ∧ ¬ p ∣ w) ∧ ¬ p ∣ τ e.c
  sq1 : ∀ p : K[X], Irreducible p → ¬ p ∣ (𝒟 (τ tp)) p → p ∣ τ f.1.den → ¬ p ^ 2 ∣ τ f.1.den →
    p ∣ τ e.g2.qa
  res : τ (resG tp e) = monoRTResultant (τ tp) (τ e.a) (τ e.g2.qa)
  cop : IsCoprime (τ e.a) (τ e.g2.qa)
  rsc : GcdEv.Check (τ (resG tp e)) (derivative (τ (resG tp e)))
    ⟨τ e.rs.g, τ e.rs.qa, τ e.rs.qb, τ e.rs.s, τ e.rs.t⟩

/-- **`Good` over `K₀`** along `ρ : K₀ →+* K` (the reader's part: `r₀` read into `K₀[z]`). -/
structure GoodK (ρ : K₀ →+* K) (tp : Poly K) (f : Frac K) (e : WeakNormEvXG K₀ K) : Prop
    extends GoodC tp f e where
  r0a : (τ e.r₀).map ρ = τ e.A * τ e.rs.qa + τ e.B * Differential.mapCoeffs (τ e.rs.qa)
  r0b : ∃ q, τ e.rs.qa = (τ e.r₀).map ρ * q
  r0ne : τ e.r₀ ≠ 0

/-- **The producer's witness satisfies `GoodC`, for any `ops`** (the structural half of
`good_and_check`; the reader is not used). -/
theorem goodC_of (tp : Poly K) (split : Poly K → SplitEvX K) (ops : ExpOps K₀ K)
    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true) (f : Frac K) :
    GoodC tp f (weakNormEvForGK ops tp split f) := by
  set sp := split f.1.den with hsp
  set g1 := gcdWit sp.dn (Poly.polyDM tp sp.dn) with hg1
  set g2 := gcdWit g1.qa g1.g with hg2
  set d₁ := g2.qa with hd₁
  set c := CompPoly.CPolynomial.divR f.1.den d₁ with hc
  set bz := gcdWit c d₁ with hbz
  set a := CompPoly.CPolynomial.modU (bz.s * f.1.num) d₁ with ha
  set b := CompPoly.CPolynomial.divR (f.1.num - a * c) d₁ with hb
  set r := rtResultantF a (Poly.polyDM tp d₁) d₁ with hr
  set rs := gcdWit r (CompPoly.CPolynomial.derivative r) with hrs
  have he : weakNormEvForGK ops tp split f = ⟨sp, g1, g2, c, a, b, rs,
      (ops.readMonic (gcdWit rs.qa (dz rs.qa)).g).getD 1, (gcdWit rs.qa (dz rs.qa)).s,
      (gcdWit rs.qa (dz rs.qa)).t⟩ := rfl
  rw [he]
  have hden0 : τ f.1.den ≠ 0 := tp_ne_zero f.1.den_ne_zero
  have hspc := hsplit _ f.1.den_ne_zero
  obtain ⟨hS1, hds0, hspec, hnorm⟩ := split_tp tp sp f.1.den hspc
  have hdn0 : τ sp.dn ≠ 0 := fun h0 => hden0 (by rw [hS1, h0, mul_zero])
  obtain ⟨E1, E2, E3⟩ := gcdWit_tp sp.dn (Poly.polyDM tp sp.dn)
  rw [Poly.toPoly_polyDM] at E2 E3
  obtain ⟨E4, E5, E6⟩ := gcdWit_tp g1.qa g1.g
  have hdenEq : τ f.1.den = τ d₁ * (τ sp.ds * τ g1.g * τ g2.g) := by
    rw [hS1, E1, E4]; ring
  have hd10 : τ d₁ ≠ 0 := fun h0 => hden0 (by rw [hdenEq, h0, zero_mul])
  have hd10' : d₁ ≠ 0 := fun h0 => hd10 (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  have hcE : τ c = τ sp.ds * τ g1.g * τ g2.g := by
    rw [hc, toPoly_divR, hdenEq, mul_div_cancel_left₀ _ hd10]
  have hden' : τ f.1.den = τ d₁ * τ c := by rw [hcE, hdenEq]
  have hstr := fun p hp hpn hpd => struct_d1 (τ tp) hdn0 E1 E2 E3 E4 E5 E6 (p := p) hp hpn hpd
  have hdnE : τ sp.dn = τ d₁ * (τ g1.g * τ g2.g) := by rw [E1, E4]; ring
  have hnds : ∀ p : K[X], Irreducible p → ¬ p ∣ (𝒟 (τ tp)) p → ¬ p ∣ τ sp.ds := fun p hp hpn h =>
    hpn (IsSpecialPoly.of_dvd hspec hds0 h)
  have pd1 : ∀ p : K[X], Irreducible p → p ∣ τ d₁ →
      ¬ p ∣ (𝒟 (τ tp)) p ∧ (∃ w, τ d₁ = p * w ∧ ¬ p ∣ w) ∧ ¬ p ∣ τ c := by
    intro p hp hpd
    have hpdn : p ∣ τ sp.dn := by rw [hdnE]; exact dvd_mul_of_dvd_left hpd _
    have hpn := hnorm p hp hpdn
    obtain ⟨hw, hg1', hg2'⟩ := (hstr p hp hpn hpdn).2 hpd
    refine ⟨hpn, hw, ?_⟩
    rw [hcE]
    intro h
    rcases hp.prime.dvd_or_dvd h with h | h
    · rcases hp.prime.dvd_or_dvd h with h | h
      · exact hnds p hp hpn h
      · exact hg1' h
    · exact hg2' h
  have sq1 : ∀ p : K[X], Irreducible p → ¬ p ∣ (𝒟 (τ tp)) p → p ∣ τ f.1.den →
      ¬ p ^ 2 ∣ τ f.1.den → p ∣ τ d₁ := by
    intro p hp hpn hpd hp2
    have hpdn : p ∣ τ sp.dn := by
      rw [hS1] at hpd
      exact (hp.prime.dvd_or_dvd hpd).resolve_left (hnds p hp hpn)
    refine ((hstr p hp hpn hpdn).1).mpr fun h => hp2 ?_
    rw [hS1]; exact dvd_mul_of_dvd_right h _
  have hcop : IsCoprime (τ c) (τ d₁) :=
    isCoprime_of_irreducible_dvd (fun h => hd10 h.2) fun z hz hzc hzd => (pd1 z hz hzd).2.2 hzc
  have hbz1 : τ bz.g = 1 := by
    have hGa := (gcdWit_check c d₁).2
    have hu : IsUnit (τ bz.g) := hGa.isUnit_iff.mpr
      (hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
    have hm : (τ bz.g).Monic := by
      rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]
      exact gcdWit_monic c d₁ (Or.inr hd10')
    exact hm.isUnit_iff.mp hu
  obtain ⟨-, -, B3⟩ := gcdWit_tp c d₁
  rw [hbz1] at B3
  have haE : τ a = (τ bz.s * τ f.1.num) % τ d₁ := by
    rw [ha, CompPoly.CPolynomial.modU_toPoly _ _ hd10', CompPoly.CPolynomial.toPoly_mul]
  have hdvd : τ d₁ ∣ τ f.1.num - τ a * τ c := by
    rw [haE, EuclideanDomain.mod_eq_sub_mul_div]
    refine ⟨τ f.1.num * τ bz.t + (τ bz.s * τ f.1.num / τ d₁) * τ c, ?_⟩
    linear_combination (-τ f.1.num) * B3
  have hbE : τ b = (τ f.1.num - τ a * τ c) / τ d₁ := by
    rw [hb, toPoly_divR, CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul]
  have hnum : τ f.1.num = τ a * τ c + τ b * τ d₁ := by
    rw [hbE, mul_comm _ (τ d₁), EuclideanDomain.mul_div_cancel' hd10 hdvd]; ring
  have hcopad : IsCoprime (τ a) (τ d₁) := by
    have hc0 : IsCoprime (τ f.1.num) (τ f.1.den) := Risch.Poly.isCoprime_of_gcdMonic_eq_one f.2.2
    rw [hnum, hden'] at hc0
    have h1 : IsCoprime (τ a * τ c + τ b * τ d₁) (τ d₁) := hc0.of_mul_right_left
    have h2 : IsCoprime (τ a * τ c) (τ d₁) := by
      have := h1.add_mul_right_left (-τ b)
      simpa using this
    exact h2.of_mul_left_left
  have hrE : τ r = monoRTResultant (τ tp) (τ a) (τ d₁) := by
    rw [hr, rtResultantF_eq]
    exact toPoly_rtResultantM' (τ tp) _ _ _ (Poly.toPoly_polyDM _ _)
  obtain ⟨R1, R2, R3⟩ := gcdWit_tp r (CompPoly.CPolynomial.derivative r)
  rw [CompPoly.CPolynomial.derivative_toPoly] at R2 R3
  exact ⟨hd10, hden', hnum, pd1, sq1, hrE, hcopad, ⟨R1, R2, R3⟩⟩

end GenKCore

section GenKLemmas

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] {ρ : K₀ →+* K}
variable {tp : Poly K} {f : Frac K} {e : Risch.S2b.WeakNormEvXG K₀ K}

lemma GoodC.res_ne (h : GoodC tp f e) : τ (resG tp e) ≠ 0 := by
  rw [h.res]; exact monoRTResultant_ne_zero _ h.cop

lemma GoodC.toRF (h : GoodC tp f e) :
    Frac.toRF f = ι (τ e.a) / ι (τ e.g2.qa) + ι (τ e.b) / ι (τ e.c) := by
  have hd1 : ι (τ e.g2.qa) ≠ 0 := RatFunc.algebraMap_ne_zero h.d1ne
  have hc0 : τ e.c ≠ 0 := fun h0 => tp_ne_zero f.1.den_ne_zero (by rw [h.den, h0, mul_zero])
  have hc : ι (τ e.c) ≠ 0 := RatFunc.algebraMap_ne_zero hc0
  rw [toRF_eq, h.num, h.den, map_add, map_mul, map_mul, map_mul]
  field_simp

/-- A root `m` of `r₀` gives a common factor of `d₁` and `a − m·Dd₁`. -/
theorem GoodK.not_coprime (h : GoodK ρ tp f e) (m : ℕ) (hm : (τ e.r₀).eval (m : K₀) = 0) :
    ¬ IsCoprime (τ e.g2.qa) (τ e.a - C (m : K) * (𝒟 (τ tp)) (τ e.g2.qa)) := by
  rw [← eval_monoRTResultant_eq_zero_iff _ _ _ h.d1ne, ← h.res]
  have h1 : ((τ e.r₀).map ρ).eval (m : K) = 0 := by
    rw [eval_natCast_map, hm, map_zero]
  obtain ⟨q, hq⟩ := h.r0b
  have h2 : (τ e.rs.qa).eval (m : K) = 0 := by rw [hq, eval_mul, h1, zero_mul]
  rw [h.rsc.1, eval_mul, h2, mul_zero]

/-- Conversely, a common factor at `m` makes `m` a root of `r₀`. -/
theorem GoodK.root (h : GoodK ρ tp f e) (m : ℕ) {p : K[X]} (hp : Irreducible p)
    (hpd : p ∣ τ e.g2.qa) (hpa : p ∣ τ e.a - C (m : K) * (𝒟 (τ tp)) (τ e.g2.qa)) :
    (τ e.r₀).eval (m : K₀) = 0 := by
  have hnc : ¬ IsCoprime (τ e.g2.qa) (τ e.a - C (m : K) * (𝒟 (τ tp)) (τ e.g2.qa)) :=
    fun hc => hp.not_isUnit (hc.isUnit_of_dvd' hpd hpa)
  rw [← eval_monoRTResultant_eq_zero_iff _ _ _ h.d1ne, ← h.res] at hnc
  have h2 : (τ e.rs.qa).eval (m : K) = 0 := eval_sqfreePart_eq_zero h.res_ne h.rsc hnc
  have h3 : (Differential.mapCoeffs (τ e.rs.qa)).eval (m : K) = 0 := by
    have := Differential.deriv_aeval_eq (A := K) (R := K) (m : K) (τ e.rs.qa)
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_eq_eval_map, Polynomial.map_id, h2,
      map_zero, Derivation.map_natCast, mul_zero, add_zero] at this
    exact this.symm
  have h4 : ((τ e.r₀).map ρ).eval (m : K) = 0 := by
    rw [h.r0a, eval_add, eval_mul, eval_mul, h2, h3, mul_zero, mul_zero, add_zero]
  rw [eval_natCast_map] at h4
  exact ρ.injective (by rw [h4, map_zero])

theorem GoodK.eval_zero (h : GoodK ρ tp f e) : (τ e.r₀).eval 0 ≠ 0 := by
  intro h0
  have := h.not_coprime 0 (by simpa using h0)
  simp only [Nat.cast_zero, map_zero, zero_mul, sub_zero] at this
  exact this h.cop.symm

/-- **A positive root of `r₀` is a residue** at a normal irreducible `p`. -/
theorem GoodK.residue (h : GoodK ρ tp f e) (m : ℕ) (hm : (τ e.r₀).eval (m : K₀) = 0) :
    ∃ (p : K[X]) (hp : Irreducible p), ¬ p ∣ (𝒟 (τ tp)) p ∧
      valuationAt hp (Frac.toRF f - algebraMap K (RatFunc K) (m : K) *
        ((Δ (τ tp)) (ι p) / ι p)) ≤ 1 := by
  have hnc := h.not_coprime m hm
  by_contra hne
  push Not at hne
  apply hnc
  refine isCoprime_of_irreducible_dvd (fun h0 => h.d1ne h0.1) fun p hp hpd hpa => ?_
  obtain ⟨hpn, ⟨w, hw, hpw⟩, hpc⟩ := h.pd1 p hp hpd
  have h1 := (valuation_sub_logDeriv_le_one_iff hp (τ tp) _ _ w hw hpw (m : K)).mpr hpa
  have h2 := val_div_le_one hp (τ e.b) (τ e.c) hpc
  refine (not_le.mpr (hne p hp hpn)) ?_
  rw [h.toRF]
  have : ι (τ e.a) / ι (τ e.g2.qa) + ι (τ e.b) / ι (τ e.c) -
      algebraMap K (RatFunc K) (m : K) * ((Δ (τ tp)) (ι p) / ι p) =
      (ι (τ e.a) / ι (τ e.g2.qa) - algebraMap K (RatFunc K) (m : K) * ((Δ (τ tp)) (ι p) / ι p)) +
        ι (τ e.b) / ι (τ e.c) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h1 h2)

/-- **A residue `m ≠ 0` at a normal irreducible `p` is seen by the witness**: `p ∣ d₁` and
`p ∣ a − m·Dd₁`. -/
theorem GoodC.of_residue (h : GoodC tp f e) {p : K[X]} (hp : Irreducible p)
    (hpn : ¬ p ∣ (𝒟 (τ tp)) p) (m : ℕ) (hm : m ≠ 0)
    (hv : valuationAt hp (Frac.toRF f - algebraMap K (RatFunc K) (m : K) *
        ((Δ (τ tp)) (ι p) / ι p)) ≤ 1) :
    p ∣ τ e.g2.qa ∧ p ∣ τ e.a - C (m : K) * (𝒟 (τ tp)) (τ e.g2.qa) := by
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm
  have hF := val_eq_of_sub hp hv (val_logDeriv_p hp (τ tp) hpn hm')
  obtain ⟨hd, hd2⟩ := denom_of_val_eq_exp_one hp hF
  rw [toRF_denom] at hd hd2
  have hpd := h.sq1 p hp hpn hd hd2
  obtain ⟨-, ⟨w, hw, hpw⟩, hpc⟩ := h.pd1 p hp hpd
  refine ⟨hpd, (valuation_sub_logDeriv_le_one_iff hp (τ tp) _ _ w hw hpw (m : K)).mp ?_⟩
  have h2 := val_div_le_one hp (τ e.b) (τ e.c) hpc
  rw [h.toRF] at hv
  have : ι (τ e.a) / ι (τ e.g2.qa) - algebraMap K (RatFunc K) (m : K) * ((Δ (τ tp)) (ι p) / ι p) =
      (ι (τ e.a) / ι (τ e.g2.qa) + ι (τ e.b) / ι (τ e.c) -
        algebraMap K (RatFunc K) (m : K) * ((Δ (τ tp)) (ι p) / ι p)) - ι (τ e.b) / ι (τ e.c) := by
    ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans (max_le hv h2)

end GenKLemmas

variable {tp : Poly K} {f : Frac K} {e : WeakNormEvX K}

/-- **`Good` is `GoodK` along `Rat.castHom K`** (`r₀ ∈ ℚ[z]`; the witness re-typed field for
field). -/
theorem Good.toK (h : Good tp f e) : GoodK (Rat.castHom K) tp f
    (⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ : Risch.S2b.WeakNormEvXG ℚ K) :=
  { d1ne := h.d1ne, den := h.den, num := h.num, pd1 := h.pd1, sq1 := h.sq1, res := h.res,
    cop := h.cop, rsc := h.rsc, r0a := by rw [← toPoly_toK]; exact h.r0a,
    r0b := by rw [← toPoly_toK]; exact h.r0b, r0ne := h.r0ne }

/-- Conversely, `GoodK` along `Rat.castHom K` of the re-typed witness is `Good`. -/
theorem Good.ofK (h : GoodK (Rat.castHom K) tp f
    (⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ : Risch.S2b.WeakNormEvXG ℚ K)) :
    Good tp f e :=
  { d1ne := h.d1ne, den := h.den, num := h.num, pd1 := h.pd1, sq1 := h.sq1, res := h.res,
    cop := h.cop, rsc := h.rsc, r0a := by rw [toPoly_toK]; exact h.r0a,
    r0b := by rw [toPoly_toK]; exact h.r0b, r0ne := h.r0ne }

lemma Good.res_ne (h : Good tp f e) : τ (e.res tp) ≠ 0 := h.toK.res_ne

lemma Good.toRF (h : Good tp f e) :
    Frac.toRF f = ι (τ e.a) / ι (τ e.g2.qa) + ι (τ e.b) / ι (τ e.c) := h.toK.toRF

/-- A root `m` of `r₀` gives a common factor of `d₁` and `a − m·Dd₁`. -/
theorem Good.not_coprime (h : Good tp f e) (m : ℕ) (hm : (τ e.r₀).eval (m : ℚ) = 0) :
    ¬ IsCoprime (τ e.g2.qa) (τ e.a - C (m : K) * (𝒟 (τ tp)) (τ e.g2.qa)) :=
  h.toK.not_coprime m hm

/-- Conversely, a common factor at `m` makes `m` a root of `r₀`. -/
theorem Good.root (h : Good tp f e) (m : ℕ) {p : K[X]} (hp : Irreducible p) (hpd : p ∣ τ e.g2.qa)
    (hpa : p ∣ τ e.a - C (m : K) * (𝒟 (τ tp)) (τ e.g2.qa)) : (τ e.r₀).eval (m : ℚ) = 0 :=
  h.toK.root m hp hpd hpa

theorem Good.eval_zero (h : Good tp f e) : (τ e.r₀).eval 0 ≠ 0 := h.toK.eval_zero

/-- **A positive root of `r₀` is a residue** at a normal irreducible `p`. -/
theorem Good.residue (h : Good tp f e) (m : ℕ) (hm : (τ e.r₀).eval (m : ℚ) = 0) :
    ∃ (p : K[X]) (hp : Irreducible p), ¬ p ∣ (𝒟 (τ tp)) p ∧
      valuationAt hp (Frac.toRF f - algebraMap K (RatFunc K) (m : K) *
        ((Δ (τ tp)) (ι p) / ι p)) ≤ 1 :=
  h.toK.residue m hm

/-- **A residue `m ≠ 0` at a normal irreducible `p` is seen by the witness**: `p ∣ d₁` and
`p ∣ a − m·Dd₁`. -/
theorem Good.of_residue (h : Good tp f e) {p : K[X]} (hp : Irreducible p)
    (hpn : ¬ p ∣ (𝒟 (τ tp)) p) (m : ℕ) (hm : m ≠ 0)
    (hv : valuationAt hp (Frac.toRF f - algebraMap K (RatFunc K) (m : K) *
        ((Δ (τ tp)) (ι p) / ι p)) ≤ 1) :
    p ∣ τ e.g2.qa ∧ p ∣ τ e.a - C (m : K) * (𝒟 (τ tp)) (τ e.g2.qa) :=
  h.toK.of_residue hp hpn m hm hv

end Gen2

section Roots

local notation "τ" => CompPoly.CPolynomial.toPoly

lemma deflate_root : ∀ (roots : List ℚ) (p : Poly ℚ), τ p ≠ 0 → ∀ a : ℚ, (τ p).eval a = 0 →
    a ∉ roots → (τ (Poly.deflateRoots p roots)).eval a = 0 := by
  intro roots
  induction roots with
  | nil => intro p _ a ha _; exact ha
  | cons b rest ih =>
    intro p hp a ha hab
    set V : Poly ℚ := CompPoly.CPolynomial.X - CompPoly.CPolynomial.C b
    have hVp : τ V = Polynomial.X - Polynomial.C b := by
      rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.X_toPoly,
        CompPoly.CPolynomial.C_toPoly]
    have hV : 0 < (τ V).natDegree := by rw [hVp, Polynomial.natDegree_X_sub_C]; omega
    obtain ⟨hprod, -⟩ := Poly.splitPow_spec V hV (p.natDegree + 1) p 0 hp
      (by rw [CompPoly.CPolynomial.natDegree_toPoly]; omega)
    set p' := (Poly.splitPow V (p.natDegree + 1) p 0).1
    rw [pow_zero, mul_one] at hprod
    have hp' : τ p' ≠ 0 := fun h0 => hp (by rw [hprod, h0, zero_mul])
    have hne : a ≠ b := fun h => hab (h ▸ List.mem_cons_self)
    have hroot : (τ p').eval a = 0 := by
      have := congrArg (Polynomial.eval a) hprod
      rw [ha, eval_mul, eval_pow, hVp, eval_sub, eval_X, eval_C] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp (pow_eq_zero_iff'.mp h).1) hne
    have hdef : Poly.deflateRoots p (b :: rest) = Poly.deflateRoots p' rest := rfl
    rw [hdef]
    exact ih p' hp' a hroot (fun h => hab (List.mem_cons_of_mem _ h))

/-- **The producer's root list is complete** (`r₀(0) ≠ 0`). -/
theorem mem_allRoots (r₀ : Poly ℚ) (h0 : (τ r₀).eval 0 ≠ 0) (a : ℚ) (ha : (τ r₀).eval a = 0) :
    a ∈ Poly.fastRationalRoots r₀ ++
      (if (Poly.deflateRoots r₀ (Poly.fastRationalRoots r₀)).natDegree = 0 ∨
          (Poly.noRootPrime (Poly.deflateRoots r₀ (Poly.fastRationalRoots r₀))).isSome then []
        else Poly.rationalRoots (Poly.deflateRoots r₀ (Poly.fastRationalRoots r₀))) := by
  have hr0 : τ r₀ ≠ 0 := fun h => h0 (by rw [h, eval_zero])
  by_cases hf : a ∈ Poly.fastRationalRoots r₀
  · exact List.mem_append_left _ hf
  apply List.mem_append_right
  set p₁ := Poly.deflateRoots r₀ (Poly.fastRationalRoots r₀)
  have hp₁ : (τ p₁).eval a = 0 := deflate_root _ r₀ hr0 a ha hf
  obtain ⟨hdvd, hne, -⟩ := deflateRoots_spec (Poly.fastRationalRoots r₀) r₀ hr0
  split_ifs with hc
  · exfalso
    rcases hc with hc | hc
    · rw [CompPoly.CPolynomial.natDegree_toPoly] at hc
      rw [eq_C_of_natDegree_eq_zero hc, eval_C] at hp₁
      rw [eq_C_of_natDegree_eq_zero hc, hp₁, C_0] at hne
      exact hne rfl
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hc
      exact Poly.noRootPrime_spec hq a hp₁
  · refine Poly.mem_rationalRoots_of_eval_eq_zero ?_ hp₁
    intro h1
    obtain ⟨c, hc'⟩ := hdvd
    exact h0 (by rw [hc', eval_mul, h1, zero_mul])

end Roots

section Gen3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]
  [ToRat K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "Δ" η => monomialDerivation (algebraMap K[X] (RatFunc K) η)

omit [CharZero K] [Differential K] [FastResultant K] [ToRat K] in
lemma fold_none (p : K[X]) (G : ℚ → Poly K) (E : ℚ → ℕ) (hp : Irreducible p) :
    ∀ (l : List ℚ) (acc : Poly K) (e₀ : ℕ) (w₀ : K[X]), τ acc = p ^ e₀ * w₀ → ¬ p ∣ w₀ →
      (∀ k ∈ l, ¬ p ∣ τ (G k)) →
      ∃ w, τ (l.foldl (fun acc k => acc * G k ^ E k) acc) = p ^ e₀ * w ∧ ¬ p ∣ w := by
  intro l
  induction l with
  | nil => intro acc e₀ w₀ h hw _; exact ⟨w₀, h, hw⟩
  | cons x l ih =>
    intro acc e₀ w₀ h hw hl
    refine ih (acc * G x ^ E x) e₀ (w₀ * τ (G x) ^ E x) ?_ ?_ (fun k hk => hl k (by simp [hk]))
    · rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow, h]; ring
    · intro hd
      rcases hp.prime.dvd_or_dvd hd with h1 | h1
      · exact hw h1
      · exact hl x (by simp) (hp.prime.dvd_of_dvd_pow h1)

omit [CharZero K] [Differential K] [FastResultant K] [ToRat K] in
lemma fold_one (p : K[X]) (G : ℚ → Poly K) (E : ℚ → ℕ) (hp : Irreducible p) (k₀ : ℚ)
    (hsq : ∀ u, τ (G k₀) = p * u → ¬ p ∣ u) (hk₀ : p ∣ τ (G k₀)) :
    ∀ (l : List ℚ), l.Nodup → k₀ ∈ l → (∀ k ∈ l, p ∣ τ (G k) → k = k₀) →
      ∀ (acc : Poly K) (e₀ : ℕ) (w₀ : K[X]), τ acc = p ^ e₀ * w₀ → ¬ p ∣ w₀ →
      ∃ w, τ (l.foldl (fun acc k => acc * G k ^ E k) acc) = p ^ (e₀ + E k₀) * w ∧ ¬ p ∣ w := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd h (List.not_mem_nil)
  | cons x l ih =>
    intro hnd hmem huniq acc e₀ w₀ h hw
    rw [List.nodup_cons] at hnd
    by_cases hx : x = k₀
    · subst hx
      obtain ⟨u, hu⟩ := hk₀
      have hpu := hsq u hu
      refine fold_none p G E hp l (acc * G x ^ E x) (e₀ + E x) (w₀ * u ^ E x) ?_ ?_ ?_
      · rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow, h, hu]; ring
      · intro hd
        rcases hp.prime.dvd_or_dvd hd with h1 | h1
        · exact hw h1
        · exact hpu (hp.prime.dvd_of_dvd_pow h1)
      · intro k hk hpk
        have := huniq k (by simp [hk]) hpk
        exact hnd.1 (this ▸ hk)
    · have hpx : ¬ p ∣ τ (G x) := fun h1 => hx (huniq x (by simp) h1)
      have hmem' : k₀ ∈ l := by
        rcases List.mem_cons.mp hmem with h1 | h1
        · exact absurd h1.symm hx
        · exact h1
      refine ih hnd.2 hmem' (fun k hk => huniq k (by simp [hk])) (acc * G x ^ E x) e₀
        (w₀ * τ (G x) ^ E x) ?_ ?_
      · rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow, h]; ring
      · intro hd
        rcases hp.prime.dvd_or_dvd hd with h1 | h1
        · exact hw h1
        · exact hpx (hp.prime.dvd_of_dvd_pow h1)

omit [CharZero K] [Differential K] [FastResultant K] [ToRat K] in
lemma tp_gcdU (a b : Poly K) :
    τ (CompPoly.CPolynomial.gcdU a b) = normalize (EuclideanDomain.gcd (τ a) (τ b)) := by
  rw [CompPoly.CPolynomial.gcdU_eq, CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]

omit [FastResultant K] [ToRat K] in
lemma toRF_sub_ofP (f : Frac K) (tp q : Poly K) :
    Frac.toRF (f - ofP (Poly.polyDM tp q) / ofP q) =
      Frac.toRF f - (Δ (τ tp)) (ι (τ q)) / ι (τ q) := by
  rw [Frac.toRF_sub, Frac.toRF_div, toRF_ofP, toRF_ofP, Poly.toPoly_polyDM,
    monomialDerivation_algebraMap_eq_implicitDeriv]

omit [CharZero K] [FastResultant K] [ToRat K] in
lemma frac_sub_one (f : Frac K) (tp : Poly K) : f - ofP (Poly.polyDM tp 1) / ofP 1 = f := by
  apply Frac.toRF_injective
  rw [Frac.toRF_sub, Frac.toRF_div, toRF_ofP, toRF_ofP, polyDM_one,
    CompPoly.CPolynomial.toPoly_zero, map_zero, zero_div, sub_zero]

/-- The producer's list of positive integer candidates. -/
def nsOf (r₀ : Poly ℚ) : List ℚ :=
  ((Poly.fastRationalRoots r₀ ++
      (if (Poly.deflateRoots r₀ (Poly.fastRationalRoots r₀)).natDegree = 0 ∨
          (Poly.noRootPrime (Poly.deflateRoots r₀ (Poly.fastRationalRoots r₀))).isSome then []
        else Poly.rationalRoots (Poly.deflateRoots r₀ (Poly.fastRationalRoots r₀)))).dedup).filter
    fun (n : ℚ) => decide (0 < n ∧ n.den = 1)

/-- The producer's `q`. -/
def qOf (tp : Poly K) (e : WeakNormEvX K) (ns : List ℚ) : Poly K :=
  ns.foldl (fun (acc : Poly K) (n : ℚ) => acc * CompPoly.CPolynomial.gcdU
    (e.a - CompPoly.CPolynomial.C (n : K) * Poly.polyDM tp e.g2.qa) e.g2.qa ^ n.num.toNat) 1

omit [CharZero K] in
theorem weakNormWitG_eq (tp : Poly K) (split : Poly K → SplitEvX K) (f : Frac K) :
    weakNormWitG tp split f =
      if (nsOf (weakNormEvForG tp split f).r₀).isEmpty then (1, weakNormEvForG tp split f) else
      (qOf tp (weakNormEvForG tp split f) (nsOf (weakNormEvForG tp split f).r₀),
        weakNormEvForG tp split (f - ofP (Poly.polyDM tp (qOf tp (weakNormEvForG tp split f)
          (nsOf (weakNormEvForG tp split f).r₀))) / ofP (qOf tp (weakNormEvForG tp split f)
          (nsOf (weakNormEvForG tp split f).r₀)))) := rfl

/-- The producer's `q` over `K₀` (`qOf` for `WeakNormEvXG`). -/
def qOfK {K₀ : Type} [Field K₀] (tp : Poly K) (e : Risch.S2b.WeakNormEvXG K₀ K) (ns : List ℚ) :
    Poly K :=
  ns.foldl (fun (acc : Poly K) (n : ℚ) => acc * CompPoly.CPolynomial.gcdU
    (e.a - CompPoly.CPolynomial.C (n : K) * Poly.polyDM tp e.g2.qa) e.g2.qa ^ n.num.toNat) 1

omit [CharZero K] [ToRat K] in
theorem weakNormWitGK_eq {K₀ : Type} [Field K₀] [DecidableEq K₀] (ops : Risch.S2b.ExpOps K₀ K)
    (tp : Poly K) (split : Poly K → SplitEvX K) (f : Frac K) :
    Risch.S2b.weakNormWitGK ops tp split f =
      let e := Risch.S2b.weakNormEvForGK ops tp split f
      let q := qOfK tp e (ops.posIntRoots e.r₀)
      if (ops.posIntRoots e.r₀).isEmpty then (1, e) else
      (q, Risch.S2b.weakNormEvForGK ops tp split (f - ofP (Poly.polyDM tp q) / ofP q)) := rfl

theorem mem_nsOf {r₀ : Poly ℚ} (h0 : (τ r₀).eval 0 ≠ 0) (N : ℕ) (hN : 0 < N)
    (h : (τ r₀).eval (N : ℚ) = 0) : (N : ℚ) ∈ nsOf r₀ := by
  unfold nsOf
  rw [List.mem_filter, List.mem_dedup]
  refine ⟨mem_allRoots r₀ h0 _ h, ?_⟩
  simp only [decide_eq_true_eq, Rat.den_natCast, and_true]
  exact_mod_cast hN

end Gen3

end Risch.Exp.WN

/-! ### The `ℚ` pins of the weak normalizer over `K₀` (moved from `Risch/S2b/WeakNormK.lean`, text
unchanged, so that `ℚ`'s statements below are instances of the generic ones) -/

namespace Risch.S2b

open Risch Risch.Run Risch.Exp

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **(proved, `rfl`; v3.10 item 6's pin)** at `ℚ` with today's readers, the re-typed producer is
today's, field for field. -/
theorem weakNormEvForGK_ofQ [ToRat K] [FastResultant K] (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) :
    weakNormEvForGK (ExpOps.ofQ K) tp split f =
      let e := weakNormEvForG tp split f
      ⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ :=
  rfl

/-- **(proved, `rfl`; v3.10 item 6's pin, with the B-D10 amendment)** at `ℚ` with today's readers,
the re-typed weak normalization is today's: the same `q`, the same witness field for field. -/
theorem weakNormWitGK_ofQ [ToRat K] [FastResultant K] (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) :
    weakNormWitGK (ExpOps.ofQ K) tp split f =
      let w := weakNormWitG tp split f
      (w.1, ⟨w.2.sp, w.2.g1, w.2.g2, w.2.c, w.2.a, w.2.b, w.2.rs, w.2.r₀, w.2.A, w.2.B⟩) := by
  rw [Risch.Exp.WN.weakNormWitG_eq]
  unfold weakNormWitGK
  simp only [weakNormEvForGK_ofQ]
  change (if (Risch.Exp.WN.nsOf (weakNormEvForG tp split f).r₀).isEmpty = true then _ else _) = _
  by_cases hc : (Risch.Exp.WN.nsOf (weakNormEvForG tp split f).r₀).isEmpty = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte, Bool.false_eq_true]
    rfl

end Risch.S2b

namespace Risch.Exp.WN

open Polynomial Risch Risch.Rde Risch.Run
open scoped Differential

/-! ### The weak normalizer's completeness over `K₀` (E2-c): the readers' hypotheses -/

section Lawful

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]
  [ToRat K]
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

local notation "τ" => CompPoly.CPolynomial.toPoly

open Risch.S2b (ExpOps WeakNormEvXG weakNormEvForGK weakNormWitGK)

omit [CharZero K] [FastResultant K] [ToRat K] in
/-- **The hypotheses on `ops` the weak normalizer's completeness uses** (E2-c; a helper, not a signed
statement), along `ρ : K₀ →+* K`: `liftP` is `ρ`'s map; `readMonic` is sound and reads every monic
polynomial with constant coefficients (with `Const(K) = ρ(K₀)`, a lawful `ToConst` gives it:
`opsLawful_span`); `posInt` decides "nonzero, no positive integer root"; `posIntRoots` is complete
(`PosIntRootsLawful.complete`) and has no duplicates (each exponent is used once). -/
structure OpsLawful (ops : ExpOps K₀ K) (ρ : K₀ →+* K) : Prop where
  lift : ops.liftP = CompPoly.CPolynomial.mapRingHom ρ
  read : ∀ (R : Poly K) (r : Poly K₀), ops.readMonic R = some r →
    ops.liftP r = CompPoly.CPolynomial.C R.leadingCoeff⁻¹ * R
  readConst : ∀ R : Poly K, R.leadingCoeff = 1 → (∀ i, (R.coeff i)′ = 0) →
    (ops.readMonic R).isSome = true
  posInt : ∀ g : Poly K₀, ops.posInt g = true ↔
    τ g ≠ 0 ∧ ∀ n : ℕ, 0 < n → (τ g).eval (n : K₀) ≠ 0
  complete : ∀ g : Poly K₀, (τ g).eval 0 ≠ 0 →
    ∀ n : ℕ, 0 < n → (τ g).eval (n : K₀) = 0 → (n : ℚ) ∈ ops.posIntRoots g
  nodup : ∀ g : Poly K₀, (ops.posIntRoots g).Nodup

/-- **Today's readers are lawful** along `Rat.castHom K` (`hsome`, `hsound`: the rational reader
reads every constant, soundly). -/
theorem opsLawful_ofQ (hsome : ∀ x : K, x′ = 0 → ∃ q : ℚ, ToRat.toRat? x = some q)
    (hsound : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K)) :
    OpsLawful (ExpOps.ofQ K) (Rat.castHom K) where
  lift := rfl
  read R r h := readMonic_spec hsound R r h
  readConst R hR hc := by
    obtain ⟨r, hr, -⟩ := readMonic_of_const hsome hsound R hR hc
    change (readMonic R).isSome = true
    rw [hr]; rfl
  posInt g := (noPosIntRootX_iff g).trans (Risch.Rde.noPosIntRootQ_iff _)
  complete g h0 n hn hr := mem_nsOf (r₀ := g) h0 n hn hr
  nodup g := (List.nodup_dedup _).filter _

variable (tp : Poly K) (split : Poly K → SplitEvX K)

/-- **Every structural part of the check holds for the producer's witness over `K₀`** (any `f`), so
the check reduces to `ops.posInt r₀` (`good_and_check`, generalized in place). -/
theorem goodK_and_check (ρ : K₀ →+* K) (ops : ExpOps K₀ K) (hl : OpsLawful ops ρ)
    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true) (f : Frac K) :
    GoodK ρ tp f (weakNormEvForGK ops tp split f) ∧
      ((weakNormEvForGK ops tp split f).check ops tp f = true ↔
        ops.posInt (weakNormEvForGK ops tp split f).r₀ = true) := by
  have hC := goodC_of tp split ops hsplit f
  set e := weakNormEvForGK ops tp split f with he
  have hr₀ : e.r₀ = (ops.readMonic (gcdWit e.rs.qa (dz e.rs.qa)).g).getD 1 := rfl
  have hA : e.A = (gcdWit e.rs.qa (dz e.rs.qa)).s := rfl
  have hB : e.B = (gcdWit e.rs.qa (dz e.rs.qa)).t := rfl
  have hrs : e.rs = gcdWit (resG tp e) (CompPoly.CPolynomial.derivative (resG tp e)) := rfl
  set gk := gcdWit e.rs.qa (dz e.rs.qa) with hgk
  have hr0 : τ (resG tp e) ≠ 0 := hC.res_ne
  obtain ⟨R1, -, -⟩ := hC.rsc
  have hrsg0 : τ e.rs.g ≠ 0 := fun h0 => hr0 (by rw [R1, h0, zero_mul])
  have hsq : Squarefree (τ e.rs.qa) := by
    have hGa := (gcdWit_check (resG tp e) (CompPoly.CPolynomial.derivative (resG tp e))).2
    rw [CompPoly.CPolynomial.derivative_toPoly, ← hrs] at hGa
    have := squarefree_div_gcd_derivative (τ (resG tp e)) hr0 hGa
    rwa [R1, mul_div_cancel_left₀ _ hrsg0] at this
  have hqa0 : e.rs.qa ≠ 0 := fun h0 => hsq.ne_zero (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  obtain ⟨K1, K2, K3⟩ := gcdWit_tp e.rs.qa (dz e.rs.qa)
  rw [tp_dz] at K2 K3
  have hgkm : gk.g.leadingCoeff = 1 := gcdWit_monic _ _ (Or.inl hqa0)
  have hgkm' : (τ gk.g).Monic := by
    rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hgkm
  have hconst := mapCoeffs_eq_zero_of_gcd hsq hgkm' ⟨_, K1⟩ ⟨_, K2⟩
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (hl.readConst gk.g hgkm fun i => by
    rw [CompPoly.CPolynomial.coeff_toPoly, ← Differential.coeff_mapCoeffs, hconst, coeff_zero])
  have hlr : ops.liftP r' = gk.g := by
    rw [hl.read _ _ hr', hgkm, inv_one]
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, map_one, one_mul]
  have hr₀E : e.r₀ = r' := by rw [hr₀, hr']; rfl
  have hτ : ∀ x : Poly K₀, τ (ops.liftP x) = (τ x).map ρ := fun x => by
    rw [hl.lift, CompPoly.CPolynomial.toPoly_mapRingHom]
  have hlE : (τ e.r₀).map ρ = τ gk.g := by rw [← hτ, hr₀E, hlr]
  have hr₀ne : τ e.r₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hlE
    exact hgkm'.ne_zero hlE.symm
  refine ⟨⟨hC, by rw [hlE, hA, hB, K3], by rw [hlE]; exact ⟨_, K1⟩, hr₀ne⟩, ?_⟩
  have hspc := hsplit _ f.1.den_ne_zero
  have hg1c := (gcdWit_check e.sp.dn (Poly.polyDM tp e.sp.dn)).1
  have hg2c := (gcdWit_check e.g1.qa e.g1.g).1
  have hrsc := (gcdWit_check (resG tp e) (CompPoly.CPolynomial.derivative (resG tp e))).1
  rw [← hrs] at hrsc
  have hgkc := (gcdWit_check e.rs.qa (dz e.rs.qa)).1
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hgkc
  have hdenX : f.1.den = e.g2.qa * e.c := CompPoly.CPolynomial.toPoly_injective (by
    rw [CompPoly.CPolynomial.toPoly_mul]; exact hC.den)
  have hnumX : f.1.num = e.a * e.c + e.b * e.g2.qa := CompPoly.CPolynomial.toPoly_injective (by
    rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul]; exact hC.num)
  have hr0X : ops.liftP e.r₀ = e.A * e.rs.qa + e.B * dz e.rs.qa := by
    rw [hr₀E, hlr, hA, hB]; exact hgkc.2.symm
  unfold Risch.S2b.WeakNormEvXG.check
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact h.2
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨hspc, hg1c⟩, hg2c⟩, hdenX⟩, hnumX⟩, hrsc⟩, hr0X⟩, h⟩

/-- **(`ℚ`, an instance of `goodK_and_check`)** every structural part of the check holds for the
producer's witness (any `f`), so the check reduces to `noPosIntRootX r₀`. Needs only: the splitting
producer passes its check, and the rational reader reads every constant (soundly). -/
theorem good_and_check (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true)
    (hsome : ∀ x : K, x′ = 0 → ∃ q : ℚ, ToRat.toRat? x = some q)
    (hsound : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K)) (f : Frac K) :
    Good tp f (weakNormEvForG tp split f) ∧
      ((weakNormEvForG tp split f).check tp f = true ↔
        noPosIntRootX (weakNormEvForG tp split f).r₀ = true) := by
  obtain ⟨hG, hc⟩ := goodK_and_check tp split (Rat.castHom K) (ExpOps.ofQ K)
    (opsLawful_ofQ hsome hsound) hsplit f
  exact ⟨Good.ofK hG, hc⟩

end Lawful

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]
  [ToRat K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "Δ" η => monomialDerivation (algebraMap K[X] (RatFunc K) η)

omit [CharZero K] [Differential K] [FastResultant K] [ToRat K] in
lemma fold_ne_zero (G : ℚ → Poly K) (E : ℚ → ℕ) (hG : ∀ k, τ (G k) ≠ 0) :
    ∀ (l : List ℚ) (acc : Poly K), τ acc ≠ 0 →
      τ (l.foldl (fun acc k => acc * G k ^ E k) acc) ≠ 0 := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih =>
    intro acc h
    refine ih _ ?_
    rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow]
    exact mul_ne_zero h (pow_ne_zero _ (hG x))

variable (tp : Poly K) (split : Poly K → SplitEvX K)

open Risch.S2b (weakNormEvForGK) in
/-- **Weak normalization is total over `K₀`** (Bronstein Thm 6.1.1, p.182; `weakNorm_total_gen`
generalized in place), for any `Dt = tp`, any splitting producer whose output passes its check, and
readers `ops` lawful along `ρ` (`OpsLawful`): the producer's witness for `f − Dq/q` passes
`WeakNormEvXG.check ops`. -/
theorem weakNorm_total_genK {K₀ : Type} [Field K₀] [DecidableEq K₀] (ρ : K₀ →+* K)
    (ops : Risch.S2b.ExpOps K₀ K) (hl : OpsLawful ops ρ)
    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true) (f : Frac K) :
    (Risch.S2b.weakNormWitGK ops tp split f).2.check ops tp
      (f - ofP (Poly.polyDM tp (Risch.S2b.weakNormWitGK ops tp split f).1) /
        ofP (Risch.S2b.weakNormWitGK ops tp split f).1) = true := by
  obtain ⟨hG, hc⟩ := goodK_and_check tp split ρ ops hl hsplit f
  rw [weakNormWitGK_eq]
  simp only
  set e := weakNormEvForGK ops tp split f with he
  clear_value e
  have hcomp : ∀ N : ℕ, 0 < N → (τ e.r₀).eval (N : K₀) = 0 → (N : ℚ) ∈ ops.posIntRoots e.r₀ :=
    fun N hN h => hl.complete _ hG.eval_zero N hN h
  split_ifs with hns
  · show e.check ops tp (f - ofP (Poly.polyDM tp 1) / ofP 1) = true
    rw [frac_sub_one]
    refine hc.mpr ((hl.posInt _).mpr ⟨hG.r0ne, fun N hN h0 => ?_⟩)
    have := hcomp N hN h0
    rw [List.isEmpty_iff] at hns
    rw [hns] at this
    exact List.not_mem_nil this
  · set q := qOfK tp e (ops.posIntRoots e.r₀) with hq
    set f' := f - ofP (Poly.polyDM tp q) / ofP q with hf'
    show (weakNormEvForGK ops tp split f').check ops tp f' = true
    obtain ⟨hG', hc'⟩ := goodK_and_check tp split ρ ops hl hsplit f'
    refine hc'.mpr ((hl.posInt _).mpr ⟨hG'.r0ne, fun N hN0 h0 => ?_⟩)
    obtain ⟨p, hp, hpn, hv'⟩ := hG'.residue N h0
    have hp0 : p ≠ 0 := hp.ne_zero
    -- the gcd factors
    set G : ℚ → Poly K := fun n => CompPoly.CPolynomial.gcdU
      (e.a - CompPoly.CPolynomial.C (n : K) * Poly.polyDM tp e.g2.qa) e.g2.qa with hGdef
    have hGd : ∀ n, τ (G n) ∣ τ e.g2.qa := fun n => by
      rw [hGdef]; simp only; rw [tp_gcdU, normalize_dvd_iff]
      exact EuclideanDomain.gcd_dvd_right _ _
    have hx : ∀ n : ℚ, τ (e.a - CompPoly.CPolynomial.C (n : K) * Poly.polyDM tp e.g2.qa) =
        τ e.a - C (n : K) * (𝒟 (τ tp)) (τ e.g2.qa) := fun n => by
      rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul,
        CompPoly.CPolynomial.C_toPoly, Poly.toPoly_polyDM]
    have hGa : ∀ n : ℚ, τ (G n) ∣ τ e.a - C (n : K) * (𝒟 (τ tp)) (τ e.g2.qa) := fun n => by
      rw [hGdef]; simp only; rw [tp_gcdU, normalize_dvd_iff, hx]
      exact EuclideanDomain.gcd_dvd_left _ _
    have hG0 : ∀ n, τ (G n) ≠ 0 := fun n h0 => hG.d1ne (zero_dvd_iff.mp (h0 ▸ hGd n))
    have hq0 : τ q ≠ 0 :=
      fold_ne_zero G (fun n => n.num.toNat) hG0 _ 1 (by rw [CompPoly.CPolynomial.toPoly_one]; exact one_ne_zero)
    -- `q = pᴱ·w`
    obtain ⟨w, hqw, hpw⟩ :=
      (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hq0).exists_eq_pow_mul_and_not_dvd
    set E := multiplicity p (τ q) with hE
    have hw0 : w ≠ 0 := fun h0 => hq0 (by rw [hqw, h0, mul_zero])
    have hlog : (Δ (τ tp)) (ι (τ q)) / ι (τ q) =
        (Δ (τ tp)) (ι w) / ι w + (E : RatFunc K) * ((Δ (τ tp)) (ι p) / ι p) := by
      rw [hqw, map_mul, map_pow, mul_comm]
      exact monomialDerivation_mul_pow_div _ _ _ (RatFunc.algebraMap_ne_zero hw0)
        (RatFunc.algebraMap_ne_zero hp0) E
    have hvw := valuation_logDeriv_le_one_of_not_dvd (τ tp) hp hpw
    have hv : valuationAt hp (Frac.toRF f - algebraMap K (RatFunc K) ((N + E : ℕ) : K) *
        ((Δ (τ tp)) (ι p) / ι p)) ≤ 1 := by
      have : Frac.toRF f - algebraMap K (RatFunc K) ((N + E : ℕ) : K) * ((Δ (τ tp)) (ι p) / ι p) =
          (Frac.toRF f' - algebraMap K (RatFunc K) (N : K) * ((Δ (τ tp)) (ι p) / ι p)) +
            (Δ (τ tp)) (ι w) / ι w := by
        rw [hf', toRF_sub_ofP, hlog, map_natCast, map_natCast]
        push_cast
        ring
      rw [this]
      exact (Valuation.map_add _ _ _).trans (max_le hv' hvw)
    obtain ⟨hpd, hpa⟩ := hG.of_residue hp hpn (N + E) (by omega) hv
    have hmem := hcomp (N + E) (by omega) (hG.root (N + E) hp hpd hpa)
    obtain ⟨-, ⟨w₁, hw₁, hpw₁⟩, -⟩ := hG.pd1 p hp hpd
    have hpDd : ¬ p ∣ (𝒟 (τ tp)) (τ e.g2.qa) := by
      rw [hw₁]
      exact not_dvd_implicitDeriv_of_simple hp ((hp.coprime_iff_not_dvd).mpr hpn) hpw₁
    set k₀ : ℚ := ((N + E : ℕ) : ℚ) with hk₀
    have hk₀K : ((k₀ : ℚ) : K) = ((N + E : ℕ) : K) := by rw [hk₀, Rat.cast_natCast]
    have hpk₀ : p ∣ τ (G k₀) := by
      rw [hGdef]; simp only; rw [tp_gcdU, dvd_normalize_iff, hx, hk₀K]
      exact EuclideanDomain.dvd_gcd hpa hpd
    have hsq : ∀ u, τ (G k₀) = p * u → ¬ p ∣ u := by
      intro u hu hpu
      obtain ⟨x, hx⟩ := hGd k₀
      apply hpw₁
      have : p * w₁ = p * (u * x) := by rw [← hw₁, hx, hu]; ring
      rw [mul_left_cancel₀ hp0 this]
      exact dvd_mul_of_dvd_left hpu _
    have huniq : ∀ k ∈ ops.posIntRoots e.r₀, p ∣ τ (G k) → k = k₀ := by
      intro k _ hpk
      have h1 := hpk.trans (hGa k)
      have h2 : p ∣ C ((k₀ : K) - (k : K)) * (𝒟 (τ tp)) (τ e.g2.qa) := by
        have := dvd_sub h1 hpa
        rw [← hk₀K] at this
        have e' : τ e.a - C (k : K) * (𝒟 (τ tp)) (τ e.g2.qa) -
            (τ e.a - C (k₀ : K) * (𝒟 (τ tp)) (τ e.g2.qa)) =
            C ((k₀ : K) - (k : K)) * (𝒟 (τ tp)) (τ e.g2.qa) := by
          rw [C_sub]; ring
        rwa [e'] at this
      rcases hp.prime.dvd_or_dvd h2 with h3 | h3
      · by_contra hne
        have hne' : (k₀ : K) - (k : K) ≠ 0 := sub_ne_zero.mpr fun h =>
          hne (Rat.cast_injective h).symm
        exact hp.not_isUnit (isUnit_of_dvd_unit h3 (isUnit_C.mpr (IsUnit.mk0 _ hne')))
      · exact absurd h3 hpDd
    have hnd : (ops.posIntRoots e.r₀).Nodup := hl.nodup _
    obtain ⟨w', hqw', hpw'⟩ := fold_one p G (fun n => n.num.toNat) hp k₀ hsq hpk₀ (ops.posIntRoots e.r₀)
      hnd hmem huniq 1 0 1 (by rw [CompPoly.CPolynomial.toPoly_one, pow_zero, one_mul])
      (fun h => hp.not_isUnit (isUnit_of_dvd_one h))
    have hfold : τ q = τ (List.foldl (fun acc k => acc * G k ^ k.num.toNat) 1
        (ops.posIntRoots e.r₀)) := rfl
    have hexp : 0 + k₀.num.toNat = N + E := by rw [hk₀, zero_add, Rat.num_natCast, Int.toNat_natCast]
    have hqw'' : τ q = p ^ (N + E) * w' := by rw [hfold, hqw', hexp]
    have := pow_mul_exponent_unique hp (hqw.symm.trans hqw'') hpw hpw'
    omega


/-- **Weak normalization is total** (Bronstein Thm 6.1.1, p.182), for any `Dt = tp` and any
splitting producer whose output passes its check, with a sound rational reader that reads every
constant: the producer's witness for `f − Dq/q` passes `WeakNormEvX.check` (an instance of
`weakNorm_total_genK`, through the pin `weakNormWitGK_ofQ`). -/
theorem weakNorm_total_gen (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true)
    (hsome : ∀ x : K, x′ = 0 → ∃ q : ℚ, ToRat.toRat? x = some q)
    (hsound : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K)) (f : Frac K) :
    (weakNormWitG tp split f).2.check tp
      (f - ofP (Poly.polyDM tp (weakNormWitG tp split f).1) / ofP (weakNormWitG tp split f).1) =
        true := by
  have h := weakNorm_total_genK tp split (Rat.castHom K) (Risch.S2b.ExpOps.ofQ K)
    (opsLawful_ofQ hsome hsound) hsplit f
  rw [Risch.S2b.weakNormWitGK_ofQ] at h
  simp only at h
  rwa [Risch.S2b.WeakNormEvXG.check_ofQ] at h

end Main

section SplitExp

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

lemma implicitDeriv_X_pow (η₀ : K) (k : ℕ) :
    (𝒟 (C η₀ * X)) (X ^ k : K[X]) = X ^ k * C ((k : K) * η₀) := by
  rcases k with _ | j
  · simp
  · rw [Derivation.leibniz_pow, Differential.implicitDeriv_X, nsmul_eq_mul, smul_eq_mul,
      Nat.add_sub_cancel, C_mul]
    push_cast
    rw [C_add, C_1, map_natCast]
    ring

/-- **The exp-level splitting producer passes its check** when `η₀` is not the logarithmic
derivative of a radical (Thm 5.1.2: the only special irreducible is `t`). -/
theorem splitWitExp_check (η₀ : K) (hη : ¬ IsLogDerivRadical η₀) (d : Poly K) (hd : d ≠ 0) :
    (splitWitExp η₀ d).check (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) d = true := by
  set η : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X with hη'
  have hηP : τ η = C η₀ * X := by
    rw [hη', CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
      CompPoly.CPolynomial.X_toPoly]
  set k := ordX d with hk
  have hkP : k = (τ d).natTrailingDegree := ordX_eq d
  set ds : Poly K := CompPoly.CPolynomial.X ^ k with hds
  have hdsP : τ ds = X ^ k := by
    rw [hds, CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
  have hd' : τ d ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff d).not.mpr hd
  have hXd : τ ds ∣ τ d := by
    rw [hdsP, X_pow_dvd_iff]
    intro i hi
    exact coeff_eq_zero_of_lt_natTrailingDegree (by rw [← hkP]; exact hi)
  set dn := CompPoly.CPolynomial.divR d ds with hdn
  have hddn : d = ds * dn := eq_mul_divR_of_dvd hXd
  have hdnP : τ d = X ^ k * τ dn := by rw [← hdsP, ← CompPoly.CPolynomial.toPoly_mul, ← hddn]
  have hdn0 : τ dn ≠ 0 := fun h0 => hd' (by rw [hdnP, h0, mul_zero])
  have hXdn : ¬ X ∣ τ dn := by
    rintro ⟨y, hy⟩
    have h1 : X ^ (k + 1) ∣ τ d := ⟨y, by rw [hdnP, hy, pow_succ]; ring⟩
    rw [X_pow_dvd_iff] at h1
    have h2 := h1 k (Nat.lt_succ_self k)
    rw [hkP] at h2
    exact (trailingCoeff_nonzero_iff_nonzero.mpr hd') h2
  have hdn0' : dn ≠ 0 := fun h0 => hdn0 (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  -- the squarefree part of `dn`
  set g := CompPoly.CPolynomial.gcdU dn (CompPoly.CPolynomial.derivative dn) with hg
  set s := CompPoly.CPolynomial.divR dn g with hs
  have hga : Associated (τ g) (EuclideanDomain.gcd (τ dn) (derivative (τ dn))) := by
    rw [hg, CompPoly.CPolynomial.gcdU_eq, CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd,
      CompPoly.CPolynomial.derivative_toPoly]
    exact normalize_associated _
  have hsP : τ s = τ dn / τ g := toPoly_divR _ _
  have hsq : Squarefree (τ s) := hsP ▸ squarefree_div_gcd_derivative _ hdn0 hga
  have hs0 : s ≠ 0 := fun h => hsq.ne_zero (by rw [h, CompPoly.CPolynomial.toPoly_zero])
  have hg0 : τ g ≠ 0 := fun h => hdn0 (by
    exact (EuclideanDomain.gcd_eq_zero_iff.mp
      ((associated_zero_iff_eq_zero _).mp (h ▸ hga).symm)).1)
  have hsd : τ s ∣ τ dn := by
    rw [hsP]
    exact ⟨τ g, by
      rw [mul_comm, EuclideanDomain.mul_div_cancel' hg0
        (hga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))]⟩
  have hdN : τ dn ∣ τ s ^ dn.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly]
    exact dvd_pow_natDegree_of_forall_dvd hdn0 hsq.ne_zero fun π hπ hπd =>
      hsP ▸ dvd_div_gcd_derivative _ hdn0 hga hπ hπd
  -- `s` is normal
  have hco : IsCoprime (τ s) (τ (Poly.polyDM η s)) := by
    rw [Poly.toPoly_polyDM, hηP]
    refine isCoprime_of_irreducible_dvd (fun h => hsq.ne_zero h.1) fun π hπ hπs hπD => ?_
    obtain ⟨r, hr⟩ := hπs
    have hπr : ¬ π ∣ r := fun ⟨r', hr'⟩ =>
      hπ.not_isUnit (hsq π ⟨r', by rw [hr, hr']; ring⟩)
    rw [hr, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hπD
    have h1 : π ∣ r * (𝒟 (C η₀ * X)) π := (dvd_add_right (dvd_mul_right π _)).mp hπD
    have hsp : π ∣ (𝒟 (C η₀ * X)) π := (hπ.prime.dvd_or_dvd h1).resolve_left hπr
    have hX := OracleSpec.hN_exp_model η₀ hη π hπ hsp
    exact hXdn (hX.symm.dvd.trans (dvd_trans ⟨r, hr⟩ hsd))
  set G := gcdWit s (Poly.polyDM η s)
  obtain ⟨hGc, hGa⟩ := gcdWit_check s (Poly.polyDM η s)
  have hG1 : G.g = 1 := by
    have hu : IsUnit (τ G.g) := hGa.isUnit_iff.mpr
      (hco.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
    have hm : (τ G.g).Monic := by
      rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]
      exact gcdWit_monic s _ (Or.inl hs0)
    exact CompPoly.CPolynomial.toPoly_injective (by
      rw [hm.isUnit_iff.mp hu, CompPoly.CPolynomial.toPoly_one])
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hGc
  have hpow : τ s ^ dn.natDegree = τ (s ^ dn.natDegree) :=
    (CompPoly.CPolynomial.toPoly_pow _ _).symm
  have hDds : Poly.polyDM η ds = ds * CompPoly.CPolynomial.C ((k : K) * η₀) := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [Poly.toPoly_polyDM, hηP, hdsP, CompPoly.CPolynomial.toPoly_mul, hdsP,
      CompPoly.CPolynomial.C_toPoly]
    exact implicitDeriv_X_pow η₀ k
  have hds0 : ds ≠ 0 := fun h0 => by
    have := congrArg CompPoly.CPolynomial.toPoly h0
    rw [hdsP, CompPoly.CPolynomial.toPoly_zero] at this
    exact pow_ne_zero k X_ne_zero this
  show (SplitEvX.check η d ⟨ds, dn, s, CompPoly.CPolynomial.divR dn s, dn.natDegree,
    CompPoly.CPolynomial.divR (s ^ dn.natDegree) dn, G.s, G.t,
    CompPoly.CPolynomial.C ((k : K) * η₀)⟩) = true
  simp only [SplitEvX.check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true hddn, decide_eq_true (eq_mul_divR_of_dvd hsd)⟩,
    decide_eq_true (eq_mul_divR_of_dvd (hpow ▸ hdN))⟩, decide_eq_true ?_⟩,
    decide_eq_true hDds⟩, decide_eq_true hds0⟩
  rw [← hG1]; exact hGc.2

end SplitExp

/-! ## The three levels -/

section BaseLevel

local instance baseDQ : Differential ℚ := ⟨0⟩

/-- **Weak normalization totality at `ℚ(x)`** (verbatim from the base-level assembly). -/
def WeakNormTotalBase : Prop :=
  ∀ f : Lvl 0, (weakNormWitG (CompPoly.CPolynomial.C 1) (splitWit (CompPoly.CPolynomial.C 1))
    (ofL0 f)).2.check (CompPoly.CPolynomial.C 1)
    (ofL0 f - ofP (Poly.polyDM (CompPoly.CPolynomial.C 1) (weakNormWitG (CompPoly.CPolynomial.C 1)
      (splitWit (CompPoly.CPolynomial.C 1)) (ofL0 f)).1) / ofP (weakNormWitG (CompPoly.CPolynomial.C 1)
      (splitWit (CompPoly.CPolynomial.C 1)) (ofL0 f)).1) = true

theorem weakNorm_total_base : WeakNormTotalBase := by
  intro f
  have hnc : ModelNoNewConstants (Polynomial.C ((RingHom.id ℚ) (1 : ℚ))) :=
    modelNoNewConstants_of_primitive (1 : ℚ) (fun _ h => one_ne_zero (h.symm.trans rfl))
  exact weakNorm_total_gen (CompPoly.CPolynomial.C 1) (splitWit (CompPoly.CPolynomial.C 1))
    (fun d hd => splitWit_check (RingHom.id ℚ) (fun _ => rfl) 1 hnc d hd)
    (fun x _ => ⟨x, rfl⟩) (fun x q h => by simpa using (Option.some.inj h)) (ofL0 f)

end BaseLevel

/-- **Weak normalization totality at `ℚ(x)`**, with the derivation as in `rdeBase`. -/
theorem weakNorm_total_base' (f : Lvl 0) :
    letI : Differential ℚ := ⟨0⟩
    (weakNormWitG (CompPoly.CPolynomial.C 1) (splitWit (CompPoly.CPolynomial.C 1))
      (ofL0 f)).2.check (CompPoly.CPolynomial.C 1)
      (ofL0 f - ofP (Poly.polyDM (CompPoly.CPolynomial.C 1) (weakNormWitG
        (CompPoly.CPolynomial.C 1) (splitWit (CompPoly.CPolynomial.C 1)) (ofL0 f)).1) /
        ofP (weakNormWitG (CompPoly.CPolynomial.C 1) (splitWit (CompPoly.CPolynomial.C 1))
          (ofL0 f)).1) = true :=
  weakNorm_total_base f

/-- The rational reader at a regular level reads every constant (and soundly). -/
lemma lvl_hsome {n : ℕ} (T' : Tower n) (hreg : IsRegularTower T') :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ∀ x : Lvl n, x′ = 0 → ∃ q : ℚ, ToRat.toRat? x = some q := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro x hx
  obtain ⟨q, hq⟩ := hreg x hx
  exact ⟨q, by rw [hq]; exact lvlToRat_ratCast n q⟩

lemma lvl_hsound (n : ℕ) : ∀ (x : Lvl n) (q : ℚ), ToRat.toRat? x = some q → x = (q : Lvl n) :=
  fun x q h => lvlToRat_sound n x q h

/-- **Weak normalization totality at a log level** `Lvl n(t)`, `Dt = Du/u`, in the form `rdeLog`
consumes. -/
theorem weakNorm_total_log {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (_hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u)) (splitWit (CompPoly.CPolynomial.C (T'.D u / u)))
      (ofL f)).2.check (CompPoly.CPolynomial.C (T'.D u / u))
      (ofL f - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D u / u)) (weakNormWitG
        (CompPoly.CPolynomial.C (T'.D u / u)) (splitWit (CompPoly.CPolynomial.C (T'.D u / u)))
        (ofL f)).1) / ofP (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
        (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofL f)).1) = true := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hnc := OracleSpec.hnc_of_regular T' (.log u hu) hreg (CompPoly.CPolynomial.C (T'.D u / u))
    (fun f => rfl)
  rw [CompPoly.CPolynomial.C_toPoly] at hnc
  exact weakNorm_total_gen _ _
    (fun d hd => splitWit_check (RingHom.id (Lvl n)) (fun _ => rfl) (T'.D u / u) hnc d hd)
    (lvl_hsome T' (IsRegularTower.of_snoc hreg)) (lvl_hsound n) (ofL f)

/-- **Weak normalization totality at an exp level** `Lvl n(θ)`, `Dθ = D(b0)·θ`, in the form
`rdeExp` consumes. -/
theorem weakNorm_total_exp {n : ℕ} (T' : Tower n) (b0 : Lvl n) (_hT' : T'.IsLogBelowExp)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (weakNormWit (T'.D b0) (ofL f)).2.check
      (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
      (ofL f - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
        (weakNormWit (T'.D b0) (ofL f)).1) / ofP (weakNormWit (T'.D b0) (ofL f)).1) = true := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  exact weakNorm_total_gen _ _ (fun d hd => splitWitExp_check (T'.D b0) hη d hd)
    (lvl_hsome T' (IsRegularTower.of_snoc hreg)) (lvl_hsound n) (ofL f)

/-! ## Sanity: the statements are the drivers' tests (`rdeBase`, `rdeLog`, `rdeExp`), as written -/

example (f : Lvl 0) :
    letI : Differential ℚ := ⟨0⟩
    let tp : Poly ℚ := CompPoly.CPolynomial.C 1
    let split := splitWit tp
    let w := weakNormWitG tp split (ofL0 f)
    let q₀ := w.1
    let fb : Frac ℚ := ofL0 f - ofP (Poly.polyDM tp q₀) / ofP q₀
    w.2.check tp fb = true :=
  weakNorm_total_base' f

example {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0) (hT' : T'.IsLogTower)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    let η₀ := T'.D u / u
    let tp : Poly (Lvl n) := CompPoly.CPolynomial.C η₀
    let split := splitWit tp
    let w := weakNormWitG tp split (ofL f)
    let q₀ := w.1
    let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
    w.2.check tp fb = true :=
  weakNorm_total_log T' u hu hT' hreg f

example {n : ℕ} (T' : Tower n) (b0 : Lvl n) (hT' : T'.IsLogBelowExp)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    let η₀ := T'.D b0
    let tp : Poly (Lvl n) := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
    let w := weakNormWit η₀ (ofL f)
    let q₀ := w.1
    let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
    w.2.check tp fb = true :=
  weakNorm_total_exp T' b0 hT' hreg f

end Risch.Exp.WN




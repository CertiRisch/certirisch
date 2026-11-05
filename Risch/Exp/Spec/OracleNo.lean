import Risch.Exp.Spec.OracleAB
import Risch.Exp.Spec.OracleC
import Risch.Exp.Spec.OracleD

/-!
# P11a item (3): the oracles' answers are correct (ADR 0005 "P11a status 4")

By induction on the tower, from the one-level facts (`OracleAB`, `OracleC`, `OracleD`):
* `logDerivO_not`: P9b's `no` and internal failure are correct on log towers (no regularity is
  needed); `logDerivO_yes`: its `yes` is checked;
* `expLogDerivCore_no`: the element-form oracle's `no` is correct on regular P11a towers, at `ℚ(x)`
  (Lemma 7.3.1 with exact polynomial parts), at a log top (including the extended p.252 descent,
  `notes/paper-notes.md`), and at an exp top; `expLogDerivCore_yes`: its `yes` is checked;
* the signed-off statements `logDerivX_correct`, `expLogDerivCore_correct`, `expLogDerivCore_zero`.

Regularity enters only through `candG_correct`'s `hN` (the special irreducibles): none at `ℚ(x)`
(`hN_base`) or at a log level (`hN_log`, via `ModelNoNewConstants`), only `t` at an exp level
(`hN_exp_model`, Thm 5.1.2, with `not_radical_of_regular_exp`).
-/

open Risch Risch.Exp Risch.Run Polynomial
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.Exp.OracleSpec

/-! ## Group E: the assembly -/

section E

/-- `ofP r = D(z/z₁)/(z/z₁)` from `α = Dz/z` and `α − Dz₁/z₁ = ofP r`. -/
theorem rem_logDeriv {K : Type} [Field K] [DecidableEq K] [Differential K] (tp : Poly K)
    {α z z₁ : Frac K} {r : Poly K} (hz : z ≠ 0) (hz₁ : z₁ ≠ 0)
    (hα : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; α = z′ / z)
    (hr : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; α - z₁′ / z₁ = ofP r) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ofP r = (z / z₁)′ / (z / z₁) := by
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have := Differential.logDeriv_div (a := z) (b := z₁) hz hz₁
  simp only [Differential.logDeriv] at this
  rw [← hr, this, hα]

theorem ofP_zero' {K : Type} [Field K] [DecidableEq K] : ofP (0 : Poly K) = 0 :=
  Frac.toRF_injective (by
    rw [Risch.Run.toRF_ofP, (CompPoly.CPolynomial.toPoly_eq_zero_iff _).mpr rfl, map_zero,
      Frac.toRF_zero])

/-- `ℚ`'s reader is lawful. -/
theorem ratLawful : ToRatLawful ℚ :=
  ⟨fun x q h => by simp only [ToRat.toRat?, Option.some.injEq] at h; simp [h], fun q => rfl⟩

/-- At `ℚ(x)`, the remainder of a logarithmic derivative vanishes. -/
theorem logDerivO_base_not (α : Lvl 0)
    (h : logDerivO Tower.base α = some .no ∨ logDerivO Tower.base α = none) :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ Risch.Rde.IsLogDerivElt α := by
  letI : Differential ℚ := ⟨0⟩
  rintro ⟨z, hz, hα⟩
  have hF : IsLogDerivF (CompPoly.CPolynomial.C 1) (ofL0 α) := ⟨z, hz, hα⟩
  have e : strip0 α = stripG (CompPoly.CPolynomial.C 1) (ofL0 α) := by unfold strip0; rfl
  simp only [logDerivO, e] at h
  rcases hs : stripG (CompPoly.CPolynomial.C 1) (ofL0 α) with _ | _ | ⟨z₁, r⟩
  · exact stripG_not ratLawful _ (Or.inr hs) hF
  · exact stripG_not ratLawful _ (Or.inl hs) hF
  · obtain ⟨hz₁, hr⟩ := stripG_some _ hs
    have hlog := rem_logDeriv (CompPoly.CPolynomial.C 1) hz hz₁ hα hr
    obtain ⟨c, hc, hrc⟩ := polyLogDeriv_prim (1 : ℚ) (div_ne_zero hz hz₁) hlog
    have hr0 : r = 0 := by
      rw [hrc, show c′ = 0 from rfl, zero_div, CompPoly.CPolynomial.C_zero]
    rw [hs] at h
    have hcond : toL0 z₁ ≠ 0 ∧ α = Tower.base.D (toL0 z₁) / toL0 z₁ := by
      refine ⟨hz₁, ?_⟩
      rw [hr0, ofP_zero', sub_eq_zero] at hr
      exact hr
    simp only [hr0, ne_eq, not_true_eq_false, ite_false, hcond, not_false_eq_true, and_self,
      ite_true] at h
    rcases h with h | h <;> cases h
theorem ofP_C' {K : Type} [Field K] [DecidableEq K] (c : K) :
    ofP (CompPoly.CPolynomial.C c) = Frac.C c :=
  Frac.toRF_injective (by
    rw [Risch.Run.toRF_ofP, Frac.toRF_C, CompPoly.CPolynomial.C_toPoly, RatFunc.algebraMap_C])

/-- `D(C c·w)/(C c·w) = C(Dc/c) + Dw/w`. -/
theorem logDeriv_C_mul {K : Type} [Field K] [DecidableEq K] [Differential K] (tp : Poly K)
    {c : K} {w : Frac K} (hc : c ≠ 0) (hw : w ≠ 0) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    (Frac.C c * w)′ / (Frac.C c * w) = Frac.C (c′ / c) + w′ / w := by
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have hC : Frac.C c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have h1 := Differential.logDeriv_mul (a := Frac.C c) (b := w) hC hw
  have h2 : Differential.logDeriv (Frac.C c) = Frac.C (c′ / c) := by
    show (Frac.derivation tp) (Frac.C c) / Frac.C c = _
    rw [Frac.derivation_C, map_div₀]
  exact h1.trans (by rw [h2]; rfl)

/-- `logDerivO`'s `yes` is checked. -/
theorem logDerivO_yes : ∀ {n : ℕ} (T : Tower n) (α z : Lvl n),
    logDerivO T α = some (.yes z) → z ≠ 0 ∧ α = T.D z / z
  | 0, .base, α, z, h => by
    simp only [logDerivO] at h
    split at h <;> (try split_ifs at h) <;> simp_all
  | _, .snoc T' (.log u hu), α, z, h => by
    simp only [logDerivO] at h
    split at h <;> (try split_ifs at h) <;> (try split at h) <;> (try split_ifs at h) <;> simp_all
  | _, .snoc _ (.exp _), _, _, h => by simp [logDerivO] at h

/-- **`logDerivO`'s `no` and `none` are correct** on log towers (no regularity needed). -/
theorem logDerivO_not : ∀ {n : ℕ} (T : Tower n), T.IsLogTower → ∀ α : Lvl n,
    (logDerivO T α = some .no ∨ logDerivO T α = none) →
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ Risch.Rde.IsLogDerivElt α
  | 0, .base, _, α, h => logDerivO_base_not α h
  | _, .snoc T' (.log u hu), hT, α, h => by
    letI : Differential (Lvl _) := ⟨T'.D⟩
    rintro ⟨z, hz, hα⟩
    have hF : IsLogDerivF (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) := ⟨z, hz, hα⟩
    have e : stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α =
        stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) := by unfold stripL; rfl
    simp only [logDerivO, e] at h
    rcases hs : stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) with _ | _ | ⟨z₁, r⟩
    · exact stripG_not (lvlToRat_lawful _) _ (Or.inr hs) hF
    · exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) hF
    · obtain ⟨hz₁, hr⟩ := stripG_some _ hs
      have hlog := rem_logDeriv _ hz hz₁ hα hr
      obtain ⟨c, hc, hrc⟩ := polyLogDeriv_prim (T'.D u / u) (div_ne_zero hz hz₁) hlog
      have hdeg : r.natDegree = 0 := by rw [hrc]; exact CompPoly.CPolynomial.natDegree_C _
      have hco : r.coeff 0 = T'.D c / c := by rw [hrc, CompPoly.CPolynomial.coeff_C]; rfl
      rw [hs] at h
      simp only [hdeg, ne_eq, not_true_eq_false, ite_false] at h
      rcases hb : logDerivO T' (r.coeff 0) with _ | ⟨z₀ | _⟩
      · exact logDerivO_not T' hT _ (Or.inr hb) ⟨c, hc, hco⟩
      · · -- the check passes
          obtain ⟨hz₀, hz₀e⟩ := logDerivO_yes T' _ z₀ hb
          have hne' : (Frac.C z₀ * z₁ : Frac (Lvl _)) ≠ 0 :=
            mul_ne_zero ((_root_.map_ne_zero _).mpr hz₀) hz₁
          have hne : toL (Frac.C z₀ * z₁) ≠ 0 := hne'
          have heq : α = (T'.snoc (.log u hu)).D (toL (Frac.C z₀ * z₁)) / toL (Frac.C z₀ * z₁) := by
            have hl := logDeriv_C_mul (CompPoly.CPolynomial.C (T'.D u / u)) hz₀ hz₁
            have hrC : ofP r = Frac.C (r.coeff 0) := by
              rw [hrc, ofP_C', CompPoly.CPolynomial.coeff_C]; rfl
            have hz₀' : z₀′ / z₀ = r.coeff 0 := hz₀e.symm
            rw [hz₀'] at hl
            show ofL α = _
            rw [← sub_add_cancel (ofL α) (Frac.derivation _ z₁ / z₁)]
            have hr' : ofL α - Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u)) z₁ / z₁ =
                ofP r := hr
            rw [hr', hrC]
            exact hl.symm
          rw [hb] at h
          simp only [hne, heq, ne_eq, not_false_eq_true, and_self, ite_true] at h
          rcases h with h | h <;> cases h
      · exact logDerivO_not T' hT _ (Or.inl hb) ⟨c, hc, hco⟩
  | _, .snoc _ (.exp _), hT, _, _ => hT.elim

/-- **No new constants in the model** from a regular tower: `Dt = tp` at the top. -/
theorem hnc_of_regular {n : ℕ} (T' : Tower n) (s : Step n) (hreg : IsRegularTower (T'.snoc s))
    (tp : Poly (Lvl n))
    (htp : ∀ f : Lvl (n + 1), (T'.snoc s).D f =
      (letI : Differential (Lvl n) := ⟨T'.D⟩; Frac.derivation tp (ofL f))) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ModelNoNewConstants (CompPoly.CPolynomial.toPoly tp) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro y hy
  obtain ⟨f, rfl⟩ := Frac.toRF_surjective y
  have hD : (T'.snoc s).D (toL f) = 0 := by
    rw [htp]
    apply Frac.toRF_injective
    show Frac.toRF (Frac.derivation tp f) = Frac.toRF (0 : Frac (Lvl n))
    rw [Frac.toRF_derivation, Frac.toRF_zero, Frac.tpRF, ← monomialDerivation_apply]
    exact hy
  obtain ⟨q, hq⟩ := hreg _ hD
  refine ⟨(q : Lvl n), ?_⟩
  have : f = Frac.C (q : Lvl n) := by
    rw [map_ratCast]; exact hq
  rw [this, Frac.toRF_C, RatFunc.algebraMap_eq_C]

/-- At `ℚ(x)` no irreducible divides its derivative. -/
theorem hN_base (p : ℚ[X]) (hp : Irreducible p)
    (h : letI : Differential ℚ := ⟨0⟩
      p ∣ Differential.implicitDeriv (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.C (1 : ℚ))) p) :
    False := by
  letI : Differential ℚ := ⟨0⟩
  rw [CompPoly.CPolynomial.C_toPoly, map_one, Risch.Rde.implicitDeriv_of_isDdt ⟨rfl, fun c => rfl⟩] at h
  have hdeg : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hp)
  have hd0 : Polynomial.derivative p ≠ 0 := by
    intro h0
    rw [Polynomial.derivative_eq_zero.mp h0] at hdeg
    exact lt_irrefl 0 hdeg
  have := Polynomial.natDegree_le_of_dvd h hd0
  have := Polynomial.natDegree_derivative_lt (p := p) hdeg.ne'
  omega

/-- At a log level of a regular tower no irreducible divides its derivative. -/
theorem hN_log {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) (p : (Lvl n)[X]) (hp : Irreducible p)
    (h : letI : Differential (Lvl n) := ⟨T'.D⟩
      p ∣ Differential.implicitDeriv (CompPoly.CPolynomial.toPoly
        (CompPoly.CPolynomial.C (T'.D u / u))) p) : False := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hnc := hnc_of_regular T' (.log u hu) hreg (CompPoly.CPolynomial.C (T'.D u / u))
    (fun f => rfl)
  rw [CompPoly.CPolynomial.C_toPoly] at hnc h
  have hn := isNormalPoly_of_squarefree_prim (T'.D u / u) hnc hp.squarefree
  exact Risch.Rde.not_dvd_implicitDeriv_self hp hn h

theorem logDeriv_inv' {F : Type*} [Field F] [Differential F] (a : F) :
    Differential.logDeriv a⁻¹ = -Differential.logDeriv a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Differential.logDeriv_zero]
  · have := Differential.logDeriv_div (a := (1 : F)) (b := a) one_ne_zero ha
    rwa [one_div, Differential.logDeriv_one, zero_sub] at this

/-- An exp step of a regular tower: `Db` is not a radical's logarithmic derivative. -/
theorem not_radical_of_regular_exp {n : ℕ} (T' : Tower n) (b : Lvl n)
    (hreg : IsRegularTower (T'.snoc (.exp b))) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ¬ IsLogDerivRadical (T'.D b) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  rintro ⟨N, v, hN, hv, h⟩
  -- WLOG `N > 0`: replace `(N, v)` by `(−N, v⁻¹)`
  obtain ⟨M, w, hM, hw, hMw⟩ : ∃ (M : ℕ) (w : Lvl n), 0 < M ∧ w ≠ 0 ∧
      (M : Lvl n) * T'.D b = T'.D w / w := by
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · refine ⟨N.natAbs, v⁻¹, by omega, inv_ne_zero hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : Lvl n) = -(N : Lvl n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = -N := by omega
        rw [← Int.cast_natCast, e, Int.cast_neg]
      have h2 := logDeriv_inv' v
      simp only [Differential.logDeriv] at h2 h
      rw [h1, neg_mul, h]; exact h2.symm
    · refine ⟨N.natAbs, v, by omega, hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : Lvl n) = (N : Lvl n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = N := by omega
        rw [← Int.cast_natCast, e]
      rw [h1]; exact h
  -- `W = θᴹ/w` is a constant
  letI : Differential (Frac (Lvl n)) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D b) * CompPoly.CPolynomial.X)⟩
  have hX : (Frac.X : Frac (Lvl n)) ≠ 0 := Frac.X_ne_zero
  have hCw : (Frac.C w⁻¹ : Frac (Lvl n)) ≠ 0 := (_root_.map_ne_zero _).mpr (inv_ne_zero hw)
  have hW0 : Differential.logDeriv (Frac.X ^ M * Frac.C w⁻¹ : Frac (Lvl n)) = 0 := by
    have hm := Differential.logDeriv_mul _ _ (pow_ne_zero M hX) hCw
    have hp := Differential.logDeriv_pow M (Frac.X : Frac (Lvl n))
    rw [hm, hp]
    have e1 : Differential.logDeriv (Frac.X : Frac (Lvl n)) = Frac.C (T'.D b) := by
      show Frac.derivation _ Frac.X / Frac.X = _
      rw [Frac.derivation_X_of_C_mul_X, mul_div_cancel_right₀ _ hX]
    have e2 : Differential.logDeriv (Frac.C w⁻¹ : Frac (Lvl n)) = Frac.C (T'.D w⁻¹ / w⁻¹) := by
      show Frac.derivation _ (Frac.C w⁻¹) / Frac.C w⁻¹ = _
      rw [Frac.derivation_C, map_div₀]; rfl
    have e3 : T'.D w⁻¹ / w⁻¹ = -(T'.D w / w) := by
      have := logDeriv_inv' (F := Lvl n) w
      simp only [Differential.logDeriv] at this
      exact this
    rw [e1, e2, e3, ← hMw, map_neg, map_mul, map_natCast]
    ring
  have hDW : (T'.snoc (.exp b)).D (toL (Frac.X ^ M * Frac.C w⁻¹)) = 0 := (Differential.logDeriv_eq_zero _).mp hW0
  obtain ⟨q, hq⟩ := hreg _ hDW
  -- `θᴹ = q·w`, a constant: impossible
  have hq' : (Frac.X ^ M : Frac (Lvl n)) = Frac.C ((q : Lvl n) * w) := by
    have : (Frac.X ^ M * Frac.C w⁻¹ : Frac (Lvl n)) * Frac.C w = Frac.C ((q : Lvl n) * w) := by
      rw [map_mul, map_ratCast]; exact congrArg (· * Frac.C w) hq
    rw [← this, mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, mul_one]
  have h3 := congrArg Frac.toRF hq'
  rw [Frac.toRF_npow, Frac.toRF_X, Frac.toRF_C, ← RatFunc.algebraMap_X, ← map_pow,
    ← RatFunc.algebraMap_C] at h3
  have h4 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective _ h3)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at h4
  omega

/-- **Hyperexponential `t`** (`η₀` not a radical's log derivative): a special irreducible is
associated to `t` (Thm 5.1.2, p.130). -/
theorem hN_exp_model {k : Type*} [Field k] [Differential k] (η₀ : k)
    (hη : ¬ IsLogDerivRadical η₀) (p : k[X]) (hp : Irreducible p)
    (h : p ∣ Differential.implicitDeriv (Polynomial.C η₀ * X) p) : Associated p X := by
  have hp0 : p ≠ 0 := hp.ne_zero
  set d := p * Polynomial.C p.leadingCoeff⁻¹ with hd
  have hmonic : d.Monic := Polynomial.monic_mul_leadingCoeff_inv hp0
  have hassoc : Associated p d :=
    associated_mul_unit_right p _ (Polynomial.isUnit_C.mpr
      (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))))
  have hsp : d ∣ Differential.implicitDeriv (Polynomial.C η₀ * X) d := by
    have h1 : Differential.implicitDeriv (Polynomial.C η₀ * X) d =
        Differential.implicitDeriv (Polynomial.C η₀ * X) p * Polynomial.C p.leadingCoeff⁻¹ +
          p * Differential.implicitDeriv (Polynomial.C η₀ * X) (Polynomial.C p.leadingCoeff⁻¹) := by
      rw [hd, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [h1]
    have hpd : d ∣ p := hassoc.symm.dvd
    exact dvd_add (hpd.trans (h.trans (dvd_mul_right _ _))) (hpd.trans (dvd_mul_right _ _))
  have hDd : Differential.implicitDeriv (Polynomial.C η₀ * X) d =
      Polynomial.C (η₀ * d.natDegree) * d :=
    sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt (dvd_sub hsp (dvd_mul_left _ _))
      ((Risch.degree_implicitDeriv_C_mul_X_sub_lt η₀ hmonic).trans_le
        (Polynomial.degree_eq_natDegree hmonic.ne_zero).ge))
  have hX : d = X ^ d.natDegree := by
    ext i
    rw [Polynomial.coeff_X_pow]
    split_ifs with hi
    · rw [hi]; exact hmonic.leadingCoeff
    · exact Risch.coeff_eq_zero_of_implicitDeriv_eq η₀ hη hDd hi
  have hirr : Irreducible d := hassoc.irreducible hp
  have hdeg : d.natDegree = 1 := by
    rw [hX] at hirr
    rcases Nat.lt_or_ge d.natDegree 2 with h2 | h2
    · interval_cases hk : d.natDegree
      · rw [pow_zero] at hirr; exact absurd isUnit_one hirr.not_isUnit
      · rfl
    · exfalso
      have : (X : k[X]) ^ d.natDegree = X * X ^ (d.natDegree - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this] at hirr
      rcases hirr.isUnit_or_isUnit rfl with h | h
      · exact Polynomial.not_isUnit_X h
      · exact Polynomial.not_isUnit_X ((isUnit_pow_iff (by omega)).mp h)
  rw [hdeg, pow_one] at hX
  exact hX ▸ hassoc

theorem ofP_sub' {K : Type} [Field K] [DecidableEq K] (a b : Poly K) :
    ofP (a - b) = ofP a - ofP b :=
  Frac.toRF_injective (by
    rw [Risch.Run.toRF_ofP, Frac.toRF_sub, Risch.Run.toRF_ofP, Risch.Run.toRF_ofP,
      CompPoly.CPolynomial.toPoly_sub, map_sub])

theorem C_add' {K : Type} [Field K] [DecidableEq K] (a b : K) :
    CompPoly.CPolynomial.C (a + b) = CompPoly.CPolynomial.C a + CompPoly.CPolynomial.C b := by
  rw [← sub_eq_zero, ← CompPoly.CPolynomial.toPoly_eq_zero_iff, CompPoly.CPolynomial.toPoly_sub,
    CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly,
    CompPoly.CPolynomial.C_toPoly, Polynomial.C_add, sub_self]

/-- `inBelow`'s value is the element of the level below. -/
theorem inBelow_spec {n : ℕ} {η : Lvl (n + 1)} {η' : Lvl n} (h : inBelow η = some η') :
    ofL η = Frac.C η' := by
  unfold inBelow at h
  split at h
  · rename_i p hp
    split_ifs at h with hdeg
    cases h
    unfold asPoly at hp
    split_ifs at hp with hden
    cases hp
    apply Frac.toRF_injective
    rw [Frac.toRF_of_natDegree_zero _ hdeg (by rw [hden]; rfl), hden, Frac.toRF_C,
      CompPoly.CPolynomial.coeff_one]
    simp only [ite_true, div_one]
  · cases h

/-- From `α = m·η + Dz/z` with `η = C η'` and `α − Dz₁/z₁ = r`: `r − C(m·η')` is the logarithmic
derivative of `z/z₁`. -/
theorem rem_logDeriv_shift {K : Type} [Field K] [DecidableEq K] [Differential K] (tp : Poly K)
    {α η z z₁ : Frac K} {η' : K} {m : ℤ} {r : Poly K} (hz : z ≠ 0) (hz₁ : z₁ ≠ 0)
    (hη : η = Frac.C η')
    (hα : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; α = (m : Frac K) * η + z′ / z)
    (hr : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; α - z₁′ / z₁ = ofP r) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ofP (r - CompPoly.CPolynomial.C ((m : K) * η')) = (z / z₁)′ / (z / z₁) := by
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have := Differential.logDeriv_div z z₁ hz hz₁
  simp only [Differential.logDeriv] at this
  rw [ofP_sub', ofP_C', ← hr, this, map_mul, map_intCast, ← hη]
  rw [hα]; ring

/-- **The element-form oracle's `no` is correct** on regular P11a towers (`expLogDerivCore_correct`'s
`no` case), including the extended descent at a log top. -/
theorem expLogDerivCore_no : ∀ {n : ℕ} (T : Tower n), T.IsLogBelowExp → IsRegularTower T →
    ∀ η α : Lvl n, expLogDerivCore T η α = .no →
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α
  | 0, .base, _, _, η, α, h => by
    letI : Differential ℚ := ⟨0⟩
    rintro ⟨m, z, hz, hα⟩
    have hc := candG_correct ratLawful true false (CompPoly.CPolynomial.C 1)
      (Or.inl ⟨rfl, 1, rfl⟩) (fun _ => ⟨rfl, rfl, fun c => rfl⟩)
      (fun p hp hd => (hN_base p hp hd).elim) (η := ofL0 η) (α := ofL0 α) hz hα
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    rcases hcg : candG true false (CompPoly.CPolynomial.C 1) (ofL0 η) (ofL0 α) with _ | _ | M
    · rw [hcg] at h; cases h
    · exact hc.1 hcg
    · have hM := hc.2 M hcg
      subst hM
      rw [hcg] at h
      simp only at h
      rcases hl : logDerivO Tower.base (α - (M : Lvl 0) * η) with _ | ⟨w | _⟩
      · rw [hl] at h; cases h
      · rw [hl] at h; cases h
      · exact logDerivO_not Tower.base trivial _ (Or.inl hl) ⟨z, hz, by rw [hα]; ring⟩
  | k + 1, .snoc T' (.log u hu), hT, hreg, η, α, h => by
    letI : Differential (Lvl _) := ⟨T'.D⟩
    rintro ⟨m, z, hz, hα⟩
    have hT' : T'.IsLogTower := hT
    have hreg' : IsRegularTower T' := IsRegularTower.of_snoc hreg
    have hc := candG_correct (lvlToRat_lawful _) false false (CompPoly.CPolynomial.C (T'.D u / u))
      (Or.inl ⟨rfl, _, rfl⟩) (fun h => by cases h)
      (fun p hp hd => (hN_log T' u hu hreg p hp hd).elim) (η := ofL η) (α := ofL α) hz hα
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    rcases hcg : candG false false (CompPoly.CPolynomial.C (T'.D u / u)) (ofL η) (ofL α)
      with _ | _ | M
    · -- p.253's "failed": the (extended) descent
      rw [hcg] at h
      simp only at h
      rcases hib : inBelow η with _ | η'
      · rw [hib] at h; cases h
      have hη' := inBelow_spec hib
      have e : stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α =
          stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) := by unfold stripL; rfl
      rw [hib, e] at h
      -- `α − m·η` is the logarithmic derivative of `z`
      have hβ : IsLogDerivF (CompPoly.CPolynomial.C (T'.D u / u))
          (ofL α + Frac.C (-((m : Lvl _) * η'))) := by
        refine ⟨z, hz, ?_⟩
        have hd : α - (m : Lvl _) * η = (T'.snoc (.log u hu)).D z / z := by
          rw [hα]; ring
        have e2 : (Frac.C (m : Lvl k) : Lvl (k + 1)) = (m : Lvl (k + 1)) :=
          map_intCast (Lvl.up (n := k)) m
        rw [map_neg, map_mul, ← hη', e2, ← sub_eq_add_neg]
        exact hd
      rcases hs : stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) with _ | _ | ⟨z₁, r⟩
      · rw [hs] at h; cases h
      · -- `stripG α = some none`, so `stripG (α − m·η) = some none`
        have hs' := stripG_add_C (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α)
          (-((m : Lvl _) * η'))
        rw [hs] at hs'
        exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs') hβ
      · obtain ⟨hz₁, hr⟩ := stripG_some _ hs
        have hlog := rem_logDeriv_shift _ hz hz₁ hη' hα hr
        obtain ⟨c, hc0, hrc⟩ := polyLogDeriv_prim (T'.D u / u) (div_ne_zero hz hz₁) hlog
        have hrC : r = CompPoly.CPolynomial.C ((m : Lvl _) * η' + T'.D c / c) := by
          rw [C_add']; exact sub_eq_iff_eq_add'.mp hrc
        have hdeg : r.natDegree = 0 := by rw [hrC]; exact CompPoly.CPolynomial.natDegree_C _
        have hco : r.coeff 0 = (m : Lvl k) * η' + T'.D c / c := by
          rw [hrC, CompPoly.CPolynomial.coeff_C]; rfl
        rw [hs] at h
        simp only [hdeg, ne_eq, not_true_eq_false, ite_false] at h
        rcases he : expLogDerivCore T' η' (r.coeff 0) with ⟨q, w⟩ | _ | _
        · rw [he] at h
          simp only at h
          split_ifs at h
        · exact expLogDerivCore_no T' (Tower.isLogBelowExp_of_isLogTower T' hT') hreg' η' _ he
            ⟨m, c, hc0, hco⟩
        · rw [he] at h; cases h
    · exact hc.1 hcg
    · have hM := hc.2 M hcg
      subst hM
      rw [hcg] at h
      simp only at h
      rcases hl : logDerivO (T'.snoc (.log u hu)) (α - (M : Lvl _) * η) with _ | ⟨w | _⟩
      · rw [hl] at h; cases h
      · rw [hl] at h; cases h
      · exact logDerivO_not (T'.snoc (.log u hu)) hT' _ (Or.inl hl) ⟨z, hz, by rw [hα]; ring⟩
  | k + 1, .snoc T' (.exp b0), hT, hreg, η, α, h => by
    letI : Differential (Lvl k) := ⟨T'.D⟩
    rintro ⟨m, z, hz, hα⟩
    have hT' : T'.IsLogBelowExp := hT
    have hreg' : IsRegularTower T' := IsRegularTower.of_snoc hreg
    have hη₀ := not_radical_of_regular_exp T' b0 hreg
    have hc := candG_correct (lvlToRat_lawful _) false true
      (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
      (Or.inr ⟨rfl, _, rfl⟩) (fun h => by cases h)
      (fun p hp hd => ⟨rfl, hN_exp_model (T'.D b0) hη₀ p hp (by
        rwa [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
          CompPoly.CPolynomial.X_toPoly] at hd)⟩)
      (η := ofL η) (α := ofL α) hz hα
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    rcases hcg : candG false true (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
      (ofL η) (ofL α) with _ | _ | M
    · rw [hcg] at h; cases h
    · exact hc.1 hcg
    · have hM := hc.2 M hcg
      subst hM
      rw [hcg] at h
      simp only at h
      have hd : α - (M : Lvl (k + 1)) * η = (T'.snoc (.exp b0)).D z / z := by rw [hα]; ring
      have hβ : IsLogDerivF (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
          (ofL (α - (M : Lvl (k + 1)) * η)) := ⟨z, hz, hd⟩
      have e : stripL T' (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
          (α - (M : Lvl (k + 1)) * η) =
          stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
            (ofL (α - (M : Lvl (k + 1)) * η)) := by unfold stripL; rfl
      rw [e] at h
      rcases hs : stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
          (ofL (α - (M : Lvl (k + 1)) * η)) with _ | _ | ⟨z₁, r⟩
      · rw [hs] at h; cases h
      · exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) hβ
      · obtain ⟨hz₁, hr⟩ := stripG_some _ hs
        have hlog := rem_logDeriv _ hz hz₁ hd hr
        obtain ⟨c, q, hc0, hrc⟩ := polyLogDeriv_exp (T'.D b0) (div_ne_zero hz hz₁) hlog
        have hdeg : r.natDegree = 0 := by rw [hrc]; exact CompPoly.CPolynomial.natDegree_C _
        have hco : r.coeff 0 = (q : Lvl k) * T'.D b0 + T'.D c / c := by
          rw [hrc, CompPoly.CPolynomial.coeff_C]; rfl
        rw [hs] at h
        simp only [hdeg, ne_eq, not_true_eq_false, ite_false] at h
        rcases he : expLogDerivCore T' (T'.D b0) (r.coeff 0) with ⟨q', w⟩ | _ | _
        · rw [he] at h
          simp only at h
          split_ifs at h
        · exact expLogDerivCore_no T' hT' hreg' _ _ he ⟨q, c, hc0, hco⟩
        · rw [he] at h; cases h

/-- **The element-form oracle's `yes` is checked.** -/
theorem expLogDerivCore_yes : ∀ {n : ℕ} (T : Tower n) (η α z : Lvl n) (m : ℤ),
    expLogDerivCore T η α = .yes m z → z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
  | 0, .base, η, α, z, m, h => by
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    · cases h; exact ⟨one_ne_zero, by rw [h0, Derivation.map_one_eq_zero]; simp⟩
    · split at h
      · split at h
        · rename_i hl; cases h
          obtain ⟨hz, he⟩ := logDerivO_yes _ _ _ hl
          exact ⟨hz, by rw [← he]; ring⟩
        · cases h
        · cases h
      · cases h
      · cases h
  | _, .snoc T' (.log u hu), η, α, z, m, h => by
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    · cases h; exact ⟨one_ne_zero, by rw [h0, Derivation.map_one_eq_zero]; simp⟩
    · split at h
      · split at h
        · rename_i hl; cases h
          obtain ⟨hz, he⟩ := logDerivO_yes _ _ _ hl
          exact ⟨hz, by rw [← he]; ring⟩
        · cases h
        · cases h
      · cases h
      · split at h
        · split_ifs at h with h1
          split at h
          · split_ifs at h with h2
            cases h; exact h2
          · cases h
          · cases h
        · cases h
        · cases h
  | _, .snoc T' (.exp b0), η, α, z, m, h => by
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    · cases h; exact ⟨one_ne_zero, by rw [h0, Derivation.map_one_eq_zero]; simp⟩
    · split at h
      · split at h
        · split_ifs at h with h1
          split at h
          · split_ifs at h with h2
            cases h
            obtain ⟨h21, h22⟩ := h2
            exact ⟨h21, by rw [← h22]; ring⟩
          · cases h
          · cases h
        · cases h
        · cases h
      · cases h
      · cases h

end E

end Risch.Exp.OracleSpec

namespace Risch.Exp

open OracleSpec

/-- **P9b is correct and complete** on regular log towers (signed off, P11 draft). -/
theorem logDerivX_correct {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (α : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (logDerivX T α).Correct α := by
  letI : Differential (Lvl n) := ⟨T.D⟩
  unfold logDerivX
  rcases h : logDerivO T α with _ | ⟨z | _⟩
  · exact logDerivO_not T hT α (Or.inr h)
  · exact logDerivO_yes T α z h
  · exact logDerivO_not T hT α (Or.inl h)

/-- **The element-form oracle is correct** (`yes` and `no`; `undecided` claims nothing; signed
off, P11 draft). -/
theorem expLogDerivCore_correct {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (η α : Lvl n)
    (hη : letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    match expLogDerivCore T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := by
  letI : Differential (Lvl n) := ⟨T.D⟩
  rcases h : expLogDerivCore T η α with ⟨m, z⟩ | _ | _
  · exact expLogDerivCore_yes T η α z m h
  · exact expLogDerivCore_no T hT hreg η α h
  · trivial

/-- Sanity: the oracle decides `α = 0` (`0 = 0·η + D1/1`; signed off, P11 draft v4). -/
theorem expLogDerivCore_zero {n : ℕ} (T : Tower n) (η : Lvl n) : expLogDerivCore T η 0 ≠ .undecided := by
  cases T with
  | base => simp [expLogDerivCore]
  | snoc T' s => cases s <;> simp [expLogDerivCore]



end Risch.Exp

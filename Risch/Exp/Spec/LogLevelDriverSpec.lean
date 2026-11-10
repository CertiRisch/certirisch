import Risch.Exp.Spec.BaseLevelSpec
import Risch.Tower.RegularIff
import Risch.Run.LimIntXSpec
import Risch.Run.ParamAnsTotal

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section LogCore

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)

/-- The level-below RDE as an `Option` (as `rdeLog` reads it). -/
def rdeOpt (rdeBelow : Lvl n → Lvl n → RdeOutX T') (β γ : Lvl n) : Option (Lvl n) :=
  match rdeBelow β γ with
  | .sol s => some s
  | .no => none
  | _ => some 0

/-- The integration answer of p.212's first branch (as `rdeLog` computes it). -/
def intAnsL (η₀ : Lvl n) (c : Poly (Lvl n)) (m : ℤ) : LogDerivAns (Lvl n) → Option (Option (Poly (Lvl n)))
  | .yes z => intPolyPrim T' η₀ (CompPoly.CPolynomial.C z * c) m
  | .no => some none

/-- The terminal stage of `rdeLog` (its body, with the inner functions named). -/
def termL (rdeBelow : Lvl n → Lvl n → RdeOutX T') (b c : Poly (Lvl n)) (m : ℤ) :
    SolOutU (Poly (Lvl n)) (PLDQ (T'.snoc (.log u hu))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  if b = 0 then
    match intPolyPrim T' (T'.D u / u) c m with
    | some (some q) => .sol q
    | some none => .no
    | none => .reject
  else if b.natDegree = 0 then
    match intAnsL T' (T'.D u / u) c m (logDerivX T' (b.coeff 0)) with
    | none => .reject
    | some ia =>
      match cancelPrimStageX (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0)) ia
          (rdeOpt T' rdeBelow (b.coeff 0)) c m with
      | .sol q => .sol q
      | .no => .no
      | .reject => .reject
  else match noCancel1T (CompPoly.CPolynomial.C (T'.D u / u)) b c m with
    | some q => .sol q
    | none => .no

/-- `rdeLog` after weak normalization, with `q₀` and the witness as parameters. -/
def coreL (rdeBelow : Lvl n → Lvl n → RdeOutX T') (f g : Lvl (n + 1)) (q₀ : Poly (Lvl n))
    (W : WeakNormEvX (Lvl n)) : RdeOutX (T'.snoc (.log u hu)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D u / u
  let tp : Poly (Lvl n) := CompPoly.CPolynomial.C η₀
  let split := splitWit tp
  let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
  let gb : Frac (Lvl n) := ofP q₀ * ofL g
  if !W.check tp fb then .err else
  let nd := ndWitG tp split fb gb
  if !nd.check tp fb gb then .err else
  if CompPoly.CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0 then .no else
  let a := nd.sd.dn * nd.h
  match asPoly (ofP a * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)),
      asPoly (ofP (nd.sd.dn * nd.h ^ 2) * gb) with
  | some b, some c =>
    let r₁ := -b.leadingCoeff / a.leadingCoeff
    let o1 : Option (IntLimAns (Lvl n)) :=
      if b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 then intLimOf T' r₁ η₀ else some .no
    let oL : Option (LogDerivAns (Lvl n)) :=
      if b ≠ 0 ∧ b.natDegree = a.natDegree then some (logDerivX T' r₁) else some .no
    match o1, oL with
    | some ans1, some ansL =>
      let o2 : Option (IntLimAns (Lvl n)) := match ansL with
        | .yes z =>
          let lcq := (a * Poly.polyDM tp (CompPoly.CPolynomial.C z) + b * CompPoly.CPolynomial.C z).leadingCoeff
          if b ≠ 0 ∧ b.natDegree = a.natDegree then intLimOf T' (-lcq / (z * a.leadingCoeff)) η₀
          else some .no
        | .no => some .no
      match o2 with
      | some ans2 =>
        let B := boundPrimX a b c.natDegree ans1 ansL ans2
        match spdeLoop tp (termL T' u hu rdeBelow) (B.toNat + 2) a b c B with
        | .sol q =>
          let y : Lvl (n + 1) := toL ((ofP q / ofP nd.h) / ofP q₀)
          if (T'.snoc (.log u hu)).D y + f * y = g then .sol y else .err
        | .no => .no
        | .undecided qs => .undecided qs
        | .reject => .err
      | none => .err
    | _, _ => .err
  | _, _ => .err

theorem rdeLog_eq_coreL (rdeBelow : Lvl n → Lvl n → RdeOutX T') (f g : Lvl (n + 1)) :
    rdeLog T' u hu rdeBelow f g = coreL T' u hu rdeBelow f g
      (letI : Differential (Lvl n) := ⟨T'.D⟩
       (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
        (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofL f)).1)
      (letI : Differential (Lvl n) := ⟨T'.D⟩
       (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
        (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofL f)).2) := rfl

end LogCore

/-! ## Generic helpers on `K[t]`, `Dt = η₀` -/

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "𝒟" η => Differential.implicitDeriv η

omit [CharZero K] in
theorem ofP_add'' (p q : Poly K) : ofP (p + q) = ofP p + ofP q :=
  Frac.toRF_injective (by
    rw [toRF_ofP, Frac.toRF_add, toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_add, map_add])

omit [CharZero K] in
theorem ofP_mul'' (p q : Poly K) : ofP (p * q) = ofP p * ofP q :=
  Frac.toRF_injective (by
    rw [toRF_ofP, Frac.toRF_mul, toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_mul, map_mul])

omit [CharZero K] in
theorem ofP_injective'' : Function.Injective (ofP (K := K)) := fun p q h => by
  have := congrArg Frac.toRF h
  rw [toRF_ofP, toRF_ofP] at this
  exact CompPoly.CPolynomial.toPoly_injective (IsFractionRing.injective K[X] (RatFunc K) this)

omit [CharZero K] in
theorem ofP_polyDM'' (tp p : Poly K) :
    ofP (Poly.polyDM tp p) = Frac.derivation tp (ofP p) :=
  Frac.toRF_injective (by
    rw [toRF_ofP, Frac.toRF_derivation, toRF_ofP, Poly.toPoly_polyDM, Frac.tpRF,
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    rfl)

/-- **A polynomial whose derivative is a constant is linear** (`Dt = η₀`, `η₀` not a
derivative): `P = v + e·t` with `e′ = 0` and `D P = v′ + e·η₀`. -/
theorem lin_of_deriv_const (η₀ : K) (hη₀ : ∀ v : K, v′ ≠ η₀) (P : K[X]) (a : K)
    (h : (𝒟 (C η₀)) P = C a) :
    P = C (P.coeff 1) * X + C (P.coeff 0) ∧ (P.coeff 1)′ = 0 ∧
      a = (P.coeff 0)′ + P.coeff 1 * η₀ := by
  have hc : ∀ i, (P.coeff i)′ + η₀ * (P.coeff (i + 1) * (i + 1)) = (C a).coeff i := fun i => by
    rw [← h, Risch.coeff_implicitDeriv_C]
  have hdeg : P.natDegree ≤ 1 := by
    by_contra hd
    push Not at hd
    set d := P.natDegree with hdd
    have hd0 : P.coeff d ≠ 0 := by
      have : P ≠ 0 := by rintro rfl; rw [natDegree_zero] at hdd; omega
      exact Polynomial.leadingCoeff_ne_zero.mpr this
    have h1 := hc d
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < d + 1 by omega), zero_mul,
      mul_zero, add_zero, Polynomial.coeff_C, if_neg (by omega)] at h1
    have h2 := hc (d - 1)
    rw [show d - 1 + 1 = d by omega, Polynomial.coeff_C, if_neg (by omega)] at h2
    have hw : ((P.coeff d) * ((d - 1 : ℕ) + 1 : K))′ = 0 := by
      rw [Derivation.leibniz, h1, smul_eq_mul, smul_eq_mul]
      have : (((d - 1 : ℕ) : K) + 1)′ = 0 := by
        rw [Derivation.map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero]
      rw [this]; ring
    have hw0 : (P.coeff d) * ((d - 1 : ℕ) + 1 : K) ≠ 0 := by
      refine mul_ne_zero hd0 ?_
      exact_mod_cast Nat.succ_ne_zero (d - 1)
    apply hη₀ (-(P.coeff (d - 1)) / ((P.coeff d) * ((d - 1 : ℕ) + 1 : K)))
    rw [deriv_div_of_deriv_eq_zero hw, Derivation.map_neg, neg_div, neg_eq_iff_eq_neg,
      div_eq_iff hw0]
    linear_combination h2
  refine ⟨Polynomial.eq_X_add_C_of_natDegree_le_one hdeg, ?_, ?_⟩
  · have h1 := hc 1
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < 1 + 1 by omega), zero_mul,
      mul_zero, add_zero, Polynomial.coeff_C, if_neg (by omega)] at h1
    exact h1
  · have h0 := hc 0
    rw [Polynomial.coeff_C_zero] at h0
    rw [← h0]; push_cast; ring

/-- **A polynomial with zero derivative is a constant** (`η₀` not a derivative). -/
theorem const_of_deriv_zero (η₀ : K) (hη₀ : ∀ v : K, v′ ≠ η₀) (P : K[X])
    (h : (𝒟 (C η₀)) P = 0) : P = C (P.coeff 0) := by
  obtain ⟨h1, h2, h3⟩ := lin_of_deriv_const η₀ hη₀ P 0 (by rw [h, map_zero])
  by_cases he : P.coeff 1 = 0
  · rw [h1, he]; simp
  · exfalso
    apply hη₀ (-(P.coeff 0) / P.coeff 1)
    rw [deriv_div_of_deriv_eq_zero h2, Derivation.map_neg, neg_div, neg_eq_iff_eq_neg,
      div_eq_iff he]
    linear_combination -h3

/-- The IPP loop's accumulator stays a polynomial. -/
theorem ippLoop_done_poly [ToRat K] (η₀ : K) (LI : K → LIAnswer K) :
    ∀ (fuel : ℕ) (p : Poly K) (P : Poly K) (a₀ : K) (acc' : Frac K),
      ippLoop η₀ LI fuel p (ofP P) = .done a₀ acc' → ∃ P' : Poly K, acc' = ofP P'
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, p, P, a₀, acc', h => by
    unfold ippLoop at h
    split_ifs at h with h0
    · cases h; exact ⟨P, rfl⟩
    · split at h
      · rename_i b c _
        split_ifs at h
        have e : ofP P + Frac.mk (RatFn.ofPoly (ippQ0 p b c)) = ofP (P + ippQ0 p b c) :=
          (ofP_add'' _ _).symm
        rw [e] at h
        exact ippLoop_done_poly η₀ LI fuel _ _ a₀ acc' h
      · cases h
      · cases h

end Generic
/-! ## IntegratePrimitivePolynomial (`intPolyPrim`) -/

section IPP

variable {n : ℕ} (T' : Tower n)

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

/-- The value `q = acc + v + e·t` satisfies `Dq = c` (from the IPP identity and the final limited
integration). -/
theorem ipp_value_eq (η₀ : Lvl n) (c accP : Poly (Lvl n)) (a₀ v e : Lvl n) (acc : Frac (Lvl n))
    (hdone : letI : Differential (Lvl n) := ⟨T'.D⟩
      Frac.mk (RatFn.ofPoly c) + (Frac.derivation (CompPoly.CPolynomial.C η₀)) 0 =
        (Frac.derivation (CompPoly.CPolynomial.C η₀)) acc + Frac.C a₀)
    (hacc : acc = ofP accP)
    (hli : letI : Differential (Lvl n) := ⟨T'.D⟩; e′ = 0 ∧ a₀ = v′ + e * η₀) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    Poly.polyDM (CompPoly.CPolynomial.C η₀)
      (accP + CompPoly.CPolynomial.C v + CompPoly.CPolynomial.C e * CompPoly.CPolynomial.X) = c := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  apply ofP_injective''
  rw [ofP_polyDM'', ofP_add'', ofP_add'', ofP_mul'', OracleSpec.ofP_C', OracleSpec.ofP_C', ← hacc]
  have hX : ofP (CompPoly.CPolynomial.X : Poly (Lvl n)) = Frac.X := (Frac.ofP_eq_mk _).symm
  rw [hX, Derivation.map_add, Derivation.map_add, Derivation.leibniz, Frac.derivation_C,
    Frac.derivation_C, Frac.derivation_X_of_C, hli.1, smul_eq_mul, smul_eq_mul, map_zero, mul_zero,
    add_zero]
  have hc : ofP c = Frac.mk (RatFn.ofPoly c) := rfl
  rw [hc, ← add_zero (Frac.mk (RatFn.ofPoly c)), ← map_zero (Frac.derivation (CompPoly.CPolynomial.C η₀)),
    hdone, hli.2, map_add, map_mul]
  ring

/-- **`intPolyPrim`'s solution solves** `Dq = c` with `deg q ≤ m`. -/
theorem intPolyPrim_sol (hT' : T'.IsLogTower) (hreg' : IsRegularTower T') (η₀ : Lvl n)
    (c : Poly (Lvl n)) (m : ℤ) (q : Poly (Lvl n)) (h : intPolyPrim T' η₀ c m = some (some q)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (q = 0 ∨ (q.natDegree : ℤ) ≤ m) ∧ Poly.polyDM (CompPoly.CPolynomial.C η₀) q = c := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  unfold intPolyPrim at h
  split at h
  · rename_i a₀ acc hip
    split at h
    · rename_i accP v e hacc hli
      simp only [Option.some.injEq] at h
      split_ifs at h with hq
      cases h
      refine ⟨hq, ipp_value_eq T' η₀ c accP a₀ v e acc ?_ (OracleSpec.asPoly_spec hacc)
        (limitedIntegrateX_sol T' hT' hreg' _ _ _ _ hli)⟩
      exact ippLoop_done_eq η₀ _ _ c 0 a₀ acc hip
    · simp at h
    · simp at h
  · simp at h
  · simp at h

/-- **`intPolyPrim` never fails** on log towers. -/
theorem intPolyPrim_ne_none (hT' : T'.IsLogTower) (hreg' : IsRegularTower T') (η₀ : Lvl n)
    (c : Poly (Lvl n)) (m : ℤ) : intPolyPrim T' η₀ c m ≠ none := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hne := ippLoop_ne_err_of η₀ (fun lc => limitedIntegrateX T' lc η₀)
    (fun a => limitedIntegrateX_ne_fail T' hT' hreg' a η₀)
    (fun a b c h => limitedIntegrateX_sol T' hT' hreg' _ _ _ _ h) (c.natDegree + 2) c 0 (by omega)
  unfold intPolyPrim
  generalize hip : ippLoop η₀ (fun lc => limitedIntegrateX T' lc η₀) (c.natDegree + 2) c 0 = o at hne
  cases o with
  | done a₀ acc =>
    obtain ⟨P', hP'⟩ := ippLoop_done_poly η₀ _ _ c 0 a₀ acc (by rw [OracleSpec.ofP_zero']; exact hip)
    have has : asPoly acc = some P' := by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
        (OracleSpec.asPoly_isSome (f := acc) (P := τ P') (by rw [hP', toRF_ofP]))
      rw [hr, ofP_injective'' ((OracleSpec.asPoly_spec hr).symm.trans hP')]
    simp only [has]
    have hli := limitedIntegrateX_ne_fail T' hT' hreg' a₀ η₀
    generalize limitedIntegrateX T' a₀ η₀ = L at hli
    cases L with
    | sol v e => simp
    | no => simp
    | fail => exact absurd rfl hli
  | no => simp
  | err => exact absurd rfl hne

end IPP
/-! ## The "no" answers of `intPolyPrim` (through the models `MO C n`) -/

section IPPNo

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

/-- The constants of the models. -/
abbrev CQ : Type := AlgebraicClosure ℚ

/-- A derivative has an elementary integral. -/
theorem hasElemAny_deriv {F : Type} [Field F] [CharZero F] [Differential F] (g : F) :
    HasElementaryIntegralAnyConstants F g′ := by
  have h0 : HasElementaryIntegralAnyConstants F 0 :=
    (hasElementaryIntegral_of_list (0 : F) 0 [] (by simp) (by simp)).anyConstants
  rw [← sub_self (g′)] at h0
  exact (hasElemAny_sub_deriv (g′) g).mp h0

/-- No `v`, constant `e` with `a₀ = v′ + e·η₀` when limited integration says no. -/
theorem li_no_lvl (hT' : T'.IsLogTower) (hreg' : IsRegularTower T') (a₀ η₀ : Lvl n)
    (h : limitedIntegrateX T' a₀ η₀ = .no) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ¬ ∃ v e : Lvl n, e′ = 0 ∧ a₀ = v′ + e * η₀ := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO CQ n) := ⟨MD CQ T'⟩
  rintro ⟨v, e, he, ha⟩
  apply limitedIntegrateX_no T' hT' hreg' a₀ η₀ h CQ
  refine ⟨emb CQ n v, emb CQ n e, ?_, ?_⟩
  · show MD CQ T' (emb CQ n e) = 0
    rw [← emb_D]; show emb CQ n e′ = 0; rw [he, map_zero]
  · show emb CQ n a₀ = MD CQ T' (emb CQ n v) + emb CQ n e * emb CQ n η₀
    rw [← emb_D, ha, map_add, map_mul]; rfl

theorem not_deriv_eta (hreg : IsRegularTower (T'.snoc (.log u hu))) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ∀ v : Lvl n, v′ ≠ T'.D u / u :=
  (IsRegularTower.snoc_log_iff hreg.of_snoc hu).mp hreg

/-- **`intPolyPrim`'s "no" is correct** (`m ≥ 0`, as SPDE calls it). -/
theorem intPolyPrim_no (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (c : Poly (Lvl n)) (m : ℤ) (hm : 0 ≤ m) (h : intPolyPrim T' (T'.D u / u) c m = some none) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ¬ ∃ p : (Lvl n)[X], (p = 0 ∨ (p.natDegree : ℤ) ≤ m) ∧
      (𝒟 (C (T'.D u / u))) p = τ c := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  have hη₀ := not_deriv_eta T' u hu hreg
  set η₀ := T'.D u / u with hη₀def
  rintro ⟨p, hpm, hp⟩
  unfold intPolyPrim at h
  generalize hip : ippLoop η₀ (fun lc => limitedIntegrateX T' lc η₀) (c.natDegree + 2) c 0 = o at h
  cases o with
  | err => simp at h
  | no =>
    letI : Differential (MO CQ n) := ⟨MD CQ T'⟩
    have : CharZero (MO CQ n) :=
      charZero_of_injective_algebraMap (algebraMap CQ (MO CQ n)).injective
    have hLI : ∀ lc, limitedIntegrateX T' lc η₀ = .no →
        ¬ ∃ b c : MO CQ n, c′ = 0 ∧ emb CQ n lc = b′ + c * emb CQ n η₀ :=
      fun lc hlc => limitedIntegrateX_no T' hT' hreg' lc η₀ hlc CQ
    have hspec := (ippLoop_spec (emb CQ n) (emb_D CQ T') η₀ (MO_log_not_deriv hreg CQ)
      (MO_log_noNewConstants hreg CQ) (constantsAlgClosed_MO hreg' CQ)
      (constantsAlgClosed_MO hreg CQ) _ hLI (c.natDegree + 2) c 0).1 hip
    letI : Differential (RatFunc (MO CQ n)) :=
      ⟨monomialDerivation (RatFunc.C (emb CQ n η₀))⟩
    apply hspec
    have hpm' : pm (emb CQ n) c = (𝒟 (C (emb CQ n η₀))) (p.map (emb CQ n)) := by
      rw [pm, ← hp, Risch.implicitDeriv_map (emb CQ n) (emb_D CQ T'), Polynomial.map_C]
    rw [hpm', ← monomialDerivation_algebraMap_eq_implicitDeriv, RatFunc.algebraMap_C]
    exact hasElemAny_deriv _
  | done a₀ acc =>
    obtain ⟨P', hP'⟩ := ippLoop_done_poly η₀ _ _ c 0 a₀ acc
      (by rw [OracleSpec.ofP_zero']; exact hip)
    have has : asPoly acc = some P' := by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
        (OracleSpec.asPoly_isSome (f := acc) (P := τ P') (by rw [hP', toRF_ofP]))
      rw [hr, ofP_injective'' ((OracleSpec.asPoly_spec hr).symm.trans hP')]
    have hdone := ippLoop_done_eq η₀ _ _ c 0 a₀ acc hip
    -- `D P' + a₀ = c` on `K[t]`
    have hPc : (𝒟 (C η₀)) (τ P') + C a₀ = τ c := by
      have e1 : ofP (Poly.polyDM (CompPoly.CPolynomial.C η₀) P' + CompPoly.CPolynomial.C a₀) =
          ofP c := by
        rw [ofP_add'', ofP_polyDM'', OracleSpec.ofP_C', ← hP']
        have hc : ofP c = Frac.mk (RatFn.ofPoly c) := rfl
        rw [hc, ← add_zero (Frac.mk (RatFn.ofPoly c)),
          ← map_zero (Frac.derivation (CompPoly.CPolynomial.C η₀)), hdone]
      have e2 := congrArg τ (ofP_injective'' e1)
      rwa [CompPoly.CPolynomial.toPoly_add, Poly.toPoly_polyDM, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.C_toPoly] at e2
    simp only [has] at h
    generalize hL : limitedIntegrateX T' a₀ η₀ = L at h
    cases L with
    | fail => simp at h
    | no =>
      apply li_no_lvl T' hT' hreg' a₀ η₀ hL
      have hlin := lin_of_deriv_const η₀ hη₀ (p - τ P') a₀ (by
        rw [map_sub, hp, ← hPc]; ring)
      exact ⟨_, _, hlin.2.1, hlin.2.2⟩
    | sol v e =>
      simp only [Option.some.injEq] at h
      split_ifs at h with hq
      have hli := limitedIntegrateX_sol T' hT' hreg' _ _ _ _ hL
      have hval := ipp_value_eq T' η₀ c P' a₀ v e acc hdone hP' hli
      set q := P' + CompPoly.CPolynomial.C v + CompPoly.CPolynomial.C e * CompPoly.CPolynomial.X
      have hq' : (𝒟 (C η₀)) (τ q) = τ c := by
        have := congrArg τ hval
        rwa [Poly.toPoly_polyDM, CompPoly.CPolynomial.C_toPoly] at this
      have hk := const_of_deriv_zero η₀ hη₀ (p - τ q) (by rw [map_sub, hp, hq', sub_self])
      apply hq
      right
      have : τ q = p - C ((p - τ q).coeff 0) := by rw [← hk]; ring
      rw [CompPoly.CPolynomial.natDegree_toPoly, this]
      have h1 := Polynomial.natDegree_sub_le p (C ((p - τ q).coeff 0))
      rw [natDegree_C, max_eq_left (Nat.zero_le _)] at h1
      have hpd : (p.natDegree : ℤ) ≤ m := by
        rcases hpm with h0 | h0
        · rw [h0, natDegree_zero]; exact_mod_cast hm
        · exact h0
      omega

end IPPNo
/-! ## Integer limited integration (`intLimOf`) -/

section IntLim

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)

theorem intLimOf_ne_none (hT' : T'.IsLogTower) (hreg' : IsRegularTower T') (α β : Lvl n) :
    intLimOf T' α β ≠ none := by
  unfold intLimOf
  have h := limitedIntegrateX_ne_fail T' hT' hreg' α β
  generalize limitedIntegrateX T' α β = L at h
  cases L with
  | sol z c =>
    simp only
    split
    · split_ifs <;> simp
    · simp
  | no => simp
  | fail => exact absurd rfl h

/-- **`intLimOf`'s answers are correct** at a log level of a regular tower. -/
theorem intLimOf_correct (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (α : Lvl n) (ans : IntLimAns (Lvl n)) (h : intLimOf T' α (T'.D u / u) = some ans) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ans.Correct α (T'.D u / u) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  have hη₀ := not_deriv_eta T' u hu hreg
  set η₀ := T'.D u / u with hη₀def
  unfold intLimOf at h
  generalize hL : limitedIntegrateX T' α η₀ = L at h
  cases L with
  | fail => simp at h
  | no =>
    simp only [Option.some.injEq] at h
    subst h
    rintro ⟨m, z, hz⟩
    apply li_no_lvl T' hT' hreg' α η₀ hL
    refine ⟨z, (m : Lvl n), Derivation.map_intCast _ m, ?_⟩
    rw [hz]; ring
  | sol z c =>
    obtain ⟨hc, hα⟩ := limitedIntegrateX_sol T' hT' hreg' _ _ _ _ hL
    obtain ⟨q, hq⟩ := hreg' c hc
    simp only at h
    rw [hq, lvlToRat_ratCast] at h
    simp only at h
    split_ifs at h with hden
    · simp only [Option.some.injEq] at h
      subst h
      show α = ((q.num : ℤ) : Lvl n) * η₀ + z′
      rw [hα, hq, ← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one hden]
      ring
    · simp only [Option.some.injEq] at h
      subst h
      rintro ⟨m, z₂, hz₂⟩
      by_cases hmc : (m : Lvl n) = c
      · apply hden
        have : ((m : ℚ) : Lvl n) = (q : Lvl n) := by rw [Rat.cast_intCast, hmc, hq]
        rw [← Rat.cast_injective this]
        rfl
      · apply hη₀ ((z - z₂) / ((m : Lvl n) - c))
        have hw : ((m : Lvl n) - c)′ = 0 := by rw [map_sub, Derivation.map_intCast, hc, sub_zero]
        rw [deriv_div_of_deriv_eq_zero hw, div_eq_iff (sub_ne_zero.mpr hmc), map_sub]
        linear_combination hz₂ - hα

end IntLim
/-! ## p.212 never rejects (with the oracle's checked answers for the fixed `b`) -/

section CancelPrim

open Classical

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- `cancelPrimLoop_ne_reject` with the oracle hypothesis for the loop's own `b` only (the signed-off
`cancelPrimLoop_ne_reject` quantifies over every `β`, which no nontrivial oracle satisfies). -/
theorem cancelPrimLoop_ne_reject' (η₀ b : k) (rde : k → Option k)
    (hrde : ∀ γ s, rde γ = some s → s′ + b * s = γ) :
    ∀ (fuel : ℕ) (c : k[X]) (n : ℤ) (acc : k[X]), 1 ≤ fuel → (c ≠ 0 → c.natDegree + 2 ≤ fuel) →
      cancelPrimLoop η₀ b rde fuel c n acc ≠ .reject
  | 0, _, _, _, h, _ => absurd h (by omega)
  | fuel + 1, c, n, acc, _, hf => by
    rw [cancelPrimLoop]
    split_ifs with h1 h2
    · simp
    · simp
    · cases hr : rde c.leadingCoeff with
      | some s =>
        dsimp only
        have hs : s′ + b * s = c.leadingCoeff := hrde _ s hr
        simp only [hs, ↓reduceIte]
        have hd := hf h1
        apply cancelPrimLoop_ne_reject' η₀ b rde hrde fuel _ _ _ (by omega)
        intro he
        rcases step_cases η₀ b c s hs with h' | h'
        · exact absurd h' he
        · omega
      | none => simp

/-- **`cancelPrimStage_ne_reject`** (signed off in draft v4 with `hrde : ∀ β γ s, rde γ = some s →
s′ + β * s = γ`, which no caller can supply; revised 2026-11-04 by the lead's decision to the
hypothesis for the loop's own `b`). -/
theorem cancelPrimStage_ne_reject (η₀ b : k) (ansb : LogDerivAns k) (intAns : Option k[X])
    (rde : k → Option k) (c : k[X]) (n : ℤ)
    (hyes : ∀ z, ansb = .yes z → z ≠ 0 ∧ b = z′ / z)
    (hint : ∀ z p, ansb = .yes z → intAns = some p →
      (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) p = C z * c)
    (hrde : ∀ γ s, rde γ = some s → s′ + b * s = γ) :
    cancelPrimStage η₀ b ansb intAns rde c n ≠ .reject := by
  cases ansb with
  | yes z =>
    obtain ⟨hz, hbz⟩ := hyes z rfl
    simp only [cancelPrimStage, hz, hbz, ne_eq, not_true_eq_false, and_self, not_false_eq_true,
      ↓reduceIte]
    cases intAns with
    | some p =>
      have hi := hint z p rfl rfl
      simp [hi]
    | none => simp
  | no =>
    exact cancelPrimLoop_ne_reject' η₀ b rde hrde (c.natDegree + 2) c n 0 (by omega)
      (fun _ => le_refl _)

end CancelPrim

/-! ## SPDE, with a terminal stage sound for `n ≥ 0` (the only bounds SPDE passes it) -/

section Spde

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

theorem spdeLoop_sound' (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (hsol : ∀ b c n q, 0 ≤ n → term b c n = .sol q → (𝒟 (τ tp)) (τ q) + τ b * τ q = τ c)
    (hno : ∀ b c n, 0 ≤ n → term b c n = .no → ¬ PolyRdeSolvable (τ tp) 1 (τ b) (τ c) n) :
    ∀ fuel a b c n, a ≠ 0 →
      (∀ q, spdeLoop tp term fuel a b c n = .sol q →
        τ a * (𝒟 (τ tp)) (τ q) + τ b * τ q = τ c) ∧
      (spdeLoop tp term fuel a b c n = .no → ¬ PolyRdeSolvable (τ tp) (τ a) (τ b) (τ c) n) := by
  intro fuel
  induction fuel with
  | zero => intro a b c n _; simp [spdeLoop]
  | succ fuel ih =>
  intro a b c n ha0
  have ha0' : τ a ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  rw [spdeLoop]
  by_cases hn : n < 0
  · rw [if_pos hn]
    by_cases hc : c = 0
    · rw [if_pos hc]
      refine ⟨fun q hq => ?_, fun h => by cases h⟩
      cases hq
      simp [hc, CompPoly.CPolynomial.toPoly_zero]
    · rw [if_neg hc]
      refine ⟨fun q hq => (by cases hq), fun _ => ?_⟩
      rintro ⟨q, hqn, hq⟩
      have hq0 : q = 0 := hqn.resolve_right (by omega)
      apply hc
      apply CompPoly.CPolynomial.toPoly_injective
      rw [← hq, hq0, CompPoly.CPolynomial.toPoly_zero]; simp
  rw [if_neg hn]
  have hn0 : 0 ≤ n := by omega
  set e := spdeWit a b c with he
  have hqcdef : e.qc = CompPoly.CPolynomial.divR c e.g.g := by rw [he]; rfl
  clear_value e
  by_cases hg : (!e.g.check a b) = true
  · rw [if_pos hg]; exact ⟨fun q hq => (by cases hq), fun h => by cases h⟩
  rw [if_neg hg]
  have hg' : e.g.check a b = true := by simpa using hg
  by_cases hcq : c ≠ e.g.g * e.qc
  · rw [if_pos hcq]
    refine ⟨fun q hq => (by cases hq), fun _ => ?_⟩
    refine spde_no (τ tp) _ _ _ n _ (GcdEvX.check_toPoly hg') fun hd => hcq ?_
    rw [hqcdef]; exact eq_mul_divR_of_dvd hd
  rw [if_neg hcq]
  by_cases hck : (!e.check a b c) = true
  · rw [if_pos hck]; exact ⟨fun q hq => (by cases hq), fun h => by cases h⟩
  rw [if_neg hck]
  have hck' : e.check a b c = true := by simpa using hck
  have hM := SpdeEvX.check_toPoly hck'
  have hqa0 : e.g.qa ≠ 0 := by
    have := hM.1.1
    intro h0; apply ha0'; rw [this]; show _ * τ e.g.qa = 0
    rw [h0, CompPoly.CPolynomial.toPoly_zero, mul_zero]
  have hqa0' : τ e.g.qa ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hred := SpdeEv.reduce (η := τ tp) ha0' hM
  by_cases hd : e.g.qa.natDegree = 0
  · rw [if_pos hd]
    set u := (e.g.qa.coeff 0)⁻¹
    have hqaC : τ e.g.qa = Polynomial.C (e.g.qa.coeff 0) := by
      have h0 : (τ e.g.qa).natDegree = 0 := by rwa [← CompPoly.CPolynomial.natDegree_toPoly]
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, CompPoly.CPolynomial.coeff_toPoly]
    have hc0 : e.g.qa.coeff 0 ≠ 0 := by
      intro h0; apply hqa0'; rw [hqaC, h0, map_zero]
    have hu : Polynomial.C u * τ e.g.qa = 1 := by
      rw [hqaC, ← map_mul, inv_mul_cancel₀ hc0, map_one]
    have hτC : ∀ p : Poly K, τ (CompPoly.CPolynomial.C u * p) = Polynomial.C u * τ p := fun p => by
      rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
    refine ⟨fun q hq => ?_, fun hq => ?_⟩
    · have h1 := hsol _ _ _ _ hn0 hq
      rw [hτC, hτC] at h1
      refine (hred _).mpr ?_
      show τ e.g.qa * _ + τ e.g.qb * _ = τ e.qc
      have : τ e.g.qa * ((𝒟 (τ tp)) (τ q) + Polynomial.C u * τ e.g.qb * τ q) =
          τ e.g.qa * (Polynomial.C u * τ e.qc) := by rw [h1]
      linear_combination this - (τ e.g.qb * τ q - τ e.qc) * hu
    · have h1 := hno _ _ _ hn0 hq
      rintro ⟨q, hqn, hq⟩
      apply h1
      refine ⟨q, hqn, ?_⟩
      have h2 := (hred q).mp hq
      change τ e.g.qa * _ + τ e.g.qb * _ = τ e.qc at h2
      rw [hτC, hτC, one_mul]
      linear_combination Polynomial.C u * h2 - (𝒟 (τ tp)) q * hu
  rw [if_neg hd]
  have hdpos : 0 < (τ e.g.qa).natDegree := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; omega
  have hτD : ∀ p : Poly K, τ (Poly.polyDM tp p) = (𝒟 (τ tp)) (τ p) := Poly.toPoly_polyDM tp
  obtain ⟨ihs, ihn⟩ := ih e.g.qa (e.g.qb + Poly.polyDM tp e.g.qa) (e.z - Poly.polyDM tp e.r)
    (n - e.g.qa.natDegree) hqa0
  revert ihs ihn
  generalize spdeLoop tp term fuel e.g.qa (e.g.qb + Poly.polyDM tp e.g.qa)
    (e.z - Poly.polyDM tp e.r) (n - e.g.qa.natDegree) = o
  intro ihs ihn
  cases o with
  | sol h =>
    refine ⟨fun q hq => ?_, fun hq => by cases hq⟩
    cases hq
    have hh := ihs h rfl
    rw [CompPoly.CPolynomial.toPoly_add, hτD, CompPoly.CPolynomial.toPoly_sub, hτD] at hh
    rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul]
    have hstep := SpdeEv.step_iff (η := τ tp) hM hqa0' (τ h)
    simp only [spdeToPoly] at hstep hred
    exact (hred _).mpr (hstep.mpr hh)
  | no =>
    dsimp only
    refine ⟨fun q hq => (by cases hq), fun _ hs => ?_⟩
    have := spde_next_bounded (τ tp) _ _ _ n ha0' _ hM hdpos hs
    apply ihn rfl
    simp only [spdeToPoly] at this
    rw [CompPoly.CPolynomial.toPoly_add, hτD, CompPoly.CPolynomial.toPoly_sub, hτD,
      CompPoly.CPolynomial.natDegree_toPoly]
    exact this
  | undecided qs => dsimp only; exact ⟨fun q hq => (by cases hq), fun h => by cases h⟩
  | reject => dsimp only; exact ⟨fun q hq => (by cases hq), fun h => by cases h⟩

end Spde
/-! ## The terminal stage `termL` -/

section TermL

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0) (rde : Lvl n → Lvl n → RdeOutX T')

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

theorem tau_deg0 {K : Type} [Field K] [DecidableEq K] {b : Poly K} (hb : b.natDegree = 0) :
    τ b = C (b.coeff 0) := by
  have h0 : (τ b).natDegree = 0 := by rwa [← CompPoly.CPolynomial.natDegree_toPoly]
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, CompPoly.CPolynomial.coeff_toPoly]

theorem rdeOpt_none (h1 : RdeSpec T' rde) (β γ : Lvl n) (h : rdeOpt T' rde β γ = none) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ¬ ∃ s : Lvl n, s′ + β * s = γ := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  unfold rdeOpt at h
  generalize hr : rde β γ = o at h
  cases o with
  | no => exact (h1 β γ).2.2.1 hr
  | sol s => simp at h
  | undecided qs => simp at h
  | err => simp at h

theorem rdeOpt_some (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) (β γ s : Lvl n)
    (h : rdeOpt T' rde β γ = some s) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    s′ + β * s = γ := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  unfold rdeOpt at h
  generalize hr : rde β γ = o at h
  cases o with
  | no => simp at h
  | sol s' =>
    simp only [Option.some.injEq] at h
    subst h
    have := (h1 β γ).2.1 s' hr
    show T'.D s' + β * s' = γ
    rw [← this]
  | undecided qs => exact absurd hr (h2 β γ qs)
  | err => exact absurd hr (h1 β γ).1

theorem intAnsL_ne_none (hT' : T'.IsLogTower) (hreg' : IsRegularTower T') (η₀ : Lvl n)
    (c : Poly (Lvl n)) (m : ℤ) (ansb : LogDerivAns (Lvl n)) : intAnsL T' η₀ c m ansb ≠ none := by
  cases ansb with
  | yes z => exact intPolyPrim_ne_none T' hT' hreg' η₀ _ m
  | no => simp [intAnsL]

/-- The integration answer's solution solves (no bound needed). -/
theorem cancel_hyps_sol (hT' : T'.IsLogTower) (hreg' : IsRegularTower T')
    (c : Poly (Lvl n)) (m : ℤ) (β : Lvl n) (ia : Option (Poly (Lvl n)))
    (hia : intAnsL T' (T'.D u / u) c m (logDerivX T' β) = some ia) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ∀ z p, logDerivX T' β = .yes z → ia.map τ = some p →
      (p = 0 ∨ (p.natDegree : ℤ) ≤ m) ∧ (𝒟 (C (T'.D u / u))) p = C z * τ c := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro z p hz hp
  rw [hz] at hia
  obtain ⟨q, rfl, rfl⟩ : ∃ q, ia = some q ∧ τ q = p := by
    cases ia with
    | none => simp at hp
    | some q => exact ⟨q, rfl, by simpa using hp⟩
  obtain ⟨hdeg, hD⟩ := intPolyPrim_sol T' hT' hreg' _ _ m q hia
  refine ⟨?_, ?_⟩
  · rcases hdeg with h | h
    · left; rw [h, CompPoly.CPolynomial.toPoly_zero]
    · right; rwa [← CompPoly.CPolynomial.natDegree_toPoly]
  · have := congrArg τ hD
    rwa [Poly.toPoly_polyDM, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
      CompPoly.CPolynomial.C_toPoly] at this

/-- The hypotheses of p.212's spec, discharged at a log level. -/
theorem cancel_hyps (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (c : Poly (Lvl n)) (m : ℤ) (hm : 0 ≤ m) (β : Lvl n) (ia : Option (Poly (Lvl n)))
    (hia : intAnsL T' (T'.D u / u) c m (logDerivX T' β) = some ia) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (∀ z, logDerivX T' β = .yes z → ia.map τ = none →
      ¬ ∃ p : (Lvl n)[X], (p = 0 ∨ (p.natDegree : ℤ) ≤ m) ∧
        (𝒟 (C (T'.D u / u))) p = C z * τ c) ∧
    (∀ z p, logDerivX T' β = .yes z → ia.map τ = some p →
      (p = 0 ∨ (p.natDegree : ℤ) ≤ m) ∧ (𝒟 (C (T'.D u / u))) p = C z * τ c) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  refine ⟨fun z hz hn => ?_, fun z p hz hp => ?_⟩
  · rw [hz] at hia
    have hi : ia = none := by simpa using hn
    subst hi
    have := intPolyPrim_no T' u hu hT' hreg _ m hm hia
    rwa [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly] at this
  · rw [hz] at hia
    obtain ⟨q, rfl, rfl⟩ : ∃ q, ia = some q ∧ τ q = p := by
      cases ia with
      | none => simp at hp
      | some q => exact ⟨q, rfl, by simpa using hp⟩
    obtain ⟨hdeg, hD⟩ := intPolyPrim_sol T' hT' hreg' _ _ m q hia
    refine ⟨?_, ?_⟩
    · rcases hdeg with h | h
      · left; rw [h, CompPoly.CPolynomial.toPoly_zero]
      · right; rwa [← CompPoly.CPolynomial.natDegree_toPoly]
    · have := congrArg τ hD
      rwa [Poly.toPoly_polyDM, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.C_toPoly] at this

theorem logD_no (hT' : T'.IsLogTower) (hreg' : IsRegularTower T') (β : Lvl n) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    logDerivX T' β = .no → ¬ IsLogDerivElt β := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro h
  have hcor := logDerivX_correct T' hT' hreg' β
  rw [h] at hcor; exact hcor

theorem termL_sol (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (h1 : RdeSpec T' rde) (b c : Poly (Lvl n)) (m : ℤ) (hm : 0 ≤ m) (q : Poly (Lvl n))
    (h : termL T' u hu rde b c m = .sol q) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (𝒟 (τ (CompPoly.CPolynomial.C (T'.D u / u)))) (τ q) + τ b * τ q = τ c := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  rw [CompPoly.CPolynomial.C_toPoly]
  unfold termL at h
  split_ifs at h with hb0 hbd
  · split at h
    · rename_i q' hq'
      cases h
      have hD := (intPolyPrim_sol T' hT' hreg' _ c m q hq').2
      have := congrArg τ hD
      rw [Poly.toPoly_polyDM, CompPoly.CPolynomial.C_toPoly] at this
      rw [this, hb0, CompPoly.CPolynomial.toPoly_zero, zero_mul, add_zero]
    · cases h
    · cases h
  · split at h
    · cases h
    · rename_i ia hia
      have hspec := cancelPrimStage_spec (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0))
        (ia.map τ) (rdeOpt T' rde (b.coeff 0)) (τ c) m (logD_no T' hT' hreg' _)
        (fun _ => rdeOpt_none T' rde h1 _) (cancel_hyps T' u hu hT' hreg c m hm _ ia hia).1
      have hag := cancelPrimStageX_agree (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0)) ia
        (rdeOpt T' rde (b.coeff 0)) c m
      generalize cancelPrimStageX (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0)) ia
        (rdeOpt T' rde (b.coeff 0)) c m = X at h hag
      cases X with
      | sol q' =>
        cases h
        rw [← hag] at hspec
        simp only [solOutMap] at hspec
        rw [tau_deg0 hbd]
        exact hspec.2
      | no => cases h
      | reject => cases h
  · split at h
    · rename_i q' hq'
      cases h
      have hag := noCancel1T_agree (CompPoly.CPolynomial.C (T'.D u / u)) b c m
      rw [hq', Option.map_some, CompPoly.CPolynomial.C_toPoly] at hag
      have hb' : τ b ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
      have hs := (noCancel1_spec _ (τ b) (τ c) m hb' (Or.inr (by
        simp only [delta, natDegree_C]
        rw [← CompPoly.CPolynomial.natDegree_toPoly]
        omega))).1 _ hag.symm
      exact hs.2
    · cases h

theorem termL_no (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (h1 : RdeSpec T' rde) (b c : Poly (Lvl n)) (m : ℤ) (hm : 0 ≤ m)
    (h : termL T' u hu rde b c m = .no) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ¬ PolyRdeSolvable (τ (CompPoly.CPolynomial.C (T'.D u / u))) 1 (τ b) (τ c) m := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  rw [CompPoly.CPolynomial.C_toPoly]
  unfold termL at h
  split_ifs at h with hb0 hbd
  · split at h
    · cases h
    · rename_i hq'
      have := intPolyPrim_no T' u hu hT' hreg c m hm hq'
      rintro ⟨q, hq, hqe⟩
      apply this
      refine ⟨q, hq, ?_⟩
      rw [hb0, CompPoly.CPolynomial.toPoly_zero, zero_mul, add_zero, one_mul] at hqe
      exact hqe
    · cases h
  · split at h
    · cases h
    · rename_i ia hia
      have hspec := cancelPrimStage_spec (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0))
        (ia.map τ) (rdeOpt T' rde (b.coeff 0)) (τ c) m (logD_no T' hT' hreg' _)
        (fun _ => rdeOpt_none T' rde h1 _) (cancel_hyps T' u hu hT' hreg c m hm _ ia hia).1
      have hag := cancelPrimStageX_agree (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0)) ia
        (rdeOpt T' rde (b.coeff 0)) c m
      generalize cancelPrimStageX (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0)) ia
        (rdeOpt T' rde (b.coeff 0)) c m = X at h hag
      cases X with
      | no =>
        rw [← hag] at hspec
        simp only [solOutMap] at hspec
        rw [tau_deg0 hbd]
        exact hspec
      | sol q' => cases h
      | reject => cases h
  · split at h
    · cases h
    · rename_i hq'
      have hag := noCancel1T_agree (CompPoly.CPolynomial.C (T'.D u / u)) b c m
      rw [hq', Option.map_none, CompPoly.CPolynomial.C_toPoly] at hag
      have hb' : τ b ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
      exact (noCancel1_spec _ (τ b) (τ c) m hb' (Or.inr (by
        simp only [delta, natDegree_C]
        rw [← CompPoly.CPolynomial.natDegree_toPoly]
        omega))).2 hag.symm

theorem termL_ne_reject (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) (b c : Poly (Lvl n)) (m : ℤ) :
    termL T' u hu rde b c m ≠ .reject := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  unfold termL
  split_ifs with hb0 hbd
  · have := intPolyPrim_ne_none T' hT' hreg' (T'.D u / u) c m
    split
    · simp
    · simp
    · contradiction
  · split
    · rename_i hn; exact absurd hn (intAnsL_ne_none T' hT' hreg' _ c m _)
    · rename_i ia hia
      have hcor := logDerivX_correct T' hT' hreg' (b.coeff 0)
      have hnr := cancelPrimStage_ne_reject (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0))
        (ia.map τ) (rdeOpt T' rde (b.coeff 0)) (τ c) m
        (fun z hz => by rw [hz] at hcor; exact hcor)
        (cancel_hyps_sol T' u hT' hreg' c m _ ia hia)
        (fun γ s hs => rdeOpt_some T' rde h1 h2 _ γ s hs)
      have hag := cancelPrimStageX_agree (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0)) ia
        (rdeOpt T' rde (b.coeff 0)) c m
      generalize cancelPrimStageX (T'.D u / u) (b.coeff 0) (logDerivX T' (b.coeff 0)) ia
        (rdeOpt T' rde (b.coeff 0)) c m = X at hag
      cases X with
      | sol q => simp
      | no => simp
      | reject => exact absurd hag.symm hnr
  · split <;> simp

theorem termL_ne_undecided (b c : Poly (Lvl n)) (m : ℤ) (qs) :
    termL T' u hu rde b c m ≠ .undecided qs := by
  unfold termL
  split_ifs
  · split <;> simp
  · split
    · simp
    · split <;> simp
  · split <;> simp

end TermL
/-! ## `coreL`: everything after weak normalization -/

section CoreL

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0) (rde : Lvl n → Lvl n → RdeOutX T')

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "ι" => algebraMap (Lvl n)[X] (RatFunc (Lvl n))

lemma pm_idKL {K : Type} [Field K] [DecidableEq K] (p : Poly K) : pm (RingHom.id K) p = τ p := by
  simp [pm]

lemma rm_idKL {K : Type} [Field K] [DecidableEq K] (x : Frac K) :
    rm (RingHom.id K) x.1 = Frac.toRF x := by
  rw [rm_eq, pm_idKL, pm_idKL]; rfl

theorem toRF_DL (y : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    Frac.toRF (ofL ((T'.snoc (.log u hu)).D y)) =
      monomialDerivation (ι (C (T'.D u / u))) (Frac.toRF (ofL y)) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  show Frac.toRF (Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u)) (ofL y)) = _
  rw [Frac.toRF_derivation, Frac.tpRF, CompPoly.CPolynomial.C_toPoly, ← monomialDerivation_apply]

theorem toRF_ofP_DML (p : Poly (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    Frac.toRF (ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D u / u)) p)) =
      monomialDerivation (ι (C (T'.D u / u))) (ι (τ p)) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  rw [toRF_ofP, Poly.toPoly_polyDM, CompPoly.CPolynomial.C_toPoly,
    monomialDerivation_algebraMap_eq_implicitDeriv]

theorem hncL (hreg : IsRegularTower (T'.snoc (.log u hu))) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ModelNoNewConstants (C ((RingHom.id (Lvl n)) (T'.D u / u))) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have := OracleSpec.hnc_of_regular T' (.log u hu) hreg (CompPoly.CPolynomial.C (T'.D u / u)) (fun f => rfl)
  rwa [CompPoly.CPolynomial.C_toPoly] at this

/-- At a log level of a regular tower a special denominator is `1`. -/
theorem special_denom_log (hreg : IsRegularTower (T'.snoc (.log u hu))) {Q : RatFunc (Lvl n)}
    (h : letI : Differential (Lvl n) := ⟨T'.D⟩; HasSpecialDenom (C (T'.D u / u)) Q) :
    Q = ι Q.num := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hd : Q.denom = 1 := by
    by_contra hne
    have hu' : ¬ IsUnit Q.denom := fun hu' => hne ((RatFunc.monic_denom Q).isUnit_iff.mp hu')
    obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu' (RatFunc.denom_ne_zero Q)
    have hs : IsSpecialPoly (C (T'.D u / u)) p := h.of_dvd (RatFunc.denom_ne_zero Q) hpd
    apply OracleSpec.hN_log T' u hu hreg p hp
    rw [CompPoly.CPolynomial.C_toPoly]
    exact hs
  conv_lhs => rw [← RatFunc.num_div_denom Q, hd, map_one, div_one]

/-- The bound's first oracle answer is correct when asked. -/
theorem o1_correct (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (a b : Poly (Lvl n)) (ans1 : IntLimAns (Lvl n))
    (h : (if b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 then
      intLimOf T' (-b.leadingCoeff / a.leadingCoeff) (T'.D u / u) else some .no) = some ans1) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    τ b ≠ 0 → ((τ b).natDegree : ℤ) = (τ a).natDegree - 1 →
      ans1.Correct (-(τ b).leadingCoeff / (τ a).leadingCoeff) (T'.D u / u) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro hb hd
  rw [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.natDegree_toPoly] at hd
  have hb' : b ≠ 0 := fun h0 => hb (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  rw [if_pos ⟨hb', hd⟩] at h
  rw [← CompPoly.CPolynomial.leadingCoeff_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly]
  exact intLimOf_correct T' u hu hT' hreg _ ans1 h

theorem oL_correct (hT' : T'.IsLogTower) (hreg' : IsRegularTower T')
    (a b : Poly (Lvl n)) (ansL : LogDerivAns (Lvl n))
    (h : (if b ≠ 0 ∧ b.natDegree = a.natDegree then
      some (logDerivX T' (-b.leadingCoeff / a.leadingCoeff)) else some .no) = some ansL) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    τ b ≠ 0 → (τ b).natDegree = (τ a).natDegree →
      ansL.Correct (-(τ b).leadingCoeff / (τ a).leadingCoeff) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro hb hd
  rw [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.natDegree_toPoly] at hd
  have hb' : b ≠ 0 := fun h0 => hb (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  rw [if_pos ⟨hb', hd⟩, Option.some.injEq] at h
  rw [← CompPoly.CPolynomial.leadingCoeff_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly, ← h]
  exact logDerivX_correct T' hT' hreg' _

theorem o2_correct (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (a b : Poly (Lvl n)) (ansL : LogDerivAns (Lvl n)) (ans2 : IntLimAns (Lvl n))
    (h : letI : Differential (Lvl n) := ⟨T'.D⟩
      (match ansL with
        | .yes z =>
          if b ≠ 0 ∧ b.natDegree = a.natDegree then intLimOf T' (-(a * Poly.polyDM
            (CompPoly.CPolynomial.C (T'.D u / u)) (CompPoly.CPolynomial.C z) +
              b * CompPoly.CPolynomial.C z).leadingCoeff / (z * a.leadingCoeff)) (T'.D u / u)
          else some .no
        | .no => some .no) = some ans2) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    τ b ≠ 0 → (τ b).natDegree = (τ a).natDegree → ∀ z, ansL = .yes z →
      ans2.Correct (-(τ a * (Differential.implicitDeriv (C (T'.D u / u))) (C z) +
        τ b * C z).leadingCoeff / (z * (τ a).leadingCoeff)) (T'.D u / u) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro hb hd z hz
  subst hz
  rw [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.natDegree_toPoly] at hd
  have hb' : b ≠ 0 := fun h0 => hb (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  simp only at h
  rw [if_pos ⟨hb', hd⟩] at h
  have e : τ (a * Poly.polyDM (CompPoly.CPolynomial.C (T'.D u / u)) (CompPoly.CPolynomial.C z) +
      b * CompPoly.CPolynomial.C z) =
      τ a * (Differential.implicitDeriv (C (T'.D u / u))) (C z) + τ b * C z := by
    rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul, Poly.toPoly_polyDM, CompPoly.CPolynomial.C_toPoly,
      CompPoly.CPolynomial.C_toPoly]
  rw [← e, ← CompPoly.CPolynomial.leadingCoeff_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly]
  exact intLimOf_correct T' u hu hT' hreg _ ans2 h

theorem hD_idKL {K : Type} [Field K] [Differential K] :
    ∀ x : K, (RingHom.id K) x′ = ((RingHom.id K) x)′ := fun _ => rfl

/-- **`coreL` is correct**: its `no` is a correct "no" for any `q₀ ≠ 0` and witness, and it never
answers `err` when the witness passes its check. -/
theorem coreL_spec (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) (f g : Lvl (n + 1)) (q₀ : Poly (Lvl n))
    (W : WeakNormEvX (Lvl n)) (hq₀ : q₀ ≠ 0) :
    (coreL T' u hu rde f g q₀ W = .no → ¬ ∃ y : Lvl (n + 1), (T'.snoc (.log u hu)).D y + f * y = g) ∧
    (letI : Differential (Lvl n) := ⟨T'.D⟩;
      W.check (CompPoly.CPolynomial.C (T'.D u / u)) (ofL f -
        ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D u / u)) q₀) / ofP q₀) = true →
      coreL T' u hu rde f g q₀ W ≠ .err) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  have hη₀ := not_deriv_eta T' u hu hreg
  unfold coreL
  dsimp only
  set η₀ := T'.D u / u with hη₀def
  set tp : Poly (Lvl n) := CompPoly.CPolynomial.C η₀ with htp
  set ηL : (Lvl n)[X] := C η₀ with hηL
  have htpL : τ tp = ηL := CompPoly.CPolynomial.C_toPoly _
  set fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀ with hfb
  set gb : Frac (Lvl n) := ofP q₀ * ofL g with hgb
  set nd := ndWitG tp (splitWit tp) fb gb with hnd
  have hNc : nd.check tp fb gb = true :=
    ndWitG_check_prim (RingHom.id (Lvl n)) hD_idKL η₀ (hncL T' u hu hreg) fb gb
  have hMd := NormalDenomEvX.check_map (RingHom.id (Lvl n)) hD_idKL _ fb gb nd hNc
  rw [pm_idKL, htpL, rm_idKL, rm_idKL] at hMd
  have hq₀' : τ q₀ ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hρfb : Frac.toRF fb = Frac.toRF (ofL f) -
      monomialDerivation (ι ηL) (ι (τ q₀)) / ι (τ q₀) := by
    rw [hfb, Frac.toRF_sub, Frac.toRF_div, toRF_ofP_DML, toRF_ofP]
  have hρgb : Frac.toRF gb = ι (τ q₀) * Frac.toRF (ofL g) := by
    rw [hgb, Frac.toRF_mul, toRF_ofP]
  have hsolv : (∃ y : Lvl (n + 1), (T'.snoc (.log u hu)).D y + f * y = g) →
      RdeSolvable ηL (Frac.toRF fb) (Frac.toRF gb) := by
    rintro ⟨y, hy⟩
    rw [hρfb, hρgb]
    refine (weakNorm_iff ηL _ _ _ hq₀').mp ⟨Frac.toRF (ofL y), ?_⟩
    have h1 : ofL ((T'.snoc (.log u hu)).D y) + ofL f * ofL y = ofL g := hy
    have h2 := congrArg Frac.toRF h1
    rw [Frac.toRF_add, Frac.toRF_mul, toRF_DL] at h2
    exact h2
  have hh0 : τ nd.h ≠ 0 := by
    have := (NormalDenomEv.h_ne_zero hMd).1
    change pm (RingHom.id (Lvl n)) nd.h ≠ 0 at this
    rwa [pm_idKL] at this
  by_cases hWc : WeakNormEvX.check tp fb W = true
  swap
  · rw [Bool.eq_false_iff.mpr hWc]
    constructor <;> simp
  rw [hWc, if_neg (by decide), hNc, if_neg (by decide)]
  have hwn : IsWeaklyNormalized ηL (Frac.toRF fb) := by
    have := weakNormCheck_sound _ _ _ (WeakNormEvX.check_map (RingHom.id (Lvl n)) hD_idKL _ fb W hWc)
    rwa [pm_idKL, htpL, rm_idKL] at this
  have hen0 : nd.se.dn ≠ 0 := gb.1.den_ne_zero
  have hdn0 : nd.sd.dn ≠ 0 := fb.1.den_ne_zero
  have hdn0' : τ nd.sd.dn ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hen0' : τ nd.se.dn ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hιd : ι (τ nd.sd.dn) ≠ 0 := RatFunc.algebraMap_ne_zero hdn0'
  have hιe : ι (τ nd.se.dn) ≠ 0 := RatFunc.algebraMap_ne_zero hen0'
  have hιh : ι (τ nd.h) ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  have hιq : ι (τ q₀) ≠ 0 := RatFunc.algebraMap_ne_zero hq₀'
  by_cases hmod : (nd.sd.dn * nd.h ^ 2).modU nd.se.dn ≠ 0
  · rw [if_pos hmod]
    refine ⟨fun _ hs => ?_, fun _ h => by cases h⟩
    apply normalDenom_no ηL _ _ hwn _ hMd _ (hsolv hs)
    show ¬ pm (RingHom.id (Lvl n)) nd.se.dn ∣
      pm (RingHom.id (Lvl n)) nd.sd.dn * pm (RingHom.id (Lvl n)) nd.h ^ 2
    rw [pm_idKL, pm_idKL, pm_idKL, ← CompPoly.CPolynomial.toPoly_pow,
      ← CompPoly.CPolynomial.toPoly_mul]
    intro hd
    apply hmod
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.modU_toPoly _ _ hen0, CompPoly.CPolynomial.toPoly_zero]
    exact EuclideanDomain.mod_eq_zero.mpr hd
  rw [if_neg hmod]
  push Not at hmod
  have hdvd : τ nd.se.dn ∣ τ (nd.sd.dn * nd.h ^ 2) := by
    apply EuclideanDomain.mod_eq_zero.mp
    rw [← CompPoly.CPolynomial.modU_toPoly _ _ hen0, hmod, CompPoly.CPolynomial.toPoly_zero]
  obtain ⟨k, hk⟩ := hdvd
  have hfbe : Frac.toRF fb = ι (τ fb.1.num) / ι (τ nd.sd.dn) := OracleSpec.toRF_eq_div fb
  have hgbe : Frac.toRF gb = ι (τ gb.1.num) / ι (τ nd.se.dn) := OracleSpec.toRF_eq_div gb
  have hBp : Frac.toRF (ofP (nd.sd.dn * nd.h) * fb -
      ofP (nd.sd.dn * Poly.polyDM tp nd.h)) =
      ι (τ nd.h * τ fb.1.num - τ nd.sd.dn * τ (Poly.polyDM tp nd.h)) := by
    rw [Frac.toRF_sub, Frac.toRF_mul, toRF_ofP, toRF_ofP, hfbe, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul]
    simp only [map_sub, map_mul]
    field_simp
  have hCp : Frac.toRF (ofP (nd.sd.dn * nd.h ^ 2) * gb) = ι (k * τ gb.1.num) := by
    rw [Frac.toRF_mul, toRF_ofP, hk, hgbe]
    simp only [map_mul]
    field_simp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (OracleSpec.asPoly_isSome hBp)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (OracleSpec.asPoly_isSome hCp)
  rw [hb, hc]
  dsimp only
  have hρb : ι (τ b) = ι (τ nd.sd.dn * τ nd.h) * Frac.toRF fb -
      ι (τ nd.sd.dn * Differential.implicitDeriv ηL (τ nd.h)) := by
    have := congrArg Frac.toRF (OracleSpec.asPoly_spec hb)
    rw [toRF_ofP] at this
    rw [← this, Frac.toRF_sub, Frac.toRF_mul, toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul, Poly.toPoly_polyDM, htpL]
  have hρc : ι (τ c) = ι (τ nd.sd.dn * τ nd.h ^ 2) * Frac.toRF gb := by
    have := congrArg Frac.toRF (OracleSpec.asPoly_spec hc)
    rw [toRF_ofP] at this
    rw [← this, Frac.toRF_mul, toRF_ofP, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_pow]
  have hh0p : nd.h ≠ 0 := fun h0 => hh0 (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  have ha0 : nd.sd.dn * nd.h ≠ 0 := poly_mul_ne_zero hdn0 hh0p
  have hτa : τ (nd.sd.dn * nd.h) = τ nd.sd.dn * τ nd.h := CompPoly.CPolynomial.toPoly_mul _ _
  have hτa0 : τ (nd.sd.dn * nd.h) ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  split
  · rename_i ans1 ansL ho1 hoL
    split
    · rename_i ans2 ho2
      have hc1 := o1_correct T' u hu hT' hreg _ b ans1 ho1
      have hcL := oL_correct T' hT' hreg' _ b ansL hoL
      have hc2 := o2_correct T' u hu hT' hreg _ b ansL ans2 ho2
      set B := boundPrimX (nd.sd.dn * nd.h) b c.natDegree ans1 ansL ans2 with hB
      have hBm : B = boundPrim (τ (nd.sd.dn * nd.h)) (τ b) c.natDegree ans1 ansL ans2 :=
        boundPrimX_agree _ _ _ _ _ _
      have hsp := spdeLoop_sound' tp (termL T' u hu rde)
        (fun b c n q hn h => termL_sol T' u hu rde hT' hreg h1 b c n hn q h)
        (fun b c n hn h => termL_no T' u hu rde hT' hreg h1 b c n hn h)
        (B.toNat + 2) (nd.sd.dn * nd.h) b c B ha0
      have hnr := spdeLoop_ne_reject tp (termL T' u hu rde)
        (fun b c n => termL_ne_reject T' u hu rde hT' hreg h1 h2 b c n)
        (B.toNat + 2) (nd.sd.dn * nd.h) b c B ha0 le_rfl
      revert hsp hnr
      generalize spdeLoop tp (termL T' u hu rde) (B.toNat + 2) (nd.sd.dn * nd.h) b c B = o
      intro hsp hnr
      cases o with
      | sol q =>
        have heq := hsp.1 q rfl
        rw [htpL] at heq
        have hfin : (T'.snoc (.log u hu)).D (toL (ofP q / ofP nd.h / ofP q₀)) +
            f * toL (ofP q / ofP nd.h / ofP q₀) = g := by
          set z : RatFunc (Lvl n) := ι (τ q) / ι (τ nd.h) with hz
          set Q : RatFunc (Lvl n) := ι (τ q₀) with hQ
          have hιeq := congrArg ι heq
          rw [map_add, map_mul, map_mul, hτa, ← monomialDerivation_algebraMap_eq_implicitDeriv,
            hρb, hρc] at hιeq
          have hzh : z * ι (τ nd.h) = ι (τ q) := by rw [hz]; field_simp
          have hz1 : monomialDerivation (ι ηL) z + Frac.toRF fb * z = Frac.toRF gb := by
            rw [normalDenom_eq_iff ηL _ _ z hdn0' hh0, hzh]
            rw [map_mul] at hιeq ⊢
            linear_combination hιeq
          rw [hρfb, hρgb] at hz1
          have e2 : Frac.toRF (ofL (toL (ofP q / ofP nd.h / ofP q₀))) = z / Q := by
            show Frac.toRF (ofP q / ofP nd.h / ofP q₀) = _
            rw [Frac.toRF_div, Frac.toRF_div, toRF_ofP, toRF_ofP, toRF_ofP]
          have e1 : Frac.toRF (ofL ((T'.snoc (.log u hu)).D (toL (ofP q / ofP nd.h / ofP q₀)))) =
              monomialDerivation (ι ηL) (z / Q) :=
            (toRF_DL T' u hu _).trans (by rw [e2])
          suffices H : Frac.toRF (ofL ((T'.snoc (.log u hu)).D (toL (ofP q / ofP nd.h / ofP q₀))) +
              ofL f * ofL (toL (ofP q / ofP nd.h / ofP q₀))) = Frac.toRF (ofL g) from
            Frac.toRF_injective H
          rw [Frac.toRF_add, Frac.toRF_mul, e1, e2]
          rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hΔz : monomialDerivation (ι ηL) z = Q * Frac.toRF (ofL g) -
              (Frac.toRF (ofL f) - monomialDerivation (ι ηL) Q / Q) * z := by
            linear_combination hz1
          rw [hΔz]
          field_simp
          ring
        dsimp only
        rw [if_pos hfin]
        exact ⟨fun h => (by cases h), fun _ h => by cases h⟩
      | no =>
        refine ⟨fun _ hs => ?_, fun _ h => by cases h⟩
        obtain ⟨Q, hQs, hQ⟩ := (normalDenom_next ηL _ _ hwn _ hMd).mp (hsolv hs)
        change ι (pm (RingHom.id (Lvl n)) nd.sd.dn * pm (RingHom.id (Lvl n)) nd.h) * _ +
          (ι (pm (RingHom.id (Lvl n)) nd.sd.dn * pm (RingHom.id (Lvl n)) nd.h) * Frac.toRF fb -
            ι (pm (RingHom.id (Lvl n)) nd.sd.dn *
              Differential.implicitDeriv ηL (pm (RingHom.id (Lvl n)) nd.h))) * Q =
          ι (pm (RingHom.id (Lvl n)) nd.sd.dn * pm (RingHom.id (Lvl n)) nd.h ^ 2) *
            Frac.toRF gb at hQ
        simp only [pm_idKL] at hQ
        rw [← hρb, ← hρc, special_denom_log T' u hu hreg hQs,
          monomialDerivation_algebraMap_eq_implicitDeriv, ← map_mul, ← map_mul, ← map_add] at hQ
        have hQ' := (IsFractionRing.injective (Lvl n)[X] (RatFunc (Lvl n))) hQ
        apply hsp.2 rfl
        refine ⟨Q.num, ?_, ?_⟩
        · rw [hBm]
          exact boundPrim_sound η₀ hη₀ _ _ _ hτa0 c.natDegree
            (CompPoly.CPolynomial.natDegree_toPoly c).symm.le ans1 hc1 ansL hcL ans2 hc2 Q.num
            (by rw [hτa]; exact hQ')
        · rw [htpL, hτa]; exact hQ'
      | undecided qs => exact ⟨fun h => (by cases h), fun _ h => by cases h⟩
      | reject => exact absurd rfl hnr
    · rename_i ho2
      refine ⟨fun h => (by cases h), fun _ _ => ?_⟩
      revert ho2
      cases ansL with
      | yes z =>
        dsimp only
        split_ifs
        · exact intLimOf_ne_none T' hT' hreg' _ _
        · simp
      | no => simp
  · rename_i hne
    refine ⟨fun h => (by cases h), fun _ _ => ?_⟩
    obtain ⟨ans1, h1'⟩ : ∃ ans1, (if b ≠ 0 ∧ (b.natDegree : ℤ) = ((nd.sd.dn * nd.h).natDegree : ℤ) - 1 then
        intLimOf T' (-b.leadingCoeff / (nd.sd.dn * nd.h).leadingCoeff) η₀ else some .no) =
        some ans1 := by
      split_ifs
      · exact Option.ne_none_iff_exists'.mp (intLimOf_ne_none T' hT' hreg' _ _)
      · exact ⟨_, rfl⟩
    obtain ⟨ansL, hL'⟩ : ∃ ansL, (if b ≠ 0 ∧ b.natDegree = (nd.sd.dn * nd.h).natDegree then
        some (logDerivX T' (-b.leadingCoeff / (nd.sd.dn * nd.h).leadingCoeff)) else some .no) =
        some ansL := by
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    exact hne ans1 ansL h1' hL'

end CoreL
/-! ## `rdeLog`: assembly -/

section Assembly

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0) (rde : Lvl n → Lvl n → RdeOutX T')

/-- The weak-normalization check `rdeLog` performs first passes on `f`. -/
def WeakNormPassLog (f : Lvl (n + 1)) : Prop :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u)) (splitWit (CompPoly.CPolynomial.C (T'.D u / u)))
    (ofL f)).2.check (CompPoly.CPolynomial.C (T'.D u / u))
    (ofL f - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D u / u))
      (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
        (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofL f)).1) /
      ofP (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
        (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofL f)).1) = true

/-- **Weak-normalization totality at a log level** (Thm 6.1.1's producer always passes). -/
def WeakNormTotalLog : Prop := ∀ f : Lvl (n + 1), WeakNormPassLog T' u f

theorem q0_log_ne_zero (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
      (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofL f)).1 ≠ 0 :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  weakNormWitG_fst_ne_zero _ _ (fun _ hd => hd) _

/-- **`rdeLog` never cites a question** (any level-below oracle). -/
theorem rdeLog_noUndec' : NoUndec (T'.snoc (.log u hu)) (rdeLog T' u hu rde) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro f g qs h
  rw [rdeLog_eq_coreL] at h
  unfold coreL at h
  dsimp only at h
  split_ifs at h
  split at h
  · split at h
    · split at h
      · split at h
        · split_ifs at h
        · cases h
        · rename_i qs' hs
          exact spdeLoop_ne_undecided _ _ (termL_ne_undecided T' u hu rde) _ _ _ _ _ qs' hs
        · cases h
      · cases h
    · cases h
  · cases h

/-- **A `sol` of `rdeLog` solves the equation** (the final substitution check; any oracle). -/
theorem rdeLog_sol' (f g y : Lvl (n + 1)) (h : rdeLog T' u hu rde f g = .sol y) :
    (T'.snoc (.log u hu)).D y + f * y = g := by
  rw [rdeLog_eq_coreL] at h
  unfold coreL at h
  dsimp only at h
  split_ifs at h
  split at h
  · split at h
    · split at h
      · split at h
        · split_ifs at h with hc
          cases h; exact hc
        · cases h
        · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **`rdeLog`'s `no` is correct** (unconditionally, given the level-below spec). -/
theorem rdeLog_no (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) (f g : Lvl (n + 1))
    (h : rdeLog T' u hu rde f g = .no) :
    ¬ ∃ y : Lvl (n + 1), (T'.snoc (.log u hu)).D y + f * y = g := by
  rw [rdeLog_eq_coreL] at h
  exact (coreL_spec T' u hu rde hT' hreg h1 h2 f g _ _ (q0_log_ne_zero T' u f)).1 h

/-- **`rdeLog` never answers `err`** where weak normalization passes. -/
theorem rdeLog_ne_err (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) (f g : Lvl (n + 1))
    (hW : WeakNormPassLog T' u f) : rdeLog T' u hu rde f g ≠ .err := by
  rw [rdeLog_eq_coreL]
  exact (coreL_spec T' u hu rde hT' hreg h1 h2 f g _ _ (q0_log_ne_zero T' u f)).2 hW

/-- **`rdeLog_spec` from weak-normalization totality.** -/
theorem rdeLog_spec_of_weakNorm (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) (hW : WeakNormTotalLog T' u) :
    RdeSpec (T'.snoc (.log u hu)) (rdeLog T' u hu rde) ∧
      NoUndec (T'.snoc (.log u hu)) (rdeLog T' u hu rde) :=
  ⟨fun f g => ⟨rdeLog_ne_err T' u hu rde hT' hreg h1 h2 f g (hW f),
    fun y hy => rdeLog_sol' T' u hu rde f g y hy, rdeLog_no T' u hu rde hT' hreg h1 h2 f g,
    fun qs hqs => absurd hqs (rdeLog_noUndec' T' u hu rde f g qs)⟩, rdeLog_noUndec' T' u hu rde⟩

/-- **`derivLog_spec` from weak normalization at `f = 0`.** -/
theorem derivLog_spec_of (hT' : T'.IsLogTower) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) (hW0 : WeakNormPassLog T' u 0) :
    DerivSpec (T'.snoc (.log u hu)) (derivLog T' u hu rde) := by
  intro γ
  have hne := rdeLog_ne_err T' u hu rde hT' hreg h1 h2 0 γ hW0
  unfold derivLog
  generalize ho : rdeLog T' u hu rde 0 γ = o at hne
  cases o with
  | sol v =>
    show (T'.snoc (.log u hu)).D v = γ
    have := rdeLog_sol' T' u hu rde 0 γ v ho
    rwa [zero_mul, add_zero] at this
  | no =>
    show ¬ ∃ v, (T'.snoc (.log u hu)).D v = γ
    rintro ⟨v, hv⟩
    exact rdeLog_no T' u hu rde hT' hreg h1 h2 0 γ ho ⟨v, by rw [zero_mul, add_zero]; exact hv⟩
  | undecided qs => exact absurd ho (rdeLog_noUndec' T' u hu rde 0 γ qs)
  | err => exact absurd rfl hne

end Assembly
/-! ## Weak normalization at `f = 0` (for `derivLog`) -/

section WNZero

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "ι" => algebraMap K[X] (RatFunc K)

theorem frac_zero_numden : (0 : Frac K).1.num = 0 ∧ (0 : Frac K).1.den = 1 :=
  OracleSpec.num_den_eq_of_toRF (by
    rw [Frac.toRF_zero, CompPoly.CPolynomial.toPoly_zero, map_zero, zero_div])
    (by rw [CompPoly.CPolynomial.toPoly_zero, CompPoly.CPolynomial.toPoly_one]; exact isCoprime_zero_left.mpr isUnit_one)
    (by rw [CompPoly.CPolynomial.toPoly_one]; exact monic_one)

omit [CharZero K] [Differential K] [ToRat K] [FastResultant K] in
theorem gcdWit_one_left (b : Poly K) : (gcdWit 1 b).g = 1 ∧ (gcdWit 1 b).qa = 1 := by
  have hm := gcdWit_monic (1 : Poly K) b (Or.inl one_ne_zero)
  have hc := (gcdWit_check (1 : Poly K) b).1
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, -⟩, -⟩ := hc
  have h1' := congrArg τ h1
  rw [CompPoly.CPolynomial.toPoly_one, CompPoly.CPolynomial.toPoly_mul] at h1'
  have hu : IsUnit (τ (gcdWit 1 b).g) := isUnit_of_dvd_one ⟨_, h1'⟩
  have hmon : (τ (gcdWit 1 b).g).Monic := by
    rw [Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hm
  have hg : (gcdWit 1 b).g = 1 := CompPoly.CPolynomial.toPoly_injective (by
    rw [hmon.isUnit_iff.mp hu, CompPoly.CPolynomial.toPoly_one])
  refine ⟨hg, ?_⟩
  rw [hg, one_mul] at h1
  exact h1.symm

omit [ToRat K] in
theorem rtResultantF_zero_one (tp : Poly K) :
    rtResultantF (0 : Poly K) (Poly.polyDM tp 1) 1 = 1 := by
  rw [rtResultantF_eq, polyDM_one]
  apply CompPoly.CPolynomial.toPoly_injective
  rw [toPoly_rtResultantM' (τ tp) 0 0 1 (by
    rw [CompPoly.CPolynomial.toPoly_zero, CompPoly.CPolynomial.toPoly_one,
      Derivation.map_one_eq_zero])]
  rw [CompPoly.CPolynomial.toPoly_zero, CompPoly.CPolynomial.toPoly_one, monoRTResultant,
    Derivation.map_one_eq_zero]
  simp [Polynomial.resultant]

theorem wn0_fields (tp : Poly K) :
    let e := weakNormEvForG tp (splitWit tp) 0
    e.sp = splitWit tp 1 ∧ e.g1 = gcdWit 1 0 ∧ e.g2 = gcdWit 1 1 ∧ e.c = 1 ∧ e.a = 0 ∧ e.b = 0 ∧
      e.g2.qa = 1 ∧ e.res tp = 1 := by
  intro e
  obtain ⟨hnum, hden⟩ := frac_zero_numden (K := K)
  have hsp : e.sp = splitWit tp 1 := by
    show splitWit tp (0 : Frac K).1.den = _; rw [hden]
  have hdn : e.sp.dn = 1 := by rw [hsp]; rfl
  have hg1 : e.g1 = gcdWit 1 0 := by
    show gcdWit e.sp.dn (Poly.polyDM tp e.sp.dn) = _; rw [hdn, polyDM_one]
  have hg2 : e.g2 = gcdWit 1 1 := by
    show gcdWit e.g1.qa e.g1.g = _
    rw [hg1, (gcdWit_one_left 0).1, (gcdWit_one_left 0).2]
  have hd1 : e.g2.qa = 1 := by rw [hg2]; exact (gcdWit_one_left 1).2
  have hc : e.c = 1 := by
    show CompPoly.CPolynomial.divR (0 : Frac K).1.den e.g2.qa = 1
    rw [hden, hd1]
    apply CompPoly.CPolynomial.toPoly_injective
    rw [toPoly_divR, CompPoly.CPolynomial.toPoly_one, EuclideanDomain.div_one]
  have ha : e.a = 0 := by
    show CompPoly.CPolynomial.modU ((gcdWit e.c e.g2.qa).s * (0 : Frac K).1.num) e.g2.qa = 0
    rw [hnum, hd1, mul_zero]
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.modU_toPoly _ _ one_ne_zero, CompPoly.CPolynomial.toPoly_zero,
      EuclideanDomain.zero_mod]
  have hb : e.b = 0 := by
    show CompPoly.CPolynomial.divR ((0 : Frac K).1.num - e.a * e.c) e.g2.qa = 0
    rw [hnum, ha, zero_mul, sub_zero]
    apply CompPoly.CPolynomial.toPoly_injective
    rw [toPoly_divR, CompPoly.CPolynomial.toPoly_zero, EuclideanDomain.zero_div]
  have hres : e.res tp = 1 := by
    show rtResultantF e.a (Poly.polyDM tp e.g2.qa) e.g2.qa = 1
    rw [ha, hd1, rtResultantF_zero_one]
  exact ⟨hsp, hg1, hg2, hc, ha, hb, hd1, hres⟩

theorem wn0_r0 (hL : OracleSpec.ToRatLawful K) (tp : Poly K) :
    (weakNormEvForG tp (splitWit tp) 0).r₀ = 1 ∧
      (weakNormEvForG tp (splitWit tp) 0).rs = gcdWit 1 (CompPoly.CPolynomial.derivative 1) := by
  obtain ⟨-, -, -, -, -, -, -, hres⟩ := wn0_fields (K := K) tp
  set e := weakNormEvForG tp (splitWit tp) 0
  have hrs : e.rs = gcdWit 1 (CompPoly.CPolynomial.derivative 1) := by
    show gcdWit (e.res tp) (CompPoly.CPolynomial.derivative (e.res tp)) = _
    rw [hres]
  refine ⟨?_, hrs⟩
  have hqa : e.rs.qa = 1 := by rw [hrs]; exact (gcdWit_one_left _).2
  show (readMonic (gcdWit e.rs.qa (dz e.rs.qa)).g).getD 1 = 1
  rw [hqa, (gcdWit_one_left _).1]
  obtain ⟨Rm, hRm, hτ⟩ := OracleSpec.readMonic_of_rat hL (1 : Poly K) 1 (by
    rw [CompPoly.CPolynomial.toPoly_one, Polynomial.map_one, mul_one,
      CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_one,
      leadingCoeff_one, inv_one, map_one])
  rw [hRm, Option.getD_some]
  exact CompPoly.CPolynomial.toPoly_injective (by rw [hτ, CompPoly.CPolynomial.toPoly_one])

theorem wn0_fst (hL : OracleSpec.ToRatLawful K) (tp : Poly K) :
    weakNormWitG tp (splitWit tp) 0 = (1, weakNormEvForG tp (splitWit tp) 0) := by
  have hr := (wn0_r0 hL tp).1
  unfold weakNormWitG
  dsimp only
  rw [if_pos]
  rw [hr]
  decide +kernel

theorem wn0_check (hL : OracleSpec.ToRatLawful K) (η₀ : K)
    (hnc : ModelNoNewConstants (C ((RingHom.id K) η₀))) :
    (weakNormEvForG (CompPoly.CPolynomial.C η₀) (splitWit (CompPoly.CPolynomial.C η₀)) 0).check
      (CompPoly.CPolynomial.C η₀) 0 = true := by
  set tp : Poly K := CompPoly.CPolynomial.C η₀
  obtain ⟨hnum, hden⟩ := frac_zero_numden (K := K)
  obtain ⟨hsp, -, -, hc, ha, hb, hd1, -⟩ := wn0_fields (K := K) tp
  obtain ⟨hr0, hrs⟩ := wn0_r0 hL tp
  set e := weakNormEvForG tp (splitWit tp) 0
  have hqa : e.rs.qa = 1 := by rw [hrs]; exact (gcdWit_one_left _).2
  simp only [WeakNormEvX.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, (gcdWit_check _ _).1⟩, (gcdWit_check _ _).1⟩, ?_⟩, ?_⟩, (gcdWit_check _ _).1⟩, ?_⟩, ?_⟩
  · rw [hsp, hden]
    exact splitWit_check (RingHom.id K) hD_idKL η₀ hnc 1 one_ne_zero
  · rw [hden, hd1, hc, mul_one]
  · rw [hnum, ha, hb]; simp
  · have hbz := (gcdWit_check e.rs.qa (dz e.rs.qa)).1
    simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hbz
    obtain ⟨-, hbez⟩ := hbz
    rw [hr0]
    show toK K 1 = (gcdWit e.rs.qa (dz e.rs.qa)).s * e.rs.qa +
      (gcdWit e.rs.qa (dz e.rs.qa)).t * dz e.rs.qa
    rw [hbez, hqa, (gcdWit_one_left _).1]
    exact map_one (CompPoly.CPolynomial.mapRingHom (Rat.castHom K))
  · rw [hr0]; decide +kernel

end WNZero

/-- **Weak normalization passes at `f = 0`** at a log level of a regular tower. -/
theorem weakNormPassLog_zero {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) : WeakNormPassLog T' u 0 := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  unfold WeakNormPassLog
  show (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u)) (splitWit (CompPoly.CPolynomial.C (T'.D u / u)))
    (0 : Frac (Lvl n))).2.check (CompPoly.CPolynomial.C (T'.D u / u))
    ((0 : Frac (Lvl n)) - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D u / u))
      (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
        (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) 0).1) /
      ofP (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
        (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) 0).1) = true
  rw [wn0_fst (OracleSpec.lvlToRat_lawful n), polyDM_one, OracleSpec.ofP_zero', zero_div, sub_zero]
  exact wn0_check (OracleSpec.lvlToRat_lawful n) _ (hncL T' u hu hreg)
/-! ## The statements (verbatim from `W2.lean`) -/

theorem derivLog_spec {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0) (hT' : T'.IsLogTower)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) (rde : Lvl n → Lvl n → RdeOutX T')
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) :
    DerivSpec (T'.snoc (.log u hu)) (derivLog T' u hu rde) :=
  derivLog_spec_of T' u hu rde hT' hreg h1 h2 (weakNormPassLog_zero T' u hu hreg)

/-- `rdeLog_spec` (verbatim statement) **given weak-normalization totality at the level**; the
unconditional statement needs `WeakNormTotalLog T' u` (Thm 6.1.1's producer always passes). -/
theorem rdeLog_spec_of_wn {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0) (hT' : T'.IsLogTower)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) (rde : Lvl n → Lvl n → RdeOutX T')
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) (hW : WeakNormTotalLog T' u) :
    RdeSpec (T'.snoc (.log u hu)) (rdeLog T' u hu rde) ∧
      NoUndec (T'.snoc (.log u hu)) (rdeLog T' u hu rde) :=
  rdeLog_spec_of_weakNorm T' u hu rde hT' hreg h1 h2 hW

end Risch.Exp



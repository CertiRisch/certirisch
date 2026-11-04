import Risch.Exp.Spec.DriverDefs
import Risch.Exp.Spec.LogLevelSpec
import Risch.Exp.Spec.OracleNo
import Risch.Run.IntCheck
import Risch.Run.RunTotal

/-!
# P11a item (3): the RDE driver and the derivative oracle at `ℚ(x)`

* `derivBase_spec`: `derivX Tower.base` is correct (unconditional);
* `rdeBase_sol`, `rdeBase_no`, `rdeBase_noUndec` (unconditional), and
  `rdeBase_spec_of_weakNorm`: `RdeSpec` given `WeakNormTotalBase` (the weak-normalization
  producer's check always passes; Thm 6.1.1 totality, proved separately).
* Generic helpers reused at the other levels: `spdeLoop_sound`, `spdeLoop_ne_reject`,
  `spdeLoop_ne_undecided`, `spdeWit_check`, `noCancel1T_agree`, `ndWitG_check_prim`,
  `weakNormWitG_fst_ne_zero`, `hermite_den_one_of_deriv`.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

section Model

variable {k : Type*} [Field k] [Differential k] [CharZero k]

open WithZero

/-- **A simple part that is a derivative up to a reduced element is a polynomial**: if
`Δw = h + r` with `h` simple (normal denominator) and `r` reduced, then `den h = 1`. -/
theorem denom_eq_one_of_deriv_eq_simple_add_reduced (η : k[X]) {h r w : RatFunc k}
    (hs : IsSimpleElt η h) (hr : IsReducedElt η r)
    (he : monomialDerivation (algebraMap k[X] (RatFunc k) η) w = h + r) : h.denom = 1 := by
  by_contra hne
  have hnu : ¬ IsUnit h.denom := fun hu => hne ((RatFunc.monic_denom h).eq_one_of_isUnit hu)
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (RatFunc.denom_ne_zero h)
  have hsq : Squarefree h.denom := squarefree_of_isNormalPoly hs
  obtain ⟨w', hw'⟩ := hpd
  have hpw : ¬ p ∣ w' := fun ⟨y, hy⟩ =>
    hp.not_isUnit (hsq p ⟨y, by rw [hw', hy, mul_assoc]⟩)
  have hn : ¬ p ∣ Differential.implicitDeriv η p := by
    intro hdvd
    apply hp.not_isUnit
    refine hs.isUnit_of_dvd' (hw' ▸ dvd_mul_right p w') ?_
    rw [hw', implicitDeriv_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hdvd _)
  have hpn : IsNormalPoly η p := by
    refine (EuclideanDomain.dvd_or_coprime p _ hp).resolve_left hn
  have e1 : (exp (1 : ℤ) : ℤᵐ⁰) = (exp (-1 : ℤ))⁻¹ := by rw [← exp_neg, neg_neg]
  have h1 : (1 : ℤᵐ⁰) ≤ exp 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by norm_num)
  have hh : valuationAt hp h ≤ exp 1 := by
    conv_lhs => rw [← RatFunc.num_div_denom h]
    rw [map_div₀, hw', map_mul, map_mul, valuation_algebraMap_self hp,
      (valuation_algebraMap_eq_one_iff hp w').mpr hpw, mul_one, e1, div_eq_mul_inv]
    calc valuationAt hp (algebraMap k[X] (RatFunc k) h.num) * (exp (-1 : ℤ))⁻¹
        ≤ 1 * (exp (-1 : ℤ))⁻¹ := by gcongr; exact valuation_algebraMap_le_one hp _
      _ = _ := one_mul _
  have hrv : valuationAt hp r ≤ 1 :=
    (valuation_le_one_iff hp r).mpr (not_dvd_denom_of_isReducedElt hp hpn hr)
  have hDw : valuationAt hp (monomialDerivation (algebraMap k[X] (RatFunc k) η) w) ≤ exp 1 := by
    rw [he]
    exact (Valuation.map_add _ _ _).trans (max_le hh (hrv.trans h1))
  have hDw1 := valuation_deriv_le_one hp η (valuation_le_one_of_deriv_le η hp hn hDw)
  have hh1 : valuationAt hp h ≤ 1 := by
    have : h = monomialDerivation (algebraMap k[X] (RatFunc k) η) w - r := by rw [he]; ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le hDw1 hrv)
  exact (valuation_le_one_iff hp h).mp hh1 (hw' ▸ dvd_mul_right p w')

end Model

/-! ## The base log stage on a derivative -/

/-- **Hermite's simple part of a derivative is a polynomial** (any `Dt = tp`): if
`f = Dw`, the simple part of `hermiteReduceM tp f` has denominator `1`. -/
theorem hermite_den_one_of_deriv {K : Type} [Field K] [DecidableEq K] [Differential K] [CharZero K]
    (tp : Poly K) (f w : Frac K) (hw : Frac.derivation tp w = f) :
    (RatFn.hermiteReduceM tp f.1).2.1.den = 1 := by
  have hspec := RatFn.hermiteReduceM_spec tp f.1
  have hred := (RatFn.hermiteReduceM_isReduced tp f.1).2.1
  generalize RatFn.hermiteReduceM tp f.1 = ghr at hspec hred ⊢
  obtain ⟨g, h, r⟩ := ghr
  obtain ⟨hf, hs, hr, -⟩ := hspec
  have hD : Frac.toRF f = monomialDeriv (Frac.tpRF tp) (Frac.toRF w) := by
    rw [← hw]; exact Frac.toRF_derivation tp w
  have he : monomialDerivation (algebraMap (Polynomial K) (RatFunc K) (CompPoly.CPolynomial.toPoly tp))
      (Frac.toRF w - g.toRatFunc) = h.toRatFunc + r.toRatFunc := by
    rw [map_sub, monomialDerivation_apply]
    change monomialDeriv (Frac.tpRF tp) (Frac.toRF w) - _ = _
    rw [← hD]
    change f.1.toRatFunc - _ = _
    rw [hf]; ring
  have h1 := denom_eq_one_of_deriv_eq_simple_add_reduced _ hs hr he
  rw [denom_toRatFunc_of_isReduced _ hred] at h1
  apply CompPoly.CPolynomial.toPoly_injective
  rw [h1, CompPoly.CPolynomial.toPoly_one]

section BaseLog

lemma rtResultantF_triv : rtResultantF (0 : Poly ℚ) 0 1 = 1 := by decide +kernel
lemma readMonic_one_rat : readMonic (1 : Poly ℚ) = some 1 := by decide +kernel
lemma sqfreeQ_one : sqfreeQ (1 : Poly ℚ) = 1 := by decide +kernel
lemma fastRationalRoots_one : Poly.fastRationalRoots (1 : Poly ℚ) = [] := by decide +kernel
lemma restQ_one_natDegree : (restQ (1 : Poly ℚ)).natDegree = 0 := by decide +kernel

lemma modU_one_right (p : Poly ℚ) : CompPoly.CPolynomial.modU p 1 = 0 := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [CompPoly.CPolynomial.modU_toPoly _ _ one_ne_zero, CompPoly.CPolynomial.toPoly_one,
    EuclideanDomain.mod_one, CompPoly.CPolynomial.toPoly_zero]

variable [Differential ℚ]

lemma logPartF_triv (Rs : Poly ℚ → List (Poly ℚ)) :
    logPartF (1 : ℚ) Rs 0 0 1 (rtResultantF 0 0 1) = some ([], []) := by
  unfold logPartF
  rw [rtResultantF_triv, readMonic_one_rat]
  simp only [sqfreeQ_one, fastRationalRoots_one, restQ_one_natDegree, List.map_nil, ite_true]

lemma logPartB_triv (Rs : Poly ℚ → List (Poly ℚ)) :
    logPartB (1 : ℚ) Rs 0 0 1 (rtResultantF 0 0 1) = some ([], []) := by
  unfold logPartB
  rw [rtResultantF_triv, readMonic_one_rat]
  simp only [sqfreeQ_one, fastRationalRoots_one, restQ_one_natDegree, List.map_nil, ite_true]

/-- **The base log stage on a derivative has no logs and no root sums.** -/
theorem logStageB_base_of_deriv (Rs : Poly ℚ → List (Poly ℚ)) (f w : Frac ℚ)
    (hw : Frac.derivation (CompPoly.CPolynomial.C (1 : ℚ)) w = f) {v₀ : Frac ℚ}
    {logs : List (ℚ × Frac ℚ)} {roots : List (RootSumG (Frac ℚ))} {p : Poly ℚ}
    (h : logStageB (1 : ℚ) Rs f = .ok v₀ logs roots p) : logs = [] ∧ roots = [] := by
  have hd := hermite_den_one_of_deriv _ f w hw
  have hI : logInputs (1 : ℚ) f = (0, 0, 1, rtResultantF 0 0 1) := by
    unfold logInputs logInputsH residueInputsX
    simp only [hd, modU_one_right, polyDM_one]
  rw [logStageB_eq, hI] at h
  simp only [CompPoly.CPolynomial.natDegree_one, lt_irrefl, false_and, ite_false] at h
  split at h
  · rename_i r hF
    unfold logStageFast logStageFastH at hF
    rw [hI] at hF
    simp only [logPartF_triv] at hF
    repeat' split at hF
    all_goals first
      | (cases hF; done)
      | (cases hF; cases h; exact ⟨rfl, rfl⟩)
  · unfold logStageTail logStageTailH at h
    rw [hI] at h
    simp only [logPartB_triv] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨rfl, rfl⟩)

end BaseLog

/-- `baseRun` always answers `int` (`logStage_base_ok`). -/
theorem baseRun_eq_int (γ : Frac ℚ) : ∃ v logs roots, baseRun γ = .int v logs roots := by
  obtain ⟨herr, hno⟩ := logStage_base_ok γ (fun R => [R])
  let _ : Differential ℚ := ⟨0⟩
  unfold baseRun
  change logStage (1 : ℚ) γ ≠ _ at herr hno
  cases h : logStage (1 : ℚ) γ with
  | ok v₀ logs roots p => exact ⟨_, _, _, rfl⟩
  | no => exact absurd h hno
  | err => exact absurd h herr

theorem derivBase_spec : DerivSpec Tower.base (derivX Tower.base) := by
  intro γ
  let _ : Differential ℚ := ⟨0⟩
  obtain ⟨v, logs, roots, hrun⟩ := baseRun_eq_int γ
  obtain ⟨v₀, p, hs, hv⟩ := baseRun_int γ hrun
  change (match baseRun γ with
      | .int v [] [] => (Ans3.some v : Ans3 (Lvl 0) (PLDQ Tower.base))
      | .int _ _ _ => .none
      | _ => .some 0).Spec PLDQ.Holds (fun v => Tower.base.D v = γ) (∃ v : Lvl 0, Tower.base.D v = γ)
  rw [hrun]
  by_cases hlr : logs = [] ∧ roots = []
  · obtain ⟨rfl, rfl⟩ := hlr
    simp only [Ans3.Spec]
    have he := logStage_ok_eq_int (1 : ℚ) γ hs _ (deriv_polyIntQ p)
    simp only [List.map_nil, List.sum_nil, add_zero] at he
    rw [hv]
    exact he.symm
  · have hnone : (match Run.RunResG.int v logs roots with
        | .int v [] [] => (Ans3.some v : Ans3 (Lvl 0) (PLDQ Tower.base))
        | .int _ _ _ => .none
        | _ => .some 0) = .none := by
      rcases logs with _ | ⟨a, logs⟩ <;> rcases roots with _ | ⟨b, roots⟩ <;> simp_all
    rw [hnone]
    rintro ⟨w, hw⟩
    exact hlr (logStageB_base_of_deriv (fun R => [R]) γ w hw hs)

/-! ## `rdeBase`: no questions, and a `sol` is checked -/

section Spde

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}

/-- **SPDE cites no question unless its terminal stage does** (generic in `K`, `tp`). -/
theorem spdeLoop_ne_undecided (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (hterm : ∀ b c n qs, term b c n ≠ .undecided qs) :
    ∀ fuel a b c n qs, spdeLoop tp term fuel a b c n ≠ .undecided qs := by
  intro fuel
  induction fuel with
  | zero => intro a b c n qs h; simp [spdeLoop] at h
  | succ fuel ih =>
    intro a b c n qs h
    simp only [spdeLoop] at h
    split_ifs at h
    all_goals first
      | (cases h; done)
      | exact hterm _ _ _ _ h
      | skip
    revert h
    generalize hs : spdeLoop tp term fuel _ _ _ _ = o
    intro h
    cases o with
    | sol q => cases h
    | no => cases h
    | undecided qs' => cases h; exact ih _ _ _ _ _ hs
    | reject => cases h
end Spde

theorem rdeBase_noUndec : NoUndec Tower.base rdeBase := by
  intro f g qs h
  unfold rdeBase at h
  simp only at h
  split_ifs at h
  split at h
  · split at h
    · split_ifs at h
    · cases h
    · rename_i qs' hq
      refine spdeLoop_ne_undecided _ _ ?_ _ _ _ _ _ _ hq
      intro b c n qs h'
      split_ifs at h' <;> first | cases h' | (split at h'; all_goals cases h')
    · cases h
  · cases h

theorem rdeBase_sol (f g y : Lvl 0) (h : rdeBase f g = .sol y) : Tower.base.D y + f * y = g := by
  unfold rdeBase at h
  simp only at h
  split_ifs at h
  split at h
  · split at h
    · split_ifs at h with hc
      cases h; exact hc
    · cases h
    · cases h
    · cases h
  · cases h

section SpdeTotal

variable {K : Type} [Field K] [DecidableEq K]

local notation "τ" => CompPoly.CPolynomial.toPoly

/-- **The SPDE witness producer passes its check** whenever `a ≠ 0` and `g ∣ c` (as
`c = g·qc`, the condition `spdeLoop` tests before the check). Generic in `K`. -/
theorem spdeWit_check (a b c : Poly K) (ha : a ≠ 0)
    (hc : c = (spdeWit a b c).g.g * (spdeWit a b c).qc) : (spdeWit a b c).check a b c = true := by
  have hg := (gcdWit_check a b).1
  set e := spdeWit a b c with he
  have hge : e.g = gcdWit a b := rfl
  have hqc : e.qc = CompPoly.CPolynomial.divR c (gcdWit a b).g := rfl
  have hr : e.r = CompPoly.CPolynomial.modU ((gcdWit a b).t * e.qc) (gcdWit a b).qa := rfl
  have hz : e.z = CompPoly.CPolynomial.divR (e.qc - (gcdWit a b).qb * e.r) (gcdWit a b).qa := rfl
  have hg' := hg
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hg'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg'
  set G := gcdWit a b
  have hG0 : G.g ≠ 0 := by rintro h0; rw [h0, zero_mul] at h1; exact ha h1
  have hqa0 : G.qa ≠ 0 := by rintro h0; rw [h0, mul_zero] at h1; exact ha h1
  have hqa0' : τ G.qa ≠ 0 := by
    rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hG0' : τ G.g ≠ 0 := by
    rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hb' : τ G.s * τ G.qa + τ G.t * τ G.qb = 1 := by
    have e3 := congrArg τ h3
    have e1 := congrArg τ h1
    have e2 := congrArg τ h2
    simp only [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul] at e1 e2 e3
    apply mul_left_cancel₀ hG0'
    linear_combination e3 - τ G.s * e1 - τ G.t * e2
  have hrτ : τ e.r = τ (G.t * e.qc) % τ G.qa := by
    rw [hr, CompPoly.CPolynomial.modU_toPoly _ _ hqa0]
  have hdvd : τ G.qa ∣ τ (e.qc - G.qb * e.r) := by
    refine ⟨τ e.qc * τ G.s + τ G.qb * (τ (G.t * e.qc) / τ G.qa), ?_⟩
    have hdm := EuclideanDomain.div_add_mod (τ (G.t * e.qc)) (τ G.qa)
    rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul, hrτ]
    rw [CompPoly.CPolynomial.toPoly_mul] at hdm ⊢
    have : τ G.t * τ e.qc % τ G.qa = τ G.t * τ e.qc - τ G.qa * (τ G.t * τ e.qc / τ G.qa) := by
      linear_combination hdm
    rw [this]
    linear_combination (-(τ e.qc)) * hb'
  have hz' : e.qc = G.qa * e.z + G.qb * e.r := by
    have := eq_mul_divR_of_dvd hdvd
    rw [hz]
    calc e.qc = (e.qc - G.qb * e.r) + G.qb * e.r := by ring
      _ = _ := by rw [← this]
  have hdeg : e.r = 0 ∨ e.r.natDegree < G.qa.natDegree := by
    by_cases hd : G.qa.natDegree = 0
    · left
      apply CompPoly.CPolynomial.toPoly_injective
      rw [hrτ, CompPoly.CPolynomial.toPoly_zero]
      apply EuclideanDomain.mod_eq_zero.mpr
      have hu : IsUnit (τ G.qa) := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hqa0',
          ← CompPoly.CPolynomial.natDegree_toPoly, hd]; rfl
      exact hu.dvd
    · by_cases hr0 : e.r = 0
      · exact Or.inl hr0
      right
      have hr0' : τ e.r ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
      have hlt := EuclideanDomain.mod_lt (τ (G.t * e.qc)) hqa0'
      rw [← hrτ] at hlt
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly]
      exact Polynomial.natDegree_lt_natDegree hr0' hlt
  simp only [SpdeEvX.check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hg, hc⟩, hz'⟩, hdeg⟩

end SpdeTotal

section SpdeSpec

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

/-- The executable SPDE witness on `K[X]` (through `toPoly`). -/
noncomputable def spdeToPoly (e : SpdeEvX K) : SpdeEv K :=
  ⟨⟨τ e.g.g, τ e.g.qa, τ e.g.qb, τ e.g.s, τ e.g.t⟩, τ e.qc, τ e.r, τ e.z⟩

theorem GcdEvX.check_toPoly {a b : Poly K} {e : GcdEvX K} (h : e.check a b = true) :
    GcdEv.Check (τ a) (τ b) ⟨τ e.g, τ e.qa, τ e.qb, τ e.s, τ e.t⟩ := by
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show τ a = τ e.g * τ e.qa; rw [h1, CompPoly.CPolynomial.toPoly_mul]
  · show τ b = τ e.g * τ e.qb; rw [h2, CompPoly.CPolynomial.toPoly_mul]
  · show τ e.s * τ a + τ e.t * τ b = τ e.g
    rw [← h3, CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul]

theorem SpdeEvX.check_toPoly {a b c : Poly K} {e : SpdeEvX K} (h : e.check a b c = true) :
    (spdeToPoly e).Check (τ a) (τ b) (τ c) := by
  simp only [SpdeEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, h1⟩, h2⟩, h3⟩ := h
  refine ⟨GcdEvX.check_toPoly hg, ?_, ?_, ?_⟩
  · show τ c = τ e.g.g * τ e.qc; rw [h1, CompPoly.CPolynomial.toPoly_mul]
  · show τ e.qc = τ e.g.qa * τ e.z + τ e.g.qb * τ e.r
    rw [h2, CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul]
  · show τ e.r = 0 ∨ (τ e.r).natDegree < (τ e.g.qa).natDegree
    rw [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.natDegree_toPoly,
      CompPoly.CPolynomial.toPoly_eq_zero_iff]
    exact h3

/-- **SPDE's exits are sound** (generic in `K`, `tp`), given a sound terminal stage: a `sol` solves
`a·Dq + b·q = c`, a `no` means no solution of degree `≤ n`. -/
theorem spdeLoop_sound (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (hsol : ∀ b c n q, term b c n = .sol q → (𝒟 (τ tp)) (τ q) + τ b * τ q = τ c)
    (hno : ∀ b c n, term b c n = .no → ¬ PolyRdeSolvable (τ tp) 1 (τ b) (τ c) n) :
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
    · have h1 := hsol _ _ _ _ hq
      rw [hτC, hτC] at h1
      refine (hred _).mpr ?_
      show τ e.g.qa * _ + τ e.g.qb * _ = τ e.qc
      have : τ e.g.qa * ((𝒟 (τ tp)) (τ q) + Polynomial.C u * τ e.g.qb * τ q) =
          τ e.g.qa * (Polynomial.C u * τ e.qc) := by rw [h1]
      linear_combination this - (τ e.g.qb * τ q - τ e.qc) * hu
    · have h1 := hno _ _ _ hq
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

/-- The induction behind `spdeLoop_ne_reject`. -/
theorem spdeLoop_ne_reject_aux (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (hterm : ∀ b c n, term b c n ≠ .reject) :
    ∀ fuel a b c n, a ≠ 0 → 1 ≤ fuel → (0 ≤ n → n.toNat + 2 ≤ fuel) → spdeLoop tp term fuel a b c n ≠ .reject := by
  intro fuel
  induction fuel with
  | zero => intro a b c n _ h; omega
  | succ fuel ih =>
  intro a b c n ha0 hf1 hf
  rw [spdeLoop]
  by_cases hn : n < 0
  · rw [if_pos hn]; split_ifs <;> simp
  rw [if_neg hn]
  have hg := (gcdWit_check a b).1
  have hg' : (spdeWit a b c).g.check a b = true := hg
  rw [if_neg (by simp [hg'])]
  by_cases hcq : c ≠ (spdeWit a b c).g.g * (spdeWit a b c).qc
  · rw [if_pos hcq]; simp
  rw [if_neg hcq]
  have hck := spdeWit_check a b c ha0 (not_not.mp hcq)
  rw [if_neg (by simp [hck])]
  have hqa0 : (spdeWit a b c).g.qa ≠ 0 := by
    have h1 := hg'
    simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h1
    intro h0; apply ha0; rw [h1.1.1, h0, mul_zero]
  by_cases hd : (spdeWit a b c).g.qa.natDegree = 0
  · rw [if_pos hd]; exact hterm _ _ _
  rw [if_neg hd]
  have := ih (spdeWit a b c).g.qa ((spdeWit a b c).g.qb + Poly.polyDM tp (spdeWit a b c).g.qa)
    ((spdeWit a b c).z - Poly.polyDM tp (spdeWit a b c).r) (n - (spdeWit a b c).g.qa.natDegree) hqa0 (by omega) (fun _ => by omega)
  revert this
  generalize spdeLoop tp term fuel _ _ _ _ = o
  intro ho
  cases o with
  | sol h => simp
  | no => simp
  | undecided qs => simp
  | reject => exact absurd rfl ho

/-- **SPDE never rejects** with fuel `n.toNat + 2` (each non-terminal step lowers `n` by
`deg qa ≥ 1`; `n < 0` exits without fuel), given a terminal stage that never rejects. -/
theorem spdeLoop_ne_reject (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (hterm : ∀ b c n, term b c n ≠ .reject) (fuel : ℕ) (a b c : Poly K) (n : ℤ) (ha0 : a ≠ 0)
    (hf : n.toNat + 2 ≤ fuel) : spdeLoop tp term fuel a b c n ≠ .reject :=
  spdeLoop_ne_reject_aux tp term hterm fuel a b c n ha0 (by omega) (fun _ => hf)

end SpdeSpec

section NoCancelT

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

local notation "τ" => CompPoly.CPolynomial.toPoly

/-- **`noCancel1T` computes P8's `noCancel1`** for `Dt = tp` (generic in `K`, `tp`). -/
theorem noCancel1T_agree (tp : Poly K) (b : Poly K) :
    ∀ (c : Poly K) (n : ℤ), (noCancel1T tp b c n).map τ = noCancel1 (τ tp) (τ b) (τ c) n := by
  suffices H : ∀ N : ℕ, ∀ (n : ℤ) (c : Poly K), (n + 1).toNat = N →
      (noCancel1T tp b c n).map τ = noCancel1 (τ tp) (τ b) (τ c) n from
    fun c n => H _ n c rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro n c hN
  rw [noCancel1T, noCancel1]
  have hc : (τ c = 0) ↔ c = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff c
  simp only [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly, hc]
  split_ifs with h1 h2
  · simp
  · rfl
  · push Not at h2
    have hp : τ (CompPoly.CPolynomial.C (c.leadingCoeff / b.leadingCoeff) *
        CompPoly.CPolynomial.X ^ ((c.natDegree : ℤ) - b.natDegree).toNat) =
        Polynomial.C (c.leadingCoeff / b.leadingCoeff) * X ^ ((c.natDegree : ℤ) - b.natDegree).toNat := by
      rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
    set pX := CompPoly.CPolynomial.C (c.leadingCoeff / b.leadingCoeff) *
      CompPoly.CPolynomial.X ^ ((c.natDegree : ℤ) - b.natDegree).toNat with hpX
    have hnew : τ (c - Poly.polyDM tp pX - b * pX) =
        τ c - (Differential.implicitDeriv (τ tp)) (τ pX) - τ b * τ pX := by
      rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_sub,
        CompPoly.CPolynomial.toPoly_mul, Poly.toPoly_polyDM]
    rw [← hp, ← hnew, ← IH _ (by omega) _ _ rfl, Option.map_map, Option.map_map]
    congr 1
    funext q
    simp only [Function.comp, CompPoly.CPolynomial.toPoly_add]

end NoCancelT

section BaseTerm

local notation "τ" => CompPoly.CPolynomial.toPoly

/-- The terminal stage of `rdeBase` (`a = 1`): polynomial integration (`b = 0`) or NoCancel1. -/
def termB (b c : Poly ℚ) (n : ℤ) : SolOutU (Poly ℚ) (PLDQ Tower.base) :=
  letI : Differential ℚ := ⟨0⟩
  if b = 0 then
    (if c = 0 then .sol 0 else
      let q := polyIntQ c; if (q.natDegree : ℤ) ≤ n then .sol q else .no)
  else match noCancel1T (CompPoly.CPolynomial.C 1) b c n with | some q => .sol q | none => .no

lemma isDdt_base : letI : Differential ℚ := ⟨0⟩; IsDdt (τ (CompPoly.CPolynomial.C (1 : ℚ))) := by
  letI : Differential ℚ := ⟨0⟩
  exact ⟨by rw [CompPoly.CPolynomial.C_toPoly, map_one], fun c => rfl⟩

lemma implicitDeriv_base (q : ℚ[X]) :
    letI : Differential ℚ := ⟨0⟩
    Differential.implicitDeriv (τ (CompPoly.CPolynomial.C (1 : ℚ))) q = derivative q := by
  letI : Differential ℚ := ⟨0⟩
  exact implicitDeriv_of_isDdt isDdt_base q

theorem termB_sol (b c : Poly ℚ) (n : ℤ) (q : Poly ℚ) (h : termB b c n = .sol q) :
    letI : Differential ℚ := ⟨0⟩
    Differential.implicitDeriv (τ (CompPoly.CPolynomial.C (1 : ℚ))) (τ q) + τ b * τ q = τ c := by
  letI : Differential ℚ := ⟨0⟩
  rw [implicitDeriv_base]
  unfold termB at h
  by_cases hb : b = 0
  · rw [if_pos hb] at h
    by_cases hc : c = 0
    · rw [if_pos hc] at h; cases h; simp [hb, hc]
    · rw [if_neg hc] at h
      simp only at h
      split_ifs at h
      cases h
      rw [derivative_polyIntQ, hb, CompPoly.CPolynomial.toPoly_zero, zero_mul, add_zero]
  · rw [if_neg hb] at h
    have hag := noCancel1T_agree (CompPoly.CPolynomial.C (1 : ℚ)) b c n
    have hb' : τ b ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
    have hs := (noCancel1_spec _ (τ b) (τ c) n hb' (Or.inl isDdt_base)).1
    split at h
    · rename_i q' hq'
      cases h
      rw [hq', Option.map_some] at hag
      have := (hs _ hag.symm).2
      rwa [implicitDeriv_base] at this
    · cases h

theorem termB_no (b c : Poly ℚ) (n : ℤ) (h : termB b c n = .no) :
    letI : Differential ℚ := ⟨0⟩
    ¬ PolyRdeSolvable (τ (CompPoly.CPolynomial.C (1 : ℚ))) 1 (τ b) (τ c) n := by
  letI : Differential ℚ := ⟨0⟩
  unfold termB at h
  by_cases hb : b = 0
  · rw [if_pos hb] at h
    by_cases hc : c = 0
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      simp only at h
      split_ifs at h with hdeg
      rintro ⟨q, hqn, hq⟩
      rw [one_mul, implicitDeriv_base, hb, CompPoly.CPolynomial.toPoly_zero, zero_mul,
        add_zero] at hq
      have hc' : τ c ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
      have hI := derivative_polyIntQ c
      have hconst : derivative (q - τ (polyIntQ c)) = 0 := by rw [derivative_sub, hq, hI, sub_self]
      obtain ⟨k, hk⟩ : ∃ k, q - τ (polyIntQ c) = Polynomial.C k :=
        ⟨_, Polynomial.eq_C_of_derivative_eq_zero hconst⟩
      have hpos : 0 < (τ (polyIntQ c)).natDegree := by
        by_contra h0
        push Not at h0
        apply hc'
        rw [← hI, Polynomial.eq_C_of_natDegree_le_zero h0, derivative_C]
      have hqe : q = τ (polyIntQ c) + Polynomial.C k := by rw [← hk]; ring
      have hqd : q.natDegree = (τ (polyIntQ c)).natDegree := by rw [hqe, natDegree_add_C]
      rcases hqn with h0 | h0
      · rw [h0, natDegree_zero] at hqd; omega
      · rw [hqd, ← CompPoly.CPolynomial.natDegree_toPoly] at h0; exact hdeg h0
  · rw [if_neg hb] at h
    have hag := noCancel1T_agree (CompPoly.CPolynomial.C (1 : ℚ)) b c n
    have hb' : τ b ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
    have hs := (noCancel1_spec _ (τ b) (τ c) n hb' (Or.inl isDdt_base)).2
    split at h
    · cases h
    · rename_i hq'
      rw [hq', Option.map_none] at hag
      exact hs hag.symm

theorem termB_ne_reject (b c : Poly ℚ) (n : ℤ) : termB b c n ≠ .reject := by
  unfold termB
  split_ifs
  · simp
  · simp only; split_ifs <;> simp
  · split <;> simp

theorem termB_ne_undecided (b c : Poly ℚ) (n : ℤ) qs : termB b c n ≠ .undecided qs := by
  unfold termB
  split_ifs
  · simp
  · simp only; split_ifs <;> simp
  · split <;> simp

end BaseTerm

section NdTotal

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

local notation "τ" => CompPoly.CPolynomial.toPoly

/-- **The normal-denominator producer passes its check** in the primitive case `Dt = η₀`
(splitting by `splitWit`), given a model with no new constants (as `splitWit_check`). -/
theorem ndWitG_check_prim {k : Type*} [Field k] [CharZero k] [Differential k] (φ : K →+* k)
    (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) (hnc : ModelNoNewConstants (Polynomial.C (φ η₀)))
    (f g : Frac K) :
    (ndWitG (CompPoly.CPolynomial.C η₀) (splitWit (CompPoly.CPolynomial.C η₀)) f g).check
      (CompPoly.CPolynomial.C η₀) f g = true := by
  set tp : Poly K := CompPoly.CPolynomial.C η₀
  have hsd := splitWit_check φ hD η₀ hnc f.1.den f.1.den_ne_zero
  have hse := splitWit_check φ hD η₀ hnc g.1.den g.1.den_ne_zero
  set dn := (splitWit tp f.1.den).dn
  set en := (splitWit tp g.1.den).dn
  set c₀ := gcdWit dn en
  set c₁ := gcdWit en (Poly.polyDM tp en)
  set c₂ := gcdWit c₀.g (Poly.polyDM tp c₀.g)
  have h0 := (gcdWit_check dn en).1
  have h1 := (gcdWit_check en (Poly.polyDM tp en)).1
  have h2 := (gcdWit_check c₀.g (Poly.polyDM tp c₀.g)).1
  have hdvd : τ c₂.g ∣ τ c₁.g := by
    obtain ⟨-, e0b, -⟩ := GcdEvX.check_toPoly h0
    obtain ⟨-, -, e1st⟩ := GcdEvX.check_toPoly h1
    obtain ⟨e2a, e2b, -⟩ := GcdEvX.check_toPoly h2
    simp only at e0b e1st e2a e2b
    rw [Poly.toPoly_polyDM] at e1st e2b
    rw [← e1st]
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
    · rw [e0b, e2a, mul_assoc]; exact dvd_mul_right _ _
    · rw [e0b, implicitDeriv_mul, e2b, e2a]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hh := eq_mul_divR_of_dvd hdvd
  have e : ndWitG tp (splitWit tp) f g =
      ⟨splitWit tp f.1.den, splitWit tp g.1.den, c₀, c₁, c₂, CompPoly.CPolynomial.divR c₁.g c₂.g⟩ := rfl
  rw [e]
  unfold NormalDenomEvX.check
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hsd, hse⟩, h0⟩, h1⟩, h2⟩, by rw [mul_comm]; exact hh⟩

end NdTotal

section WNfst

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]
  [ToRat K]

lemma gcdU_ne_zero_of_right {p q : Poly K} (hq : q ≠ 0) : CompPoly.CPolynomial.gcdU p q ≠ 0 := by
  rw [CompPoly.CPolynomial.gcdU_eq]
  intro h0
  have h := congrArg CompPoly.CPolynomial.toPoly h0
  rw [CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, CompPoly.CPolynomial.toPoly_zero,
    normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff] at h
  exact hq ((CompPoly.CPolynomial.toPoly_eq_zero_iff q).mp h.2)

lemma poly_mul_ne_zero {a b : Poly K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  rw [Ne, ← CompPoly.CPolynomial.toPoly_eq_zero_iff, CompPoly.CPolynomial.toPoly_mul]
  exact mul_ne_zero (by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff])
    (by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff])

lemma poly_pow_ne_zero {a : Poly K} (ha : a ≠ 0) (n : ℕ) : a ^ n ≠ 0 := by
  rw [Ne, ← CompPoly.CPolynomial.toPoly_eq_zero_iff, CompPoly.CPolynomial.toPoly_pow]
  exact pow_ne_zero _ (by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff])

lemma foldl_mul_ne_zero {α : Type*} (F : α → Poly K) (hF : ∀ x, F x ≠ 0) :
    ∀ (l : List α) (acc : Poly K), acc ≠ 0 → l.foldl (fun acc x => acc * F x) acc ≠ 0 := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih =>
    intro acc h
    exact ih _ (poly_mul_ne_zero h (hF x))

/-- **Weak normalization's `q` is nonzero** (generic in `K`, `tp`), for a splitting producer
whose normal part is nonzero on nonzero input. -/
theorem weakNormEvForG_g2 (tp : Poly K) (split : Poly K → SplitEvX K) (f : Frac K) :
    (weakNormEvForG tp split f).g2 = gcdWit (gcdWit (split f.1.den).dn
      (Poly.polyDM tp (split f.1.den).dn)).qa (gcdWit (split f.1.den).dn
      (Poly.polyDM tp (split f.1.den).dn)).g := rfl

theorem weakNormWitG_fst_ne_zero (tp : Poly K) (split : Poly K → SplitEvX K)
    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).dn ≠ 0) (f : Frac K) :
    (weakNormWitG tp split f).1 ≠ 0 := by
  have hd1 : (weakNormEvForG tp split f).g2.qa ≠ 0 := by
    rw [weakNormEvForG_g2]
    have hdn := hsplit _ f.1.den_ne_zero
    have h1 := (gcdWit_check (split f.1.den).dn (Poly.polyDM tp (split f.1.den).dn)).1
    simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h1
    have h2 := (gcdWit_check (gcdWit (split f.1.den).dn (Poly.polyDM tp (split f.1.den).dn)).qa
      (gcdWit (split f.1.den).dn (Poly.polyDM tp (split f.1.den).dn)).g).1
    simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h2
    intro h0
    apply hdn
    rw [h1.1.1, h2.1.1, h0, mul_zero, mul_zero]
  unfold weakNormWitG
  simp only
  split_ifs
  all_goals first
    | (refine foldl_mul_ne_zero (fun n : ℚ => CompPoly.CPolynomial.gcdU
          ((weakNormEvForG tp split f).a - CompPoly.CPolynomial.C (n : K) *
            Poly.polyDM tp (weakNormEvForG tp split f).g2.qa) (weakNormEvForG tp split f).g2.qa ^
            n.num.toNat) (fun n => poly_pow_ne_zero (gcdU_ne_zero_of_right hd1) _) _ _ one_ne_zero)
    | exact one_ne_zero

end WNfst

section BaseAsm

local instance baseDQ : Differential ℚ := ⟨0⟩

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "ι" => algebraMap ℚ[X] (RatFunc ℚ)
local notation "ηB" => CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.C (1 : ℚ))
local notation "ΔB" => monomialDerivation (algebraMap ℚ[X] (RatFunc ℚ) (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.C (1 : ℚ))))

/-- `rdeBase` after weak normalization, with `q₀` and the witness as parameters. -/
def coreB (f g : Lvl 0) (q₀ : Poly ℚ) (W : WeakNormEvX ℚ) : RdeOutX Tower.base :=
  let tp : Poly ℚ := CompPoly.CPolynomial.C 1
  let split := splitWit tp
  let fb : Frac ℚ := ofL0 f - ofP (Poly.polyDM tp q₀) / ofP q₀
  let gb : Frac ℚ := ofP q₀ * ofL0 g
  if !W.check tp fb then .err else
  let nd := ndWitG tp split fb gb
  if !nd.check tp fb gb then .err else
  if CompPoly.CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0 then .no else
  let a := nd.sd.dn * nd.h
  match asPoly (ofP a * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)), asPoly (ofP (nd.sd.dn * nd.h ^ 2) * gb) with
  | some b, some c =>
    match spdeLoop tp termB ((boundBaseX a b c).toNat + 2) a b c (boundBaseX a b c) with
    | .sol q =>
      let y : Lvl 0 := toL0 ((ofP q / ofP nd.h) / ofP q₀)
      if Tower.base.D y + f * y = g then .sol y else .err
    | .no => .no
    | .undecided qs => .undecided qs
    | .reject => .err
  | _, _ => .err

theorem rdeBase_eq_coreB (f g : Lvl 0) :
    rdeBase f g = coreB f g (weakNormWitG (CompPoly.CPolynomial.C 1)
      (splitWit (CompPoly.CPolynomial.C 1)) (ofL0 f)).1 (weakNormWitG (CompPoly.CPolynomial.C 1)
      (splitWit (CompPoly.CPolynomial.C 1)) (ofL0 f)).2 := rfl

lemma pm_id' (p : Poly ℚ) : pm (RingHom.id ℚ) p = τ p := by simp [pm]

lemma rm_id' (x : Frac ℚ) : rm (RingHom.id ℚ) x.1 = Frac.toRF x := by
  rw [rm_eq, pm_id', pm_id']; rfl

lemma hD_id : ∀ x : ℚ, (RingHom.id ℚ) x′ = ((RingHom.id ℚ) x)′ := fun _ => rfl

lemma hnc_base : ModelNoNewConstants (Polynomial.C ((RingHom.id ℚ) (1 : ℚ))) :=
  modelNoNewConstants_of_primitive (1 : ℚ) (fun _ h => one_ne_zero (h.symm.trans rfl))

lemma ηB_eq : pm (RingHom.id ℚ) (CompPoly.CPolynomial.C (1 : ℚ)) = ηB := pm_id' _

lemma toRF_D (y : Frac ℚ) : Frac.toRF (Tower.base.D y) = ΔB (Frac.toRF y) :=
  Frac.toRF_derivation _ y

lemma toRF_ofP_DM (p : Poly ℚ) :
    Frac.toRF (ofP (Poly.polyDM (CompPoly.CPolynomial.C 1) p)) = ΔB (ι (τ p)) := by
  rw [toRF_ofP, Poly.toPoly_polyDM, monomialDerivation_algebraMap_eq_implicitDeriv]

lemma toRF_ofL0 (f : Lvl 0) : Frac.toRF (ofL0 f) = Frac.toRF (f : Frac ℚ) := rfl

lemma boundBaseX_eq (a b c : Poly ℚ) : boundBaseX a b c = boundBase (τ a) (τ b) (τ c) := by
  have hb : (τ b = 0) ↔ b = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff b
  simp only [boundBaseX, boundBase, boundBaseN, CompPoly.CPolynomial.natDegree_toPoly,
    CompPoly.CPolynomial.leadingCoeff_toPoly, ne_eq, ← hb]

/-- At `ℚ(x)` a special denominator is `1`. -/
lemma special_denom_base {Q : RatFunc ℚ} (h : HasSpecialDenom ηB Q) : Q = ι Q.num := by
  have hd : Q.denom = 1 := by
    have hm := RatFunc.monic_denom Q
    unfold HasSpecialDenom IsSpecialPoly at h
    rw [implicitDeriv_base] at h
    by_contra hne
    have hpos : 0 < Q.denom.natDegree := by
      by_contra h0
      push Not at h0
      exact hne ((Polynomial.Monic.natDegree_eq_zero hm).mp (by omega))
    have hd0 : derivative Q.denom ≠ 0 := by
      intro h0
      rw [Polynomial.derivative_eq_zero.mp h0] at hpos  -- unreachable shape guard
      exact absurd hpos (by simp)
    have := Polynomial.natDegree_le_of_dvd h hd0
    have := Polynomial.natDegree_derivative_lt (p := Q.denom) hpos.ne'
    omega
  conv_lhs => rw [← RatFunc.num_div_denom Q, hd, map_one, div_one]

theorem coreB_spec (f g : Lvl 0) (q₀ : Poly ℚ) (W : WeakNormEvX ℚ) (hq₀ : q₀ ≠ 0) :
    (coreB f g q₀ W = .no → ¬ ∃ y : Lvl 0, Tower.base.D y + f * y = g) ∧
    (W.check (CompPoly.CPolynomial.C 1) (ofL0 f - ofP (Poly.polyDM (CompPoly.CPolynomial.C 1) q₀) /
      ofP q₀) = true → coreB f g q₀ W ≠ .err) := by
  unfold coreB
  simp only
  set fb : Frac ℚ := ofL0 f - ofP (Poly.polyDM (CompPoly.CPolynomial.C 1) q₀) / ofP q₀ with hfb
  set gb : Frac ℚ := ofP q₀ * ofL0 g with hgb
  set nd := ndWitG (CompPoly.CPolynomial.C 1) (splitWit (CompPoly.CPolynomial.C 1)) fb gb with hnd
  have hNc : nd.check (CompPoly.CPolynomial.C 1) fb gb = true :=
    ndWitG_check_prim (RingHom.id ℚ) hD_id 1 hnc_base fb gb
  have hMd := NormalDenomEvX.check_map (RingHom.id ℚ) hD_id _ fb gb nd hNc
  rw [ηB_eq, rm_id', rm_id'] at hMd
  have hq₀' : τ q₀ ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hρfb : Frac.toRF fb = Frac.toRF (f : Frac ℚ) - ΔB (ι (τ q₀)) / ι (τ q₀) := by
    rw [hfb, Frac.toRF_sub, Frac.toRF_div, toRF_ofP_DM, toRF_ofP, toRF_ofL0]
  have hρgb : Frac.toRF gb = ι (τ q₀) * Frac.toRF (g : Frac ℚ) := by
    rw [hgb, Frac.toRF_mul, toRF_ofP, toRF_ofL0]
  have hsolv : (∃ y : Lvl 0, Tower.base.D y + f * y = g) →
      RdeSolvable ηB (Frac.toRF fb) (Frac.toRF gb) := by
    rintro ⟨y, hy⟩
    rw [hρfb, hρgb]
    refine (weakNorm_iff ηB _ _ _ hq₀').mp ⟨Frac.toRF (y : Frac ℚ), ?_⟩
    have h1 : ofL0 (Tower.base.D y) + ofL0 f * ofL0 y = ofL0 g := hy
    have h2 := congrArg Frac.toRF h1
    rw [Frac.toRF_add, Frac.toRF_mul] at h2
    simp only [ofL0] at h2
    erw [toRF_D] at h2
    exact h2
  have hh0 : τ nd.h ≠ 0 := by
    have := (NormalDenomEv.h_ne_zero hMd).1
    change pm (RingHom.id ℚ) nd.h ≠ 0 at this
    rwa [pm_id'] at this
  by_cases hWc : WeakNormEvX.check (CompPoly.CPolynomial.C 1) fb W = true
  swap
  · rw [Bool.eq_false_iff.mpr hWc]
    constructor <;> simp
  rw [hWc, if_neg (by decide), hNc, if_neg (by decide)]
  have hwn : IsWeaklyNormalized ηB (Frac.toRF fb) := by
    have := weakNormCheck_sound _ _ _ (WeakNormEvX.check_map (RingHom.id ℚ) hD_id _ fb W hWc)
    rwa [ηB_eq, rm_id'] at this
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
    apply normalDenom_no ηB _ _ hwn _ hMd _ (hsolv hs)
    show ¬ pm (RingHom.id ℚ) nd.se.dn ∣ pm (RingHom.id ℚ) nd.sd.dn * pm (RingHom.id ℚ) nd.h ^ 2
    rw [pm_id', pm_id', pm_id', ← CompPoly.CPolynomial.toPoly_pow, ← CompPoly.CPolynomial.toPoly_mul]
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
      ofP (nd.sd.dn * Poly.polyDM (CompPoly.CPolynomial.C 1) nd.h)) =
      ι (τ nd.h * τ fb.1.num - τ nd.sd.dn * τ (Poly.polyDM (CompPoly.CPolynomial.C 1) nd.h)) := by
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
  simp only
  have hρb : ι (τ b) = ι (τ nd.sd.dn * τ nd.h) * Frac.toRF fb -
      ι (τ nd.sd.dn * Differential.implicitDeriv ηB (τ nd.h)) := by
    have := congrArg Frac.toRF (OracleSpec.asPoly_spec hb)
    rw [toRF_ofP] at this
    rw [← this, Frac.toRF_sub, Frac.toRF_mul, toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul, Poly.toPoly_polyDM]
  have hρc : ι (τ c) = ι (τ nd.sd.dn * τ nd.h ^ 2) * Frac.toRF gb := by
    have := congrArg Frac.toRF (OracleSpec.asPoly_spec hc)
    rw [toRF_ofP] at this
    rw [← this, Frac.toRF_mul, toRF_ofP, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_pow]
  have hh0p : nd.h ≠ 0 := fun h0 => hh0 (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  have ha0 : nd.sd.dn * nd.h ≠ 0 := poly_mul_ne_zero hdn0 hh0p
  have hτa : τ (nd.sd.dn * nd.h) = τ nd.sd.dn * τ nd.h := CompPoly.CPolynomial.toPoly_mul _ _
  have hsp := spdeLoop_sound (CompPoly.CPolynomial.C 1) termB
    (fun b c n q h => termB_sol b c n q h) (fun b c n h => termB_no b c n h)
    ((boundBaseX (nd.sd.dn * nd.h) b c).toNat + 2) (nd.sd.dn * nd.h) b c
    (boundBaseX (nd.sd.dn * nd.h) b c) ha0
  have hnr := spdeLoop_ne_reject (CompPoly.CPolynomial.C 1) termB termB_ne_reject
    ((boundBaseX (nd.sd.dn * nd.h) b c).toNat + 2) (nd.sd.dn * nd.h) b c
    (boundBaseX (nd.sd.dn * nd.h) b c) ha0 le_rfl
  revert hsp hnr
  generalize spdeLoop (CompPoly.CPolynomial.C 1) termB ((boundBaseX (nd.sd.dn * nd.h) b c).toNat + 2)
    (nd.sd.dn * nd.h) b c (boundBaseX (nd.sd.dn * nd.h) b c) = o
  intro hsp hnr
  cases o with
  | sol q =>
    have heq := hsp.1 q rfl
    have hfin : Tower.base.D (toL0 (ofP q / ofP nd.h / ofP q₀)) +
        f * toL0 (ofP q / ofP nd.h / ofP q₀) = g := by
      set z : RatFunc ℚ := ι (τ q) / ι (τ nd.h) with hz
      set Q : RatFunc ℚ := ι (τ q₀) with hQ
      have hιeq := congrArg ι heq
      rw [map_add, map_mul, map_mul, hτa, ← monomialDerivation_algebraMap_eq_implicitDeriv,
        hρb, hρc] at hιeq
      have hzh : z * ι (τ nd.h) = ι (τ q) := by rw [hz]; field_simp
      have hz1 : ΔB z + Frac.toRF fb * z = Frac.toRF gb := by
        rw [normalDenom_eq_iff ηB _ _ z hdn0' hh0, hzh]
        rw [map_mul] at hιeq ⊢
        linear_combination hιeq
      rw [hρfb, hρgb] at hz1
      have e2 : Frac.toRF (toL0 (ofP q / ofP nd.h / ofP q₀)) = z / Q := by
        simp only [toL0]
        rw [Frac.toRF_div, Frac.toRF_div, toRF_ofP, toRF_ofP, toRF_ofP]
      have e1 : Frac.toRF (Tower.base.D (toL0 (ofP q / ofP nd.h / ofP q₀))) = ΔB (z / Q) :=
        (toRF_D (toL0 (ofP q / ofP nd.h / ofP q₀))).trans (by rw [e2])
      suffices H : Frac.toRF (ofL0 (Tower.base.D (toL0 (ofP q / ofP nd.h / ofP q₀))) +
          ofL0 f * ofL0 (toL0 (ofP q / ofP nd.h / ofP q₀))) = Frac.toRF (ofL0 g) from
        Frac.toRF_injective H
      rw [Frac.toRF_add, Frac.toRF_mul]
      simp only [ofL0]
      rw [e1, e2]
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hΔz : ΔB z = Q * Frac.toRF (g : Frac ℚ) -
          (Frac.toRF (f : Frac ℚ) - ΔB Q / Q) * z := by linear_combination hz1
      rw [hΔz]
      field_simp
      ring
    dsimp only
    rw [if_pos hfin]
    exact ⟨fun h => (by cases h), fun _ h => by cases h⟩
  | no =>
    refine ⟨fun _ hs => ?_, fun _ h => by cases h⟩
    obtain ⟨Q, hQs, hQ⟩ := (normalDenom_next ηB _ _ hwn _ hMd).mp (hsolv hs)
    change ι (pm (RingHom.id ℚ) nd.sd.dn * pm (RingHom.id ℚ) nd.h) * _ +
      (ι (pm (RingHom.id ℚ) nd.sd.dn * pm (RingHom.id ℚ) nd.h) * Frac.toRF fb -
        ι (pm (RingHom.id ℚ) nd.sd.dn * Differential.implicitDeriv ηB (pm (RingHom.id ℚ) nd.h))) * Q =
      ι (pm (RingHom.id ℚ) nd.sd.dn * pm (RingHom.id ℚ) nd.h ^ 2) * Frac.toRF gb at hQ
    simp only [pm_id'] at hQ
    rw [← hρb, ← hρc, special_denom_base hQs, monomialDerivation_algebraMap_eq_implicitDeriv,
      ← map_mul, ← map_mul, ← map_add] at hQ
    have hQ' := (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hQ
    rw [implicitDeriv_base] at hQ'
    apply hsp.2 rfl
    refine ⟨Q.num, ?_, ?_⟩
    · rw [boundBaseX_eq, hτa]
      exact boundBase_sound _ _ _ _ (by rw [← hτa]; rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]) hQ'
    · rw [hτa, implicitDeriv_base]; exact hQ'
  | undecided qs => exact ⟨fun h => (by cases h), fun _ h => by cases h⟩
  | reject => exact absurd rfl hnr

/-- **Weak normalization totality at `ℚ(x)`** (the one hypothesis left): the producer's witness
for `f − Dq₀/q₀` passes its check. -/
def WeakNormTotalBase : Prop :=
  ∀ f : Lvl 0, (weakNormWitG (CompPoly.CPolynomial.C 1) (splitWit (CompPoly.CPolynomial.C 1))
    (ofL0 f)).2.check (CompPoly.CPolynomial.C 1)
    (ofL0 f - ofP (Poly.polyDM (CompPoly.CPolynomial.C 1) (weakNormWitG (CompPoly.CPolynomial.C 1)
      (splitWit (CompPoly.CPolynomial.C 1)) (ofL0 f)).1) / ofP (weakNormWitG (CompPoly.CPolynomial.C 1)
      (splitWit (CompPoly.CPolynomial.C 1)) (ofL0 f)).1) = true

lemma q0_base_ne_zero (f : Lvl 0) :
    (weakNormWitG (CompPoly.CPolynomial.C 1) (splitWit (CompPoly.CPolynomial.C 1)) (ofL0 f)).1 ≠ 0 :=
  weakNormWitG_fst_ne_zero _ _ (fun _ hd => hd) _

/-- `rdeBase`'s `no` is a correct "no" (unconditionally). -/
theorem rdeBase_no (f g : Lvl 0) (h : rdeBase f g = .no) :
    ¬ ∃ y : Lvl 0, Tower.base.D y + f * y = g := by
  rw [rdeBase_eq_coreB] at h
  exact (coreB_spec f g _ _ (q0_base_ne_zero f)).1 h

/-- `rdeBase` never answers `err`, given weak-normalization totality. -/
theorem rdeBase_ne_err (hW : WeakNormTotalBase) (f g : Lvl 0) : rdeBase f g ≠ .err := by
  rw [rdeBase_eq_coreB]
  exact (coreB_spec f g _ _ (q0_base_ne_zero f)).2 (hW f)

/-- **`rdeBase_spec` from weak-normalization totality.** -/
theorem rdeBase_spec_of_weakNorm (hW : WeakNormTotalBase) :
    RdeSpec Tower.base rdeBase ∧ NoUndec Tower.base rdeBase := by
  refine ⟨fun f g => ⟨rdeBase_ne_err hW f g, fun y hy => rdeBase_sol f g y hy, rdeBase_no f g,
    fun qs hqs => absurd hqs (rdeBase_noUndec f g qs)⟩, rdeBase_noUndec⟩

end BaseAsm

end Risch.Exp



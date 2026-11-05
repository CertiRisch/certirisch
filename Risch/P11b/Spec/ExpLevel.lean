import Risch.P11b.Spec.OracleM
import Risch.P11b.Spec.Weak
import Risch.P11b.Spec.Questions
import Risch.Exp.Spec.WeakNormTotal
import Risch.Exp.Spec.ExpLevelSpec

/-!
# P11b: the exp level's parametric driver satisfies its contract (`paramExpX_spec`, S1 at an exp
level)

* `BelowSpec` (signed off, statements v4): the contract of a level's parametric driver, in the
  model.
* `weakNorm_total_exp'`: P11a's weak-normalization totality without its unused `IsLogBelowExp`.
* `wn_model_param`: the normalized `f` is weakly normalized in the model `MO C n`.
-/

namespace Risch.P11b

open Polynomial Risch Risch.Exp Risch.Run Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

universe u

/-- **The contract of a level's parametric driver** (signed off, statements v4): every answer
passes the check in the model, and spans when every cited question fails. -/
def BelowSpec {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (P : BelowP T) : Prop :=
  letI : Differential (MO C n) := ⟨MD C T⟩
  ∀ (f : Lvl n) (M : ℕ) (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T)),
    P f M g = some (a, qs) →
      (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
        ((∀ q ∈ qs, ¬ q.Holds) →
          (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i)))

/-- P11a's `weakNorm_total_exp` without its unused `IsLogBelowExp` hypothesis. -/
theorem weakNorm_total_exp' {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (weakNormWit (T'.D b0) (ofL f)).2.check
      (CPolynomial.C (T'.D b0) * CPolynomial.X)
      (ofL f - ofP (Poly.polyDM (CPolynomial.C (T'.D b0) * CPolynomial.X)
        (weakNormWit (T'.D b0) (ofL f)).1) / ofP (weakNormWit (T'.D b0) (ofL f)).1) = true := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  exact WN.weakNorm_total_gen _ _ (fun d hd => WN.splitWitExp_check (T'.D b0) hη d hd)
    (WN.lvl_hsome T' (IsRegularTower.of_snoc hreg)) (WN.lvl_hsound n) (ofL f)

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

local notation "φk" => algebraMap (MO C n)[X] (RatFunc (MO C n))

/-- `emb` at level `n + 1` is `psiF` of `emb` at level `n`. -/
theorem emb_succ_eq (x : Lvl (n + 1)) : emb C (n + 1) x = psiF (emb C n) (ofL x) := rfl

/-- The model derivation at an exp level is the monomial derivation of `coreG_spans`. -/
theorem MD_exp_eq : MD C (T'.snoc (.exp b0)) =
    (letI : Differential (MO C n) := ⟨MD C T'⟩
    monomialDerivation (φk (pm (emb C n) (Kind.exp.tp (T'.D b0))))) := by
  letI : Differential (MO C n) := ⟨MD C T'⟩
  show monomialDerivation (RatFunc.C (emb C n (T'.D b0)) * RatFunc.X) = _
  congr 1
  simp [Kind.tp, pm_mul, pm_C, pm_X, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- `D(C b·X)` does not raise degrees. -/
theorem degree_implicitDeriv_exp_le {k : Type*} [Field k] [Differential k] (b : k) (p : k[X]) :
    ((Differential.implicitDeriv (Polynomial.C b * X)) p).degree ≤ p.degree := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  rw [coeff_implicitDeriv_C_mul_X, coeff_eq_zero_of_degree_lt hm]
  simp

/-- **Weak normalization in the model `MO C n`.** -/
theorem wn_model_param (hreg : IsRegularTower (T'.snoc (.exp b0))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (MO C n) := ⟨MD C T'⟩
    IsWeaklyNormalized (Polynomial.C (emb C n (T'.D b0)) * X)
      (psiF (emb C n) (ofL f - ofP (Poly.polyDM (CPolynomial.C (T'.D b0) * CPolynomial.X)
        (weakNormWit (T'.D b0) (ofL f)).1) / ofP (weakNormWit (T'.D b0) (ofL f)).1)) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hc := weakNorm_total_exp' T' b0 hreg f
  have hM := weakNormCheck_sound _ _ _
    (WeakNormEvX.check_map (emb C n) (fun x => emb_D C T' x) _ _ _ hc)
  simpa [pm_mul, pm_C, pm_X, psiF_apply] using hM

/-- **The exp front end with the core: spanning for `paramExpX0`** (weakly normalized `f`). -/
theorem paramExpX0_spans (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (below : BelowP T') (hb : BelowSpec T' C below)
    {M : ℕ} (f : Lvl (n + 1)) (g : Fin M → Lvl (n + 1)) (a : ParamRdeAns (Frac (Lvl n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0)))) (h : paramExpX0 orc T' b0 below f g = some (a, qs))
    (hwn : letI : Differential (MO C n) := ⟨MD C T'⟩
      IsWeaklyNormalized (Polynomial.C (emb C n (T'.D b0)) * X) (psiF (emb C n) (ofL f)))
    (hq : ∀ q ∈ qs, ¬ q.Holds) :
    letI : Differential (MO C n) := ⟨MD C T'⟩
    letI : Differential (RatFunc (MO C n)) :=
      ⟨monomialDerivation (φk (pm (emb C n) (Kind.exp.tp (T'.D b0))))⟩
    (ParamRdeAns.map (psiF (emb C n)) a).Spans (psiF (emb C n) (ofL f))
      (fun i => psiF (emb C n) (ofL (g i))) := by
  classical
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hD : ∀ x, emb C n (T'.D x) = (emb C n x)′ := fun x => emb_D C T' x
  have hreg' := IsRegularTower.of_snoc hreg
  have hηm := not_isLogDerivRadical_emb T' b0 hreg C
  have hnc : ModelNoNewConstants (Polynomial.C (emb C n (T'.D b0)) * X) :=
    modelNoNewConstants_of_hyperexp _ hηm
  have hpη : pm (emb C n) (Kind.exp.tp (T'.D b0)) = Polynomial.C (emb C n (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  unfold paramExpX0 at h
  split at h
  · cases h
  rename_i F hF
  split at h
  · cases h
  rename_i nS qs₁ hsd
  dsimp only at h
  split at h
  · cases h
  rename_i nD qs₂ hbd
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hre
  obtain ⟨rfl, rfl⟩ := hre
  have hq₁ : ∀ q ∈ qs₁, ¬ q.Holds := fun q hq' => hq q (by simp [hq'])
  have hq₂ : ∀ q ∈ qs₂, ¬ q.Holds := fun q hq' => hq q (by simp [hq'])
  have hqc : ∀ q ∈ r.2, ¬ q.Holds := fun q hq' => by
    have := hq (q.lift (.exp b0)) (by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨q, hq', rfl⟩)
    rwa [PLDQ.lift_holds] at this
  have hfront := expFront_spec T' b0 (emb C n) hD hnc hηm orc f g F hF hsd hbd hwn
    (sdStage_m T' b0 orc C hc hreg F hsd hq₁) (bdStage_m T' b0 orc C hc hreg _ hbd hq₂)
  exact coreG_spans (emb C n) hD Kind.exp (T'.D b0) below (fun q => ¬ q.Holds)
    (fun b' M' rhs a' qs' hbe hg' => (hb b' M' rhs a' qs' hbe).2 hg')
    (by rw [hpη]; exact degree_implicitDeriv_exp_le _) (by rw [hpη]; exact hnc)
    (ofL f) (fun i => ofL (g i)) _ hfront r.1 r.2 hr hqc

/-- `paramExpX0`'s answers pass `ansCheckX`. -/
theorem paramExpX0_ansCheck (orc : ElemOracleFam) (below : BelowP T') {M : ℕ} (f : Lvl (n + 1))
    (g : Fin M → Lvl (n + 1)) (a : ParamRdeAns (Frac (Lvl n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0)))) (h : paramExpX0 orc T' b0 below f g = some (a, qs)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
    ansCheckX (ofL f) (fun i => ofL (g i)) a = true := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  unfold paramExpX0 at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hre
  obtain ⟨rfl, -⟩ := hre
  exact coreG_ansCheck Kind.exp (T'.D b0) _ below (ofL f) (fun i => ofL (g i)) r.1 r.2 hr

set_option maxHeartbeats 1600000 in
/-- **S1 at an exp level** (`paramExpX`: weak normalization, p.219, p.221, p.229, the core),
given the level below's contract and a correct oracle (statements v4 `paramExpX_spec`). -/
theorem paramExpX_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (below : BelowP T') (hb : BelowSpec T' C below) :
    BelowSpec (T'.snoc (.exp b0)) C (fun f _ g => paramExpX orc T' b0 below f g) := by
  classical
  intro f M g a qs h
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  set φ := emb C n
  letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
  letI : Differential (RatFunc (MO C n)) :=
    ⟨monomialDerivation (φk (pm φ (Kind.exp.tp (T'.D b0))))⟩
  have hψD : ∀ x : Frac (Lvl n), psiF φ (x′) = (psiF φ x)′ :=
    fun x => psiF_derivG φ (fun y => emb_D C T' y) _ x
  suffices H : (ParamRdeAns.map (psiF φ) a).Check (psiF φ (ofL f))
      (fun i => psiF φ (ofL (g i))) ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        (ParamRdeAns.map (psiF φ) a).Spans (psiF φ (ofL f)) (fun i => psiF φ (ofL (g i)))) by
    have hMD := MD_exp_eq T' b0 C
    simp only [BelowSpec] at *
    rw [hMD]
    exact H
  have hP : paramExpX orc T' b0 below f g = some (a, qs) := h
  rw [paramExpX_eq] at hP
  set q := (weakNormWit (T'.D b0) (ofL f)).1 with hqdef
  have hpsiP : ∀ p : Poly (Lvl n), psiF φ (ofP p) = φk (pm φ p) := fun p => by
    rw [ofP, psiF_mk, rm_ofPoly]
  have hderP : ∀ p : Poly (Lvl n), psiF φ ((ofP p)′) =
      psiF φ (ofP (Poly.polyDM (Kind.exp.tp (T'.D b0)) p)) := fun p => by
    rw [hψD, hpsiP, hpsiP, pm_polyDM φ (fun y => emb_D C T' y),
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    rfl
  have hwnq := wn_model_param T' b0 C hreg f
  have hx := viaWeak_some (K := Lvl n) (Q := PLDQ (T'.snoc (.exp b0)))
    (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) q
    (fun f' _ g' => paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i))) (ofL f)
    (fun i => ofL (g i)) a qs hP
  dsimp only at hx
  obtain ⟨hq0, hcase⟩ := hx
  rcases hcase with ⟨hq1, hP1⟩ | ⟨hq1, a₀, hinner, ha, hchk⟩
  · -- already weakly normalized
    have hP' : paramExpX0 orc T' b0 below f g = some (a, qs) := hP1
    have hwn : IsWeaklyNormalized (Polynomial.C (emb C n (T'.D b0)) * X) (psiF φ (ofL f)) := by
      rw [← hqdef, hq1, polyDM_one, map_sub, map_div₀, hpsiP, hpsiP, pm_zero, pm_one, map_zero,
        zero_div, sub_zero] at hwnq
      exact hwnq
    refine ⟨?_, fun hq => paramExpX0_spans T' b0 C orc hc hreg below hb f g a qs hP' hwn hq⟩
    have h1 := paramExpX0_ansCheck T' b0 orc below f g a qs hP'
    have h2 := (ansCheckX_iff _ _ _).mp h1
    exact (ParamRdeAns.check_map_iff (psiF φ) hψD _ _ a).mpr h2
  · refine ⟨(ParamRdeAns.check_map_iff (psiF φ) hψD _ _ _).mpr ((ansCheckX_iff _ _ _).mp hchk),
      fun hq => ?_⟩
    subst ha
    have hqf : psiF φ (Run.ofP q : Frac (Lvl n)) ≠ 0 := (_root_.map_ne_zero _).mpr hq0
    have hwn : IsWeaklyNormalized (Polynomial.C (emb C n (T'.D b0)) * X)
        (psiF φ (ofL (toL (ofL f - (Run.ofP q : Frac (Lvl n))′ / (Run.ofP q : Frac (Lvl n)))))) := by
      have e : psiF φ (ofL (toL (ofL f - (Run.ofP q : Frac (Lvl n))′ / (Run.ofP q : Frac (Lvl n))))) = psiF φ (ofL f -
          ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) q) /
            ofP q) := by
        show psiF φ (ofL f - (Run.ofP q : Frac (Lvl n))′ / (Run.ofP q : Frac (Lvl n))) = _
        rw [map_sub, map_sub, map_div₀, map_div₀, hderP]
        rfl
      rw [e]; exact hwnq
    have hsp := paramExpX0_spans T' b0 C orc hc hreg below hb (toL (ofL f - (Run.ofP q : Frac (Lvl n))′ / (Run.ofP q : Frac (Lvl n))))
      (fun i => toL ((Run.ofP q : Frac (Lvl n)) * ofL (g i))) a₀ qs hinner hwn hq
    have e1 : psiF φ (ofL (toL (ofL f - (Run.ofP q : Frac (Lvl n))′ / (Run.ofP q : Frac (Lvl n))))) =
        psiF φ (ofL f) - (psiF φ (Run.ofP q : Frac (Lvl n)))′ / psiF φ (Run.ofP q : Frac (Lvl n)) := by
      show psiF φ (ofL f - (Run.ofP q : Frac (Lvl n))′ / (Run.ofP q : Frac (Lvl n))) = _
      rw [map_sub, map_div₀, hψD]
    have e2 : (fun i => psiF φ (ofL (toL ((Run.ofP q : Frac (Lvl n)) * ofL (g i))))) =
        fun i => psiF φ (Run.ofP q : Frac (Lvl n)) * psiF φ (ofL (g i)) := funext fun i => by
      show psiF φ ((Run.ofP q : Frac (Lvl n)) * ofL (g i)) = _
      rw [map_mul]
    rw [e1, e2] at hsp
    have hdq := spans_divQ (psiF φ (ofL f)) (fun i => psiF φ (ofL (g i))) (psiF φ (Run.ofP q : Frac (Lvl n))) hqf _ hsp
    have hmap : ParamRdeAns.map (psiF φ) ⟨a₀.r, fun j => a₀.f j / (Run.ofP q : Frac (Lvl n)), a₀.s, a₀.A,
        fun l => a₀.W l / (Run.ofP q : Frac (Lvl n))⟩ = divQ (psiF φ (Run.ofP q : Frac (Lvl n))) (ParamRdeAns.map (psiF φ) a₀) := by
      simp only [ParamRdeAns.map, divQ, map_div₀]
    rw [hmap]
    exact hdq

end Risch.P11b

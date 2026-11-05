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

end Risch.P11b

import Risch.P11b.Spec.ExpLevel
import Risch.P11b.Spec.LiReduce

/-!
# P11b: LimitedIntegrateReduce at an exp level, the `f = 0` driver (`paramExpLI_spec`)

`paramExpLI η₀ below g = coreG .exp η₀ below 0 g (liReduceExp η₀ g)` (p.248, Cor. 7.2.1): the
front is `liFront_spec`, the core is `coreG_spans`/`coreG_ansCheck`. No question is asked at this
level; the cited questions are the level below's, lifted.
-/

universe u

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open scoped Differential

set_option linter.unusedSectionVars false

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

set_option maxHeartbeats 1600000 in
/-- **LimitedIntegrateReduce at an exp level** (`paramExpLI`, p.248, Cor. 7.2.1): the `f = 0`
driver without questions at that level (statements v4 `paramExpLI_spec`). -/
theorem paramExpLI_spec (hreg : IsRegularTower (T'.snoc (.exp b0))) (below : BelowP T')
    (hb : BelowSpec T' C below) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    BelowSpec (T'.snoc (.exp b0)) C (fun f _ g =>
      if f = 0 then (paramExpLI (T'.D b0) below (fun i => ofL (g i))).map fun r =>
        (r.1, r.2.map (PLDQ.lift (.exp b0))) else none) := by
  classical
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro f M g a qs h
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  by_cases hf : f = 0
  swap
  · simp only [hf, ↓reduceIte] at h; cases h
  simp only [hf, ↓reduceIte] at h
  subst hf
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  cases hre
  set φ := emb C n
  letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
  letI : Differential (RatFunc (MO C n)) :=
    ⟨monomialDerivation (algebraMap (MO C n)[X] (RatFunc (MO C n))
      (pm φ (Kind.exp.tp (T'.D b0))))⟩
  have hD : ∀ x, φ (T'.D x) = (φ x)′ := fun x => emb_D C T' x
  have hψD : ∀ x : Frac (Lvl n), psiF φ (x′) = (psiF φ x)′ :=
    fun x => psiF_derivG φ hD _ x
  have hηm := not_isLogDerivRadical_emb T' b0 hreg C
  have hnc : ModelNoNewConstants (Polynomial.C (φ (T'.D b0)) * X) :=
    modelNoNewConstants_of_hyperexp _ hηm
  have hpη : pm φ (Kind.exp.tp (T'.D b0)) = Polynomial.C (φ (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  have h0 : psiF φ (ofL (0 : Lvl (n + 1))) = 0 := map_zero _
  suffices H : (ParamRdeAns.map (psiF φ) r.1).Check (psiF φ 0)
      (fun i => psiF φ (ofL (g i))) ∧ ((∀ q ∈ r.2, ¬ q.Holds) →
        (ParamRdeAns.map (psiF φ) r.1).Spans (psiF φ 0) (fun i => psiF φ (ofL (g i)))) by
    have hMD := MD_exp_eq T' b0 C
    simp only [BelowSpec] at *
    rw [hMD]
    refine ⟨?_, fun hq => ?_⟩
    · show (ParamRdeAns.map (psiF φ) r.1).Check (psiF φ (ofL 0)) _
      rw [h0, ← map_zero (psiF φ)]
      exact H.1
    · show (ParamRdeAns.map (psiF φ) r.1).Spans (psiF φ (ofL 0)) _
      rw [h0, ← map_zero (psiF φ)]
      refine H.2 fun q hq' => ?_
      have := hq (q.lift (.exp b0)) (List.mem_map.mpr ⟨q, hq', rfl⟩)
      rwa [PLDQ.lift_holds] at this
  have hr' : coreG .exp (T'.D b0) below 0 (fun i => ofL (g i))
      (liReduceExp (T'.D b0) (fun i => ofL (g i))) = some r := hr
  refine ⟨?_, fun hq => ?_⟩
  · have h1 := coreG_ansCheck Kind.exp (T'.D b0) _ below 0 (fun i => ofL (g i)) r.1 r.2 hr'
    have h2 := (ansCheckX_iff _ _ _).mp h1
    exact (ParamRdeAns.check_map_iff (psiF φ) hψD _ _ r.1).mpr h2
  · have hfront := liFront_spec φ hD (T'.D b0) hnc hηm (fun i => ofL (g i))
    exact coreG_spans φ hD Kind.exp (T'.D b0) below (fun q => ¬ q.Holds)
      (fun b' M' rhs a' qs' hbe hg' => (hb b' M' rhs a' qs' hbe).2 hg')
      (by rw [hpη]; exact degree_implicitDeriv_exp_le _) (by rw [hpη]; exact hnc)
      0 (fun i => ofL (g i)) _ hfront r.1 r.2 hr' hq

end Risch.P11b

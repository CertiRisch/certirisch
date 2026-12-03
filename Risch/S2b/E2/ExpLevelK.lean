import Risch.S2b.E2.ExpFrontK
import Risch.S2b.E2.OracleMK
import Risch.S2b.E2.WeakNormModel
import Risch.P11b.Spec.ExpLI

/-!
# ADR 0051 (S2b), stage E2-d2: the exp level's parametric driver over `K₀` (`paramExpXK`,
`paramExpLI`)

`K₀` copies of `Risch.P11b`'s `MD_exp_eq`, `paramExpX0_spans`, `paramExpX_spec`
(`Risch/P11b/Spec/ExpLevel.lean`) and `paramExpLI_spec` (`Risch/P11b/Spec/ExpLI.lean`), in the
model `MO C n` (`MDK C κ`, `embK C κ`), with the contract `BelowSpecK` (E2-a). The generic layers
(`coreG_spans`, `coreG_ansCheck`, `liFront_spec`, `viaWeak_some`, `spans_divQ`) are used unchanged;
the front end is `expFrontK_spec`, its questions' bounds E2-b's `sdStageK_m`/`bdStageK_m`, and weak
normalization E2-c's `wn_model_paramK` (lawful `ops`).

* `paramExpXK_spec`: S1 at an exp level (`drvsK`'s exp-level `param`).
* `paramExpLIK_spec`: LimitedIntegrateReduce's `f = 0` driver (`drvsK`'s exp-level `li` reads it).
-/

namespace Risch.S2b

open Polynomial Risch Risch.S2 Risch.Exp Risch.Run Risch.Rde Risch.P11b
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]
variable {n : ℕ} (T' : TowerK K₀ n) (b0 : LvlK K₀ n) (C : Type u) [Field C] [IsAlgClosed C]
  [CharZero C] (κ : K₀ →+* C)

local notation "φk" => algebraMap (MO C n)[X] (RatFunc (MO C n))

/-- The model derivation at an exp level is the monomial derivation of `coreG_spans`
(`MD_exp_eq`). -/
theorem MDK_exp_eq : MDK C κ (T'.snoc (.exp b0)) =
    (letI : Differential (MO C n) := ⟨MDK C κ T'⟩
    monomialDerivation (φk (pm (embK C κ n) (Kind.exp.tp (T'.D b0))))) := by
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  show monomialDerivation (RatFunc.C (embK C κ n (T'.D b0)) * RatFunc.X) = _
  congr 1
  simp [Kind.tp, pm_mul, pm_C, pm_X, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- **The exp front end with the core over `K₀`: spanning for `paramExpX0K`**
(`paramExpX0_spans`; weakly normalized `f`). -/
theorem paramExpX0K_spans (orc : ElemOracleFamK K₀) (hc : E1b.OracleCorrectAllK orc)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (below : BelowP T')
    (hb : BelowSpecK T' C κ below)
    {M : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin M → LvlK K₀ (n + 1))
    (a : ParamRdeAns (Frac (LvlK K₀ n)) M) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : paramExpX0K orc T' b0 below f g = some (a, qs))
    (hwn : letI : Differential (MO C n) := ⟨MDK C κ T'⟩
      IsWeaklyNormalized (Polynomial.C (embK C κ n (T'.D b0)) * X) (psiF (embK C κ n) (ofLK f)))
    (hq : ∀ q ∈ qs, ¬ q.HoldsK) :
    letI : Differential (MO C n) := ⟨MDK C κ T'⟩
    letI : Differential (RatFunc (MO C n)) :=
      ⟨monomialDerivation (φk (pm (embK C κ n) (Kind.exp.tp (T'.D b0))))⟩
    (ParamRdeAns.map (psiF (embK C κ n)) a).Spans (psiF (embK C κ n) (ofLK f))
      (fun i => psiF (embK C κ n) (ofLK (g i))) := by
  classical
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hD : ∀ x, embK C κ n (T'.D x) = (embK C κ n x)′ := fun x => embK_D C κ T' x
  have hηm := not_isLogDerivRadical_embK C κ T' b0 hreg
  have hnc : ModelNoNewConstants (Polynomial.C (embK C κ n (T'.D b0)) * X) :=
    modelNoNewConstants_of_hyperexp _ hηm
  have hpη : pm (embK C κ n) (Kind.exp.tp (T'.D b0)) =
      Polynomial.C (embK C κ n (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  unfold paramExpX0K at h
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
  have hq₁ : ∀ q ∈ qs₁, ¬ q.HoldsK := fun q hq' => hq q (by simp [hq'])
  have hq₂ : ∀ q ∈ qs₂, ¬ q.HoldsK := fun q hq' => hq q (by simp [hq'])
  have hqc : ∀ q ∈ r.2, ¬ q.HoldsK := fun q hq' => by
    have := hq (q.liftK (.exp b0))
      (by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨q, hq', rfl⟩)
    rwa [PLDQ.liftK_holdsK] at this
  have hfront := expFrontK_spec T' b0 (embK C κ n) hD hnc hηm orc f g F hF hsd hbd hwn
    (sdStageK_m T' b0 orc C κ hc hreg F hsd hq₁) (bdStageK_m T' b0 orc C κ hc hreg _ hbd hq₂)
  exact coreG_spans (embK C κ n) hD Kind.exp (T'.D b0) below (fun q => ¬ q.HoldsK)
    (fun b' M' rhs a' qs' hbe hg' => (hb b' M' rhs a' qs' hbe).2 hg')
    (by rw [hpη]; exact degree_implicitDeriv_exp_le _) (by rw [hpη]; exact hnc)
    (ofLK f) (fun i => ofLK (g i)) _ hfront r.1 r.2 hr hqc

set_option maxHeartbeats 1600000 in
/-- **S1 at an exp level over `K₀`** (`paramExpX_spec`: weak normalization, p.219, p.221, p.229,
the core): `drvsK`'s exp-level driver meets `BelowSpecK`, given the level below's contract, a
correct oracle and lawful `ops`. -/
theorem paramExpXK_spec (orc : ElemOracleFamK K₀) (hc : E1b.OracleCorrectAllK orc)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (ops : ExpOps K₀ (LvlK K₀ n))
    (hl : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; WN.OpsLawful ops (LvlK.cst n))
    (below : BelowP T') (hb : BelowSpecK T' C κ below) :
    BelowSpecK (T'.snoc (.exp b0)) C κ (fun f _ g => paramExpXK orc ops T' b0 below f g) := by
  classical
  intro f M g a qs h
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  set φ := embK C κ n
  letI : Differential (Frac (LvlK K₀ n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
  letI : Differential (RatFunc (MO C n)) :=
    ⟨monomialDerivation (φk (pm φ (Kind.exp.tp (T'.D b0))))⟩
  have hψD : ∀ x : Frac (LvlK K₀ n), psiF φ (x′) = (psiF φ x)′ :=
    fun x => psiF_derivG φ (fun y => embK_D C κ T' y) _ x
  suffices H : (ParamRdeAns.map (psiF φ) a).Check (psiF φ (ofLK f))
      (fun i => psiF φ (ofLK (g i))) ∧ ((∀ q ∈ qs, ¬ q.HoldsK) →
        (ParamRdeAns.map (psiF φ) a).Spans (psiF φ (ofLK f)) (fun i => psiF φ (ofLK (g i)))) by
    have hMD := MDK_exp_eq T' b0 C κ
    simp only [BelowSpecK] at *
    rw [hMD]
    exact H
  have hP : paramExpXK orc ops T' b0 below f g = some (a, qs) := h
  set q := (weakNormWitK ops (T'.D b0) (ofLK f)).1 with hqdef
  have hpsiP : ∀ p : Poly (LvlK K₀ n), psiF φ (ofP p) = φk (pm φ p) := fun p => by
    rw [ofP, psiF_mk, rm_ofPoly]
  have hderP : ∀ p : Poly (LvlK K₀ n), psiF φ ((ofP p)′) =
      psiF φ (ofP (Poly.polyDM (Kind.exp.tp (T'.D b0)) p)) := fun p => by
    rw [hψD, hpsiP, hpsiP, pm_polyDM φ (fun y => embK_D C κ T' y),
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    rfl
  have hwnq := wn_model_paramK C κ T' b0 hreg ops hl f
  have hx := viaWeak_some (K := LvlK K₀ n) (Q := PLDQ (T'.snoc (.exp b0)))
    (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) q
    (fun f' _ g' => paramExpX0K orc T' b0 below (toLK f') (fun i => toLK (g' i))) (ofLK f)
    (fun i => ofLK (g i)) a qs hP
  dsimp only at hx
  obtain ⟨hq0, hcase⟩ := hx
  rcases hcase with ⟨hq1, hP1⟩ | ⟨hq1, a₀, hinner, ha, hchk⟩
  · -- already weakly normalized
    have hP' : paramExpX0K orc T' b0 below f g = some (a, qs) := hP1
    have hwn : IsWeaklyNormalized (Polynomial.C (embK C κ n (T'.D b0)) * X)
        (psiF φ (ofLK f)) := by
      rw [← hqdef, hq1, polyDM_one, map_sub, map_div₀, hpsiP, hpsiP, pm_zero, pm_one, map_zero,
        zero_div, sub_zero] at hwnq
      exact hwnq
    refine ⟨?_, fun hq => paramExpX0K_spans T' b0 C κ orc hc hreg below hb f g a qs hP' hwn hq⟩
    have h1 := K1.paramExpX0K_ansCheck T' b0 orc below f g a qs hP'
    have h2 := (ansCheckX_iff _ _ _).mp h1
    exact (ParamRdeAns.check_map_iff (psiF φ) hψD _ _ a).mpr h2
  · refine ⟨(ParamRdeAns.check_map_iff (psiF φ) hψD _ _ _).mpr ((ansCheckX_iff _ _ _).mp hchk),
      fun hq => ?_⟩
    subst ha
    have hqf : psiF φ (Run.ofP q : Frac (LvlK K₀ n)) ≠ 0 := (_root_.map_ne_zero _).mpr hq0
    have hwn : IsWeaklyNormalized (Polynomial.C (embK C κ n (T'.D b0)) * X)
        (psiF φ (ofLK (toLK (ofLK f - (Run.ofP q : Frac (LvlK K₀ n))′ /
          (Run.ofP q : Frac (LvlK K₀ n)))))) := by
      have e : psiF φ (ofLK (toLK (ofLK f - (Run.ofP q : Frac (LvlK K₀ n))′ /
          (Run.ofP q : Frac (LvlK K₀ n))))) = psiF φ (ofLK f -
          ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) q) /
            ofP q) := by
        show psiF φ (ofLK f - (Run.ofP q : Frac (LvlK K₀ n))′ / (Run.ofP q : Frac (LvlK K₀ n))) = _
        rw [map_sub, map_sub, map_div₀, map_div₀, hderP]
        rfl
      rw [e]; exact hwnq
    have hsp := paramExpX0K_spans T' b0 C κ orc hc hreg below hb
      (toLK (ofLK f - (Run.ofP q : Frac (LvlK K₀ n))′ / (Run.ofP q : Frac (LvlK K₀ n))))
      (fun i => toLK ((Run.ofP q : Frac (LvlK K₀ n)) * ofLK (g i))) a₀ qs hinner hwn hq
    have e1 : psiF φ (ofLK (toLK (ofLK f - (Run.ofP q : Frac (LvlK K₀ n))′ /
        (Run.ofP q : Frac (LvlK K₀ n))))) =
        psiF φ (ofLK f) - (psiF φ (Run.ofP q : Frac (LvlK K₀ n)))′ /
          psiF φ (Run.ofP q : Frac (LvlK K₀ n)) := by
      show psiF φ (ofLK f - (Run.ofP q : Frac (LvlK K₀ n))′ / (Run.ofP q : Frac (LvlK K₀ n))) = _
      rw [map_sub, map_div₀, hψD]
    have e2 : (fun i => psiF φ (ofLK (toLK ((Run.ofP q : Frac (LvlK K₀ n)) * ofLK (g i))))) =
        fun i => psiF φ (Run.ofP q : Frac (LvlK K₀ n)) * psiF φ (ofLK (g i)) := funext fun i => by
      show psiF φ ((Run.ofP q : Frac (LvlK K₀ n)) * ofLK (g i)) = _
      rw [map_mul]
    rw [e1, e2] at hsp
    have hdq := spans_divQ (psiF φ (ofLK f)) (fun i => psiF φ (ofLK (g i)))
      (psiF φ (Run.ofP q : Frac (LvlK K₀ n))) hqf _ hsp
    have hmap : ParamRdeAns.map (psiF φ) ⟨a₀.r, fun j => a₀.f j / (Run.ofP q : Frac (LvlK K₀ n)),
        a₀.s, a₀.A, fun l => a₀.W l / (Run.ofP q : Frac (LvlK K₀ n))⟩ =
        divQ (psiF φ (Run.ofP q : Frac (LvlK K₀ n))) (ParamRdeAns.map (psiF φ) a₀) := by
      simp only [ParamRdeAns.map, divQ, map_div₀]
    rw [hmap]
    exact hdq

set_option maxHeartbeats 1600000 in
/-- **LimitedIntegrateReduce at an exp level over `K₀`** (`paramExpLI_spec`, p.248, Cor. 7.2.1):
the `f = 0` driver, without questions at that level, meets `BelowSpecK`. -/
theorem paramExpLIK_spec (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (below : BelowP T')
    (hb : BelowSpecK T' C κ below) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    BelowSpecK (T'.snoc (.exp b0)) C κ (fun f _ g =>
      if f = 0 then (paramExpLI (T'.D b0) below (fun i => ofLK (g i))).map fun r =>
        (r.1, r.2.map (PLDQ.liftK (.exp b0))) else none) := by
  classical
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  intro f M g a qs h
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  by_cases hf : f = 0
  swap
  · simp only [hf, ↓reduceIte] at h; cases h
  simp only [hf, ↓reduceIte] at h
  subst hf
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  cases hre
  set φ := embK C κ n
  letI : Differential (Frac (LvlK K₀ n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
  letI : Differential (RatFunc (MO C n)) :=
    ⟨monomialDerivation (algebraMap (MO C n)[X] (RatFunc (MO C n))
      (pm φ (Kind.exp.tp (T'.D b0))))⟩
  have hD : ∀ x, φ (T'.D x) = (φ x)′ := fun x => embK_D C κ T' x
  have hψD : ∀ x : Frac (LvlK K₀ n), psiF φ (x′) = (psiF φ x)′ :=
    fun x => psiF_derivG φ hD _ x
  have hηm := not_isLogDerivRadical_embK C κ T' b0 hreg
  have hnc : ModelNoNewConstants (Polynomial.C (φ (T'.D b0)) * X) :=
    modelNoNewConstants_of_hyperexp _ hηm
  have hpη : pm φ (Kind.exp.tp (T'.D b0)) = Polynomial.C (φ (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  have h0 : psiF φ (ofLK (0 : LvlK K₀ (n + 1))) = 0 := map_zero _
  suffices H : (ParamRdeAns.map (psiF φ) r.1).Check (psiF φ 0)
      (fun i => psiF φ (ofLK (g i))) ∧ ((∀ q ∈ r.2, ¬ q.HoldsK) →
        (ParamRdeAns.map (psiF φ) r.1).Spans (psiF φ 0) (fun i => psiF φ (ofLK (g i)))) by
    have hMD := MDK_exp_eq T' b0 C κ
    simp only [BelowSpecK] at *
    rw [hMD]
    refine ⟨?_, fun hq => ?_⟩
    · show (ParamRdeAns.map (psiF φ) r.1).Check (psiF φ (ofLK 0)) _
      rw [h0, ← map_zero (psiF φ)]
      exact H.1
    · show (ParamRdeAns.map (psiF φ) r.1).Spans (psiF φ (ofLK 0)) _
      rw [h0, ← map_zero (psiF φ)]
      refine H.2 fun q hq' => ?_
      have := hq (q.liftK (.exp b0)) (List.mem_map.mpr ⟨q, hq', rfl⟩)
      rwa [PLDQ.liftK_holdsK] at this
  have hr' : coreG .exp (T'.D b0) below 0 (fun i => ofLK (g i))
      (liReduceExp (T'.D b0) (fun i => ofLK (g i))) = some r := hr
  refine ⟨?_, fun hq => ?_⟩
  · have h1 := coreG_ansCheck Kind.exp (T'.D b0) _ below 0 (fun i => ofLK (g i)) r.1 r.2 hr'
    have h2 := (ansCheckX_iff _ _ _).mp h1
    exact (ParamRdeAns.check_map_iff (psiF φ) hψD _ _ r.1).mpr h2
  · have hfront := liFront_spec φ hD (T'.D b0) hnc hηm (fun i => ofLK (g i))
    exact coreG_spans φ hD Kind.exp (T'.D b0) below (fun q => ¬ q.HoldsK)
      (fun b' M' rhs a' qs' hbe hg' => (hb b' M' rhs a' qs' hbe).2 hg')
      (by rw [hpη]; exact degree_implicitDeriv_exp_le _) (by rw [hpη]; exact hnc)
      0 (fun i => ofLK (g i)) _ hfront r.1 r.2 hr' hq

end Risch.S2b

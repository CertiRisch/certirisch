import Risch.P11b.Spec.BaseTotal
import Risch.P11b.Spec.LogDeriv3Total
import Risch.P11b.Spec.Drvs

/-!
# P11b: the drivers never fail on a regular tower (S2 `drvs_param_ne_none`, S6b `drvs_li_total`)

One induction over the tower. A level's parametric driver answers when the level below answers
with checked answers (S1's `Check`, through `check_map_iff`), its LimitedIntegrate answers
without `.fail` and P9b answers (`logDeriv3_ne_none`). LimitedIntegrate answers whenever the
parametric driver it reads does (`liFromParam_total`), or by P10 on log towers.
-/

universe u

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- `liFromParam` answers, never with `.fail`, when the parametric answer exists. -/
theorem liFromParam_total {n : ℕ} {Q : Type} (ans : Option (ParamRdeAns (Lvl n) 2 × List Q))
    (h : ans ≠ none) : ∃ r qs, liFromParam ans = some (r, qs) ∧ r ≠ .fail := by
  rcases ans with _ | ⟨a, qs⟩
  · exact absurd rfl h
  unfold liFromParam liFromParamK
  dsimp only
  split
  · exact ⟨_, _, rfl, fun h => by cases h⟩
  · exact ⟨_, _, rfl, fun h => by cases h⟩

/-- An answering parametric driver answers with checked answers (S1's `Check`). -/
theorem param_checked (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (h : ∀ f M g, (drvs orc T).param f M g ≠ none) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∀ b' M rhs, ∃ a qs, (drvs orc T).param b' M rhs = some (a, qs) ∧
      ansCheckX b' rhs a = true := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  intro b' M rhs
  obtain ⟨⟨a, qs⟩, ha⟩ := Option.ne_none_iff_exists'.mp (h b' M rhs)
  let C := AlgebraicClosure ℚ
  letI : Differential (MO C n) := ⟨MD C T⟩
  have hchk := (drvs_param_spec C orc hc T hreg b' rhs a qs ha).1
  exact ⟨a, qs, ha, (ansCheckX_iff _ _ _).mpr
    ((ParamRdeAns.check_map_iff (emb C n) (fun x => emb_D C T x) _ _ a).mp hchk)⟩

/-- **LimitedIntegrateReduce answers** at an exp level, given a level below that answers with
checked answers. -/
theorem paramExpLI_isSome {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (below : BelowP T')
    (hb : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} (g : Fin m → Frac (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ∃ r, paramExpLI (T'.D b0) below g = some r := by
  classical
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  let C := AlgebraicClosure ℚ
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hD : ∀ x, emb C n x′ = (emb C n x)′ := fun x => emb_D C T' x
  have hηm := not_isLogDerivRadical_emb T' b0 hreg C
  have hpη : pm (emb C n) (Kind.exp.tp (T'.D b0)) = Polynomial.C (emb C n (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  have hnc : ModelNoNewConstants (pm (emb C n) (Kind.exp.tp (T'.D b0))) := by
    rw [hpη]; exact modelNoNewConstants_of_hyperexp _ hηm
  obtain ⟨hback, ha0, hH0⟩ := liFront_back (emb C n) hD (T'.D b0) g
  exact coreG_isSome (emb C n) hD Kind.exp (T'.D b0) below hb hnc 0 g _ hback ha0 hH0

/-- The log level's parametric driver answers. -/
theorem drvs_log_param_ne (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (ih1 : ∀ f M g, (drvs orc T').param f M g ≠ none)
    (ih2 : ∀ f w, ∃ r qs, (drvs orc T').li f w = some (r, qs) ∧ r ≠ .fail) :
    ∀ f M g, (drvs orc (T'.snoc (.log u hu))).param f M g ≠ none := by
  classical
  have hreg' := IsRegularTower.of_snoc hreg
  have hb := param_checked orc hc T' hreg' ih1
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  intro f M g
  let C := AlgebraicClosure ℚ
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hD : ∀ x, emb C n x′ = (emb C n x)′ := fun x => emb_D C T' x
  have hnc : ModelNoNewConstants (pm (emb C n) (Kind.prim.tp (T'.D u / u))) := by
    have hpη : pm (emb C n) (Kind.prim.tp (T'.D u / u)) =
        Polynomial.C (emb C n (T'.D u / u)) := by simp [Kind.tp, pm_C]
    rw [hpη]; exact MO_log_noNewConstants hreg C
  have hldy : ∀ α z qs, logDeriv3 orc T' α = some (.yes z, qs) → z ≠ 0 ∧ α = z′ / z := by
    intro α z qs h
    have := logDeriv3_spec orc hc T' hreg' α
    rw [h] at this
    exact this
  obtain ⟨a, qs, ha, -⟩ := paramPrimX_isSome (emb C n) hD (T'.D u / u) hnc
    (drvs orc T').li ih2 (logDeriv3 orc T') (logDeriv3_ne_none orc hc T' hreg') hldy
    (drvs orc T').param hb (ofL f) (fun i => ofL (g i))
  show (paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
    (ofL f) (fun i => ofL (g i))).map (fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) ≠ none
  rw [ha]
  simp

/-- The log level's LimitedIntegrate answers. -/
theorem drvs_log_li_total (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (hparam : ∀ f M g, (drvs orc (T'.snoc (.log u hu))).param f M g ≠ none) (f w : Lvl (n + 1)) :
    ∃ r qs, (drvs orc (T'.snoc (.log u hu))).li f w = some (r, qs) ∧ r ≠ .fail := by
  by_cases hL : T'.isLogB = true
  · have hT : (T'.snoc (.log u hu)).IsLogTower := (Tower.isLogB_iff T').mp hL
    refine ⟨_, [], ?_, limitedIntegrateX_ne_fail _ hT hreg f w⟩
    show (if T'.isLogB then _ else _) = _
    rw [if_pos hL]
  · have e : (drvs orc (T'.snoc (.log u hu))).li f w =
        liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) := by
      show (if T'.isLogB then _ else _) = _
      rw [if_neg hL]
      rfl
    rw [e]
    exact liFromParam_total _ (hparam 0 2 _)

/-- The exp level's LimitedIntegrate answers. -/
theorem drvs_exp_li_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (ih1 : ∀ f M g, (drvs orc T').param f M g ≠ none) (f w : Lvl (n + 1)) :
    ∃ r qs, (drvs orc (T'.snoc (.exp b0))).li f w = some (r, qs) ∧ r ≠ .fail := by
  have hb := param_checked orc hc T' (IsRegularTower.of_snoc hreg) ih1
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have e : (drvs orc (T'.snoc (.exp b0))).li f w =
      liFromParam (n := n + 1)
        ((paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w]).map
          fun r => (r.1, r.2.map (PLDQ.lift (.exp b0)))) := rfl
  rw [e]
  apply liFromParam_total
  have hX := paramExpLI_isSome T' b0 hreg (drvs orc T').param hb (m := 2) ![ofL f, -ofL w]
  have hne := Option.ne_none_iff_exists'.mpr hX
  exact fun h => hne (Option.map_eq_none_iff.mp h)

/-- The exp level's parametric driver answers. -/
theorem drvs_exp_param_ne (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (ih1 : ∀ f M g, (drvs orc T').param f M g ≠ none) :
    ∀ f M g, (drvs orc (T'.snoc (.exp b0))).param f M g ≠ none := by
  have hb := param_checked orc hc T' (IsRegularTower.of_snoc hreg) ih1
  intro f M g
  obtain ⟨a, qs, ha, -⟩ := paramExpX_isSome T' b0 orc hc hreg (drvs orc T').param hb f g
  show paramExpX orc T' b0 (drvs orc T').param f g ≠ none
  rw [ha]
  simp

/-- **S2 and S6b together, by induction on the tower.** -/
theorem drvs_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) :
    ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
      (∀ f M g, (drvs orc T).param f M g ≠ none) ∧
        ∀ f w, ∃ r qs, (drvs orc T).li f w = some (r, qs) ∧ r ≠ .fail
  | 0, .base, _ => by
    refine ⟨fun f M g => ?_, fun f w =>
      ⟨_, [], rfl, limitedIntegrateX_ne_fail Tower.base trivial IsRegularTower.base f w⟩⟩
    obtain ⟨a, ha, -⟩ := baseParamW_isSome f g
    show (baseParamW f g).map (fun a => (a, [])) ≠ none
    rw [ha]
    simp
  | _, .snoc T' (.log u hu), hreg => by
    obtain ⟨ih1, ih2⟩ := drvs_total orc hc T' (IsRegularTower.of_snoc hreg)
    have hparam := drvs_log_param_ne orc hc T' u hu hreg ih1 ih2
    exact ⟨hparam, drvs_log_li_total orc T' u hu hreg hparam⟩
  | _, .snoc T' (.exp b0), hreg => by
    obtain ⟨ih1, -⟩ := drvs_total orc hc T' (IsRegularTower.of_snoc hreg)
    exact ⟨drvs_exp_param_ne orc hc T' b0 hreg ih1, drvs_exp_li_total orc hc T' b0 hreg ih1⟩

/-- **S2: the parametric driver never fails on a regular tower** (statements v4
`drvs_param_ne_none`). -/
theorem drvs_param_ne_none (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) :
    (drvs orc T).param f M g ≠ none :=
  (drvs_total orc hc T hreg).1 f M g

/-- **S6b: LimitedIntegrate never fails on a regular tower** (statements v4 `drvs_li_total`). -/
theorem drvs_li_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f w : Lvl n) :
    ∃ r qs, (drvs orc T).li f w = some (r, qs) ∧ r ≠ .fail :=
  (drvs_total orc hc T hreg).2 f w

end Risch.P11b

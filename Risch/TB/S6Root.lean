import Risch.TB.Pass
import Risch.TB.S6Undef
import Risch.TB.NL.RootN

/-!
# ADR 0055 stage 2b-ii-a′: TB-S6's `rootOverLog` clause, and TB-S6

In class, every pass starts in the walk's invariant (`pinv_start`), so it neither refuses
`rootOverLog` nor asks for a tower rescale (`bpass_nr`, from `walk_all` and `exit_l5`); by induction
over the restarts, the run never makes a tower rescale (`reached_scale`), so pass 1 never refuses
`rootOverLog` (`loopA_ne_root`). The builder's `rootOverLog` is claimed only on `sfIn` inputs, so it
means what TB-D8 says (`buildFQ_rootOverLog`); with the other three clauses, TB-S6
(`buildFQ_refused_meaning`).
-/

namespace Risch.TB.L5

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 Risch.TB.Sat Risch.TB.SF CompPoly
open Risch.M2I Risch.PF Risch.Run Risch.FF Risch.Analytic
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

/-- **A pass's initial state** is in the walk's invariant. -/
theorem pinv_start (hκ : ∀ c, (κ'' c)′ = 0) (κ : K₀ →+* ℂ) (rn : BRun K)
    (m0 : Option (Mirror K₀)) :
    PInv φ κ'' S e₀ κ rn 0 (⟨StC.init, [], [], [], [], [], [], m0, []⟩ : BSt K₀ K) :=
  ⟨RI.init hκ, ⟨⟨.base, .base⟩, (fun pv h => by cases h)⟩, (fun e he => by cases he),
    IsRegularTowerK.base, ⟨ShOK.init _, (fun e he => by cases he), (fun e he => by cases he)⟩,
    ⟨_, SIc.init rn⟩, rfl⟩

/-- **A pass in class** (with no tower rescale in its choices) neither refuses `rootOverLog` nor
asks for a tower rescale. -/
theorem bpass_nr (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₀ K} {rn : BRun K}
    (hscale : rn.scale = []) (hlc : rn.lc = []) {b' : BSt K₀ K} :
    bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []) ≠ .fail .rootOverLog b' ∧
      ∀ upd p, bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []) ≠ .rescale upd p b' := by
  have hκ' : ∀ c, (κ'' c)′ = 0 := fun c => by rw [hκ]; exact const_deriv z₀ _
  obtain ⟨m, hP, h | h⟩ := walk_all hι κ hκ hSP hdef hsf (fun c hc => cst_mem_mapC hι hc)
    (cf := cf) hscale hlc (e₀.mapC φ).subterms.length 0 _ (pinv_start hκ' κ rn _)
  · unfold bpass
    rw [List.range_eq_range', h]
    exact ⟨(fun h' => by cases h'), fun _ _ h' => by cases h'⟩
  · unfold bpass
    rw [List.range_eq_range', h]
    exact exit_l5 hι κ hκ hdef hsf hch hP

/-- **No tower rescale in class**: every choice the run reaches has no tower scale. -/
theorem reached_scale (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₀ K} {rn : BRun K}
    (hr : Reached cf (e₀.mapC φ).subterms e₀.subterms rn) : rn.scale = [] ∧ rn.lc = [] := by
  induction hr with
  | init => exact ⟨rfl, rfl⟩
  | step _ hs ih =>
    unfold loopStep at hs
    dsimp only at hs
    split at hs
    · rename_i upd p b hb
      exact ((bpass_nr hι κ hκ hSP hdef hsf hch ih.1 ih.2).2 upd p hb).elim
    all_goals first
      | (split_ifs at hs; cases hs; exact ih)
      | cases hs

/-- **Pass 1 never refuses `rootOverLog` in class.** -/
theorem loopA_ne_root (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₀ K} (f : ℕ) (tw : Bool)
    (b0 b : BSt K₀ K) :
    (loopA cf (e₀.mapC φ).subterms e₀.subterms f {} tw b0).1 ≠ .fail .rootOverLog b := by
  intro h
  obtain ⟨rn', hr, hp⟩ := Ex.loopA_fail _ _ _ _ .init _ _ (by intro m h'; cases h') h
  obtain ⟨h1, h2⟩ := reached_scale hι κ hκ hSP hdef hsf hch hr
  exact (bpass_nr hι κ hκ hSP hdef hsf hch h1 h2).1 hp

end Risch.TB.L5

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.TB.AI Risch.TB.SF Risch.Analytic

theorem pickC_ne_root {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] (cf : BCfg K₀ K) (e₀ : ExprK K₀) :
    ∀ (cs : List (RepCertC K₀ K)) (i : ℕ) (m : Option String),
      (pickC cf e₀ cs i m).1 ≠ .error .rootOverLog
  | [], i, m => by simp [pickC]
  | c :: cs, i, m => by
    unfold pickC
    split
    · simp
    · exact pickC_ne_root cf e₀ cs _ _

/-- **(ADR 0063 S2-S4, the `noLedgerB` case)** Pass 1 never refuses `rootOverLog` when its run
keeps an empty ledger (no constant symbol) and the input is in class. -/
theorem loopA_ne_root_nl (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hn : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (b : BSt (FQ k) (FQ (k + nEL e₀))) :
    (loopA (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
      (fuelOf e₀) {} false BSt.init).1 ≠ .fail .rootOverLog b :=
  NL.loopA_ne_root_nl' (φ := liftHom k (nEL e₀)) (liftHom k (nEL e₀)).injective (κ := κ)
    (fun _ => rfl) hdef hch (fun _ hr => NL.noLedgerB_reached hn hr) (fuelOf e₀) false BSt.init b

/-- **TB-S6's `rootOverLog` clause** (v6, ADR 0063 S2-S4): a `rootOverLog` refusal means the input's
chain is transcendental nowhere it is defined at real parameter values. The refusal is claimed only
on `sfIn` inputs (stage 2b-ii-a′'s class walk) or on runs whose pass 1 keeps an empty
ledger (`loopA_ne_root_nl`). -/
theorem buildFQ_rootOverLog (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : buildFQ rep k e₀ = .error .rootOverLog) : RefuseC.Meaning e₀ .rootOverLog := by
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  unfold buildFQ buildC buildCT at h
  dsimp only at h
  split at h
  · rename_i w b _ _ hla
    simp only [Except.error.injEq] at h
    split_ifs at h with h1 h2
    subst h
    intro κ r hκ hdef hch
    cases hs : sfIn e₀ with
    | true =>
      have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hs
      exact L5.loopA_ne_root (φ := liftHom k (nEL e₀)) hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy)
        hdef hsf hch (cf := cfFQ rep k (nEL e₀)) (fuelOf e₀) false BSt.init b (congrArg Prod.fst hla)
    | false =>
      have hn : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true := by
        cases hb : noLedgerB (cfFQ rep k (nEL e₀)) e₀ with
        | true => rfl
        | false => exact absurd ⟨rfl, hs, hb⟩ h1
      exact loopA_ne_root_nl rep k e₀ hn κ r hκ hdef hch b (congrArg Prod.fst hla)
  all_goals
    repeat' (split at h)
    all_goals first | exact (pickC_ne_root _ _ _ _ _ h).elim | simp at h

/-- **TB-S6 (stage 2b-ii-a′). Refusals mean what they say**, for every representative: `undefined`
(stage 2b-i/2b-ii-a), `rootOverLog` (this stage), `outOfScope` (nothing), `internal` (never, 2a). -/
theorem buildFQ_refused_meaning (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)
    (h : buildFQ rep k e₀ = .error why) : why.Meaning e₀ := by
  cases why with
  | undefined => exact buildFQ_undefined rep k e₀ h
  | rootOverLog => exact buildFQ_rootOverLog rep k e₀ h
  | outOfScope _ => trivial
  | internal m => exact absurd h (buildFQ_ne_internal rep k e₀ m)

end Risch.TB

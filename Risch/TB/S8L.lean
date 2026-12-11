import Risch.TB.NL.FreeL

/-!
# ADR 0063 S4-S2: TB-S8 on the class with independent ledger constants

The builder builds every input in class at `κ`, `r` that is `sfIn`, or whose pass 1 keeps an empty
ledger and pushes no witness generator, or (step 4) whose pass 1 pushes no witness generator and
whose ledger constants are independent over `κ(FQ k)` (`LedgerIndep`). The third case: pass 1 never
refuses `rootOverLog` (`loopA_ne_root_indep`), so the guard `"witness generator in pass 1"` never fires; no
restart repeats a charge (`loopA_no_repeat_indep`); the fuel suffices (`fuelOf_sufficient`); no
`undefined` follows a witness generator (none is pushed).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.TB.AI Risch.TB.SF Risch.Analytic

/-- **TB-S8 (ADR 0063 S4-S2, amended in place). The builder builds every input in class**: real
parameters, defined at `cS r`, a transcendental chain there, and `sfIn`, or `NoLedgerRun`, or
`NoWitRun` with the ledger constants independent (`LedgerIndep`). Every refusal is excluded:
`undefined` (TB-S6 against `ValidC`), `rootOverLog` (TB-S6 against `ChainTrans`), `internal` (never),
and `outOfScope`: not `"witness generator in pass 1"` (pass 1 refuses no `rootOverLog`: `sfIn`, `noLedgerB`,
or `loopA_ne_root_indep`), not the fuel (TB-S12), not a repeated charge (`loopA_no_repeat`,
`loopA_no_repeat_nl`, `loopA_no_repeat_indep`), not an `undefined` after a witness generator
(`bpass_undef_cls`; none in a witness-free run). -/
theorem buildFQ_complete (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨
      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :
    ∃ c, buildFQ rep k e₀ = .ok c := by
  rcases hsf with hsf | hsf | ⟨hw, hi⟩
  · exact buildFQ_complete_sfnl rep k e₀ κ r hκ hdef hch (.inl hsf)
  · exact buildFQ_complete_sfnl rep k e₀ κ r hκ hdef hch (.inr hsf)
  have hir := indepRun_of_ledgerIndep rep e₀ κ r hi
  cases hb : buildFQ rep k e₀ with
  | ok c => exact ⟨c, rfl⟩
  | error why =>
    exfalso
    cases why with
    | undefined => exact buildFQ_undefined rep k e₀ hb ⟨κ, r, hκ, hdef⟩
    | rootOverLog =>
      obtain ⟨b, hla⟩ := buildFQ_rootOverLog_fail rep k e₀ hb
      exact NL.loopA_ne_root_indep rep k e₀ κ r hdef hch hw hir (fuelOf e₀) false BSt.init b hla
    | internal m => exact buildFQ_ne_internal rep k e₀ m hb
    | outOfScope str =>
      have hb0 := hb
      unfold buildFQ buildC buildCT at hb
      dsimp only at hb
      split at hb
      · rename_i w b _ _ hla
        simp only [Except.error.injEq] at hb
        split_ifs at hb with h1 h2
        · exact NL.loopA_ne_root_indep rep k e₀ κ r hdef hch hw hir (fuelOf e₀) false BSt.init b
            (by rw [hla, h1.1])
        · obtain ⟨rn', hr, hp⟩ := Ex.loopA_fail _ _ _ _ .init RefuseC.undefined b
            (by intro m h'; cases h') (by rw [hla, h2.1])
          have hW := NL.NoWitRun.reached hw hr
          rw [hp] at hW
          have : NL.hasW b = true := h2.2
          rw [show NL.stOf (BR.fail RefuseC.undefined b) = b from rfl] at hW
          rw [hW] at this; cases this
        · subst hb
          rcases L5.loopA_oos _ _ _ _ _ _ (by rw [hla]) with hs | hs
          · exact fuelOf_sufficient rep k e₀ (.inr hw) (hs ▸ hb0)
          · subst hs
            exact NL.loopA_no_repeat_indep rep k e₀ κ r hdef hch hw hir (fuelOf e₀) false BSt.init b
              (congrArg Prod.fst hla)
      all_goals
        repeat' (split at hb)
        all_goals first | exact pickC_ne_oos _ _ _ _ _ _ hb | simp at hb

/-- **TB-S6's `rootOverLog` clause (v7, ADR 0063 S4-S3).** Wherever `e₀` is defined at real
parameter values and the run is in step 4's class there, a `rootOverLog` refusal means its chain is
not transcendental: a refusal is pass 1's own (`buildFQ_rootOverLog_fail`), and on the class TB-S8
builds a certificate. -/
theorem buildFQ_rootOverLog (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : buildFQ rep k e₀ = .error .rootOverLog) :
    RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ .rootOverLog := by
  intro κ r hκ hdef hsf hch
  obtain ⟨c, hc⟩ := buildFQ_complete rep k e₀ κ r hκ hdef hch hsf
  rw [h] at hc; cases hc

/-- **TB-S6 (v7; ADR 0063 S4-S3, `TowerBuilderFQ.refused_meaning`, amended: the meaning takes the
run's configuration). Refusals mean what they say**, for every representative: `undefined` (stage
2b-i/2b-ii-a), `rootOverLog` (S4-D6's), `outOfScope` (nothing), `internal` (never, 2a). -/
theorem buildFQ_refused_meaning (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)
    (h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why := by
  cases why with
  | undefined => exact buildFQ_undefined rep k e₀ h
  | rootOverLog => exact buildFQ_rootOverLog rep k e₀ h
  | outOfScope _ => trivial
  | internal m => exact absurd h (buildFQ_ne_internal rep k e₀ m)

end Risch.TB

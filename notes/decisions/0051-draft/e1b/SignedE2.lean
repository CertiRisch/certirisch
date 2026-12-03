/-!
# ADR 0051, S2: E2's signed statements (not compiled)

`RunParamsE.dynOrc_sound` (signed by the lead as a statement, 2026-12-03) and N4's
`weakNormEvForGK_r0_eval_zero` (signed in ADR 0051's B-S7 goals; moved into the E1b draft's Part 6),
verbatim from the draft. `scripts/gen_s2b_statements.py` pins each when its proof lands in `Risch/`
(E2-c for N4, E2-e for `dynOrc_sound`). Proofs elided.

E2-e adds B-S6 `RunParamsE.dyn_sound` (signed as restated by review M-3, ADR 0051 v3.4), verbatim from
the draft's Part 3 at `cd20b29a` (branch `s2b-e2`), where it was last a `sorry` statement.
-/

theorem RunParamsE.dynOrc_sound (F : RootFinder K₀) (orc : ElemOracleFamK K₀)
    (hc : OracleCorrectAllK orc) : (RunParamsE.dynOrc F orc).SoundE.{u} checkTowerS := by
  sorry

/-- **B-S6 (restated, review M-3): `dyn` is sound, for every finder.** -/
theorem RunParamsE.dyn_sound (F : RootFinder K₀) : (RunParamsE.dyn F).SoundE.{u} checkTowerS := by
  sorry

theorem weakNormEvForGK_r0_eval_zero [FastResultant K] (ι : K₀ →+* K) (ops : ExpOps K₀ K)
    (hlift : ops.liftP = CompPoly.CPolynomial.mapRingHom ι)
    (hread : ∀ (R : Poly K) (r : Poly K₀), ops.readMonic R = some r →
      ops.liftP r = CompPoly.CPolynomial.C R.leadingCoeff⁻¹ * R)
    (tp : Poly K) (split : Poly K → SplitEvX K)
    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true) (f : Frac K) :
    (CompPoly.CPolynomial.toPoly (weakNormEvForGK ops tp split f).r₀).eval 0 ≠ 0 := by
  sorry

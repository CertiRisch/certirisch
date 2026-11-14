# T2: the structure theorem with an algebraic bottom step (deferred, with its plan)

**Status:** deferred by the lead (2026-11-14) until the genuinely mixed case (spike-mixed T3)
starts. This note records the plan, so that the work can begin from here.

**Sources:**
- the change-of-generator spike (`spike/change-of-generator`, `REPORT.md` §4, 2026-11-14);
- the mixed-case spike (`~/scratch/spike-mixed/REPORT.md` §1 and `B_report.md` §3(A), 2026-11-11).

Everything here is *our reading* unless a Lean name is cited.

## What it would give, and why not now

- `cc_tower` (`Risch/Structure/CC/Tower.lean`, ADR 0007's `CC_9_3_1`) requires the bottom level
  to be `C(x)`. T2 would allow `K₀ = C(x, y)`, with `y` algebraic over `C(x)`, below the exp/log
  steps.
- **No current route needs it.**
  - Change-of-generator transfers (`Risch/ChangeGen.lean`) descend by elementarity, not
    regularity.
  - No entry point integrates over `K₀(θ)` with a non-rational `K₀`: that is Bronstein 1990's
    setting, spike-mixed T3.
  - ADR 0009 covers genus-0 bottoms by parametrization.
- **Sign-off impact:** T2 restates the signed-off `below`/`lvl` and `CC_9_3_1` (ADR 0007).

## Where it plugs in

- Generalize `lvl j` from `C(x, θ_{<j})` to `K₀⟮θ_{<j}⟯`, for a `D`-stable `K₀`.
- `ccAt_succ_log` and `ccAt_succ_exp` are stated over the concrete `lvl`. Their proofs go
  through `lvl_stable` and `bridge_*`, which take any `D`-stable field below, so they need
  restating, and their proofs should carry over.
  - This is spike-mixed B's inference. The statements were re-read; the restatement was not
    tried.
- `lvl_stable` additionally needs `y′ ∈ K₀`. Hyp-style inputs give it (`y′ = a′/(2a)·y`).
- The base `ccAt_zero` is replaced by **CC-B-alg** (below).

## CC-B-alg

- **Hypotheses:** `K₀ ⊆ L` is `D`-stable, of transcendence degree 1 over `C`, where `C` is the
  constants of `L`; `v ∈ K₀`; `Uₖ ∈ K₀*`; the `γₖ ∈ C` are ℚ-independent; and
  `v′ = Σ γₖ·Uₖ′/Uₖ`.
- **Conclusion:** every `Uₖ′ = 0`, and `v′ = 0`.
- This is `CCAt 0` for `K₀`: nothing lies below, so there is no new `r`.

**Proof plan.** This is Bronstein SI-I Lemma 9.2.2's argument as spike-mixed B reports it. The
citation is **unverified** against the PDF.
1. **Change of generator.**
   - If some `U₁′ ≠ 0`, work in `Scaled L s` with `s = (U₁′)⁻¹`.
   - There `U₁′ = 1`, and the constants are unchanged.
   - This is ADR 0009's `Scaled` and `Risch/ChangeGen.lean`'s setting.
2. **`U₁` is transcendental over `C`.**
   - In characteristic 0, an element algebraic over the constants is constant.
   - The repo has the case over ℚ only (`Risch/Const/Quadratic.lean`). It needs a small
     generalization to `C`.
3. **`K₀` is finite over `C(U₁)`.**
   - `{U₁}` is a transcendence basis: use
     `AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite`, with
     `Algebra.IsAlgebraic.trdeg_le_cardinalMk` to bound the transcendence degree by 1.
   - Then algebraic and finitely generated gives finite.
4. **Trace and norm commute with the derivation:** `Tr(z′) = Tr(z)′` and
   `Tr(logDeriv U) = logDeriv N(U)`, from `K₀` to `C(U₁)`.
   - Follow the pattern of Mathlib's Liouville proof: pass to the normal closure, with its unique
     derivation (`Differential.uniqueDifferentialAlgebraFiniteDimensional`).
   - Then use `trace_eq_sum_automorphisms`, `Algebra.norm_eq_prod_automorphisms`,
     `Algebra.trace_trace`, `Differential.algEquiv_deriv'` and `Differential.logDeriv_prod`.
   - Mathlib has no lemma for either identity: this is the main new library work.
5. **Close with the existing base.**
   - `ccAt_zero`, with `x := U₁` in `Scaled L s` on `C(U₁)`, makes `N(U₁)` constant.
   - But `N(U₁) = U₁^m` with `m ≥ 1` (`Algebra.norm_algebraMap`), a contradiction.
   - So every `Uₖ` is constant, and then `v′ = 0`.

**Why `C(U₁)` and not `C(x)`.**
- Traces down to `C(x)` control only `N(Uₖ)` and `Tr(v)`.
- Norm-constant `U` exist: `x + y` on `y² = x² + 1` has norm −1.
- Choosing `U₁` as the new bottom generator in step 1 is what closes the argument.

All Mathlib names above were `#check`ed on the pinned Mathlib (v4.35.0) on 2026-11-14
(`spike/change-of-generator/Checks.lean`).

## Estimate and stop triggers

**Estimate:** about 1–2 weeks, as in spike-mixed. In Lean lines:

| piece | Lean lines |
|---|---|
| step 4 | 300–600 |
| step 3 | 150–300 |
| step 2 | 50–150 |
| assembly | 150–300 |
| generalizing `lvl`/`cc_tower` | 200–400 |

**Stop triggers to propose when it starts:**
- step 3 needs more than Mathlib's transcendence-basis API, e.g. Lüroth;
- step 4 cannot reuse the normal-closure pattern;
- the step lemmas do not carry over unchanged to `K₀⟮θ⟯`.

**Alternatives:**
- residues at places, through ADR 0025's places on general curves (accepted; no library code yet);
- for `y² = P`, ADR 0011's `Place.res_logDeriv`.

Both are heavier or narrower.

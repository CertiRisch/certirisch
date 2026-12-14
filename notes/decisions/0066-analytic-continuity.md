# ADR 0066: the analytic model, continuity on intervals (A6c: crossing excluded points; A6d: the trig route on whole intervals; Rioboo's algorithm): scoping (docs only, for sign-off)

**Status:** **scoping signed off by the lead (2026-12-13)** with decisions 1–5 (§11). A6cd-S2's kernel check passed
(§11.2). **Stage A6c: signed off (2026-12-13; §13, §14) and built (§15); merged through the gate `a0f72bea` (CI
record `ff2af6de`).** Next: A6d-1. Scoping v1 (`ddf11a80`) changed no Lean in the
repository and built nothing. Every Lean name this note cites was `#check`ed on the pin (Commands run, items 4–5).
**Number:** reserved in `RESERVED.md` on `main` (rule 14b): commit `f8e64f72` on `a6cd-scope`, merged docs-only
at `3526242d`.
**Branch:** `a6cd-scope` (`~/scratch/wt-a6cd-scope`). **Session:** the analytic-model session.
**From:** ADR 0049 (A6a), ADR 0050 (A6b), the A6 status note `notes/2026-11-22-a6-status.md`, the A6 scoping report
`~/scratch/a6-scope/REPORT.md` (2026-11-21, not in the repo), ADR 0048 (A5b) and Bronstein, *Symbolic Integration I*
(2nd ed.), §2.8, pp. 59–70, and Exercise 2.8, p. 73.

## 0. The request (the lead, 2026-12-13), verbatim

```
You're joining an existing project (read CLAUDE.md first, including
the rules on sign-offs, memory caps and gates). Your area is the
analytic layer: what the integrator's answers mean as functions.

Read: ADR 0026 (real integration on intervals), 0037 and 0040 (germ
model, cS r), 0042 and 0046 (germ antiderivatives), 0049 (branches and
periods), 0050 (real forms), and notes/2026-11-22-a6-status.md.

Task, docs only: scope the analytic continuity work. Cover A6c
(crossing excluded points inside an interval; the D-Π amendment to
ADR 0049's periods it's blocked on) and A6d (the trig route on whole
intervals, including jump formulas like arctan(tan(x/2)/√3) at
x = π; the ev x = X clause). Read Bronstein §2.8 (Rioboo's algorithm)
and say whether it fits the real-form layer. Give theorem shapes (e.g.
a continuous real antiderivative on any interval where the integrand
is continuous), what's needed, what exists, and a staged estimate,
surveying before estimating. Write it as a new ADR draft (reserve the
number per RESERVED.md) and stop for sign-off.
```

**What was read.** ADRs 0049 and 0050 in full (bodies, decisions, scope, statements, the A6b-b build log); ADR 0048's
Summary, decisions, Draft v2 and the L-2 record; ADRs 0037, 0040, 0042 and 0046 through their A6 items (as the
A6 scoping report collected them; not re-read in full); the A6 status note, the A6a handover note, the 2026-11-21
analytic status note; reviews 49 (L-3) and 48 (L-2); the A6 scoping report; the sources
`Risch/Analytic/{Glue,RealForm,Antideriv,TrigGerm2}.lean` and `Risch/Route/{Bridge,BridgeHyp,Run3}.lean` where cited;
the corpus records `corpus/TRIG26_RESULTS.md`, `corpus/ROUTE_NORM_RESULTS.md`, `corpus/TRIG2_RESULTS.md`,
`corpus/TRIG_BQ_RESULTS.md`; Bronstein pp. 59–70 and 73 (text layer, with pp. 60, 62 and 63 checked against the
page images: Lemma 2.8.1, Theorem 2.8.1, `LogToAtan`). D. J. Jeffrey's papers (Bronstein's [46], [47], [49]) are not in
`sources/`; what this note says of them is Bronstein's description, **unverified** against the originals.

## 1. Summary

1. **A6c is not blocked on the D-Π amendment** (§3.3). This corrects the status note.
   - The forced jump of the real form at an excluded point, where the integrand is analytic, decomposes as
     **explicit integers per argument slot of D-G**: `jump = −2π·Σ_slots k_slot·Im α`. The proof is the local
     analysis of §3.1.
   - So A6c's two headlines can be stated with no lattice at all:
     - the **∃ form**: some continuous arguments make `G_ℝ` extend to an antiderivative on the whole interval;
     - the **∀ form**: with any continuous arguments, the jumps are those integer combinations.
   - D-Π (`periods`) is used by neither and stays as signed off: an upper bound, exact for distinct arguments.
   - Tightening D-Π is still possible, as an optional cleanup that makes ADR 0049's A6-B exact. Decision 1.
2. **A6c's core is one generic local lemma about germ identities, independent of the run** (§3.1, A6c-K).
   - **Hypothesis:** near a real `t₀` where `f` is analytic, `f = v′ + Σ cᵢ·uᵢ′/uᵢ + Σ βⱼ·sⱼ′/sⱼ`, with `cᵢ` real.
   - **Conclusion:** `v` has an analytic extension at `t₀` (a removable singularity: `0 ≤ ord v`; review M-4), and `Σ cᵢ·ord uᵢ + Σ βⱼ·ord sⱼ = 0`.
   - **Proof:** Mathlib's `meromorphicOrderAt_deriv` and `meromorphicOrderAt_eq_int_iff`. Mathlib has no residue
     API, and this proof does not need one.
   - **Its real corollary** gives the one-sided limits and the per-slot jump integers.
   - **Three users:** the same lemma serves `integrateExpr` (A6c), the trig chart points (A6d) and, later, the
     algebraic routes (A6e).
3. **A6d splits in two, and only the second half needs `ev x = X`** (§4.1).
   - **A6d-1, the `direct` answers.** The corpus has 26 (`TRIG26`), all with `n = 0`.
     - ADR 0048's `TrigDirectReads` already states `ι (ψ x) = tGerm D q` **exactly**
       (`Risch/Analytic/TrigGerm2.lean:506`).
     - So A6d-1, the jump formula included, needs **no** change to a signed-off bridge.
   - **A6d-2, the routed answers.** There are 83 (5 G0, 30 Hyp, 11 HypB, 37 HypK; `ROUTE_NORM_RESULTS.md`).
     They need two things:
     - the clause;
     - A6e's algebraic layer on intervals: the real branch of `√P(t(x))` and real forms of A7's certificates.
   - So A6d-2 comes after A6e.
4. **The jump formula** (§4.3).
   - **The trig chart points are excluded points in `x`.** At `cos(qx₀/2) = 0` the composites `S_α(tan(qx/2))` have
     poles while `e` is analytic. So A6c-K crosses them in the `x` variable, and no second chart is needed.
   - **Where `e` is defined on all of `ℝ`:**

         F(x) = H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋,

     where `H` is the real form in `t`, and `P = H(+∞) − H(−∞) = ∫_{−π/q}^{π/q} e` is an integer combination as in
     item 1.
   - **For `∫ dx/(2 + cos x)`:** `F(x) = (2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋ − π/√3`.
5. **Rioboo fits the real-form layer, as a witness and not as a meaning** (§5).
   - **What it is.** Bronstein's Theorem 2.8.1 (p. 62) turns a non-real pair's `i·log((A + iB)/(A − iB))` into
     arctangents of **polynomials**. Read analytically, it is an explicit continuous argument (ADR 0050's D-θ) of
     `A + iB`, valid wherever `gcd(A, B)` has no real zero.
   - **How it plugs in.** It enters A6b-S's `∀ θ` unchanged. No signed-off definition changes.
   - **Neither A6c nor A6d needs it.**
     - A6c's crossings are exactly where Rioboo's gcd condition fails.
     - Bronstein p. 70 says Rioboo plus `u = tan(x/2)` creates new singularities when the substitution is
       reversed. That is A6d's step term, which Jeffrey's "rectifying transformations" remove in another way.
   - **Recommended:** keep it an optional later stage (A6r), with a cheap first step: the analytic lemma alone.
     The costly parts are:
     - number-field values of `(a, b)`: 10 of the 19 non-real-pair `integrateExpr` answers need `√3`;
     - a checker, which is trust base and certificate language.
   - Decision 4.
6. **Estimates** (§6), calibrated on A6a/A6b's actuals (A6b came to about 2,950 lines against 1,000–1,600):
   - **A6c:** 1,500–2,500.
   - **A6d-1:** 1,500–2,450.
   - **Together:** about 3,000–4,950, with no change to a signed-off definition or statement (if decision 1 is
     (a)).
   - **Then:** A6e 1,650–3,300 (with `ev x = X`), A6d-2 700–1,300; A6r optional, 1,650–3,500 in full.

## 2. What exists (survey; every name `#check`ed on the pin)

### 2.1 The library on `main`

| layer | declarations (file:line) | what it gives A6c/A6d |
|---|---|---|
| germs (ADR 0037) | `M`, `mk`, `constants`, `eq_of_punctured` (`Germ.lean`) | the germ field and its constants `ℂ` |
| branches (ADRs 0040–0042) | `AnG`, `expAn`, `branch_exists_iff` (`Antideriv.lean:236`), `antiGerm` (`:127`), `LogBranches`, `RootBranches`, `integral_germ_struct` (`:180`), `integral_germ_real` (`:451`) | excluded points = some argument has nonzero order; the structure form (logDerivs, **no branches needed**) |
| A6a (ADR 0049) | `CohF` (`Glue.lean:79`), `coherent_of_gens` (`:173`), `rootArg_coherent` (`:184`), `branch_codiscrete` (`:246`), `run_gens` (`:278`), `run_coherent` (`:308`), `run_branches_codiscrete` (`:319`), `run_branches_exist` (`:340`), `conditions_eventually` (`:404`), `integral_germ_real_nonvacuous` (`:431`), `periods` (`:477`), `antiGerm_sub_mem_periods` (`:495`), `integrateC_hasDerivAt_all` (`:569`) | coherent families on `J`; the excluded set `Z` is in `codiscreteWithin J` (discrete, closed in `J`) |
| A6b (ADR 0050) | `RealRep` (`RealForm.lean:62`), `ContArg` (`:68`), `realForm` (`:78`), `anG_of_deriv` (`:152`), `v_mem_AnG` (`:178`), `realForm_hasDerivAt_at` (`:304`), `realForm_hasDerivAt_struct` (`:437`), `realForm_hasDerivAt` (`:468`), `realRep_exists` (`:519`), `contArg_exists` (`:554`), `realForm_reps_exist` (`:583`), `realForm_nonvacuous` (`:657`), `isRep_unique` (`:732`), `realRep_family_indep` (`:747`), `realRep_real` (`:811`) | `G_ℝ` is an antiderivative on **any open** `J` with no excluded point; representatives unique and real; continuous arguments exist on open **convex** `J` |
| A5b (ADR 0048) | `tGerm` (`TrigGerm2.lean:332`), `ev_x_offset` (`:337`), `coe_wOf` (`:352`), `TrigG0Reads` (`:387`), `TrigHypReads` (`:403`), `TrigDirectReads` (`:506`), `trig_g0_germ` (`:556`), `trig_hyp_germ` (`:581`), `trig_direct_germ` (`:923`), `integral_germ_struct_w` (`:291`) | the trig answers as germs at every `z₀`, chart points included; `x ↦ tGerm` exact for `direct`, `tGerm + c` for routed |
| routed bridges | `g0_bridge` (`Route/Bridge.lean:258`), `hyp_bridge` (`Route/BridgeHyp.lean:161`), `hyp_bridge_norm` (`Route/Run3.lean:126`), `hypK_bridge_norm` (`:152`) | build their realization with `X` but do not state `ev x = X` (ADR 0048 L-2) |

### 2.2 Mathlib (pin v4.35.0; Commands run, items 4–5)

- **Orders:** `meromorphicOrderAt`, `meromorphicOrderAt_eq_int_iff` (the factorization `f = (z − x)^n • g`),
  `meromorphicOrderAt_deriv` (`ord f = n + 1 ≠ 0 → ord f′ = n`), `meromorphicOrderAt_add`, `meromorphicOrderAt_mul`,
  `meromorphicOrderAt_inv`, `MeromorphicAt.eventually_analyticAt`. **No residue API was found**, and A6c-K's proof
  avoids residues (§3.1).
- **Divisors:** `MeromorphicOn.divisor`, `Function.locallyFinsuppWithin` (locally finite `ℤ`-valued functions). These
  are candidates for the step functions of A6c-G when `Z` is infinite (the trig case).
- **One-point removal:** `hasDerivAt_of_hasDerivAt_of_ne` (`f` continuous at `x`, `HasDerivAt f (g y) y` for `y ≠ x`,
  `g` continuous at `x` give `HasDerivAt f (g x) x`). This is the step from "continuous across `t₀`" to
  "antiderivative at `t₀`".
- **Arctangent and tangent:** `Real.hasDerivAt_arctan`, `HasDerivAt.arctan`, `Real.continuous_arctan`,
  `Real.tendsto_arctan_atTop`, `Real.tendsto_arctan_atBot`, `Real.arctan_tan`, `Real.hasDerivAt_tan`,
  `Real.tendsto_tan_pi_div_two`, `Real.tendsto_tan_neg_pi_div_two`.
- **Arguments:** `Complex.arg_conj`, `Complex.arg_ofReal_of_neg`, `Complex.arg_ofReal_of_nonneg`,
  `Complex.isCoveringMap_exp`, `IsCoveringMap.existsUnique_continuousMap_lifts`.
- **Gluing and the FTC:** `intervalIntegral.integral_hasDerivAt_right`,
  `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `IsOpen.is_const_of_deriv_eq_zero`, `is_const_of_deriv_eq_zero`,
  `IsLocallyConstant.apply_eq_of_isPreconnected`, `isPreconnected_Ioo`, `Int.floor_eq_iff`, `HasDerivAt.comp`,
  `HasDerivAt.real_of_complex`, `AnalyticAt.restrictScalars`, `Polynomial.card_roots'`, `Filter.codiscreteWithin`,
  `mem_codiscreteWithin`.

### 2.3 The corpus classes concerned

| class | answers | record | covered today |
|---|---|---|---|
| `integrateExpr` `integral` | 120 (56 `v` only, 42 logs, 3 real roots, 19 non-real pairs) | A6 scoping report §4 | A6b on intervals free of excluded points |
| `routeTrig3` `direct` `integral` | 26, all `n = 0` | `TRIG26_RESULTS.md` (26 of 26 "direct ran: risch integral (n = 0)") | A5b-TD pointwise |
| `routeTrig3` routed `integral` | 83: G0 5, Hyp 30, HypB 11, HypK 37 | `ROUTE_NORM_RESULTS.md` | A5b pointwise |

## 3. A6c: crossing excluded points inside an interval

### 3.1 The mathematics (the local analysis)

**Setting.**
- `J` is an open interval on which ADR 0026's conditions hold, and `t₀ ∈ J` is an excluded point. Some log argument
  or root-sum term has nonzero order there, while the integrand is analytic there (`realLocal_of_conditions`).
- At `t₀` the run's map gives the structure-form identity in `M t₀`, which needs no branches:

      f = v′ + Σᵢ cᵢ·uᵢ′/uᵢ + Σ_j βⱼ·sⱼ′/sⱼ,   cᵢ ∈ ℚ,  βⱼ = α ∈ rootsC rs.

**(K1) `v` has an analytic extension at `t₀`** (`0 ≤ ord v`: `v` agrees near `t₀`, punctured, with an analytic function; review M-4).
- Each log-derivative has at worst a simple pole. If `ord v = k < 0`, then `ord v′ = k − 1 ≤ −2`
  (`meromorphicOrderAt_deriv`), which the other terms cannot cancel.
- This is a new lemma. A6b's `anG_of_deriv` needs branches.

**(K2) The order identity.**
- Write `uᵢ = (z − t₀)^{mᵢ}·hᵢ` and `sⱼ = (z − t₀)^{nⱼ}·kⱼ`, with `hᵢ, kⱼ` analytic and nonzero at `t₀`
  (`meromorphicOrderAt_eq_int_iff`).
- Then `uᵢ′/uᵢ = mᵢ/(z − t₀) + hᵢ′/hᵢ`, so `(Σ cᵢmᵢ + Σ βⱼnⱼ)/(z − t₀)` is analytic at `t₀`, and

      Σ cᵢ·mᵢ + Σ βⱼ·nⱼ = 0.

- Its real part, using `cᵢ ∈ ℝ`, is `Σ cᵢmᵢ + Σ Re βⱼ·nⱼ = 0`. Its imaginary part is `Σ Im βⱼ·nⱼ = 0`.

**(K3) The real form near `t₀`.** For real `t ≠ t₀` near `t₀`:
- `log|uᵢ(t)| = mᵢ·log|t − t₀| + log|hᵢ(t)|`.
- A continuous argument of `sⱼ` on the left is `θⱼ = nⱼπ + ϑⱼ + 2πkⱼ⁻`, and on the right `θⱼ = ϑⱼ + 2πkⱼ⁺`. Here
  `ϑⱼ` is a continuous argument of `kⱼ` **through** `t₀`, and `kⱼ^±` are integers. This holds because
  `arg (t − t₀)^{nⱼ}` is `nⱼπ` on the left and `0` on the right, modulo `2π`.
- So

      G_ℝ(t) = [Re V + Σ cᵢ log|hᵢ| + Σ (Re βⱼ log|kⱼ| − Im βⱼ ϑⱼ)]
               + (Σ cᵢmᵢ + Σ Re βⱼ nⱼ)·log|t − t₀|
               − π·[t < t₀]·Σ Im βⱼ nⱼ − 2π Σ Im βⱼ kⱼ^±.

  - The bracket is continuous at `t₀`: it is the real part of a local analytic primitive, as in A6b-L.
  - The second and third terms vanish by (K2).
- Hence the one-sided limits exist, and

      G_ℝ(t₀+) − G_ℝ(t₀−) = −2π·Σⱼ Im βⱼ·(kⱼ⁺ − kⱼ⁻),

  an integer combination, **slot by slot**.
- Re-choosing `θⱼ` on the right by `−2π(kⱼ⁺ − kⱼ⁻)` removes the jump. Then `G_ℝ` is continuous at `t₀`, and
  `hasDerivAt_of_hasDerivAt_of_ne` makes it an antiderivative there.

**What this needs of the certificate:** `cᵢ ∈ ℝ`, which is true for `TowerIntegralCert.logs : List (ℚ × Lvl n)`. A
complex `cᵢ` would let `log|·|` terms jump too.

**A "slot"** is an argument of D-G: a `(rs, α)` pair, keyed by the root-sum **value** `rs` as D-G's
`θ : RootSumX n → ℂ → ℝ → ℝ` is. A root sum repeated in `c.roots` shares one `θ`. Its contribution is
`(multiplicity)·Im α` per unit of `k`, and the jump still decomposes per slot, since (K2) sums over the list.

### 3.2 Global assembly on an interval

- **The setting.** `Z ⊆ J` is discrete and closed in `J` (A6a's `run_branches_codiscrete`). It is finite on compact
  subintervals, and may be infinite on `J`; the trig case has `Z = π/q + (2π/q)ℤ`.
- **An antiderivative exists for free.** The integrand is continuous on `J`, so the FTC gives `F` with `F′ = f` on
  `J` (`intervalIntegral.integral_hasDerivAt_right`; the A6 scoping report's F2).
- **The content is the relation to the certificate:**
  - `F − G_ℝ` is constant on each component of `J \ Z` (`is_const_of_deriv_eq_zero` per component).
  - It changes across `z ∈ Z` by minus the jump of (K3).
- **The ∃ form** re-chooses each `θ_slot` by a step function: a locally finite sum of the per-point integers,
  counted from a base point. The step functions are the divisor-like objects of §2.2.
- **Continuous arguments on `J \ Z`**, which is open but not convex, need `contArg_exists` per component. ADR 0050's
  Q3 deferred this ("could be dropped by working per component"); it is a new lemma of 60–120 lines.

### 3.3 The D-Π question

- **What the status note says.** The jump statements "need one generator per distinct argument, with the
  coefficients summed".
- **What §3.1 shows:**
  - The **∃ form** (A6c-R∃ below) uses no lattice.
  - The **∀ form** (A6c-R∀) can name the jump as **explicit per-slot integers**,
    `∃ k : RootSumX n → ℂ → ℤ, jump = −2π Σ_{rs ∈ c.roots} Σ_{α ∈ rootsC rs} k rs α · Im α`.
    - The sum over the list carries the multiplicities.
    - (v2, review U-2) The word "exact" is dropped: that every such `k` is reached as a jump is not stated in Lean.
    - It needs no new definition.
  - Log terms never contribute, since `Re(2πi·cᵢ) = 0`.
- **The consequence.** Neither headline cites `periods`. A6c is not blocked, and needs no change to a signed-off
  definition.
- **What the amendment would still buy.** An exact A6-B at the germ level: "the set of reachable differences is
  `periods c`". It is an independent cleanup.
- **Its text, if chosen (option (b) of decision 1).** The generators per distinct argument:
  - `2πi·Σ_{cu ∈ c.logs, cu.2 = u} cu.1` for each argument `u`;
  - `2πi·(count rs c.roots)·α` for each distinct `rs` and each `α ∈ rootsC rs`.
  - With it comes a new exactness lemma: every element is reached by some pair of branch choices.
  - It changes a signed-off definition (ADR 0049 D-Π) and `Test/Adr49Statements.lean`, so it needs sign-off
    (trust base).

### 3.4 Theorem shapes (statement shapes, not compiled; the stage ADR gives compiled Lean)

**A6c-K (generic, the reusable core).**

    theorem cross_local {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : ℝ) (f V : ℂ → ℂ)
        (U : ι → ℂ → ℂ) (c : ι → ℝ) (S : κ → ℂ → ℂ) (β : κ → ℂ)
        (hf : AnalyticAt ℂ f t₀) (hV : MeromorphicAt V t₀)
        (hU : ∀ i, MeromorphicAt (U i) t₀ ∧ ¬ (U i =ᶠ[𝓝[≠] (t₀:ℂ)] 0)) (hS : ∀ j, (same for S j))
        (hid : ∀ᶠ z in 𝓝[≠] (t₀:ℂ), f z = deriv V z + Σ i, c i * logDeriv (U i) z
                                                    + Σ j, β j * logDeriv (S j) z) :
        AnalyticAt ℂ V t₀ ∧
        Σ i, c i * ord (U i) t₀ + Σ j, β j * ord (S j) t₀ = 0

Here `ord` is the integer `meromorphicOrderAt`. The real corollary, **A6c-K′**:
- **Hypotheses:** representatives on a punctured real neighbourhood, and continuous arguments `θⱼ` on each side.
- **Conclusion:** the real form has one-sided limits at `t₀`, and
  `∃ k : κ → ℤ, G(t₀+) − G(t₀−) = −2π Σ j, k j * (β j).im`.

**A6c-R∀ (the ∀ form, on `integrateExpr`).** For `hr : integrateExpr e = .ran rc o h (.integral c hc)`:
- **Hypotheses:**
  - an open **preconnected** `J ⊆ ℝ` with ADR 0026's conditions at every point;
  - a family of the run's maps on `J` (`IsRep` in `cSDom s`);
  - `Z :=` the points of `J` without `LogBranches`/`RootBranches`;
  - any `V` with D-V on `J`, and any `U, S` with D-V on `J \ Z`;
  - any `θ` with D-θ on `J \ Z` for non-real `α`.
- **Conclusion:**

      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, ∃ k : RootSumX o.n → ℂ → ℤ,
          (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁)
            = -2 * π * (c.roots.map fun rs => ∑ α ∈ rootsC rs, k rs α * α.im).sum

**A6c-R∃ (the ∃ form; the headline "a continuous real antiderivative on any interval where the integrand is
defined").** Same hypotheses, without `θ`:

    ∃ θ, (∀ rs α, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧ ∀ t ∈ J \ Z, F t = realForm c V U S θ t

In words: the certificate's real form, read with suitable continuous arguments, extends across every excluded point
to one antiderivative on the whole interval.

- **"Continuous" means ADR 0026's conditions** hold on `J`. Removable singularities of the expression, where the
  function extends but a condition fails (for example a `0/0` in the expression), stay out (§9).
- **The freedom is in the statement (rule 9c):**
  - `θ` is `∃`-quantified in A6c-R∃ and `∀`-quantified in A6c-R∀.
  - The maps and representatives are `∀`-quantified, as in A6b.
  - `F` is unique up to an additive constant. A uniqueness conjunct is cheap (`is_const_of_deriv_eq_zero`) and is
    proposed.

**A6c-DI (corollary; Bronstein's motivating example, p. 60).** For `a < b` in `J \ Z`,
`∫_a^b f = G_ℝ(b) − G_ℝ(a) − Σ_{z ∈ Z ∩ (a, b)} jump(z)`. The sum is finite. The proof is
`intervalIntegral.integral_eq_sub_of_hasDerivAt` on `F`.

**A6c-NV.**
- From A6b-NV: intervals with the hypotheses met exist.
- A non-vacuity row with `Z ≠ ∅`: ADR 0050's checked certificate `x²/2 + log x − log 2x` on `x`'s tower, whose
  excluded point `0 ∈ ℝ` A6c crosses.

### 3.5 Controls to write first (rule 9, 9b)

- **Forced θ-jump (adversarial; the control that separates the ∀ and ∃ forms).**
  - A checked certificate with a vacuous root-sum term sharing one argument across a conjugate pair:
    `Σ_{α² = −1} α·log x`. It contributes `(Σα)/x = 0`, which S14′ admits; whether `checkTowerIntegral` accepts
    this exact shape is to be confirmed in the kernel at drafting.
  - The integrand is analytic at `0`, but `G_ℝ` with per-side arguments jumps by `±2π` there.
  - Shows that A6c-R∃ with "every `θ`" in place of "some `θ`" is false, and that the ∀ form's integers can be
    nonzero.
- **Repeated root sum:** `rs` twice in `c.roots`. The shared `θ`'s contribution doubles (D-G keys by value).
- **Even-order real zero** (`n = 2`): no sign change, but still excluded. No jump is forced.
- **Disconnected `J`:** two components separated by a point where a condition fails. The ∀ form's "integer
  combination" fails between components, so preconnectedness is needed.
- **A condition fails inside `J`** (`1/x` on `(−1, 1)`): no `F` exists, so the hypothesis is needed.
- **Mutated statements proved false:**
  - the log terms' lattice (`2π Σ ℤ cᵢ`) in place of the roots';
  - A6c-K without `c` real, with a complex-coefficient control where `log|·|` jumps.
- **Honest controls (checklist 3):** `1/(x² + 1)` on `ℝ` and `1/x` on `(0, ∞)` have `Z = ∅`. The ∃ form holds with
  A6b's arguments and no re-choice.

## 4. A6d: the trig route on whole intervals

### 4.1 Two classes, and where `ev x = X` is needed

- **Why the routed realizations break gluing.** A5b's existence halves (D-TG0, D-TH, D-TB, D-TK) give
  `ι (R.ev x) = tGerm D q + c` with `c ∈ ℂ` **not pinned** (ADR 0048, L-2, the lead's decision recorded there).
  With a point-dependent `c(z₀)`, the generator `x` is read as `tan(qz/2) + c(z₀)`, and gluing (D-C) fails (A6
  scoping report F4). `c` cannot be derived from the source value: `sec² z` gives `e_t = 1` for every translate
  (ADR 0048 build log).
- **The `direct` answers are not affected.** D-TD's existence half states `ι (ψ (Lvl.x o.n)) = tGerm D q` exactly
  (`TrigGerm2.lean:506`, `:923`; `repOf_sound` reads `x` as `t`). So A6d-1 needs **no** `ev x = X` clause.
- **The routed answers need the clause and more.**
  - **The clause.** Their antiderivatives live on the curve `Y² = a_t(t)` (or its HypK form), so they need the
    clause.
  - **The real branch of `Y`** along `x`: `√(a_t(tan(qx/2)))` where `a_t > 0`, with sign changes where `a_t`
    crosses zero.
  - **Real forms of A7's certificates.** For Hyp, `Re(∫A + (h + b)·Y)`. For HypB/HypK, the pair and ratio terms,
    with `ℚ(√d)`'s two embeddings. These are new definitions, like D-G for A7's certificate shapes.
  - That is A6e's content (the status note's A6e row) composed with A6d-1's trig gluing. So A6d-2 = A6e ∘ A6d-1.
- **Two ways to expose `ev x = X` for A6e/A6d-2** (decision 3; the earlier decision approved (a) "in principle"):
  - **(a) An added conjunct in the signed-off statements** (`hyp_bridge`, `hyp_bridge_norm`, `hypK_bridge_norm`,
    `g0_bridge`, and the reads' existence halves with `c = 0`).
    - It changes signed-off statements.
    - It changes their statement checks: `Test/Adr14Statements.lean`, `Test/Adr24Statements.lean` and
      `Test/Adr48Statements.lean` name these declarations (grep, Commands run, item 6); if they pin the texts, as
      the statement checks' pattern is, these are trust-base edits. To confirm at A6e's ADR.
    - It touches `Risch/Route/`, which brings in `routecheck` and the full `run_route5_corpus.py` run before the merge
      (rule 12).
  - **(b) Sibling statements.**
    - New lemmas (`hyp_bridge_evX`, …) state the stronger existence, and the signed-off ones are re-derived from
      them: a proof change only.
    - New reads `Trig*ReadsX` carry `c = 0`.
    - The signed-off statements and their checks are unchanged, and the new statements are signed off with A6e.
    - If the stronger lemmas are proved in `Risch/Analytic/` by restating the bridges' constructions, `Route/` is
      untouched, at the cost of about 100–200 duplicated lines. If they are proved in `Route/` by refactoring, the
      Route triggers apply.
  - **Recommended: (b)**, decided with A6e's ADR. Nothing in A6c or A6d-1 needs either option.

### 4.2 A6d-1: the `direct` answers

What is needed, beyond A6c:

1. **`tGerm` is the germ of `tan`.**
   - At real `z₀`, with the standard domain (ADR 0040's `cS r`), `tGerm D q = mk z₀ (fun z => tan(q·z/2))`.
   - It is meromorphic at chart points, with a simple pole.
   - 50–100 lines.
2. **Scaled coherence for `n = 0`.**
   - The family `z₀ ↦ ι ∘ ψ_{z₀}` reads `x` as `tan(qz/2)`, so every element `a ∈ ℚ(x)` as `a(tan(qz/2))`.
   - This is `coherent_of_gens` with a **meromorphic** generator function; Glue's version assumes analytic.
   - With it comes the openness of the integrand's conditions on `ExprK ℚ(i)` at real points (the analogue of
     `conditions_eventually` for `KHypsK` with principal branches).
   - 150–250 lines. `n > 0` would need the generators' functions too (A6a's `run_gens` pattern in the scaled
     structure); no corpus entry needs it.
3. **The real pullback.**
   - For real `x` with `cos(qx/2) ≠ 0` and `t = tan(qx/2)`:
     `e_t(t)·(q/2)(1 + t²) = e(x)`.
   - Hence `e(x)` is real, `e_t` being a real rational function, and at chart points real by continuity. A6c-R's
     realness need comes for free.
   - Read off D-TD's existence half at real points (`scaled_setup`'s `ι srcVal = w · e`).
   - 100–200 lines.
4. **A6c-G in `x`.**
   - `Z_x` = the chart points `π/q + (2π/q)ℤ` together with the preimages of `e_t`'s excluded points.
   - At a chart point, the composites `S_α ∘ tan` have order `−deg S_α`, and A6c-K applies, its identity coming from
     the structure form behind A5b-TD (`integral_germ_struct_w`), which needs no branches.
   - 100–150 lines.
5. **The jump formula** (§4.3). 150–250 lines.

### 4.3 The jump formula

Take `q > 0`; `q < 0` is symmetric with `⌊·⌋` reversed, a degenerate row. Suppose `e`'s conditions hold on all of
`ℝ`. Then:
- **`e_t` is continuous on `ℝ_t`.** Let `H` be A6c's continuous real antiderivative of `e_t` on `ℝ_t`; it is `G_ℝ`
  in `t` with suitable arguments.
- **`H(±∞)` exist.**
  - `e_t = O(t⁻²)`, since `e` is bounded near the chart points and `dx/dt = 2/(q(1 + t²))`.
  - So `e_t` has no residue at `∞`, the `log|t|` terms cancel, `v(t)` has a finite limit, and each continuous
    argument has a limit.
  - Equivalently, A6c-K at the chart point in `x`.
- **The jump.** `P := H(+∞) − H(−∞) = ∫_ℝ e_t = ∫_{−π/q}^{π/q} e`, an integer combination
  `−2π Σ k·Im α` (§3.1).
  - For a polynomial `S_α(t)`, the winding along `ℝ` is `π·(#roots in the upper half plane − #roots in the lower)`,
    so `P` is computable from the certificate.
  - Witnessing that count is a later option (A6r gives it from leading-coefficient signs).
- **A6d-J (statement shape):**

      ∃ P : ℝ, (∃ k, P = -2π Σ k·Im α) ∧ P = ∫ x in -π/q..π/q, e x ∧
        let F x := H (tan (q x / 2)) + P * ⌊(q x + π) / (2π)⌋     -- at chart points: the limit
        ∀ x, HasDerivAt F (e x) x

  On an interval `J_x` where `e` is defined but not on all of `ℝ`, the same holds with A6c-R's `F` and the per-point
  jumps.
- **Path test:** `∫ dx/(2 + cos x)`.
  - `e_t = 2/(t² + 3)`. Its roots are `α = ±i/√3` (`R = 3z² + 1`), with `S_α(t) = t + 3α`.
  - For a certificate of this shape (the run's own is read at drafting), the real form is
    `H(t) = −(1/√3)·arg(t + i√3) + (1/√3)·arg(t − i√3) = (2/√3)·arctan(t/√3) − π/√3`.
  - `P = 2π/√3`, and

        F(x) = (2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋ − π/√3.

  - **Controls:**
    - `H ∘ tan` alone jumps by `−2π/√3` at `π`, so it is not differentiable there (the classical wrong answer).
    - `∫_0^{2π} e = 2π/√3`, while the naive `H(tan(π)) − H(tan 0) = 0`.
  - The run on `e_t` is a kernel run of the size of ADR 0050's `1/(x² + 1)` (`Test/Kernel/Adr50*.lean`, about
    7.8 GB, sequential phase). The router's data enter as hypotheses pinned by `#guard`, as in A5b's path tests:
    recorded stand-ins (checklist 6).
- **Corpus path test (optional):** one `TRIG26` entry with `e` continuous on `ℝ` (e.g. `1/(1 + Cos[x]^4)`).
- **Relation to Jeffrey's rectifying transformations** (Bronstein p. 70, Exercise 2.8 p. 73;
  unverified against [47]):
  - They rewrite `arctan(a·tan(x/2) + b)` into `x/2 + arctan(trigonometric expression)`, which is continuous.
  - A6d-J keeps the certificate's own formula and adds the step term instead. That needs no new certificate.
  - A rectified closed form would be a presentation stage, like A6r.

### 4.4 A6d-2 (after A6e)

The same assembly, applied to A6e's real forms composed with `tan(qx/2)`:
- the bridge clause (§4.1, (b));
- the real branch of `Y` through chart points: how `Y` behaves at `t = ∞`, where `a_t(t)` has a pole or a zero of
  some order, is for A6e to state;
- the ratio form's real counterpart: A5b's D-PR is the form that survives `t = ∞`.

It is not shaped further here. Its statement shapes belong to A6e's ADR.

## 5. Bronstein §2.8: Rioboo's algorithm, and whether it fits

### 5.1 What §2.8 says (pages checked)

- **The problem** (pp. 59–60). Rational integration over `K ⊆ ℝ` returns `Σ_{R(α)=0} α·log S(α, x)` with complex
  `α`. Read with complex logarithms, it can be discontinuous on `ℝ` where the integrand is continuous. So the FTC
  gives wrong definite integrals: (2.14) gives `≈ −3.46` for a positive integrand.
- **Lemma 2.8.1** (p. 60, eq. 2.17). `i·d/dx log((u + i)/(u − i)) = 2·d/dx arctan(u)` for `u ∈ K(x)` with
  `u² ≠ −1`. Used directly, it introduces poles at the poles of `u`: Figure 2.1, the jumps at `±√2`.
- **Theorem 2.8.1** (p. 62, Rioboo [72]). For `A, B ∈ K[x] ∖ {0}` with `A² + B² ≠ 0`, and `C, D` with
  `BD − AC = gcd(A, B)`, `C ≠ 0`, `C² + D² ≠ 0`:

      i·d/dx log((A + iB)/(A − iB)) = 2·d/dx arctan((AD + BC)/gcd(A, B)) + i·d/dx log((D + iC)/(D − iC)).

- **`LogToAtan`** (p. 63). The recursion on `(D, C)`, terminating since `max(deg C, deg D) < max(deg A, deg B)`,
  gives a sum of arctangents of **polynomials**.
- **The real-field setting** (pp. 65–67). Definition 2.8.1 (real fields); Theorems 2.8.2–2.8.3 (real closures);
  the split `R(u + iv) = P + iQ`, `S(u + iv, x) = A + iB` (2.23)–(2.24); conjugate pairs; (2.26).
- **Theorem 2.8.4** (p. 67). If `R, S` come from Rothstein–Trager or Lazard–Rioboo–Trager on `C/D`, with `D`
  squarefree, then `gcd(A(a, b, x), B(a, b, x)) = 1` at every real solution with `b ≠ 0`. So the conversion can be
  done **generically** in `u, v`, with no division by zero on specialization.
- **`LogToReal` and `IntegrateRealRationalFunction`** (pp. 69–70). Conversion of the whole answer.
- **The trig remark** (p. 70). With `u = tan(x/2)`, Rioboo's terms "can have new singularities when that change of
  variable is reversed". Rectifying transformations [47, 49] remove them (Exercise 2.8, p. 73:
  `3/(5 − 4 cos x)`).

### 5.2 How it maps onto ADR 0050's layer

- **The pair term is a continuous argument.** For a non-real root `α = a + ib`, `b > 0`, and its conjugate (also a
  root, since `R ∈ ℚ[z]`), D-G's two slots give `2a·log|S_α| − 2b·θ_α`.
  - This uses `S_ᾱ = conj S_α` on `ℝ`: the pair grouping that ADR 0050 Q2 deferred, now provable from A6b-b's
    `realRep_real`.
  - With `S_α = A + iB`, Theorem 2.8.1's real identity `(A + iB)(D − iC) = G·(P + i)` (`G = gcd`,
    `P = (AD + BC)/G`) gives `arg(A + iB) = arg(P + i) + arg(D + iC) + const` wherever `G ≠ 0`.
  - And `arg(P + i) = π/2 − arctan P` is continuous for real `P`.
  - So `LogToAtan`'s output **is** a D-θ witness, explicit and continuous on every interval free of `G`'s real
    zeros, up to an additive constant.
- **It is a witness, not a new meaning.** It plugs into A6b-S's `∀ θ` and A6c's `∃ θ`. No D-V, D-θ or D-G change.
  The checker would verify, per recursion step, `BD − AC = G` and `G·P = AD + BC`: multiplication and comparison
  only, kernel-friendly (CLAUDE.md, no gcds in the kernel), witness-only (rule 9c).
- **Theorem 2.8.4 is not needed for soundness.** A checked chain is sound on intervals free of `G`'s real zeros. If
  `G` has a real zero, `S_α` has one too, and that point is an excluded point: A6c's case.
  - Checked certificates need not come from Rothstein–Trager (S14′ admits vacuous terms; `excluded_meets_I`), so
    Theorem 2.8.4's hypothesis is not available in general.
  - It only explains why the producer seldom meets `G ≠ const`.
- **What it does not do:**
  - **A6c's crossings:** where `S_α` has a real zero (`G` non-constant), Rioboo's form has a jump too.
  - **A6d's chart crossings:** Bronstein p. 70.
  - So Rioboo is a **presentation** layer, explicit `arctan` closed forms. It is not on the path to A6c or A6d.
- **Where it helps A6d.** With `θ` given by `arctan` of polynomials, the limits `H(±∞)`, and so the jump constant
  `P`, follow from the leading coefficients' signs (`Real.tendsto_arctan_atTop`/`atBot`), with no winding count.

### 5.3 What a Rioboo stage (A6r) would need

| piece | what | status |
|---|---|---|
| A6r-0 | the analytic lemma: a checked `LogToAtan` chain over `ℝ[x]` gives a continuous argument of `A + iB` (up to a constant) on intervals free of `G`'s zeros; `arctan` of polynomials (Mathlib: `HasDerivAt.arctan`, `Real.continuous_arctan`) | new; no trust base; gives closed forms in path tests |
| A6r-1 | the chain as a certificate, `(a, b)` rational (the 9 non-real-pair answers with roots in `ℚ(i)`, A6 scoping report §4); its checker; an untrusted producer (sympy) | **trust base and certificate language: sign-off** |
| A6r-2 | `(a, b)` algebraic: 10 of the 19 non-real-pair answers need `√3` (`ℚ(√3)` for `b`). Either the chain over a number field (ADR 0033's `NF P`), or Bronstein's generic form over `ℚ(u, v)`, with the non-vanishing of `G` at the real solutions witnessed by a Nullstellensatz identity `G·H + λ·P + μ·Q = 1` | new mathematics in Lean; the costliest piece |
| pair grouping | `S_ᾱ = conj S_α` on `ℝ` (ADR 0050 Q2) | new, small; from `realRep_real` |

**Recommendation (decision 4):** not now. If the lead wants explicit closed forms early, A6r-0 alone (250–500 lines)
is cheap and gives `arctan` forms in path tests without the trust base.

## 6. Staged plan and estimates

**Calibration.** Actuals on `main` (Commands run, item 7):
- **A6a (ADR 0049):** library 580; tests 380 + 177 + 54 = 611; statement check 225 + script 232. About 1,650 in
  all.
- **A6b (ADR 0050):** library 833; tests 688 + 277 + 570 = 1,535; check 254 + 330. About 2,950 in all, against an
  estimate of 1,000–1,600: 1.8× the upper end.
- **Where A6b's overrun came from:** the closed-form kernel path tests, and the controls proved false as statements
  (ADR 0050's own analysis).
- **Rules applied below:** tests at 1–1.7× the library, kernel path tests priced separately, and 450–600 per
  statement check.

| stage | content | prerequisites | library | tests | statement check | total |
|---|---|---|---|---|---|---|
| **A6c** | A6c-K/K′ (250–450); global assembly A6c-G, continuous arguments per component, locally finite step functions (200–400); the `integrateExpr` instance A6c-R∀/∃, A6c-DI, A6c-NV (100–150) | A6b (built) | 550–1,000 | 500–900 (§3.5 controls; one kernel path test reusing ADR 0050's run) | 450–600 | **1,500–2,500** |
| **A6d-1** | `tGerm` as `tan`; scaled coherence (`n = 0`) and openness of the conditions; the real pullback and realness; A6c-G in `x`; the jump formula A6d-J | A6c; A5b (built); **no bridge change** | 550–950 | 500–900 (`1/(2 + cos x)` kernel run and closed form; the `H ∘ tan` control; the `[0, 2π]` integral; optional `TRIG26` entry) | 450–600 | **1,500–2,450** |
| D-Π′ (optional; decision 1 (b)) | per-distinct-argument generators; exactness lemma | — | 80–150 | 50–100 | update of `Adr49Statements` (50–100) | **180–350** |
| A6e | A7's routes on intervals: real branch of `Y`, real forms of A7's certificates (new definitions), `ev x = X` (decision 3 (b): 150–400) | A6c; decision 3 | — | — | — | **1,650–3,300** (the A6 report's 800–1,600 at A6b's factor, plus the clause) |
| A6d-2 | A6e composed with A6d-1's trig gluing (83 answers) | A6e, A6d-1 | — | — | — | **700–1,300** |
| A6r (optional; decision 4) | A6r-0 / -1 / -2 (§5.3) | A6b | — | — | — | A6r-0 **250–500**; A6r-1 **600–1,200**; A6r-2 **800–1,800** |

- **A6c + A6d-1:** about **3,000–4,950** lines, with no signed-off definition or statement changed (decision 1
  (a), and decision 3 not needed yet).
- **Through A6d-2:** about **5,350–9,550**.
- **Order:** A6c → A6d-1 → (decision 3) → A6e → A6d-2. A6r at any point after A6b, independent of the rest.
- **Timeboxes:** 1 day for each stage ADR's draft (as A6a, A6b), and 1 day per build. Past either, stop and report.
- **Memory (rule 8; `run_tests.py`'s caps):**
  - Narrow-import test files must stay under the 6,144 MB parallel cap. ADR 0050's ran at 4.38 GB.
  - Kernel path tests go to `Test/Kernel/` with `TIMED`/`RSS_MB` rows (sequential phase). ADR 0050's ran at
    7.84 GB.
  - This scoping's `#check` files peaked at 4.19 GB.

**Stop triggers (proposed for the stage ADRs).**
- **A6cd-S1.** A signed-off definition or statement must change: ADR 0049's D-C or D-Π, ADR 0050's D-V/D-θ/D-G or
  A6b-S/R, ADR 0048's reads. Decision 1 (b) and decision 3 (a) are the expected instances, raised as decisions,
  not discovered.
- **A6cd-S2.** `checkTowerIntegral` refuses the vacuous-pair control of §3.5. Then the forced θ-jump is unreachable
  by checked certificates, and the ∀ form's nonzero integers need another witness, or an argument that they cannot
  occur.
- **A6cd-S3.** A test file is over `run_tests.py`'s limits.
- **A6cd-S4.** A6d-1's real pullback (item 3 of §4.2) cannot be read from D-TD's existence half without the trig
  route's internals: a change to `Risch/Route/` or `Risch/Trig/`, with the Route triggers of rule 12.

## 7. Decisions for the lead

1. **The D-Π amendment.**
   - **(a) Recommended.** Not now. A6c states its jumps by explicit per-slot integers (§3.3), D-Π stays as signed
     off (an upper bound), and the status note's "blocked on D-Π" is corrected by this ADR.
   - **(b)** Amend D-Π first (§3.3's text, 180–350 lines, trust base), then also state A6c-R∀ as "the jumps lie in
     `Re(periods′ c)`, every element reached".
2. **Where crossing goes.** The lead's earlier decision 4 folded crossing into A6d.
   - **Recommended:** A6c as its own ADR and build: the generic A6c-K plus the `integrateExpr` instance. A6d-1
     consumes it, and the `integrateExpr` instance costs only 100–150 more.
   - **Alternative:** one ADR for A6c + A6d-1, with two builds.
3. **`ev x = X` for the routed answers** (needed by A6e and A6d-2 only).
   - **Recommended:** (b), sibling statements, decided with A6e's ADR.
   - (a), the added conjunct, was approved in principle. It changes three statement checks (trust base) and touches
     `Risch/Route/`.
4. **Rioboo (A6r).**
   - **Recommended:** optional and later.
   - A6r-0 (the analytic lemma, no trust base) may be added to A6d-1 if the lead wants `arctan` closed forms
     derived rather than hand-proved.
5. **A6c-R∃'s domain.** Recommended: ADR 0026's conditions on `J`, matching A6a/A6b. "Continuous" in the brief's
   sense, with removable singularities of the expression included, is a separate extension (§9).

## 8. Pre-sign-off checklist

This is a scoping ADR, and the CLAUDE.md checklist applies to the stage ADRs (A6c, A6d-1), each with a compiled
draft. What this note already fixes for them:
- **Rule 9c.** A6c and A6d-1 add no certificate inputs. Maps, representatives and arguments are quantified (`∀`,
  or `∃` with the freedom stated). A6r would add witnesses only (Euclid chains), checked by multiplication.
- **Degenerate rows to test:** repeated arguments (`log x − log x`); repeated `rs`; an even-order zero; the vacuous
  conjugate pair; `Z = ∅`; infinite `Z` (trig); disconnected `J`; a condition failing inside `J`; `q < 0`; `e` with
  a pole at a chart point (then `e_t` has a residue at `∞`, the conditions fail and the point is outside `J`); a
  complex coefficient (control only).
- **Non-vacuity (checklist 10):** A6c-NV with `Z ≠ ∅`; A6d-1 on `1/(2 + cos x)` on `ℝ`.
- **Corpus reach (checklist 9):**
  - A6c changes no run. Its reach is the 120 `integrateExpr` answers on any interval with the conditions; A6b
    already covers those intervals free of excluded points.
  - A6d-1's reach is the 26 `TRIG26` answers, all `n = 0` (`TRIG26_RESULTS.md`).
  - Measured through the Lean entry points at the stage ADR, by tagging which of them have `e` defined on all of
    `ℝ`.

## 9. Not covered, and noticed (rule 6: listed, not acted on)

- **A4-NG:** answers with no real point where the conditions hold; off-real gluing.
- **Removable singularities:** `e` continuous at a point where an ADR 0026 condition fails. This needs a condition
  weaker than the expression's own.
- **`integrateK` (M2-I) trig answers have no analytic `integral` meaning yet, not even pointwise.** **Recorded by the
  lead (2026-12-13) as a candidate for the next scoping.**
  - These are about 430 answers: `TRIG_RESULTS.md` 21, `TRIG2_RESULTS.md` 350, `TRIG_BQ_RESULTS.md` 55, by their
    `| integral |` rows; counted, not re-run.
  - `grep integrateK` finds nothing in `Risch/Analytic/` or the analytic ADRs.
  - Their towers use `e^{iqx}`, which is entire, so whole-interval gluing would have no chart points. A pointwise
    stage (an A5a analogue for `ExprK ℚ(i)` towers) would come first. A candidate for its own scoping.
- **`corpus/CONST_RESULTS.md`** still says "e = G′ wherever G's conditions hold". A6a's A6-C gave that its real
  meaning, and the file is unchanged by decision (ADR 0049 Q4).
- **The old spike worktree `~/scratch/wt-analytic`** (branch `spike/analytic-model`, `27605c40`) predates ADRs
  0040–0050. This session did not use it; this ADR was written in a new worktree from `origin/main`.

## 10. Commands run (2026-12-13)

1. `git worktree add ~/scratch/wt-a6cd-scope -b a6cd-scope origin/main` (at `284617cf`).
2. Reservation: one row in `RESERVED.md`, committed on `a6cd-scope`; `scripts/ci_local/docs_only.sh origin/main
   HEAD` printed `docs-only`. Then
   `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/a6cd-scope/docmerge.sh "reserve ADR 0066 …"` printed
   `docs_only: docs-only` and `3526242d Merge a6cd-scope: reserve ADR 0066 (analytic continuity, A6c/A6d scoping)
   (docs only)`. The script is a copy of `~/scratch/fqperf/docmerge-adr63.sh` with the branch name changed.
3. `pdftotext -layout` of Bronstein, read pp. 59–70 and 73; `pdftoppm` of PDF pages 72, 74 and 75 (printed 60, 62,
   63), checked against the page images.
4. A detached check worktree `~/scratch/a6cd-scope/wt-chk` at `fff5ebe4` (`adr50-a6b-build`, whose
   `Risch/Analytic/*.lean` are byte-identical to `main`'s: a `cmp` loop printed nothing), with `.lake/build` copied from
   `~/scratch/wt-a6b-build`.
   `lake env lean ~/scratch/a6cd-scope/lean/Chk.lean` checked 31 Mathlib and 41 project names.
   - The first run failed: 7 errors, "Unknown identifier", for the `meromorphicOrderAt*` names and
     `codiscreteWithin`, because the module was not imported and `Filter` was not opened.
   - After adding `Mathlib.Analysis.Meromorphic.Order` and `open Filter`, it ran with no errors: 2.31 s, 4,191,812 KB.
5. `lake env lean ~/scratch/a6cd-scope/lean/Chk2.lean`: `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
   `MeromorphicOn.divisor`, `Function.locallyFinsuppWithin`, `Real.hasDerivAt_tan`, `HasDerivAt.comp`,
   `IsLocallyConstant.apply_eq_of_isPreconnected`, `isPreconnected_Ioo`, `AnalyticAt.restrictScalars`,
   `Risch.Analytic.A6b.realForm`. No errors.
   Then `Chk3.lean`: the project names `realLocal_of_conditions`, `repOf_sound`, `Risch.Trig.scaled_setup`,
   `checkTowerIntegral`, `TowerIntegralCert.logs`, `integral_germ_struct_w`, `integral_germ_struct`, `KHypsK`, `cSDom`,
   `IsRep`, `expAn`, `AnG`, `mk`, `M`, `constants`, `eq_of_punctured`, `rootsC`, `RootSumX`, `logDeriv`, `Lvl.x`,
   `kbridge`, `cval_toK_real`.
   - The first run gave one error, "Unknown identifier `scaled_setup`": it is in `Risch.Trig`, which was not open.
   - With the full name, it ran with no errors.
6. `grep -ln 'hyp_bridge\|g0_bridge\|hypK_bridge_norm\|TrigG0Reads\|TrigHypReads' Test/*.lean scripts/*.py`:
   `Test/Adr14Statements.lean`, `Test/Adr24Statements.lean`, `Test/Adr46Path.lean`, `Test/Adr48.lean`,
   `Test/Adr48Statements.lean`, `scripts/test_adr14_statements.py`, `scripts/test_adr48_statements.py`.
7. `wc -l` of the A6a/A6b library, test and statement-check files (numbers in §6).
8. Corpus counts:
   - `grep -c 'direct ran: risch integral (n = 0)' corpus/TRIG26_RESULTS.md` gives 26 (of 26 rows).
   - The routed counts are from `ROUTE_NORM_RESULTS.md`'s table: 5 + 30 + 11 + 37 = 83.
   - `grep -c '| integral |'` on the three M2-I records gives 21, 356 and 85 rows. The 356 and 85 include rows of
     the files' other tables; the headers say 350 and 55 `integral` answers, which §9 uses.

## 11. The lead's decisions (2026-12-13), and A6cd-S2

### 11.1 Decisions (verbatim)

```
ADR 0066 decisions: (1) skip D-Π; (2) A6c and A6d-1 as stages of this
ADR, A6c first and gated on its own; (3) sibling lemmas for ev x = X,
details with A6e; (4) Rioboo deferred; (5) "continuous" = ADR 0026's
conditions, plus a stated relation to ordinary continuity of the
integrand (proved implication, or exactly where they're stronger).
Build A6cd-S2's kernel check first; if checkTowerIntegral rejects the
control, stop and report. Estimate accepted (A6c + A6d-1 about
3,000–4,950); stop if projected past ~6,400. Record the ~430
integrateK trig answers without analytic meaning as a candidate for
the next scoping.
```

**Recorded:**

1. **D-Π:** no amendment. A6c states its jumps by explicit per-slot integers (§3.3). ADR 0049's D-Π is unchanged.
2. **Stages:**
   - A6c and A6d-1 are stages of this ADR, each with its own compiled Lean draft, checklist and review.
   - A6c goes first and through the gate on its own.
   - A6d-1 follows.
3. **`ev x = X`:** sibling lemmas, with the signed-off bridges unchanged. Details belong to A6e's ADR.
4. **Rioboo (A6r):** deferred.
5. **"Continuous" means ADR 0026's conditions,** plus a stated relation to ordinary continuity of the integrand. A6c's
   draft adds:
   - **A6c-C, the implication, proved:** the conditions at every point of an open `J` imply that `realValAt · e` is
     continuous on `J`, indeed analytic at each point (from `realLocal_of_conditions`).
   - **Where the conditions are strictly stronger** (v2, review U-1: the definition plus examples, not more). They
     fail exactly at the points where some subterm meets its guard; `RealHoldsAt` has only two non-trivial clauses,
     `nonzero a` (an `inv` or negative-`zpow` argument `≠ 0`) and `logArg a` (`0 <` the argument); `expArg` is `True`. There
     the integrand's Lean function may be:
     - genuinely singular;
     - removably singular, with a junk value;
     - continuous only through junk values (e.g. `exp(log x)` on `x < 0`, which Lean reads as `|x|`).
   - **The converse fails,** shown by controls proved false for each of the last two kinds. Removable singularities
     stay out of A6c's headline (§9).
6. **Estimate:** A6c + A6d-1 accepted at about 3,000–4,950 lines. **New stop trigger A6cd-S5:** stop and report if
   the projection passes about 6,400.
7. **`integrateK`'s about 430 trig `integral` answers** without an analytic meaning: recorded as a candidate for the
   next scoping (§9).

### 11.2 A6cd-S2: the kernel check (passed)

**The certificate.** The run's certificate on `e = x`, plus the root sum `Σ_{α² + 1 = 0} α·log x`, with evidence:
- `R = z² + 1`, `S = x`;
- `u = 1`, `v = −z/2` (so `u·R + v·R′ = 1`);
- `A = 1`, `B = x`, `Q = 0`;
- `e = 1`, `g = z`, `H = 0`.

Its contribution is `(p₀·g₀ + p₁·g₁)/(e·B) = (Σα)/x = 0`. Its argument `x` has a real zero at `0`, where the
integrand is analytic, and its roots `±i` are non-real.

**Negative controls (rule 9):**
- **`rsSum1`:** the same shape with `R = z² − z + 1`. The roots are non-real and `Σα = 1`, with honest evidence
  `u = 4/3`, `v = 1/3 − 2z/3`.
  - It passes `rootSumOk`, and its contribution is `1/x`.
  - So the run's certificate with it added fails the identity.
  - Non-vacuous (checklist 12): it differs from the honest pair only in `R`'s linear coefficient, and fails at the
    sum, not at the evidence.
- **`rsForgedG`:** the honest pair claiming `g = 0`, that is, a zero contribution by fiat. It fails `rootSumOk`.

**The file.** `~/scratch/a6cd-scope/lean/S2Check.lean` (`import Risch`; scratch for now). It moves to
`Test/Kernel/` with a narrow import at A6c's build.

**Run.** Compiled in a detached worktree of `origin/main` at `3526242d` (`~/scratch/a6cd-scope/wt-chk`).
- Its `.lake/build` was copied from `~/scratch/wt-pub3`, at `3042f72c`.
- `git diff --name-only 3042f72c origin/main` over the 496 files in the import closure of
  `Risch.Analytic.{RealForm,TrigGerm2}` is empty.
- Command: `/usr/bin/time -f '%e s %M KB' timeout 1800 nice -n 10 lake env lean ~/scratch/a6cd-scope/lean/S2Check.lean`.

**Result.** Eight `#guard`s passed, and the three kernel theorems were proved:

```
'ctlConj_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ctlSum1_rej' depends on axioms: [propext, Classical.choice, Quot.sound]
'ctlForgedG_rej' depends on axioms: [propext, Classical.choice, Quot.sound]
14.11 s 5901936 KB
```

- `ctlConj_ok : ctlWith rsPair = true` (`decide +kernel`): **the control is accepted**, so A6cd-S2 did not fire.
- `ctlSum1_rej` and `ctlForgedG_rej` are `= false` (`decide +kernel`).
- The run took 5.9 GB with `import Risch`, near the 6,144 MB parallel cap. The test at the build uses a narrow import,
  or goes to the sequential phase with `TIMED`/`RSS_MB` rows.

## 12. Stage A6c: the Lean draft (v1, 2026-12-13), for review and sign-off

**Files.** `~/scratch/a6cd-scope/a6c/DraftA6c.lean` (1,108 lines) and `TestsA6c.lean` (690 lines), compiled in
that order (concatenated as `AllA6c.lean`). Copies are in `notes/research/analytic-model/adr66/`. The draft imports
`Risch.Analytic.RealForm` (ADR 0050) and changes nothing on `main`.
- Compiled in the detached worktree `~/scratch/a6cd-scope/wt-chk` (`origin/main` `3526242d`, build copied from
  `~/scratch/wt-pub3`, identical on the import closure; §11.2).
- Command: `/usr/bin/time -f '%e s %M KB' timeout 1800 nice -n 10 lake env lean ~/scratch/a6cd-scope/a6c/AllA6c.lean`.
- **Result:** no error, no warning, **no `sorry`**; `11.03 s 4800568 KB` (under `run_tests.py`'s 6,144 MB parallel
  cap). The 22 `#print axioms` lines all print `[propext, Classical.choice, Quot.sound]`.
- Re-run with `-DautoImplicit=false` (no auto-bound names): exit 0, no error or warning, the same 22 axiom lines,
  `10.71 s 4787168 KB` (`compile-v1-noauto.out`).

### 12.1 What the draft states

**No new meaning definition, and no signed-off definition or statement changes.** D-V, D-θ, D-G (ADR 0050) and D-C,
D-Π (ADR 0049) are used as they are on `main`. The one new definition in a stated lemma is `ordZ` (below); the slot
definitions are proof devices.

| id | Lean | statement (short) |
|---|---|---|
| D-ord (helper, for sign-off as it appears in A6c-K) | `ordZ u x := (meromorphicOrderAt u x).untop₀` | the integer order (`0` at `⊤`; A6c-K uses it only where the order is finite) |
| **A6c-K** | `cross_local` | `f` analytic at `x`, `V` meromorphic, `Uᵢ` meromorphic of finite order, `f = V′ + Σ cᵢ·logDeriv Uᵢ` on a punctured neighbourhood (`cᵢ ∈ ℂ`) → `0 ≤ ord V` and `Σ cᵢ·ord Uᵢ = 0` |
| A6c-K1 | `cross_v_nonneg` | the first half alone (no hypothesis on `V`) |
| **A6c-K′** | `cross_real` | at a real `t₀`, with representatives on a punctured real neighbourhood and continuous arguments on each side for the slots with `Im cᵢ ≠ 0`: the real form `Re V + Σ (Re cᵢ·log‖Uᵢ‖ − Im cᵢ·θᵢ)` has one-sided limits `Lm`, `Lp` and `∃ k : ι → ℤ, Lp − Lm = −2π·Σ kᵢ·Im cᵢ` |
| **A6c-G** | `cross_global` | `J` open, preconnected; `f` continuous on `J`; every point of `J` has a punctured neighbourhood free of `Z`; `R` an antiderivative of `f` on `J \ Z`; at each `z ∈ J ∩ Z` one-sided limits differing by an element of `Λ` → `∃ F`, antiderivative of `f` on `J`, with `(F − R)(t₂) − (F − R)(t₁) ∈ Λ` on `J \ Z` |
| A6c-G∃ | `cross_exists_shift` | with `Λ = {−2π·Σ kᵢ·Im cᵢ}`: integer functions `n`, locally constant on `J \ Z`, with `F − C = R − 2π·Σ nᵢ·Im cᵢ` there |
| **A6c-C** | `integrand_continuousOn` | ADR 0026's conditions on an open `J` → `t ↦ realValAt t e` continuous on `J` (decision 5) |
| **A6c-S∀** | `realForm_cross_struct` | any checked `c`; `J` open, preconnected, conditions throughout; the run's maps on `J`; **any `Z` closed and discrete in `J`**; `V` (D-V on `J \ Z`, v2: review G-1), `U`, `S` (D-V on `J \ Z`, nonzero there), `θ` (D-θ on `J \ Z`) → `∃ F`, antiderivative of the real integrand on all of `J`, and between points of `J \ Z`, `F − G_ℝ` changes by `−2π·(c.roots.map fun rs => Σ_α k rs α·Im α).sum` |
| **A6c-R∀** | `realForm_cross` | the same for `integrateExpr e`'s `integral` answer (`hr`) |
| **A6c-S∃** | `realForm_cross_exists_struct` | same hypotheses → `∃ θ'` (D-θ on `J \ Z`, keyed by `(rs, α)` as D-G's) and `∃ F`, antiderivative on `J`, with `F = G_ℝ(θ')` on `J \ Z` |
| **A6c-R∃** (headline) | `realForm_cross_exists` | the same for `integrateExpr e`'s `integral` answer (`hr`) |

Helpers (proved): `ord_zero_fun`, `ord_const_mul_ge`, `ord_sum_ge`, `ord_logDeriv_ge`, `logPart_ge`, `deriv_ord_nonneg`,
`subX_mero`, `logDeriv_sub_polar`, `ord_polar`, `slot_factor`, `ev_real_punct`, `norm_sub_zpow`, `slot_log`,
`two_pi_const_Ioo`, `slot_arg_side`, `side_factor_right`, `side_factor_left`, `const_near`, `const_Ioo`, `open_diff`,
`list_sum_fin`, `rootSum_slots`, `realForm_slots`, `jump_slots`, `mk_sum_mero`, `logDeriv_mk`, `germ_slots`,
`fun_identity`, `coh_at`, `rep_agree`, `RealRep.restrict`, `punct_mem_diff`. Proof devices: `Slot`, `slots`, `coef`,
`slotFun`, `lamHom`.

**How the proofs go.**
- **A6c-K** by orders, with no residue: `meromorphicOrderAt_logDeriv_eq_neg_one`/`_nonneg` bound the log part below
  by `−1`; `meromorphicOrderAt_deriv` rules out a pole of `V`; the polar parts `mᵢ/(z − x)` (from
  `meromorphicOrderAt_eq_int_iff`) leave `(Σ cᵢmᵢ)/(z − x)` analytic, so the sum is `0` (`ord_polar`).
- **A6c-K′** per slot: `Uᵢ = (z − t₀)^{mᵢ}·exp Lᵢ` (`slot_factor`, ADR 0050's `local_log`); on each side the argument
  is `Im Lᵢ + φ + 2πk` with `φ = 0` on the right and `mᵢπ` on the left (`slot_arg_side`); the real and imaginary
  parts of K2 cancel the `log|t − t₀|` and `mᵢπ` terms.
- **A6c-G** without induction over `Z`: an antiderivative by the FTC; the class of `F − R` in `ℝ ⧸ Λ` (by the right
  limit at points of `Z`) is locally constant on `J`, hence constant (`IsLocallyConstant.apply_eq_of_preconnectedSpace`).
- **The instance**: at each `z ∈ J ∩ Z`, coherence (ADR 0049's `run_coherent`, `rootArg_coherent`) gives functions
  whose germs are the run's at and near `z`; S14′'s identity (`checkTowerIntegral_sound_gen`) becomes a function
  identity (`fun_identity`); representatives agree with them near `z` (`rep_agree`); A6c-K′ gives the jump, A6b-S the
  antiderivative off `Z`, A6c-G the rest. **Slots**: one per log term (by position) and one per distinct
  `(rs, α)` with coefficient `(multiplicity of rs)·α`, so the integers are keyed by root-sum value and root, as D-G's
  arguments are (§3.1 "slot"); `jump_slots` turns them into the list formula of §3.3.
- **A6c-R∃** from A6c-R∀: the integers are chosen as a function of the value of `F − G_ℝ`, which is locally constant
  on `J \ Z`, so the shifted arguments `θ + 2πn` stay continuous there.

### 12.2 Differences from §3.4's shapes

1. **`Z` is a parameter**: any set closed and discrete in `J` (every point of `J`, points of `Z` included, has a
   punctured neighbourhood free of `Z`),
   with the representatives nonzero on `J \ Z`. The excluded set is one such `Z` (ADR 0049's
   `run_branches_codiscrete` gives the discreteness, A6b's `RealRep.ne_zero` the nonvanishing); a larger discrete
   set is allowed. No definition of "the excluded set" is added.
2. **Structure forms and headlines** (as ADR 0050's A6b-S/A6b-R): the S forms hold for any checked certificate, the
   R forms name the run's answer (`hr`, rule 9c). The crossing path tests need the S forms, since their
   certificates are checked controls on the run's tower, not the run's answers.
3. **A6c-K has one family with complex coefficients**; the realness of the log coefficients enters only in the
   instance (`coef`'s log slots are `ℚ`-valued, so `Im = 0`). A complex log coefficient would make `log|·|` jump,
   and A6c-K′'s jump formula already accounts for it through `Im cᵢ`.
4. **Preconnectedness is not needed for truth.** On a disconnected open `J` the conclusions hold component by
   component (`F` is `∃`-quantified). It is kept (intervals are the target), so §3.5's "disconnected `J`" control
   was wrong and is dropped; dropping the hypothesis instead would cost 60–120 lines (decision A6c-Q2).
5. **`J` is open.** A closed or half-open interval's endpoints are not covered; at an endpoint inside the
   conditions' set, a slightly larger open interval does it.

### 12.3 Decision 5: the conditions against ordinary continuity

- **Proved implication, A6c-C** (`integrand_continuousOn`): ADR 0026's conditions on an open `J` make the real
  integrand continuous on `J` (it is the real part of a function analytic at each point).
- **Where the conditions are strictly stronger**: they fail exactly at the points where a subterm meets its guard
  (`Expr.conditions`: a zero `inv`/negative-`zpow` argument, a `log` argument `≤ 0`). This is the definition plus
  examples (v2, review U-1), each a proved control:
  - `cont_not_cond`: `exp(log x)` at `−1`: the condition fails, but Lean's reading `exp(Real.log t)` is continuous
    there (`Real.log` is `log|·|`): a counterexample to A6c-C's converse;
  - (v2) `cont_not_cond_interval`: the same on all of `(−2, −1)`, where Lean's reading is `−t` with the
    antiderivative `−t²/2` while the condition fails everywhere: the restriction loses whole intervals;
  - `removable_not_cont` (relabelled in v2: **not** a counterexample to the converse): `x·x⁻¹` at `0`: neither does
    the condition hold nor is Lean's reading continuous (junk value `0`), though the function extends
    continuously (`→ 1`). So "continuous" in the sense "extends continuously" is not covered by A6c.
- At a genuine singularity the conditions fail and no antiderivative exists across it (`no_antideriv_inv`, `1/x` on
  `(−1, 1)`). Removable singularities and junk-continuous points stay out of A6c (§9).

### 12.4 Pre-sign-off checklist (CLAUDE.md)

1. **Rule 9c.** No certificate input is added. `e`, the run (`rc`, `o`, `h`), `c` with `hc` (and `hr` in the
   headlines) are the run's; `J`, `Z`, the maps, the representatives and the arguments are quantified: `∀` (the maps,
   `Z`, `V`, `U`, `S`, and `θ` in the ∀ forms), or `∃` with the freedom stated (`θ'` in the ∃ forms: the given
   arguments shifted by `2π·n`, `n` locally constant on `J \ Z`; `F` unique up to a constant on `J`, by
   `is_const_of_deriv_eq_zero`).
2. **Degenerate settings** (machine-checked where marked ✓):
   - `Z = ∅` ✓ (`path_x_headline`); a log-only excluded point ✓ (`path_cross_excl`); a conjugate pair sharing a
     zero ✓ (`path_cross_pair`, the A6cd-S2 certificate);
   - per-side arguments that disagree ✓ (`forced_jump`, `forced_jump_hyps`, `noJump_false`);
   - the integrand not analytic at the point ✓ (`crossK_needs_analytic`); a failing condition inside `J` ✓
     (`no_antideriv_inv`); `f` discontinuous ✓ (`globalNoCont_false`); jumps outside `Λ` ✓
     (`globalNoLattice_false`);
   - an even-order zero (`m = 2`) ✓ (`even_order_no_jump`, §12.7; added after v1);
   - a repeated root sum (`rs` twice in `c.roots`) ✓ (`path_cross_pair2`, §12.7; added after v1);
   - characteristic `p` and the zero derivation do not arise (the germ field over `ℂ` with `d/dz`).
3. **Honest-input controls.** `path_x_headline` (the run's own answer, no excluded point: no re-choice, `F = G_ℝ`)
   and `path_cross_excl` (an excluded point with log terms only: crossed with no jump).
4. **No unstated signatures.** Every lemma the headlines use is stated in §12.1.
5. **Path coverage.** On `integrateExpr`'s answers, `J \ Z` is handled by A6b-S, each `z ∈ J ∩ Z` by A6c-K′ (log
   slots and root slots), the whole of `J` by A6c-G. End-to-end: the headline on a run's own answer
   (`path_x_headline`), and the structure forms on checked certificates of the run's tower through every stage, with
   log slots only (`path_cross_excl`) and with root slots (`path_cross_pair`). The corpus's own answers are expected
   to have `Z ∩ J = ∅` where the integrand is analytic (§2.3 and the A6 scoping report's F3, numeric and unverified),
   so the crossing paths use checked controls.
6. **Stand-ins.** None: every run in the tests is kernel-checked (`ctlExcl_ok`, `ctlPairX_ok`, `isX_ok`).
7. **Failure-site table** (below), with the script's output.
8. **Mutation table** (below), from the shared harness.
9. **Corpus reach.** A6c changes no run and no answer. Its statements cover every `integrateExpr` `integral` answer
   on every open interval where ADR 0026's conditions hold; there is no per-entry reach to measure.
10. **Non-vacuity.** The headline's hypotheses are met on `x`'s own answer (`path_x_headline`); the crossing's on two
    checked certificates with `Z = {0}` (`path_cross_excl`, `path_cross_pair`). A failure-site row "no realization
    exists" cites them. On a general answer, A6b-NV's intervals with `Z = ∅` meet A6c-R's hypotheses.
11. **Routing conservativity.** No routing change.
12. **Negative controls are non-vacuous.** Each control's data meet every other hypothesis (`forced_jump_hyps`; the
    `GlobalNo*` counterexamples meet the remaining hypotheses in the proof); the mutated statements are refuted on
    instances, not on vacuous inputs; the two control certificates pass `checkTowerIntegral` (kernel).
13. **`ImplSound`/`ImplDecides`.** Not applicable (no level questions).
14. **Statement check in `ci.yml`.** At the build (A6c-b): `Test/Adr66Statements.lean` and
    `scripts/test_adr66_statements.py`, added to `fullsuite.sh` and `ci.yml`'s statement step in the same merge.

**Failure-site table** (`check_failure_sites.py` reads one file; it runs on `AllA6c.lean`, where the controls are
declared theorems; rows excluded only by a control are marked "(control)").

| failure site | excluded by |
|---|---|
| the integrand is not analytic at an excluded point | `cross_local`, `crossK_needs_analytic` |
| `v` has a pole at an excluded point | `cross_v_nonneg`, `cross_local` |
| the log-modulus terms leave a logarithmic singularity at the point | `cross_local`, `slot_log`, `cross_real` |
| an argument changes across the point by other than `mπ + 2πk` | `slot_arg_side`, `two_pi_const_Ioo`, `side_factor_left`, `side_factor_right` |
| the one-sided limits do not exist | `cross_real` |
| the jump is not in the stated lattice | `cross_real`, `noJump_false`, `crossRe_false` |
| arguments chosen per side make `G_ℝ` jump, and no re-choice removes it | `cross_exists_shift`, `realForm_cross_exists_struct`, `forced_jump`, `path_cross_pair` |
| the integrand is not continuous on `J`, so no antiderivative exists | `integrand_continuousOn`, `cross_global`, `globalNoCont_false` |
| a condition fails inside `J` (control) | `no_antideriv_inv` |
| `Z` accumulates in `J` | `cross_global`, `open_diff` |
| `F − G_ℝ` changes by more than the lattice across `J \ Z` | `cross_global`, `globalNoLattice_false` |
| the coherent functions at `z` are not the representatives near `z` | `coh_at`, `rep_agree` |
| the identity at `z` is not the certificate's | `fun_identity`, `germ_slots`, `logDeriv_mk`, `mk_sum_mero` |
| repeated root sums or log arguments are miscounted | `rootSum_slots`, `realForm_slots`, `jump_slots` |
| the certificate is not the run's answer | `realForm_cross`, `realForm_cross_exists` |
| ordinary continuity against the conditions (decision 5) | `integrand_continuousOn`, `cont_not_cond`, `removable_not_cont` |
| no realization exists (item 10) | `path_x_headline`, `path_cross_excl`, `path_cross_pair` |

`python3 scripts/check_failure_sites.py notes/decisions/0066-analytic-continuity.md --section "12.4 Pre-sign-off checklist" --draft ~/scratch/a6cd-scope/a6c/AllA6c.lean`
(from `~/scratch/wt-a6cd-scope`), exit 0; its last line:

```
failure-site check passed (17 rows, draft /home/claude/scratch/a6cd-scope/a6c/AllA6c.lean)
```

(The first run failed on one row, whose cell held `|` inside backticks and broke the table; the row was reworded.)

**Mutation table.** Spec `~/scratch/a6cd-scope/a6c/mutants-a6c.json` (copy beside the draft): the draft, the tests,
8 `prop_mutants`, no `#guard` mutants (every test is a theorem). Command (from `~/scratch/a6cd-scope/a6c`):
`nice -n 19 python3 ~/scratch/a6cd-scope/wt-chk/scripts/mutate_common.py mutants-a6c.json --root ~/scratch/a6cd-scope/wt-chk --strict-listings`
(the harness of `origin/main` `3526242d`). Output (`mut-v1.out`), exit 0:

```
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (9.5 s, peak 5490 MB)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
BASE (proofs on): 0 #guard failures, 0 other errors (9.4 s, peak 5484 MB)
K1 cross_local with f only meromorphic (not analytic) at x: 0 #guard failures, 4 other errors -> caught (proofs on)
K2 cross_local with the order sum equal to 1: 0 #guard failures, 2 other errors -> caught (proofs on)
X1 cross_real with the jump lattice read with Re c (not Im c): 0 #guard failures, 2 other errors -> caught (proofs on)
G1 cross_global without f continuous on J: 0 #guard failures, 4 other errors -> caught (proofs on)
G2 cross_global without the jumps in Λ: 0 #guard failures, 2 other errors -> caught (proofs on)
G3 cross_global without Z discrete in J: 0 #guard failures, 3 other errors -> caught (proofs on)
S1 realForm_cross_struct with the jump lattice read with Re α: 0 #guard failures, 3 other errors -> caught (proofs on)
S2 realForm_cross_exists_struct with the given θ (no re-choice): 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 8 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
```

Each catch, by meaning or by proof shape (the proofs-on caveat, ADR 0037: a compile failure is weaker evidence than a
`#guard`):
- **K1** by meaning: the mutated statement is false (`crossK_needs_analytic`: `f = 1/z` is meromorphic).
- **K2** by meaning: false already for an empty family (`Σ = 0 ≠ 1`).
- **X1** by meaning: with `c = (i, −i)` the Re-reading predicts no jump; `noJump_false` refutes it.
- **G1** by meaning: `globalNoCont_false`. **G2** by meaning: `globalNoLattice_false`.
- **G3** by proof shape only. The mutated statement is false by a Cantor-function counterexample (`R` the Cantor
  function, `Z` the Cantor set, `f = 0`, `Λ = ⊥`): argued, **not machine-checked** (Mathlib's Cantor function was not
  searched for). (v2, review G-3) The v1 remark "a countable `Z` gives no counterexample" was **false**: with a
  dense `Λ` (e.g. `Λ = ℚ`, or the instance's `2π(ℤ + √2ℤ)` for `R = (z² + 1)(z² + 2)`), `Z = {0} ∪ {1/n}` and a step
  function `R = −Σ_{1/n < t} λₙ` (rational `λₙ`, irrational sum) meet every hypothesis but `hZd`. The same example shows
  why `hZd` asks for every point of `J`, points of `Z` included: `Z` must be **closed and discrete in `J`**.
- **S1** by meaning: `crossRe_false`. **S2** by meaning: `path_cross_pair`'s third conjunct (with the given `thJ`, no
  antiderivative equals `G_ℝ` off `0`).

### 12.5 Estimate and actuals

| item | estimate (§6) | draft v1 | note |
|---|---|---|---|
| library | 550–1,000 | 1,108 | 1.1× the upper end: the instance's slot bookkeeping (list sums to finsets, multiplicities) and the germ-to-function identity cost about 250 lines that §6 did not price |
| tests | 500–900 | 690 | 5 controls, 4 mutated statements proved false, 3 path tests (two kernel runs) |
| statement check and script | 450–600 | — | at the build |

**Projection for A6c**: 1,108 + 690 + about 100 at the build (the repeated-root-sum control, the port) + 450–600
(statement check) ≈ **2,350–2,500**, at the upper end of §6's 1,500–2,500. **A6c + A6d-1**: about 3,850–4,950
(A6d-1 at §6's 1,500–2,450), under the stop trigger A6cd-S5 (about 6,400).

**Stop triggers:** A6cd-S1 did not fire (no signed-off definition or statement changed); A6cd-S2 passed (§11.2);
A6cd-S3: 4.8 GB for draft and tests together (the kernel runs included); A6cd-S5: projected at most 4,950.

### 12.6 Decisions for the lead (A6c)

1. **A6c-Q1, `Z` as a parameter** (recommended: as drafted). Any set closed and discrete in `J`; the excluded set
   qualifies (v2: `exclSet_discrete`).
   Defining "the excluded set" would add a definition and change nothing in the conclusions.
2. **A6c-Q2, preconnectedness** (recommended: keep it). It is not needed for truth (§12.2, item 4); dropping it
   costs 60–120 lines (components of an open set in `ℝ`).
3. **A6c-Q3, the module** (recommended): one new module, `Risch/Analytic/Cross.lean`, imported from `Risch.lean`;
   tests `Test/Adr66.lean` (the non-kernel controls) and `Test/Kernel/Adr66Cross.lean` (the runs), with `TIMED`/`RSS_MB`
   rows if over the parallel cap at the narrow import.
4. **A6c-Q4, an existence lemma for representatives and arguments on `J \ Z`** (recommended: not in A6c). A6b-E
   gives them on open convex sets; `J \ Z` is open but not convex, so a per-component version (60–120 lines) would
   be needed for a general non-vacuity statement with `Z ≠ ∅`. Non-vacuity is shown by the path tests (item 10).
5. **A6c-Q5, the A6c-C controls** as decision 5's "exactly where they're stronger" (§12.3): the two kinds of points,
   each with a proved control, and the statement that the conditions fail exactly at guard points.

**The lead's answers (2026-12-13, verbatim):**

```
ADR 0066 §12.6: (1) Z as a parameter; (2) keep preconnectedness;
(3) module layout as proposed; (4) no general existence lemma; (5)
the continuity controls answer decision 5. An independent review of
§12's statements is running; wait for it before building. Meanwhile,
add the planned repeated-root-sum control and an even-order-zero test
to the draft if cheap.
```

Recorded: Q1–Q5 as recommended; no statement changes. The two tests are added in §12.7. The build waits for the
review.

**Next (before the answers):** the lead's review brief for A6c (an independent review per rule 10, if the lead wants one), then the
build A6c-b (port, statement check, lemma-map rows, the repeated-root-sum control), its gate on its own (decision 2).

### 12.7 Added after v1 (the lead, 2026-12-13): the repeated root sum and the even-order zero

Tests only; the draft (`DraftA6c.lean`) and every statement are unchanged, so the running review's object (§12's
statements) is unaffected. `TestsA6c.lean` grows from 690 to 841 lines (v1 kept as `TestsA6c.v1.lean`).

- **`path_cross_pair2` (a repeated root sum).** The run's certificate on `x` with `rsPair` listed **twice**
  (`ctlPair2X_ok`, kernel). D-G keys arguments by `(rs, α)`, so both entries share one argument per root; with
  `thJ` the real form is `t²/2 − 4π` on the left (`pair2_form`). A6c-S∀ applies: between `−1` and `1`, `F − G_ℝ`
  changes by `−4π`, which the list formula reaches with the multiplicity (each of `i`, `−i` counted twice); A6c-S∃
  re-chooses the shared arguments. This exercises `rootSum_slots`' multiplicities end to end.
- **`even_order_no_jump` (an even-order zero).** A6c-K′ on `U₁ = U₂ = z²` (order `2`, `ord_sq_zero`), `c = (i, −i)`,
  `f = V = 0`, the arguments `0` on both sides: the hypotheses hold (the left side's factor is `exp(2πi) = 1`), and
  the one-sided limits are equal: no forced jump.

**Re-runs.**
- Compile (`-DautoImplicit=false`): exit 0, no error or warning, 24 `#print axioms` lines all
  `[propext, Classical.choice, Quot.sound]`, `16.03 s 4814380 KB` (`compile-v2.out`).
- Mutation harness, same spec and command (`mut-v2.out`), exit 0: BASE `16.7 s, peak 5507 MB`; proofs-on
  `8 caught`, the same eight as §12.4 (S2 now with 4 errors).
- The failure-site table is unchanged (it cites no new test), so its check (§12.4) stands.

**Actuals and projection.** Tests 841 lines. A6c ≈ 1,108 + 841 + about 30 (the port) + 450–600 (statement check) =
**2,430–2,580**, 3% over §6's upper end. A6c + A6d-1 ≈ **3,930–5,030**, under A6cd-S5 (about 6,400).

## 13. Draft v2 (the review `notes/reviews/2026-12-adr66-a6c-review.md`, `6ef5e053`; the lead, 2026-12-13)

**The lead's brief (verbatim):**

```
A6c review (adr66-a6c-review, 6ef5e053): merge the note into
a6cd-scope. Before sign-off:
- G-1: ask for v's representative on J \ Z, not J (the reviewer's three
  edits).
- G-2: reversing my decision 4: add the existence lemma (continuous
  arguments on J \ Z; the actual excluded set is closed and discrete in
  J) and an unconditional corollary of the headline for the run's own
  answers.
- G-3: correct the countable-Z remark (dense lattices break it; the
  {0} ∪ {1/n} example) and say "closed and discrete in J" in prose.
- Relabel removable_not_cont (not a counterexample to A6c-C's converse;
  cont_not_cond is); either state §3.3's "exact" in Lean or drop the
  word.
- G-4: add the crossing test Σ_{α²=−1} α·log(x² + αx) (kernel run), and
  tests for multiplicities and even-order zeros.
- Minor: fix M-1 (θ′ continuous in path_cross_pair), record or restore
  the dropped corollary and uniqueness (M-2), fix M-3–M-5.
Then stop; the reviewer re-checks.
```

The note was merged into `a6cd-scope` at `ea3afeae`. **Files (v2):** `~/scratch/a6cd-scope/a6c/DraftA6c.lean`
(1,340 lines), `TestsA6c.lean` (876), `KernelA6c.lean` (257, new: the G-4 run); v1 kept as `DraftA6c.v1.lean`,
`TestsA6c.v1.lean`; copies in `notes/research/analytic-model/adr66/`.

### 13.1 Resolutions

| finding | resolution |
|---|---|
| **G-1** (`hV` on all of `J` presupposes K1) | `hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V` in all four S/R statements (the reviewer's three edits: the type, `RealRep.restrict hV` → `hV` twice, `rep_agree Set.sdiff_subset … h1 h2`). K1 (`cross_v_nonneg`) now carries its own content. Tests pass `RealRep.restrict hV`. |
| **G-2** (no existence for a general answer with `Z ∩ J ≠ ∅`; the lead reverses decision 4) | New: **D-Z `exclSet`** (the excluded set, for sign-off: it appears in A6c-E and A6c-U); **A6c-E1 `exclSet_discrete`** (closed and discrete in `J`, from A6-ZR through `mem_codiscreteWithin`); **`contArg_exists_open`** (continuous arguments on any open `J ⊆ ℝ`, per connected component, glued); **A6c-E `cross_reps_exist`** (representatives on `J \ Z`, nonzero, and continuous arguments); **A6c-U `realForm_cross_unconditional`**: for the run's own `integral` answer on any open interval with the conditions, the maps, the excluded set (closed and discrete), representatives, arguments and `F` exist with `F = G_ℝ` on `J \ Z`. `run_maps_exist` (A5a-R's maps, as `run_family`) is moved into the draft. |
| **G-3** (the countable remark; "discrete") | §12.4's G3 note corrected (the dense-`Λ` counterexample on `{0} ∪ {1/n}`); "closed and discrete in `J`" in §12.1, §12.2 item 1, §12.6 Q1 and the docstrings of `cross_global` and the S/R statements. G3 stays caught by proof shape, its meaning argued (Cantor, or the countable dense-`Λ` example), not machine-checked. |
| **U-1** (`removable_not_cont` mislabelled; "said exactly") | Relabelled (docstring, §12.3): not a counterexample to A6c-C's converse. §11.1/§12.3 now say "the definition plus examples", naming `RealHoldsAt`'s two non-trivial clauses. New control `cont_not_cond_interval` (`exp(log x)` on `(−2, −1)`: an antiderivative exists, the condition fails everywhere). |
| **U-2** (§3.3's "exact") | The word is dropped (§3.3), not stated in Lean. Consequence, recorded: a mutant coarsening the lattice (or dropping multiplicities) leaves the ∀ statement true, so it survives by meaning; `path_cross_pair2` shows the doubled jump is realized, which is what the multiplicity is for. |
| **G-4** (degenerate root slot only; multiplicity, even order) | `path_cross_quad` (`KernelA6c.lean`): `Σ_{α²=−1} α·log(x² + αx)` on `2/(x² + 1)`'s run, kernel-checked (`ctlQX_ok`); `Z = {0}`; the real form with `θQ α = arg(t + α) + π·[t < 0]` is `2·arctan t − π` off `0`; S∀'s `F` changes as `G_ℝ` does (no jump: the two slots' `π`s cancel); S∃ with `ContArg θ'`. Multiplicity: `path_cross_pair2` (§12.7, realized jump `4π`); even order: `even_order_no_jump` (§12.7). The kernel run costs about 9.2 GB with the draft and tests (§13.3): the sequential phase at the build. |
| **M-1** (`θ'` unconstrained in `path_cross_pair`) | The ∃ conjuncts of `path_cross_pair` and `path_cross_pair2` now carry `ContArg (ℝ \ {0}) … (θ' rs α)` for non-real `α`. |
| **M-2** (A6c-DI and uniqueness dropped silently) | Restored: **A6c-Uq `antideriv_unique`** (two antiderivatives on an open preconnected `J` differ by a constant) and **A6c-DI `cross_integral`** (`∫_a^b f = F b − F a` on `J`; with A6c-R∃'s `F`, `G_ℝ(θ')(b) − G_ℝ(θ')(a)` for `a, b ∈ J \ Z`). |
| **M-3** (failure-site row 1) | The row now cites `integrand_continuousOn` and `realForm_cross_struct` (which takes analyticity from `hcond` through `integrand_real`), with `crossK_needs_analytic` as the control (§13.2). |
| **M-4** ("`v` is analytic") | §1 item 2 and §3.1 (K1) say "has an analytic extension (`0 ≤ ord v`)". |
| **M-5** (where the jumps are) | The ∀ forms gain the conjunct `∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y − G_ℝ y = F t − G_ℝ t` (`const_near` with A6b-S). |

**Every statement change in v2:** the four S/R statements' `hV` (G-1); the ∀ forms' new conjunct (M-5). New
statements: `exclSet` (definition), `exclSet_discrete`, `contArg_exists_open`, `CohF.restrict`, `cross_reps_exist`,
`run_maps_exist`, `realForm_cross_unconditional`, `antideriv_unique`, `cross_integral`. No signed-off definition or
statement elsewhere changes.

### 13.2 Failure-site table (v2)

| failure site | excluded by |
|---|---|
| the integrand is not analytic at an excluded point | `integrand_continuousOn`, `realForm_cross_struct`, `crossK_needs_analytic` |
| `v` has a pole at an excluded point | `cross_v_nonneg`, `cross_local` |
| the log-modulus terms leave a logarithmic singularity at the point | `cross_local`, `slot_log`, `cross_real` |
| an argument changes across the point by other than `mπ + 2πk` | `slot_arg_side`, `two_pi_const_Ioo`, `side_factor_left`, `side_factor_right` |
| the one-sided limits do not exist | `cross_real` |
| the jump is not in the stated lattice | `cross_real`, `noJump_false`, `crossRe_false` |
| arguments chosen per side make `G_ℝ` jump, and no re-choice removes it | `cross_exists_shift`, `realForm_cross_exists_struct`, `forced_jump`, `path_cross_pair` |
| a root slot with a nonzero analytic part crosses wrongly | `cross_real`, `path_cross_quad` |
| repeated root sums or log arguments are miscounted | `rootSum_slots`, `realForm_slots`, `jump_slots`, `path_cross_pair2` |
| an even-order zero is treated as a sign change | `side_factor_left`, `even_order_no_jump` |
| the integrand is not continuous on `J`, so no antiderivative exists | `integrand_continuousOn`, `cross_global`, `globalNoCont_false` |
| a condition fails inside `J` (control) | `no_antideriv_inv` |
| `Z` accumulates in `J` | `cross_global`, `open_diff` |
| jumps occur away from `Z` | `realForm_cross_struct`, `const_near` |
| `F − G_ℝ` changes by more than the lattice across `J \ Z` | `cross_global`, `globalNoLattice_false` |
| the coherent functions at `z` are not the representatives near `z` | `coh_at`, `rep_agree` |
| the identity at `z` is not the certificate's | `fun_identity`, `germ_slots`, `logDeriv_mk`, `mk_sum_mero` |
| the certificate is not the run's answer | `realForm_cross`, `realForm_cross_exists` |
| ordinary continuity against the conditions (decision 5) | `integrand_continuousOn`, `cont_not_cond`, `cont_not_cond_interval`, `removable_not_cont` |
| the hypotheses cannot be met for a general answer with `Z ∩ J ≠ ∅` | `exclSet_discrete`, `contArg_exists_open`, `cross_reps_exist`, `realForm_cross_unconditional` |
| `F` is not determined | `antideriv_unique` |
| definite integrals are not read off the certificate | `cross_integral` |
| no realization exists (item 10) | `realForm_cross_unconditional`, `path_x_headline`, `path_cross_excl`, `path_cross_pair`, `path_cross_quad` |

`python3 scripts/check_failure_sites.py notes/decisions/0066-analytic-continuity.md --section "13.2 Failure-site table" --draft ~/scratch/a6cd-scope/a6c/AllK.lean`
(`AllK.lean` = draft + tests + kernel file), exit 0:

```
failure-site check passed (23 rows, draft /home/claude/scratch/a6cd-scope/a6c/AllK.lean)
```

### 13.3 Compile, axioms, mutation

All from `~/scratch/a6cd-scope/wt-chk` (`origin/main` `3526242d`), with `-DautoImplicit=false`:
- draft alone: exit 0, no output;
- draft + tests (`AllA6c.lean`): exit 0, no error or warning, 31 `#print axioms` lines all
  `[propext, Classical.choice, Quot.sound]`, `24.55 s 4822460 KB` (under the 6,144 MB parallel cap);
- draft + tests + kernel file (`AllK.lean`): exit 0, no error or warning, 33 `#print axioms` lines all
  `[propext, Classical.choice, Quot.sound]`, `68.05 s 9155760 KB` (`compile-v2k.out`). The kernel file needs the
  sequential phase at the build (`Test/Kernel/Adr66Cross.lean` with `TIMED`/`RSS_MB` rows, decision Q3).

**Mutation table (v3 spec).** `mutants-a6c.json` now lists the kernel file as a test, and three more
`prop_mutants`: Z1 (`exclSet` without the root-sum terms), E2 (`contArg_exists_open` without continuity), L1 (the
M-5 conjunct on all of `J`). Same command as §12.4 (`mut-v3.out`), exit 0, `867.32 s`:

```
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (68.9 s, peak 9759 MB)
WARNING: BASE's peak 9759 MB is over half the 16384 MB memory cap
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
BASE (proofs on): 0 #guard failures, 0 other errors (67.9 s, peak 9746 MB)
WARNING: BASE (proofs on)'s peak 9746 MB is over half the 16384 MB memory cap
K1 cross_local with f only meromorphic (not analytic) at x: 0 #guard failures, 4 other errors -> caught (proofs on)
K2 cross_local with the order sum equal to 1: 0 #guard failures, 2 other errors -> caught (proofs on)
X1 cross_real with the jump lattice read with Re c (not Im c): 0 #guard failures, 2 other errors -> caught (proofs on)
G1 cross_global without f continuous on J: 0 #guard failures, 4 other errors -> caught (proofs on)
G2 cross_global without the jumps in Λ: 0 #guard failures, 2 other errors -> caught (proofs on)
G3 cross_global without Z discrete in J: 0 #guard failures, 3 other errors -> caught (proofs on)
S1 realForm_cross_struct with the jump lattice read with Re α: 0 #guard failures, 3 other errors -> caught (proofs on)
S2 realForm_cross_exists_struct with the given θ (no re-choice): 0 #guard failures, 5 other errors -> caught (proofs on)
Z1 exclSet without the root-sum terms: 0 #guard failures, 2 other errors -> caught (proofs on)
E2 contArg_exists_open without S continuous on J: 0 #guard failures, 2 other errors -> caught (proofs on)
L1 realForm_cross_struct: F − G_ℝ locally constant on all of J (not J \ Z): 0 #guard failures, 2 other errors -> caught (proofs on)
proofs-on summary: 11 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
```

New catches, classified:
- **Z1** by proof shape (`cross_reps_exist`'s nonvanishing of the root-sum representatives). Its meaning is argued:
  on `path_cross_quad`'s certificate the root-sum terms vanish at `0`, so a set without them misses `0`.
- **E2** by proof shape. The mutated statement is false (a discontinuous `S` with no continuous argument), argued.
- **L1** by proof shape. Its meaning: at a point of `Z` the real form takes a junk value (`Real.log 0 = 0`, an
  arbitrary `θ`), so local constancy across `Z` is false in general, argued.
- BASE's 9.8 GB peak is over half the harness's 16,384 MB cap (a warning; the kernel file's run).

### 13.4 Actuals and projection

| item | v1 | v2 |
|---|---|---|
| library | 1,108 | 1,340 (+232: G-2's lemmas 190, M-2 35, G-1/M-5 7) |
| tests | 690 (841 with §12.7) | 876 + 257 (kernel file) = 1,133 |
| total so far | 1,798 | 2,473 |

**Projection for A6c**: 2,473 + about 30 (the port) + 450–600 (statement check) ≈ **2,950–3,100**, 20–25% over §6's
1,500–2,500 (the review's additions: G-2 and G-4, about 450 lines). **A6c + A6d-1** ≈ **4,450–5,550**, under A6cd-S5
(about 6,400).

**Stopped here for the reviewer's re-check** (the lead's brief).

## 14. Sign-off of A6c (the lead, 2026-12-13), and the changes before the build

**The lead's brief (verbatim):**

```
A6c signed off. Definitions exclSet and ordZ signed off. Before/while
building: U-2: state exactness in Lean (local statement: shifting
arguments by 2πk on one side of a point of Z reaches every lattice
element; one shared lattice definition), and correct §13.1 and the
repeated-root-sums row. N-1: the unconditional corollary takes the maps
as hypotheses. N-2: add an even-order-zero test with a nonzero real
form. N-3: narrow import for the kernel file; state the read-off
definite integral or remove that docstring claim. Then build A6c and
gate it on its own; stop if A6c + A6d-1 projects past ~6,400.
```

**Recorded:** A6c signed off as draft v2 (§13). The definitions `exclSet` (D-Z) and `ordZ` (D-ord) are signed off.
The changes below are made in draft v3 before the port (§14.1); the build is A6c-b (§15).

### 14.1 Draft v3: the changes (before the port)

| item | change |
|---|---|
| **U-2** | **D-Λ** `jumpHom`/`jumpLattice` (new definitions, for the lead's sign-off with the build): `jumpHom c k = −2π·(c.roots.map fun rs => Σ_{α ∈ rootsC rs} k rs α·Im α).sum`, `jumpLattice c = (jumpHom c).range`. **One shared definition:** the ∀ forms now conclude `(F − G_ℝ)(t₂) − (F − G_ℝ)(t₁) ∈ jumpLattice c` (the same content as v2's explicit `∃ k`). **A6c-X `jump_exact`**: at a point `z` of `Z` in `J`, every `λ ∈ jumpLattice c` is reached by arguments `θ'` (continuous on `J \ Z` where `θ` is) equal to `θ` on the left of `z` and to `θ + 2π·k` on the right (on the connected component of `J \ Z` just right of `z`); the real form is unchanged on `(z − ε, z)` and moved by `λ` on `(z, z + ε)`. Helper `realForm_shift`. |
| U-2: §13.1 and the repeated-root-sums row | §13.1's U-2 row said the word "exact" was dropped and that a mutant coarsening the lattice or dropping multiplicities survives by meaning. **Corrected:** exactness is now stated (`jump_exact`), and with the shared definition a lattice without multiplicities would make `jump_exact` false. The new test `lattice_multiplicity` shows it: `2π ∈ jumpLattice` for the pair listed once, `2π ∉` and `4π ∈` for it listed twice. The failure-site row "repeated root sums are miscounted" now cites `jump_exact` and `lattice_multiplicity` (§15); v2 cited `path_cross_pair2`, which shows a realized `4π` jump but is equally consistent with a lattice without multiplicities. |
| U-2: test | `exact_removes_jump`: on `path_cross_pair`'s data, `jump_exact` with `λ = −2π` makes the real form `t²/2 − 2π` on both sides of `0`. |
| **N-1** | `realForm_cross_unconditional` takes the run's maps `φ`, `hφ`, `htop` as hypotheses (they exist: `run_maps_exist`); its conclusion no longer quantifies `∃ φ`. |
| **N-2** | `even_order_nonzero`: `U₁ = z²`, `U₂ = z²(z + i)` (both of order 2), `c = (i, −i)`, `f = −i/(z + i)`; the real form is `arg(t + i) = π/2 − arctan t`, nonzero, with both one-sided limits `π/2`. |
| **N-3** | The read-off definite integral is stated: **A6c-DIR `realForm_cross_integral`**, `∫_a^b realValAt · e = G_ℝ(θ')(b) − G_ℝ(θ')(a)` for `a, b ∈ J \ Z`, with A6c-R∃'s arguments; `cross_integral`'s docstring points to it. The kernel file imports `Risch.Analytic.Cross` only (§15). |

Compiled (draft + tests + kernel file, `-DautoImplicit=false`): exit 0, no error or warning, 38 `#print axioms`
lines all standard, `61.10 s 9130296 KB`. Lines: draft 1,489, tests 1,072, kernel 257 (2,818).

## 15. Build log (A6c-b, 2026-12-13; branch `adr66-a6c-build`, worktree `~/scratch/wt-a6c-build`)

**The lead's conditional trust-base sign-off (verbatim):**

```
jumpHom/jumpLattice signed off. Conditional trust-base sign-off for
A6c's gate: if, on the finished build, all tests pass, the statement
check (Test/Adr66Statements.lean, scripts/test_adr66_statements.py)
passes with its negative controls rejecting every perturbation, the
axiom/import/lemma-map checks pass, and the kernel file gets run_tests
rows reflecting its measured time and ~9 GB peak (sequential phase),
treat the statement check, script and test registrations as signed
off and gate adr66-a6c-build. If anything fails or needs a choice,
stop and report. Then A6d-1.
```

| step | commit | what |
|---|---|---|
| port | `70e5857f` | `Risch/Analytic/Cross.lean` (draft v3, §14.1), imported from `Risch.lean` |
| tests | `77177db0` | `Test/Adr66.lean` (`import Risch.Analytic.Cross`); `Test/Kernel/Adr66Quad.lean` (narrow import, N-3; helpers copied, since test files are not modules) |
| statement check | `242c5672` | `Test/Adr66Statements.lean` (20 theorems in the library's text, body pins of `ordZ`, `exclSet`, `jumpHom`, `jumpLattice`; generated from the library) and `scripts/test_adr66_statements.py` (15 perturbations, 2 honest, 32 path statements, 4 path controls) |
| registrations | `a92d98df` | `run_tests.py`: `Test/Kernel/Adr66Quad.lean` 300 s / 12,000 MB (sequential); `fullsuite.sh` and `ci.yml`'s statement step |
| lemma map | `c80a26d1` | rows RISCH-0066-1..5 |

**Checks on the finished build** (all from `~/scratch/wt-a6c-build`):
- `scripts/heavy_run.sh lake build`: `Build completed successfully (6115 jobs)`, `1224.88 s 5752644 KB`.
- `lake env lean Test/Adr66.lean`: exit 0, no error or warning, 36 axiom lines all standard, `13.41 s 4775000 KB`.
- `lake env lean Test/Kernel/Adr66Quad.lean`: exit 0, 2 axiom lines standard, `47.09 s 8946064 KB`.
- `lake env lean Test/Adr66Statements.lean`: first run **failed** in its own copies: `Type*` gave each copy a fresh
  universe variable, so `type_of% copy = type_of% repo` could not be `rfl` (4 copies: `cross_v_nonneg`,
  `cross_local`, `cross_real`, `cross_exists_shift`). Fixed in the check file: `universe u`, `Type u` in those copies,
  and the comparison at `.{u}`. No statement text changed. Re-run: exit 0, `2.61 s 3992224 KB`.
- `python3 scripts/test_adr66_statements.py`: `Adr66Statements negative control passed (2 positive, 15 negative
  controls; path-test statement check passed (32 statements and definitions), 4 negative controls)`, `44.04 s`.
- `python3 scripts/check_imports.py`: passed (2081 files). `python3 scripts/check_lemma_map.py --text-only`: passed;
  `--audit` on `scripts/check_axioms.sh`'s output: `lemma-map check passed (385 proved rows, … 0 warnings …)`.
- `scripts/check_axioms.sh`: `axiom audit passed (42714 declarations, 25 CompPoly bridge declarations)`.
- Self-tests after the `run_tests.py`/`ci.yml` changes: `test_run_tests.py`, `test_ci_local.sh`, `test_docs_only.sh`,
  `test_gate_merge.sh`, `test_preflight.sh`: all passed. `scripts/ci_local/preflight.sh`: passed.

**Gate:** `scripts/ci_local/gate_merge.sh adr66-a6c-build "…"`: `ci_local: passed in 0h45m14s`; merge `a0f72bea`
with record `ff2af6de` (`notes/ci-runs/a0f72bea51c0e9c0992a76536dc4638ea9f8dc96.md`) pushed to `main`.

**Actuals.** Library 1,489 lines; tests 1,072 + 257; statement check 386 lines and script 258. A6c in all
≈ 3,460, against §6's 1,500–2,500 (the review's additions G-2, G-4 and the lead's U-2, N-2). **Projection with
A6d-1** (§6: 1,500–2,450): about **4,960–5,910**, under A6cd-S5 (about 6,400), with little headroom: A6d-1 must
stay under about 2,940.

## 16. A6d-1 split (the lead, 2026-12-13)

**The projection** after A6c-b (§15): A6c ≈ 3,460 lines; A6d-1 re-estimated at 2,300–3,300 (the `tan` germ and
coherence 230–330, the real pullback 150–300, crossing and assembly 350–450, the floor-and-period formula 250–400,
the kernel path test and controls 600–900, statement check and script about 600), so A6c + A6d-1 ≈ 5,760–6,760 against
A6cd-S5 (about 6,400). Reported with three options (narrow, split, proceed).

**The lead's decision (verbatim):**

```
Option 2: split A6d-1. Stage A6d-1a: the tan(qx/2) germ and coherence,
the real pullback identity, crossing at the chart points and assembly
in x, stated as A6c's ∃ form and lattice in x; keep
(2/√3)·arctan(tan(x/2)/√3) as a path test. Statement check, review
and gate as for A6c; stop if A6c + A6d-1a projects past ~6,400. Stage
A6d-1b (the explicit floor-and-period formula, including the
substitution integral over one period) gets its own scoping and
sign-off after A6d-1a lands.
```

**Recorded:** A6d-1a is drafted next (§17), with A6cd-S5 applied to A6c + A6d-1a. A6d-1b (§4.3's floor-and-period
formula `F = H∘tan + P·⌊(qx + π)/(2π)⌋` with `P = ∫_{−π/q}^{π/q} e`) is scoped separately after A6d-1a lands.


## 17. Stage A6d-1a: the Lean draft (v1, 2026-12-13), for review and sign-off

Draft: `~/scratch/a6cd-scope/a6d/DraftA6d1a.lean` (namespace `Risch.Analytic.A6d`; imports
`Risch.Analytic.Cross` and `Risch.Analytic.TrigGerm2`). Kernel path test:
`~/scratch/a6cd-scope/a6d/TestTrigBody.lean` (namespace `Risch.Analytic.KernelA6dT`, compiled appended to the draft;
at the build, `Test/Kernel/Adr66Trig.lean`). Copies (draft, path test, mutation spec and outputs, compile output) are in `notes/research/analytic-model/adr66/a6d1a/`.
No new definition needs sign-off except `tauq` (D-τ) and `certRHS` (an abbreviation of the certificate identity's
right-hand side, as in A6c's statements); both are listed in §17.6.

### 17.1 What the draft states

**D-τ** `tauq q z = −i·(e^{iqz} − 1)/(e^{iqz} + 1)`, the function whose germ A5b's `tGerm D q` is:
- `tGerm_eq : tGerm D q = mk z₀ (tauq q) (tauq_mero q z₀)` for every domain `D` (A5b's `tOf`/`uOf` unfolded);
- `tauq_eq_tan`: `tauq q z = tan(qz/2)` where `cos(qz/2) ≠ 0`;
- `tauq_real`: at a real `x` with `cos(qx/2) ≠ 0`, `tauq q` is analytic, equal to `tan(qx/2)`, with derivative
  `(q/2)(1 + tan²(qx/2))`.

**The generic layer** (A6c's statements for any coherent family, not only the run's maps; `section Gen`):
- `realForm_hasDerivAt_gen` and `realForm_hasDerivAt_gen_on`: A6b's local step, with the certificate identity
  `hid : mk t Fc = (φ v)′ + Σ cᵢ·logDeriv(φ uᵢ) + Σ α·logDeriv(S_α)` at each point in place of the run's maps;
- `realForm_cross_gen` (∀ form) and `realForm_cross_exists_gen` (∃ form): A6c-S∀/S∃ for any family with
  `hcoh : ∀ a, CohF J (φ · a)`, any `Fc` analytic on `J`, and `hid` at every point of `J`;
- `exclSet_discrete_gen` and `cross_reps_exist_gen`: A6c-E1 and A6c-E for such a family (the excluded set is closed
  and discrete in `J`; representatives and continuous arguments on `J \ Z` exist);
- `coherent_of_gens_mero`: a family whose generators are read as germs of fixed meromorphic functions is coherent
  (every element is, by `Lvl.mem_of_gens`);
- `scaled_identity`: from A5b-TD's scaled embedding (`ι a′ = w·(ι a)′`, `w ≠ 0`, `ψ` differential,
  `ι (ψ f₀) = w·F`), the certificate identity holds for `F` with `φ = ι ∘ ψ` (the checker's `hc` read through
  `ι`; `w` cancels).

**The trig instance** (`section Trig`; `routeTrig3`'s `direct` `integral` answers):
- **A6d-F `trig_family_exists`.** For `toTrig e = some p`, the run `repOf p.et rc = .ok o`, `hc` and
  `hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc))))`, any `J ⊆ ℝ` and any
  `(L, D)` with A5b's `KHypsK e s L (D s)` at every `s ∈ J`: `cvalL L e` is analytic on `J`, and there is a family
  `φ s : Lvl o.n →+* M s` with `φ s x = mk s (tauq p.q)` and the certificate identity for `e`'s germ at every
  `s ∈ J`, **chart points (`cos(qs/2) = 0`) included**. Built from A5b's `trig_direct_germ` at each point (its
  existence half), `φ = ι ∘ ψ`, `scaled_identity` and `tGerm_eq`.
- `trig_coherent`: on `ℚ(x)` (`o.n = 0`) such a family is coherent (`coherent_of_gens_mero`, `Lvl.gens_zero`).
- **A6d-R∀ `trig_cross`.** For the answer on `ℚ(x)`, an open preconnected `J`, **any** family with `hx` (x read as
  `τ_q`) and `hid`, any `Z` closed and discrete in `J`, and representatives and continuous arguments on `J \ Z`:
  `Re (cvalL L e)` has an antiderivative `F` on all of `J`; `F − G_ℝ` is locally constant on `J \ Z`; its changes
  lie in `jumpLattice c` (A6c's D-Λ, the same definition).
- **A6d-R∃ `trig_cross_exists`.** Same hypotheses: some continuous arguments `θ'` on `J \ Z` make `G_ℝ` the
  restriction to `J \ Z` of one antiderivative on `J`.
- **A6d-U `trig_cross_unconditional`.** With A6d-F's data (maps as hypotheses, as A6c's N-1): the excluded set is
  closed and discrete in `J`, and representatives, continuous arguments and `F` exist with `F = G_ℝ` on
  `J \ exclSet J φ c`.
- **A6d-P `trig_pullback` (the real pullback identity).** At a real `x` with `KHypsK`, `cos(qx/2) ≠ 0` and ADR
  0026's conditions for `e_t` at `t = tan(qx/2)`:
  `cvalL L e x = e_t(t)·(q/2)·(1 + t²)` (real). Proof: `comp_all` (the elements read by the run's map at `t` as germs
  of `A` and by `ι ∘ ψ` at `x` as germs of `A ∘ τ_q` form a subfield, generated by `x ↦ id, τ_q`), the top value
  through it, `w = (τ_q′)⁻¹`, and evaluation at `x`. `q ≠ 0` is derived (`q = 0` makes `τ_q ≡ 0` and `w = 0`).

**What A6d-1a does not state** (A6d-1b, after A6d-1a lands; §16): the explicit floor-and-period formula
`F = H∘tan + P·⌊(qx + π)/(2π)⌋` and the substitution integral over one period. A6d-1a's assembly in `x` is A6c's
∃ form and lattice (the lead's brief).

### 17.2 Differences from §4.2's shapes

- §4.2 planned the crossing at chart points through A6c-K at each chart point. The draft does not cross chart points
  specially: A6d-F gives the family at chart points too (A5b's germ field holds `τ_q`'s pole; `Test/Adr48.lean`'s
  `exp(iπ) = −1` control), so chart points are ordinary points of `J` where the excluded set may or may not contain
  them; A6c's generic crossing handles every excluded point, chart or not.
- The assembly is in `x` (A6c's forms), as the lead's brief asks; §4.3's pullback assembly in `t` (with `H` and `P`)
  is A6d-1b.
- The instance needs `o.n = 0` (the run's tower `ℚ(x)`): A5b-TD's existence half pins `ψ` on `x` and on the top
  value only, so coherence of the other generators across points is not available. Every rational function of
  `sin x`, `cos x` has a rational `e_t`, so its `direct` answer is on `ℚ(x)`; integrands mixing trig with `exp`/`log`
  of `x` are out of A6d-1a's scope (recorded in §17.5).

### 17.3 The path test (`TestTrigBody.lean`, kernel run)

On `routeTrig3`'s run on `1/(2 + cos x)` (`ExprK`: `(2 + (e^{ix} + e^{−ix})·2⁻¹)⁻¹`) with producers that offer
nothing, `ctlT_ok` (`decide +kernel`) checks: `toTrig` gives `q = 1` and `e_t = 2/(t² + 3)` (`etCos`, the run's
spelling), and the run answers `direct` `integral` on `ℚ(x)` with `v = 0`, no logs and one root sum `R = z² + 1/3`,
`S = x + 3z` (the run's own certificate, not a control). Then:
- `eCos_hyps`: `KHypsK eCos x Lprin (cSDom x)` at **every** real `x` (the exps' arguments `±ix` are in A3's
  `cSDom x`; the conditions `2 + cos x ≠ 0`, `2 ≠ 0`), so `J = ℝ`, chart points `(2k + 1)π` included
  (`chart_point_covered`);
- `trig_form`: with representatives `tan(t/2) + 3α` (`α = ±i/√3`) and principal arguments, `G_ℝ = (2/√3)·arctan(tan(t/2)/√3) − π/√3`;
- `path_trig`: the pullback identity read off (`1/(2 + cos t) = e_t(tan(t/2))·(1/2)(1 + tan²(t/2))` off the chart
  points), hence `Gc′ = 1/(2 + cos)` off the chart points; A6d-R∀'s `F` (one antiderivative on `ℝ`), `F − G_ℝ`
  locally constant off the chart points with changes in `jumpLattice c`; A6d-R∃'s `θ'`;
- `path_trig_jump` (non-vacuity of the lattice clause): every antiderivative `F` of `1/(2 + cos)` has `F − G_ℝ`
  change by `2π/√3 ≠ 0` between `π/2` and `3π/2` (limits of `Gc` at `π±`), and `2π/√3 ∈ jumpLattice c` (`k = −1` on
  the slot `i/√3`);
- `path_trig_unconditional`: A6d-U on `ℝ`;
- `pullback_fails_at_chart` (control): at the chart point `π`, Lean's `tan(π/2) = 0` makes the pullback formula
  read `1 = 1/3`, so A6d-P's `cos(qx/2) ≠ 0` is needed.

### 17.4 Pre-sign-off checklist (CLAUDE.md)

1. **Rule 9c.** No certificate input is added. `e`, `p` (`hp`, computed by `toTrig`), the run (`rc`, `o`, `h`), `c`
   with `hc`, and `hr` are the run's; the producers `pr`, `pr2` are quantified (any producers; `hr` pins the answer).
   `J`, `L`, `D`, the family `φ`, `Z`, `V`, `U`, `S` and `θ` (in the ∀ forms) are quantified `∀`, coupled to the run
   by `hx` and `hid`; A6d-F gives one such family. `θ'` and `F` are `∃`, with A6c's stated freedom (§12.4 item 1).
2. **Degenerate settings** (machine-checked where marked ✓):
   - a chart point inside `J` ✓ (`chart_point_covered`, `path_trig` on `J = ℝ`);
   - A6d-P at a chart point ✓ (`pullback_fails_at_chart`: false without `cos(qx/2) ≠ 0`);
   - `q = 0`: excluded inside `trig_pullback`'s proof (`w ≠ 0` forces `q ≠ 0`); `tauq 0 ≡ 0`;
   - a nonzero jump across a chart point ✓ (`path_trig_jump`), so the lattice clause is not met by a zero lattice;
   - `o.n ≠ 0`: out of scope (`ho`); mutant C1 (below);
   - characteristic `p` and the zero derivation do not arise (germs over `ℂ`, `d/dz`).
3. **Honest-input controls.** `path_trig` on the run's own answer and certificate: every hypothesis is met on
   `J = ℝ`.
4. **No unstated signatures.** Every lemma the trig theorems use is stated in §17.1 or is A6c's or A5b's.
5. **Path coverage.** On `routeTrig3`'s `direct` `integral` answers on `ℚ(x)`: A6d-F gives the family on any `J` where
   `KHypsK` holds; A6c's generic layer (`*_gen`) crosses every excluded point and assembles on `J`. End-to-end:
   `path_trig` on `1/(2 + cos x)`, through every stage. Answers through the other trig routes (`g0`, `hyp`, …) and
   on towers with `o.n > 0` are not covered (§17.5).
6. **Stand-ins.** None: the run is kernel-checked (`ctlT_ok`), the certificate is the run's.
7. **Failure-site table** (§17.4.1), with the script's output.
8. **Mutation table** (§17.4.2), from the shared harness.
9. **Corpus reach.** A6d-1a changes no run and no answer; no reach claim.
10. **Non-vacuity.** `path_trig` and `path_trig_unconditional` meet every hypothesis on `ℝ`; a failure-site row "no
    realization exists" cites them.
11. **Routing conservativity.** No routing change.
12. **Negative controls are non-vacuous.** `pullback_fails_at_chart` uses the path test's own `e_t` at a point that
    meets every other hypothesis (`chart_point_covered`); the mutated statements are refuted on the path test's
    instance where marked "by meaning".
13. **`ImplSound`/`ImplDecides`.** Not applicable.
14. **Statement check in `ci.yml`.** At the build: the A6d-1a statements are added to `Test/Adr66Statements.lean`
    and `scripts/test_adr66_statements.py` (already in `fullsuite.sh` and `ci.yml`'s statement step).

#### 17.4.1 Failure-site table

| failure site | excluded by |
|---|---|
| the family's `x` is not read as `tan(qx/2)` | `tGerm_eq`, `tauq_eq_tan`, `trig_family_exists` |
| the family does not satisfy the certificate identity with `e`'s germ | `scaled_identity`, `trig_family_exists` |
| the family is not coherent across points | `coherent_of_gens_mero`, `trig_coherent` |
| the family is missing at chart points | `trig_family_exists`, `chart_point_covered` |
| excluded points (chart points or others) accumulate in `J` | `exclSet_discrete_gen` |
| no representatives or continuous arguments exist on `J \ Z` | `cross_reps_exist_gen`, `trig_cross_unconditional` |
| no antiderivative exists through the chart points | `trig_cross`, `realForm_cross_gen`, `path_trig` |
| `F − G_ℝ` changes away from `Z` | `trig_cross`, `realForm_hasDerivAt_gen_on` |
| the jumps are not in the lattice | `trig_cross`, `realForm_cross_gen`, `jump_mem` |
| the lattice clause is vacuous (no jump occurs) | `path_trig_jump`, `jump_trig` |
| arguments chosen per component make `G_ℝ` jump, and no re-choice removes it | `trig_cross_exists`, `realForm_cross_exists_gen` |
| the pullback identity at `x` is not `e_t`'s at `t = tan(qx/2)` | `trig_pullback`, `comp_all`, `tauq_real` |
| the pullback identity is used at a chart point (control) | `pullback_fails_at_chart`, `trig_pullback` |
| `q = 0` | `trig_pullback` |
| the certificate is not the run's answer | `trig_family_exists`, `trig_cross`, `ctlT_ok` |
| no realization exists (item 10) | `path_trig`, `path_trig_unconditional`, `eCos_hyps` |

`python3 scripts/check_failure_sites.py notes/decisions/0066-analytic-continuity.md --section "17.4.1 Failure-site table" --draft ~/scratch/a6cd-scope/a6d/Combined.lean`
(from `~/scratch/wt-a6cd-scope`; `Combined.lean` = draft + path test), exit 0:

```
failure-site check passed (16 rows, draft /home/claude/scratch/a6cd-scope/a6d/Combined.lean)
```

#### 17.4.2 Compile, axioms, mutation

From `~/scratch/wt-a6c-build` (the merged A6c build, `Risch.Analytic.Cross` built), `-DautoImplicit=false`:
draft + path test (`Combined.lean`): exit 0, no error or warning, 9 `#print axioms` lines all
`[propext, Classical.choice, Quot.sound]`, `34.59 s 9313956 KB` (`compile-v1.out`). `ctlT_ok` alone (narrow import
`Risch.Analytic.TrigGerm2`): `26.56 s 9068304 KB`. The path test needs the sequential phase at the build, as A6c's
kernel file (`run_tests.py` rows from its measured time and peak).

**Mutation table.** Spec `~/scratch/a6cd-scope/a6d/mutants-a6d1a.json`: the draft, the path test, 16
`prop_mutants`, no `#guard` mutants (every test is a theorem). Command (from `~/scratch/a6cd-scope/a6d`):
`nice -n 19 python3 ~/scratch/wt-a6c-build/scripts/mutate_common.py mutants-a6d1a.json --root ~/scratch/wt-a6c-build --strict-listings`
(the harness at the A6c build's tip, merged as `a0f72bea`). Output (`mut-v2.out`, on the final files; `mut-v1.out`,
before the `tauq_zero` test and the unused-binder fixes, had the same 16 catches):

```
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (34.6 s, peak 9924 MB)
WARNING: BASE's peak 9924 MB is over half the 16384 MB memory cap
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
BASE (proofs on): 0 #guard failures, 0 other errors (34.7 s, peak 9928 MB)
WARNING: BASE (proofs on)'s peak 9928 MB is over half the 16384 MB memory cap
T1 tGerm_eq read at tau_(2q): 0 #guard failures, 5 other errors -> caught (proofs on)
F1 trig_family_exists: x read as tau_(2q): 0 #guard failures, 8 other errors -> caught (proofs on)
F2 trig_family_exists without KHypsK on J: 0 #guard failures, 3 other errors -> caught (proofs on)
C1 trig_coherent without o.n = 0: 0 #guard failures, 4 other errors -> caught (proofs on)
R1 trig_cross: F − G_ℝ locally constant on all of J: 0 #guard failures, 2 other errors -> caught (proofs on)
R2 trig_cross: changes in the zero lattice (no jumps): 0 #guard failures, 2 other errors -> caught (proofs on)
E1 trig_cross_exists with the given θ (no re-choice): 0 #guard failures, 3 other errors -> caught (proofs on)
U1 trig_cross_unconditional: F = G_ℝ on all of J: 0 #guard failures, 1 other errors -> caught (proofs on)
P1 trig_pullback without cos(qx/2) ≠ 0: 0 #guard failures, 2 other errors -> caught (proofs on)
P2 trig_pullback without the factor q/2: 0 #guard failures, 2 other errors -> caught (proofs on)
P3 trig_pullback with e_t read at tan(qx): 0 #guard failures, 2 other errors -> caught (proofs on)
D1 tauq_real with derivative q·(1 + tan²): 0 #guard failures, 3 other errors -> caught (proofs on)
X1 exclSet_discrete_gen without coherence: 0 #guard failures, 4 other errors -> caught (proofs on)
X2 cross_reps_exist_gen: S nonzero on all of J: 0 #guard failures, 2 other errors -> caught (proofs on)
K1 comp_all without g analytic: 0 #guard failures, 2 other errors -> caught (proofs on)
S1 scaled_identity without w ≠ 0: 0 #guard failures, 2 other errors -> caught (proofs on)
proofs-on summary: 16 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
625.81 s 9352924 KB
exit 0
```

Each catch, by meaning or by proof shape (the proofs-on caveat: a compile failure is weaker evidence than a `#guard`):
- **T1, F1** by meaning: `tauq (2q)` differs from `tan(qz/2)` (`tauq_eq_tan`); the path test's `trig_form` would read
  `tan(t)` against `G_ℝ`.
- **F2** by proof shape (A5b's `trig_direct_germ` needs `KHypsK`); its meaning is argued: without the hypotheses
  `e` need not be defined at `s`.
- **C1** by proof shape; its meaning: on towers with `o.n > 0` the other generators are not pinned (§17.2), argued.
- **R1** by proof shape; at a point of `Z` the real form takes a junk value (as A6c's L1), argued.
- **R2** by meaning: `path_trig_jump` (the jump `2π/√3 ≠ 0` is realized, so the zero lattice is false).
- **E1** by meaning: with the principal arguments `G_ℝ` jumps by `−2π/√3` at `π` (`path_trig_jump`), so no single
  antiderivative equals it on `ℝ \ Zc`.
- **U1** by proof shape; its meaning as R1.
- **P1** by meaning: `pullback_fails_at_chart`. **P2, P3, D1**: the mutated statements are false on the path
  test's data, argued by computation and not machine-checked: P2 at `x = 0` reads `1/3 = e_t(0)·1 = 2/3`; P3 at
  `x = π/2` reads `1/2 = e_t(tan(π/2))·(1/2)(1 + 1) = 2/3` (Lean's `tan(π/2) = 0`); D1 says `τ_1′(0) = 1`, while
  `τ_1′(0) = 1/2`.
- **X1, X2, K1, S1** by proof shape; each mutated statement is false in general (an incoherent family; `S` vanishing
  on `Z`; `g` discontinuous; `w = 0` collapses the scaled derivation), argued.
- BASE's 9.9 GB peak is over half the harness's 16,384 MB cap (a warning; the kernel run).

### 17.5 Scope recorded

- Covered: `routeTrig3`'s `direct` `integral` answers on `ℚ(x)` (every rational function of `sin x`, `cos x` on its
  `direct` route), on any open interval `J` where `KHypsK` holds at every point, chart points included.
- Not covered: the other trig routes (`g0`, `hyp`, `hypB`, … through A5b's other reads), towers with `o.n > 0`, and
  A6d-1b's explicit floor-and-period formula. A6d-2 stays after A6e (§4.4).

### 17.6 Definitions, actuals, decisions for the lead

**Definitions for sign-off:** **D-τ** `tauq` (above; `tGerm_eq` ties it to A5b's signed-off `tGerm`), and
`certRHS` (abbreviation: the certificate identity's right-hand side at a map, the same expression as A6c-K's `hid`).
The test-only `Zc`, `Sf`, `θf`, `Gc` are not library definitions.

| item | estimate (§16, A6d-1a share) | draft v1 |
|---|---|---|
| library (germ, generic layer, family, instance, pullback) | 730–1,080 | 973 |
| kernel path test and controls | 500–800 | 626 |
| statement check and script (at the build) | about 500 | not yet |

**Projection:** A6d-1a ≈ 973 + 626 + about 30 (the port) + 450–600 (statement check) ≈ **2,080–2,230**;
**A6c + A6d-1a** ≈ 3,460 + 2,080–2,230 ≈ **5,540–5,690**, under A6cd-S5 (about 6,400).

**Decisions for the lead:**
1. Sign off D-τ (`tauq`) and `certRHS`.
2. The `o.n = 0` restriction (§17.2): accept for A6d-1a, or ask for the general tower (needs a coherent choice of
   A5b's realization across points, not in A5b's statements; not estimated).
3. Module layout: the library as `Risch/Analytic/TrigCross.lean` (after `TrigGerm2` and `Cross` in `Risch.lean`), the
   path test as `Test/Kernel/Adr66Trig.lean` (sequential phase), statements added to `Test/Adr66Statements.lean`.
4. The review brief (as for A6c: an independent review of §17's statements before the build).

**Stopped here for the lead's review brief.**

### 17.7 The lead's decisions on §17.6 (2026-12-13)

**Verbatim:**

```
§17.6: (2) the ℚ(x) tower restriction accepted; record trig mixed with
exp/log as a known limitation with its reason. (3) Module layout as
proposed. (1) tauq and certRHS to be signed off with the review's
verdict. (4) An independent review is running; wait for it before the
build.
```

**Recorded:**
- **(2) Known limitation: trig mixed with `exp`/`log` of `x`.** A6d-1a covers `routeTrig3`'s `direct` `integral`
  answers on `ℚ(x)` (`o.n = 0`) only. **Reason:** A5b-TD's existence half (`TrigDirectReads`, from
  `trig_direct_germ`) gives at each point a realization `ψ` pinned on `x` (read as `τ_q`) and on the top value,
  and on nothing else. On a tower with `o.n > 0`, the other generators (exponentials and logarithms of `x`
  alongside the trig part) are read through realizations chosen independently at each point, so nothing makes
  them coherent across points (`CohF`), and A6c's crossing and assembly need coherence of every element. Lifting
  the limitation needs a coherent choice of A5b's realization across points, which A5b's statements do not give
  (not estimated). Every rational function of `sin x` and `cos x` has a rational `e_t`, so its `direct` answer is
  on `ℚ(x)` and is covered.
- **(3)** Module layout as proposed: `Risch/Analytic/TrigCross.lean` (after `TrigGerm2` and `Cross` in
  `Risch.lean`), `Test/Kernel/Adr66Trig.lean` (sequential phase), the statements added to
  `Test/Adr66Statements.lean`.
- **(1)** `tauq` (D-τ) and `certRHS` are signed off together with the review's verdict, not yet.
- **(4)** The build waits for the independent review.

## 18. Sign-off of A6d-1a (the lead, 2026-12-13), draft v2 and the build (A6d-1a-b)

**The lead's brief (verbatim):**

```
A6d-1a signed off, conditional on the review's fixes (adr66-a6d1a-review,
074832da; merge the note): tauq and certRHS signed off.
- M-1: list U1, X2, K1, S1 as true statements (not catches) or replace
  them with false mutants; add Lean refutations of P2, P3, D1, R1 on
  the path test's data; re-run the mutation spec at the build with the
  statement check among the tests.
- M-2: add the composed corollary from KHypsK on J to one continuous
  antiderivative, and a path test exporting F = G_ℝ off the excluded
  set for 1/(2 + cos x).
- Lows and Nits as the note suggests; in particular derive hcond from
  KHypsK or record why not, and cite TRIG26 for the ℚ(x) claim.
Then build, statement check, and gate as for A6c; stop if
A6c + A6d-1a projects past ~6,400.
```

**Recorded:** A6d-1a signed off as draft v1 with the fixes below (v2). D-τ `tauq` and `certRHS` are signed off. The
review note `notes/reviews/2026-12-adr66-a6d1a-review.md` is merged into `a6cd-scope` (`13455e01`), with its
resolutions appended.

### 18.1 Resolutions (draft v2)

| finding | resolution |
|---|---|
| **M-1** true mutants | U1, X2, K1 and S1 are **true statements** (the review's `U1_true`, `X2_true`, `K1_true`, `S1_true`): they are dropped from the spec and listed here as true, not as catches. §17.4.2's arguments for them were wrong. U1 and X2 show that "on `J \ exclSet`" in those ∃ conclusions is cosmetic (the existential may redefine `V`, `S` on the excluded set); K1 and S1 show redundant hypotheses (N-1). |
| **M-1** refutations | Machine-checked on the path test's data (`Test/Kernel/Adr66Trig.lean`), each at a point where every hypothesis of the unmutated statement holds: `P2_false` (`x = 0`: `1/3 ≠ 2/3`), `P3_false` (`x = π/2`: `1/2 ≠ 2/3`), `D1_false` (`τ_1′(0) = 1/2 ≠ 1`), `R1_false` (for every antiderivative `F`, `F − G_ℝ` is not locally constant at `π`; from `const_on` on both sides and `jump_trig`). With `pullback_fails_at_chart` (P1) and `path_trig_jump` (R2, E1), every remaining statement mutant but T1, F1 and C1 has a refutation in Lean. |
| **M-1** re-run | At the build, on `Risch/Analytic/TrigCross.lean` with `Test/Kernel/Adr66Trig.lean` and `Test/Adr66Statements.lean` as tests, plus the review's six definition mutants (L-5): §18.3. |
| **M-2** | **A6d-C `trig_cross_of_hyps`**: the run's data with `hr`, `o.n = 0`, `J` open preconnected, `L`, `D` and `hk : ∀ s ∈ J, KHypsK e s L (D s)`, and nothing else ⊢ `cvalL L e` analytic on `J`, a family with `hx` and `hid`, the excluded set closed and discrete, representatives and arguments, and `F` with `F′ = Re e` on `J` and `F = G_ℝ` on `J \ exclSet`. Composed from A6d-F (which uses `hr`) and A6d-U. `path_trig_unconditional` now exports, from `KHypsK` at every real point alone, the excluded set's discreteness and `F = G_ℝ` off it, with `F′ = 1/(2 + cos)` on `ℝ`. |
| **L-1** | The docstrings of `trig_cross`, `trig_cross_exists` and `trig_cross_unconditional` say the run's data are unused there, and name A6d-F and A6d-C as the tie to the run. The failure-site row "the certificate is not the run's answer" cites `trig_family_exists`, `trig_cross_of_hyps` and `ctlT_ok` (§18.2). |
| **L-2** `hcond` | **Not derived; recorded why.** `hcond` is ADR 0026's syntactic conditions of `toTrig`'s output `p.et` at `t = tan(qx/2)`. A5b states nothing relating `p.et.conditions` to `e`'s conditions or to `KHypsK` at `x`: `toTrig`'s substitution and its own rewriting of `e_t` are not covered by a provenance lemma. Deriving `hk ∧ hcos → hcond` would need such a lemma about `toTrig` (not estimated), so `hcond` stays a hypothesis in its own right of A6d-P (and A6d-P′). On the path test it is discharged directly (`etCos_cond`). |
| **L-3** | The `ℚ(x)` coverage claim is now **evidence, not a theorem**: `corpus/TRIG26_RESULTS.md` (`c907b053`) records `direct ran: risch integral (n = 0)` for 26 of its 26 entries (checked by `grep -c`, 2026-12-13). §17.5's and §17.7's sentence "every rational function of `sin x`, `cos x` … is on `ℚ(x)`" should be read as expected, with that evidence; no statement depends on it (`ho` is a hypothesis). |
| **L-4** | **A6d-P′ `trig_real`**: under A6d-P's hypotheses, `(cvalL L e x).im = 0`. §4.2 item 3's "real for free" is stated off the chart points, with `hcond`; at the chart points it is not stated. |
| **L-5** | The review's six definition mutants (DT1–DT3 for `tauq`, DC1–DC3 for `certRHS`) are added to the build spec (§18.3). The statement check also pins both bodies, with a perturbation of each among its negative controls. |
| **N-1** | `comp_all`'s `hg`, `hgz` and `scaled_identity`'s `hw` are kept (their use sites supply them); the docstrings say they are not needed and cite the review's `K1_true`, `S1_true`. |
| **N-2** | Not done (optional): `Zc ⊆ exclSet` (that the crossing is forced at the chart points) is not shown. `path_trig_jump` shows the nonzero jump that a forced crossing would have to absorb. |

Draft v2 compiled (draft + path test, from `~/scratch/wt-a6c-build`, `-DautoImplicit=false`): exit 0, no error or
warning, 15 `#print axioms` lines all standard, `37.44 s 9348648 KB` (`compile-v2.out`). Lines: library 1,034, path
test 712.

### 18.2 Failure-site table (v2)

| failure site | excluded by |
|---|---|
| the family's `x` is not read as `tan(qx/2)` | `tGerm_eq`, `tauq_eq_tan`, `trig_family_exists` |
| the family does not satisfy the certificate identity with `e`'s germ | `scaled_identity`, `trig_family_exists` |
| the family is not coherent across points | `coherent_of_gens_mero`, `trig_coherent` |
| the family is missing at chart points | `trig_family_exists`, `chart_point_covered` |
| excluded points (chart points or others) accumulate in `J` | `exclSet_discrete_gen` |
| no representatives or continuous arguments exist on `J \ Z` | `cross_reps_exist_gen`, `trig_cross_unconditional` |
| no antiderivative exists through the chart points | `trig_cross`, `realForm_cross_gen`, `path_trig` |
| `F − G_ℝ` changes away from `Z` | `trig_cross`, `realForm_hasDerivAt_gen_on`, `R1_false` |
| the jumps are not in the lattice | `trig_cross`, `realForm_cross_gen`, `jump_mem` |
| the lattice clause is vacuous (no jump occurs) | `path_trig_jump`, `jump_trig` |
| arguments chosen per component make `G_ℝ` jump, and no re-choice removes it | `trig_cross_exists`, `realForm_cross_exists_gen` |
| the pullback identity at `x` is not `e_t`'s at `t = tan(qx/2)` | `trig_pullback`, `comp_all`, `tauq_real`, `P2_false`, `P3_false`, `D1_false` |
| the pullback identity is used at a chart point (control) | `pullback_fails_at_chart`, `trig_pullback` |
| `q = 0` | `trig_pullback`, `tauq_zero` |
| the hypotheses are not met from `KHypsK` alone | `trig_cross_of_hyps`, `path_trig_unconditional` |
| the certificate is not the run's answer | `trig_family_exists`, `trig_cross_of_hyps`, `ctlT_ok` |
| no realization exists (item 10) | `path_trig`, `path_trig_unconditional`, `eCos_hyps` |

### 18.3 The build (A6d-1a-b; branch `adr66-a6d1a-build`, worktree `~/scratch/wt-a6d1a-build`, from `origin/main` `0294063a`)

Commits: `7b1b4f8e` (`Risch/Analytic/TrigCross.lean`, imported after `TrigGerm2` in `Risch.lean`), `a1517ad6`
(`Test/Kernel/Adr66Trig.lean`), the statement check and its script rows, the `run_tests.py` registration, the lemma-map
rows RISCH-0066-6..9.

| check | result |
|---|---|
| `lake build` | exit 0, 6,116 jobs |
| `Test/Kernel/Adr66Trig.lean` | exit 0, no error or warning, 10 axiom lines standard, `37.34 s 9175728 KB` |
| `Test/Adr66Statements.lean` | exit 0, `4.90 s 4176560 KB` |
| `scripts/test_adr66_statements.py` | passed: 2 positive, 29 negative controls (14 new), 55 path statements (23 new), 4 path controls; `134.34 s` |
| `run_tests.py` rows | `TIMED` 300 s, `RSS_MB` 12000 (measured 37.3 s, 9.2 GB; sequential phase); `scripts/test_run_tests.py` passed |
| `check_imports.py`, `check_lemma_map.py` (text-only and audit), `check_axioms.sh` | passed (42,742 declarations) |
| `scripts/ci_local/preflight.sh` | passed |

**Trust base (reported):** `scripts/test_adr66_statements.py` gains rows in its established pattern only (14
perturbations, 23 path statements); its logic is unchanged. `scripts/run_tests.py` gains two table rows.

**Mutation at the build (review M-1, harness rule 10).** Spec `mutants-a6d1a-build.json` (copy in
`notes/research/analytic-model/adr66/a6d1a/`): draft `Risch/Analytic/TrigCross.lean`, tests
`Test/Kernel/Adr66Trig.lean` and `Test/Adr66Statements.lean`; 18 `prop_mutants`: the review's six definition mutants
and the twelve false statement mutants (U1, X2, K1, S1 dropped as true; P1's pattern extended to stay unique beside
`trig_real`). Command (from `~/scratch/a6cd-scope/a6d/build`):
`nice -n 19 python3 ~/scratch/wt-a6d1a-build/scripts/mutate_common.py mutants-a6d1a-build.json --root ~/scratch/wt-a6d1a-build --strict-listings`.
Output (`mut-build.out`), exit 0:

```
proofs sorried (rule 12): 24; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (38.3 s, peak 9861 MB)
WARNING: BASE's peak 9861 MB is over half the 16384 MB memory cap
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
BASE (proofs on): 0 #guard failures, 0 other errors (38.4 s, peak 9897 MB)
WARNING: BASE (proofs on)'s peak 9897 MB is over half the 16384 MB memory cap
DT1 tauq sign flipped (-tan): 0 #guard failures, 3 other errors -> caught (proofs on)
DT2 tauq at e^{2iqz} (tan(qz)): 0 #guard failures, 34 other errors -> caught (proofs on)
DT3 tauq denominator e^{iqz} - 1: 0 #guard failures, 6 other errors -> caught (proofs on)
DC1 certRHS without the root sums: 0 #guard failures, 5 other errors -> caught (proofs on)
DC2 certRHS with the logs subtracted: 0 #guard failures, 5 other errors -> caught (proofs on)
DC3 certRHS with v underived: 0 #guard failures, 5 other errors -> caught (proofs on)
T1 tGerm_eq read at tau_(2q): 0 #guard failures, 7 other errors -> caught (proofs on)
F1 trig_family_exists: x read as tau_(2q): 0 #guard failures, 11 other errors -> caught (proofs on)
F2 trig_family_exists without KHypsK on J: 0 #guard failures, 5 other errors -> caught (proofs on)
C1 trig_coherent without o.n = 0: 0 #guard failures, 6 other errors -> caught (proofs on)
R1 trig_cross: F − G_ℝ locally constant on all of J: 0 #guard failures, 4 other errors -> caught (proofs on)
R2 trig_cross: changes in the zero lattice (no jumps): 0 #guard failures, 4 other errors -> caught (proofs on)
E1 trig_cross_exists with the given θ (no re-choice): 0 #guard failures, 5 other errors -> caught (proofs on)
P1 trig_pullback without cos(qx/2) ≠ 0: 0 #guard failures, 6 other errors -> caught (proofs on)
P2 trig_pullback without the factor q/2: 0 #guard failures, 4 other errors -> caught (proofs on)
P3 trig_pullback with e_t read at tan(qx): 0 #guard failures, 4 other errors -> caught (proofs on)
D1 tauq_real with derivative q·(1 + tan²): 0 #guard failures, 6 other errors -> caught (proofs on)
X1 exclSet_discrete_gen without coherence: 0 #guard failures, 6 other errors -> caught (proofs on)
proofs-on summary: 18 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
785.43 s 9330324 KB
exit 0
```

Each statement mutant is now also a perturbation of the statement check's copy (which compiles only against the
unmutated library), and P1, P2, P3, D1, R1, R2, E1 have refutations in Lean on the path test. T1, F1, C1, F2 and X1
remain catches by proof shape (T1 and F1 are false by `tauq_eq_tan`, argued; C1, F2, X1 argued as in §17.4.2).

**Actuals:** A6d-1a = 2,221 lines (library 1,036, kernel path test 719, statement check +351, script +108, rows 7).
**A6c + A6d-1a ≈ 3,460 + 2,221 = 5,681**, under A6cd-S5 (about 6,400).

**Gate:** passed. `scripts/ci_local/gate_merge.sh adr66-a6d1a-build` merged `1b69c3db` and pushed it with its
record `2947cf7a` (`notes/ci-runs/1b69c3dbf50d4cee0c5c9324aec1a924605b05a1.md`): `ci_local: passed in 0h44m26s`, busy
no (max 1.2 of 32 cores outside the container), container peak 30.6 GB.

## 19. The continuity track paused (the lead, 2026-12-13)

**The lead's brief (verbatim, first part):**

```
After A6d-1a is gated: pause the continuity track (record Rioboo,
Jeffrey–Rich rectification and certified rewrites as possible future
stages in ADR 0066).
```

**Recorded:** after A6d-1a's merge (`1b69c3db`) the continuity track is paused. State at the pause: A6c and A6d-1a
merged; A6c + A6d-1a ≈ 5,681 lines against A6cd-S5 (about 6,400). A6d-1b (the floor-and-period formula, §16) and
A6d-2 (after A6e, §4.4) are not started.

**Possible future stages** (none scoped; each needs the lead's decision and its own scoping):

| stage | what | notes |
|---|---|---|
| A6d-1b | the explicit floor-and-period formula `F = H∘tan + P·⌊(qx + π)/(2π)⌋`, with the substitution integral over one period | §16; own scoping after A6d-1a (done) |
| A6r: Rioboo | Bronstein §2.8's real-form rewriting of log parts (`log(A + iB) − log(A − iB)` to arctangents of polynomials, with no new jumps on `ℝ`), as a **witness** checked against A6c's real form, not as a new meaning | §5 (pages checked there); decision 4 deferred it |
| Jeffrey–Rich rectification | removing the spurious discontinuities of trigonometric antiderivatives by adding step functions of the chart variable (D. J. Jeffrey, A. D. Rich, on trigonometric integrals avoiding spurious discontinuities; **unverified**: not in `sources/`, not read) | A6d-1b's formula is a special case; a general rectification would state A6c's ∃ form constructively |
| certified rewrites | rewriting an answer into an equivalent form (continuous on a stated interval, or simpler) with a certificate the checker re-reads, so that the rewritten form inherits the answer's meaning | not designed; would sit after A6r, sharing its witness pattern |
| A6d-2 | the trig route's other answers (after A6e) | §4.4 |
| mixed trig with `exp`/`log` | towers with `o.n > 0` on the trig route (§17.7's known limitation) | needs a coherent choice of A5b's realization across points |

# A7 scope: the pointwise analytic meaning of the algebraic routes' `integral` answers (G0, Hyp, HypB, HypK)

- **Session:** A7 scoping. Scratch only. No repo files were changed and nothing was merged.
- **Read at:** `origin/main` `f7941712`, in a detached read-only worktree `~/scratch/wt-a7-scope`.
- **Date:** 2026-11-19.
- **Read:**
  - ADRs 0037, 0040, 0041 (Part III and its review's H-1) and 0042 (A5a, draft v2 and `notes/research/analytic-model/adr42/DraftA5a.lean`);
  - `Risch/Analytic/{Branch,TrigTransfer,Germ}.lean`, `Risch/Trig/Model.lean`;
  - `Risch/Route/{Run,Run2,Run3,Norm,XY,Bridge,BridgeHypK,Sound}.lean`;
  - `Risch/G0/Defs.lean`, `Risch/Hyp/{Defs,LogCert}.lean`, `Risch/HypK/LogCert.lean`, `Risch/G0F/Total.lean`.
  - A sub-agent (Explore, read-only) mapped Hyp, HypB and HypK. I spot-checked its main claims against the source (`HypResult.Holds`, `HypBResult.Holds`, `HypKResult.Holds`, `HypRealization`, `HypLogCertK`, `logValK`, W4/W4″/W5, `hypK_bridge`'s σ).
- **Nothing here is Lean-checked.** It is a scope: statement shapes are prose and pseudo-Lean.

## 0. Summary

1. **Which entry points.** The trig corpus's 83 guarded `integral` answers are tagged as follows (ADR 0041 review, command 7):
   - `base base g0 integral`, 5: the G0 route of `routeExpr`, reached through `routeExpr2`/`routeExpr3`'s `.base`;
   - `norm hyp integral`, 30;
   - `norm hypB integralLog`, 11;
   - `norm hypK integralLogK`, 37.

   The last three are `routeExpr3`'s **normalized** routes. A7's first four statements are therefore `routeExpr`'s `.g0` and `routeExpr3`'s `.hyp`/`.hypB`/`.hypK`. `routeExpr2`'s unnormalized Hyp-family routes reuse the same lemmas with `g = 1`.
2. **Two corrections to the plan in ADR 0042 (roadmap, "A7") and ADR 0041 (Part III).**
   - **(C1) A5a's branch layer applies unchanged only to G0.** G0's answer is v1's `TowerIntegralCert` on the transformed tower, which is the type `antiGerm`/`LogBranches`/`RootBranches` take. Its log and root-sum terms are A5a's own.
     - The Hyp family's certificates are not `TowerIntegralCert`s.
     - Their log terms are **conjugate pairs** `c·(log(a + b·y) − log(a − b·y))`, with no root sums.
     - HypK's `c`, `a`, `b` lie in `ℚ(√d)` and `ℚ(√d)(x)`.
     - So the Hyp family needs its own small branch layer: one branch per conjugate, `branch_exists_iff` reused.
   - **(C2) The Hyp family's `integral` does not certify an antiderivative of the whole integrand.** Every Hyp-family `Holds` reads `srcVal = ev A + (antiderivative of the odd part)′`.
     - The even part `A ∈ ℚ(x)` stays an integrand. Its elementary integral exists only through H4 (`hasElementaryIntegral_odd_iff`, non-constructive).
     - Locally every analytic germ has an antiderivative germ. The content of a pointwise meaning is that the certificate's **explicit** expression is one, so `∫A` must be made explicit or left out on purpose (decision A7-D1).
     - **Corpus fact:** the stored `A` is `0` in all 78 Hyp-family `integral` entries (counted below, with a negative control). The gap is real in the statement but empty on the corpus.
3. **What is new is smaller than ADR 0042 expected.** ADR 0042 named "the curve branch and its excluded points (branch points, poles)". The curve branch is not new data:
   - `toXY`'s radical node `exp(c·log a)` makes the integrand layer choose `L(a)`, a local log of the radicand.
   - K1 (`toXY_sound`) fixes `y = E((1/n)·Lg a)`. So `y(z) = exp(L(a)(z)/n)` is the branch.
   - Branch points and poles of `a` already have no local logarithm, so `kbridge`'s hypotheses fail there. **They are already in A5a's integrand-layer excluded set.**
   - G0's coordinate `t = coord(x, y)` adds no excluded point: `R.ρ` lands in meromorphic germs.
   - The genuinely new parts are:
     - the realization in the germ field (one shared lemma);
     - the Hyp-family branch layer;
     - `∫A` (decision A7-D1);
     - normalization;
     - HypK's two embeddings of `ℚ(√d)`;
     - the path tests (the main risk, §6).
4. **Estimate** for G0, Hyp, HypB and HypK: first guess **450–750** (comp.), **calibrated 900–1,500**.
   - ADR 0041/0042's 800–1,600 calibrated was for **all** of A7 (G0/Sub, Hyp/HypB/HypK, G0X, G0F).
   - On this scope the first four alone fill most of that range. G0X, G0F, Sub, G0K and Sq add **400–800 calibrated** more (not scoped in detail).
   - Kernel path tests are priced separately, with a stop trigger (§6).

## 1. Common machinery (all four families)

**The target.** Germs `M z₀` at any `z₀ ∈ ℂ`, as in A5a. The integrand layer is A5a's unchanged:
- a branch choice `L` with a domain `D` meeting `kbridge`'s four hypotheses on `toK e`;
- `e` defined in `D.toExpLog`, value `mk z₀ (cvalL L (toK e))`.

**From the route's formal meaning to germs (reused, no new idea).**
- `Risch/Trig/Model.lean`'s `valField_model` already supplies ADR 0008's E2E hypotheses (`hconst`, `hC`, `hX`, `hgen`, `hdef`) on the values field `valField ℂ S X e ⊆ M z₀`.
  - Constants come from `Germ.constants`/`TrigTransfer.constants_range`.
  - It does this for any `Expr` defined in a structure on a differential field with constants `C`.
- `TrigTransfer.routeTrig3_notElementary_germ` is the precedent (its `ExprK` twin `valFieldK_model`).
- So `routeExpr_sound`/`routeExpr3_sound` at `L = valField`, `S = restrictExpLog D.toExpLog …`, `X = X z₀` give each route's reading (`Routed.Holds`/`Routed3.Holds`):
  - the existence of a realization (in a `D`-stable subfield `K ⊆ valField`, for the Hyp family), whose source value is `e`'s germ;
  - the certificate identity in **every** such realization.
- **The existence half comes free from the signed-off route soundness theorems.** No new existence proof is needed.

**Shared new lemmas** (first guess 100–150):
- coercions `K ⊆ valField ⊆ M z₀` commute with `′`, `logDeriv` and `algebraMap ℂ`;
- `ratHom z₀ : Lvl 0 →+* M z₀` (`x ↦ X z₀`);
- a realization's `ev` equals `ratHom` (a ring hom out of `ℚ(x)` is fixed by `ev x`, which is `X z₀` in the bridges' realizations);
- `antiGerm`-style statements transported out of the subfield.

**The function-level reading.** As in A5a:
- `mk z₀ (cvalL L (toK e))` is the integrand;
- the antiderivative germ is a sum of a meromorphic germ (the algebraic part) and `c·ℓ` terms with analytic local logs `ℓ` (A5a's `AnG`, `expAn`).

## 2. Per family

### 2.1 G0 (`routeExpr`'s `.g0`; ADR 0009, ADR 0014)

- **Certificate** (`Risch/G0/Defs.lean`):
  - `ParamCert ⟨X, Y⟩`, the inverse parametrization `x = X(t)`, `y = Y(t)` of `yⁿ = a`, with `checkParam`'s `Yⁿ = a(X)`, `coord(X, Y) = t`, `deg X = n`;
  - the stored tower `T` over `ℚ(t)`, checked by `checkSrc` against the source;
  - the answer `risch T (f·X′(t))`. On `integral` this carries `ic : TowerIntegralCert T g`: `v + Σ cᵢ log uᵢ + Σ_rs Σ_α α log S_rs(α)` **over the curve's function field `ℚ(t) = ℚ(x, y)` and its exp/log steps.**
- **Meaning today** (`G0Result.Holds`, D6): `R.srcVal f = certVal C R.ρ ic`.
  - `certVal` is already written with `L`'s own derivation `d/dx`: `(ψ v)′ + Σ c·logDeriv(ψ u) + Σ α·logDeriv(S(α))`.
  - The scaling by `X′(t)` is absorbed in the soundness proof (`Scaled`), so A7 does not see it.
  - `R : OrigRealization` carries `ρ : Lvl m →+* L` (`t ↦ coord(x, y)`), `ev`, `y` with `yⁿ = ev a`, and the source steps' laws.
- **Local branch needed at `z₀`:** `y(z) = exp(L(a)(z)/n)`, as K1 fixes it. Then:
  - `t(z) = coord(z, y(z))`;
  - `θᵢ(z)` are the germs of the step generators;
  - `φ := val ∘ R.ρ : Lvl m →+* M z₀`.

  `φ` is a ring hom but **not** a differential hom for `d/dz` (it is one for `d/dt` after scaling). A7 needs none: `certVal` is already in `d/dz`.
- **Reuse from A5a:** `antiGerm`, `LogBranches`, `RootBranches`, `rootsC`, `rootArg`, `branch_exists_iff`, `logArg_ne_zero`/`rootArg_ne_zero`, unchanged.
  - **`antiGerm_deriv` asks only for a ring hom `φ`** (`DraftA5a.lean:148`). With `φ = val ∘ R.ρ`, it turns `certVal ℂ R.ρ ic` into `(antiGerm z₀ φ ic ℓ ρ)′`.
- **New** (first guess 100–170):
  - `certVal`-to-`antiGerm_deriv` alignment: the index set is the same roots of `R` in `ℂ`. Only the `Classical.decEq` instance differs, which is a known friction.
  - unpacking `Routed.Holds .g0` at `valField`;
  - lifting through `routeExpr2`/`routeExpr3`'s `.base`;
  - the statement.
- **Statement shape (A7-G0):**

  > `routeExpr pr e = .g0 p hp hk s (.answer c hc hs (.integral ic hic))`. For any `z₀`, and any `L`, `D` meeting `kbridge`'s hypotheses on `toK e`:
  > - `e` is defined in `D`'s structure;
  > - an `OrigRealization` `R` of `p.toG0 s` in `valField ⊆ M z₀` with source value `e`'s exists;
  > - for every such `R` and every `ℓ`, `ρ` with `LogBranches z₀ (val ∘ R.ρ) ic ℓ` and `RootBranches z₀ (val ∘ R.ρ) ic ρ`, `(antiGerm z₀ (val ∘ R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L (toK e))`.
  >
  > Plus the `routeExpr3` form through `.base (.base (.g0 …))`.

  The structure form (A7-G0-S, as A5a-S) is `rischG0_sound` applied in a subfield of `M z₀`. It takes any checked `ParamCert` and needs no route.
- **Excluded points:**
  - the integrand layer: A5a's set, which includes the zeros and poles of `a`, so all branch points of `yⁿ = a` and the removable ones of even order (A6);
  - the branch layer: zeros and poles of `φ uᵢ` and `rootArg` at `z₀`, per `R` and so per `(L, D)` (A5a's L-3);
  - nothing for the parametrization (poles of `t(z)` or of `X′` are harmless in meromorphic germs).

### 2.2 Hyp (`routeExpr3`'s `.hyp`, and `routeExpr`'s; ADRs 0011/0012/0014, normalized by ADR 0024)

- **Certificate** (`Risch/Hyp/Defs.lean`):
  - `HypCert ⟨s, t, h, lin⟩`, all witnesses: the Bézout pair `s·P + t·P′ = 1`, the Hermite part `h`, and `lin = .sol b` with `2P b′ + P′ b = 2c_r`;
  - the stored `HypStored ⟨A, B⟩`, problem data checked by `checkSrcH` (`toH P src = some ⟨A, B⟩`).
- **Meaning:** `HypResult.Holds (.integral c ..) := src.hasGen = false ∧ R.srcVal = R.ev A + ((R.ev h + R.ev b)·R.y)′`.
  - **No logs and no root sums. The `y`-part `(h + b)·y` is the whole explicit antiderivative. `A` is left over (C2).**
- **Realization:** `HypRealization ⟨ev, y, x_deriv, rad : y² = ev P, const, constants, gen⟩`.
  - Its identities use only `ev`, `y`, `x_deriv`, `rad` and `P ≠ 0` (H3 `HypRealization.deriv`, `chain_rule0`).
  - It is a function-field identity, so any germ `y` with `y² = mk P` carries it.
- **Normalization** (`Route/Norm.lean`):
  - `normXY` gives `P` (squarefree polynomial) and `g ∈ ℚ(x)` with `g²P = a` and `y_orig = Y·g`.
  - W4/W4′ move realizations between the two curves, with the same `ev` and the same source value.
  - W5 (`rischHyp_norm_orig`) already reads Hyp's answer on the original curve: `srcVal = ev A + (((h + b)/g)·y)′`.
- **Local branch:** `Y(z) = y(z)/g(z)`, with `y` as in 2.1.
- **Reuse:** the common machinery. The branch layer is empty. **Hyp's meaning has no branch layer at all**: `((h + b)/g)·y` is a meromorphic germ.
- **New:** the statement and the `∫A` treatment (A7-D1); first guess 60–100.
- **Statement shape (A7-Hyp):**

  > `routeExpr3 pr pr2 e = .hyp p hp nq hq s (.integral c hc hb)`. For any `z₀` and any `(L, D)` meeting `kbridge`'s hypotheses:
  > - a germ `y ∈ M z₀` with `y² = mk a` and source value `e`'s exists;
  > - for every such `y`, `(((h + b)/g)(z)·y)′ + Aint′ = mk z₀ (cvalL L (toK e))`.
  >
  > `Aint` is A7-D1's choice (§3).

  The structure form A7-Hyp-S: any checked `HypCert` and any germ `Y` with `Y² = mk P` give `srcVal = mk A + ((h + b)·Y)′`. It is `rischHyp_sound` at `K = ℂ(X z₀, Y) ⊆ M z₀`, where `gen` holds by construction and the constants are `ℂ`.
- **Excluded points:** the integrand layer only (plus A7-D1's, if (a)).

### 2.3 HypB (`.hypB`; ADR 0013)

- **Certificate:** `HypLogCert ⟨s, t, w, logs⟩`, witnesses only. Each `LogTerm ⟨c ∈ ℚ, a, b ∈ ℚ(x)⟩` stands for `c·(log(a + b y) − log(a − b y))`.
  - The check `checkLog` is the identity `B = w′ + w P′/(2P) + Σ c·logOdd P l` in `ℚ(x)`.
  - `HypBResult.stage2a r` falls back to Hyp's meaning (2.2).
- **Meaning:** `integralLog`: `srcVal = ev A + (ev w · y)′ + logVal`, with `logVal = Σ c·(logDeriv(a + b y) − logDeriv(a − b y))`.
  - `a ± b y ≠ 0` comes from `norm_ev_ne_zero`, which uses `x_transcendental`. That holds in `M z₀` (`X z₀` is transcendental over `ℂ`).
- **Local branches needed:** one analytic local log for each of `u⁺ = a(z) + b(z)Y(z)` and `u⁻ = a(z) − b(z)Y(z)`, per log term. On the normalized curve, `Y = y/g`. No stated lemma gives the original-curve form `a ± (b/g)·y` (W5′ gives only `R′`), so **state on `Y`** (A7-D5).
- **New** (first guess 100–160):
  - `PairBranches z₀ ev Y c ℓ⁺ ℓ⁻`, keyed by the log term's index or by `(a, b)` as A5a keys by argument;
  - `antiGermHyp = (w Y) + Σ c(ℓ⁺ − ℓ⁻)`;
  - its derivative lemma (`logDeriv_expAn` twice per term);
  - the statement, with the `.stage2a` case going to 2.2.
- **Statement shape (A7-HypB):** as A7-Hyp, with `∀ ℓ⁺ ℓ⁻, PairBranches … → (antiGermHyp …)′ + Aint′ = mk z₀ (cvalL L (toK e))`.
- **Excluded points:** the integrand layer, plus zeros and poles of `a ± bY` at `z₀`. Neither is identically 0 (`norm_ev_ne_zero`): this is the analogue of A5a's `logArg_ne_zero`, and needs a lemma.

### 2.4 HypK (`.hypK`; ADR 0015)

- **Certificate:** `HypLogCertK (QF d) ⟨s, t, w, logs⟩`, with `w, a, b ∈ ℚ(√d)(x)` and `c ∈ ℚ(√d)`. The offer `HypKOffer` brings `d` (non-square, kernel-checked) and the certificate.
  - `HypKResult.base` is `False` in `Routed3.Holds` (unreachable).
- **Meaning:** `srcVal = ev A + (evK w · y)′ + logValK`.
  - `HypRealizationK` extends `HypRealization` with `evK : LvlK (QF d) 0 →+* L` and `agree : evK ∘ ofQ = ev`.
  - The bridge picks `σ : QF d →+* C` by `IsAlgClosed.lift`, an arbitrary `√d`. `hypKReads` quantifies over every realization, so both signs are covered.
  - The log identity's `≠ 0` uses `ofQ_P_not_sq` and `evK`'s injectivity, not `psi`.
- **Local data needed:**
  - an embedding `ι : QF d →+* ℂ` (two, `±√d`);
  - `evK := evaluation at z` with coefficients mapped by `ι`;
  - `Y`, and pair branches as in HypB.
- **New** (first guess 60–100):
  - `ratHomK z₀ ι : LvlK (QF d) 0 →+* M z₀` with `agree`;
  - the HypK statement over every `ι`;
  - `PairBranches` generalized over the coefficient hom (shared with HypB if HypB's is stated through `ofQ`).
- **Statement shape (A7-HypK):** as A7-HypB, for **every** `ι : QF d →+* ℂ`, with `ι` applied to `c`, `w`, `a`, `b`.
- **Excluded points:** as HypB, per `ι`. The two embeddings give conjugate log arguments, so in general different zero sets.

## 3. Decisions for the lead (recommendations first)

1. **A7-D1, `∫A` (C2).**
   - **(a) Recommended:** make it explicit with `risch Tower.base A`.
     - It is canonical and deterministic (rule 9c: `A` is problem data checked by `checkSrcH`).
     - It always answers `integral` (`G0F.risch_base_integral`, `Risch/G0F/Total.lean:22`).
     - Its certificate is a `TowerIntegralCert Tower.base A`, so A5a's `antiGerm` with `φ = ratHom z₀` applies unchanged, root sums included.
     - Cost: first guess 50–90, plus the branch layer's extra excluded points.
   - **(b)** State as `(explicit part)′ = e − A` (pointwise meaning of the odd part only). Cheaper, but weaker than A5a's shape.
   - **(c)** Add a hypothesis `A = 0`. This covers the corpus (78/78) and nothing else.
2. **A7-D2, statement form.**
   - **Recommended:** two layers per family, as A5a:
     - a structure form (any checked certificate, any germ realization in a subfield `ℂ(z, y, …) ⊆ M z₀`; the library's soundness theorem applied there);
     - a route headline (the route's answer `hr` and `(L, D)` with `kbridge`'s hypotheses; existence from `routeExpr*_sound` at `valField`).
   - Alternative: route-level only. This is shorter by about 60–100 lines, but rule 9c's "any witness" form is then not stated.
3. **A7-D3, path tests** (checklist items 5 and 6; the main risk).
   - Route answers are pinned today by `#guard` only (`Test/RouteNorm0*.lean`, `G0Corpus.lean`). No kernel evaluation of a router exists.
     - `routeExpr3` runs `integrateExpr` first, to get the routable report.
     - A5a's kernel run of `integrateExpr (1/(x²+1))` alone took 22.3 s and 7.7 GB.
     - The negq kernel run was killed at the 12 GB cap.
   - **Recommended:** a first build step that measures `decide +kernel` on the smallest corpus entry per family (one G0, one Hyp, one HypB, one HypK) under A5a-S3's limits (120 s, 12 GB, `Test/Kernel/`).
   - If an entry exceeds them, use that family's fallback, recorded as a stand-in (item 6):
     - pin the answer by `#guard`;
     - prove the germ statement with the run's answer as hypothesis `hr` plus a proved identification of the certificate (`hr` gives the certificate, so the germ part needs no kernel).
4. **A7-D4, HypK's embeddings.** **Recommended:** every `ι : QF d →+* ℂ`, matching `hypKReads`'s every-realization reading. Alternative: the principal `√d` only (weaker, simpler).
5. **A7-D5, curve coordinate for the Hyp family.** **Recommended:** state on the normalized `Y = y/g`. W4 gives the realization, and no new transfer lemma is needed for log arguments. The original-curve form `a ± (b/g)y` needs a W5′/W5″ analogue (first guess +40–70).

## 4. Excluded points (all four families)

A7's silent set at `z₀`, per `(L, D)` and per realization:

| layer | where it is silent | source |
|---|---|---|
| integrand (A5a's) | `kbridge`'s hypotheses fail: zeros and poles of the radicand `a` (`log a` is a subterm of every radical node), so every branch point of `yⁿ = a`, and also the removable ones of even order; poles of inverted subterms; G0's exp/log step arguments without a local log | `kbridge`, `branch_exists_iff` |
| curve | **nothing new.** At a non-excluded point `y = exp(L(a)/n)` exists. At a branch point no meromorphic `y` with `y² = a` (odd order) exists, and the layer above already excludes it. | K1 `toXY_sound` (`y = E((1/n)·Lg a)`) |
| G0 branch layer | zeros and poles of `φ uᵢ`, `rootArg` (`φ = val ∘ R.ρ`) | A5a's D-B1/D-B2 |
| Hyp | none (no logs) | — |
| HypB/HypK branch layer | zeros and poles of `a ± bY` at `z₀` (per `ι` for HypK) | new `PairBranches` |
| `∫A` (if A7-D1 (a)) | zeros and poles of the base certificate's log and root arguments (in `ℚ(z)`) | A5a's layer at `φ = ratHom` |
| A5b adds | `cos(qz₀/2) = 0` | ADR 0041 v2 |

As in A5a:
- the set is discrete (argued; proved at A6, ADR 0042 M-1(c));
- non-excluded points exist per answer (argued; proved at A6);
- a control shows each layer is silent where claimed and met elsewhere. The new control: a HypB pair branch fails at a zero of `a + bY` and holds nearby.

**Non-vacuity** (checklist item 10):
- **The integrand layer:**
  - at real `r` where ADR 0026's conditions hold, A5a's `real_principal_hyps` applies to any `Expr`, radical nodes included (`a(r) > 0`);
  - negative radicands (the trig entries) go through A4-NG, as for A5a.
- **The realization:** it exists by route soundness (§1).
- **Per-answer non-vacuity of the branch layer:** shown by the path tests (A7-D3).

## 5. Estimates (Lean lines including tests; ADR 0040–0042 calibration, ×2 on composition)

**Calibration check.** A5a's composition came in at 2.2× its first guess's low end:
- 417 draft and 252 test lines, against 150–250;
- its non-vacuity induction (188 lines) was unpriced.

Here non-vacuity of the integrand layer is reused (`real_principal_hyps`), so it is priced lower.

| item | first guess | calibrated |
|---|---|---|
| shared (germ-field realizations, coercions, `ratHom`, `.base` lifts) | 100–150 | 200–300 |
| G0 (structure form and headline) | 100–170 | 200–340 |
| Hyp (structure form and headline) | 60–100 | 120–200 |
| HypB (`PairBranches`, `antiGermHyp`, nonvanishing, statements) | 100–160 | 200–320 |
| HypK (embeddings, statements) | 60–100 | 120–200 |
| A7-D1 (a) `∫A` via `risch Tower.base A` | 50–90 | 100–180 |
| controls and degenerate rows (zero `w`, empty `logs`, `A = 0`, `h + b = 0`) | 40–80 | 80–160 |
| **sum (rows overlap: HypB/HypK share the pair layer, the statements share the unpacking)** | **450–750** | **900–1,500** |
| path tests, if kernel-feasible (four `Test/Kernel/` files) | 150–250 | not calibrated: measure first (A7-D3) |
| statement check and script at build (as ADRs 0040–0042: 413 and 453 lines) | 400–550 | 400–550 (no comp.) |
| G0X, G0F, Sub, G0K, Sq (later) | 200–400 | 400–800 |

**Against ADR 0041/0042's A7 row** (800–1,600 calibrated for all of A7): the first four families come to 900–1,500, and the whole of A7 to about 1,300–2,300. Two things push it up:
- the Hyp family's own branch layer (C1);
- `∫A` (C2).

Reusing A5a's branch layer for G0 and the free existence half (§1) pull it down.

## 6. Proposed stop triggers (for the ADR)

- **A7-S1:** a signed-off definition or statement needs a change. This includes the route meanings (`Routed*.Holds`, `hypReads`/`hypBReads`/`hypKReads`), `HypResult`/`HypBResult`/`HypKResult.Holds`, `OrigRealization`, `HypRealization(K)`, `normXY`, and A5a's D-B/D-A.
- **A7-S2:** `valField_model` does not apply as it stands to `routeExpr3`'s hypotheses at `M z₀` (expected to apply: the same E2E hypotheses).
- **A7-S3:** any family's kernel path test exceeds 120 s or 12 GB. Fall back to A7-D3's stand-in and record it.
- **A7-S4:** A7-D1 (a)'s `risch Tower.base A` certificate cannot be identified in the statement without the kernel (it is a `risch` run, so `#guard`/kernel as for A5a's tests).

## 7. Commands run

- `git fetch origin`; `git worktree add --detach ~/scratch/wt-a7-scope origin/main`. HEAD is `f7941712`. Read-only, and removed at the end.
- `sed`/`grep` reads of the files listed at the top.
- The corpus count of stored `A` among the Hyp-family `integral` entries: `python3 ~/scratch/a7-scope/count_A.py Test/RouteNorm0*.lean`. Output:
  ```
  ('norm hyp integral', 'A=0') 30
  ('norm hypB integralLog', 'A=0') 11
  ('norm hypK integralLogK', 'A=0') 37
  ```
  - **Negative control** (rule 9): the same script on a copy of `RouteNorm01.lean` with the first stored `A` changed from `0` to `1` (`~/scratch/a7-scope/negctl.lean`). Output: `('norm hyp integral', 'A=0') 29` and `('norm hyp integral', 'A≠0') 1`. The script detects a nonzero `A`.
  - Caveat: the script is a textual heuristic. It reads the first component of the hyp-family producer's offer in the `pr`/`pr2` block before each `#guard`. Because `checkSrcH` forces the stored `A` to equal `toH`'s, `A = 0` there means the even part really is `0`.
- No Lean was compiled, and no `lake` command was run.

## Addendum (follow-up, 2026-11-19): can a Hyp-family `integral` have `A ≠ 0`?

**Answer: yes. `A = 0` is not forced.** Below are concrete inputs where `A = x` reaches an `integral` answer, run in Lean.

**Where `A` comes from.**
- `A` is stored problem data. It is pinned only by `checkSrcH` (`Risch/Hyp/Defs.lean:109`): `toH P src = some ⟨A, B⟩`, the source's even part in the basis `{1, y}`.
- No other check reads `A`: `checkCurve`, `crOf`, `checkInf` and `checkLin` read `P`, `B` and the witness. The same holds for HypB's `checkLog` and HypK's `checkLogK`, which test `B` only.
- Normalization does not touch it. `toH_norm` keeps the `a`-coordinate, and only `B` is rescaled by `g` (`checkSrcH_norm`, `Norm.lean:390`).
- Nothing upstream integrates `A`. The router hands the whole `e` to `toXY`, and the routed meaning (`hypReads`/`hypBReads`/`hypKReads`) is about `e`'s value, with `ev A` left undifferentiated.
- So C2 is a real gap in the statement whenever the source has a nonzero `y`-free part. The 78 trig entries just happen to have `A = 0`.

**Concrete inputs.** Probe `~/scratch/a7-scope/ProbeA.lean`.
- **Producer.** Untrusted, as rule 9c allows. It derives the stored part from `toH` on the problem's own source, and offers the certificate `⟨s = 1, t = −x/3, h = 1, .sol 0⟩` only for the curve `y² = x³ + 1`. That is the Bézout pair `1·P − (x/3)·P′ = 1`, and `crOf = 0`.
- **`e1 = x + (3/2)·x²/(x³+1)·exp((1/2)·log(x³+1))`.** This is `x + (√(x³+1))′`.
  - `routeExpr` answers `.hyp … (.integral ..)` with stored `A = x ≠ 0` (`toH` gives `A = x`, `B = 3x²/(2(x³+1))`).
  - `routeExpr3` returns it through `.base (.base …)`.
  - Verdict `some true` in both.
- **`e2 = x + (3/2)·x/(x³+1)·exp((1/2)·log(x²(x³+1)))`.** The radicand is not squarefree, so `normXY` gives `P = x³+1` and `g = x`. This exercises the trig corpus's route kind.
  - `routeExpr3` answers through the **normalized** `.hyp … (.integral ..)` with `A ≠ 0`.
  - Verdict `some true`, also pinned by `#guard`.
- **Negative control `e0`.** It is `e1` without the `x` term, and goes through the same route with stored `A = 0`. This shows the probe's `A = 0` test can come out true, so it is not vacuous.
- HypB and HypK were not run, but the same construction applies: their checks never read `A`.

**Command.** I ran it from `~/scratch/wt-drift` (`298376ed`), using its built `.olean`s read-only. `git diff --stat 298376ed origin/main -- Risch/Route Risch/Hyp Risch/HypK Risch/Build Risch/Run Risch/G0` is empty, so the code is the same as `origin/main`'s.
- `timeout 600 lake env lean ~/scratch/a7-scope/ProbeA.lean` exited 0. Output:
  ```
  "hyp integral, A = false=0?"              -- e1, routeExpr
  "base base hyp integral, A = false=0?"    -- e1, routeExpr3
  "norm hyp integral, A = 0? false"         -- e2, routeExpr3 (normalized)
  "base base hyp integral, A = true=0?"     -- e0 (control)
  (some 2)
  some (true, true)                         -- e1: toH gives A = x, B = 3x²/(2(x³+1))
  (some true, some true, some true)         -- verdicts
  ```
- The `#guard` passes.

**Consequence for §3, A7-D1.**
- Option (c), a hypothesis `A = 0`, would cover the trig corpus but not the routes' answers in general. I withdraw it as a full meaning.
- **Option (a) stands as the recommendation.** It makes `∫A` explicit by `risch Tower.base A`, which is canonical and always answers `integral`.
- An `A`-only test for A7: the `e1` and `e2` families above, where the explicit antiderivative is `x²/2 + √(x³+1)`, or `x²/2 + Y` on the normalized curve.

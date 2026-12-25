# Architecture of the integrator, as of 2026-12-22

**Status: accepted by the lead as the current architecture (2026-12-22), with the changes recorded in §7.** It
replaces `ARCHITECTURE.md` §G.2–§G.3, which are kept as history. Nothing here signs off a definition or a statement.

Read at `main` `6090127f6` by reading and `grep` only (no Lean compiled). Items marked † were on branches when this was written; since 2026-12-23 ADR 0065 §28.40–§28.56 and
class C over K₀'s group 5 remainder are on `main` (merges `b9df077` and the ADR's docs merge). **Update (2026-12-23, rule 24):** class C over K₀'s groups 1–4 and group 5's first
part (`Risch/GK`: the run's stages over K₀ at genus 0 and ≥ 1 with totality, generic base change, the rational branch
with its semantic layer, the base-point search) are on `main` since merge `f058de2` (record `7f87f4381`). **Update
(2026-12-23, rule 24):** group 5's remainder is on `main` since merge `b9df077` (record `a8f7bb839`): the root-block semantic
layer, and D-K2 (signed by the lead 2026-12-22, ADR 0065 §28.54†): the run `integrateMCcK [PresComplete K₀]` and its
ℚ instance `integrateMCcQ = ofK ∘ integrateMCcK ∘ toK` (`Risch/GK/C6c7/Run.lean`), with S-K1 `completeOn_MCcK`,
S-K2 `completeOn_MCcQ` and the `NF P` headline `completeOn_MCcNF` (`Risch/GK/C6c7/Complete.lean`). The tool and
`integrateMC`/`runC7a` then still called the ℚ run `integrateMCc` (removed since, below); the switch to `integrateMCcQ`
(route R, §28.48 step 3) was its own gate. **Update (route R's switch, rule 24):** `integrateMC` and `runC7a` now end in
`integrateMCcQ` (C6c-7-D2 and C7a-D3 re-signed; `completeOn_MC` through S-K2), so the tool's class C routes run the
field-generic run. **Update (the old run's retirement, rule 24):** commit 2e323957b (branch `adr65-retire`, ADR 0065 §28.59)
removed the old ℚ run with `git rm`: C6c-7-D1 `integrateMCc` and its S1–S5, C6c-5-D5 `integrateMC1` and its S1–S3,
S13–S14, and 21 helpers (8 files removed, 3 edited; 1,565 lines). Why: after route R's switch nothing reached them but
themselves (scan on the switch tree), and S-K2 `completeOn_MCcQ` states for the run that replaced them what their
statements stated (`baseSearchK_spec`, pinned, succeeds S13–S14). `integrateMC0` stays (S8, Analytic.AC4). `Risch/GC/C6c7/Scope34.lean`
(ADR 0065 §28.57): milestones 3's and 4's scopes lie inside class C's (`SC_of_S3`, `SC_of_S4`), so `integrateMC` and
`integrateMCcQ` are complete on `S₃` and `S₄` too (pinned), and milestones 3 and 4 answer only inside `SC`.
[`ARCHITECTURE.md`](ARCHITECTURE.md)'s §2 (the recursion and its obligations) still holds.

## 1. In short

- The integrator is **several runs side by side**, not one recursion; the tool picks one. Only the transcendental run
  recurses, over `log` and `exp` levels; algebraic functions have separate runs over constants.
- **There is no single top-level theorem yet.** ADR 0077 part C will state one; §4 gives what it must say.
- **Class C over K₀ fits the layer design only as a bottom layer:** it cannot sit above a transcendental level, and
  nothing can sit on top of it. Its geometry is generic in its definitions, but the producers are tied to number fields;
  separating three interfaces comes first (§5).

## 2. Layers as built

| Layer | What it does | Main declarations | State |
|---|---|---|---|
| 1. Constants | ℚ, number fields `NF P`, parameters `FQ k` | `ConstSpan`, `RootFinder`, `FactorSystem`, `ClassCBase` | built |
| 2a. Transcendental run | exp/log towers over K₀(x), by level | `risch` (ℚ), `rischK₀E` (any K₀) | sound and total |
| 2g. Curve geometry | integral bases, places, divisors, L(D), genus | `Risch/GC/K/`, `round2`, `absIrrDecide` | general definitions; producers tied to number fields (§5) |
| 2b. Algebraic run | curves F(x, y) = 0 over ℚ, singular ones included | `integrateMC` (M3, then M4, then `integrateMCcQ`, the 2c run at ℚ, since route R's switch) | complete on class C, and on M3's and M4's scopes (§28.57) |
| 2c. Algebraic run over K₀ | the same, over number fields | `integrateMCcK` | on `main` (`Risch/GK`; stages `f058de2`, the rest `b9df077`): body D-K2 signed (takes `[PresComplete K₀]`, ADR 0065 amendment B†), complete on class C over K₀ (S-K1), over ℚ (S-K2) and over `NF P`; called by the tool at ℚ since route R's switch (through `integrateMC`/`runC7a`); the ℚ-free declarations it used from 2b's modules (no ℚ in their types, nothing ℚ-located among their dependencies; 328 and their helpers, from 100 modules, names unchanged) live in `Risch/Algebraic/Generic/` since the generic move, and 41 `Risch/GK` modules no longer import a ℚ-located module directly |
| 3. Fronts | expression to tower or curve, and back | `integrateExpr`, `integrateE`, `runQ`, `routeTrig3`, `routeExpr6`, `runC7a`, C7b | complete only on some classes |
| 4. Real meaning | answers as statements on real intervals | `Risch/Analytic/` | most runs |
| 5. Display checks | the printed formula differentiates to the integrand | `checkT`, `checkR`, `checkQ` | built |
| 6. Tool | parse, choose a run, print | `Tool/Run.lean`, `Tool/Print.lean` | one printer (`Tool/Print.lean`: Unicode, ASCII, LaTeX, JSON `dform/1`; step 0, `1d59ca2`); the routes still print strings until ADR 0074 §17's steps A–D |

**The tool's choice** (since ADR 0077 step A, `3ff4937`: one parse, then explicit ordered route lists in `Tool/Run.lean`, `topRoutes`, `coreRoutes` and `fallbackRoutes`, each a `Route` with `accepts` and `run`; parse failures and refusals are decided before them, by `notRead?`): typed curves → `runC7a`, except a typed curve `r where yⁿ = a(x)` of genus 0 with exp or log in
`r`, which goes to `rischG0With` (G0-Q's parametrization from `(r, F)`, read by `rischG0_sound`; typed-g0, `19d5cbf`); trig → `routeTrig3`, else `runQ`; parameters → `runE`; the rest →
`integrateExpr`, and on a radical `routeExpr6`, C7a, C7b. `Risch/Spec/` (ADRs 0034, 0036) covers ℚ towers only.

## 3. Interfaces, and where they disagree

| Interface | Transcendental side | Algebraic side | Consequence |
|---|---|---|---|
| Constant field | `ConstSpan`, `RootFinder`; includes `FQ k` | `ClassCBase`; ℚ and `NF P` only | no curve run with parameters |
| Input | a tower `TowerK K₀ n` and an element | `AlgInputK K₀`: a curve and a fraction | no input type for a mixed integrand |
| Answer | `RischResultK`: integral, notElementary, unknown, invalid tower | `AlgResult2K`: integral, notElementary, refused with a true reason | no common answer type |
| Questions to the level below | `RunParamsE`: limited integration, the Risch differential equation (RDE) | none | a curve can only be asked "integrate this" |

What agrees: `notElementary` means `¬ HasElementaryIntegralAnyConstants` everywhere, and every run but `runE` carries
it to the same real statement (`ElementaryOn`).

## 4. The top-level theorem

Today each run has its own theorems (`risch_sound`, `completeOn_MC`, `runQ_notElementary_on`, …). ADR 0077 part C
(the main session) will state `run_claims_true`: every claim the tool prints holds in ADR 0072's semantics. Its shape,
on a real integrand `e : DExpr` (a sketch; names new, nothing signed), and what it must say:

```lean
theorem integrate_sound (e : DExpr) :
    match integrate e with
    | .integral G f  => G elementary near some s where e is defined, and an antiderivative of e
                        in the form f proved (on intervals, or as germs near each point)
    | .notElementary f => in the form f proved: no function elementary on a real set J ∋ s has
                        derivative e on J (interval), or no elementary germ does (germ)
    | .refused why   => why.Meaning e              -- a reason with a proved meaning
    | .notCovered    => True                       -- "not covered yet": claims nothing
theorem integrate_total_on (Cls) (e) (h : Cls e) : (integrate e).Decided
```


- **Each claim carries the form proved, with its conditions** (the lead, 2026-12-22): interval forms need e.g. `AdmQ`;
  `runE` and `runQ` without it prove germ forms, worded as the weaker claim. The theorem is not restricted to `AdmQ`;
  a new interval form (ADR 0076's option (b), `runE`) changes only that route's claims.
- **A route without a lowering lemma** takes its `DExpr` → engine-input translation as an untrusted parameter, and its
  claims say they are about the engine's input, not about what the user typed.
- **`integral` says G is elementary and defined near some s** (else it holds of a G defined nowhere; e.g.
  `runQ_real_nonvacuous`).
- **Two kinds of refusal.** "Not covered yet" claims nothing; a refusal with a reason (e.g. a reducible curve, outside
  a proved class) proves it.
- **No `unknown`:** `risch` and `rischK₀E` never answer it; class C has none. **Completeness stays per class.**

**Missing:** lowering lemmas (only `runQ` has one, `lowerQ_real`); a curve variable in `DExpr` (ADR 0074 §17); display
checks covering the printed answers, without which `integral` speaks about the proved form, not the printed one.

### 4a. The tool's claims (Preview.4; the lead's decision of 2026-12-24)

One path decides every claim the `certirisch` tool prints (`Tool/Run.lean`: `proofPass` = `finalClaim`, `weakerPass`,
`basesPass`; helpers in `Tool/FinalClaim.lean`):

- **The screen.** The integrand ("Read as" line, ∫ line) and the answer are read back from the finished text exactly as
  it goes to the terminal and the web page (Unicode and ASCII, any line width); every reading must give one tree.
- **"Proved in Lean, exactly as shown"** only from three checks, run on those trees (and on the integrand as typed when
  "Read as" rewrites it), with the set from their own theorems: `checkA` (`checkA_sound`; every real x or "where the
  integrand is defined" only with `condLine_sound`), `checkFloor` (`checkFloor_sound`, the whole line with limits),
  `checkArcIv` (`checkArcIv_sound`, the whole interval `p < x < q`). Routes propose; no route's set or theorem gives
  template 1.
- **Every other answer**: the integrateExpr route's existence on each interval where the integrand is defined
  (`realForm_cross_unconditional`), when its integrand in the library's proved reading (`DExpr.ofExpr`,
  `definedAt_ofExpr_iff`) is the screen's and a point is proved (`pointAt_sound`); otherwise "This formula is not
  proved", with whether it was checked numerically, and no theorem named under --details.
- **Conditions of powers** ("x^x is taken for x > 0") are part of the proved sentence's set.

Left for after the release: the claim decision in one module of its own (today it sits in `Tool/Run.lean`, where
`Outcome` and `run` live); `Tool/Conditions.lean` still words the readings' conditions under --details and the JSON, and
`formulaGaps` a display note; `stopgapPass` still gates the floor check; cube roots in `checkA`; `sqrt(x^2)` and its kind.

## 5. Does class C over K₀ fit the recursive layer design?

In that design each layer (a log, exp or algebraic step over the one below) answers the layer above: integrate this,
solve this RDE, find this limited integral. Two things must be told apart: the **class C run** (`integrateMCcK`†: Hermite reduction, residues, the residue-free
linear algebra, the torsion test) and the **curve geometry** under it (layer 2g).

**The geometry.** A curve over k(θ), with k = K₀(x) or a tower level, would use it with k for the constants and θ
for x. Its definitions (`round2`, `absIrrDecide`, `checkPlaceK`, `checkSuppK`, divisors, `checkRedK`, `riemannC`, the
genus) need only a field with decidable equality and an irreducibility service. **It is not reusable as it stands:**
GC's scan of `Risch/GK`† (`~/scratch/adr65/s1/cbscan/`; ADR 0065 O5b†) found that the place and residue-support
producers present each residue field K₀[z]/(π) as a number field to factor fibres there, and 63 of the 72 modules
taking `ClassCBase` inherit that. There is also no factorization over K₀(x) or a tower level, and the torsion test
needs embeddings into ℚ_p (`DegOnePrimeSystem`), which a function field lacks (GAP-2: specialization instead).

**The first step, for parameters and for curves over k(θ): GC's three interfaces** (O5b†, recorded, not built):

- **I1, geometry:** factoring over K₀ and over each simple extension K₀[z]/(π), as an abstract field;
- **I2, coordinates:** `coordQ`/`basis`, or the span basis of the O5 addendum;
- **I3, torsion:** presentation as a number field with `PresComplete`, and p-adic degree-one primes.

`ClassCBase` for ℚ and `NF P` is I1 + I2 + I3. For `FQ k`, I2 needs the span basis and I3 a second torsion test; for
a curve over k(θ), I1 needs factorization over k and I3 becomes specialization. Separating them is not a change of
binders (the producer and the residue-reading chain handle `NF M` concretely): GC estimates **3,000–6,000 lines**, not
measured, plus a change to the signed D-K1.

**Where the run fits:** as the lowest algebraic layer, K₀(x)(y). It integrates completely (once `completeOn_MCcK`† is
proved), extends constants through checked presentations, and decides torsion.

**Where it does not fit:**

| # | Mismatch | Blocks | Needs |
|---|---|---|---|
| 1 | derivation fixed to d/dx (`checkDeriv`†, x′ = 1) | curves over a transcendental level, √(eˣ + x) | a supplied derivation (deferred, ADR 0032 item 1) |
| 2 | constant base: residue-free part is linear algebra over K₀ | the same | RDE systems over k, torsion over a function field: new mathematics |
| 3a | no limited integration on the curve | logs above a curve (primitive half), log(x)·√(x³ + 1)/x | integration with a log-derivative term; no RDE |
| 3b | no RDE on the curve | exps above a curve (exponential half), eˣ·√(x³ + 1) | an RDE solver on curves (O4, GAP-1) |
| 4 | no tower over a curve: `StepK` is log/exp, `LvlK` starts at `Frac K₀` | the same | an algebraic step; a computable curve field (`FF` is not) |
| 5 | `ClassCBase` needs K₀ finite over ℚ | parameters, √(x³ + a) | I1–I3, a second torsion test |
| 6 | a curve splitting over a larger constant field is refused | y² = 2x² (needs √2) | rerun over that field, once 2c exists |

**Conclusion.** Class C over K₀ is worth finishing as planned: every algebraic tower needs this bottom layer. But it
is not a step toward mixed integrands on its own. Mismatches 1–4 are the mixed case, and changing K₀ helps with none of
them; what carries over is the geometry, once I1–I3 are separated. The one mixed family answered today, genus 0,
avoids the recursion by a change of variable that removes the curve. Mismatch 1 is the only one that touches code being
written now: D-K2's sign-off could record that the derivation is fixed by choice.

## 6. What gets retired, and when

| What | When | Size | Status |
|---|---|---|---|
| ℚ bodies duplicated by `integrateMCcK`† | stage 3, after the switch | 8,236 lines (14,729 with ADR 0068's `Coverage*` restated) | needs sign-off (pinned bodies) |
| `integrateM3`, `integrateM4` | stage 3, from timings | 65,219 in total (71,975 with both) | open: one of them was fastest on all 8 measured inputs |
| display string rewriting (`uniMath`, `asciiText`, `ToDExpr.toText`) | ADR 0074 §17, after `typed-g0` | about 980 lines | `ToDExpr.toText` retired (step 0, `1d59ca2`); `uniMath`, `asciiText` and the rest in steps A–D |
| interval theorems backing only printed integrals | when display checks cover most printed answers | not measured | plan only; `notElementary` theorems stay |
| older radical routes (`Routed`…`Routed6`; Hyp, Jac, Sup, Sq, G5) | after measuring what only they answer (§7) | not measured | no decision yet; class C reuses parts of Jac and G5 |

Line counts from `adr65-gk6`'s retirement map and the group 5 scoping report.

## 7. The lead's decisions (2026-12-22)

(1) Top-level theorem on real integrands, in ADR 0077 part C with the main session. (2) No `unknown`. (3) `ClassCBase`'s
split: decided at D-K2 (O5b†), I1–I3 first (§5). *Changed 2026-12-22 (lead):* the split is not done now; I1–I3 are recorded
as one item beside O5 (O5b†) and decided when symbolic parameters are scheduled; `coordQ` is I2, so nothing about it is
left for D-K2's sign-off. (4) Measure what only the older radical routes answer, once 2c is in
the tool. (5) A design note on mismatches 1–4 before mixed work; the scope is GC's, going into ADR 0065.

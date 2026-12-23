# Architecture of the integrator, as of 2026-12-22

**Status: draft for the lead's review. Nothing here is signed off.**

Read at `main` `6090127f6`. Two sources are not on `main`: ADR 0065 §28.40–§28.53 (branch
`adr65-c6a-design`, `c4eae016d`) and groups 2–5 of the field-generic class C (branches `adr65-gk2` to `adr65-gk6`;
`main` has only `Risch/GK/{Defs,Real,Transfer}.lean`). Items marked † are on those branches only.
[`ARCHITECTURE.md`](ARCHITECTURE.md) (v2.2, 2026-11-21) is still right about the recursion (§2) and its obligations
(§2.6). Its status table (§G.2) and stage order (§G.3) are out of date.

## 1. In short

- The integrator is **several complete or partly complete runs side by side**, not one recursion. The tool picks one.
- The transcendental run recurses over levels, but only `log` and `exp` levels. Algebraic functions are handled by
  separate runs over constants.
- **There is no single top-level theorem.** Each run has its own, and most already end in the same conclusion about real
  functions. §4 proposes to build the top-level theorem from that.
- **Class C over K₀ fits the layer design only as a bottom layer.** It integrates on a curve over constants. It cannot
  sit above a transcendental level, and nothing can sit on top of it (§5).

## 2. Layers as built

| Layer | What it does | Main declarations | State |
|---|---|---|---|
| 1. Constants | exact fields K₀: ℚ, `NF P` (number fields), `FQ k` (k symbolic parameters) | `ConstSpan`, `RootFinder`, `FactorSystem`, `ClassCBase` | built |
| 2a. Transcendental run | exp/log towers over K₀(x), recursive by level | `risch` (ℚ); `rischK₀E` (any K₀) | sound and total; `risch` never answers `unknown` (`risch_ne_unknown`) |
| 2b. Algebraic run | curves F(x, y) = 0 over ℚ(x), including singular ones | `integrateMC` = `integrateM3`, then `integrateM4`, then `integrateMCc` | complete on class C (`completeOn_MC`) |
| 2c. Algebraic run over K₀ | the same, over number fields | `integrateMCcK`† | parts built; the run's body (D-K2) is not signed |
| 3. Fronts | turn an expression into a tower or a curve, and carry the answer back | `integrateExpr`, `integrateE`, `runQ`, `routeTrig3`, `routeExpr6`, `runC7a`, C7b | built; completeness from expressions only on some classes |
| 4. Real meaning | what an answer says about real functions on an interval | `Risch/Analytic/`, the `…_notElementary_on` theorems | built for most runs |
| 5. Display checks | prove the printed formula differentiates to the integrand | `checkT`, `checkR`; `checkQ` | first two merged; `checkQ` is in its gate |
| 6. Tool | parse, choose a run, print | `Tool/Run.lean` | built; one printer planned (ADR 0074 §17) |

**How the tool chooses today.** Typed curves go to `runC7a`. Trigonometric input goes to `routeTrig3`, then to the ℚ(i)
route `runQ` where `routeTrig3` has no route. Input with parameters goes to `runE`, `integrateE`'s run over `FQ k`.
Everything else goes to `integrateExpr`; if that reports a radical, the tool tries `routeExpr6`, then C7a, then C7b.

**Outside this picture.** `Risch/Spec/` (ADRs 0034 and 0036) is the composition model: programs that ask questions of
the level below. It covers ℚ towers only and nothing executable uses it. `risch` is proved to agree with it.

## 3. Interfaces, and where they disagree

| Interface | Transcendental side | Algebraic side | Consequence |
|---|---|---|---|
| Constant field | `ConstSpan` + `RootFinder`; works for `FQ k` | `ClassCBase`: a factorizer, finite ℚ-coordinates and checked residue fields; ℚ and `NF P` only | no curve run with parameters |
| Input | a tower `TowerK K₀ n` and an element | `AlgInputK K₀`: a curve and a fraction | no input type for a mixed integrand |
| Answer | `RischResultK`: integral, notElementary, unknown, invalid tower | `AlgResult2K`: integral, notElementary, refused with a true reason | no common answer type |
| Abstract meaning | `RealizationK` | `AlgRealK` (x′ = 1, L = C(x, y)) | same idea, two definitions |
| Completeness | totality theorems; `ExpCompleteOn` from expressions | `CompleteOn2`, `CompleteOn2K` | same shape, three definitions |
| Questions to the level below | callbacks in `RunParamsE`: limited integration and the Risch differential equation (RDE) | none | algebraic runs cannot be asked anything except "integrate this" |

What already agrees, and §4 relies on it: `notElementary` means `¬ HasElementaryIntegralAnyConstants` in every run, and
all runs except the one with parameters carry it to the same statement about real functions (`ElementaryOn`).

## 4. The top-level theorem

**Today** there is one theorem or family per run: `risch_sound`, `integrateExpr_sound`, `rischK₀E_sound`/`_total`,
`completeOn_MC`, `routeTrig3_sound`, `runQ_notElementary_on` and `runQ_real_on`. `ARCHITECTURE.md`'s `integrate_sound`
and `integrate_total_on` do not exist in Lean.

**Proposal (a sketch, for discussion; the names are new).** State the theorem about what the user reads, a real integrand
`e : DExpr`, instead of about towers:

```lean
theorem integrate_sound (e : DExpr) (s : ℝ) (hs : e.DefinedAt θ s) :
    match integrate e with
    | .integral G    => -- G is an antiderivative of e wherever both are defined
    | .notElementary => -- no function elementary on a real set J containing s has derivative e on J
    | .refused why   => why.Meaning e        -- a true reason, never a guess
theorem integrate_total_on (Cls) (e) (h : Cls e) : (integrate e).Decided
```

`integrate` would be the tool's dispatch, moved into `Risch/`. Compared with the November sketch:

- **`unknown` is dropped.** `risch` and `rischK₀E` never answer it, and class C has no such answer, so nothing needs to cite an
  open question. It would return only if a future layer cannot decide something.
- **Completeness stays per class**, and grows by adding classes. This part of the November plan is unchanged.

**What is missing:**
1. A lowering lemma from `DExpr` to each run's input. `runQ` has one (`lowerQ_real`); the others start from other types.
2. The real-interval form for `runE`, which has only complex-germ forms, each under scope conditions (such as `S2bIn`).
3. A curve variable in `DExpr` for typed curves. ADR 0074 §17 has this waiting for sign-off.
4. Display checks that cover the printed answers. Until then `integral` has to speak about the proved form, not the
   printed one.

## 5. Does class C over K₀ fit the recursive layer design?

In that design a layer is a field built on the one below by a log, an exp or an algebraic step. Each layer must
answer questions from the one above: integrate this, solve this RDE, find this limited integral.

**Where it fits.** As the lowest algebraic layer, K₀(x)(y) with K₀ constants:
- It answers "integrate this" completely, once `completeOn_MCcK`† is proved.
- It passes to larger constant fields inside the run, through checked presentations, as the design asks.
- It decides torsion (whether a multiple of a divisor is principal), the hard question at this layer.
- Its realizations match the design's. `GReal.toFF_deriv`† already gives the derivative-preserving map from the
  curve's function field.

**Where it does not fit:**

| # | Mismatch | What it blocks | What it would take |
|---|---|---|---|
| 1 | The derivation is fixed to d/dx: `checkDeriv`† uses the polynomial derivative, and `AlgRealK` has x′ = 1 | curves over a transcendental level, such as √(eˣ + x) | `checkDeriv` against a supplied derivation (deferred by the lead, ADR 0032 item 1) |
| 2 | The base is constant: the residue-free part is linear algebra over K₀ | the same | over k(θ) that step becomes RDE systems over k, and torsion is over a function field, where the present p-adic test does not apply. This is new mathematics, not a port |
| 3 | It answers only "integrate this", not RDEs or limited integration on the curve | logs and exps above a curve, such as eˣ·√(x³ + 1) | new solvers on curves (`ARCHITECTURE.md`'s O3, O4 and GAP-1) |
| 4 | A tower cannot start from a curve: `StepK` has only `log` and `exp`, and `LvlK` starts at `Frac K₀` | the same | an algebraic step, and an executable curve field with decidable equality (`FF` is noncomputable) |
| 5 | `ClassCBase` needs K₀ finite over ℚ | parameters, such as √(x³ + a) | splitting the torsion test from the interface (§28.48 O5, §28.52)† |
| 6 | A curve that splits over a larger constant field is refused (`outOfScope`) | such as y² = 2x², which needs √2 | rerun over the larger field. Possible once 2c exists, since `NF P` is then an allowed K₀ |

**Conclusion.** Class C over K₀ is worth finishing as planned: every algebraic tower needs this bottom layer. But it
is not a step toward mixed integrands on its own. Mismatches 1–4 are the mixed case, and changing K₀ helps with none of
them. The one mixed family answered today, genus 0, avoids the recursion by a change of variable that removes the curve.

**A cheap precaution.** Mismatch 1 is the only one that affects code being written now. Nothing should be reworked in
groups 2–5, but D-K2's sign-off could record that the derivation is fixed by choice.

## 6. What gets retired, and when

| What | When | Size | Status |
|---|---|---|---|
| ℚ bodies that `integrateMCcK`† duplicates | after the switch (ℚ calls the generic run), at stage 3 | 8,236 lines; 14,729 if ADR 0068's `Coverage*` files are restated | needs sign-off (pinned bodies) |
| `integrateM3` and `integrateM4` | stage 3, from timings | total rises to 65,219 lines, or 71,975 with both | open. Not yet: one of them was fastest on all 8 measured inputs that finished, `integrateMCc` on none |
| String rewriting in the display code (`Display.uniMath`, `asciiText`, `ToDExpr.toText`) | ADR 0074 §17, after `typed-g0` | about 980 lines, in 4 gates | planned; the curve variable needs sign-off |
| Interval theorems used only to back printed integrals | once `checkT`, `checkR` and `checkQ` cover most printed answers | not measured | plan only, not on `main`. The `notElementary` theorems stay |
| The older radical routes (`Routed` to `Routed6`, and the Hyp, Jac, Sup, Sq and G5 runs behind them) | no date | not measured | **no decision found** by searching the ADRs. Class C reuses parts of Jac and G5, and `routeExpr6` still answers genus-0 mixed input |
| `Risch/Spec/` | keep | 9,614 lines | no retirement proposed; it is the reference if layers are ever composed |
| `ARCHITECTURE.md` §G.2–§G.3 | when this document is accepted | – | mark as history; keep §2 |

The line counts for the first two rows are from `adr65-gk6`'s retirement map and the group 5 scoping report.

## 7. Decisions for the lead

1. **Top-level theorem:** state it on real integrands (§4) rather than on towers? I recommend yes. The pieces mostly
   exist, and it matches the goal that the guarantee starts at "Read as" (ADR 0070 §29).
2. **`unknown`:** drop it from the top-level answer? I recommend yes, for the reason in §4.
3. **Constant fields:** when D-K2 comes for sign-off, should `ClassCBase` be split so that parameters could be added
   later? The `coordQ` question is already due then (§28.52)†. I recommend deciding the split then and building it only
   when parameters are scheduled.
4. **Older radical routes:** once 2c is in the tool, measure which inputs only they answer? I recommend yes, before any
   retirement decision.
5. **Mixed integrands:** §28.45† orders the primitive half first and the exponential half last. Should that
   work start with a design note covering mismatches 1–4? I recommend yes.

**How this was checked.** By reading and searching only: no Lean was compiled, and names were found by `grep`, not
`#check`. Timings and line counts are quoted from the cited notes, except `Risch/Spec`'s, which I counted.

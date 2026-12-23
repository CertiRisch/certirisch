# ℚ(i) transcendental path: design v1 (for the lead's sign-off; nothing built)

Analytic session, 2026-12-21. Sources: ADR 0065 §28.45 (branch adr65-c6a-design, 3c92e2ea4) and §28.47,
~/scratch/probe-qi/Probe.lean, ~/scratch/plans/joint-printing-plan.md, and main at the time of writing.
Per-entry classes: ~/scratch/qi/classes.txt.

## 0. What already exists (reused, not rebuilt)
- Run: `rischK₀E (RunParamsE.dyn (rootSystemNF Pi).toRootFinder) checkTowerS` over `NF (z²+1)`. B-S2 is sound
  for every realization. Never-unknown is `dyn_total_NF` (GC's probe, 3 lines).
- Input over K: ADR 0018's `ExprK K` (E1–E3, generic). ADR 0008's builder and checker over K, `buildK` /
  `repOfK` / `checkReportK` (CK; generic with `ConstCoords K`, which exists for `NF P`). It chooses generators
  by the structure theorem (`spanQK`, ℚ-coefficients) and refuses with typed reports: `expConst`, `expRoot`,
  `logConst`, `logRoot`, `undefined`.
- Trig encoding: `sinK a = (e^{ιa} − e^{−ιa})/(2ι)` and `cosK`, for any argument `a`. This is the tool's
  `Tool/Trig.lean` `lowerK` (untrusted) and T0's trusted `T0Expr.toK`, which is the linear special case.
- Analytic layer: ADR 0041's `kbridge`/`cvalL`, A5a's `integral_germ_real`, AC-1's `ElementaryOn`,
  `not_elementaryOn_of_germ`, ADR 0072's `DExpr`/`DForm`, ADR 0074's `derivD`/`checkT` (ℚ(i)(E), one E), and
  ADR 0069's `RiobooChain`.

## 1. Front end: general arguments, not linear
`sin u = (e^{iu} − e^{−iu})/(2i)` holds for every complex `u`. So the lowering and its transfer theorem are the
same whatever the arguments are. Restricting to linear arguments would add a predicate and save no proof.

Definitions (for sign-off):
- **Q-D1 `InQI : DExpr → Prop` (decidable).** The fragment of ADR 0072's `DExpr` built from x, rationals,
  + × − ⁻¹, integer powers, exp, log, sin, cos, tan, cot, sec and csc, with arguments from the fragment itself.
  It excludes π, parameters, |·|, non-integer powers, floor, arc-functions, `algRoot` and hyperbolics (the
  hyperbolics could be added later, as exp, at no cost).
- **Q-D2 `lowerQ : DExpr → Option (ExprK K)`** for `K` with `ι`, `ι² = −1`. It is structural, using T0's
  `sinK`/`cosK` shapes, with tan, cot, sec and csc as the quotients T0 writes.
- **Test T0-agree:** `lowerQ` restricted to T0's class equals `T0Expr.toK`.

What general arguments cost over linear ones:
- **Lowering and transfer:** nothing extra.
- **Builder:** nothing extra. `buildK` is already general. A linear-only front end would need a new ℚ²-lattice
  builder.
- **Real display:** +2–3 days. Nested generators (e^{sin x}, x^i = e^{i log x}) need conjugation on a general
  tower (§3), and ADR 0074's checker needs extending to a tower. Note that even linear mixed inputs like eˣ·sin x
  have two generators, which `checkT`'s single E does not cover either.
- **Domain conditions:** log(sin x) needs sin x > 0. This is the existing principal-branch machinery
  (`real_principal_hyps`).
- **Run time on deeper towers:** unmeasured, so it is the first item in S0 (§7).
- **Net:** general costs about +2–3 days over linear.

Coverage of the 76 mixed entries (my classification; untrusted, to be measured through Lean in S0):

| Class | Entries | Rubi-elementary | Rubi non-elementary |
|---|---|---|---|
| L: linear trig arguments, the rest exp/log of ℚ(x) | 16 | 16 | 0 |
| G: general (sin(log x), x·e^{2x²}·cos 2x², e^{sin x}, log(sin x), sin(eˣ), log(log x·sin x), …) | 55 | 44 | 11 |
| Out: π (1490) | 1 | | |
| Out: constants e^{i}, e^{1} (159, 1472; builder `expConst`) | 2 | | |
| Out: radicals (1348, 369) | 2 | | |

- **Linear only:** at most 16 of the 76 entries.
- **General:** at most 71 of the 76: 60 expected integral and 11 expected notElementary. The 11 are Rubi's
  non-elementary entries 367, 598–602 and 605–609, all of the form log(…·sin x)·…. Rubi's verdict is not a proof.
- **Lean evidence for the tower side:** the M2-I run accepted the Python producer's ℚ(i) towers on 59 of the 64
  Rubi-elementary entries (16 of class L, 43 of class G). G's one producer failure is 354, cot x/log(e^{sin x}).

## 2. Choosing generators when exponents are dependent (general rule)
Relations are ℚ-linear, not ℚ(i)-linear. So eˣ and e^{ix} are independent, and e^{(1+i)x} = eˣ·e^{ix}. These are
the probe's T2 and T6.

Rule:
1. Lower trig to exp.
2. Run `buildK`. For each `exp b` it asks whether `b′ ∈ ℚ-span` of the earlier exponents' derivatives
   (Bronstein Thm 9.3.1 via `spanQK`), and does the same for logs. The residue `c = N·b − Σ kⱼ wⱼ` then has
   derivative 0, so it lies in K exactly (`constOfK`).
3. Act on the result:
   - (a) No relation: `e^b` becomes a new generator. Its derivative fixes it; the realization fixes the constant.
   - (b) An integer relation with c = 0: rewrite as the monomial `Π tⱼ^{kⱼ}`.
   - (c) c ≠ 0: refuse (`expConst`). The integrand's field contains the constant e^{c}, which is transcendental
     for c ∈ ℚ(i)∖0 (Lindemann), so it is not a field over ℚ(i). Examples: sin(T+1)·cos T with T = e^{3x−1}
     (needs e^{i}), and e^{sin²x+cos²x} (needs e). These wait for symbolic constants (§28.45 Part 2).
   - (d) A fractional relation (`expRoot`). For example e^{ix/2} and e^{ix/3} together need e^{ix/6}, which is
     not a subterm. Fix it by rebasing: replace the generators in the relation by a ℤ-basis of the ℤ-module they
     generate. This is Hermite normal form in ℚ-coordinates, and its elements are ℤ-combinations of existing
     exponents, so it stays inside the integrand's field. Then rewrite every `exp aⱼ` as `Π exp(w_k)^{m_jk}` and
     run `buildK` again. This terminates, because every restart refines a lattice of bounded rank.
4. Logs follow the same rule. A `logRoot` rebase is allowed only where the new log argument is positive on the
   input's domain; otherwise it is refused.

Rule-9c status:
- The basis is a producer choice. Its transfer lemma (exp(Σ m·w) = Π exp(w)^m, with each identity aⱼ = Σ m w_k
  checked as an equality in the built tower) holds for every basis that passes the check: the ∀-choice form.
- notElementary does not depend on the basis, because its meaning is about the function, not the tower.

Size and timing:
- Rebasing (d) is not needed on the 76: buildK-shaped towers were accepted on 59 of 59, and the 5 failures are
  (c), radicals, π or 354.
- T0's {1/2, 1/3} random sets would need it.
- So I propose building (d) only if S0 measures `expRoot` refusals on the T0 sets or the corpus.

## 3. Real readings and display: one shared function
**Proved reading (trusted).** The complex certificate gives an elementary antiderivative germ at every real point
where the input is defined (the A5a pattern). The real reading is its real part: on an open interval J where the
log arguments are continuous and nonzero, Re(G) with continuous logarithms is a real antiderivative of f.
- Re of a log term is Re(c)·log|p| − Im(c)·arg p.
- This needs no conjugation and no zero-imaginary check; it is the AC-4 P5 / ADR 0072 `DForm.ReadsOn` shape.

**Display (untrusted): `RealForm.ofTower` in Tool, shared with main's plan A.** It takes an answer in
`K(x)(t₁…t_r)`, the tᵢ being exp/log generators, with the conjugation σ the lowering defines. σ fixes real
exponents, sends e^{iu} to its inverse, and fixes log v for real v > 0. It returns a `DForm`:
1. **Rational part:** an exact check that σG = G (the zero-imaginary-part check), then the real expansion
   e^{a+ib} → e^{a}(cos b + i sin b), with sin and cos of the integrand's own arguments.
2. **Log part:** factor in K[t], pair p with σp, giving u·log|p|² plus arctans from Rioboo chains (ADR 0069
   `RiobooChain`).
3. **Root sums with roots outside ℚ(i):** pair the sum over R with the sum over σR. The constants go through
   plan B's shared constants function.

Plan A is then "pull back t → E = e^{iqx}, call `ofTower` with r = 1 and σE = E⁻¹". So there is one function, not
two, and plan B's constants function is shared too.

**Checking the display.**
- ADR 0074's `checkT` covers a single E. Extending its encoding (`encT`) to the built tower is a checker change:
  lower `derivD(display)` and `fD` with `lowerQ` and compare them in LvlK. This is **trust base, for sign-off**.
- Until then the display is checked numerically (DispCheck), and the proved reading is the one above (shown
  under `--details`).

## 4. What notElementary says to someone who typed a real integrand
**Statement:** for every real interval J containing a point where the input is defined, no function F : ℂ → ℂ that
is elementary on J has f as its derivative on J.
- Real elementary formulas (sin, cos, tan, arctan, arcsin, log|·|, roots, real constants) are elementary over ℂ.
- So this rules out every real formula, and complex ones too.

**Proposed text:** "No elementary formula has this derivative: proved, not a failed search. This includes formulas
with sin, cos, tan, their inverses and complex constants such as i. The proof writes sin x as
(e^{ix} − e^{−ix})/(2i) and works over ℚ(i)." This is followed by the tool's existing "(Elementary: …)" note and,
as now, by the conditions on the interval (e.g. "on intervals where sin x > 0").

## 5. The 59 M2-I certificates as cross-checks
- (a) All 59 inputs: the new route answers integral (a Lean `#guard` each). Any notElementary contradicts two
  soundness theorems, so it means a bug: stop and report.
- (b) For each of the 59, the new lowering's `ExprK` and the M2-I producer's encoding build to the same tower
  element. Checked by the builder's representation, not syntactically.
- (c) Numerically, the new antiderivative and M2-I's G differ by a constant (DispCheck).
- (d) The 5 producer rejects become refusal tests with their typed reasons (expConst for e^{i} and e^{1}, π not
  in the fragment, √ not in the fragment). 354 is tracked as a planned difference if the new route answers it.

## 6. Statements (for sign-off; Lean text with the frozen draft)
- **QI-L `lowerQ_germ`:** at every real s where `DExpr.DefinedAt s e` holds, the principal-branch `kbridge`
  hypotheses hold for `lowerQ e`, and its value germ is that of `(DExpr.val · e : ℂ)`.
- **QI-NE `runQ_notElementary_on`:** the `routeExpr6_notElementary_on` shape for the new route.
- **QI-I `runQ_integral_germ`:** the integral answer, as A5a's `integral_germ_real`.
- **QI-RE `runQ_real_on`:** the real reading on open intervals, as the `DForm.ReadsOn` / `AntiderivOn` shape.
- **QI-T `runQ_ne_unknown`:** never unknown on every input in `InQI`. From `dyn_total_NF` and `buildK`'s
  totality.
- **QI-R:** every refusal is a typed report whose `Holds` meaning is ADR 0018's (`expConst`: the constant e^{c}
  is needed, …).
- **QI-NV:** non-vacuity, meaning a real realization exists, plus concrete integral, notElementary and refused
  members.
- **QI-T0:** the T0 agreement test, plus guards that the new route agrees with `routeTrig3` on T0's sets
  (conservativity, checklist 11).

## 7. Order and size (7–12 days)
| Stage | Content | Days |
|---|---|---|
| S0 | Measure: `buildK` over NF Pi on the 76, T0's sets and the corpus trig entries (expRoot rate); `rischK₀E` time per input | ½ |
| Q1 | Q-D1/Q-D2 and QI-L | 2–3 |
| Q2 | The route, QI-NE/I/RE/T/R/NV, cross-checks (§5) | 3–4 |
| Q3a | `RealForm.ofTower` (untrusted), with main's plan A | 2 |
| Q3b | checkT's tower encoding (trust base; optional, after sign-off) | 2–3 |
| Q4 | Tool-route spec for main | ½ |

- **Total:** 8–10 days without Q3b, 10–13 days with it.
- **Rebasing (§2d):** +1–2 days if S0 shows it is needed.

## 8. Coordination through the lead (GC, NF P)
- **K₀:** the run needs NF Pi (`rootSystemNF`). The ℚ(i) analytic layers (`kbridge`, ADR 0074) use QI = QF(−1).
  - Proposal: lower directly into `ExprK (NF Pi)`, and transport QI-specific lemmas along the ring isomorphism
    QI ≃ NF Pi (`LvlK.mapF`/`TowerK.mapF` exist).
  - Question for GC: will class C's NF P interface fix the embedding NF P →+* ℂ (gen ↦ I) that κ should use?
- **No ℚ-path slowdown (§28.47):** this route adds no work on ℚ inputs. It is a new route, tried only when trig
  meets exp or log.

## v2: the lead's decisions (2026-12-21) and the fixes they ask for
**Decisions.**
1. General arguments: approved.
2. Generator rule: approved. (d) rebasing is in the **first build**, not conditional on S0: eˣ·sin x·sin(x/2)
   needs it. (c) stays a typed refusal.
3. Q3b (`checkT` on towers): part of this item but last, with its own sign-off and gate. The tool route doesn't wait
   for it; until then the display says it was checked numerically.
4. notElementary text: "No elementary formula has this derivative: proved, not a failed search. This includes
   formulas with sin, cos, tan, their inverses and complex constants such as i." The sentence on how the proof writes
   sin x goes under `--details`.

**§3 fix: the argument of p.** With the principal arg, "p continuous and nonzero on J" is not enough:
−Im(c)·Arg p jumps by 2π·Im(c) where p crosses the negative real axis.
- **QI-RE now takes a continuous branch θ of arg p on J** (θ continuous with p = |p|·e^{iθ} on J). One exists because
  J is an interval and p is continuous and nonzero there (ADR 0072's F1-N lift). The reading is Re(c)·log|p| −
  Im(c)·θ, and any two branches differ by a constant multiple of 2π on J (F1-U).
- The principal Arg is not used anywhere in the statement.
- **The printed arctans correspond to such a continuous branch.** By ADR 0069 R1, a `RiobooChain` for (A, B) with
  p = A + iB makes c₀ − Σ arctan(Pₖ) a continuous argument of p on every preconnected set free of common zeros of
  A and B. So on each interval free of p's real zeros, the printed form equals the reading up to a constant. It has
  no jumps where the integrand is continuous.
- **Item 16 instance: a p that winds around 0.** ∫ dx/(5 + 3 cos x). Over ℚ(i)(E), E = e^{ix}:
  5 + 3cos x = (3E² + 10E + 3)/(2E), with roots E = −1/3 and E = −3, both in ℚ. The log part has
  p = E + 1/3 (|−1/3| < 1), which winds once around 0 per period. So the principal Arg jumps at x = π, while the
  continuous branch θ(x) is a smooth lift. The expected real answer is x/4 − (1/2)·arctan(sin x/(3 + cos x)), with
  no jump.
- **Mutant:** drop the continuity hypothesis on θ (or replace θ by `Complex.arg ∘ p`). The winding test must catch it:
  with Arg, the reading's derivative fails at x = π, and its value jumps by 2π·Im(c) = π/2.

**Embeddings (GC, via the lead; replaces the §8 question).**
- Statements over `NF P` hold for every ring hom into an algebraically closed constant field, and no embedding
  appears in them (`rischK₀E_sound` already works this way).
- Only the **reading and the display** choose one. The reading theorems (QI-L, QI-I, QI-RE, QI-NE) take the embedding
  `κ : NF Pi →+* ℂ` as a parameter, with `gen ↦ I` as the instance the tool uses.
- **Shared lemma (QI-CJ, in a shared place for GC to reuse):** for a real integrand over ℚ(i), the reading through
  `κ̄ = conj ∘ κ` (gen ↦ −I) is the complex conjugate of the reading through `κ`. So the real form, its real part,
  does not depend on the choice. For a real input its lowering is conjugation-invariant, as a function.
- **This is specific to conjugate embeddings.** For K = ℚ(√2), the other embedding √2 ↦ −√2 changes the integrand,
  not just conjugates it. There the reading must fix the user's root (the embedding sending the generator to the
  user's real √2), and QI-CJ has no analogue.

**arctan u in `lowerQ`, for real u: estimate.**
- arctan u = (i/2)·(log(1 − iu) − log(1 + iu)) for real u. 1 ± iu has real part 1, so the principal logs never meet
  the cut, and the transfer needs no branch hypothesis beyond u being real at the point.
- Cost:
  - Q-D2: one constructor case.
  - QI-L: one transfer lemma; the identity is to be checked against Mathlib's `Real.arctan`/`Complex.log` lemmas at
    the draft, names `#check`ed then.
  - The builder sees two new logs: log(1 ± iu) are conjugate, independent unless the structure theorem relates them.
  - Tests and the `DExpr` fragment predicate.
  - About **1½–2½ days**.
- It can be the next stage after Q4, and S0 counts the corpus entries it would add.

## S0 results (2026-12-21; light mode, not under the lock; ~/scratch/qi/s0)
The harness lowers each input with the ADR 0018 producer's Python front end into `ExprK (NF Pi)` (a stand-in for
`lowerQ`), runs `buildK` in its own visit order, then `rischK₀E (dyn rootSystemNF) checkTowerS`.

**Answers.**
- The 76 entries: 71 lowered (π and the 2 radicals not).
  - 60 integral: all 16 class-L entries and all 44 class-G Rubi-elementary entries, including 354, which M2-I's
    producer failed on.
  - 11 notElementary: exactly Rubi's 11 non-elementary entries.
  - 2 `expConst` refusals: 159 (needs e^{i}) and 1472 (needs e).
  - No unknown, no invalidTower, no timeout.
- The 16 extra inputs: 9 integral, 6 notElementary, 1 `expRoot`.
  - The `expRoot` is sin(x/2)·sin(x/3). It needs rebasing (§2d).
  - eˣ·sin x·sin(x/2) answers integral without rebasing: `groupBases` takes e^{ix/2} as the base of e^{ix}.
  - 1/(5+3cos x) (the winding test) answers integral.

**Times (wall, per process).**
- Most inputs take under 1 s.
- Height-3 towers: log(log x·sin x)·xᵏ takes 2.8–3.2 s, and log(sin x)·e^{sin x}·cos x takes 2.2 s.
- Height-4 towers: the five log(eˣ·log x·sin x)·xᵏ entries (605–609) take 34.9–37.9 s. That is about 1 s in
  `buildK` and 34–37 s in the run.
- Other nested inputs: e^{e^{sin x}}·e^{sin x}·cos x (height 3) takes 0.44 s, and
  e^{sin(eˣ)}·cos(eˣ)·eˣ takes 0.44 s.

## Lead (2026-12-21, after S0): go ahead with the frozen draft. Three points
1. **Rebasing test.** sin(x/2)·sin(x/3) alone goes to the existing trig route. So also test a mixed input that
   reaches this route, e.g. eˣ·sin(x/2)·sin(x/3).
2. **Height-4 entries.** When re-timing the five, note which stage takes the 34–37 s. Web runs may be slower and
   could miss the limit there. Not a blocker.
3. **Counts.** When Q1 exists, rerun the 71 through `lowerQ` in Lean before quoting the count anywhere: S0's lowering
   is the Python producer's.

## Class-C readings over number fields (lead, 2026-12-21; for after GC's stage 1)
- **`RealPlaceK K₀`:** approved in principle, after stage 1. It holds κ : K₀ →+* ℝ, rational bounds and an exact
  sign; instances are ℚ and `NF P` with a Sturm-checked isolating interval.
- **Compatible real presentation for constants in K(α):** supplied as a separate checked witness (the lead's
  preference, forwarded to GC).
- **Several constants (√2 and √3):** the place is on one primitive element. So the front end must check that the
  place gives **each** constant the root the user meant (for each user constant, its image under κ lies in the
  user's isolating interval).

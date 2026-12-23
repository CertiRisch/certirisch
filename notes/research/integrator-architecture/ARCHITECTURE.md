# One recursive integrator for all elementary towers: an architecture (v2.2)

> **Current architecture (2026-12-22):** [`ARCHITECTURE-current.md`](ARCHITECTURE-current.md). §G.2–§G.3 below are
> history; §2 (the recursion and its obligations) still holds.
>
> **v2.1 (2026-11-15):** records the lead's decisions on v2 (§6) and adds the `stepLogW` pilot
> (§2.7, `pilot/PILOT.md`), GAP-2's isotrivial reduction and the lemma-I scoping (§3.1,
> `spec/isotrivial.py`, `spec/LEMMA-I.md`), and the proposed rule-9c amendment
> (`RULE-9C-AMENDMENT.md`). Everything else is v2 unchanged.
>
> **Design spike, not a signed-off plan.** Branch `spike/integrator-architecture`; v1 was
> `38f2d5c`; the decision-3 spike is `ceaa5eb`. v2 answers the independent review
> (`notes/reviews/2026-11-15-arch-spike.md`, copied verbatim with its provenance check). §9 maps
> every finding to its change.
>
> **Scope.** Read-only on the library, with no merge. Every definition proposed here needs the
> lead's sign-off through an ADR, and every estimate is *our guess*. *Our reading* marks this
> spike's interpretation. *Unverified* marks a citation not checked against a PDF. Page numbers
> are the printed ones. Lean names were found by grep (by me or by the inventory agents) and not
> re-`#check`ed.

> **v2.2 (2026-11-21):** adds §G, the project's goal and its status per class, the order of the
> remaining work, the producer principle, the caveats, and (the lead's addenda) the algebraic
> case's witness-finding in Lean with a provenance audit and an estimate. Sections 0–9 are v2.1 unchanged; where §G and
> them differ (the stage order), §G is current. Short form: `notes/2026-11-21-roadmap.md` on `main`.

## G. The goal: a complete implementation of Risch (status 2026-11-21)

### G.1 The target theorem

The project's goal is a **complete** implementation of the Risch algorithm. Informally:

> **For every elementary integrand `f`** in the expression language (over ℚ, with algebraic
> constants and with symbolic parameters), `integrate f` answers **`integral g`** with a checked
> antiderivative (`g′ = f` in every realization), or **`notElementary`** with a proof that no
> elementary antiderivative exists; it **never** answers `unknown`, `refused` or
> `notYetImplemented`, and this property is **proved per class** of integrands.

As Lean statements, per class `Cls` of integrands, together with §5's soundness and non-vacuity:

```lean
theorem integrate_total_on (Cls) (f) (hf : f ∈ Cls) :
    (∃ g, integrate f = .integral g) ∨ integrate f = .notElementary
```

The project is complete when the classes with such a theorem cover every elementary integrand of
the language. **Corpus reach is a test, not the progress metric**: a class counts when its totality
theorem is proved, whatever share of Rubi's corpus it answers; corpus runs check soundness against
Rubi (rule 14) and find gaps.

### G.2 Status per class

> **History (2026-12-22).** This section records the status and order as of 2026-11-21 and is no longer current. The
> current architecture is [`ARCHITECTURE-current.md`](ARCHITECTURE-current.md), accepted by the lead on 2026-12-22.

| class | status | what is proved (headlines) | what is missing |
|---|---|---|---|
| **transcendental** (exp/log towers over ℚ) | **complete** | `risch_sound`; `risch_ne_unknown_of_logTower` (total on log towers); ADR 0036 S1: the specification never answers `unknown` under the library oracle (`specAnswer_ne_unknown`) and `risch`'s verdict equals it; `checkTower` (`invalidTower` only on irregular towers, ADR 0006) | complete **given a tower**; from an expression the tower comes from an untrusted builder (SymPy, or Lean's `buildS`/`integrateExpr` builder, whose refusals are not proofs): the tower-builder stage (§G.3, §G.6a) |
| **constants beyond ℚ and parameters** (`ConstSpan` fields: `QF d`, `BQ`, `NF P`, `FQ k = ℚ(c₀…c_k)`) | **log towers done; exp is S2b** | ADR 0039 (`rischK₀` over `K₀`, never `unknown` on log towers), ADR 0044 (the parametric front end, P-S8 never `unknown`; P-S9/P-S9A the meaning at independent values), ADR 0047 (`FQ k`; 438 of 484 parametric log entries answered) | **S2b** (ADR 0051): exp and mixed towers over `K₀`; the trig part's tan pullback over `ℚ(c)(t)` or `i` in the constants (decision 3, after R3) |
| **algebraic** (radicals and general curves over constants) | **checkers done; the torsion test complete for hyperelliptic genus 2–3 (ADR 0027); witness-finding incomplete and partly hint-assisted; two narrow completeness theorems, conditional on untrusted witnesses** | the checkers and their soundness: Hyp/HypB/HypK, Tor, Jac/JacK (ADR 0027: the complete torsion test for genus 2–3 hyperelliptic), Sqrt, Super (ADR 0019), G0/G0K/G0-F, GC (ADRs 0025, 0029, 0032, 0035, 0043: orders, places, divisors, `L(D)`, residue-free integration, residues over ℚ and number fields) | the witnesses come from Python/PARI producers (§G.6); three routes take Rubi's antiderivative as a hint (M2-I's `integrateK`, `integrateC`, and GI5b's log parts on general curves, §G.6a); there is no hint-free producer of log parts on curves; the two completeness theorems are narrow: `rischK_total` (`Risch/JacK/EligibleK.lean`; genus 2–3, odd degree, given the Python residue witnesses) and `rischG5_total_enum` (`Risch/G5/WFinal.lean`; superelliptic, a classical decoder); elsewhere a refused certificate means "the producer did not find one", not "none exists". ADR 0052 (draft v1, `adr52-alg-complete`) signs off the class's target theorem |
| **mixed** (algebraic over transcendental levels, monomials over curves) | **not started** | — | S3–S7 (§4.2): S3 the algebraic step over constants, S5 radical curves over `eˣ`, S4 monomials over curves, S6 general algebraic steps over transcendental levels, S7 the structure theorems with algebraic steps and §5's top-level theorem |

### G.3 The order of the remaining work

> **History (2026-12-22).** This section records the status and order as of 2026-11-21 and is no longer current. The
> current architecture is [`ARCHITECTURE-current.md`](ARCHITECTURE-current.md), accepted by the lead on 2026-12-22.

1. **The constants and parameters class, in the lead's order (2026-11-21):**
   1. **the tan-pullback stage** over `ℚ(c)(t)` (6,585 parametric trig entries meet its
      precondition, §G.5): S2's log-tower run after the trig route's pullback, with completeness
      under the stated precondition;
   2. **the tower builder**: a complete Lean builder deciding the algebraic independence of
      exp/log terms by the Risch structure theorems (symbolic powers as exp of log), serving every
      front end (R2's 1,929 producer refusals);
   3. **S2b** (ADR 0051): exp towers over `K₀`.
2. **The algebraic witness-finding layer in Lean (§G.6)**, under way as ADR 0052 (draft v1: the
   target theorem `CompleteOn`, the curve stack generic over a computable field `K`, and F1,
   factorization over ℚ with completeness), in the order the lead agreed there: target theorem and
   number-field genericity (K0), F1, completeness on G5's scope with rational residues,
   number-field residues and constant fields, hyperelliptic curves in every degree, general plane
   curves, the front end and headline theorem. The lead's addendum: integral bases,
   places, Hermite reduction on curves, log parts via Riemann–Roch, the torsion search, as total
   functions with completeness proved. It is the precondition of any totality theorem for the
   algebraic class, and S3's dispatcher, S5 and S6 build on it.
3. **S3** (the algebraic step over constants, one dispatcher, conservativity), with the first
   algebraic totality theorems as the layer lands: hyperelliptic genus ≤ 3 first (its torsion test
   is complete, ADR 0027), then superelliptic and general curves of genus ≤ 3, then general curves.
4. **S5, S4, S6, S7** in §4.2's dependency order; S7's T2 can run in parallel.

### G.4 The producer principle (the lead, 2026-11-21)

1. **Every witness-finding algorithm is implemented in Lean** from the published mathematics,
   **total and proved complete**. The completeness claim rests only on these.
2. **Sensible representations, no known pathological methods, no micro-optimization** in that
   first version.
3. **Efficiency comes after completeness.** Each algorithm first gets a simple, total,
   proved-complete **reference version**. Efficient versions follow later, either
   - **proved equal to the reference** (`@[csimp]`), or
   - **a fast untrusted path whose output is checked**, falling back to the reference.

   The long-term aim is efficient verified implementations throughout, at which point external
   accelerators become optional.
4. **External tools (PARI/GP, SymPy) are optional accelerators.** The Lean algorithm may ask one
   for a witness, uses it only if it passes the proved check, and otherwise computes the witness
   itself. Missing or failing accelerators cost speed, never answers.
5. **Licensing.** The core stays Apache-2.0. Accelerators are called as separate external programs,
   never bundled or linked.

Today's untrusted producers (§G.6's audit) are the accelerators of this principle in waiting:
each needs its Lean reference algorithm before its class can have a totality theorem.

### G.5 S2b's measured upper bound (R1–R3, 2026-11-21)

Measured in scratch (`~/scratch/s2b-reach/`, correctness mode, no lock, nice 19, 16 GB cap per
compile); the R2 numbers come from the compiled Lean entry point (`speccorpus paramff`, i.e.
`integrateP` with the `buildS` producer over `FQ k`), not from a prototype (checklist item 9).

- **R1 (the entries).** Of the reach report's 4,460 parametric exp-tower entries, 4,446 were
  written as `ExprK` trees over `FQ k` (1–16 parameters; `F^g` became `exp(g·log F)` with
  `log F` a fresh parameter, a symbolic power `bᵐ` became `exp(m·log b)`); 14 were rejected by
  the scratch writer (8 log, 3 power, 3 head forms).
- **R2 (through `integrateP` over `FQ k`, 120 s per entry).**

  | outcome | entries | Rubi-elementary | of which `S-A` / `S-E` |
  |---|---:|---:|---|
  | tower checked, refused only at "an exp step (S2b)" (**S2b's admitted set**) | 2,032 | 725 | 1,335 / 697 |
  | "no representation offered" (the untrusted producer `decideS` found no tower) | 1,929 | 845 | 365 / 1,564 |
  | timeout (120 s) | 485 | 131 | 294 / 191 |

  Peak RSS ≤ 120 MB throughout; the admitted entries' median time is 0.3 s. Stop trigger 2
  (fewer than 1,000 admitted) is not hit. The 1,929 producer refusals are mostly symbolic powers
  of sums (1,266, e.g. `x^(2n−1)·(a+b·xⁿ)`) and exp/log mixtures (448); the producer, not the
  checker, is what fails there, so by §G.4 they are a producer-completeness item for S2b (the
  Lean reference producer), not a measured limit of the checked path. The timeouts are mostly
  symbolic powers of sums with six or more parameters.
- **R3 (the tan-pullback precondition).** Of 9,775 parametric trig/hyperbolic entries, 6,585
  (6,546 Rubi-elementary) are one-form pullbacks: a single affine argument, `x` only inside the
  trig functions, integer powers (6,572 trig, 13 hyperbolic). Excluded: non-integer powers 1,380,
  `x` outside the trig functions 1,065, nonlinear argument 661, several affine forms 82, no trig
  head 2. This sizes option (c) (a separate tan-pullback stage over ℚ(c)(t), no exp run).

**Upper bound.** S2b's checked path admits 2,032 entries today; a complete Lean producer could
raise that by up to 1,929, and the 485 timeouts are undetermined. These are upper bounds: S2b
answers an admitted entry only if its exp step is decided.

### G.6 The algebraic case's witness-finding in Lean (the lead's addendum, 2026-11-21)

**The requirement.** The algebraic case's completeness requires its witness-finding in Lean:
integral bases, places, Hermite reduction on curves, log parts via Riemann–Roch, the torsion
search, **as total functions with completeness proved**, as the transcendental core already does
(P11b's steps compute their own sub-answers; a refusal there is a proved `notElementary` or a
cited question, never "the producer gave up"). **Python/PARI producers may remain only as optional
accelerators whose output is checked, never as the source of the completeness claim.** So for
each witness kind the Lean side needs: a total function computing the witness, its correctness
(the checker accepts its output), and its completeness (if a witness exists, it finds one;
otherwise its failure proves non-existence).

**Provenance audit** (`main` at `53a1a962`; which witnesses come from where):

| witness | used by (Lean checker) | produced today by | Lean computation today |
|---|---|---|---|
| Hermite reduction on `y² = P` and superelliptic curves (curve part, Bézout pairs) | `rischHyp` (ADR 0011), `rischSup` (0019) | `scripts/hyp_frontend.py`, `sup_frontend.py`, `sq_frontend.py` (SymPy) | checks only |
| residues, residue divisors, `u` with `div u = m·E` (log parts) | `rischHypB`/`HypK` (0013/0015), `rischTor` (0020), `rischJac` (0023) | `hyp_log_producer.py`, `hyp_k_producer.py`, `tor_producer.py`, `jac_producer.py` (SymPy; linear algebra over places) | checks the residue data; **the torsion step is computed in Lean**: ADR 0023's `torsionOrder`/`searchJac` (bounded search), made complete for genus 2–3 hyperelliptic by ADR 0027 (`stepK_complete`) |
| integral bases (orders), p-maximality certificates | GC (ADR 0025: `checkMax`) | `scripts/gc/maxcert.py`, `prodP.py` (SymPy/PARI) | checks only |
| places over a point (Puiseux / ideal factorization), the base place's Eisenstein witness | GC (0025, 0032 amendment B) | `scripts/gc/places.py`, `prodP.py`, `prod32.py` | checks only |
| `L(D)` bases, divisors, reduced representatives (Riemann–Roch) | GC (ADR 0029) | `scripts/gc/rr.py` | checks only (the certified-basis checker) |
| log parts on general curves (residues over ℚ and number fields, root sums) | GI5a/GI5b (ADRs 0035, 0043) | `scripts/gc/prod5b.py` (**PARI/GP**), `rt_roots.py` (PARI), `rt_front.py`: **hint-assisted**, every log/root term read from Rubi's antiderivative (§G.6a) | checks only |
| torsion on general curves (genus ≥ 2, not hyperelliptic) | — | — | none (the caveat below) |
| parametrizations (genus 0) | G0/G0K/G0-F (ADRs 0009, 0031) | `g0q_frontend.py`, `g0k_frontend.py`, `g0f_producer.py` (SymPy) | checks only |
| the integral itself, from Rubi's antiderivative (**hint-assisted**) | M2-I (`integrateK`, ADRs 0018/0021): checks `G′ = f`; `integrateC` (ADR 0026): `G` and `x₀` | the corpus runners pass Rubi's answer (`trig_bq` also takes the field `d` from it) | checks only; no search |

So apart from the hyperelliptic torsion step (ADRs 0023, 0027), **every algebraic witness comes from an
untrusted producer**, and three routes depend on a hint, Rubi's antiderivative: M2-I's
certificate path, `integrateC`, and GI5b's log parts on general curves (§G.6a).

**Estimate of the layer** (*our guess*, raw Lean lines, calibrated on the checkers it would sit
beside: GC 9.2k, GCInt 5.8k, GCInt5/5b 3.9k, JacK 20.4k for the genus 2–3 torsion test with its
search; S1's ~2× on composition proofs applied to the completeness arguments):

| part | content | raw lines |
|---|---|---|
| L1 | polynomial factorization over ℚ and number fields in Lean (Zassenhaus/van Hoeij or LLL-based), with completeness (irreducible factors, all of them): places, residues and orders all need it | 5,000–12,000 |
| L2 | integral bases: Round 2 / Montes over `ℚ(x)[y]` (and number fields), output accepted by ADR 0025's `checkMax`, with maximality proved | 4,000–9,000 |
| L3 | places over every point (Puiseux expansions or prime-ideal factorization in the order) and the places at infinity | 2,500–6,000 |
| L4 | Hermite reduction on curves (Trager's, in the integral basis), total, with the reduced form's uniqueness | 1,500–3,500 |
| L5 | log parts via Riemann–Roch: residues and their ℚ-span (over number fields), the residue divisor, `L(D)` bases (ADR 0029's checker as the spec), the principal-divisor test, with completeness ("no `u` with `div u = m·E` for `m ≤ N`" proved) | 4,000–10,000 |
| L6 | the torsion search: superelliptic done (ADR 0027); general curves: Jacobian arithmetic by Riemann–Roch (Hess), good-prime reduction bounds, with completeness | 6,000–15,000 |
| L7 | genus-0 parametrization in Lean (the conic and its rational point; replaces the SymPy producer) | 1,500–4,000 |
| L8 | assembly: per-class totality theorems (`integrate_total_on` for hyperelliptic genus ≤ 3, superelliptic, general curves), conservativity with today's routes, the accelerators' "checked or ignored" wrapper | 3,000–7,000 |
| **total** | | **27,500–66,500 → × 1.2: 33,000–80,000** |

- **The largest risk is L1 and L6.** Factorization with completeness over number fields is a
  project of its own; Jacobian torsion on general curves is the second caveat below.
- **What stays in Python/PARI:** fast producers as accelerators, under §G.4: a run may try one,
  checks its output, and on failure (or with none) runs the Lean reference algorithm; the
  completeness theorem is about the Lean algorithm alone. The estimate is for the **reference
  versions**; efficient versions (§G.4.3) come later and are not in it.
- **This layer is new to §4.2's totals** (S0–S7: 55,000–109,000), which assumed producers.
- **ADR 0052's scoping report** (`~/scratch/scope-algcomplete/REPORT.md`, a separate session,
  2026-11-21) puts the **full algebraic theorem** at 65,000–160,000 calibrated lines. The two
  figures count different things: this table counts the witness-finding layer on top of today's
  checkers; ADR 0052's adds the `K`-generic refactor of the curve stack, irreducibility
  certificates over number fields, constant fields from the residues' splitting field, and the
  front end and headline theorem. **Where they differ, ADR 0052's figure is the one to plan with**
  (it is built from four audits and is the lead's working basis); this table is a cross-check.

### G.6a Cross-check with the producer provenance audit (2026-11-21)

`notes/research/producer-provenance.md` (on `main`, `3c6471e9`; the main session's audit, done
independently of the table above) asks a different question: whether each producer computes its
witnesses from the integrand alone (**hint-free**) or reads an external answer (**hint-assisted**).
The table above asks whether the witness is computed **in Lean**. The two axes are combined here.
I re-read the audit's citations that bear on a difference (`prod5b.py:63/74/204`,
`const_frontend.py:190–196`, `tor_producer.py:190`, `Risch/Jac/Defs.lean:232/248`); each holds.

**Agreements.**
- Hyperelliptic (Hyp/HypB/HypK), superelliptic (Sup), Sq, Tor, Jac, the genus-0 routes
  (G0-Q, G0K, G0X, G0-F) and stage P compute their witnesses from the integrand: hint-free, and
  untrusted Python (SymPy/PARI) in both documents. None has a Lean producer.
- The transcendental core and `integrateP` (`buildS` in Lean) are hint-free.
- M2-I (`integrateK`, 426 answers) certifies Rubi's antiderivative: hint-assisted in both.

**Differences, now corrected above.**
1. **Log parts on general curves are hint-assisted.** I listed `prod5b.py` as a PARI producer.
   The audit shows it reads every GI5a log term and GI5b root term, the remainder `g1` and the
   extra primes from Rubi's antiderivative, and refuses an entry when Rubi's answer has no log
   term. All 268 general-curve answers with a non-empty log part (234 integral, 34
   notElementary) rest on Rubi; the 567 hint-free ones (stage P) all have an empty log part.
   **So the repo has no hint-free producer of log parts on curves at all, in Python or Lean.** This
   makes L5 (log parts via Riemann–Roch) the step with no producer to port, not only no Lean one.
2. **`integrateC` (ADR 0026) is hint-assisted** (9 answers; `G` and `x₀` from Rubi). My table
   missed it.
3. **`trig_bq`'s constant field `d`** is read from Rubi's answer as well as the integrand (ADR
   0021). A field chosen from the answer is a hint even when the certificate is checked.
4. **Torsion on Tor's route is found in Python.** `tor_producer.py`'s `find_prime` (:190)
   chooses the prime; only JacK's `searchJac`/`torsionOrder` search in Lean. My row's "computed in
   Lean" holds for JacK (ADRs 0023, 0027), not for Tor (ADR 0020).

**What the audit adds that this section did not cover.**
- **Transcendental towers come from SymPy.** The explog and spec corpora's towers are SymPy's
  `DifferentialExtension` of the integrand (4 hand towers, 2 hand expressions); only
  `integrateExpr` and `integrateP` build their towers in Lean, and `buildS` is an untrusted
  producer whose refusals are not proofs (R2: 1,929 "no representation offered"). That is the
  lead's tower-builder stage (2026-11-21), which this section's L-table does not list:
  **"the transcendental core complete" (§G.2) means complete given a tower**, and the tower
  builder is what makes it complete from an expression.
- **Entry selection by Rubi's answer** (trig runners, G0 publication gates, parse failures in
  `run_hypcorpus.py`/`run_supcorpus.py`) does not supply witnesses but biases reach numbers.
  Under §G.1 (reach is a test) this does not affect any completeness claim.

**Effect on the estimate.** None on the totals: L5 already assumed a Lean producer from scratch,
and the tower builder is a transcendental item, outside the algebraic layer. ADR 0052's
65,000–160,000 remains the planning figure.

### G.7 Caveats

1. **Constant zero-testing (Richardson 1968).** Equality of constants built from `exp`, `log`
   and radicals is undecidable in general, and Risch's algorithm needs it. The project's
   completeness is relative to constant fields with **decidable equality given explicitly**: ℚ,
   number fields `NF P`, `ℚ(c₀…c_k)` (`FQ k`, the parameters as indeterminates). Transcendental
   constants (`π`, `log 2`, `e^{1/7}`) enter as parameters, so answers about them are conditional
   on their algebraic independence (S11, P-S9/P-S9A), and nothing is claimed about integrands
   whose constants cannot be put in such a field.
2. **Jacobian torsion for general curves.** Deciding whether a divisor class is torsion is
   effective (reduction at good primes bounds the order), but on general curves it needs Jacobian
   arithmetic and bounds the project does not have (L6); today only the hyperelliptic genus 2–3
   test is complete (ADR 0027). Until L6, totality on general curves of higher genus is open.
3. **Corpus reach is a test**, not the progress metric (G.1): reach numbers in ADRs measure
   coverage and find disagreements; the claim is the per-class theorem.

## 0. Bottom line

1. **The project already has the recursion.** v1's P11b steps (`stepLogW`, `stepExpR`,
   `Drv`/`drvs`) are written as "one step over a level plus callbacks into the level below".
   Their soundness lemmas take the callbacks' specs as hypotheses. What is missing:
   - **(a)** an abstract *level*: today a level is `Lvl n` over ℚ, with semantics in ADR 0005's
     `MO C n`;
   - **(b)** an *algebraic step* in the tower type: `StepK` has only `log`/`exp`;
   - **(c)** one answer and meaning discipline, in place of eleven entry points and four router
     layers.
2. **The interface has three layers** (§2.6; review M1):
   - **Bronstein's hypotheses.** Integration and the parametric Risch DE on every finite
     algebraic extension of `k` (B90 Thms 1–2, p.120, checked): O0, O2, O4.
   - **Derived services,** built generically from those: limited integration O3; μ/PLD O5.
   - **Non-differential assumptions on `k`:** `k` explicit and finitely generated over ℚ,
     arithmetic, factorization, integral bases, places, residues, divisors (O1, O7–O11).

   **The monomial test O6 is a separate prerequisite** (B90 p.171), not part of Thms 1–2.

   **O0 is a family indexed by presentations, not a field of the level** (review H4). It splits
   into:
   - **O0c,** constant extensions (cheap, partly exists);
   - **O0a,** non-constant extensions (curve levels, expensive).

   Both include **regularization**: the relative algebraic closure, certified, and the change of
   constant field.
3. **The composition theorem now covers the interface's answer shapes** (prototype
   `proto/Compose2.lean`: no `sorry`, axioms `[propext]`; review H2, L2, L3, L4). How it works:
   - every answer is **checked on both sides** and **Spec-typed** (a yes-certificate, a
     no-certificate, a basis with its completeness claim, a three-valued verdict);
   - a missing checked answer makes the run continue under the class's **pessimistic
     assumption**, and the question is **cited**;
   - **no oracle is trusted** anywhere;
   - flattening one level into another preserves soundness (`flatten_sound`), and
     implementations compose over any number of levels (`implSound_comp`).
4. **Rule 9c is not "by construction"** (review H3). What is proved:
   - the cited questions are a function of the program (computed from `f`) **and of the checked
     answers on its path** (`cited_congr`);
   - with **canonical** answers (the checker accepts at most one), they depend only on *which*
     questions were answered (`cited_invariant`).

   **The lead must decide** (§2.8) between canonical answers with the invariance lemma, and an
   explicit rule that cited questions may depend on `f` and on checked witnesses.
5. **`unknown` marks the formalization frontier, not open mathematics** (review M4). Every
   leaf question class is decidable in principle (§3):
   - GAP-1, the Risch DE on a curve over a non-constant base, is *large*: Puiseux expansions and
     μ, per B90 Part 3;
   - GAP-2, torsion over a function field, is *decidable by one good rational specialization*,
     given a torsion-injectivity lemma (review M2);
   - GAP-3–GAP-6 are unformalized or implementation-limited.

   An `unknown` names a question the library cannot yet decide, with a proved meaning.
6. **Radical steps simplify integration *on* the radical curve, not exp steps *above* it**
   (review H1).
   - B90 Prop. 2.15 (p.146) and (S_exp2) (p.152) diagonalize the algebraic-part systems. They
     become RDEs over `k[θ]` (log case) and **over `k`** (exp case), which v1's generic `Rde/`
     library solves.
   - This does not remove the Risch DE *on* the curve (GAP-1), which an exp monomial `e^η` above
     `K` needs. Exception: `η ∈ k(θ)`, where the Kummer basis diagonalizes the system.
7. **Recommended order** (§4):
   - **S1:** the abstract level, with `risch` as an instance (P10/P11a kept behind equality
     lemmas on verdicts);
   - **S2:** constants;
   - **S3:** algebraic steps over constants, behind one dispatcher;
   - **S5:** the first genuinely mixed target, integration on a genus-1 radical curve over `eˣ`,
     with an isotrivial class C1 and a non-isotrivial control C2 (N1);
   - then **S4, S6, S7.**

   *Our guess:* **S0–S5 35,000–70,000 Lean lines; S6–S7 another 20,000–40,000**. These should be
   widened at each stage's ADR (review L1; G5's scoping moved by ×6).

## 1. The picture

**Bronstein 1990**, p.120 (checked):
- **The setting.** `k` is a differential field of characteristic 0 containing `x` with `x′ = 1`,
  with constants `k_const`.
- **The two problems on `k`:**
  - *integration in finite terms*;
  - *the Risch equation problem*, which is parametric: given `f, g₁, …, g_m`, find
    `h₁, …, h_r ∈ k` and a linear system `A` over `k_const` with `z′ + fz = Σ cᵢgᵢ` iff
    `z = Σ dⱼhⱼ` and `(c, d)` satisfying `A`.
- **Theorems 1 and 2.** If both problems are solvable on every finite algebraic extension of `k`,
  then integration (Thm 1) and the Risch equation (Thm 2) are solvable on every finite algebraic
  extension of `k(θ)`, for `θ` an elementary monomial over `k`.

**Standing assumptions the theorems lean on** (review M1, H4; B90 pages as the review checked
them):
- `k` is finitely generated over ℚ (p.129: "the only infinite fields which we will encounter"),
  with an explicit transcendence basis of the constants (p.171);
- `θ` is a monomial, tested beforehand (p.171);
- the extension is made regular: `k` algebraically closed in `k(θ, y)` (p.130; listed among the
  sub-algorithms on p.171).

**The unit of recursion is a layer:** `K` is a finite algebraic extension of `k(θ)`, and `k` is
itself a layer. The induction is on the number of transcendental steps. Integration in a finite
algebraic extension `k(α)` is a call at transcendence degree lower than `K`'s, so the measure is
well founded. This is the same measure as `b1At`'s strong recursion (`B1/Recursion.lean:18`).

**One step, three kinds:**

| step over `k` | field | integrating there asks of `k` | today |
|---|---|---|---|
| monomial, log/exp | `k(θ)` | integration, parametric RDE (B90's hypotheses); limited integration, PLD (derived) | v1 over `ℚ(x)`-towers (`stepLogW`, `stepExpR`) |
| nonlinear monomial | `k(t)`, `Dt = αt + βtⁿ⁺¹` | an RDE in `k`; specials classified per family | ADR 0028 G0X, `k = ℚ(x)` |
| algebraic | `k(θ)[y]/(f)` | the above over finite algebraic extensions of `k`; regularization; integral bases of `k[θ]` in `K`; places and expansions over `k̄`; residues τ_p; principality and torsion of the curve `K/k` | only `k` = constants (Hyp…JacK, Sq, Sup, GC) |

**ADR 0028's nonlinear monomial** is an algebraic step (genus 0, `yⁿ = a·e^{qx} + b`) turned into
a monomial step by the change of generator `t = A^{−1/n}`. The interface admits general monomials,
with specials classified by a per-family proved lemma (`SpecialSupport`, `NLM/Defs.lean:50`).

## 2. Inventory and interface

### 2.1–2.5 Inventory

The inventory (transcendental core; algebraic steps over constants; general curves; constants;
reductions, routing, mixed and non-vacuity) is unchanged from v1. The review spot-checked 32
citations: 31 hit, and one was off by a few lines inside the cited range.

The tables are kept in `ARCHITECTURE-v1.md` §2.1–§2.5, and the four inventory reports are saved
verbatim beside this file. The facts the rest of v2 relies on:
- **The math library is level-agnostic:** `Monomial/`, `Rde/`, `Linear/`, `Frac.derivation`,
  `ChangeGen.lean`, NLM's generic layer, `constants_of_algebraic`.
- **The semantics and headlines are ℚ-only:** `Realization`, `MO`, `transfer_negative`, `runUW`
  and the headlines. There is no `RealizationK`.
- **ℚ-only residue in the step code:** `logs : List (ℚ × F)`, `RootSumG.R : Poly ℚ`,
  `intLimFrom`'s `ToRat` test for `c ∈ ℤ`, `solveSel (Rat.castHom _)`, and `baseRun`/`rdeBase`
  on `Frac ℚ`.
- **Every curve route is stated on a realization with `x′ = 1` and constant coefficients.** The
  general-curve computable layer is monomorphic in ℚ.
- **Routing is a fallback chain** of answer types (`Routed…Routed4`), each with its own `Holds`,
  `_base` and no-flip.
- **ADR 0030's model puts radicals only on top.**

**The inventory-A item, now checked** (review §6(1), lead). Does P11b alone carry totality on log
towers? *Yes, by reading the proofs (not compiled):*
- `stepLogW_total` (`P11b/Spec/RunWAll.lean:386`) has no log-below hypothesis.
- `runUW_total`'s non-log-below branch (`:452–463`) discharges it with lemmas that hold for any
  regular `T'`: `logStage_ne_err_any`, `ippLoop3_ne_err`, `drvs_li_total`, and `runUW_total` at
  `T'`.
- On a log tower, `PLDQ T` is empty: it needs `hb : T.stepAt j = .exp b`
  (`Run/Question.lean:88`). And `runUW_sound` gives `qs ≠ []` for every `undecided qs`. So a
  P11b-only run on log towers could never be `undecided`.
- **But the headlines** `risch_ne_unknown_of_logTower` and `risch_correct_logTower` go through
  `runX` (P10), and so does `runUW`'s dispatch on log towers (`P11b/Exec.lean:802–806`).

**Decision (lead):** keep P10/P11a behind **equality lemmas on verdicts, not on certificates.**
The two code paths may emit different (equally valid) certificates.

### 2.6 The interface a level must provide

`k` is a level: an executable field with its derivation as a value, and its meaning through
realizations. Kinds: **B** = Bronstein's hypothesis; **D** = derived from B generically;
**A** = an assumption on `k`, not differential; **P** = a prerequisite outside Thms 1–2.

| # | kind | obligation | answer (checked, Spec-typed) | who today, transcendental `k` | who today, curve `k` |
|---|---|---|---|---|---|
| O0c | B | **constant extensions** `k ⊗ ℚ(α)`, `α` algebraic over ℚ: for residues, RootSum and the log terms over `C̄k` (B90 pp.142, 146) | a level, on demand (§2.7) | `QF`, `BQ`, `NF` (ADRs 0012, 0021, 0033), at level 0 only | — |
| O0a | B | **non-constant finite extensions** `k(α)`: residue fields at places, and (E₀) problems "in `k̄`" (pp.140, 144–145) | a level, on demand | — | — |
| O0r | B | **regularization:** the relative algebraic closure `k′` of `k` in `K = k(θ)[y]/(f)`, certified (absolute irreducibility of `f` over `k′(θ)`, with a no-side), and the new constant field `C_{k′}`. O2's `cᵢ` and O4's constraint system then live over `C_{k′}` | `k′` + certificate / refusal | — | GI-S1 (absolute irreducibility over constants), ADR 0029 D-S10–12 (exact constant field `ℚ`) |
| O1 | A | arithmetic, normal form, zero test; **`k` finitely generated over ℚ with explicit constants** | exact | `Frac`, `DecidableEq` | `AdjoinRoot` over ℚ(x) |
| O2 | B | **integration in `k`:** `f = v′ + Σ cᵢ uᵢ′/uᵢ` | three-valued: Liouville certificate / refutation certificate / none | `runUW` (`down`) | Hyp chain, Sup, Sq, GC (0032): over constants only |
| O3 | D | limited integration, given `wᵢ` | Spec: solution or refutation | `Drv.li`, `liFromParam` (already derived from O4) | none |
| O4 | B | **parametric Risch DE** `z′ + fz = Σ cᵢgᵢ` | **basis + constraint system, with completeness** (`ParamRdeAns.Check` and `Spans`) | `Drv.param`, `rdeFromParam` | over constants: the `Lop`/`LopK` special case; general: none (GAP-1) |
| O5 | D | log-derivative / PLD, μ (B90 Defs 3.1–3.2, p.160: "computed by integrating") | three-valued | `logDeriv3`, `ElemOracleFam` (`combFam`, B1), QLog | none |
| O6 | P | **monomial (structure) test** for `log η`, `exp η` (B90 p.171) | regular / relation (⇒ `invalidTower`) / none | `stepCheckK`, `cc_tower` | T2 (bottom algebraic, planned), T3 (GAP-4) |
| O7 | A | factorization / irreducibility over `k` | certificate | `checkIrrQ`/`checkIrrZ` over ℚ only | — |
| O8 | A | integral basis of `k[θ]` in `K`, normal at ∞ | `MaxCert`-style over `k[θ]` | Round-2 theory generic; checkers ℚ-only | G1 over ℚ |
| O9 | A | places and expansions, coefficients algebraic over `k` (needs O0a) | `PlaceW`-style witnesses over `k(α)` | — | G2 over ℚ |
| O10 | A | residues τ_p (B90 Def. 2.3, p.135; at ∞ via (E₀), Def. 2.10, p.140) | computed; resultant identity (Prop. 2.6) | v1's residue criterion (monomial case) | GI3 over constants |
| O11 | A | **divisors over `k`:** principality, and torsion of `K/k` (pp.129–130, 141–142) | principal / not; torsion `(n, g)` / non-torsion certificate / none | — | ℚ: 0029; number fields: 0020/0023/0027; function fields: none (GAP-2) |

**Derived services are generic constructions,** not provider obligations (review M1).
`liFromParam` already builds O3 from O4. O5 is built from O2 over O0 extensions (B90's "computed
by integrating"; B1 is the existing instance). S0 states O3/O5 as theorems about generic
constructions over O0+O2+O4, so providers supply only B and A.

**Two observations that shape §4** (corrected per review H1):
- **Integration on a radical curve needs no Risch DE on the curve.**
  - For `yⁿ = a`, B90's systems diagonalize:
    - (S_log2) (Prop. 2.15, p.146): `Bᵢ′ + (Mᵢᵢ/E)·Bᵢ = Aᵢ/U` with `Bᵢ ∈ k[θ]`, plus one
      integration in `C̄k(θ)`;
    - (S_exp2) (p.152): `bᵢ = cᵢ′ + (mᵢᵢ/e − mη′)·cᵢ` with **`cᵢ ∈ k`**.
  - These are transcendental RDEs (over `k[θ]`, resp. over `k`), solved by the generic `Rde/`
    library given O0/O2/O4 of `k`.
  - The coefficient `Mᵢᵢ/E` is `(i/n)·a′/a − Dᵢ′/Dᵢ`, with `Dᵢ` the integral-basis denominators,
    not just `(i/n)·a′/a`.
  - This is the diagonalization ADR 0019's `y ↦ ζy` split exploits over constants.
- **It does not cover an exp monomial *above* the curve.**
  - Integrating in `K(e^η)` needs O4 *at the curve level* `K` (B90 Thm 2 for `K`). B90 p.171:
    Puiseux expansions are still required "in the solution of Risch's equation".
  - B91 §2 reduces `z′ + fz = g` on `K` to a first-order system over the base. In the Kummer
    basis the derivation matrix is diagonal, but multiplication by `f` is diagonal only when
    `f ∈ k(θ)`. So the shortcut holds for `η ∈ k(θ)`; for `η` involving `y` (e.g.
    `e^{√(θ³+θ+1)}`), GAP-1 stands.
- **O11 over a function field reduces to O11 over number fields by specialization** (§3, GAP-2).

### 2.7 Answers, meanings and composition (prototype P1 v2)

**One answer type per level:**
- `integral (c : Cert)`;
- `notElementary`;
- `invalidTower (w)`;
- `unknown (qs)`;
- `refused (r)`: characterized, and claims nothing.

**The meaning in a realization `R`:**
- `integral`: F3 style. The source value equals `certVal R c`; `HasElementaryIntegral` is a
  corollary.
- `notElementary`: `¬ HasElementaryIntegralAnyConstants`.
- `invalidTower`: the step is not a monomial. The witness is checked data, stated without `R`
  (§5).
- `unknown qs`: §5.

**The composition model** (`proto/Compose2.lean`, 266 lines, compiled with `lake env lean`; every
theorem below has axioms `[propext]`):
- **Question classes** `Problems = (Q, A q, Ok q a, chk, chk_sound, Pess q)`. `A q` is the
  Spec-typed answer, for example:
  - a yes-certificate or a no-certificate;
  - O4's basis with its completeness claim `Ok`;
  - a three-valued verdict.

  `Pess q` is the assumption a program continues under when no checked answer is available. For a
  yes/no question it is "no"; for O4 it is "no solution outside the span found".
- **Runs** are decision trees `Prog P R`. The driver re-checks every proposed answer
  (`stratOf`). **Cited** = the questions on the path with no checked answer. It is computable
  (review L2).
- **Theorems:**
  - `run_pos`: positive results hold whatever the oracle.
  - `run_sound_of_cited`: if `Pess` holds for every cited question, the result holds.
    **No oracle soundness is assumed** (review H2): every `no` the run relies on is a checked
    answer.
  - `run_sound_of_no_cited`: with nothing cited, the result holds outright.
  - `flatten_sound`: implementing level 1's questions by programs over level 0 (`Impl`, Spec-typed
    answers) preserves soundness.
  - `implSound_comp`: implementations compose (review L4). The reviewer proved the same in
    scratch (`Comp2.lean`); this is an independent proof.
  - `admissible_lift`: the shared lemma.
- **The contract is stated after re-checking** (review L3 confirms the v1 finding). An equivalent
  form adds a positive clause to `Impl` (every returned answer passes the upper checker).
- **Controls:** a toy class with a lying oracle. Its wrong verdict fails the checker, so the
  question is cited, not believed. An honest oracle cites nothing (`rfl`).
- **The leaf type** (review L4 caveat). Intermediate levels expose the leaf classes as
  pass-through questions, so the bottom class `P₀` is the **sum of all leaf classes over all
  levels, including O0's on-demand levels**: a dependent type indexed by level presentations.
  S0 must design it.

**What it is, and is not** (review §6(2), lead's decision).
- **It is the specification layer.** Concrete runs (P11b's `runUW` and its successors) are
  **refinements**. A run records its trace (questions asked, answers used), and a refinement
  lemma states that the trace is a path of the `Prog` the spec assigns to `f`.
- **`Prog` is not adopted as the executable representation.** Reasons:
  - re-execution of `impl` at each `ask`, with no sharing;
  - unknown kernel cost of closure-based trees under `decide +kernel`;
  - H3.
- **Pilot, done (v2.1; `pilot/Pilot.lean`, `pilot/PILOT.md`).** `stepLogW`'s spec is
  re-expressed in this model:
  - the question classes `li`/`down` with Spec-typed answers, checked by recomputation of the
    verified lower procedures;
  - the tree `stepLogWProg`;
  - **`eval_eq`:** for any checked strategy admissible on its path, the tree's result *equals*
    `stepLogW` with callbacks from the strategy;
  - **`stepLogWProg_sound : SoundProg …`,** derived from the unchanged `stepLogW_sound`.
  
  It compiles with no `sorry` and standard axioms, in 364 lines (271 step-specific), about an hour
  and about ten compile iterations.
  - **Friction:** proof engineering only. `stepLogW`'s body is type-correct only up to
    `Lvl (n+1) = Frac (Lvl n)` and the `Derivation ℤ` instance diamond, so `rw`/`simp` motives
    fail on goals containing it. Workaround: named continuations, `delta`, `generalize`, `cases`,
    `rfl`.
  - **S0's stop trigger (pilot > 2× the step's current spec) is narrowly exceeded,** at about
    2.2× (271 lines against about 125). Part of that is one-time cost. *For the lead.*
  - **Multi-level** (citing the lower level's leaf `PLDQ`s) needs the lower level as a tree too:
    S1's work, estimated at 2,000–3,500 lines for P11b's about 10 bodies.

### 2.8 Rule 9c: what holds, and the decision it needs (review H3)

**The problem.** `Prog.ask q k` passes the checked answer to `k`, so later and cited questions may
depend on *which* checked witness came back. B90 itself leaves such choices free:
- a basis of a parametric RDE's solution space;
- `wᵢ` "up to multiplication by an element of `C̄k`" (p.142, "any choice will do");
- "any solution" of (S) (p.145).

This is the failure mode of ADR 0005 P11.14–15 (review 3): cited questions chosen, not computed.

**Proved in `Compose2.lean`:**
- `cited_congr`: cited questions are a function of the program (computed from `f`) and of the
  checked answers on its path;
- `cited_invariant`: if the class's checker is **canonical** (accepts at most one answer per
  question), the cited list depends only on *which* questions were answered.

  "Which questions were answered" depends on the oracle's power. That is inherent: a stronger
  oracle answers more.

**Options for the lead's sign-off:**
- **(a) Canonical answers everywhere, with the invariance lemma.** O4 bases in reduced row-echelon
  form over the constants, normalized log parts, normalized `wᵢ` (monic, content-free). Then
  rule 9c holds as written: cited questions are computed from `f`.
  - Cost: a canonical form, and a uniqueness lemma, per answer type. Some choices (a basis of
    `L(D)`, a solution of (S)) need a normal form that the producers must emit and the checkers
    must verify.
- **(b) An explicit, signed-off rule:** cited questions may depend on `f` **and on checked
  answers**, and `integrate_cited` (§5) states that dependence. The provenance bodies (CLAUDE.md,
  P11b) still fix which sub-problems are passed down.
- **Decided (lead, 2026-11-15):**
  - **option (b) is the general rule.** Cited questions may depend on `f` and on checked answers,
    and statements say so;
  - **(a), canonical witnesses, is required for any statement claiming completeness or an
    `unknown`-iff.**

  The proposed CLAUDE.md text is in `RULE-9C-AMENDMENT.md`, for sign-off. The pilot found that a
  checker which *recomputes a verified lower procedure* is canonical automatically
  (`pilot/PILOT.md` §3). So (a) costs a normal form only where the level below is a producer with
  a checker.
- *(v2's recommendation, kept for the record:)* **(b) as the general rule, with (a) wherever a canonical form is cheap**
  (O4's RREF bases, normalized log parts), so that most citations are witness-independent in
  fact. The type system cannot enforce either; the provenance-body sign-off stays.

### 2.9 Non-vacuity per level (prototype P2 v2)

The review's M3 fixes are in `proto/LevelSem2.lean`. It holds statement shapes only, with three
intended `sorry`s; it type-checks.
- **Extensions are differential `C`-algebra maps** (`DiffHom`), so negatives can be transported.
- **Every branch is in the statement.** `AlgStep.realize_branch`: any root `r` of `ρ f`, in any
  differential extension generated by it, gives a realization with `y ↦ r`.
  `AlgStep.exists_branch` states existence separately.
- **The monomial step carries its shape:** `emb_deriv`, the log/exp form, transcendence,
  generation, and regularity as "new constants come from old constants".
- `Lev` has `CharZero`.

*Our reading:* `realize_branch` follows from the unique derivation on a finite extension
(`Differential.uniqueDifferentialAlgebraFiniteDimensional`) plus `constants_of_algebraic`.
`MonoStep.extends` follows from ADR 0005's `MO`.

**Non-vacuity of a tower** = O6 at each monomial step, and O7/O0r (irreducibility, regularization)
at each algebraic step. This also removes ADR 0030's radicals-on-top limitation. *Formal, not
analytic*, as ADR 0030 records.

## 3. The formalization frontier: leaf question classes and their `unknown`s

Each leaf is a **question class** with a meaning (`Ok`, `Pess`), a checker, and a partial
procedure. A missing answer is cited, and `run_sound_of_cited` gives the meaning. **None of these
is open mathematics in the decidable-in-principle sense** (review M4). They are what the library
cannot decide *yet*.

There are **six classes** (GAP-1–GAP-6). GAP-7 (Puiseux) is not a class: it is witness work
inside O9.

| gap | where | status (per the sources) | the leaf class (`Ok` / `Pess`) | decided today / planned |
|---|---|---|---|---|
| **GAP-1** Risch DE on a curve over a non-constant base | exp monomial above a curve level (O4 at `K`) | **algorithm exists:** B90 Part 3 (Puiseux + μ). B91 p.245 calls the expansions at ∞ "the last *computational* bottleneck". Large | `RdeCurve(K, f, g)`: Spec answer = basis + completeness | over constants: B91 Thm 2 route (its proof is in a report the A-report did not check). `η ∈ k(θ)` over a Kummer step: diagonal (§2.6). Else `unknown` |
| **GAP-2** torsion over a function field | log part of an algebraic step over a transcendental level (Prop. 2.13) | **decidable** (below) | `Torsion(K/k, D)`: `(n, g)` / non-torsion certificate | specialization (prototyped for genus 1, §3.1); the torsion-injectivity lemma unformalized |
| **GAP-3** torsion over number fields outside the decided classes | GAP-2's base case; general curves | **decidable in principle:** B90 p.130's two-prime algorithm (Props 1.16–1.17, cited by B90); implementation-limited | `Torsion(K/ℚ(α), D)` | decided: genus 2–3 odd degree (0027); certificates: genus 1 cubic (0020), odd degree (0023); G5 deferred |
| **GAP-4** structure theorems with algebraic steps | O6 above an algebraic step | **known:** Risch 1979 (cited at B90 p.171); Bronstein SI-I Thm 9.3.1 (global proof, per the mixed-case B-report); unformalized | `Regular(step)`: realization-independent (the relation is checked data) | T2 (bottom; 1–2 weeks planned); above exp/log: `unknown` |
| **GAP-5** μ / PLD at special places | exp case of an algebraic step (B90 Defs 3.1–3.2) | reduces to integration over extensions (B90's "computed by integrating"; B1 is the transcendental instance) | `PLD(k, α, η)` | over transcendental `k`: B1/QLog; over curve levels: `unknown` |
| **GAP-6** constants | transcendental constants (ADR 0026) | undecidable only under an *analytic* meaning (Richardson). B90 p.171 assumes an explicit transcendence basis, under which the formal zero test decides | `ConstZero(c)` **in the formal model** (realization-independent); the analytic reading is a separate, weaker meaning | ADR 0026's specialization meaning, `integral` only |

**Realization-independence** (review M4, M5.4). §5's `unknown` clause needs `q.Holds` independent
of the realization. GAP-4's relation and GAP-6's formal zero test are stated in the tower's own
data, so they are. GAP-6's analytic reading is not, and stays out of the leaf classes.

### 3.1 GAP-2 in detail (review M2; decision-3 spike `ceaa5eb`, `spec/REPORT.md`)

**The setting.** `K = k(θ, y)` is a curve over `k = ℚ(x)`, and `D` is a degree-0 divisor built
from the τ_p.

**Specialization `x ↦ x₀ ∈ ℚ` is admissible when** (the review's list, completed):
1. `x₀` is not a pole of the curve's coefficients or of `D`'s data, and `D`'s support is integral
   at `x₀`;
2. **`f(x₀, θ, y)` is absolutely irreducible.** The special fibre is integral, so the Gauss
   valuation extends and `g` can be scaled to a unit;
3. **the genus is preserved** (B90 p.129's good reduction: same genus, `K̃` regular over `k̃`).
   - For a short Weierstrass cubic, 2–3 are `disc(x₀) ≠ 0`.
   - In general they need more than G1's integral-basis checker: ramification or δ-invariant
     data (Deuring's reduction theory, *unverified*);
4. **above ℚ(x)** (`k = ℚ(x, θ₁, …)`), **every** transcendental is specialized, each with 1–3.

"`D`'s support specializes to distinct points" is *not* needed for soundness (v1 listed it; the
review corrects this).

**Decision with one good `x₀`** (review M2):
- **`D₀` non-torsion ⇒ `D` non-torsion.**
  - This needs only **lemma S**: specialization is a homomorphism on degree-0 divisors sending
    `(g)` to `(g₀)`.
  - The certificate for `D₀` is an existing type (ADR 0020/0023/0027).
- **`D₀` of order `m` ⇒ (`D` torsion iff `mD` principal over `k`).**
  - This needs **lemma I**: torsion injects under good reduction in residue characteristic 0 (a
    formal-group argument; B90 Prop. 1.17's analogue).
  - "`mD` principal" is an O11 question over `k` (`L(D)` over ℚ(x), or Cantor over ℚ(x)).
- **A good `x₀` that certifies always exists** (Néron/Silverman specialization theorems,
  *unverified*). MZ Thm 1.1's case (b) concerns non-rational parameters (`c ∈ C(ℂ)`), not
  rational `x₀`. v1 misread it as leaving GAP-2 open.
- **So GAP-2 is decidable.** Its residual `unknown` is lemma I's formalization plus GAP-3 at `D₀`.
  - Without lemma I, the prototype's dovetailing (the certificate against a torsion witness `n`
    over ℚ(x)) still terminates for genus 1. It needs Mazur's bound (*unverified*) for that, and
    only for termination, not soundness.
  - B90 p.130 also mentions Davenport's Gauss–Manin route for transcendental `k`.

**Isotriviality** (review M2):
- **C1 (§4.4), `P ∈ ℚ[θ]`, is isotrivial.** `K/k` is the constant curve `E ⊗ ℚ(x)`, and
  `Pic⁰ = E(ℚ̄(c))`: rational maps `ℙ¹ → E` are constant. Every `k`-rational class is constant,
  and every admissible `x₀` is injective. **C1 exercises none of GAP-2's machinery:** its
  `x`-dependent divisors depend on `x` only up to linear equivalence (M6's `y − x` is
  principal).
- **The decision-3 spike's families** (run before the review):
  - **FA, FB and N1 are non-isotrivial.** For `y² = t³ + at + b`, `j = 1728·4a³/(4a³ + 27b²)`.
    FA: `a = −1`, `b = x²` gives `j = −6912/(27x⁴ − 4)`, non-constant; FB likewise.
  - FT (`a = 0`) is isotrivial (`j = 0`).
  - So **C2 := N1's class** (`y² = θ³ − θ + x²`, `x` in the radicand) is the non-isotrivial
    control the review asks for.
  - The spike checked conditions 1–3 for cubics (`disc(x₀) ≠ 0`, denominators), certified FA's
    and FB's points, found their torsion fibres exactly (FA: `x₀ = 0`; FB: `x₀ = −1, 0, 1`), and
    rejected 20 forgeries.

**Item (i): C1's isotrivial reduction** (v2.1; `spec/isotrivial.py`, exit 0, `ALL OK`).
- **The mechanism.** For a constant curve, a `k`-rational divisor `D = (u, v)` (Mumford, over
  ℚ(x)) is linearly equivalent to `(Q₀) − (O)` with `Q₀ ∈ E(ℚ)`.
- **The certificate:** `Q₀` and `g = A + B·y` over `ℚ(x)[t]`. Checks c1–c6:
  - c1: a constant curve;
  - c2: a valid Mumford pair;
  - c3: `Q₀` rational and on `E`;
  - c4: `N(g) = c·u·(t − t₀)`;
  - c5: `g` vanishes on `D`;
  - c6: `g` vanishes at `−Q₀`.
- **What it gives:** **an exact linear equivalence checked over `k`**. Torsion of `D` *is* torsion
  of `Q₀`, decided by ADR 0020's machinery unchanged. **No specialization, no lemma S, no lemma
  I.**
- **Examples:**
  - E1: a non-torsion class, `Q₀ = (0, −1)` on `y² = t³ + t + 1`, certified by an ADR 0020-type
    `(p, m) = (3, 4)`;
  - E2: a torsion class of order 2 on `y² = t³ + 1`;
  - E3: the C2 curve `y² = t³ − t + x²`, refused by both producer and checker. The third point is
    `(−1, x)`, not constant, so C2 goes by specialization.
- **Controls:**
  - 10 forgeries rejected, each at the check it targets;
  - 2 scope refusals: a non-squarefree `u`, and an overlap of `t₀` with `u`'s roots. Each is a
    true class refused by a simplification, and is labelled as such.
- **Not prototyped:** `deg u > 2` (Cantor steps).

**Item (iii): lemma I** (v2.1; `spec/LEMMA-I.md`).
- **Source:** Silverman AEC Prop. VII.3.1 (printed p.192, read in the text layer). Over `K`
  complete with a discrete valuation and perfect residue field, `E₁(K)` has no `m`-torsion for `m`
  prime to the residue characteristic, and with good reduction `E(K)[m]` injects. At `x = x₀` the
  residue field is ℚ, so every `m` qualifies.
- **Route:** generalize the project's own elementary `kernel_torsion_free` (`Tor/Kernel.lean`,
  640 lines, norms only) from `ℚ_[p]` to an ultrametric normed field in which integers have norm
  1. In residue characteristic 0 its no-torsion step becomes immediate.
- **Main unknown:** a norm on ℚ(x) at a finite place. Mathlib has
  `IsDedekindDomain.HeightOneSpectrum.valuation`, `adicCompletion` and `Valued.toNormedField`
  (needs `Valuation.RankOne`), all `#check`ed.
- **Estimates:** genus 1, 1,600–4,300 lines (I1–I4, shared with lemma S); genus ≥ 2, 1,500–3,000
  more.
- **Recommendation:** for S5's first milestone, C1 by the isotrivial reduction and C2 by lemma S
  plus the dovetail (sound; termination not claimed). Lemma I comes second, and is required before
  any GAP-2 totality or `unknown`-iff.

## 4. Staged plan

### 4.1 Principles

- **Conservative at every stage.** Existing entry points become instances, with equality lemmas
  on **verdicts**. Each comes with a tested conservativity guard (checklist item 11).
- **Headlines unchanged.** The generic theorems are new statements, each signed off.
- **Signed-off provenance bodies are reused.** Generalizing their types is a definition change
  and needs sign-off.
- **One ADR per stage; merge at milestones** (rule 12).

### 4.2 The stages

| stage | content | instances | estimate (Lean lines, *our guess*) | stop triggers |
|---|---|---|---|---|
| **S0** | ADR: the interface (O0c/O0a/O0r as families indexed by presentations; O1–O11 with kinds B/D/A/P), `Real`, answer type and meaning, the composition spec (P1 v2), the leaf-class sum type, rule-9c decision (§2.8); **the one-level pilot on `stepLogW`** | — | ADR 2–3 weeks; 1,500–3,000 | the pilot's proof effort over 2× the step's current spec; the leaf sum type not expressible without universe or termination problems |
| **S1** | transcendental core over an abstract level: `RealizationK`/`MO` over `TowerK`; questions indexed by level; P11b steps lifted; P10/P11a behind verdict-equality lemmas; concrete runs refining the spec via traces | `risch` | 5,000–10,000 | `risch`'s verdicts not provably equal without changing a signed-off body; > 10% timing regression |
| **S2** | constants: the ℚ-only residue (`logs : ℚ × F`, `RootSumG`, `intLimFrom`, `solveSel`) generalized to `ConstCoords` fields; O0c on demand; `NF P` (ADR 0033 N4); **scope note (the lead, 2026-11-17): the constants stage should also admit purely transcendental constant fields `ℚ(c₁, …, cₖ)` as levels, for a later ADR's conditional `notElementary` under stated algebraic independence of the constants (ADR 0026's new follow-up; ADR 0034 §6.1)** | `risch` over `QF d`, `NF P`; M2-I as a yes-checker | 2,500–5,000 | `intLimFrom`'s ℤ-test needs a new decision over `K`; kernel tests over 300 s |
| **S3** | algebraic step over constants: `AlgStep`, `Real`, `realize_branch`; one dispatcher replacing `Routed…Routed4`; O0r over constants (GI-S1, D-S10–12) | Hyp chain, Sq, Sup, G0/G0K/G0-F (re-presentations), GC (0032) | 3,000–6,000 | any flip; a conservativity guard fails; ADR 0030's model not derivable |
| **S5** | **integration on a radical curve over a transcendental level** (the first genuinely mixed target): Hermite over `k[θ]` in the radical integral basis (B90 p.128), τ_p, (S_log2)/(S_exp2); **principality and torsion over ℚ(x)**: Cantor or `L(D)` over ℚ(x) (review M6); GAP-2's specialization (lemma S; lemma I or the dovetail); **C1 via its isotrivial reduction** (constant representative, then ADR 0020 unchanged) and **C2** (non-isotrivial) | ADR 0028 G0X (genus 0), ADR 0010 (`x`-free) as controls | 13,000–26,000 (8–15k core + 3–6k GAP-2 + 2–5k divisor arithmetic over ℚ(x)) | §4.4 |
| **S4** | monomials above a curve over constants (shape (b); B91's `e^{x√(x³+1)}`): O3–O5 at a curve level over constants (B91 Thm 2; Davenport 1984), T2 | G0's bottom-radical inputs | 10,000–19,000 (incl. T2 1–2k) | B91 Thm 2's proof (in a report the A-report did not check) not reconstructible; T2's triggers |
| **S6** | general algebraic steps over transcendental levels: GC re-parametrized over `K[t]`; O0a; Puiseux witnesses over `k(α)`; GAP-1's class (and its decided cases) | GC over constants | 15,000–30,000 | the GC refactor over 1.5× its estimate; Round 2 over `k[θ]` needs gcds in the checker |
| **S7** | structure theorems with algebraic steps (T3: Risch 1979, Bronstein SI-I Thm 9.3.1 global route, or Rothstein–Caviness); the top-level theorem (§5) | `checkTower`/`checkTowerK` | 5,000–10,000 | the global route needs Kähler differentials beyond Mathlib |

**Totals** (review L1, recomputed from the rows):
- **S0–S5:** 1.5–3 + 5–10 + 2.5–5 + 3–6 + 13–26 + 10–19 = **35,000–69,000**;
- **S6–S7:** **20,000–40,000**.

Calibration: ADR 0023 built 8,947 lines against an estimate of 8,250–16,150, but G5's scoping
moved ×6. **Widen these ranges at each stage's ADR, do not narrow them.**
**Composition proofs (the lead, 2026-11-17):** later stages' estimates should apply a factor of
about **2×** to composition proofs (assembling per-implementation obligations into an interface
instance, refinement through the composed implementation, per-tree invariance arguments). In S1
(ADR 0036 §12.12–§12.13) that work ran at about twice its estimates, and triggers 9 and 10 were
raised to 13,000 and 7,400 for it. Also in ADR 0034 §6.1.

**Dependencies:**
- S1 → S2 → S3 (refactoring with conservativity), then **S5** (needs S2 for the log part's
  algebraic constants, review M6);
- S4 after S3;
- S6 needs ADR 0032's build and the GC refactor;
- S7 can start after S1 (T2 is 1–2 weeks).

### 4.3 What ADR 0032 should expose, and what happened

**Sent as facts to `wt-jacobian-ef`** (owner of GI1–GI4, branch `gc-gi2`). Its reply, as facts:
- items **(2)** (the per-place residue lemma separate from "pole-free ⇒ constant") and **(6)**
  (uses of `x′ = 1` in named lemmas) are planned, consistent with the lead's separate instruction
  to prefer base-agnostic interfaces in GI2;
- **(3)** (`Key` over `K[X]` for any field) belongs to GI4, not started;
- **(1)** (`checkDeriv` against a supplied derivation), **(4)** (constant field = `K`) and
  **(5)** (`GReal` as a generic `Real`) touch signed-off text (GI-D1, ADR 0029 D-S10–12, GReal),
  and it is not changing them.

**The review** (§6(4)) recommends items 1, 2 and 6 now. Item 1 needs the lead's sign-off of a
GI-D1 change before GI2's build reaches `checkDeriv`'s users. *For the lead.*

### 4.4 The first genuinely mixed target: integration on genus-1 radical curves over `eˣ`

**Classes:**
- **C1 (isotrivial):** `k = ℚ(x)`, `θ = eˣ`, `y² = P(θ)` with `P ∈ ℚ[θ]` squarefree of degree 3
  or 4, not a polynomial in `θᵐ` (`m > 1`). Integrand in `K`, with `x` anywhere.
  - Divisor questions reduce to the constant curve: take the constant representative, then use
    ADR 0020 unchanged.
- **C2 (non-isotrivial control):** `y² = P(x, θ)` with `j` non-constant. First member: N1's curve
  `θ³ − θ + x²`.

**Scope (review H1, M6):** integration *on* the curve (B90 Thm 1). **Monomials above the curve
are out of S5's acceptance set.**

| id | `F` / integrand | expected | exercises | in S5's acceptance set |
|---|---|---|---|---|
| M1 | `F = x·y` (C1, `P = θ³ + θ + 1`) | `integral` | algebraic part with `x` present: (S_exp2) over `k` | yes |
| M2 | `F = log(y + θ + 1)` | `integral` | log part, divisor over ℚ | yes |
| M3 | `F = x·log(y + 1)` | `integral` | **a log monomial above the curve:** limited integration at the curve level (O3 over `K`) | **no** (S4 territory) |
| M4 | `∫ √(e^{3x}+eˣ+1) dx` | `notElementary` | `x`-free control: `(0,1)` has infinite order (Nagell–Lutz, now **asserted**, with a negative control) | yes |
| M6 | `F = log(y − x)` | `integral` | log part with an `x`-dependent but principal divisor (C1: isotrivial) | yes |
| M7 | `F = x²·y + log(y − x)` | `integral` | M1 + M6 | yes |
| M5 | `∫ x·√(e^{3x}+eˣ+1) dx` | candidate `notElementary`, **unconfirmed** | the special place `θ = 0` | no (until confirmed) |
| **N1** | `∫ x·eˣ/(2(eˣ−1)√(e^{3x}−eˣ+x²)) dx` (C2) | `notElementary`, **argued** (B90 Props 2.13/2.24; four caveats in `spec/REPORT.md` §5) | τ = ±½ at the `x`-dependent places `(1, ±x)`; class `2Q`, `Q = (1, x)` non-torsion by specialization `(x₀, p, m) = (−2, 3, 7)` | yes, once the caveats are discharged |
| **N2** | `(1/6)·log((y−x)/(y+x))` on `y² = (θ−1)³ + x²` | `integral` | the same residues at a 3-torsion `Q` (isotrivial, `j = 0`) | yes |

**Shape (c)'s 16 Rubi entries are not yet checked to lie in C1 or C2** (review M6). Classifying
them, including isotriviality, is S5's first scripted task. The reach trigger below depends on it.

**S5's stop triggers:**
1. Reach through the Lean entry point below 60% of the in-class shape-(c) entries (count fixed
   once classified);
2. any flip against M4, ADR 0010 or ADR 0028;
3. lemma S over 3,000 lines, or needing more than the cubic/`disc` conditions for genus 1;
4. the radical integral basis over `k[θ]` needs gcds in the checker;
5. a cap exceeded.

**S5 is not expected to retire GAP-1** (lead, review §6(5)).

## 5. The top-level theorem (sketch, corrected per review M5)

```lean
theorem integrate_sound (T : ETower) (f : T.top.E) {C L : Type} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real T.top C L) :
    match integrate T f with
    | .integral c     => R.ρ f = certVal R c     -- F3; algebraic constants read through R (cf. ADR 0012)
    | .notElementary  => ¬ HasElementaryIntegralAnyConstants L (R.ρ f)
    | .invalidTower _ => False                   -- no realization exists over IsAlgClosed C (stated without R)
    | .unknown qs     => (∀ q ∈ qs, q.Pess) → ¬ HasElementaryIntegralAnyConstants L (R.ρ f)
    | .refused _      => True                    -- claims nothing; characterized by `integrate_refused_iff`

/-- The iff analogue of `risch_unknown_iff` (decision needed: keep it as a headline or not). -/
theorem integrate_unknown_iff (T f qs) (h : integrate T f = .unknown qs) :
    (∃ R, HasElementaryIntegral …) ↔ integrateWith (truthful on qs) T f = .integral _

/-- Non-vacuity, every branch: each checked tower has realizations over every such `C`, and each
root of each algebraic step's polynomial extends a realization (`realize_branch`). -/
theorem integrate_nonvacuous …

/-- Provenance (rule 9c, §2.8): the cited questions are those the spec program for `(T, f)` leaves
unanswered on the path fixed by the run's checked answers (option (b)); with canonical answers
(option (a)), independent of which checked answers were chosen. -/
theorem integrate_cited (T f) : integrate T f = .unknown qs →
    qs = cited (traceOracle T f) (spec T f) ∧ ∀ q ∈ qs, q.IsLeaf

/-- Completeness on a checkable class: `Decided` is a decidable predicate on (T, f). -/
theorem integrate_ne_unknown (T f) (h : decidedB T f = true) : ∀ qs, integrate T f ≠ .unknown qs
```

**Notes:**
- `invalidTower`'s clause is `False` under a realization, i.e. "no realization exists". The
  witness's own check, a new constant in the tower's data, is a separate statement. A path whose
  negative came from an undecided structure question cites that question, and its `unknown` falls
  under the `unknown` clause.
- `q.Pess` is realization-independent for every leaf class (§3).
- `IsLeaf` is not trivial: it is membership in the leaf sum type of §2.7, which also contains
  O0's on-demand levels.

**The definitions a reader must trust:**
1. `ETower`, its executable levels and derivations (including the algebraic step's, with
   regularization);
2. `Real` (every branch);
3. `HasElementaryIntegral`, `HasElementaryIntegralAnyConstants`, `ElementaryTower`;
4. `certVal`, with the convention for algebraic constants;
5. **each leaf class's `Ok` and `Pess`**: the meaning of an `unknown` and of every checked answer.
   With H2's fix, no oracle's soundness is trusted, only these definitions and the checkers'
   proved soundness;
6. the front end, if stated from expressions (ADR 0008's `ExpLog`, `toETower`);
7. the provenance bodies, and the rule-9c decision (§2.8).

## 6. Decisions

**Taken by the lead on the review** (v2):
1. **S1 scope.** P10/P11a stay behind equality lemmas, on verdicts. The inventory-A item is
   checked in §2.1–2.5: P11b alone would carry totality and never-`unknown` on log towers, but
   the headlines go through `runX`.
2. **The composition model is the specification layer.** Concrete runs refine it through recorded
   traces. Pilot: `stepLogW`, **done** (§2.7).
3. **The GAP-2 spike is rescoped:**
   - (i) **the isotrivial reduction for C1: done** (`spec/isotrivial.py`, §3.1);
   - (ii) **a non-isotrivial example: done in part** (`ceaa5eb`);
   - (iii) **the lemma-I scoping note: done** (`spec/LEMMA-I.md`, §3.1).
4. **S5 first,** without expecting it to retire GAP-1; M3-type tests are out of its acceptance
   set.

**Taken by the lead on v2** (2026-11-15):
5. **Rule 9c:** option (b) as the general rule; (a), canonical witnesses, required for any
   completeness or `unknown`-iff statement. Recorded in §2.8. The CLAUDE.md amendment is proposed
   in `RULE-9C-AMENDMENT.md`, **for sign-off**; it includes an unaudited item on v1's
   `risch_unknown_iff`.
6. **`integrate_unknown_iff` is a headline goal,** planned with canonical witnesses from the
   start, not blocking early stages. §5's iff sketch is a goal; S0's ADR states which answer
   types are canonical.
7. **ADR 0032's item 1 is deferred** to one amendment at S3/S4.

**Open for the lead:**
- the rule-9c amendment's sign-off, and the audit it asks for;
- S0's pilot trigger (2.2× against 2×; §2.7).

## 7. What was done for v2

- **Review note.** REPORT.md copied verbatim into `notes/reviews/2026-11-15-arch-spike.md`.
- **Provenance check:**
  - the reviewer was a top-level session (`f3dc0b59-…`, project `-home-claude-risch`; records'
    `isSidechain` ∈ {absent, `false`});
  - one tool call wrote REPORT.md (a `Write` at 2026-11-15T22:38:04.930Z);
  - the replay equals the file;
  - the final message (22:39:09.839Z, 22,781 characters) contains the file;
  - sha256 `26b5a902…48feca6`;
  - script: `~/scratch/arch/prov/prov_arch.py`, ADR 0032's `prov32.py` with the paths changed.
- **`proto/Compose2.lean`.** Compiled with `lake env lean`, no `sorry`. `#print axioms`:
  `flatten_sound`, `implSound_comp`, `run_sound_of_cited` and `cited_invariant` each depend on
  `[propext]`. Two `rfl` toy controls pass.
- **`proto/LevelSem2.lean`.** Statement shapes; three intended `sorry` warnings.
- **`tests/mixed_cases.py`.** M4's Nagell–Lutz check is now asserted, with a negative control
  (`(0,1)` on `y² = t³ + 1` is 3-torsion and its double is integral). `ALL OK`.
- **The inventory-A item.** Read in `P11b/Exec.lean:802–806`, `P11b/Spec/RunWAll.lean:386–463`
  and `Run/Question.lean:88`; not compiled.
- **Not done:**
  - the rescoped GAP-2 items (i) and (iii);
  - the `stepLogW` pilot;
  - classifying shape (c)'s 16 entries;
  - re-reading B90 pp.146/152 myself: H1's formulas are the review's, checked against the PDF
    by the reviewer.

## 8. Files

- `ARCHITECTURE.md` (this file, v2) and `ARCHITECTURE-v1.md` (v1 as reviewed, plus its GAP-2
  update).
- `inventory-*.md`: the four inventory reports, verbatim.
- `proto/`:
  - `Compose2.lean`: P1 v2;
  - `LevelSem2.lean`: P2 v2;
  - `Compose.lean`, `LevelSem.lean`: v1, superseded;
  - `Smoke.lean`.
- `tests/mixed_cases.py`.
- `RULE-9C-AMENDMENT.md`: the proposed CLAUDE.md text (v2.1), for sign-off.
- `pilot/`: `Pilot.lean` (the `stepLogW` pilot), `PILOT.md` (its report), `build.log` (v2.1).
- `spec/` (v2.1 additions): `isotrivial.py` (+ `.out`), `LEMMA-I.md`, `ChecksI.lean` (the `#check`s).
- `spec/`: the decision-3 spike (`REPORT.md`, `speccert.py`, `run_all.py`, `torsion_fibres.py`,
  `nonelem.py`, with outputs).

## 9. Review findings → changes

| finding | change in v2 |
|---|---|
| H1 | §0.6, §2.6 "two observations", §3 GAP-1 row, §4.4 scope and M3 moved out: the radical shortcut is for integration *on* the curve. (S_exp2) is over `k`; `Mᵢᵢ/E` includes the basis denominators; exp above the curve is GAP-1 unless `η ∈ k(θ)` |
| H2 | `Compose2.lean`: Spec-typed checked answers (`A`, `Ok`, `chk`, `Pess`), re-checked in `stratOf`, cited = no checked answer; `OracleSound` removed; §2.7 |
| H3 | §2.8: `cited_congr`, `cited_invariant` (proved); options (a)/(b) for sign-off, recommendation; §5 `integrate_cited` states the dependence |
| H4 | §0.2, §2.6: O0c / O0a / O0r, families indexed by presentations, on demand; regularization and constant-field change in the interface |
| M1 | §2.6 kinds B/D/A/P; derived services as generic constructions; "`k` finitely generated over ℚ, explicit constants" in O1; O6 a separate prerequisite |
| M2 | §3.1: admissibility conditions listed; one good `x₀` decides given lemmas S and I; MZ misreading corrected; C1 isotrivial, C2/N1 the non-isotrivial control; all transcendentals specialized above ℚ(x) |
| M3 | `LevelSem2.lean`: `DiffHom`, every branch in the statement, the monomial step's shape and regularity, `CharZero` |
| M4 | §0.5, §3: six classes (GAP-7 is witness work), status per source, "formalization frontier", realization-independent `Pess` |
| M5 | §5: iff analogue (decision), `refused` and `invalidTower` clauses, `integrate_cited` with the dependence, `IsLeaf` non-trivial, `nonvacuous` every branch, the algebraic-constants convention, `Decided` checkable, the trust list |
| M6 | §4.2 S5 row: divisor arithmetic over ℚ(x), the S2 dependency; §4.4: M3 out of scope, shape (c) classification first, the reach trigger relative |
| L1 | §4.2 totals recomputed from the rows; widen, do not narrow |
| L2 | (S_exp2) over `k`; `cited` computable; Nagell–Lutz asserted |
| L3 | §2.7: the positive-clause alternative noted |
| L4 | `implSound_comp` proved; the leaf sum type in §2.7 and S0 |

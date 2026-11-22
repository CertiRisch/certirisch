# Review note: integrator architecture spike (independent; 2026-11-15)

The independent review of the integrator-architecture spike (`ARCHITECTURE.md` and prototypes at
`38f2d5c`, branch `spike/integrator-architecture`), run as a top-level session briefed by the lead.
For a top-level review, REPORT.md is the canonical copy (CLAUDE.md rule 10). It is copied below
verbatim between the two `---` separators. The provenance check and the resolutions (ARCHITECTURE.md
v2) follow the copy.

---
# Review: integrator architecture spike (ARCHITECTURE.md at 38f2d5c)

Independent review, read-only (CLAUDE.md rules 6 and 10). Reviewed: ARCHITECTURE.md, `proto/Compose.lean`, `proto/LevelSem.lean`, `proto/Smoke.lean`, `tests/mixed_cases.py` and the four inventory reports (only spot-checked), all on `spike/integrator-architecture` at `38f2d5c`, in a detached worktree at `~/scratch/wt-review-arch`. I did not write the document.

## What I ran

- `git worktree add --detach ~/scratch/wt-review-arch 38f2d5c`, then symlinked `.lake/packages` from the shared checkout.
- `lake env lean …/proto/Compose.lean`: compiles. The `#print axioms` output matches §2.7: `flatten_sound` [propext]; `run_sound_of_cited` [propext, Classical.choice, Quot.sound]; `run_pos` [propext].
- `lake env lean …/proto/LevelSem.lean`: two `sorry` warnings (lines 52, 64), as the document says.
- A scratch extension, `~/scratch/review-arch/Comp2.lean`, made outside the repo. It proves `implSound_iff` (`ImplSound` is `SoundProg` for a per-question spec) and `implSound_comp` (iterated flattening preserves `ImplSound`). Axioms: [propext]. See finding L4.
- I spot-checked 32 of the file:line citations in §2 by grep at ±3 lines. 31 hit. `DifferentialAlgebra/Elementary.lean:45` is off by a few lines, but the definitions are in the cited range 39–59.
- Read in the PDFs: Bronstein 1990 (B90), text layer with formulas checked against layout, printed pp. 119–120, 129–130, 141–147, 152, 171–172. Bronstein 1991 (B91), whole paper (pp. 241–245; the text layer was used). Masser–Zannier 2020 (MZ) pp. 227–232.
- I did not read ADR texts in full. I relied on CLAUDE.md's summaries of rule 9c and of ADR 0005 P11.14–P11.15. I did not run `lake build` (no library change is involved). Citations below marked *unverified* were not checked against a PDF.

## Findings, by severity

### H1. Claim 3(a) is over-extended: radical steps remove the RDE from *integration on the curve*, not the RDE *on the curve* (GAP-1)
B90 Prop. 2.15 (p.146) and (S_exp2) (p.152) diagonalize the algebraic-part systems when y is an nth root. They apply to **Theorem 1**, integrating *in* K = k(θ)(y):
- (S_log2) gives Bᵢ′ + (Mᵢᵢ/E)Bᵢ = Aᵢ/U with Bᵢ ∈ k[θ], plus one integration in C̄k(θ);
- (S_exp2) gives bᵢ = cᵢ′ + (mᵢᵢ/e − mη′)cᵢ with cᵢ ∈ **k**, not k(θ). §4.4 says ℚ(x)(θ), which is wrong.

GAP-1 is a different problem: O4 *at the curve level*, which arises when an exp monomial e^η sits **above** K (Theorem 2 for K). B90 p.171 says plainly: "While we still require them [Puiseux expansions] in the solution of Risch's equation". Future item (iii) on p.172 asks for "a rational algorithm for solving the Risch equation".

B91 §2 reduces z′ + fz = g on K to a first-order *system* over the base field. With a Kummer basis yⁱ, the derivation matrix is diagonal, but multiplication by f is diagonal only when **f lies in the base k(θ)**. So the cell in GAP-1's row, "Kummer/radical steps: no RDE on the curve needed", holds only for e^η with η ∈ k(θ). For η involving y (e.g. e^{√(θ³+θ+1)}) the system is coupled, and GAP-1 stands.

Consequences:
- §0.5's "one reduction removes most of the feared gap" overstates. The reduction helps integration on radical curves (S5's scope). It does nothing for exp-over-curve (S4 over a non-constant base, and S6).
- Smaller point: the O4 "special form" in §2.6, `z′ + (j/n)(a′/a)z = g`, ignores the integral-basis denominators. The coefficient is Mᵢᵢ/E, i.e. (i/n)a′/a − Dᵢ′/Dᵢ, and the unknowns are in k[θ].

### H2. Compose.lean's model cannot express the interface it is meant to compose, and its `no` is unchecked
`Problems` has only yes-witnesses. `Ans.no` carries nothing, and `run_sound_of_cited` takes `OracleSound O` (every `no` is true) as a **trusted hypothesis**.

The project's negative answers are themselves checked certificates: inconsistency vectors, non-torsion certificates (`kernel_torsion_free`, `kernel_padic`), refutations. Rule 9c lists "checked oracle answers" among the witnesses. In the model these become unchecked trust, discharged only by proving each leaf oracle sound as a function.

Separately, `Impl P₀ P₁ := q → Prog P₀ (Option (W q))` admits only answers of the form "a witness or nothing". O4's answer is a basis plus a constraint system, *complete*: `Spans` is a no-other-solutions claim. O2's answer is three-valued with a certificate on each side. Neither fits without encoding completeness as further questions ("is there a solution outside span(w)?"), and those questions depend on a witness (H3).

So `flatten_sound` is correct for the toy model (see Q2 below), but §0.3's "answers compose by one generic theorem" is not yet shown for O0–O11.

**Fix:** add `NW q` and `checkNo` to `Problems`, re-check both sides in `stratOf`, and let `cited` be exactly the questions where neither side checked. Then `OracleSound` is provable by construction and drops out of the headline. Generalize the answer of an `Impl` to a `Spec`-typed result.

### H3. "Rule 9c holds by construction" (§0.3, §2.7) is not what the prototype proves
`Prog.ask q k` passes the oracle's witness to the continuation `k`, so later questions, and therefore cited questions, may depend on **which** checked witness the oracle chose. Nothing in `Prog` stops a program from asking a question built from data other than `f` either (a parameter, a hint). What is proved is only `cited ⊆ path`, which holds for any trace-based reporting.

This is exactly the failure mode of review 3 / ADR 0005 P11.14–15: cited questions that are chosen, not computed. A producer can steer which sub-problem gets cited by its choice of witness: a basis of a parametric RDE solution space, a choice of wᵢ "up to multiplication by an element of C̄k" (B90 p.142, "any choice will do"), a choice of solution of (S) ("any solution", p.145).

What the statement needs, one of:
- (a) witnesses whose downstream questions are canonical, e.g. normalized bases, with a lemma that the cited set is invariant under the choice of checked witness; or
- (b) an explicit, signed-off decision that cited questions may depend on f *and on checked witnesses*, with `integrate_cited` stating that dependence.

The provenance-body sign-off (CLAUDE.md, P11b) exists because the type system cannot enforce this. §2.7's "what the generic form does not give" should say so as well.

### H4. O0 as formulated is too weak, and not constructible as a recursive Lean structure
B90's hypothesis "on any finite algebraic extension of k" (p.120) is used in three ways:
1. **Making the extension regular:** "we will also assume that k is algebraically closed in k(θ, y)" (p.130). "Making an extension regular" is listed among the required sub-algorithms on p.171. The level must *find* the relative algebraic closure k′ of k in K and *certify* that k′ is algebraically closed in K (absolute irreducibility over k′(θ)), which is a completeness claim with a `no` side. The constant field also changes (Ck, Lemma 1.10), and O2's cᵢ and O4's constraint system live over the **new** constant field. O0's "for α given by an irreducibility certificate, the level k(α)" provides none of this.
2. Constant extensions C̄k for the log terms vⱼ (p.142, p.146).
3. (E0) problems "in k̄" at places (pp.140, 144–145).

**Lean shape:** "a level … with the same obligations" as a field of the level structure (`ext : Cert → Level`) cannot be instantiated for ℚ(x) by a terminating definition (the tree is infinite). State O0 as a **family indexed by presentations**: `∀ A : AlgPresentation k, LevelOps A`, or an on-demand question class whose failure yields `refused`/`unknown`.

**Split:**
- O0c, constant extensions: needed by every step for residues and RootSum; cheap; partly exists (`QF`, `BQ`, `NF`).
- O0a, non-constant extensions: curve levels, needed only for relative algebraic closure and non-constant residue fields; expensive (S6).

The recursion measure (transcendence degree) is fine, since integration in k(α) is a call at lower transcendence degree than K.

### M1. O0–O11 is a superset of B90's hypotheses; the document should separate the three kinds
Theorems 1–2 (p.120, checked) assume only **integration and the parametric Risch equation on every finite algebraic extension of k**, i.e. O0 + O2 + O4. The rest falls into three kinds:
- **Derived from those** inside B90:
  - O3, limited integration: (E0) problems are integrations "of the form w + c log η", pp.144–145;
  - O5 (μ, Defs 3.1–3.2, "computed by integrating", per the document).
- **Not differential at all**, assumed of k: O1 and O7–O11. B90 needs k explicit and **finitely generated over ℚ** (p.129: "these are the only infinite fields which we will encounter"). This hypothesis, together with an explicit transcendence basis for the constants (p.171), is what makes torsion decidable. O1 should state it.
- **Not part of Theorems 1–2 at all:** O6. B90 takes θ to be a monomial and lists the monomial test as a separate prerequisite (p.171, "Another problem that needs to be solved prior to using an integration algorithm…").

Why it matters: if S0 makes every level *provide* O3/O5/O6, providers are over-specified. Derived services should be generic constructions over O0+O2+O4 (as `liFromParam` already is). Nothing in B90's two theorems is missing from the list apart from H4's regularization and constant-field items.

### M2. GAP-2 (claim 3(b)): sound as stated, the "open" part is a misreading, and C1 does not exercise it
**Soundness.** "D₀ non-torsion ⇒ D non-torsion" is correct whenever specialization is a homomorphism on degree-0 divisors that sends (g) to (g₀). If nD = (g), then nD₀ = (g₀).

The conditions on x₀ ∈ ℚ, which the document should list completely:
- x₀ is not a pole of the curve's coefficients or of D's data, and D's support is integral at x₀;
- f(x₀, θ, y) is absolutely irreducible, so the special fibre is integral and the Gauss-valuation scaling works;
- the genus is preserved (B90's own definition of good reduction, p.129: same genus and K̃ regular over k̃; Deuring's reduction theory, *unverified*).

Notes on those conditions:
- "D's support specializes to distinct points" is not needed for soundness.
- Certifying genus preservation needs more than G1's integral-basis checker: ramification or δ-invariant data.
- For levels above ℚ(x) (k = ℚ(x, θ₁, …)), *every* transcendental must be specialized. §3 says "or a level above it" but gives only x ↦ x₀.

**"What is open" is not open.** MZ Thm 1.1 (p.229, checked) counts c ∈ C(ℂ): all complex (algebraic) parameters, of unbounded degree. Its case (b)'s "infinitely many c" says nothing about **rational** x₀. For x₀ ∈ ℚ, Néron's and Silverman's specialization theorems (*unverified*; not in `sources/`) give injectivity of specialization outside a thin set (with trace zero: outside a set of bounded height, hence finitely many rational x₀). So a non-torsion D always has a certifying rational x₀.

Moreover, torsion injects under good reduction in residue characteristic 0. So **one** good x₀ decides both directions: D₀ non-torsion ⇒ D non-torsion; D₀ of order m ⇒ D torsion iff mD is principal.

GAP-2 is therefore decidable. Its residual `unknown` is a *formalization* gap (the torsion-injectivity lemma, a formal-group argument) plus GAP-3 at D₀. B90 p.130 also mentions Davenport's Gauss–Manin route for transcendental k (reduces the transcendence degree).

**C1 is isotrivial.** In C1, P ∈ ℚ[θ], so K/k is the constant elliptic curve E ⊗ ℚ(x). Then Pic⁰ ≅ E(ℚ̄(c)(x)) = E(ℚ̄(c)), because rational maps from ℙ¹ to E are constant. Every k-rational divisor class is constant, and specialization at any admissible x₀ is injective.

The "x-dependent non-torsion residue divisor" that S5 plans to build first can only depend on x up to linear equivalence (M6's `y − x` is principal). C1 is therefore a fine first target, but it validates **none** of GAP-2's general machinery. A non-isotrivial control is needed (x in the radicand's coefficients). That is where MZ-type families live.

### M3. LevelSem shapes do not state what §2.7 says they state
- `AlgStep.extends` and `monoStep_extends` conclude `∃ L′ R′ ι` with `ι : L →+* L′` a bare ring hom. Nothing says ι commutes with the derivations or with `algebraMap C`, so "an extension of the realization over the same C" is not expressed. Transporting negatives along ι needs a differential C-algebra map.
- "For *each* root (each branch)" is in the docstring but not in the statement (∃, not ∀ over the roots of ρ f).
- `monoStep_extends` has no `emb_deriv` hypothesis and no monomial hypothesis (transcendence, Dθ of log/exp shape). `Regular`'s `kconst : Set k.E` is unconstrained, so with `emb` surjective and `kconst = univ` it is trivially true.
- `Lev` has no `CharZero`, though it is implied by a realization.

As probes these are fine, but they should not be promoted to S0 in this form.

### M4. The gap classes: counts, "proved meanings", and what is actually open
- §0.4 says four leaf question classes; §3 lists seven gaps. GAP-7 (Puiseux) has no question (its leaf cell is "—"): it is computational, as the document itself says.
- No class has a proved `unknown` meaning. Only the generic `run_sound_of_cited` over an abstract `Holds` is proved, conditional on `OracleSound` (H2) and on `SoundProg` of programs that do not exist yet.
- `Holds` for GAP-6 (formal vs analytic zero), and arguably GAP-4, depends on the realization. That is incompatible with a realization-independent `q.Holds` in §5's `unknown` clause.

Open mathematics, per the sources:

| gap | status |
|---|---|
| GAP-1 | Algorithm exists: B90 Part 3 (Puiseux + μ). B91 p.245 calls the expansions at ∞ "the last *computational* bottleneck". Large, not open |
| GAP-2 | Decidable (M2) |
| GAP-3 | Decidable in principle (B90 p.130's two-prime algorithm, using Props 1.16–1.17); implementation-limited |
| GAP-4 | Known: Risch's 1979 structure theorem covers elementary extensions (cited at B90 p.171); unformalized |
| GAP-5 | B90 Defs 3.1–3.2; reduces to integration over extensions |
| GAP-6 | Undecidable only under an *analytic* meaning (Richardson). B90 p.171 sidesteps it with an explicit transcendence basis |

So nothing on the list is open mathematics in the decidable-in-principle sense. "Open" should read "unformalized/large". This changes how `unknown` should be presented: as a formalization frontier, not a mathematical one.

### M5. §5's top-level sketch: what would block or weaken the eventual statement
1. **No `unknown`-iff/completeness analogue.** v1 has `risch_unknown_iff`; the sketch has only `integrate_ne_unknown` on `Decided`. The `unknown` clause, as written, is strictly weaker than today's headline shape. That is acceptable only if it is decided explicitly.
2. **`unknown` only covers a downgraded `notElementary`.** Nothing covers a path whose negative was `invalidTower`. `refused` is in the answer type (§2.7) but missing from the `match`.
3. **`integrate_cited` is trivially true** unless `trace T f` is a function of `T, f` alone, or the witness dependence is stated (H3). `q.IsLeaf` is trivial if P₀ is defined as the leaves.
4. **`invalidTower w => w.Holds R`** with `R` in hand: if no realization exists, the honest clause is `False`/no-realization, stated without `R`.
5. **`integrate_nonvacuous` drops "every branch"**, as in M3.
6. **Algebraic constants in certificates** (RootSum over ℚ̄) need a stated convention for embedding them into C (cf. ADR 0012's both-signs reading) inside `certVal`.
7. **`Decided` must be decidable or checkable**, or `integrate_ne_unknown` cannot be applied to a concrete input.
8. The trust list (item 5) should add each leaf oracle's `no`-side soundness, unless H2's fix is adopted.

### M6. S5's scoping omits pieces C1 needs
- **Principality and torsion over k = ℚ(x).** D's support lies at points with θ algebraic over ℚ(x) (M6). Either Mumford/Cantor arithmetic over ℚ(x) (ADR 0020/0023 generalized from `QF d` to ℚ(x)), or `L(D)` over ℚ(x) (ADR 0029 is ℚ-only). Neither is in S5's row. For isotrivial C1, the cheap route is: reduce the class to its constant representative, then use ADR 0020 unchanged (M2).
- **Algebraic constants in the step code.** The log part needs constants beyond ℚ (`logs : ℚ × F`), so S5 depends on S2, not only S1.
- **M3 in §4.4's table.** `x·log(y+1)` needs limited integration *at the curve level* (O3 over K), which is S4 territory.
- **No confirmed `notElementary` case with x present.** There is none (acknowledged). M5 is unconfirmed.
- **Shape (c)'s 16 Rubi entries.** Nothing checks that they lie in C1 (or in an isotrivial subclass). The stop trigger "<10 of 16" depends on it.

### L1. Estimates do not add up
- The stage rows give S0–S5 = 30,500–60,000 lines (S0 1–2k, S1 4–9k, S2 2.5–5k, S3 3–6k, S4 9–17k, S5 11–21k). §0.6 and §4.2 say 25,000–50,000.
- §0.6 says S6–S7 is "another 25,000–50,000"; §4.2 says 20,000–40,000 (the rows give 20–40k).
- Given the calibration points the document cites (G5's ×6 rescoping), widen the ranges, not narrow them.

### L2. Small corrections
- (S_exp2) is over k, not ℚ(x)(θ) (H1).
- `cited` is `noncomputable` via `classical`, though `citedQ` is decidable by matching. The executable run must output it, so make it computable.
- `mixed_cases.py` prints the Nagell–Lutz check for M4 (2·(0,1) = (1/4, −9/8); I re-derived it and it is correct) but does not assert it, so `ALL OK` does not cover the only `notElementary` row.

### L3. The "finding from the prototype" is correct
Re-checking is necessary: without it, `lift` is not `Checked`, and the naive contract leaves rejected witnesses uncovered. An equivalent and arguably more natural form is to give `impl` a positive-clause obligation (every returned witness passes `P₁.check`) as well as the negative one.

### L4. The tower induction is asserted, not proved, but it holds
§2.7's "induction on the tower gives: every `unknown` at the top cites only leaf questions" has no lemma in `Compose.lean`.

It follows: `ImplSound impl ↔ ∀ q, SoundProg (implSpec q) (impl q)` with `implSpec q := ⟨fun _ => True, fun o => recheck q o = none → ¬Holds q⟩`. Hence `implSound_comp : ImplSound i01 → ImplSound i12 → ImplSound (flatten i01 ∘ i12)` by `flatten_sound`. Both are proved in my scratch `Comp2.lean`; axioms [propext].

Caveat: intermediate levels must expose the leaf classes as pass-through questions, so P₀ is the **sum** of all leaf classes over all levels, including O0's dynamically created levels. That makes `Q` a large dependent type indexed by level presentations; plan for it in S0.

## Answers to the six questions

**1. O0–O11 against B90 Thms 1–2.**
- Correct as a list of *services*. It is a superset of the theorems' hypotheses (M1).
- Missing: relative algebraic closure / regularization, the constant field of each extension, and "k finitely generated over ℚ with explicit constants" (H4, M1).
- O0 is the right *idea*, but the wrong formulation: on-demand and indexed by presentation, split into constant and non-constant extensions, with a certified algebraic-closure step (H4).

**2. `flatten_sound`.**
- What is proved: it compiles with standard axioms, and it correctly proves that soundness is preserved under one flattening in the toy model. Iterated flattening also holds (L4). The recheck finding is correct (L3).
- What is not proved:
  - that `no` answers are checked (H2);
  - that the interface's real answer types fit the model (H2);
  - that cited questions are "computed from f" in rule 9c's sense: only `cited ⊆ path` is proved (H3).

**3(a). Radical steps.**
- True for integration on the radical curve: B90 p.146 (Prop. 2.15) and p.152, re-read.
- False as applied to GAP-1, the RDE *on* the curve for exp steps above it, unless the exponent lies in k(θ) (H1).

**3(b). Specialization.**
- Sound: specialized non-torsion implies generic non-torsion, at x₀ of good reduction with the conditions listed in M2.
- Not open: with torsion-injectivity in residue characteristic 0, one good rational x₀ decides; Néron/Silverman (*unverified*) guarantee one exists. MZ's case (b) concerns non-rational c.
- C1 is isotrivial and does not test any of this (M2).

**4. The leaf classes.** Six are question classes; GAP-7 is not. None has a proved meaning beyond the generic conditional theorem. None is open mathematics in the decidable-in-principle sense; GAP-6 is open only under analytic semantics (M4).

**5. The plan.**
- The order S1→S2→S3 is sound.
- S5 needs S2 and arithmetic over ℚ(x) not listed in its row (M6).
- The estimates are internally inconsistent (L1).
- The C1 target is reasonable but isotrivial; add a non-isotrivial control.
- Blockers for the eventual statement: H3 (provenance) and the iff/refused/branch items in M5.

**6. §6 decisions.**
- **(1) S1 scope.** First check the unverified inventory-A item (whether P11b alone carries totality on log towers); it decides the option. Until then, keep P10/P11a behind equality lemmas. Retiring them moves a headline proof.
- **(2) Run representation.** Do **not** adopt `Prog` as the executable run representation now. Adopt its *semantics* (`Checked`, `AdmissibleOn`, `SoundProg`, `ImplSound`, `implSound_comp`) as the specification layer, and prove that concrete runs refine it through a recorded trace.
  - Reasons: H2 (unchecked `no`, answer types), H3 (witness-dependent questions), re-execution of `impl` at every `ask` with no sharing, and unknown cost of kernel evaluation of closure-based trees in `decide +kernel` tests.
  - Revisit after a one-level pilot: re-express `stepLogW`'s spec in the extended model (yes and no witnesses, `Spec`-typed answers) and measure the proof effort.
- **(3) GAP-2 spike.** Yes, but rescope it: (i) the isotrivial reduction for C1, which is exact and cheap; (ii) one non-isotrivial example, with the good-reduction conditions of M2 checked; (iii) a scoping note on the torsion-injectivity lemma.
- **(4) ADR 0032 now.** Yes for items 1, 2 and 6 of §4.3 (derivation as a value, separate per-place residue condition, isolated uses of x′ = 1). They are cheap before the build and expensive after. Items 3–5 can wait for S3.
- **(5) S4 vs S5.** S5 first is right *for integration on radical curves*. Given H1, do not expect S5 to retire GAP-1, and keep M3-type tests (monomials above the curve) out of S5's acceptance set.
---

## Provenance check (2026-11-15)

- **The reviewer was a top-level session,** `f3dc0b59-35bb-49ec-859e-c56a8e2ba8fd` (project
  `-home-claude-risch`, cwd `/home/claude/risch`). It is not a sub-agent: every transcript record
  has `isSidechain` absent or `false`.
- **Checked by script** (`~/scratch/arch/prov/prov_arch.py`, ADR 0032's `prov32.py` with the paths
  changed):
  - **One tool call writes `~/scratch/review-arch/REPORT.md`:** a `Write` at
    2026-11-15T22:38:04.930Z.
  - Replaying it gives the file exactly (`replayed == file: True`).
  - The session's final message (22:39:09.839Z, 22,781 characters) contains the file
    (whitespace-normalized).
- **The copy above is the file:** the text between the first two `---` separators is identical to
  REPORT.md (sha256 `26b5a9025c5ad887f125b9fbe9ffdcbc26a504b382dcd54d419cc0b3b48feca6`; checked by script when this note was written).
- **No repo changes by the reviewer:** the report says so. Its detached worktree
  `~/scratch/wt-review-arch` is no longer listed by `git worktree list`. Its scratch files
  (`Comp2.lean`, the PDF text layers) stay in `~/scratch/review-arch/`.

## Resolutions (ARCHITECTURE.md v2, 2026-11-15; the lead's brief)

The finding-by-finding table is `ARCHITECTURE.md` v2 §9. In short:

| finding | resolution |
|---|---|
| **H1** | The radical shortcut is narrowed to integration *on* radical curves. (S_exp2) is over `k`. Exp steps above a curve stay GAP-1 unless `η ∈ k(θ)`. M3 is moved out of S5's acceptance set |
| **H2** | `proto/Compose2.lean`: Spec-typed answers checked on both sides (`A`, `Ok`, `chk`, `Pess`), re-checked in `stratOf`; cited = questions with no checked answer; no trusted oracle. Axioms `[propext]` |
| **H3** | `cited_congr` and `cited_invariant` proved. Options (a) canonical answers + invariance and (b) an explicit signed-off dependence on checked answers, for the lead's sign-off; recommended (b) with (a) where cheap |
| **H4** | O0 split into O0c / O0a / O0r (regularization, constant-field change), families indexed by presentations, on demand |
| **M1** | Obligations classified B/D/A/P; derived services as generic constructions; "`k` finitely generated over ℚ, explicit constants" in O1; O6 a separate prerequisite |
| **M2** | Admissibility conditions listed; one good `x₀` decides given lemmas S and I; the MZ misreading corrected; C1 isotrivial; C2 (N1, `j` non-constant) the non-isotrivial control; GAP-2 spike rescoped (i)–(iii) |
| **M3** | `proto/LevelSem2.lean`: `DiffHom`, every branch in the statement, the monomial step's shape and regularity, `CharZero` |
| **M4** | Six leaf classes; status per source; `unknown` presented as the formalization frontier |
| **M5** | §5 corrected: iff analogue as a decision, `refused`/`invalidTower` clauses, `integrate_cited` with the dependence, every branch, constants convention, checkable `Decided`, trust list |
| **M6** | S5 row: divisor arithmetic over ℚ(x), the S2 dependency; shape (c) classification first; relative reach trigger |
| **L1** | Totals recomputed from the rows (S0–S5 35–69k; S6–S7 20–40k) |
| **L2** | (S_exp2) over `k`; `cited` computable; `mixed_cases.py` asserts Nagell–Lutz, with a negative control |
| **L3** | Noted (positive-clause alternative) |
| **L4** | `implSound_comp` proved (independently of the reviewer's `Comp2.lean`); the leaf sum type planned for S0 |

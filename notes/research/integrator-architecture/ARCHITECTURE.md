# One recursive integrator for all elementary towers: an architecture

> **Design spike, not a signed-off plan** (branch `spike/integrator-architecture`, from `main` at
> `2e73482`; started 2026-11-15). It is read-only on the library: no change under `Risch/`, `Test/`
> or `scripts/`, and no merge. Every definition it proposes needs the lead's sign-off through an ADR
> (CLAUDE.md, "Definitions need human sign-off"), and every estimate is *our guess*.
>
> **Marking conventions.** *Our reading* marks this spike's interpretation. *Unverified* marks a
> citation not checked against the PDF. Printed page numbers are used throughout. Lean names were
> found by grep at the cited file and line (by me or by the inventory agents, §8); they were not
> re-`#check`ed.

## 0. Bottom line

1. **The project already has the recursion, three times over.** v1's P11b steps (`stepLogW`,
   `stepExpR`, `Drv`/`drvs`) are written as "one step over a level plus callbacks into the level
   below". Their soundness lemmas have the shape "callback specs ⇒ step spec". What is missing is
   not the recursion. It is:
   - **(a)** an abstract *level* (today a level is `Lvl n` over ℚ, with semantics in ADR 0005's
     model `MO C n`);
   - **(b)** an *algebraic step* in the tower type (`StepK` has only `log` and `exp`);
   - **(c)** one answer and meaning discipline in place of today's eleven entry points and four
     router layers.
2. **The interface is Bronstein 1990's two theorems, made checkable** (p.120, checked in the PDF).
   To integrate over `k(θ)` and its finite algebraic extensions, a level `k` must answer:
   - integration and the parametric Risch equation, over `k` *and over its finite algebraic
     extensions*;
   - log-derivative and structure questions;
   - for algebraic steps: places, integral bases, residues and divisor principality and torsion,
     for the curve over `k`.
   
   §2 lists the eleven obligations and, for each, who provides it today.
3. **Answers compose by one generic theorem, prototyped here** (`proto/Compose.lean`, no `sorry`,
   standard axioms). A run is a decision tree over questions it computes itself, so rule 9c holds
   by construction. Positive answers rest on re-checked witnesses only. A negative answer whose path
   went through undecided questions becomes `unknown` citing them. **Flattening** a level's program
   through a sound implementation of its questions by the level below preserves all of this
   (`flatten_sound`). So an `unknown` at the top of any tower cites only *leaf* questions, with
   P11b's `risch_unknown_sound` shape, for free.
4. **The open mathematics becomes four leaf question classes, not blockers** (§3):
   - the Risch DE on a curve over a non-constant base, for non-Kummer steps;
   - torsion over a function field when no specialization certifies it;
   - torsion over number fields outside the decided classes;
   - Bronstein's μ (parametric log-derivative) questions at special places.

   Each yields an `unknown` whose meaning is proved. None weakens soundness.
5. **One reduction removes most of the feared gap:**
   - *Non-torsion over `k = ℚ(x)` is certified by specialization.* Choose `x ↦ x₀ ∈ ℚ` at a place
     of good reduction, then reuse the *existing* number-field certificates of ADRs 0020, 0023 and
     0027. This is our composite of Bronstein's own route (Props 1.16–1.17, pp.129–130, checked in
     the PDF).
   - *Radical steps* `yⁿ = a` need no Risch DE on a curve at all. Bronstein's systems diagonalize
     into transcendental Risch DEs over `k(θ)` (Prop. 2.15, p.146; (S_exp2), p.152, as read by the
     mixed-case spike), which v1's generic `Rde/` library already solves.
6. **Recommended order** (§4):
   - **S1:** the abstract level, with `risch` as its first instance, proved equal.
   - **S2:** number-field constants.
   - **S3:** the algebraic entry points as "algebraic step over level 0" providers, behind one
     dispatcher.
   - **S4:** exp/log over a curve over constants.
   - **S5:** **the first genuinely mixed target, a genus-1 radical over `eˣ` with `x` present**
     (test cases M1–M7, §4.4).
   - **S6:** general algebraic steps over transcendental levels.
   - **S7:** the structure theorems with algebraic steps, and the top-level theorem.

   *Our guess:* S1–S5 at 25,000–50,000 Lean lines; S6–S7 another 25,000–50,000.
7. **What ADR 0032 should expose now, cheaply** (§4.3): the base derivation as a value, not
   `ldx`; the per-place residue condition separated from the "constant base" closing step; the
   constant field of the ansatz as a parameter.

## 1. The picture

**Bronstein 1990** (`~/sources-local/bronstein-1990.pdf`). The text below was checked against the
PDF's text layer (p.120).
- **The setting.** `k` is a differential field of characteristic 0 containing `x` with `x′ = 1`,
  and `k_const` is its constant field.
- **The two problems on `k`:**
  - *integration in finite terms:* given `f ∈ k`, decide whether some elementary extension
    contains `g` with `g′ = f`, and find it;
  - *the Risch equation problem*, already **parametric:** given `f, g₁, …, g_m`, find
    `h₁, …, h_r ∈ k` and a linear system `A` over `k_const` such that `z′ + fz = Σ cᵢgᵢ` iff
    `z = Σ dⱼhⱼ` with `(c, d)` satisfying `A`.
- **Theorems 1 and 2.** If both problems are solvable on *every finite algebraic extension of
  `k`*, then integration (Thm 1) and the Risch equation problem (Thm 2) are solvable on every
  finite algebraic extension of `k(θ)`, for `θ` an elementary monomial over `k`.

**Consequence for the design** (*our reading*). The unit of recursion is a **layer**:
`K = (finite algebraic extension of) k(θ)`, with `k` itself a layer. The induction is on the
number of transcendental steps. Algebraic extensions are allowed *at every level*, and the
hypothesis on `k` is about all of `k`'s finite algebraic extensions, not `k` alone. So:
- **the level interface must be closed under finite algebraic extension.** Constant extensions
  are `QF d`, `BQ`, `NF P` (ADRs 0012, 0021, 0033). Non-constant ones are curves over the level
  below. This is the one structural requirement the current code has no analogue for (`LevelData`
  carries only `Field`, `DecidableEq` and `CharZero`; `Risch/Tower/Level.lean:33`);
- the recursion terminates because an algebraic extension adds no transcendental step. It is the
  same well-founded measure as `b1At`'s strong recursion on the level (`B1/Recursion.lean:18`).

**One step, two kinds** (and a third that the project already found):

| step over `k` | field | what integrating there asks of `k` (Bronstein) | today |
|---|---|---|---|
| monomial, log/exp | `k(θ)` | integration, limited integration, parametric RDE and PLD in `k` | v1 over `ℚ(x)`-towers (`stepLogW`, `stepExpR`) |
| nonlinear monomial | `k(t)`, `Dt = αt + βtⁿ⁺¹` | an RDE in `k`, plus per-family special classification | ADR 0028 G0X, `k = ℚ(x)` |
| algebraic | `k(θ)[y]/(f)` | the above, over finite algebraic extensions of `k`; integral bases of `k[θ]` in `K`; places and expansions over `k̄`; residues τ_p; principality and torsion **of the curve `K/k`** | only `k` = constants (Hyp…JacK, Sq, Sup, GC) |

ADR 0028's nonlinear monomial is the third kind. In the generic picture it is an algebraic step
(genus 0, `yⁿ = a·e^{qx} + b`) turned into a monomial step by a change of generator
(`t = A^{−1/n}`). The interface should admit general monomials (Bronstein SI-I Ch. 5, *unverified*
section reference), with the classification of specials as a per-family proved lemma
(`SpecialSupport`, `NLM/Defs.lean:50`), as ADR 0028 did.

## 2. Inventory: every piece mapped onto "a level and a step over it"

Sources: four read-only inventory reports (§8), with file:line citations spot-checked by me where
quoted. The column "base assumed" separates the constant field from the differential base.

### 2.1 The transcendental core (ADRs 0001–0008)

| piece | base assumed | needs from below | provides |
|---|---|---|---|
| `Frac K`, `Frac.derivation (tp : Poly K)` (`Tower/Frac.lean:33, 325`) | any `[Field K] [DecidableEq K]` and a local derivation on `K` | — | executable `K(t)`, normal forms, and `D` for any polynomial `t′`. This is the executable level step |
| `LvlK K n`, `TowerK`, `TowerK.D` (`Tower/Level.lean:52, 93, 98`) | constants `K`, generic; base `K(x)` | `[Field K] [DecidableEq K] [CharZero K]` | executable towers over any constant field; `StepK` = `log`/`exp` only |
| `Realization`, `MO C n`, `emb`, `transfer_negative` (`Tower/Realization.lean:26`, `ModelOver.lean:43`, `Invariance.lean:92`) | **ℚ only** (`Tower n`) | — | v1's meaning: "in every realization"; negatives proved in `MO`, then transported. **No `RealizationK`** exists |
| `Monomial/`, `Rde/`, `Linear/` (Hermite, residue criterion, RT, SPDE, no-cancel, parametric RDE, limited integration, `constantSystem`) | generic `[Field k] [CharZero k] [Differential k]` | — | the per-step mathematics, *already level-agnostic* |
| P11b steps: `stepLogW`, `stepExpR`, `Drv`, `drvs`, `logDeriv3` (`P11b/Exec.lean:732, 772, 617, 639, 579`) | `Lvl n` (ℚ) | **callbacks:** `li` (limited integration in `k`), `param` (parametric RDE in `k`), `down` (integration in `k`), and the PLD oracle | integration in `k(θ)`, plus the *next level's* `li` and `param` (`paramPrimX`, `paramExpX`, `liFromParam`, `rdeFromParam`) |
| step specs: `stepLogW_sound`, `stepExpR_sound`, `paramPrimX_spec'`, `paramExpX_spec`, `drvs_spec` | stated in `MO C n` | the callbacks' specs as hypotheses | **already the "callback specs ⇒ step spec" shape the architecture needs** |
| P10 `runX`, P11a `runUcoreWith` | `Lvl n` | the same, by other routes | three parallel implementations of the same steps; only P11b's is interface-shaped |
| `ElemOracleFam`, `b1At`, `combFam`, QLog (`Exp/Driver.lean:290`; `B1/`; `QLog/`) | ℚ-towers | integration one level down (B1) | PLD answers; `risch_ne_unknown` (no `unknown` on any tower) |
| `PLDQ T`, `askAt`, `runUW_cited` (`Run/Question.lean:88`; `P11b/Spec/RunWAll.lean:191`) | indexed by tower position `j` | — | rule-9c citations. Tied to `Tower n` indices, not to an abstract level |
| `checkTower` / `checkTowerK`, `cc_tower` (`Structure/Check.lean:201`; `TowerK/Check.lean:288`; `Structure/CC/Tower.lean:361`) | `checkTowerK`: constants with `ConstCoords`; base `K(x)`. `cc_tower`: abstract `L ⊇ C`, but bottom `C(x)` | exact ℚ-linear algebra on coefficient rows | the regularity (monomial) test: (e) of §2.6 |
| ADR 0008 `integrateExpr`, `ExpLog`, `e2eModel`; BuildK | ℚ / `K` | — | meaning from expressions (`ExpLog L`, pins constants); the end-to-end hypotheses reused by every routed theorem |

**ℚ-only residue in the step code** (inventory A, §5 and §11). These must be generalized before
any non-ℚ instance:
- `logs : List (ℚ × F)` and `RootSumG.R : Poly ℚ` (`Run/Run.lean:35`, `Run/RootSum.lean:59`);
- `intLimFrom`'s use of `ToRat` to decide `c ∈ ℤ` (correct only for constants ℚ);
- `solveSel (Rat.castHom _)` in `liFromParam` and `rdeFromParam`;
- `baseRun`, `baseParamX`, `rdeBase` on `Frac ℚ`.

### 2.2 Algebraic steps over a constant base (ADRs 0011, 0013, 0015, 0016, 0019, 0020, 0023, 0027)

Each is an **algebraic step `k[y]/(f)` with `k = C(x)`, i.e. over the constants**, providing
*integration in `K`* (one question class of §2.6, at the curve level). None provides the Risch
DE in `K` or PLD in `K`, which a monomial step *above* the curve would need.

| piece | curve | needs from below | provides (headline) |
|---|---|---|---|
| `rischHyp` (0011) | `y² = P`, `P ∈ ℚ[x]` squarefree, deg ≥ 3 | ℚ(x) arithmetic, `d/dx`; witnesses: Bézout, Hermite part, solution or inconsistency vector | `integral` (F3), `notElementary` residue-free; `residueFree_algebraic` (`Hyp/Liouville.lean:145`) |
| `rischHypB` (0013) / `rischHypK` (0015) | the same | log-part witnesses over ℚ / `K = ℚ(√d)` (`Algebra.IsAlgebraic ℚ K` pins `K` to constants) | log parts; `notElementaryLog` = log part plus a refuted residue-free remainder (torsion residue divisors, no torsion theorem) |
| `rischTor` (0020) | genus 1, cubic | `QF d`, `modP`, square roots mod `p`, the group law | non-torsion by `E₁(ℚ_p)` (`kernel_torsion_free`, `Tor/Kernel.lean:597`) + `abel_jacobi` + `trager_step` |
| `rischJac` (0023) | odd degree `2g+1 ≥ 5` | Cantor over `QF d`; caller bounds | non-torsion by `kernel_padic`; bounded search, no totality |
| `rischK` (0027) | genus 2–3, deg 5 or 7 | the same, plus Hensel embeddings | **torsion decided:** `rischK_total` (T21, `JacK/EligibleK.lean:266`), relative to the residue witness; `torsionK m` is a refusal, not yet an integral |
| `rischSq` (0016) | `√P₁…√P_k` independent | per-component certificates | `split_iff` (sign automorphisms), `descend` (norms/traces) |
| `rischSup` (0019) | `yⁿ = T` | per-component linear systems | `hasElementaryIntegral_comp_iff` (`y ↦ ζy`), `irreducible_X_pow_sub_of_squarefree` (fully generic) |

**What pins them to a constant base** (inventory B, §0 and §10):
- every core theorem is stated on `HypRealization`/`SupRealization`/`SqRealization`, whose fields
  include `x_deriv : x′ = 1`, `const` and `gen : L = C(x, y)`;
- places are Laurent expansions over `RatFunc C` with the formal `d/dX` (`Place.ld_phi`,
  `Hyp/Places.lean:104`; `Place.res_deriv`, `:135`);
- the linear systems `Lop`/`LopK` are linear algebra over ℚ. Over `k(θ)` they become **Risch DEs
  over `k`**.

**Generic already:**
- `liouville_anyConstants` (`Monomial/AnyConstants.lean:45`);
- `irreducible_X_pow_sub_of_squarefree`;
- the *ideas* of the splittings (`y ↦ −y`, `y ↦ ζy`, sign changes), which need only a
  differential automorphism fixing the base.

### 2.3 General curves (ADRs 0025, 0029, 0031, 0032)

| piece | base assumed | witnesses | provides |
|---|---|---|---|
| G1/G2 orders and places (0025) | **ℚ, monomorphic:** `PQ := Poly ℚ`, `FF C := AdjoinRoot C.toPolyK` over `RatFunc ℚ` (`GC/Defs.lean:22, 90`) | `IrrCert`, `MaxCert`, `PlaceW`, `FibreW` | `span_eq_integralClosure`, `exists_expansion`, `place_ideal`, `fibre_complete`; purely algebraic (no derivation anywhere in `Risch/GC`) |
| G3/G4 divisors, `L(D)`, `Pic⁰` (0029) | ℚ; `L(D)` a ℚ-space; rational places | `LCert`, `PCert` | `L_basis`, `prin_sound`, `reduced_unique`/`reduced_principal`, `constField_eq_rat`; no genus or Riemann–Roch counts |
| G0-F (0031) | genus 0, a parametrization certificate | `checkParamF` | reduction to rational integration (signed off v3, unbuilt) |
| GI1–GI4 (0032) | signed off v2, unbuilt; `GReal` has `x_deriv : x′ = 1`; `ldx := map derivative` encodes `t′ = 1` and constant coefficients | Hermite certificate, nilpotency witness, `L(D∞)` certificate | residue-free integration on a general curve **over constants** |
| Round-2 theory (`GC/Round2.lean`) | **generic** in `A K L` | — | maximality, reusable over `K[t]` |
| G5 (deferred) | ℚ, reduction mod `p` | — | 18,000–40,000 lines (roadmap's own estimate) |

The roadmap's principle "computable checkers over a computable field `K`" is not realized in code
(inventory C, §1).

### 2.4 Constants (ADRs 0012, 0021, 0026, 0033)

- **The de facto constant-field interface** (no single class):
  - computation: `[Field K] [DecidableEq K] [CharZero K]` (zero test = `DecidableEq`);
  - ℚ-coordinates: `class ConstCoords` (`TowerK/Check.lean:117`), which feeds the structure test
    and gives `Algebra.IsAlgebraic ℚ K`;
  - constancy: K0 `deriv_eq_zero_of_isAlgebraic` (`Const/Quadratic.lean:42`).
- **How meanings quantify over embeddings.** Embeddings are never a parameter: meanings quantify
  over realizations, and K0 forces `ρ(K) ⊆ C`. Non-vacuity holds per embedding
  (`exists_origRealizationK … (σ : K →+* C)`).
- **Missing from the interface:** factorization or irreducibility over `K`, conjugates, and
  primes and reduction of `K`. ADR 0033 (draft, branch `numfield-adr`) adds irreducibility over ℚ
  (`checkIrrZ`) and `NF P` with checked inverses and `card_emb`; towers over `NF P` are its N4,
  out of scope.
- **ADR 0026** (draft v1, local only): transcendental constants as derivative-0 tower steps.
  - Its meaning is a *specialization*, not an embedding.
  - It answers `integral` only.
  - In this architecture it is a level whose zero test is formal (decidable) but whose meaning is
    weaker; it fits as a level with a restricted answer set (§3, GAP-6).

### 2.5 Reductions, change of generator, routing, mixed, non-vacuity (ADRs 0009, 0010, 0014, 0017, 0018, 0022, 0024, 0028, 0030)

| piece | role in the generic picture |
|---|---|
| `Risch/ChangeGen.lean` (generic, 357 lines): `changeGen` (`:278`), `changeGen_tower`, `hasLF_of_changeGen`, `descend_adjoin_algebraic` | **the transfer library**: change of generator (`Scaled L s`), image fields, algebraic descent. Becomes the generic *re-presentation* step: a level presented by a different generator |
| G0-Q (0009), G0.Sub (0010), trig descent (0022), radicand normalization (0024) | **re-presentations** of a tower before integrating: a genus-0 algebraic step replaced by a parametrization; `x` stored as a step; `t = tan(qx/2)`; `y := Y·g`. In the generic integrator they are *optional normalizations of a tower*, each with a transfer lemma, not separate integrators |
| routing (0014, 0017, 0024; 0028R on branch `adr28r-build`) | a fallback chain `Routed → Routed2 → Routed3 (→ Routed4)`. Each layer has its own answer type, `Holds`, `_base` and no-flip lemmas. **The generic dispatcher replaces this**, with one answer type and one meaning (§2.7) |
| M2-I (0018) | a pure *checker* of a supplied antiderivative over `K`. In the generic integrator this is the `yes`-witness checker of the integration question |
| G0X (0028) | the first mixed instance: **a nonlinear monomial over `k = ℚ(x)`**. It uses exactly one base service, `rdeBase` (v1's RDE over ℚ(x)), plus rational integrability in the proof only. The generic layer (`nl_reduced_iff`, Bernoulli B2–B5) is already over an abstract `K` |
| non-vacuity (0030): `modelCheck`, `Model.lean`, `constants_of_algebraic` | models for routed inputs; **radicals only on top** (exp/log arguments must be root-free; `NonVac/Defs.lean:188`). `constants_of_algebraic` is generic and is exactly the algebraic-step non-vacuity lemma of §2.6 |

**The transfer pattern today** (inventory D, §7). Three kinds of realization map:
- scaling with re-embedding (`Scaled L w`);
- algebraic isomorphism;
- direct embedding of a model.

Answers are transported as follows:
- `integral`: the certificate identity read through the map (F3);
- `notElementary`: G2 plus an `ElementaryTower` from the target field up to `L`, plus
  `anyConstants_of_tower`.

Routed `integral` is the `∃R ∧ ∀R` reading over D-stable subfields.

### 2.6 The interface a level must provide

Let `k` be a level (executable field `E`, derivation `D` as a value, meaning through realizations).
For the next step to be integrated over it, `k` provides the following. "Who today" names the
provider for `k = ℚ(x)`-towers, and the provider for curve levels.

| # | obligation | answer shape (`yes` = checked witness) | who today, transcendental `k` | who today, curve `k` |
|---|---|---|---|---|
| O0 | **closure:** for `α` algebraic over `k` (given by an irreducibility certificate), the level `k(α)` with the same obligations | a level | constants only: `QF`, `BQ`, `NF` | none |
| O1 | arithmetic, normal form, zero test | exact; three-valued only for transcendental constants | `Frac`, `DecidableEq` | `AdjoinRoot` over ℚ(x) (GC) |
| O2 | **integration in `k`:** `f = v′ + Σ cᵢ uᵢ′/uᵢ`, `cᵢ ∈ k̄_const` | yes(Liouville certificate) / no / undecided(cites) | `runUW` (`down`) | Hyp chain, Sup, Sq, GC (0032), over constants only |
| O3 | **limited integration:** `f = v′ + Σ cᵢ wᵢ′/wᵢ`, `wᵢ` given | yes / no | `Drv.li`, `liFromParam` | none |
| O4 | **parametric Risch DE:** `z′ + fz = Σ cᵢgᵢ` (B90's problem, p.120) | basis plus constraint system (`ParamRdeAns`; `Check` for any witness, `Spans` for completeness) | `Drv.param`, `rdeFromParam` | the `Lop`/`LopK` systems are its special case `f = k·a′/(n·a)` over constants; general: none (GAP-1) |
| O5 | **log-derivative / PLD:** `α = Dz/z`; `n·α = m·η′ + Dw/w` (B90 μ, Def. 3.2, p.160) | yes / no / undecided | `logDeriv3`, `ElemOracleFam` (`combFam`, B1), QLog | none (GAP-5) |
| O6 | **structure / monomial test for a new step** `log η`, `exp η` | regular / relation(witness ⇒ `invalidTower`) / undecided | `stepCheckK`, `cc_tower` | T2 (planned, bottom algebraic), T3 (GAP-4) |
| O7 | **factorization / irreducibility over `k`** (places, residue fields, `f` irreducible over `k(θ)`) | certificate | `checkIrrQ`/`checkIrrZ` over ℚ only | — |
| O8 | for an algebraic step over `k(θ)`: **integral basis of `k[θ]` in `K`, normal at ∞** | `MaxCert`-style certificate over `k[θ]` | Round-2 theory is generic; checkers are ℚ-only | G1 over ℚ |
| O9 | **places and expansions** at `θ = a`, `∞` (and `0` in the exp case), coefficients algebraic over `k` | `PlaceW`-style witnesses over `k(α)` (needs O0) | — | G2 over ℚ |
| O10 | **residues τ_p** (B90 Def. 2.3, p.135; at ∞ via an (E₀) problem over `k`, Def. 2.10, p.140) | computed, with a resultant identity (Prop. 2.6, p.136) | v1's residue criterion is the monomial case | GI3 (0032) over constants |
| O11 | **divisors over `k`:** principality (`L(D)`) and **torsion of the curve `K/k`** (B90 pp.129–130, 141–142) | principal(yes `g`) / not; torsion(yes `n, g`) / non-torsion(certificate) / undecided | — | ℚ: 0029 (`L(D)`), 0020/0023/0027 (non-torsion over number fields); function fields: none (GAP-2) |

**Two observations that shape §4.**
- *Our reading.* A **radical step** `yⁿ = a` over `k(θ)` needs O4 only in the special form
  `z′ + (j/n)(a′/a)·z = g` over `k(θ)`. That is a transcendental RDE in `k(θ)`, which the generic
  `Rde/` library solves given O3–O5 of `k`.
  - Source: Bronstein's (S_log2), p.146, and (S_exp2), p.152, per the mixed-case spike's A-report;
    p.146 is *unverified* by me.
  - It is the diagonalization that ADR 0019's `y ↦ ζy` split already exploits over constants.
  - Radical steps therefore need no O4 *on the curve*.
- **O11 over a function field reduces to O11 over number fields by specialization** (§3, GAP-2).

### 2.7 Answers, certificates and meanings: how they compose

**One answer type per level**, generic in the level:
- `integral (c : Cert k f)`;
- `notElementary`;
- `invalidTower (w : Relation)`;
- `unknown (qs : List (LeafQ T))`;
- `refused (r)`: characterized, claims nothing. Kept only for the algebraic front ends' "outside
  my class" and for producer failures that are not mathematical questions.

**The meaning, per realization `R : Real k C L`.** These are today's shapes, unified:
- `integral`: **F3 style.** The source value equals the certificate's value read in `R`
  (`certVal`); `HasElementaryIntegral` follows as a corollary.
- `notElementary`: `¬ HasElementaryIntegralAnyConstants L (R.ρ f)`.
- `invalidTower`: the step is not a monomial (a new constant, with a witness).
- `unknown qs`: P11b's `risch_unknown_sound` shape: if every cited question is false, `f` is not
  elementary.

**Composition** (prototype P1, `proto/Compose.lean`, 213 lines, compiled with
`lake env lean`; `#print axioms`: `flatten_sound` uses `[propext]`, `run_sound_of_cited` uses
`[propext, Classical.choice, Quot.sound]`). The model:
- **A run is a decision tree** `Prog P R`. It asks questions of a problem class
  `P = (Q, W, Holds, check)` and sees `some w` (a witness that passed `check`) or `none`.
  - **It cannot tell `no` from `undecided`.** The driver records the undecided ones (`cited`).
  - **Rule 9c by construction:** every cited question is one the program computed on its own path.
- **`SoundProg`:**
  - positive results must hold under every *checked* strategy (they rest on witnesses only);
  - negative results must hold under every checked strategy that is *admissible on its path*
    (each `none` is a true `no`).
- **`run_pos`:** positive answers never depend on the oracle's soundness.
- **`run_sound_of_cited`** (the generic `risch_unknown_sound`): with a sound oracle, if every
  cited question is false, the negative result holds.
- **`flatten_sound`:** implementing level 1's questions by sound programs over level 0 (`Impl`,
  `ImplSound`) turns a sound level-1 program into a sound level-0 program.
  - Cited questions are then level-0 questions, asked by the composed run.
  - Induction on the tower gives: **every `unknown` at the top cites only leaf questions.**
- **Finding from the prototype.** The implementation contract must be stated **after**
  re-checking the lower level's witness: `recheck q ((impl q).eval σ) = none → ¬ Holds q`. The
  naive "returns `none` ⇒ false" is too weak. A lower level can hand up a witness that the upper
  checker rejects; the composed run then treats it as `none`, and nothing covers that case. (The
  first draft's proof got stuck exactly there; see the comment in `ImplSound`.)

**How this relates to P11b.** P11b proves the same things concretely: `runUW_sound`,
`risch_unknown_sound`, `runUW_cited` and `risch_unknown_iff`. It gets rule 9c through the signed-off
provenance bodies (`askAt`, `PLDQ.lift`). The generic `Prog` form would let each new level inherit
these statements, instead of re-proving them per entry point.

**What the generic form does not give.**
- The `iff` statement (`risch_unknown_iff`) needs completeness of the program for truthful
  oracles, a per-level theorem.
- The provenance bodies still need sign-off: they fix *which* sub-problems are passed down
  (CLAUDE.md on P11b).

**Non-vacuity per level** (prototype P2, `proto/LevelSem.lean`; statement shapes only, two
`sorry`s on purpose):
- one generic `Real k C L` (`ρ`, `deriv`, `const`, `constants`, `gen`), the common shape of
  `Realization`, `HypRealization`, `GReal`, `OrigRealizationK`, …;
- **`AlgStep.extends`:** every realization of `k` extends, *for each branch*, to the algebraic
  step, over the same algebraically closed `C`, with no regularity hypothesis. *Our reading:*
  - the proof is `AdjoinRoot` of a factor, plus the unique derivation
    (`Differential.uniqueDifferentialAlgebraFiniteDimensional`, `#check`ed in this spike's smoke
    test), plus `constants_of_algebraic`;
  - an algebraic step adds no constants over an algebraically closed `C`;
  - irreducibility of `f` over `k(θ)` makes the map injective;
- **`monoStep_extends`:** needs regularity (ADR 0005's `MO`);
- so **non-vacuity of a tower = the structure test at each monomial step** (O6) plus irreducibility
  at each algebraic step (O7). The "every branch" quantifier is already how ADR 0012 reads `√d`
  (both signs).

  This also fixes ADR 0030's limitation, radicals only on top: the model is built level by level.
  *Formal, not analytic*, as ADR 0030 records.

## 3. The gaps, and the `unknown` each yields

Each gap is a **leaf question class**: questions with a meaning (`Holds`), a `yes` checker, and a
partial decision procedure. A gap never blocks soundness. Undecided questions are cited, and the
generic `run_sound_of_cited` gives their meaning (§2.7).

| gap | where it arises | status of the mathematics | the leaf question and its `yes` witness | how much is decidable now |
|---|---|---|---|---|
| **GAP-1: the Risch DE on a curve over a non-constant base** | an exp step above a curve whose own base is non-constant (O4 at a curve level); Bronstein's Thm 2 for non-Kummer steps | B90 Part 3 claims it via Puiseux expansions and μ (pp.160–170). B91 gives a denominator bound only, and calls the numerator bound at ∞ "the last computational bottleneck" (p.245, per the mixed-case spike's A-report, read from page images). **Over constants** (Davenport 1984; B91 Thm 2) it is decidable | `RdeCurve(K, f, g)`: "∃ z ∈ K, z′ + fz = g"; `yes` = `z` checked by differentiation | **Kummer/radical steps: no RDE on the curve needed** (§2.6). Over a constant base: the B91 Thm 2 route. Otherwise: `unknown` |
| **GAP-2: torsion over a function field** (O11 for `K/k`, `k` = ℚ(x) or a tower) | the log part of any algebraic step over a transcendental level (B90 Prop. 2.13, pp.141–142) | decidable in principle. B90 reduces mod `p` for `k` finitely generated over ℚ (Props 1.16–1.17, pp.129–130, checked in the PDF; both cited, not proved). Masser–Zannier 2020's Remark after Thm 1.1 (p.229, checked) says which case holds is effectively determinable over `ℚ̄(C)` | `Torsion(K/k, D)`; `yes` = `(n, g)` with `nD = (g)`, checked by `L(D)` over `k` | **our composite:** non-torsion is certified by a **specialization** `x ↦ x₀ ∈ ℚ` of good reduction plus an existing number-field non-torsion certificate for `D₀` (ADRs 0020/0023/0027). Needs only that specialization is a homomorphism sending principal divisors to principal ones. `unknown` iff no tried specialization certifies |
| **GAP-3: torsion over number fields outside the decided classes** | the base case of GAP-2's composite; general curves | decided: genus 2–3 odd degree (0027); certificates only: genus 1 cubic (0020) and odd degree (0023). G5 deferred (18,000–40,000 lines) | `Torsion(K/ℚ(α), D)` | as today |
| **GAP-4: structure theorems with algebraic steps** | O6 for a monomial step above an algebraic step | **known mathematics, unformalized:** Bronstein SI-I Thm 9.3.1 allows algebraic steps (global proof); Rothstein–Caviness 1979's induction tolerates them (per the mixed-case B-report; *unverified* by me). Bottom algebraic step: plan T2, 1–2 weeks (`t2-algebraic-bottom-base.md`) | `Regular(step)`; `yes`/`no` = the relation witness (⇒ `invalidTower`) | T2 bottom; above exp/log: `unknown`. The generic semantics already handle it: an undecided regularity question is treated as "regular". `integral` stays valid (witness identities hold in every realization); `notElementary` is downgraded to `unknown` citing it |
| **GAP-5: μ / PLD at special places** | the exp case of an algebraic step (B90 Defs 3.1–3.2, p.160: "computed by integrating `u`", no proof) | the project's QLog/B1 decides it over ℚ(x)-towers (`b1At_qlog`). Over curve levels: open in the project | `PLD(k, α, η)` | over transcendental `k`: B1. Over curve levels: `unknown` |
| **GAP-6: constants** | transcendental constants (ADR 0026); the constant problem (Richardson) | undecidable in general; B90 assumes an explicit transcendence basis (p.171) | `ConstZero(c)` where formal and analytic zero may differ | ADR 0026's specialization meaning (`integral` only); otherwise refuse |
| **GAP-7: Puiseux expansions over `k̄`** | O9, O10 | computational, not mathematical: B90 calls them "the major obstacle" to efficiency (p.171) | — | witnesses (`PlaceW` generalized to coefficients over `k(α)`), checked by multiplication |

**GAP-2 in detail** (*our reading*; the central new idea of this spike; needs its own ADR and an
independent review).
- **The setting.** `K = k(θ, y)` is a curve over `k = ℚ(x)` (or a level above it), and `D` is a
  degree-0 divisor built from the τ_p (B90 Prop. 2.13).
- **The specialization.** Choose `x₀ ∈ ℚ` such that:
  - the curve has good reduction at the place `x = x₀` of `k` (`f(x₀, θ, y)` absolutely
    irreducible with the same genus; certified with G1's checker, reduced);
  - `D`'s support specializes to distinct points.
- **Non-torsion.** Specialization is a homomorphism `Pic⁰(K/k) → Pic⁰(K₀/ℚ̄)` that sends `(g)` to
  `(g₀)`, with `g` scaled by a power of `x − x₀` to be a unit at the Gauss valuation. So `D₀`
  non-torsion ⇒ `D` non-torsion. The certificate for `D₀` is an *existing* type (`TorCert`,
  `JacCert`, `KWit`).
- **Torsion.** Witnessed directly by `(n, g)` over `k`. Deciding it needs a bound: if `D₀` has
  order `m`, then `D` is torsion iff `mD` is principal. That direction needs **injectivity of
  specialization on torsion** in residue characteristic 0, Bronstein's Prop. 1.17 analogue.
  Without it, `unknown`.
- **What is open.**
  - Whether every non-torsion `D` has a non-torsion specialization at some `x₀ ∈ ℚ`. Masser–Zannier
    Thm 1.1 (p.229) shows the torsion specializations are "at most finitely many" in their case
    (a), and infinitely many in case (b), for the Pell divisor `∞⁺ − ∞⁻`.
  - So the residual `unknown` is real but expected to be rare. Silverman's specialization theorem
    is the general result (*unverified*; not in `sources/`).

**Update (2026-11-15, decision 3's spike, `spec/REPORT.md`).** Prototyped in Python for genus 1:
- **The certificate.** `(x₀, p, m)` certifies non-torsion on every generically non-torsion family
  tried. Its checker rejects 20 forgeries, including a bad-fibre forgery that passes the valuation
  test.
- **Failures are few and computable.** Specialization fails at finitely many rational `x₀`, found
  exactly (FA: `x₀ = 0`; FB: `x₀ = −1, 0, 1`).
- **A decision procedure for genus 1 with a point over ℚ(x).** Dovetailing the certificate with a
  torsion witness `n` decides torsion here. Soundness needs only lemma S; termination needs Mazur.
- **N1, a first non-elementary case** with an `x`-dependent residue divisor:
  `∫ x·eˣ/(2(eˣ−1)√(e^{3x}−eˣ+x²)) dx`. It is argued via Bronstein Props 2.13/2.24, not proved.
- **N2, its elementary twin:** `(1/6)·log((y−x)/(y+x))` on `y² = (eˣ−1)³ + x²`.

## 4. Staged plan

### 4.1 Principles

- **Conservative at every stage.** Each existing entry point becomes an *instance* of the generic
  integrator, with an equality theorem `generic (inst …) f = old f`, or a `_base`-style
  conservativity lemma. These are *tested* with a guard through a producer, per checklist item 11.
- **Headlines unchanged.** `risch_sound`, `risch_ne_unknown` etc. keep their statements. The
  generic theorems are new statements beside them, each signed off.
- **The signed-off provenance bodies** (`stepLogW`, `stepExpR`, `coreG`, …) are *reused*, not
  rewritten. Generalizing their type from `Lvl n` to an abstract level is a definition change and
  needs sign-off (CLAUDE.md).
- **Merge at milestones** (rule 12); one ADR per stage, with the full pre-sign-off checklist.

### 4.2 The stages

| stage | content | pieces that become instances | estimate (Lean lines, *our guess*) | stop triggers |
|---|---|---|---|---|
| **S0** | ADR: the level interface (O0–O11 as structures), `Real`, the generic answer type and meaning, `Prog`/`Impl` (from P1), leaf question classes | — | ADR 1–2 weeks; prototype → library 1,000–2,000 | the composition theorem needs more than P1's contract; a statement change to a headline |
| **S1** | transcendental core over an abstract level: `RealizationK`/`MO` over `TowerK`; questions indexed by level, not tower position (`PLDQ`); the P11b steps lifted to it; **one** step implementation (P10/P11a reached through equality lemmas or retired) | `risch` (proved equal), B1, QLog | 4,000–9,000 | `risch = generic` not provable without changing a signed-off body; P11b alone lacks totality on log towers (inventory A, unverified item); any timing regression > 10% on the corpus |
| **S2** | constants: generalize the ℚ-only residue (§2.1: `logs : ℚ × F`, `RootSumG`, `intLimFrom`, `solveSel`) to `ConstCoords` fields; `NF P` as an instance (ADR 0033 N4) | M2-I's checker as the `yes` side; `risch` over `QF d` | 2,500–5,000 | `intLimFrom`'s ℤ-test needs a new decision over `K`; kernel tests over 300 s |
| **S3** | algebraic step over level 0 (constants): `AlgStep`, the generic `Real`, `AlgStep.extends`; one dispatcher replacing `Routed…Routed4` | Hyp chain, Sq, Sup, G0/G0K/G0-F (as re-presentations), GC (0032) as O2-at-curve-level providers | 3,000–6,000 | any routed answer differs (a flip); a conservativity guard fails; ADR 0030's model not derivable from `AlgStep.extends` |
| **S4** | monomial step over a curve over constants (shape (b): exp/log above a bottom radical; B91's `e^{x√(x³+1)}`): O3–O5 at a curve level over constants (B91 Thm 2 numerator bound; Davenport 1984), T2 | G0's bottom-radical inputs (today by parametrization) | 8,000–15,000 plus T2 1,000–2,000 | B91 Thm 2's proof (a research report, *not checked*, per the A-report) not reconstructible; T2's stop triggers (`t2-algebraic-bottom-base.md`) |
| **S5** | **first genuinely mixed:** a Kummer step over a transcendental level, with Hermite over `k[θ]` in the radical integral basis (B90 p.128 explicit formula), τ_p, (S_log2)/(S_exp2), torsion over `k` by specialization | ADR 0028 G0X (its genus-0 case), ADR 0010 (its `x`-free case) as controls | 8,000–15,000 plus GAP-2's specialization 3,000–6,000 | §4.4 |
| **S6** | general algebraic steps over transcendental levels: GC re-parametrized over `K[t]` (a Part-R-style refactor of `Risch/GC`), Puiseux witnesses over `k(α)`, GAP-1's leaf class | GC over constants as a special case | 15,000–30,000 | the GC refactor over 1.5× its estimate; Round 2 over `k[θ]` needs gcds in the checker |
| **S7** | the structure theorems with algebraic steps (T3: global route, Bronstein SI-I §9.2–9.3, or Rothstein–Caviness); the top-level theorem (§5) | `checkTower`/`checkTowerK` as instances | 5,000–10,000 (`structure-theorems-scope.md`'s component-9 estimate) | the descent does not extend and the global route needs Kähler differentials beyond Mathlib |

**Totals** (*our guess*): S0–S5 25,000–50,000 Lean lines; S6–S7 20,000–40,000 more. Calibration:
- ADR 0023 built 8,947 lines against an 8,250–16,150 estimate;
- G5's scoping moved from 3,000–6,000 to 18,000–40,000 once analysed, so these ranges should be
  widened at each stage's ADR.

**Order and dependencies.**
- S1 → S2 → S3 are mostly refactoring with conservativity proofs. They give one integrator over
  today's reach before any new mathematics.
- S4 and S5 are independent of each other after S3. **S5 is recommended first**: it is the
  genuinely mixed case, its corpus slice exists (shape (c), 16 Rubi entries), and its
  sub-problems are all transcendental (§2.6).
- S6 needs ADR 0032's build and the GC refactor.
- S7 can start any time after S1 (T2 is a 1–2 week item).

### 4.3 What ADR 0032 (in progress) should expose

ADR 0032 is signed off (v2) and unbuilt, so these cost little now. They are recommendations for
the lead, not changes made here (inventory C's list, which I agree with, plus two items of mine).
1. **The base derivation as a value.** State the derivative-matrix check (`checkDeriv`) against a
   supplied derivation on `A[y]`, not `ldx := map derivative`, which encodes `x′ = 1` and constant
   coefficients. Over `k(θ)` the derivation acts on the coefficients too (`κ_D + θ′∂_θ`).
2. **The per-place residue condition separate from the constant-base closing step.** Split GI-S4
   into:
   - (i) Liouville ⇒ `Σ cᵢ ord_P(uᵢ) = res_P` per place;
   - (ii) "pole-free in `C(x)` ⇒ constant".

   (ii) is exactly where Bronstein recurses into `k`.
3. **GI-S5's bound with the ansatz's coefficient field as a parameter.** Over `k(θ)` the
   coefficients satisfy a sub-problem in `k`, not membership in `C`. Do `Key`'s `K[X]`
   generalization (route (a)) in a form that admits non-constant `K`.
4. **"The constant field of `FF` is exactly `K`",** in place of "`= ℚ`" (D-S10–12).
5. *(mine)* **`GReal` as an instance of the generic `Real`** (P2's shape), so that S3 can wrap GC
   without a new realization type.
6. *(mine)* **Isolate every use of `x′ = 1` in named lemmas** (Trager's Lemma 3 at ∞, decisions
   5–6), so that S6 can replace them with Bronstein's δ(θ) shifts.

### 4.4 The first genuinely mixed target beyond ADR 0028: genus 1 over `eˣ`, with `x` present

**Class C1.**
- **Tower:** `k = ℚ(x)`, `θ = eˣ`, `K = k(θ)[y]/(y² − P(θ))` with `P ∈ ℚ[θ]` squarefree of degree
  3 or 4 (genus 1). The integrand is in `K`, and `x` may occur anywhere.
- **Excluded:**
  - ADR 0010's `x`-free case is a control, not the target;
  - so is ADR 0028's genus-0 case;
  - `P` a polynomial in `θᵐ` (`m > 1`) is genus 0 in disguise (`y² = θ³ + 1` is `y² = s + 1`
    with `s = e^{3x}`).
- **Why it is the right first target:**
  - every sub-problem is transcendental: (S_log2)/(S_exp2) become RDEs over `ℚ(x)(θ)`, which S1
    provides;
  - torsion is over `ℚ(x)`, where GAP-2's specialization lands on ADR 0020's genus-1 certificates;
  - the radical integral basis is explicit (B90 p.128).

**Constructed test cases** (`tests/mixed_cases.py`; SymPy; `P(θ) = θ³ + θ + 1`, `disc = −31`):

| id | `F` | expected | what it exercises |
|---|---|---|---|
| M1 | `x·y` | `integral` | algebraic part with `x` present (Hermite plus RDE over `ℚ(x)(θ)`) |
| M2 | `log(y + θ + 1)` | `integral` | log part, divisor over ℚ |
| M3 | `x·log(y + 1)` | `integral` | a **log monomial above the curve** (`ℚ(x)(θ)(y)(λ)`): S4/S5 interplay |
| M4 | `∫ y dx = ∫ √(e^{3x}+eˣ+1) dx` | `notElementary` | `x`-free control. `∫ y/θ dθ` on `y² = θ³+θ+1`, residues at `(0, ±1)`; `(0,1)` has infinite order (`2·(0,1) = (1/4, −9/8)`, non-integral, so Nagell–Lutz applies). Must agree with ADR 0010 → 0020's route |
| M6 | `log(y − x)` | `integral` | a log part whose divisor **depends on `x`** (points with `θ` algebraic over `ℚ(x)`) |
| M7 | `x²·y + log(y − x)` | `integral` | M1 + M6 |
| M5 | `∫ x·√(e^{3x}+eˣ+1) dx` | **candidate** `notElementary`, unconfirmed | special place `θ = 0` (exp case) |

- **What the script checks.** It prints each integrand `f`, checks `F′ = f` exactly and at three
  points to 30 digits, and runs a negative control: a perturbed `f` (`+ y/(θ+2)`) must fail the
  numeric comparison. All rows pass (`ALL OK`).
- **Honest limits.**
  - The exact check is true by construction (`f` is defined as `F′`). The script's content is the
    integrands and the curve facts. The negative control exercises only the numeric comparator.
  - **There is no constructed `notElementary` case with an `x`-dependent non-torsion residue
    divisor yet.** Building one (with its specialization certificate checked by the existing
    Python torsion producers) is S5's first task.

**S5's stop triggers:**
1. Reach through the Lean entry point below 10 of shape (c)'s 16 entries;
2. any flip against the controls M4, ADR 0010 or ADR 0028;
3. GAP-2's specialization lemma over 3,000 lines, or needing more than G1's reduced checker;
4. the radical integral basis over `k[θ]` needs gcds in the checker;
5. a cap exceeded.

## 5. The top-level theorem it would support

**A sketch, for discussion, not a statement for sign-off.**

```lean
/-- An elementary tower over ℚ(x): monomial steps (log, exp, classified nonlinear) and algebraic
steps (an irreducibility certificate over the level below), in any order. -/
structure ETower where …

theorem integrate_sound (T : ETower) (f : T.top.E) {C L : Type} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real T.top C L) :
    match integrate T f with
    | .integral c      => R.ρ f = certVal R c   -- F3; hence HasElementaryIntegral L (R.ρ f)
    | .notElementary   => ¬ HasElementaryIntegralAnyConstants L (R.ρ f)
    | .invalidTower w  => w.Holds R              -- a new constant: no realization over ℚ̄ exists
    | .unknown qs      => (∀ q ∈ qs, ¬ q.Holds) → ¬ HasElementaryIntegralAnyConstants L (R.ρ f)

/-- Non-vacuity: a tower that passes its checks has realizations over every such `C`, one per
branch of each algebraic step. -/
theorem integrate_nonvacuous (T : ETower) (h : T.check = .ok) (C) [IsAlgClosed C] [CharZero C] :
    ∃ L _ _ _, Nonempty (Real T.top C L)

/-- Provenance (rule 9c): every cited question was computed by the run from `f`, and is a leaf. -/
theorem integrate_cited (T f) : integrate T f = .unknown qs → ∀ q ∈ qs, q ∈ (trace T f).asked ∧ q.IsLeaf

/-- Completeness on the decided classes: today's headlines as instances. -/
theorem integrate_ne_unknown (T f) (h : T ∈ Decided) : ∀ qs, integrate T f ≠ .unknown qs
```

`Decided` would contain:
- exp/log towers (`risch_ne_unknown`);
- one algebraic step over constants in the decided curve classes;
- C1 with torsion certified;
- …

**The definitions a reader must trust:**
1. **`ETower`, its executable levels and their derivations.** Today: `TowerK.D`,
   `Frac.derivation`; plus the algebraic step's derivation (`y′ = −f_θ·θ′/f_y − …`, checked).
2. **`Real`**, the realization: `ρ`, `deriv`, `const`, `constants`, `gen`. Its algebraic-step
   case quantifies over every branch.
3. **`HasElementaryIntegral`, `HasElementaryIntegralAnyConstants`, `ElementaryTower`**
   (`DifferentialAlgebra/Elementary.lean:39–59`).
4. **`certVal`**, the meaning of a certificate (today `G0/Defs.lean:248`; one per entry point).
5. **The `Holds` of each leaf question class** (§3): `RdeCurve`, `Torsion`, `Regular`, `PLD`,
   `ConstZero`. The meaning of an `unknown` is only as good as these.
6. If stated from expressions: ADR 0008's `ExpLog` and `Expr.eval`, and the front end's
   `toETower` (trusted, as `toXY` is today).
7. The provenance bodies (which sub-problems are passed down). These are not needed for
   soundness, but they fix where every cited question comes from.

The checkers (integral bases, places, `L(D)`, torsion certificates) are **not** in this list.
Their soundness is proved, and a wrong checker can only refuse.

## 6. Open decisions for the lead

1. **Scope of S1:** retire P10/P11a in favour of P11b's steps (one implementation; the
   totality-on-log-towers proof must move), or keep them reached through equality lemmas?
2. **Generic `Prog` form vs per-level P11b-style statements:** adopt P1's decision-tree form as
   the library's run representation (one composition theorem), or keep concrete runs and prove
   the composition per step?
3. **GAP-2's specialization route:** commission a short spike, a Python prototype of the
   specialization certificate on M6-like divisors (2–3 days, scratch), before S5's ADR?
4. **Whether to ask ADR 0032's build to adopt §4.3 now.**
5. **S4 vs S5 order** (recommended: S5 first).

## 7. What this spike did and did not do

- **Read:**
  - CLAUDE.md, README.md (whole), the ADR reservation table;
  - `notes/research/algebraic-case-bronstein-1990.md`, `general-curves-roadmap.md`,
    `t2-algebraic-bottom-base.md`, `v2-structure-theorems.md`;
  - the mixed-case spike (`~/scratch/spike-mixed/REPORT.md`, `A_report.md`, `C_report.md`, part
    of `B_report.md`).
- **Checked against PDFs (text layer):**
  - Bronstein 1990 p.120 (the main theorems) and pp.129–130 (divisors, torsion, Props 1.16–1.17);
  - Masser–Zannier 2020 pp.227–229 (Thm 1.1 and the Remark).
- **Delegated:** four read-only inventory agents (§8), one per group of ADRs. Their reports are
  the source of most file:line citations in §2. I spot-checked the ones quoted in §0–§1.
- **Prototypes** (`proto/`; scratch, Mathlib only, compiled with `lake env lean` from this
  worktree with `.lake/packages` symlinked):
  - `Smoke.lean`: `#check Differential.uniqueDifferentialAlgebraFiniteDimensional` (found).
    `#check IsLiouville` failed under that import alone (unknown identifier: the import was too
    narrow, not a missing name).
  - `Compose.lean`: no `sorry`; the axioms printed in §2.7.
  - `LevelSem.lean`: statement shapes; two `sorry` warnings, intended.
- **Tests:** `tests/mixed_cases.py`, run with `~/venvs/risch/bin/python -I`: `ALL OK` (§4.4 for
  what that does and does not show).
- **Not done:**
  - no ADR text beyond the ones named was read in full (ADR 0005 is 1 MB);
  - Bronstein 1990 pp.146 and 152 (the radical diagonalization) and B91 were not re-read by me.
    They are cited through the mixed-case spike's A-report;
  - no Lean built against `Risch` (no `lake build`);
  - no estimate was calibrated beyond the two data points in §4.2.

## 8. Inventory reports

The four agents' reports (transcendental core; radical curves and torsion; general curves and
number fields; reductions, routing, mixed and non-vacuity) are saved verbatim beside this file:
`inventory-A-transcendental.md`, `inventory-B-curves-torsion.md`,
`inventory-C-gc-numfield.md`, `inventory-D-reductions-routing.md`.

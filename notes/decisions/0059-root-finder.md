# ADR 0059: a root finder over the constant field `K₀`

**Status:** **Draft v1 (2026-12-02), stopped for the lead's review brief.** Lean texts in
`notes/decisions/0059-draft/v1/` (`Draft.lean`: definitions R-D1–R-D18 with their helpers, 19
theorems, 12 of them `sorry`; `Tests.lean`: 30 guards, every one passing; `All.lean` = both,
compiled in about 4 s). Mutations: 12 caught, 5 argued equivalent, exit 0. Failure sites: 12 rows,
passed. The
lifting is option M (multivariate truncation), approved by the lead on the spike; option R is the
recorded fallback. Reserved in `RESERVED.md` (`358483f1`).

## 0. The lead's decisions so far (verbatim)

The reservation and the spike (2026-12-01):

> When the root-finder ADR starts, spike the lifting implementation first (one variable at a time
> vs. multivariate truncation vs. Kronecker) before drafting.

On the spike (2026-12-01):

> ADR 0059: approved: multivariate truncation (M), with recursion on one variable (R) recorded as
> the fallback if M's Hensel-uniqueness and truncation proofs exceed their 500–900 estimate. Record
> in the ADR the prototype finding (lifting bugs cost completeness, never soundness, under exact
> verification). Draft ADR 0059 with Lean texts (RootSystem K with soundness and completeness;
> instances for ℚ, number fields via F2's FactorSystem, and ℚ(c₀…cₖ)), the full checklist with
> degenerate-settings rows, estimate and stop triggers; stop for my review brief.

## 1. Context

ADR 0051's S2b-E1b needs B1 and K1 over `K₀`. Both need explicit logs whenever the run's residues
lie in `K₀`, so the `K₀` factor producer must find the roots in `K₀` of the read resultant. Today
`FactorProducer.dyn` (ADR 0039 D6c, Q4) proposes none: the whole squarefree part is one root sum,
split on demand by dynamic evaluation. ADR 0039 deferred a root finder over `K₀` (Q4). The scoping
note is `~/scratch/adr51/rootfinder/SCOPE.md`; the spike is `~/scratch/adr59/spike/SPIKE.md`.

## 2. Scope and headline

1. **Part R, the interface:** `RootFinder K` (roots, sound for every input, without duplicates),
   `RootFinder.Complete`, and `RootSystem K` (a complete finder). It is an interface in the sense of
   ADR 0052's decision 5: Risch code depends on the contract; implementations are instances.
2. **Parts Q and N, the instances from existing services:** `ℚ` (today's `fastRationalRoots`,
   complete, proved here), and every `FactorSystem K`, so number fields `NF P` from F2's
   `factorSystemNF`.
3. **Part F, `FQ k = ℚ(c₀, …, c_k)`:** new. Clear denominators, find a lucky integer point, take the
   rational roots of the specialization, lift each by quadratic Newton modulo `(c − a)^N`, truncate
   (the degree bound from the rational root theorem in `ℤ[c]`), verify.
4. **Part P, the producer's amendment (ADR 0039 D6c/Q4):** `FactorProducer.dynR K₀ K F`, which is
   `dyn` with the finder's nonzero roots, conservative (`dynR` with the empty finder is `dyn`, by
   `rfl`; `ofQ` untouched), and totality with explicit roots (`DynLikeR`, `logStageK_ok_genR`).

**Headline statements:** R-S1 (`ℚ` complete), R-S3 (every factorization system gives a complete
finder), R-S6 (`FQ k` sound for every representative), R-S14 (`FQ k` complete for every lawful
representative), R-S7 (a lawful representative exists), R-S15 (conservativity), R-S16 (totality of
the log stage with explicit roots).

## 3. Part R: the interface

```lean
structure RootFinder (K : Type) [Field K] [DecidableEq K] where
  roots : Poly K → List K
  sound : ∀ g r, r ∈ roots g → (CPolynomial.toPoly g).eval r = 0
  nodup : ∀ g, (roots g).Nodup

def RootFinder.Complete (F : RootFinder K) : Prop :=
  ∀ g r, g ≠ 0 → (CPolynomial.toPoly g).eval r = 0 → r ∈ F.roots g

structure RootSystem (K : Type) [Field K] [DecidableEq K] extends RootFinder K where
  complete : toRootFinder.Complete
```

**Why a finder and a separate completeness.** The run's soundness needs only `sound` (every log a
root gives is checked anyway), so the run takes a `RootFinder`. Completeness is a hypothesis of
totality statements. This split is forced by `FQ k` (§5.2): its finder is computable for any
representative, but complete only for a lawful one, which `Risch/` cannot construct computably.
`ℚ` and `NF P` give `RootSystem`s outright.

`nodup` is in the finder because ADR 0005's base path already relies on it
(`nodup_fastRationalRoots` in `BaseDecided.lean`, `OracleC.lean`) and the log part divides the
explicit roots out of the squarefree part.

## 4. Parts Q and N

- **R-D4 / R-S1 (proved).** `rootFinderQ := ⟨fastRationalRoots, …⟩`; complete by
  `mem_fastRationalRoots_of_eval_eq_zero` (ADR 0007 O2). The root `0` is included.
- **R-D5 / R-S2 (proved) / R-S3.** `FactorSystem.linRoots F g`: the roots `−q₀` of the monic linear
  factors, each re-checked by evaluation (so soundness holds for every `g` and every system,
  including `g = 0`, for which it returns `[]`), deduplicated. Completeness (R-S3): a root `r` gives
  the monic irreducible `X − C r ∣ g = lc · Π qᵉ`; it is associated to, hence equal to, a monic
  factor of degree 1.
- **R-D6.** `rootSystemNF P := (factorSystemNF P).toRootSystem`. `NF P`'s `BEq` is the one from
  `DecidableEq` since ADR 0057's resolution of known debt 5, so `FactorSystem`'s `[BEq] [LawfulBEq]`
  and `RootFinder`'s `[DecidableEq]` agree.

## 5. Part F: `FQ k` by multivariate truncation

### 5.1 The algorithm (R-D7–R-D15), as built in the draft

Input `g ∈ FQ k[z]`, `g ≠ 0`. Representation: `FQ k`'s pairs (`SP` over `ℤ`), and CompPoly's
computable `CMvPolynomial (k+1) ℚ` for truncated arithmetic (`MQ k`), which has a `CommRing`
instance, `polyRingEquiv` to Mathlib's `MvPolynomial (Fin (k+1)) ℚ`, `restrictTotalDegreeOf` with
its coefficient lemma, and evaluation. No new polynomial type is needed.

1. **Representatives** (`repsOf`): each coefficient through ADR 0055's checked `rep?`
   (`FQ.mk r = x`), or the finder answers `[]`.
2. **Clear denominators** (`clearQ`): `S̃ᵢ = nᵢ · Π_{j≠i} dⱼ`. No content removal: the degree bound
   does not need a primitive `S̃`, and an untrusted gcd would only shrink `N`.
3. **The fast path** (`fastPoint`): the first lucky point among `pt 0 … pt 63` for `g̃` itself.
   Lucky (`luckyB`): the specialization keeps its degree, its leading coefficient is nonzero, and
   `gcd(g̃ₐ, g̃ₐ′) = 1`. A lucky point proves `g` squarefree (R-S5b), so Yun is skipped.
4. **The slow path:** if no lucky point is found there, `squarefreeFactor g` (validated Yun over
   `FQ k`, complete in characteristic 0: `squarefreeFactor_eq_some`), then for each factor `S` a
   lucky point by `Nat.find` over R-S5 (existence), guarded by the decidable `GoodB` (`S ≠ 0`,
   `gcd(S, S′) = 1` over `FQ k`, `ps` represent `S`).
5. **The lifting at the point** (`liftAt`): `N = totdeg(lc S̃) + totdeg(S̃ⱼ) + 1`, where `S̃ⱼ` is the
   first nonzero coefficient. For each rational root `ρ₀` of `S̃ₐ` (`fastRationalRoots`), run
   quadratic Newton in `ℚ[u]/(u)^N` with `u = c − a` (`newton`: root and inverse of `S′(root)`, each
   doubling precision, as the spike's `lift_M`). Reconstruct `P = tr_N(lc·ρ_N)` shifted back, keep
   it if its coefficients are integers (`ofMQ`), and form the candidate `P / lc`.
6. **Verify:** keep `r` only if `g(r) = 0` in `FQ k` (decided), then deduplicate.

`pt` enumerates `ℤ^{k+1}` by `Nat.unpair` and `0, −1, 1, −2, …` per coordinate. Existence of a
lucky point comes from `MvPolynomial.funext` over the infinite domain `ℤ`, not from a box bound, so
Schwartz–Zippel and a discriminant degree bound are not needed. `Nat.find` follows ADR 0051's
amendment S′, which searches with `Nat.find` over its existence lemma C-S9c.

**Measured in the draft (interpreted `#guard`s):** each `FQ 0` row and the three `FQ 1` rows run
in about 4 s for the whole file. The first draft ran Yun over `FQ k` on every input. On the
spike's `k = 2` distractor case it did not finish in 90 s, while the lifting alone took under 4 s.
Yun's gcds in Henrici arithmetic were the cost, so the fast path was added. Compiled timings are
for the build (trigger T4).

### 5.2 The representative (a decision for the lead: Q1)

`FQ k` is a quotient of pairs. `Risch/` has no computable representative: ADR 0055 (TB-D8, H4)
passes an untrusted `rep : FQRep`, checked at every use, and the compiled `Quot.unquot` lives
outside `Risch/`, in the runner and the tests. The finder must read numerators and denominators, so
it takes the same argument:

- **R-S6 (proved): sound for every `rep`.** Every candidate is verified.
- **R-S14: complete for every lawful `rep`** (`RepLawful rep := ∀ x, FQ.mk (rep x) = x`). This is
  the hypothesis ADR 0051's C-S2 already takes (v3.10 R-3, `exists_lawfulRep`).
- **R-S7 (proved): non-vacuity.** `Quotient.out` is lawful.
- **An unlawful `rep`** fails `rep?` and the finder answers `[]` (a degenerate-witness row, guarded).
  An unreduced but lawful `rep` (`2n/2d`) gives the same roots (guarded).

**Alternative considered:** a representative-free finder by `Quotient.lift`. Its output would have
to be equal for equivalent representatives, and a root list's order and the untrusted gcd's
choices are not, unless the output is a `Finset`. The consumer, the log part, builds terms in list
order. Not recommended.

### 5.3 Completeness: the chain (R-S5–R-S14)

For a squarefree factor `S` (or `g` itself on the fast path) and a root `ρ ∈ FQ k`:

| step | statement | content |
|---|---|---|
| a lucky point exists | **R-S5** `exists_lucky` | `S` separable (`PerfectField.separable_iff_squarefree`), so `U·S + V·S′ = 1` over `Frac(ℤ[c])` (`Polynomial.separable_def`); clearing gives `Ũ·S̃ + Ṽ·S̃′ = b ≠ 0` (`IsLocalization.integerNormalization_spec`); a point with `b·lc ≠ 0` exists (`MvPolynomial.funext`); `pt` is onto |
| a lucky point proves squarefree | **R-S5b** `squarefree_of_lucky` | a square factor specializes to one of full degree |
| the degree bound | **R-S8** `lcRoot_poly` | in lowest terms over the UFD `ℤ[c]`, `den ∣ lc(S̃)` (`den_dvd_of_is_root`) and `num ∣ S̃ⱼ` (`num_dvd_of_is_root`), so `P = lc·ρ ∈ ℤ[c]` with `totdeg P ≤ totdeg lc + totdeg S̃ⱼ < N` |
| the specialization | inside R-S13 | `ρ(a) = P(a)/lc(a)` is a root of the squarefree `S̃ₐ`, listed by `mem_fastRationalRoots_of_eval_eq_zero`, simple |
| Newton is correct | **R-S9** `newton_spec` | `ord_{≥m}` is multiplicative (`MvPolynomial.coeff_mul`: total degrees add); Taylor (`Polynomial.binomExpansion`); induction over `go` |
| Hensel uniqueness | **R-S10** `hensel_unique` | with the monic `M(Z) = lc^{n−1}·S̃(Z/lc)`: `M(P) − M(Q) = δ·W` with `W(0) = M′(P(0)) ≠ 0`; the lowest homogeneous component of `δ` vanishes (`IsHomogeneous.mul`); induction. Since `M(lc·ρ_N) = lc^{n−1}·S̃(ρ_N) ≡ 0`, the lifted `tr_N(lc·ρ_N)` and `P` agree mod `(u)^N` |
| truncation | **R-S11** `tr_shift_eq` | `tr_N p = p` when `totdeg p < N`; the shift is a degree-preserving automorphism |
| the representation | **R-S12** `ofMQ_toMQ` | `toMQ` is `denK k` through `polyRingEquiv`; `ofMQ` inverts it on integer polynomials |
| one factor | **R-S13** `mem_rootsSq` | the assembly |
| `g` | **R-S14** `rootFinderFQ_complete` | Yun's factors (`squarefreeFactor_spec`) or the fast path (R-S5b); the filter keeps a root |

The executable lifts `ρ` (the spike's measured form, with smaller coefficients), and the proof
runs through `M`: the identity `M(lc·ρ) = lc^{n−1}·S̃(ρ)` transports R-S9's conclusion to `M`.
The spike's note stands: the proof may use the fixed-slope Newton, linked to the executable's
quadratic one by R-S10 (both are simple-root lifts modulo `(u)^N`). R-S9 as stated is the
quadratic one's correctness, which is needed either way, so that the executable's output is the
lift.

**Mathlib and CompPoly names used, each `#check`ed on the pinned versions (rule 1):**
`MvPolynomial.funext`, `MvPolynomial.schwartz_zippel_totalDegree` (not needed, see §5.1),
`num_dvd_of_is_root`, `den_dvd_of_is_root`, `isInteger_of_is_root_of_monic` (root namespace;
SCOPE.md's `Polynomial.`-prefixed names do not exist), `IsFractionRing.num`/`num_den_reduced`,
`MvPolynomial.totalDegree_mul_of_isDomain`, `MvPolynomial.totalDegree_le_of_dvd_of_isDomain`,
`MvPolynomial.homogeneousComponent`, `MvPolynomial.IsHomogeneous.mul`,
`MvPolynomial.sum_homogeneousComponent`, `MvPolynomial.homogeneousComponent_eq_zero`,
`MvPolynomial.coeff_mul`, `PerfectField.separable_iff_squarefree`, `Polynomial.separable_def`,
`Polynomial.Separable.squarefree`, `IsLocalization.integerNormalization(_spec)`,
`UniqueFactorizationMonoid (MvPolynomial (Fin 2) ℤ)` (an instance; `NormalizedGCDMonoid` is not,
and is not needed); `CPoly.polyRingEquiv`, `CPoly.fromCMvPolynomial`,
`CPoly.CMvPolynomial.coeff_restrictTotalDegreeOf`, `CPoly.CMvPolynomial.CHom`,
`CPoly.CMvPolynomial.eval₂`. `Polynomial.binomExpansion` is cited in R-S9's plan and is still to be
`#check`ed at the build. Mathlib has no `HenselianLocalRing (PowerSeries ℚ)` instance; none is used.

### 5.4 The spike's finding (the lead: record it)

**Under exact verification, lifting bugs cost completeness, never soundness.** The spike's first
two benchmark runs reported missed roots in M and K. The cause was a prototype bug:
`sp.Integer(1/9)` truncates to `0` and lost every non-integer root. There was also a Newton
ordering slip. Every wrong candidate those bugs produced failed exact verification. So the design
puts every candidate through `g(r) = 0` (R-S6 holds for any lifting, any point, any
representative), and the proof effort goes to completeness. The draft's mutation table shows the
same: every lifting mutant is caught by a missed root, and none produces a wrong one.

## 6. Part P: the producer's amendment (ADR 0039 D6c/Q4)

- **R-D17.** `FactorProducer.dynR K₀ K F := { dyn K₀ K with roots := fun R => (F.roots R).filter (· ≠ 0) }`.
  The root `0` is dropped: it would give a log with coefficient `0`, and `R(0) = res(a, d) ≠ 0` for
  the Rothstein–Trager resultant, so nothing is lost.
- **R-S15 (proved, `rfl`). Conservativity:** `dynR K₀ K (RootFinder.empty K₀) = dyn K₀ K`. `ofQ`
  and `logStageK_ofQ` are untouched, and `dyn`'s signed text is unchanged.
- **R-D18 / R-S16a (proved) / R-S16b.** `DynLikeR`: `DynLike` with `roots = []` replaced by sound,
  duplicate-free, nonzero roots. `DynLike → DynLikeR`, and `dynR` is `DynLikeR`.
- **R-S16 `logStageK_ok_genR`:** `logStageK_ok_gen` (ADR 0039) with `DynLikeR`, concluding that the
  logs' coefficients and arguments are nonzero in place of `logs = []`. Its proof generalizes
  `logPartBK_isSomeK`, `logPartBK_roots_okK` and `remK_mem_range_gen` from `rts = []`.

**Where `dynR` is used** is S2b-E1b's (`RunParamsE.dynOrc` with `dynR … (rootFinderFQ rep)`). Its
`TotalE` then takes `RepLawful rep`, as C-S2 does. Question Q2 asks whether R-S16 belongs here or in
E1b.

## 7. Stages and estimate (new lines)

| stage | content | lines |
|---|---|---|
| 59-I | Part R, Q, N: the interface, `rootSystemQ`, `FactorSystem.toRootSystem` with R-S3, `rootSystemNF` | 200–400 |
| 59-F1 | Part F code: `toMQ`/`ofMQ`, clearing, `luckyB`, `pt`, `newton`, `liftAt`, the paths, `rootsFQ`; R-S6, R-S7 | 450–800 |
| 59-F2 | representation and specialization lemmas: R-S12, `toMQ` through `polyRingEquiv`, `specQ` as a ring map, `pt` onto | 300–600 |
| 59-F3 | existence and squarefreeness: R-S5, R-S5b | 250–500 |
| 59-F4 | the degree bound R-S8 | 150–300 |
| 59-F5 | **Hensel uniqueness and truncation, R-S10 and R-S11** (trigger T1) | **500–900** |
| 59-F6 | Newton's correctness R-S9 | 200–400 |
| 59-F7 | assembly: R-S13, R-S14 | 200–400 |
| 59-P | Part P: `dynR`, `DynLikeR`, R-S16b, R-S16 | 400–900 |
| 59-T | tests (from Appendix B), statement check (`Test/Adr59Statements.lean` and its negative controls), mutations, lemma-map rows | 300–600 |
| **total** | | **2,950–5,800** |

This is above SCOPE.md's 2,250–4,400 for two reasons: Part P's totality generalization (R-S16;
SCOPE had 100–200 for the amendment and its conservativity only), and the representation layer
(59-F2), which SCOPE folded into the code. With the lead's ~2× calibration for composition proofs,
plan with the upper end. **Checkpoint 3,000; trigger 5,800.** Time: 8–12 working days.

## 8. Stop triggers (each stops for the lead)

- **T1 (the lead's):** 59-F5's Hensel uniqueness and truncation proofs exceed 900 lines. Stop
  before switching to R (one variable at a time), the recorded fallback.
- **T2:** total new lines exceed 5,800, or 3,000 at the checkpoint with less than half the
  statements proved.
- **T3:** any statement needs a hypothesis beyond the draft's (in particular, completeness needing
  more than `RepLawful`), or a signed definition must change.
- **T4: performance.** Compiled, on the S2b corpus's `k ≤ 2` resultants (measured at E1b's reach
  run, through `rootFinderFQ`), a root-finder call takes more than 10 s, or the run with `dynR` is
  more than 10% slower than with `dyn` on inputs whose residues are not in `K₀`.
- **T5:** CompPoly's multivariate modules (`CompPoly.Multivariate.MvPolyEquiv.Instances`,
  `.Restrict`) fail the axiom audit, or need anything beyond the pinned CompPoly (rule: never
  `lake update`).
- **T6:** a completeness counterexample: an input with a root in `FQ k` that the compiled finder
  misses (from the tests, the spike's cross-check, or a review).

## 9. Risks

- **R-S10 and R-S11** are the largest proofs, with no Henselian instance to use (T1, fallback R).
- **R-S5's clearing argument** goes through `FQ k → Frac(ℤ[c])` (`toFracHom`, ADR 0047) and
  `integerNormalization`; it is the least routine piece after R-S10.
- **Interpreted speed:** Yun over `FQ k` is slow in the interpreter (§5.1). The fast path avoids it
  on squarefree inputs, which are the producer's case: `dyn`'s `sqfree` already passes the
  squarefree part.
- **The representative:** completeness at run time relies on `Quot.unquot` being lawful, which no
  Lean statement can show; every use is checked (`rep?`), so an unlawful one costs completeness
  (an empty answer), never soundness. This is ADR 0055's trust position, unchanged.

## 10. Pre-sign-off checklist (CLAUDE.md)

### 10.1 Rule 9c table

| stage or checker | input | kind |
|---|---|---|
| `rootsFQ` | `g` | problem data (the producer's read squarefree part, computed by the run from `f`) |
| `rootsFQ` | `rep` | untrusted proposer, checked at every use (`rep?`); a witness, never problem data |
| `repsOf`, `clearQ` | the representatives | witnesses (checked pairs); the cleared polynomial is computed from them |
| `fastPoint`, `Nat.find` | the lucky point | computed by the finder (an enumeration), checked by `luckyB` |
| `liftAt` | `ρ₀`, `ρ_N`, `P` | computed; every candidate verified against `g` |
| `FactorSystem.linRoots` | the factorization | from the system (F2's, proved), each root re-checked by evaluation |
| `dynR` | `F` | the finder; its roots are checked by the log part's certificate (`checkOkK`) as today |

No problem data is supplied: the finder's only input that is not computed from `g` is `rep`, and
it is checked.

### 10.2 Degenerate settings (machine-checked: Appendix B)

| setting | statements | result |
|---|---|---|
| `g = 0` | R-D2 (`g ≠ 0`), R-S6, R-S14 | `rootsFQ` answers `[]` (guard); completeness excludes `g = 0` (every element is a root); `linRoots 0 = []` (guard, `NF`) |
| a nonzero constant | R-S14 | `[]` (guard) |
| the root `0` (a factor `z`, also `z³`) | R-S8 (the first nonzero coefficient, not `S̃₀`) | found once (guards). `dynR` drops it (guard) |
| repeated factors `(z − c₀)²(z + 1)` | R-S5b, R-S14 | the fast path declines (guard: no lucky point), Yun's slow path finds each root once (guard) |
| `lc` vanishing at the first point (`c₀ z − 1`) | `luckyB`, R-S5 | skipped; both roots found (guard) |
| the discriminant vanishing at small points (`c₀`, `c₀²` collide at `0, 1`) | `luckyB`, R-S5 | both found (guard) |
| constants only from `ℚ` | R-S14 | rational roots found (guard) |
| a distractor whose lift passes the integer check (`(z² − 1 − 4c₀)(z − 7)`: `±(1 + 2c₀)` reconstructed) | R-S6 | `liftAt` proposes 3 candidates (guard), verification keeps `7` (guard); this row catches M1 |
| no roots in `FQ k` (`z² − c₀`), and its honest twin `z² − c₀²` | R-S6, R-S14 | `[]`, and `±c₀` (guards) |
| the degree bound at its worst (`lc`, constant term of degree 4) | R-S8 | found (guard) |
| non-monic input | R-S14 | found (guard) |
| **degenerate witness: an unlawful `rep`** (every element read as `0`) | R-S6, R-S14's `RepLawful` | `[]`: sound, incomplete, so `RepLawful` is needed (guard) |
| a lawful `rep` with unreduced pairs (`2n/2d`) | R-S14 | the same roots (guard) |
| characteristic `p` | the interface | generic over `Field K`; R-S5 (separability), Yun's completeness and the instances need characteristic 0, which `FQ k`, `ℚ` and `NF P` have (`CharZero`); a characteristic-`p` instance would need its own completeness argument |
| the zero derivation | — | no derivation occurs in Parts R, Q, N, F; Part P's statements are ADR 0039's, whose towers have `d/dx` on the base |
| the empty finder | R-S15 | `dynR` is `dyn` (`rfl`) |
| a number field with no root (`z² − 3` over `ℚ(√2)`) and an asymmetric pair (`√2`, `1`) | R-S3 | `[]`, and both found (guards) |

**Outside the call-site shape (item 2).** The producer calls the finder on a squarefree read part.
The statements hold for every `g` (soundness) and every nonzero `g` (completeness), including
non-squarefree ones (the slow path, guarded).

### 10.3 Honest-input controls

Every "no root" exit has an honest twin that is not rejected: `z² − c₀` gives `[]`, and `z² − c₀²`
gives `±c₀`; `z² − 3` over `ℚ(√2)` gives `[]`, and `z² − 2` gives `±√2`; the unlawful `rep` gives
`[]`, and the lawful unreduced one gives the roots; the fast path's "no lucky point" falls through
to Yun, which finds the roots.

### 10.4 No unstated signatures

Every definition has a stated lemma: R-D1–R-D3 (the interface; R-S1, R-S3, R-S6, R-S14), R-D4
(R-S1), R-D5 (R-S2, R-S3), R-D6 (R-S3), R-D7–R-D8 (R-S12), R-D9 (R-S9), R-D10–R-D11 (R-S5, R-S5b),
R-D12 (R-S8), R-D13 (R-S5), R-D14 (R-S13), R-D15 (R-S6, R-S14), R-D16 (R-S7), R-D17 (R-S15,
R-S16b), R-D18 (R-S16a, R-S16).

### 10.5 Path coverage

`rootsFQ` has three exits: `g = 0`, the fast path, and the slow path (with `repsOf` or `GoodB`
failing inside it, answering `[]`). Each is guarded: `g = 0`; the honest rows (fast); the
repeated-root rows (slow, with a guard that the fast path declines); the unlawful `rep` (`repsOf`
fails). **End-to-end through the producer:** the `dynR` guard runs the finder inside `dynR`'s
`roots`. A path through `logStageK` with explicit roots over `K₀` is E1b's (it needs `dynOrc`);
recorded as an obligation there.

### 10.6 Stand-ins

None. The tests run the draft's code. The representative is the compiled `Quot.unquot`, which is
the runner's.

### 10.7 Failure-site table

| failure site | how it would fail | excluded by |
|---|---|---|
| a candidate that is not a root | lifting or reconstruction error | `rootsFQ_sound` (verification) |
| a root missed because no lucky point is tried | the search ends early | `exists_lucky` (the slow path's search), `squarefree_of_lucky` (the fast path is only taken when it proves squarefreeness) |
| a root missed because its specialization is not simple or not listed | an unlucky point | `exists_lucky`, `mem_rootsSq` |
| a root missed because `N` is too small | the degree bound | `lcRoot_poly`, `tr_shift_eq` |
| a root missed because Newton converges to another root or not at all | lifting | `newton_spec`, `hensel_unique` |
| a root missed in conversion | `ofMQ` rejects the true `P` | `ofMQ_toMQ` |
| a root of a repeated factor missed | non-squarefree input | `rootFinderFQ_complete` (Yun's factors) |
| an unlawful representative | wrong pairs | `rootsFQ_sound` (soundness), `exists_repLawful` (non-vacuity of `RepLawful`) |
| `linRoots` misses a root | the factorization omits a linear factor | `toRootFinder_complete` |
| the producer proposes `0` or a duplicate | a zero-coefficient log | `dynLikeR_dynR`, `logStageK_ok_genR` |
| the producer changes today's runs | conservativity | `dynR_empty` |
| no realization exists (item 10) | `RepLawful` unsatisfiable | `exists_repLawful` |

`check_failure_sites.py`: §10.7's output below (§12).

### 10.8 Mutation table

`~/scratch/adr59/mutants.json`, run with `scripts/mutate_common.py … --strict-listings`; output in §12.

### 10.9 Corpus reach

The finder has no corpus reach of its own; its reach is E1b's: S2b entries whose residues lie in
`K₀` and that need explicit logs. That is measured at E1b through `rischK₀E` with `dynR`, the Lean
entry point (item 9), not through the prototype.

### 10.10 Non-vacuity

`exists_repLawful` (proved): a lawful representative exists, so R-S14's hypothesis is
satisfiable. The instances `rootSystemQ` and `rootSystemNF` exist outright. Failure-site row "no
realization exists".

### 10.11 Routing conservativity

`dynR_empty` (proved, `rfl`): the producer with the empty finder is today's `dyn`. `ofQ` is not
touched. The routing change itself (using `dynR` in `RunParamsE.dynOrc`) is E1b's, and E1b's guard
must show an answer through `dyn`'s root sums unchanged by `dynR` when the residues are not in `K₀`.

## 11. Questions for the lead

- **Q1 (the representative; §5.2).** The `FQ k` finder takes ADR 0055's untrusted `rep`, sound for
  every `rep`, complete for a lawful one, with `RootFinder` (sound) separate from `RootSystem`
  (complete). Recommended. The alternative (a `Finset`-valued, representative-free interface) does
  not fit the list-ordered consumer.
- **Q2 (Part P's totality, R-S16).** In this ADR (estimate 400–900, included above), or moved to
  S2b-E1b, which first uses it? Recommended: here, since it is the finder's consumer contract and
  is testable without E1b's B1/K1.
- **Q3 (the degree bound).** The tight bound `totdeg lc + totdeg S̃ⱼ` (R-S8, through `num`/`den` in
  lowest terms), or the monic bound `(n−1)·totdeg lc + totdeg S̃ⱼ` (simpler: `P ∣ lc^{n−1}·S̃ⱼ`
  directly, about 100 lines less, larger `N`). Recommended: tight, as measured in the spike.
- **Q4 (the fast path).** It is an addition to the spike's design, made after the first draft did
  not finish its `k = 2` row (Yun over `FQ k`). It changes no statement (completeness holds on both
  paths). For your confirmation.

## 12. Compile record and checklist output

**Compile** (`notes/decisions/0059-draft/v1/assemble.sh`, then
`lake env lean notes/decisions/0059-draft/v1/All.lean` in `~/scratch/wt-adr59`, on `c1b8672f`,
with CompPoly's multivariate modules built): exit 0, no errors, 12 `declaration uses 'sorry'`
warnings (the statements R-S3, R-S5, R-S5b, R-S8–R-S14, R-S16b, R-S16), about 4 s. **Negative
controls:** a copy adding `#guard R0 (Z0 - C0 c0) == []` and a wrong two-variable root set fails at
both guards ("did not evaluate to `true`"). Note: `#guard` evaluates code that depends on a
`sorry`'d `Prop` (the `Nat.find` proof is erased); checked on a probe first.

**Mutation table** (`python3 scripts/mutate_common.py ~/scratch/adr59/mutants.json --root
~/scratch/wt-adr59 --strict-listings --timeout 300`; spec copied as
`0059-draft/v1/mutants.json`, output as `mutants.out`), exit 0:

| mutant | result |
|---|---|
| M1 no verification filter | caught (1; the integer-passing distractor row) |
| M2 precision `N = D` (no `+1`) | caught (5) |
| M3 lucky: no squarefree check | caught (8) |
| M4 lucky: no `lc` check | equivalent: implied by the degree check |
| M5 Newton: inverse not updated | caught (5) |
| M6 `clearQ`: own denominator multiplied | caught (5) |
| M7 `shiftBack`: wrong sign | caught (8) |
| M8 `linRoots`: sign slip | caught (1; the asymmetric `ℚ(√2)` row) |
| M9 `ofMQ` accepts non-integer coefficients | equivalent: such candidates are never roots, and verification rejects them |
| M10 `dynR` keeps `0` | caught (1) |
| M11 specialization at `−a` | caught (4) |
| M12 `evalZ` without inner truncation | equivalent: every caller truncates |
| M13 `tr` keeps total degree `n` | caught (4) |
| M14 Newton seed slope `1` | caught (13) |
| M15 lucky: no degree check | caught (2) |
| M16 Newton: precision `+1` instead of doubling | equivalent: the fuel still reaches `N`; slower |
| M17 `pt`: nonnegative first coordinate | equivalent: still an infinite grid, so R-S5 holds |

`summary: 12 caught, 5 equivalent, 0 required by a statement, 0 unexplained survivors`. The first
run had M1 surviving: no test produced a wrong candidate. The distractor row above was added for it
(§5.4's finding as a test).

**Failure-site table** (`python3 scripts/check_failure_sites.py notes/decisions/0059-root-finder.md
--section "10.7 Failure-site table" --draft notes/decisions/0059-draft/v1/Draft.lean --root .`):
`failure-site check passed (12 rows, …)`, exit 0 (`0059-draft/v1/fs.out`). The first run failed one
row citing `Nat.find` (not a draft name); the cell now cites `exists_lucky` alone.

**The spike's cross-check:** the three `FQ 1` rows are the spike's `k = 2` cases
(`bench3.log`), and all are found by the draft's code.

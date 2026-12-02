# ADR 0059: a root finder over the constant field `K₀`

**Status:** **Signed off (2026-12-02), with the review's findings folded in (v2, §13).** The
review is `notes/reviews/2026-12-02-adr59.md`. The Lean texts are `notes/decisions/0059-draft/v2/`
(`Draft.lean`: definitions R-D1–R-D18 with R-D14b′, 23 theorems, 13 of them `sorry`; `Tests.lean`:
62 guards, every one passing). The record of v2's checks is §13; §1–§12 are v1's text, with the
signed-off changes marked **(v2)** in place. Draft v1 (`0059-draft/v1/`, `a85899a0`) is kept as
reviewed. The lifting is option M (multivariate truncation); option R is the recorded fallback (T1).
Reserved in `RESERVED.md` (`358483f1`).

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

The sign-off (2026-12-02):

> ADR 0059 signed off, with the review's findings folded in: M-1 state
> completeness for any lucky point and drop GoodB from R-S8 (R-S5b
> not needed for completeness); M-2 state that lawful representatives
> give the same root set (order immaterial) and record that E1b's
> cited-question statements need RepLawful; M-3 replace the fixed 64
> fast-path points with an input-derived bound (on a suitable line,
> past deg(lc) + deg(disc) bad points a lucky point is guaranteed when g
> is squarefree), so Yun runs only on non-squarefree g, with the
> review's stalling k = 1 input as a timing guard; L-1 the lemma name;
> L-2 M4's (and M9's, M17's) reasons corrected; L-3 Monic dropped from
> Hensel uniqueness; L-4 the reviewer's zero-multiplier,
> reparametrization and empty-finder-incomplete tests made permanent,
> the zero-derivation row corrected; L-5 T1 covering 59-F5 and 59-F6
> together. Copy the review into notes/reviews/ with the provenance
> check; remove the reviewer's worktree. Then build ADR 0059 under its
> triggers.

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
3. **The fast path** (`fastPoint`): the first lucky point for `g̃` itself. Lucky (`luckyB`): the
   specialization keeps its degree, its leading coefficient is nonzero, and `gcd(g̃ₐ, g̃ₐ′) = 1`.
   **(v2, M-3)** The points searched are the grid `{zig 0, …, zig D}^{k+1}` (`gridPt`), with the
   input-derived `D = totdeg(lc S̃) + (2n − 1)·e` (`fastBound`, R-D14b′; `e` bounds the coefficients'
   total degrees), which bounds `totdeg(lc·Res(S̃, S̃′))`. So a squarefree `g` always has a lucky point
   there (R-S19, Schwartz–Zippel), and Yun runs only on non-squarefree `g`. v1 searched the fixed
   points `pt 0 … pt 63`; the review's `k = 1` input defeated all 64, and Yun then did not finish in
   600 s. Completeness at the returned point is R-S13′, whatever the point (M-1).
4. **The slow path:** if no lucky point is found there (so `g` is not squarefree, by R-S19), `squarefreeFactor g` (validated Yun over
   `FQ k`, complete in characteristic 0: `squarefreeFactor_eq_some`), then for each factor `S` a
   lucky point by `Nat.find` over R-S5 (existence), guarded by the decidable `GoodB` (`S ≠ 0`,
   `gcd(S, S′) = 1` over `FQ k`, `ps` represent `S`).
5. **The lifting at the point** (`liftAt`): `N = totdeg(lc S̃) + totdeg(S̃ⱼ) + 1`, where `S̃ⱼ` is the
   first nonzero coefficient. For each rational root `ρ₀` of `S̃ₐ` (`fastRationalRoots`), run
   quadratic Newton in `ℚ[u]/(u)^N` with `u = c − a` (`newton`: root and inverse of `S′(root)`, each
   doubling precision, as the spike's `lift_M`). Reconstruct `P = tr_N(lc·ρ_N)` shifted back, keep
   it if its coefficients are integers (`ofMQ`), and form the candidate `P / lc`.
6. **Verify:** keep `r` only if `g(r) = 0` in `FQ k` (decided), then deduplicate.

`pt` enumerates `ℤ^{k+1}` by `Nat.unpair` and `0, −1, 1, −2, …` per coordinate. The slow path's
existence of a lucky point (R-S5) comes from `MvPolynomial.funext` over the infinite domain `ℤ`, not
from a box bound. **(v2)** The fast path's bound does use Schwartz–Zippel and a resultant degree
bound, for liveness only (R-S19): no soundness or completeness statement depends on it.

**(v2) A grid, not a line (M-3).** The lead's wording was a suitable line with `deg(lc) + deg(disc)`
bad points. For `k = 0` the grid is that line. For `k ≥ 1`, whether a given line is suitable (the
restriction of `lc·disc` to it nonzero) is not known without computing the discriminant over `ℤ[c]`,
which is the cost being avoided. A grid of side `D + 1` is guaranteed by Schwartz–Zippel
(`MvPolynomial.schwartz_zippel_totalDegree`, `#check`ed) with no such choice. The cost moves to
non-squarefree `g` at `k ≥ 1`, which tries up to `(D + 1)^{k+1}` cheap points before Yun; the
producer does not call the finder on such `g` (`dyn`'s `sqfree` passes the squarefree part). For the
lead's attention at the build's first report. `Nat.find` follows ADR 0051's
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
| ~~a lucky point proves squarefree~~ | ~~R-S5b~~ **(v2: removed, M-1)** | not needed for completeness: R-S13′ holds at any lucky point. Q4's argument (a square factor specializes to one of full degree) stays as documentation |
| the fast path finds a point | **R-S19** `fastPoint_isSome` **(v2, M-3; liveness)** | `S̃ = Δ·g` squarefree over `Frac(ℤ[c])`, so `r = Res(S̃, S̃′) ≠ 0` (`Polynomial.resultant_ne_zero`); `totdeg r ≤ (2n − 1)·e` (`Polynomial.sylvester`, `Matrix.det_apply`, `MvPolynomial.totalDegree_finsetSum`/`finsetProd`); Schwartz–Zippel on the grid; there `Res(S̃ₐ, S̃ₐ′) = r(a) ≠ 0` (`resultant_map_map`), so coprime (`resultant_eq_zero_iff`) |
| the degree bound | **R-S8** `lcRoot_poly` **(v2: hypotheses `repsOfSpec S ps` and `S ≠ 0`, not `GoodB`; M-1)** | in lowest terms over the UFD `ℤ[c]`, `den ∣ lc(S̃)` (`den_dvd_of_is_root`) and `num ∣ S̃ⱼ` (`num_dvd_of_is_root`), so `P = lc·ρ ∈ ℤ[c]` with `totdeg P ≤ totdeg lc + totdeg S̃ⱼ < N` |
| the specialization | inside R-S13 | `ρ(a) = P(a)/lc(a)` is a root of the squarefree `S̃ₐ`, listed by `mem_fastRationalRoots_of_eval_eq_zero`, simple |
| Newton is correct | **R-S9** `newton_spec` | `ord_{≥m}` is multiplicative (`MvPolynomial.coeff_mul`: total degrees add); Taylor (`Polynomial.binomExpansion`); induction over `go` |
| Hensel uniqueness | **R-S10** `hensel_unique` **(v2: without `M.Monic`, L-3)** | with `M(Z) = lc^{n−1}·S̃(Z/lc)`: `M(P) − M(Q) = δ·W` with `W(0) = M′(P(0)) ≠ 0`; the lowest homogeneous component of `δ` vanishes (`IsHomogeneous.mul`); induction. Since `M(lc·ρ_N) = lc^{n−1}·S̃(ρ_N) ≡ 0`, the lifted `tr_N(lc·ρ_N)` and `P` agree mod `(u)^N` |
| truncation | **R-S11** `tr_shift_eq` | `tr_N p = p` when `totdeg p < N`; the shift is a degree-preserving automorphism |
| the representation | **R-S12** `ofMQ_toMQ` | `toMQ` is `denK k` through `polyRingEquiv`; `ofMQ` inverts it on integer polynomials |
| any lucky point | **R-S13′** `mem_liftAt` **(v2, M-1)** | for checked `ps` of a nonzero `S` and any `a` with `luckyB`: every root is a candidate. The assembly of R-S8–R-S12 |
| one factor | **R-S13** `mem_rootsSq` | `Nat.find`'s point is lucky; R-S13′ |
| `g` | **R-S14** `rootFinderFQ_complete` | the fast path: R-S13′ at its point; the slow path: Yun's factors (`squarefreeFactor_spec`) and R-S13; the filter keeps a root |
| the set, not the order | **R-S17** `RootFinder.perm_of_complete` (proved), **R-S17b** `rootsFQ_perm` **(v2, M-2)** | two complete finders list the same roots up to order; so do two lawful representatives |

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
`CPoly.coeff_restrictTotalDegreeOf` **(v2, L-1: v1 cited
`CPoly.CMvPolynomial.coeff_restrictTotalDegreeOf`, which does not exist)**, `CPoly.CMvPolynomial.CHom`,
`CPoly.CMvPolynomial.eval₂`, `Polynomial.binomExpansion` (**v2: `#check`ed**; a subtype
`{k // eval (x+y) f = eval x f + eval x f′ * y + k * y²}`). **(v2, for R-S19 and M-2):**
`Polynomial.resultant`, `Polynomial.sylvester`, `Polynomial.resultant_ne_zero`,
`Polynomial.resultant_map_map`, `Polynomial.resultant_eq_zero_iff`,
`MvPolynomial.schwartz_zippel_totalDegree`, `MvPolynomial.totalDegree_finsetSum`,
`MvPolynomial.totalDegree_finsetProd`, `Matrix.det_apply`, `List.perm_ext_iff_of_nodup`,
`List.Perm.prod_eq` (`~/scratch/adr59/v2/Names.lean`). Mathlib has no `HenselianLocalRing (PowerSeries ℚ)` instance; none is used.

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
E1b. (The lead decided: here.)

**(v2, M-2) What depends on the representative.** For a lawful `rep` the finder is complete, so its
root *set* is canonical (R-S17b), and `rest = divR Rq (linK rts)` does not depend on the order
(**R-S18** `divR_linK_perm`, proved). So `rest`, and every sub-problem the log part splits or cites,
is the same for every lawful representative; only the order of the explicit logs in the answer
varies, a freedom the statements allow (machine-checked: the review's `Ord.lean` gives two lists
with one set; Appendix guard `gO`). For an unlawful `rep` or the empty finder, `rest` depends on
which `rep?` checks pass. **Recorded for E1b:** its cited-question and `unknown` statements must take
`RepLawful rep` (or name the finder as a parameter of the run), not only `TotalE`.

## 7. Stages and estimate (new lines)

| stage | content | lines |
|---|---|---|
| 59-I | Part R, Q, N: the interface, `rootSystemQ`, `FactorSystem.toRootSystem` with R-S3, `rootSystemNF` | 200–400 |
| 59-F1 | Part F code: `toMQ`/`ofMQ`, clearing, `luckyB`, `pt`, `newton`, `liftAt`, the paths, `rootsFQ`; R-S6, R-S7 | 450–800 |
| 59-F2 | representation and specialization lemmas: R-S12, `toMQ` through `polyRingEquiv`, `specQ` as a ring map, `pt` onto | 300–600 |
| 59-F3 | existence: R-S5 **(v2: R-S5b removed)** | 200–400 |
| 59-F3b | **(v2)** the fast path's liveness R-S19: the resultant's total degree, Schwartz–Zippel on the grid, specialization of the resultant | 250–450 |
| 59-F4 | the degree bound R-S8 | 150–300 |
| 59-F5 | **Hensel uniqueness and truncation, R-S10 and R-S11** (trigger T1) | **500–900** |
| 59-F6 | Newton's correctness R-S9 | 200–400 |
| 59-F7 | assembly: R-S13′, R-S13, R-S14; **(v2)** R-S17b, R-S18 | 250–450 |
| 59-P | Part P: `dynR`, `DynLikeR`, R-S16b, R-S16 | 400–900 |
| 59-T | tests (from Appendix B), statement check (`Test/Adr59Statements.lean` and its negative controls), mutations, lemma-map rows | 300–600 |
| **total** | | **2,950–5,800** (v1); **v2: 3,200–6,200** |

This is above SCOPE.md's 2,250–4,400 for two reasons: Part P's totality generalization (R-S16;
SCOPE had 100–200 for the amendment and its conservativity only), and the representation layer
(59-F2), which SCOPE folded into the code. With the lead's ~2× calibration for composition proofs,
plan with the upper end. **Checkpoint 3,000; trigger 5,800.** Time: 8–12 working days.
**(v2)** R-S19 (M-3) adds 250–450, R-S5b's removal saves about 50, and M-2's lemmas about 50: total
3,200–6,200. T2's trigger moves to 6,200, the lead's amendment's own cost; the checkpoint stays at
3,000.

## 8. Stop triggers (each stops for the lead)

- **T1 (the lead's; v2, L-5):** 59-F5 and 59-F6 together (Hensel uniqueness, truncation and
  Newton's correctness, R-S9–R-S11, which share the `ord_{≥m}` machinery) exceed **1,300** lines (the
  sum of their upper estimates). Stop before switching to R (one variable at a time), the recorded
  fallback. **What R saves:** the ideal `(u)` is principal, so the order is a valuation (`ord` of a
  product is a sum, by `Polynomial`'s `X`-adic order) and no homogeneous components are needed; R
  still needs a univariate Newton correctness proof and Hensel uniqueness, so R saves the
  multivariate bookkeeping, not the lifting proofs.
- **T2:** total new lines exceed 5,800 (v2: 6,200), or 3,000 at the checkpoint with less than half the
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
  squarefree part. **(v2, M-3)** v1's claim held only when a lucky point was among the first 64; the
  input-derived grid makes it hold for every squarefree input (R-S19), and the review's stalling
  `k = 1` input is a timing guard.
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
it is checked. **(v2, M-2) Dependence on checked answers:** the list depends on `rep` and on the
lucky point only in its order for a lawful `rep` (R-S17b); `rest` not at all (R-S18). For an
unlawful one, completeness is lost, so E1b's cited-question statements take `RepLawful` (§6).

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
| the zero derivation | R-S16, R-S16b | no derivation occurs in Parts R, Q, N, F. **(v2, L-4: corrected)** Part P's statements are generic in the derivation: `logStageK0_dyn_ok` runs with `D = 0` on `K₀`, and the base-stage use is `@dynR K₀ K₀ (selfConst K₀) F` (the Part P guard), with `DynLikeR` from R-S16b and `selfConst_lawful` |
| the empty finder | R-S15, **R-S20 (v2, L-4)** | `dynR` is `dyn` (`rfl`); the empty finder is not complete (`RootFinder.empty_not_complete`, proved; guard) |
| **(v2, L-4) zero multipliers:** lawful representatives with pairs multiplied by `c₀(c₀ − 1)` (vanishing at the first points) and by `−1` | R-S8, R-S13′, R-S14 | the same roots, on `FQ 0`, `FQ 1` and a repeated root (guards `repZ`, `repNeg`) |
| **(v2, L-4) reparametrization:** `c₀ ↦ c₀ + 5`, `c₀ ↦ 1/c₀`, `d₀ ↔ d₁` | R-S14 | the same roots (guards) |
| **(v2, M-3)** `lc` vanishing at every one of v1's first points: `k = 0` (`Π_{i=−4}^{4}(c₀ − i)`) and the review's stalling `k = 1` input | R-S19 | the fast path finds a lucky point (guards), and both roots are found (guards); the `k = 1` row is the timing guard |
| **(v2, M-3)** a discriminant vanishing at `c₀ ∈ {0, ±1, ±2, ±3}` with `lc = 1` | R-S19 (`fastBound` counts the discriminant) | the fast path finds a point (guard; catches M19) |
| **(v2, M-2)** two lawful representatives on `(z − c₀ − 1)(z + 3c₀)(z + 2)` | R-S17b | the same set (guard) |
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

Every definition has a stated lemma: R-D1–R-D3 (the interface; R-S1, R-S3, R-S6, R-S14, R-S20), R-D4
(R-S1), R-D5 (R-S2, R-S3), R-D6 (R-S3), R-D7–R-D8 (R-S12), R-D9 (R-S9), R-D10–R-D11 (R-S5,
R-S13′), R-D12 (R-S8), R-D13 (R-S5), R-D14 (R-S13), R-D14a (R-S13′), R-D14b/R-D14b′ (R-S13′,
R-S19), R-D15 (R-S6, R-S14, R-S17b), R-D16 (R-S7), R-D17 (R-S15,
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
| a root missed because no lucky point is tried | the search ends early | `exists_lucky` (the slow path's search; **v2:** the fast path declining only costs time, the slow path follows) |
| a root missed on the fast path **(v2, M-1)** | the fast path's point | `mem_liftAt` (completeness at any lucky point) |
| the slow path reached on squarefree input **(v2, M-3)** | the fast path's bound too small | `fastPoint_isSome` (liveness) |
| `rest` depends on the representative **(v2, M-2)** | the order of the roots | `rootsFQ_perm`, `divR_linK_perm` |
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

## 13. Sign-off (2026-12-02): v2, the review's findings folded in

The lead signed off with the review's findings folded in (§0). The review and its provenance check
are `notes/reviews/2026-12-02-adr59.md`. v2's Lean texts are `notes/decisions/0059-draft/v2/`
(`Draft.lean`, `Tests.lean`, `TestsBody.lean`, `assemble.sh`, `mutants.json`, `mutants.out`,
`fs.out`).

### 13.1 The changes, by finding

| finding | change | where |
|---|---|---|
| M-1 | **R-S13′ `mem_liftAt`**: completeness at any lucky point, for checked `ps` of a nonzero `S`, without squarefreeness. R-S13 and both paths of R-S14 are its corollaries. **R-S8** takes `repsOfSpec S ps` and `S ≠ 0` instead of `GoodB`. **R-S5b removed** (Q4's argument kept as documentation, §5.3). Failure-site rows corrected and added | §5.3, §10.7; `Draft.lean` |
| M-2 | **R-S17** `RootFinder.perm_of_complete` (proved), **R-S17b** `rootsFQ_perm` (from R-S14): lawful representatives give the same set. **R-S18** `divR_linK_perm` (proved): `rest` does not depend on the order. Recorded: E1b's cited-question and `unknown` statements take `RepLawful` | §6, §10.1 |
| M-3 | **R-D14b′ `fastBound`** and the grid `gridPt` replace the 64 fixed points; **R-S19 `fastPoint_isSome`** (liveness: a squarefree `g` always takes the fast path). The review's `k = 1` input is a timing guard. A grid rather than a line: §5.1 | §5.1, §5.3, §7, §9 |
| L-1 | `CPoly.coeff_restrictTotalDegreeOf`; `Polynomial.binomExpansion` `#check`ed | §5.3 |
| L-2 | M4's, M9's and M17's reasons corrected (M17 renamed "every coordinate nonnegative") | `mutants.json`, §13.3 |
| L-3 | R-S10 without `M.Monic` | §5.3; `Draft.lean` |
| L-4 | The review's rows made permanent (structural zeros, factors without roots, repeated roots, bad loci, two variables, the tight bound, a shared factor, the partly unlawful `rep`, `repZ`, `repNeg`, reparametrizations); **R-S20** `RootFinder.empty_not_complete` (proved) and its guard; the zero-derivation row corrected | §10.2; `Tests.lean` |
| L-5 | T1 covers 59-F5 and 59-F6 together (1,300 lines); what R saves | §8 |

Statement count: 23 theorems in `Draft.lean`, 13 `sorry` (R-S3, R-S5, R-S8–R-S14, R-S13′, R-S16b,
R-S16, R-S19); R-S17b is proved from R-S14. Proved: R-S1, R-S2, R-S6, R-S7, R-S15, R-S16a, R-S17,
R-S18, R-S20, and the helper `linK_eq_prod`.

### 13.2 Compile record

`notes/decisions/0059-draft/v2/assemble.sh`, then `lake env lean notes/decisions/0059-draft/v2/All.lean`
in `~/scratch/wt-adr59` (memory-capped): exit 0, no errors, 13 `declaration uses 'sorry'` warnings,
63 guards, 9.5 s. **Negative controls** (`~/scratch/adr59/v2/Neg.lean`: a copy with three wrong
guards appended: the `k = 1` timing row with a root dropped, the M-2 row with a root dropped, and
`fastPoint` claimed to succeed on `(z − c₀)²(z + 1)`): each fails with "did not evaluate to `true`".
The two lawful representatives of the M-2 row pick different lucky points (`[0]` and `[-1]`;
`#eval`), and the guard checks they give the same set.

**Failure-site table** (`python3 scripts/check_failure_sites.py notes/decisions/0059-root-finder.md
--section "10.7 Failure-site table" --draft notes/decisions/0059-draft/v2/Draft.lean --root .`):
`failure-site check passed (15 rows, draft notes/decisions/0059-draft/v2/Draft.lean)`, exit 0
(`0059-draft/v2/fs.out`).

### 13.3 Mutation table (v2)

`python3 scripts/mutate_common.py ~/scratch/adr59/mutants-v2.json --root ~/scratch/wt-adr59
--strict-listings --timeout 300` (spec copied as `0059-draft/v2/mutants.json`, output as
`mutants.out`), exit 0, 13 m 28 s:

| mutant | result |
|---|---|
| M1 no verification filter | caught (1) |
| M2 precision `N = D` | caught (12) |
| M3 lucky: no squarefree check | caught (17) |
| M4 lucky: no `lc` check | equivalent (**v2, L-2:** the reason corrected: the `lc` conjunct is implied except for a length-1 list `[l]` with `l(a) = 0`, where `gcdMonic 0 0 = 0 ≠ 1` rejects the point anyway) |
| M5 Newton: inverse not updated | caught (20) |
| M6 `clearQ`: own denominator multiplied | caught (14) |
| M7 `shiftBack`: wrong sign | caught (22) |
| M8 `linRoots`: sign slip | caught (1) |
| M9 `ofMQ` accepts non-integer coefficients | equivalent (**v2, L-2:** a numerator-only candidate is verified like any other; when it is a root, it is one the true reconstruction also gives, so only order or `dedup`'s choice changes) |
| M10 `dynR` keeps `0` | caught (1) |
| M11 specialization at `−a` | caught (21) |
| M12 `evalZ` without inner truncation | equivalent (every caller truncates) |
| M13 `tr` keeps total degree `n` | caught (6) |
| M14 Newton seed slope `1` | caught by the 300 s timeout (v1: 13 guards; in v2 the `k = 1` timing row's wrong lift is what runs long) |
| M15 lucky: no degree check | caught (11) |
| M16 Newton: precision `+1` instead of doubling | equivalent |
| M17 `pt`: every coordinate nonnegative | equivalent (**v2, L-2:** renamed and the reason corrected: the mutated equation is `pt`'s recursive case, so all of `ℕ^{k+1}`) |
| **M18 (v2)** fast path: one point only | caught by the 300 s timeout: the fast path declines, Yun runs on the `k = 1` timing row. This is the timing guard working as the lead asked (M-3); the value-level guards (`fastPoint … isSome` on `gS`, `gS1`) precede it in the file but cannot be counted once the file times out |
| **M19 (v2)** fast bound: `lc` only | caught (1: the discriminant row with `lc = 1`) |
| **M20 (v2)** grid: one digit for every coordinate | caught (1: `gDiag`, `lc = d₀ − d₁`, added for it; the first run had M20 surviving) |

`summary: 15 caught, 5 equivalent, 0 required by a statement, 0 unexplained survivors [] … 2 caught
by a timeout ['M14', 'M18']`. The harness warns that M14 and M18 are caught only by the timeout; for
M18 that is the timing guard by design, and M14 was caught at value level in v1 (§12).

## 14. Build (2026-12-02): every statement proved

Branch `adr59-build` (pushed; head `fb9d8a72` before this record). **Nothing is unproved**: the 23 signed
theorems (R-S1–R-S3, R-S5–R-S14, R-S13′, R-S15, R-S16a, R-S16b, R-S16, R-S17, R-S17b, R-S18, R-S19,
R-S20) are proved in `Risch/Roots/`, with only `propext`, `Classical.choice` and `Quot.sound`
(`scripts/check_axioms.sh`: passed, 33,276 declarations). `lake build`: rc 0. Pre-flight tier 0: passed.
`check_lemma_map.py` (full): passed, rows RISCH-0059-1 to -3.

### 14.1 Lines by stage (new lines; estimate §7)

| stage | files | lines | estimate |
|---|---|---|---|
| 59-I | `Roots/Interface`, `Roots/OfFactor` | 182 | 200–400 |
| 59-F1 | `FQ/Code`, `FQ/Roots` | 260 | 450–800 |
| 59-F2 | `FQ/Repr`, `FQ/OfMQ` | 300 | 300–600 |
| 59-F3 | `FQ/Lucky` (R-S5) | 172 | 200–400 |
| 59-F3b | `FQ/Live` (R-S19) | 205 | 250–450 |
| 59-F4 | `FQ/Bound` (R-S8) | 136 | 150–300 |
| 59-F5 + 59-F6 | `FQ/Lift` (R-S9, R-S10, R-S11) | **476** | 700–1,300 (**T1: 1,300**) |
| 59-F7 | `FQ/Complete` (R-S13′, R-S13, R-S14, R-S17b) | 479 | 250–450 |
| 59-P | `Roots/Producer`, `Roots/TotalR` (R-S16) | 604 | 400–900 |
| 59-T | `Test/Adr59{Interface,Producer,FQ}` 364, `Test/Adr59Statements` 585 (generated), the generator and negative control 327 | 1,276 | 300–600 |
| **total** | `Risch/` 2,814; tests and scripts 1,276 | **4,090** | 3,200–6,200 |

59-F7 is 29 lines over its upper estimate (it carries the monic transform `monicT` and the `repsOf`
lemmas); 59-T is over because the generated statement file pins 25 definitions as well as the theorems.

### 14.2 Triggers

- **T1** (59-F5 + 59-F6 over 1,300): not fired, 476. Option R was not needed. Hensel uniqueness
  (R-S10) is proved by the lowest-degree coefficient of `P − Q` against `W(0) = M′(P)(0)`, with no
  homogeneous components.
- **T2** (total over 6,200, or the checkpoint): not fired, 4,090 with the generated file.
- **T3** (a hypothesis beyond the draft's, or a signed definition changed): not fired. Two
  differences from the draft's text, both recorded by the statement check:
  - **R-S16b** drops the draft's unused `[CharZero K₀] [CharZero K]` (they came from the draft's
    section variables). This makes the statement more general. The check pins it without them.
  - **R-S16**'s binders were first built in another order (`[Differential K]` before `ι`,
    `fp`). The statement check found this, and it was moved to the draft's order
    (`d355d0e7`), with no change of content.
- **T4** (performance): to be measured at E1b's reach run (as planned). Interpreted, the whole
  `Test/Adr59FQ.lean` (63 finder guards and 5 path guards) runs in about 11 s, the review's `k = 1`
  stalling input included.
- **T5** (CompPoly's multivariate modules): the axiom audit passed with them imported.
- **T6** (a completeness counterexample): none. Completeness is now a theorem (R-S14).

### 14.3 Path coverage (§10.5) and routing conservativity (§10.11)

`Test/Adr59FQ.lean` runs the base log stage (`logStageK`, `D = 0` on `K₀`) through `dynR`:
- Over `ℚ(c₀)`, `∫ 1/(x² − c₀²)` answers with two explicit logs and no root sum (`dyn`: one root
  sum), and the `ok` passes `checkOkK`.
- Over `ℚ` with `ℚ`'s finder, `∫ 1/(x² − 1)` does the same.
- **Conservativity:** `∫ 1/(x² − c₀)`, whose residues are not in `ℚ(c₀)`, answers through `dynR` as
  through `dyn` (one root sum).

### 14.4 Proof helpers not in the signed text (untrusted, no statement depends on their shape)

- `Small`: `(u)^m` by coefficients.
- `polyZ`, `polyOf`, `polyQ`, `Φ`, `ZQ`, `shiftM`.
- `monicT`: the monic transform. Its identities are `eval_monicT`, `monicT_comp` and
  `eval_derivative_monicT`.
- `ofMQStep`, `monoP`.
- `noRootsFP`: the producer without its roots, through which ADR 0039's lemmas are reused.
- `restK_spec`, `psiF_logTermK`: the `K₀` versions of `restQ_spec` and `psiF_logTerm`.

### 14.5 For the lead before the gate

- **Trust-base items** (CLAUDE.md: statement checks and their negative-control scripts, and the CI
  scripts), for sign-off before the gate merge:
  - `Test/Adr59Statements.lean`, generated by `scripts/gen_adr59_statements.py`: 23 theorems in the
    draft's text, and 25 definitions and structures pinned.
  - `scripts/test_adr59_statements.py`: 16 perturbations, each failing; the unchanged and
    whitespace-only copies pass. Output: `Adr59Statements negative control passed (2 positive, 16
    negative controls)`.
  - One new step in `scripts/fullsuite.sh` that runs it.
- **M-3's grid** (§5.1): for `k ≥ 1` the fast path searches a grid of side `D + 1`, not a line.
  R-S19 is proved for it.
- **The mutation table** is the draft's (§13.3). The built code is the draft's code, moved into
  `Risch/` without change of the definitions the spec mutates.

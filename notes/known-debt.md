# Known debt

The repository-wide list of known debt (the lead, 2026-11-23; CLAUDE.md rule 19): code that is
correct but duplicated, slower than it needs to be, or otherwise worth revisiting, recorded so it
is not lost. One entry per item, each giving:

- **What:** what the debt is;
- **Where:** where it is;
- **Why it is debt:**
- **Suggested fix:**
- **Found by:** which ADR or review found it.

An ADR may record debt in its own text; its entry here is then a pointer, whose **Where** cites
the ADR section and may stand in for **Why it is debt** and **Suggested fix** ("Where and fix").

**IDs** (the lead, 2026-12-17): entries 1–55 keep their numbers. Every new entry is headed
`## YYYY-MM-DD-slug. Title` (the date it is written, a short slug of lowercase letters, digits
and single hyphens) and cited as "known debt YYYY-MM-DD-slug"; append it at the end. IDs cannot
collide between branches, and this file merges with git's union driver (`.gitattributes`).
`scripts/check_known_debt.py` (pre-flight, `docs_only.sh`) checks the headings.

Entries are scheduled only by the lead. When one is resolved, say so in the entry and keep the
entry.

**Citations are by name, never by line number** (names are stable, line numbers go stale):

- code: the file, then the declarations in it, as `` `Risch/Dir/File.lean` (`declName`, …) ``; a
  declaration without a name (an anonymous `instance`) is cited by its header text, as
  `` (`instance : BEq (NF P)`) ``;
- an ADR section: the file, then the heading or the bold paragraph label, as
  `` `notes/decisions/NNNN-….md` § "Heading" ``; a label quoted up to "…" stands for its prefix.

## 1. `noPosIntRootX` scans every integer up to Cauchy's bound

- **What:** the executable "no positive integer root" check evaluates `r(n)` for every
  `1 ≤ n ≤ cauchyBoundX r`, building `List.range (cauchyBoundX r)` strictly.
- **Where:** `Risch/Exp/PolyStages.lean` (`noPosIntRootX`, `cauchyBoundX`, `noPosIntRootX_iff`);
  the spec `noPosIntRootX_iff` relates it to `NoPosIntRootQ`.
- **Why it is debt:** the bound is `⌈Σ|cᵢ/lc|⌉ + 1`, so it grows with `r`'s coefficients. Large
  coefficients make the check slow and memory-heavy, although the answer depends only on the
  rational roots.
- **Suggested fix:** decide it with the verified `factorQ` (`Risch/Fac/Defs.lean` (`factorQ`);
  `Risch/Fac/FactorQ.lean` (`factorQ_eq`, `factorQ_spec`, `factorQ_certified`)). That finds the
  rational roots exactly, at a cost set by the degree. Connect it by a `@[csimp]`-style equivalence
  or a checked fast path, and add a guard on a polynomial with large coefficients. Low priority
  (efficiency after completeness).
- **Found by:** the lead's review notes, 2026-11-23.

## 2. Route (b)'s duplicated proofs (about 450 lines)

- **What:** `exists_checkK5Rest` and `witnessExt_holds_F` restate `exists_checkK5_of` (217 lines)
  and `witnessExt_holds_of` (231 lines) instead of wrapping them. The originals:
  `Risch/G5/CompCertK.lean` (`exists_checkK5_of`), `Risch/G5/WAssembly.lean` (`witnessExt_holds_of`).
- **Where and fix:** `notes/decisions/0054-m1-complete-g5.md` § "Item 7 (the lead's decision,
  2026-11-23)…" § "Known debt (route (b) duplication)…".
- **Found by:** the lead's decision on ADR 0054 item 7, 2026-11-23.

## 3. `unram_rows_of_coeff` repeats `unram_coeff`'s column identity (about 25 lines)

- **What:** the completeness side (`unram_rows_of_coeff` in `Risch/AlgC/M1/OrdRedConv.lean`, over
  an extension field) repeats the soundness side's column identity (`unram_coeff` in
  `Risch/AlgC/M1/OrdRedRows.lean`, over `ZMod p`).
- **Where and fix:** ADR 0054, "Known debt (ordRed's column identity; lead, 2026-11-23)".
- **Pending:** on branch `m1f` as of 2026-11-23, not yet on `main`; its citations become checkable
  when that branch lands, and its merge turns this into a cited entry.
- **Found by:** the lead, 2026-11-23.

## 4. Brute-force root finding mod `p` (`O(p)` per call)

- **What:** roots modulo a prime are found by evaluating at every residue: `candidatesModP` by
  `(List.range p).filter`, `noRootMod` by `(List.range q).all`.
- **Where:** `Risch/Rational/FastRoots.lean` (`candidatesModP`) and `Risch/Rational/NoRootMod.lean`
  (`noRootMod`).
- **Why it is debt:** the cost is linear in `p`, where root finding mod `p` (gcd with
  `x^p − x`, then splitting) is polynomial in `log p` and the degree.
- **Suggested fix:** a proper root-finding algorithm mod `p` later, checked by evaluating at the
  roots it returns. For `noRootMod`, the check `gcd(F, x^q − x) = 1` decides "no root" directly.
- **Found by:** the lead, 2026-11-23.
- **A further instance, fixed (ADR 0058 part B, B4; branch `adr58b-b4`, lands with B4/B5):** `simpleRootMod`
  (`Risch/NumField/Service.lean`) and `powResMod` (`Risch/AlgC/M2/Defs.lean`) were `(List.range p)` scans on the
  R-B run's prime search. At `p ≈ 2.7·10⁹` the list alone exhausted 16 GB in 2.4 s. Both now compile to
  checked fast versions by `@[csimp]` (`Risch/NumField/RootModFast.lean`): roots of `gcd(P, X^p − X)` by
  Cantor–Zassenhaus, checked by a Bézout identity and divisibility; proved equal to the scans. The checker
  `rootCheck` and its `roots_iff` are the suggested fix above for `candidatesModP` and `noRootMod` too; those two
  are unchanged.

## 5. Two `BEq` instances on `NF P` (resolve at K0)

- **What:** ADR 0033's `BEq (NF P)` (coefficient vectors, through `Ext P`), in
  `Risch/NumField/FieldDefs.lean` (`instance : BEq (NF P)`), and the `instBEqOfDecidableEq` that
  `Risch.Poly`'s generic code derives from `DecidableEq` are not definitionally equal.
- **Where and fix:** `notes/decisions/0056-f2-norm-factor.md` § "Build (2026-11-22)" § "Known debt
  (resolve at K0)…".
- **Found by:** the lead's sign-off of ADR 0056's build, 2026-11-22.
- **Resolved:** 2026-11-23, by the lead's decision (2) on ADR 0057 (K0): `NF P`'s own `BEq` and
  `LawfulBEq` are deleted, so both come from `DecidableEq` (`instBEqOfDecidableEq`), and generic and
  `NF`-level code agree by `rfl`. Measured first (ADR 0057 § "2. Known debt 5: `NF P`'s two `BEq`
  instances (measured)"): the whole repository builds with no proof change, and F2's tests cost
  +1–3.4%. Merged as its own gated change (branch `nf-beq-debt5`).

## 6. `primeOfB` builds its whole candidate list before searching

- **What:** `((List.range fuel).map fun i => B + 1 + i).find? (primeOKB …)` builds the `O(fuel)`
  list before `find?` looks at it; the first hit is usually near `B`.
- **Where:** `Risch/AlgC/M1/PrimeB.lean` (`primeOfB`).
- **Why it is debt:** `List.range` is strict, so memory and time grow with `fuel`, not with the
  position of the first hit.
- **Suggested fix:** a first-hit recursion on `N ≤ fuel`, the shape the M1f review's fix gave
  `ordRed` (`ordSearch`, in `Risch/AlgC/M1/OrdRedComp.lean` on branch `m1f`); its spec
  `primeOfB_spec` needs only a local proof change.
- **Pending:** on branch `m1f` as of 2026-11-23, not yet on `main`.
- **Found by:** ADR 0054's M1f targeted review, M-1 (the review note
  notes/reviews/2026-11-23-adr54-m1f.md and ADR 0054's section "The M1f review and its
  resolutions", label "Other strict `List.range` searches", both on branch `m1f`).

## 7. `searchG5` runs `stepG5` at every prime before taking the first answer

- **What:** `((List.range (b.maxP + 1)).filterMap (stepG5 prod inp)).head?`: `filterMap` is
  strict, so `stepG5` runs at every `p ≤ maxP` before the first answer is taken.
- **Where:** `Risch/G5/Defs.lean` (`searchG5`, G5-D7); `Risch/G5/Run.lean` (`searchG5_eq`) relates
  it to `(List.range (b.maxP + 1)).findSome? (stepG5 prod inp)`.
- **Why it is debt:** full work at every prime up to `maxP`, not only `O(maxP)` memory.
- **Suggested fix:** `findSome?` over a lazy range, or a first-hit recursion. `searchG5` is a
  signed-off definition (G5-D7), so the change needs the lead's sign-off.
- **Found by:** ADR 0054's M1f targeted review, M-1 (as in entry 6).

## 8. `searchJac` and `searchK` decide primality of every `n ≤ maxP` before searching

- **What:** `((List.range (maxP + 1)).filter Nat.Prime).findSome? …` in both. `searchJac` also
  runs `((List.range (b.maxK + 1)).map …).find?` over precisions, and `stepK` runs
  `(List.range bK.maxK).findSome?`; each builds a list of size `maxK`.
- **Where:** `Risch/Jac/Defs.lean` (`searchJac`); `Risch/JacK/Defs.lean` (`searchK`, `stepK`).
- **Why it is debt:** the `filter` tests every `n ≤ maxP` for primality, and the precision lists
  are built in full, before the first candidate is tried.
- **Suggested fix:** a lazy prime enumeration (a first-hit recursion over `p ≤ maxP`, testing
  primality only as reached), and first-hit recursions over the precisions. (JacK's order search
  `ordMod` in `Risch/Jac/Defs.lean` is already lazy: a `firstZero` recursion with a cap.)
- **Found by:** ADR 0054's M1f targeted review, M-1 (as in entry 6).

## 9. `enumProd` builds a list of size `K` before searching

- **What:** `(List.range K).findSome? …` builds a list of size `K`, the decoder's enumeration
  bound.
- **Where:** `Risch/G5/CompleteDefs.lean` (`enumProd`, C5-D1).
- **Why it is debt:** `O(K)` memory before the first candidate. It is a completeness producer,
  so it is not on the run's path today.
- **Suggested fix:** a first-hit recursion on `k < K`.
- **Found by:** ADR 0054's M1f targeted review, M-1 (as in entry 6).

## 10. `isRootOfUnityB` builds a list of size `B`

- **What:** `(List.range B).any …` builds a list of size `B` before testing `κ ^ (m + 1) = 1`.
- **Where:** `Risch/BuildK/Expr.lean` (`isRootOfUnityB`).
- **Why it is debt:** `O(B)` memory for a test that can stop at the first hit.
- **Suggested fix:** a first-hit recursion on `m < B`.
- **Found by:** ADR 0054's M1f targeted review, M-1 (as in entry 6).

## 11. `dumToRat`: the `K₀` run's rational reader never recognizes a rational

- **What:** `dumToRat K : ToRat K := ⟨fun _ => none⟩`. It is sound, but not lawful: it fails
  `ToRatLawful.ratCast`, since `toRat? (q : K)` should be `some q`.
- **Where:** declared in `Risch/Const/TotalK.lean` (`dumToRat`). It is a local instance in:
  - `Risch/Const/TotalK.lean`, three sections;
  - `Risch/Const/LIK.lean`, two sections;
  - `Risch/Const/RunNoK.lean`.
- **Why it is debt:**
  - **Today it is harmless.** Its docstring says the generic log-path stage lemmas carry
    `[ToRat K]` only as an unused section instance.
  - **On S2b's exp path over `K₀` it would be called**, and every call would answer "not a
    rational":
    - `intLimFrom` (`Risch/P11b/Exec.lean`) would answer `.no` on every integer constant `c`;
    - `stripG` would answer "not a logarithmic derivative" on every non-trivial pole;
    - `candG`/`intOfG` (`Risch/Exp/OracleCore.lean`) would answer "no solution" for every
      integer `m`.
  - These are completeness losses, not soundness losses: `stripG_not`, `intOfG_int` and
    `intLimFrom`'s `.no` exit all need `ToRatLawful`.
- **Suggested fix:** a lawful reader over any `ConstSpan` field: `c ∈ ℚ` iff
  `frame [1, c] c = q • frame [1, c] 1` for some `q`.
  - It is sound by `frame_inj` and complete by `frame_lin`.
  - It lifts to `LvlK K₀ n` through `fracToConst_lawful`/`toRatLawful_frac`.
  - About 80–150 lines; it is item N1 of the S2b integrality spike.
  - Replace `dumToRat` on the exp path when S2b is built. Until then, guard against any new use
    that reaches a `ToRat` call.
- **Found by:** the S2b integrality spike (2026-11-23,
  `~/scratch/s2b-int/SPIKE.md`, §1); recorded at the lead's request.

## 12. `ldElt_val_of` and `ldElt_d_ne_of` copy GI5's proofs (about 60 lines)

- **What:** M1g-a restates GI5-S2 without `checkInv`'s Round-2 `checkSupp`. The proofs are copies
  of GI5's, reading the fibres' `checkFibre` facts and the product check directly.
- **Where:** `Risch/AlgC/M1/RunLog.lean` (`ldElt_val_of`); `Risch/AlgC/M1/RunRem.lean`
  (`ldElt_d_ne_of`); the originals `Risch/GCInt5/Log.lean` (`ldElt_val`) and
  `Risch/GCInt5/Sound.lean` (`ldElt_d_ne`).
- **Why it is debt:** two copies of the same argument can drift apart.
- **Suggested fix:** derive GI5's `ldElt_val` and `ldElt_d_ne` from the `_of` versions, with
  `checkSupp_spec` supplying the fibres' facts (route (b)'s pattern).
- **Found by:** ADR 0054 stage M1g-a (the build).

## 13. `upper_sol_deriv` repeats `lin_sol_derivP`'s `y^{≥1}` half (about 30 lines)

- **What:** M1-S24s's proof derives the `y^{≥1}` part's integral and then uses `ResidueFree` only for
  `g₀`. M1g-a needs that half without `ResidueFree`, and restates it.
- **Where:** `Risch/AlgC/M1/RunRem.lean` (`upper_sol_deriv`); the original
  `Risch/AlgC/M1/Anti.lean` (`lin_sol_derivP`).
- **Why it is debt:** a duplicated argument.
- **Suggested fix:** prove `lin_sol_derivP` from `upper_sol_deriv` plus its `g₀` step.
- **Found by:** ADR 0054 stage M1g-a (the build).

## 14. The residue branch's support facts are set up three times (about 15 lines each)

- **What:** the support at `precN` and its facts are derived in each of three lemmas: `checkSuppP`
  and `checkMults` by `wdivFun_fibreOfN`, `precP` by `precP_supportN`, and `prinOf_spec`'s
  `checkPrinP`.
- **Where:** `Risch/AlgC/M1/RunM1Sound.lean` (`residue_integral_holds`);
  `Risch/AlgC/M1/RunM1Total.lean` (`ratRes_rem`, `resStep_ne_refused`); since M1g-b also
  `Risch/AlgC/M1/RunNERem.lean` (`resFree_rem`, `notElem_rem`) and `Risch/AlgC/M1/RunNEMain.lean`
  (`notElem_prinNone`), six times in all.
- **Why it is debt:** repeated setup.
- **Suggested fix:** one lemma giving all four facts for `supportN … (precN …)` from `resDivOf`'s
  support.
- **Found by:** ADR 0054 stage M1g-a (the build).

## 15. The run's worst case: the order search when the class is non-torsion

- **What:** `integrateM1` answers `notElementary` on `y/(x + 1)` over the rank-1 curve
  `y² = x³ + 2` (residue divisor `~ 2(−1, 1) − 2∞`, non-torsion) only after 492 s. `sepBound = 99`
  forces `p = 101`, and `ordRed` then solves about 100 linear systems of growing size, one per
  `N` up to the order of `D̄` (near `#E(𝔽₁₀₁)`). `prinOf` follows at a precision that grows with
  `N`.
- **Where:** `Risch/AlgC/M1/RunM1.lean` (`resBranch`), `Risch/AlgC/M1/OrdRedComp.lean`
  (`ordRed`, `ordSearch`, `solvableN`), `Risch/AlgC/M1/PrimeB.lean` (`sepBound`); measured in
  `notes/decisions/0054-m1-complete-g5.md` § "M1g-a build record (2026-11-23; branch `m1g`; trust
  base awaiting sign-off)".
- **Why it is debt:** the order of `D̄` divides `#J(𝔽_p) ≤ (√p + 1)^{2g}`, so testing multiples one
  at a time costs up to about `p^g` systems. The cost is inherent to computing the order by testing
  multiples, and it is reached as soon as `sepBound` is large and the class is non-torsion.
- **Suggested fix:** compute the order from `#J(𝔽_p)` and its factorization (test `N·D̄` only for
  divisors `N` of the group order, by fast exponentiation in `Pic⁰(𝔽_p)`), or pick the smallest
  admissible prime by a sharper separation bound than `sepBound`. Both need new completeness
  arguments.
- **Found by:** ADR 0054 stage M1g-a (measured while building its mutation guards).
- **Consequence for the tests (M1g-b):** the `notElementary` answer through `prinOf = none`
  (case (b), `notElem_prinNone`) has no `#guard`: the smallest example found, `(y + 1)/(2y(x + 1))`
  on `y² = x³ + 2` (residue divisor `(−1, 1) − ∞`), answers after 493 s. The M1g mutation spec's G6
  is caught only by `integrateM1_integral`'s proof (harness rule 7).
- **Growth with the genus (ADR 0038 amendment H, 2026-11-23; `#eval`, interpreted):**

  | curve (genus) | residue-free (`∫ dx/y`, `y′`) | torsion `(y − 1)′/(y − 1)` | the same `+ 1/y` (case (c)) |
  |---|---|---|---|
  | `y² = x³ + 1` (1) | < 0.1 s | 0.45 s | 0.45 s |
  | `y² = x¹¹ + 1` (5) | 3.3 s | 21 s | 21 s |
  | `y³ = x⁷ + x + 1` (6) | 3.3 s (on `y³ = x⁷ + 1`) | 52 s | 52 s |

  Where it grows with `g`:
  - the order search's fuel `ordFuel = (n·(p^g + 1) + n)^g`, and the order of `D̄` up to
    `#J(𝔽_p) ≤ (√p + 1)^{2g}`, so the non-torsion worst case above grows like `p^g` systems;
  - `primeOfB`'s `leftInvP` Taylor checks, one for every `d ≤ g`;
  - Hermite reduction and the linear systems in `n·deg T`-sized coordinates.

  The torsion examples have small orders (11 and 1), so they measure the per-system cost, not the
  search length. The suggested fix is the one above (orders from `#J(𝔽_p)`), and it matters more as
  `g` grows.
- **Over a residue field `Kᵢ` (ADR 0058 part B, B2's `ordRedK` proxy, 2026-11-30; the lead):** the
  search runs at a degree-1 prime of `Kᵢ` above `boundNF`, which reads every `Kᵢ`-coordinate of the
  support and of `Kᵢ`'s defining polynomial, so `p` is far larger than over ℚ. On the sextic corpus entry
  1.1.2.3:241 (`y³ = 1 − x²`, `Kᵢ = ℚ(ρ)`, `ρ⁶ = −1/27648`) `boundNF` = 58,219 and `p = 58,237`
  (against `sepBound` = 99, `p = 101` above). The entry's residue divisors have order 3, so `ordRed` on
  the reduced support answers in 11–56 ms; one system costs about `N^2.4` (1.0 s at `N = 16`). **A
  non-torsion class over `Kᵢ` would need about `(√p + 1)²` ≈ 58,700 linear systems: infeasible** (past
  300 s by `N` ≈ 50). The corpus's 13 sextic R-B entries put their divisors on the same order-3 points
  (1.1.3.4:423 unmeasured), so T11 does not fire there; the risk is any input whose class over `Kᵢ` is
  non-torsion. Measured in `notes/2026-11-30-adr58b-b2-build.md` (scratch `~/scratch/adr58b2/proxy/`).
  **Suggested fix (the lead, 2026-11-30): an order bound independent of `p`**: `#J(𝔽_p)` by point
  counting (test only the divisors `N` of the group order), or two primes (a torsion order over `Kᵢ` divides
  the reduced orders at both good primes, up to their `p`-parts, so their gcd bounds it). Both need
  completeness arguments.
- **The practical case (ADR 0058 part B, B4's compiled T11 on the 63 R-B corpus entries, 2026-12-01).** Six
  entries do not answer in 900 s, all in `ordRedK` on a non-torsion coordinate: 1.3.2:45, 46, 311, 312, 313,
  314. They are genus 1 (`y² = ±1 ± x³`, integrands `1/((3 + x)·y)` and `x/((3 + x)·y)`), with a quadratic
  `Kᵢ` and `p ≈ 2,800–3,300`. The prime is found in ≤ 22 ms and coordinate 0 answers `some 1` in 1 ms.
  Coordinate 1 does not answer in 120 s (stage trace) or in 900 s (the corpus run): `ordSearch` tries
  `N = 1, 2, …` up to `ordFuel ≈ 3,500`. All six are Rubi `special`, so the expected answer is `notElementary`.
  The other 57 entries answer, none contradicting Rubi. Measured in `notes/2026-12-01-adr58b-b4-build.md`
  (branch `adr58b-b4`).
  **Plan (the lead, 2026-12-01): a separate ADR after milestone 2:** `#J(𝔽_p)` by point counting (test
  the order only on divisors of `#J(𝔽_p)`), plus the two-prime gcd bound.
  **Update (ADR 0058 part B §11j, built 2026-12-01): the corpus's six entries now answer.** The R-B prime search
  now tests each candidate's conditions directly (`checkNF`, starting from 0), and `boundNF` appears only in the
  existence proof. The six entries take a checked prime between 5 and 29, where `prinOfK` is false, so the order
  search on the non-torsion coordinate never runs. They answer `notElementary` in 0.35–4.4 s. The compiled
  `integrateM2` now answers 63 of 63, none contradicting Rubi (`notes/2026-12-01-adr58b-b4-build.md`, branch
  `adr58b-b4`). **The worst case stands:** a non-torsion class that reaches `ordSearch` still costs up to
  `ordFuel` linear systems, and the plan above is unchanged.
- **The dominant term past genus about 9: `detQ`'s `g!`** (amendment H's review, M-1). `basePt` runs
  `nonWeier5`, which evaluates G5-D4's `detQ`, a Laplace expansion with no pivoting. The reviewer
  measured `nonWeier5 2 (x^(2g+1) + x + 1) 0 1` (interpreted):

  | genus | 5 | 6 | 7 | 8 | 9 | 10 |
  |---|---|---|---|---|---|---|
  | ms | 2 | 4 | 17 | 112 | 966 | 9410 |

  That is about ×10 per genus step (genus 11 about 100 s, genus 12 about 20 min). **The residue
  branch is impractical past genus about 11.** The residue-free branch never calls `basePt`. Fix:
  entry 19.


## 15b. The order search blows up on large coprime multiplicities (cost, not correctness; beside 15)

- **What:** `ordRedK`'s `𝔽_p` system (`ordUnknowns`, `rowsAll`, `kernelF`) grows with the divisor's
  multiplicities. On corpus entry 1.1.3.4:423, the R-B coordinate `k = 4` has multiplicities `±972`
  (`Kᵢ = ℚ[z]/(z⁶ + 1/314928)`: the residues are small multiples of `z`, so their `z⁴` coordinate in the
  power basis is large): 3,888 unknowns at `N = 1`, 11,664 at `N = 3` (other coordinates ≤ 24), and the
  compiled search did not answer in 54 min (B4's T11 measurement, 2026-12-01). `supportNK` at `precNK` and
  `prinOfK` scale the same way. Dividing a coordinate's multiplicities by their gcd (B4, the lead's (a))
  removes a common factor, but a coordinate whose multiplicities are large and coprime still blows up.
- **Where:** `Risch/AlgC/M2/RB/OrdK.lean` (`ordRedK`) over `Risch/AlgC/M1/OrdRedComp.lean`; the
  coordinates are `resDivNF`'s (`Risch/AlgC/M2/RB/ResDivK.lean`, `crdK` in the power basis of `NF P`).
- **Why it is debt:** the answers stay correct (soundness does not read the size), but the run can fail
  to finish on an entry it should answer. Like 15, a cost of the order search.
- **Suggested fix (the lead, 2026-12-01):** read the residue divisors in coordinates of a basis adapted to
  `V` (the ℚ-span of the residues) instead of `Kᵢ`'s power basis (option (c) of B4's T11 report), so that
  the multiplicities are those of the residues' own coordinates. An amendment of M2-D9 and the texts
  reading its coordinates (M2-S19K, M2-S17).
- **Found by:** ADR 0058 part B, B4's compiled T11 measurement (2026-12-01).
## 16. `res_up_zero` copies the `hU` half of `res_zero_of_roots` (about 40 lines)

- **What:** M1g-b's `res_up_zero` (the `y^{≥1}` part has no residue when `resPoly (upper J)`'s root
  condition holds) repeats the finite-place and infinite-place halves of M1-S13⁰'s
  `res_zero_of_roots` without its rational part.
- **Where:** `Risch/AlgC/M1/RunNE.lean` (`res_up_zero`); `Risch/AlgC/M1/ResZeroIff.lean`
  (`res_zero_of_roots`).
- **Why it is debt:** duplicated proof.
- **Suggested fix:** prove `res_zero_of_roots` from `res_up_zero` and the rational part's residue.
- **Found by:** ADR 0054 stage M1g-b (the build).

## 17. `ratFunc_poly` copies the first half of `ratFunc_const` (about 30 lines)

- **What:** "no finite poles ⇒ polynomial" is the first half of Hyp's `ratFunc_const` ("no poles ⇒
  constant"), copied for M1-S25-1.
- **Where:** `Risch/AlgC/M1/DescentCoord.lean` (`ratFunc_poly`); `Risch/Algebraic/Generic/Hyp/Units.lean`
  (`ratFunc_const`; in `Risch/Hyp/Units.lean` until the generic move, 2026-12-24).
- **Why it is debt:** duplicated proof.
- **Suggested fix:** prove `ratFunc_const` from `ratFunc_poly` (move `ratFunc_poly` to `Hyp/Units.lean`).
- **Found by:** ADR 0054 stage M1g-b (the build).

## 18. Places of `L` built twice (`dplace_of_pt`, `exists_dplace_inf`; about 50 lines)

- **What:** `dplace_of_pt` (a place of `L` from given point data) repeats the tail of
  `exists_dplace`, and `exists_dplace_inf` (a place at infinity) repeats Super's `placeI` series for
  `T` with the lift of `exists_dplace`.
- **Where:** `Risch/AlgC/M1/DescentCoord.lean` (`dplace_of_pt`, `PtData.rot`),
  `Risch/AlgC/M1/DescentInf.lean` (`exists_dplace_inf`); `Risch/AlgC/M1/DPlaceEx.lean`
  (`exists_dplace`); `Risch/Super/Explicit.lean` (`placeI`).
- **Why it is debt:** duplicated constructions.
- **Suggested fix:** `exists_dplace` through `dplace_of_pt`; point data at infinity as a `PtData`
  variant shared with Super.
- **Found by:** ADR 0054 stage M1g-b (the build).

## 19. `detQ` is a Laplace expansion (`g!`): a Bareiss `@[csimp]` fast version (near-term)

- **What:** G5-D4's `detQ` (the Taylor matrix's determinant in `nonWeier5`) expands by cofactors
  over lists. Its cost is `g!`, and it evaluates a minor even when the entry is 0.
- **Where:** `Risch/G5/Defs.lean` (`detQ`, `nonWeier5`); reached by `basePt` (ADR 0054 M1-D23) in
  every residue-branch run of `integrateM1`, and by G5's checks.
- **Why it is debt:** since amendment H lifted the genus bound, the residue branch is impractical
  past genus about 11 (entry 15's table: 9.4 s at genus 10, about ×10 per step).
- **Suggested fix (the lead, 2026-11-23: near-term):** fraction-free Gaussian elimination (Bareiss)
  as a separate computable `detQBareiss`, proved equal to `detQ` (through `detQ_eq_det` and
  Mathlib's `Matrix.det`), and registered `@[csimp]` so compiled and `#guard` evaluation use it.
  G5-D4's definition does not change, so no signed-off text changes. `@[csimp]` needs the equality
  on every input, so the fast version must agree with `detQ` off square inputs too (for example by
  falling back to `detQ` there).
- **Found by:** ADR 0038 amendment H's targeted review (M-1), 2026-11-23.

## 20. The generic curve stack is slower on the ℚ path (instance dictionaries at `K = ℚ`)

- **What:** with ADR 0025's executable layer generic in `K` (ADR 0057's K0), the interpreted ℚ
  checks run through instance dictionaries: `Test/Adr29Checks.lean` +6.6%, `Test/GCChecks.lean`
  +68% (spike K0-1, 3 runs each under the gate lock; whole-file times, imports included). The
  tightest files moved 0–2.3% (`G5NonVac{K,Tor}`, `Adr38Tests`, `Adr38HGenus`; ADR 0057's review).
- **Where:** `notes/decisions/0057-k0-generic-stack.md` § "6. The spike K0-1".
- **Why it is debt:** ℚ users pay for genericity they do not use. It is not a blocker while no test
  crosses its `run_tests.py` limit (the lead's decision (2) on ADR 0057 v1, 2026-11-23; checked on
  the spike: `tests fail=0`). K0-2a generalizes about three times the spike's scope, so ADR 0057's
  trigger T1 re-times the tightest files at each step.
- **Suggested fix:** specialize the generic code at `ℚ`: `@[specialize]` on the generic helpers, or
  ℚ versions proved equal and registered `@[csimp]` (interpreted and compiled code). For the kernel
  lane (`decide +kernel`), neither applies: ℚ-monomorphic entry points proved equal.
- **Found by:** ADR 0057's spike K0-1, 2026-11-23.
- **Pending:** branch `adr57-k0`. The debt exists only once K0's build lands.

## 21. The generic curve chain duplicates the ℚ chain (~10,000 lines)

- **What:** ADR 0057 K0-2b proves the ℚ curve stack's statements over a general `K` by copying the
  ℚ proof files. The copies were made by a fixed rewriting (`~/scratch/adr57/build/port.py`) plus
  hand fixes. The ℚ proofs were kept, and the pinned ℚ statements are proved again from the generic
  ones as wrappers. Library lines: +10,322/−15, almost all from the copies of about 9,700 ℚ lines.
- **Where:** `Risch/GC/K/` (29 modules, namespace `Risch.GC.K`) beside their ℚ originals in
  `Risch/GC/`, `Risch/GC/Places/`, `Risch/GC/Div/` and `Risch/G5/`; the wrappers are in
  `Risch/K0/Wrappers.lean`.
- **Why it is debt:** every proof exists twice, so a fix or change to one chain has to be made in the
  other too.
- **Suggested fix (the lead, 2026-11-24):** after K0-3, make the ℚ chain's proofs instantiations of
  the generic ones (`K = ℚ`, `S = irrQZ`), and delete the ℚ proof bodies. This also removes the
  separate wrappers module. It needs the import order reversed: today the generic chain imports the ℚ
  chain through `Risch.GC.Generic`, and that is the module cycle that blocked doing this at K0-2b. It
  also needs the elaboration costs of `OC` and `IsPlaceValuation` at `K = ℚ` understood, since making
  them generic in place timed out G5's ℚ proofs (ADR 0057, "Build notes: K0-2b").
- **Found by:** ADR 0057 K0-2b's build (trigger T6), 2026-11-24.
- **Progress:** S1 merged (2026-11-27); S2, the divisor layer, built; build notes and the lead's
  waiver of the no-`K`-imports rule for S2–S3: `notes/2026-11-27-debt21-build.md`.
  - S2, S3 and S4 merged.
  - **The G5 half (S5–S8) merged on 2026-11-29** (`f62cdadf`, record `66fe9cc8`). The 57 G5 wrap
    targets are now wrappers of `Risch.G5.K` at `K = ℚ`, through `Risch/K0/G5Compat.lean`.
    Net −4,632 lines in `Risch/`.
  - The G5 half's gate failed twice (records `bf901ef7`, `3dd76d2f`, both Busy: no), each time only on
    `scripts/test_k0_wrappers.py`'s 900 s limit. Fixed by splitting off `scripts/test_k0g5_wrappers.py`
    and narrowing both halves. Details are in the build note; see also §22 and §28.

## 22. The interface check walks each declaration's dependencies afresh (no memo)

- **What:** `Test/K0Iface.lean`'s `#k0_iface_check` walks the Risch constants each checked declaration
  uses, transitively (rules I1, I2 on the closure), separately for each declaration. Shared
  dependencies are walked again for every declaration that reaches them.
- **Where:** `Test/K0Iface.lean` (the check), run by `scripts/test_k0_iface.py` (20 compiles).
- **Why it is debt:** K0-2b's 29 generic modules raised the scope to 1,893 declarations, and one
  compile from about 8 s to 19.6 s. Run one after another, the controls passed the 900 s self-test
  limit in K0-2b's first gate (`9fe69a0`). Running them 4 at a time fixed that (lead, 2026-11-24).
  K0-3 adds GCInt's and G5's generic modules to the scope.
- **Suggested fix (the lead, 2026-11-24):** memoize the walk (each constant's verdict computed once
  per run). It is a trust-base change: its controls must still behave.
- **Found by:** K0-2b's gate (`9fe69a0`), 2026-11-24.
- **The wrapper check has the same debt** (debt 21's G5 half, 2026-11-29). `Test/K0WrapperDeps.lean`'s
  `reach` walks each checked theorem's statement and proof afresh, through every `Risch` declaration.
  - With the G5 scope (426 theorems), one compile takes 74 s, against 49 s without it.
  - `scripts/test_k0_wrappers.py` passed the 900 s self-test limit in two gates. It now compiles a copy
    narrowed to the divisor and places scope, and still took 737 s (82% of the limit) in the gate that
    passed (`f62cdadf`).
  - `scripts/test_k0g5_wrappers.py` took 247 s there, against 47 s solo.
- **Priority (the lead, 2026-11-29):** the next infrastructure item, **before more wrappers are
  added**. Memoize both walks (the interface check's and the wrapper check's). Their controls and the
  mutants of `~/scratch/d21s8/mut/run_mut.py` must still behave.
- **Progress (2026-11-29): the wrapper check's half is fixed** (branch `debt22-memo`, `af0a5d5a`; signed
  off by the lead, 2026-11-29). `Test/K0WrapperDeps.lean`'s two commands build one memo per command
  (`closeAll`: strongly connected components, since an inductive type and its constructors form cycles)
  and read each theorem's sets from it (`reachM`).
  - Same sets: on main's 444 theorems in scope the old walk and the memo agreed exactly (106 with proof
    hits). The walk went from 49.3 s to 1.6 s, and one compile of the file from about 74 s to 28.3 s.
  - `scripts/test_k0_wrappers.py` takes 153 s solo, against about 285 s; `scripts/test_k0g5_wrappers.py`
    47 s. All controls behave.
  - Mutants: debt 21's 16, plus two of the memo (a component ignoring its successors' sets; pinned members
    not recorded), 18/18 caught (`~/scratch/debt22/mut/run_mut.py`).
  - The interface check was then profiled (lead, 2026-11-29). Reusing its completed clean walks made no
    difference (18.5 s against 18.4 s): the 33 walks take 88 ms. Of an 18.5 s compile, about 10 s went to
    I1's per-occurrence verdicts (`isDenied`, `follow`) and about 5.3 s to I2 on the declarations.
- **Progress (2026-11-29): the interface check's half is fixed** (branch `iface-memo`; the caches signed
  off by the lead, 2026-11-29). `Test/K0Iface.lean` caches I1's two verdicts per constant and I2's result
  per subexpression (`leakMemo`), one cache of each per run.
  - Same verdicts: over all 2,893 `Risch.GC` declarations (allowlisted ones included), the old I2 walk
    and `leakMemo` agreed on 3,795 expressions (548 with a leak), and the direct and cached verdicts on
    105,687 constant uses (1,702 distinct). The comparison was shown to bite: a wrong cached I2 result
    gave 419 differences, a wrong cached verdict 2,574.
  - One compile of the file: about 4.7 s (4.96, 4.64, 4.50 s), against about 18.8 s for main's (18.08,
    18.77, 19.76 s), under the gate lock.
  - `scripts/test_k0_iface.py` gained C1-C2 (signed off by the lead, 2026-11-29): two violating declarations sharing the
    denied constant (C1) or the leaking subexpression (C2), and the refusal must name both. Without them,
    a wrong result on a cache hit was missed, because each control's refusal came from a first sighting.
    All 22 controls behave, against the new check and against main's. They take 25 s, 4 at a time.
  - Mutants, one per cache and failure: a wrong cached verdict, a key conflating constants (their root),
    a wrong cached I2 result, a key conflating subexpressions (their head). 4/4 caught
    (`~/scratch/ifacememo/run_mut.py`).

## 23. The tower builder's rescaled generators and large input powers are slow (performance limits)

- **What:** with ADR 0055 v4's exponent cap removed, the builder never refuses on size, but tower
  elements of high degree are slow. Through `buildFQ` and the checker (the review's `report`, nice 19,
  other compiles alongside): `e^{x/6} + eˣ` 1.7 s, `e^{x/30} + eˣ` 33.9 s, `e^{x/210} + eˣ` not
  finished after 15 min (a rescaled `x`-dependent exp generator: `eˣ = t²¹⁰`); `x^10`, `x^40`,
  `x^160`, `x^1000` (a `zpow` whose exponent is in the input) 18 ms, 164 ms, 4.8 s, 912 s. Exp
  *constants* are not affected (`e + e^{1/2} + … + e^{1/37}` builds: powers in `FQ` by repeated
  squaring).
- **Where:** `notes/decisions/0055-tower-builder.md` § "Pre-sign-off checklist (CLAUDE.md), v5",
  item 9 (beside the sample's timeouts); in the draft, `visitC`'s `genE` clause (`npowB t d`, the
  rescaled generator's `tᵈ`) and its `zpow` clause (`v ^ z`); the level arithmetic over `FQ`
  (`Risch/FF/Field.lean` (`FQ`), unreduced fractions) and `Risch/TowerK/Check.lean` (`radProdK`).
- **Why it is debt:** both shapes are in the class (`sfIn`, transcendental) and TB-S8 claims a
  certificate for them; the claim holds, but the run is impractical past a few hundred in degree.
  It is a reach limit like the sample's 37 timeouts, not a refusal.
- **Suggested fix:** measure first (where the time goes: the multiplications, or the fraction
  normalization of high-degree elements); then `zpow` by repeated squaring (`zpowB`, already proved
  equal to `^`), and a rescaled generator kept as `tᵈ` symbolically (a monomial) instead of
  expanding `eˣ = tᵈ` in every value. Add timed guards at the degrees above.
- **Found by:** the confirmation review of ADR 0055 v4 (second report, L-3),
  `notes/reviews/2026-11-24-adr55v4-2.md`; recorded at the lead's request, 2026-11-24.
- **Pending:** branch `adr55-tower-builder` (the draft is not on `main`); the citations become
  checkable when ADR 0055's build lands.
- **Addition (2026-12-07, ADR 0051 S2b-P's hasW spike; recorded at the lead's request): a single
  builder pass exceeds 50 min.** `log((x+1)(x+2)e^{2x}) + log(x+1) + log(x+2) + eˣ` over `FQ 0`
  (in `S2bInR`) gives no answer from `(towerBuilderFQ 0).build` within 50 min (3,000 s limit, nice 19).
  Its sibling without the two extra logs, `log((x+1)(x+2)e^{2x}) + eˣ`, builds in 34 s (both
  including about 10 s of elaboration). It is not cycling: run through `loopA` with fuel 1 (one pass,
  no restart), it had not finished after about 17 min when stopped, so the time is in the first pass
  itself, not in repeated re-basing. Not yet measured: which step of the pass takes the time.
  Scripts and logs: `~/scratch/s2bp/split/p08.lean`, `~/scratch/s2bp/nG.lean` and `nG.log`.

## 24. `sorry_helper` kept the proofs of helpers proved in term mode or by equations (resolved 2026-11-25)

- **What:** `scripts/mutate_common.py` (`sorry_helper`) found a helper's proof by searching for the
  next `:= by` line after its name. For a helper proved in term mode (`:= expr`) or by equations
  (`| pat => …`), that search ran past the helper and replaced a later theorem's tactic proof with
  `sorry`, raising no error. So the helper kept its proof in every mutant's file, and the harness's
  line "helpers sorry'd" was false for it.
- **Where:** `scripts/mutate_common.py` (`sorry_helper`); the fix is `80866c52` (merged `40a83b8b`,
  record `notes/ci-runs/40a83b8b0430ef395b733b033283d4cb96a74431.md`) and the follow-up `42f49417`
  (merged `19b5f331`, record `notes/ci-runs/19b5f33146589a72d742f4faa023e5de1ff63e8d.md`). The fixed function recognizes tactic,
  term and equation proofs (a statement's `match … with` arms are arms, not equations), and any
  other form, a duplicate or a missing helper is a harness error (exit 2). Self-test cases h1–h8 in
  `scripts/test_mutate_common.py` (`helper_form_cases`): one per proof form, compiled, with a
  helper-only mutant that survives with 0 other errors only if the helper itself was sorried, and
  negative controls (`where` proofs, no proof, a duplicate, a missing helper). Against the
  pre-fix harness h2–h6 fail; against `80866c52`, h5 (a statement `match`) fails.
- **Effect:** the harness counts only `#guard` failures, so a kept helper proof can only add
  "other errors" (or time or memory) to a mutant's compile: no verdict can move between caught
  and survived. A scan of every mutation spec on `main` and under `~/scratch` (942 with a
  single-file draft, 7 with a list draft) found the old function misfiring only in the specs of
  six ADRs (the others are copies of these). The old function never sorried a declaration outside
  the helper list: each misfire landed on a later helper, or on a statement the draft had already
  sorried. Helpers that kept their proofs:

  | ADR | spec | helpers that kept their proofs |
  |---|---|---|
  | 0011 amendment A | `notes/research/hyp-even-part/mutants.json` | 9 (`rischHyp_soundA`, `rischHypB_soundA`, `rischHypK_soundA`, `rischHyp_fullCert`, `rischHypB_fullCert`, `rischHypK_fullCert`, `rischTor_fullCert`, `rischJac_fullCert`, `rischK_fullCert`) |
  | 0038 amendment F | `notes/decisions/0038F-mutants.json` | 1 (`redPt_ptBar`) |
  | 0044 | `notes/decisions/0044-draft/mutants.json` | 1 (`logTowerB_iff`) |
  | 0047 | `notes/decisions/0047-draft/mutants.json` | 12 (`denT_filter`, `den_neg`, `denT_negT`, `den_scale`, `denT_scaleT`, `den_add`, `denT_add0`, `denT_addT`, `den_mul`, `denT_mulL`, `denT_mulTT`, `denT_mulTerm`) |
  | 0055 (draft, branch `adr55-tower-builder`) | `notes/decisions/0055-draft/v4/`, `v5/` specs | 1 (`npowBGo_eq`); M53's extra error in v4 and v5 was this proof failing |
  | 0057 | `~/scratch/adr57/mutants.json` (Appendix A draft) | 1 (`mdet_eq`) |

- **Re-runs (the lead, 2026-11-25),** with the fixed harness (`main`'s at `19b5f331`), each spec
  with its recorded root and flags, under the 16 GB scope, nice 19; compared verdict by verdict
  with the recorded table:

  | ADR | root | flags | compared with | verdicts | changed | exit |
  |---|---|---|---|---|---|---|
  | 0011 amendment A | `wt-hyp-even` at `58bf4549` | `--strict-listings` | `notes/research/hyp-even-part/mutation-run.txt` (and `mutation-run-library.txt`) | 36 | none | 0 |
  | 0038 amendment F | `wt-g5c-m3` at `59d2bbab` | `--strict-listings` | the amendment's run (`~/scratch/adr38f/mutate_v2.log`) | 13 | none | 0 |
  | 0044 | a detached worktree at `ee6d52bc` (the ADR's recorded root, "main at 37951e03 plus P-C0"), `lake build Risch` exit 0 | `--strict-listings` | `~/scratch/adr44/mutants.out` | 9 | none | 0 |
  | 0047 | `wt-adr44` at `4d6266fd` | `--strict-listings --memory-max 14336` | `notes/decisions/0047-draft/mutants.out` | 14 | none (M7 still caught by a timeout, M11 still listed memory) | 0 |
  | 0055 v5 (draft) | `wt-adr53` at `26ee56c3` | `--timeout 3000 --memory-max 12288 --strict-listings`, shards s0–s3 and `ed` | `notes/decisions/0055-draft/v5/mutants_*.out` (branch `adr55-tower-builder`) | 55 | none; M53's "1 other errors" is now 0 | 0 (all five) |
  | 0057 | `wt-adr57` at `1c555f80` | `--strict-listings --timeout 900` | `~/scratch/adr57/mutants.out` | 24 | none | 0 |

  Every BASE was clean and every summary is the recorded one. Outputs, the comparison script
  (`cmp.py`) and the scan: `notes/research/sorry-helper-rerun/`. Caveats: (1) the 0011A, 0038F, 0047
  and 0057 roots are those worktrees' HEADs on 2026-11-25, not checked to be the commits the
  recorded runs used; their BASEs are clean. ADR 0044's worktree had moved on (ADR 0044's code is
  merged there, and the old harness's BASE fails there identically, 27 errors), hence the rebuilt
  root. (2) 0038F, 0047 and 0057 ran with `80866c52`, before the follow-up; their sorried drafts
  are byte-identical under `80866c52` and `42f49417`, so these stand as runs of `main`'s harness.
  The others ran with `42f49417`. (3) ADR 0028's list-draft spec names helpers
  (`integral_holds_reads`, `integral_holds_forall`) not found on `main`, under the old function
  and the new alike: a stale spec, not a regression. Re-targeted the same day at their current names
  (`integral_holdsPre_reads`, `integral_holdsPre_forall`; renamed by amendment F, `47442bf3`) and
  re-run: 32 verdicts, none changed (ADR 0028, "Mutation spec: helper names updated (2026-11-25)";
  `notes/research/sorry-helper-rerun/adr28.out`).

- **Found by:** ADR 0055 v5's mutation run (M53's non-`#guard` error, read at the lead's request,
  2026-11-25).
- **Resolved:** 2026-11-25 (above).
## 25. K0-3's pinned scans accept any declaration named like an auto-generated lemma

- **Where:** `Test/Adr57K03Binders.lean` and `Test/Adr57K03HiddenMaps.lean` (`autoComp`, `autoRoot`):
  a name with a component `_proof_N`, `_simp_N`, `eq_N`, `congr_simp`, `mk.inj`, `mk.injEq` or
  `mk.sizeOf_spec` is accepted without a row when the declaration it hangs off is a definition or
  structure, or a listed theorem.
- **Why it is debt:** the acceptance goes by name only. A hand-written theorem named, say,
  `foo._proof_1` (with `foo` a definition) that binds a map, or uses a map-hiding definition, passes
  both scans without a D-4 class, so T8 would not see it. No such declaration exists today; the
  scans' control checks only that an auto-name hung off an unlisted *theorem* is rejected.
- **Suggested fix:** accept an auto-named declaration only if Lean marks it as generated
  (`isAuxRecursor`/`isAuxLemma`, the `_proof_`/`_simp_` aux-lemma check, `Lean.Meta.isEqnThm?` for
  `eq_N`, `isNoConfusion`/`mkInjectiveTheorems`' names for `inj`), and add a control planting a
  hand-written `foo._proof_1`.
- **Found by:** the trust-base items for K0-3 steps 1–4 (the fork that wrote the scans); recorded at
  the lead's request at their sign-off, 2026-11-25.

## 26. F2 over degree-6 residue fields takes about 90 s per factorization (ADR 0058 S5's risk)

- **Where:** F2 (`Risch/AlgC/F2/`, ADR 0056), factoring a fibre polynomial over a residue field
  `Kᵢ = ℚ[z]/(Rᵢ)` with `deg Rᵢ = 6`, as ADR 0058's S5 (number-field residues, option R-B) will do.
- **Why it is debt:** on the 11 corpus entries with a degree-6 residue factor, one factorization takes
  88.7 s at the median and 221.6 s at most (ADR 0058 spike S0-ii, §9b; capped at 300 s). A run
  factors several fibres, so whole runs on these entries may exceed a test budget. Degrees 2–4 take
  at most 2.7 s. The cost is the same order under R-A (degree 6: median 7.7 s on 33 entries, but
  198.4 s at most, and one degree-12 timeout).
- **Suggested fix:** measure whole runs on the degree-6 entries early in S5; then either speed up F2
  over sextic fields or give those runs a budget with a cited `unknown`, decided by the lead then.
- **Found by:** ADR 0058 spike S0-ii (2026-11-26); recorded at the lead's request, 2026-11-27.

## 27. The tower builder's re-basing fallback gives a non-free ledger (answer-level limitation for S2b)

- **What:** when a second re-basing is requested at the same exp position, `bstep` takes `newE`
  (a new exp entry for `e^Q`) instead of restarting. The ledger is then not free, so `ranGen` is
  gated off (`ledgerFreeB`) and that certificate's generic answer claims nothing. Example (the only
  one known): `exp(log(e·x²) + γ) + exp(γ/2) + exp(½·log(e·x²))` over `FQ 1`, `e = exp(1)`.
- **Where:** `Risch/TB/Builder.lean` (`bstep`, the re-basing branch: `rn.charged.contains (1, p)`);
  `notes/decisions/0055-tower-builder.md` § "(ii) Excluding `"repeat"` at re-basings on in-class
  inputs: FAILS (stopped)" and the proposal after it.
- **Why it is debt:** a re-basing charged once per position cannot absorb a constant whose
  coordinates become fractional again after a split (a split can add an exp-entry coordinate). The
  certificate is still built (TB-S8), but S2b gets no generic answer for such inputs.
- **Suggested fix:** charge re-basings so that repeats are bounded by a measure computable from the
  input (for example per ledger entry and prime factor of its divisor, counted with multiplicity),
  with a proof that every divisor that can arise divides a denominator computed from `e₀`.
- **Found by:** ADR 0055 stage 2b (argument (ii), `0055-draft/s2b/Probe4.lean`); recorded at the
  lead's request, 2026-11-28.
- **Addition (2026-12-07, ADR 0051 S2b-P; recorded at the lead's request): a second mechanism,
  inside `S2bInR` and without a split.** An x-dependent exp's genE constant `q` (`bstep`'s exp
  branch, `try1`) is used only when it is in the ledger's ℤ-span. A later `rescaleE` refines the
  ledger, so in a later pass `try1` can start succeeding. That changes the generator's `θ` by `q`,
  and with it the entries later x-dependent positions create (`newE`). An exp position already
  re-based can then become fractional again, and the charged test sends it to `newE`.
  - **Example (C′, over `FQ 0`, `e = exp(1)`):** `exp(2e)·exp(x+e)·exp(x+e+e²)·exp(e²/2)·exp(e)`.
    `sfIn`, no log, in `InTransClass` (checked by hand). Charged `(1,15)`, `(1,17)`, then the
    fallback at 15. The builder succeeds with a 4-entry ledger, `ledgerFreeB = false`, no descent,
    and `integrateE` refuses `notFree` with every proposer, so ADR 0051's C-S2 is false on
    `S2bInR` as stated.
  - **Controls without the fallback:** `exp(e)` before `exp(x+e)`, without `exp(e)`, without
    `exp(e²/2)`, and simple exp constants such as `exp(1/2)·exp(1/3)·exp(x²)`.
  - **Trigger:** an x-free exp inside an x-dependent exp's argument. The lead's decision
    (2026-12-07): ADR 0051 narrows `S2bInR` to exclude it (S2b-P2's free-ledger lemma proves the
    fallback unreachable there), and a later ADR 0055 amendment fixes this debt to widen it back.
    A fix must also cover this mechanism, for example by making the genE constant's choice stable
    across passes or charging it.
  - **Where:** `notes/reviews/2026-12-07-s2bp-debt27-spike.md` (the sub-agent's report, verbatim,
    with the confirmation). Probes: `~/scratch/s2bp/debt27/`, `~/scratch/s2bp/c27.lean`.
  - **The headline's scope excludes two shapes because of this debt** (ADR 0051 S2b-P,
    2026-12-07); the fix should restore both: an x-free exp inside an x-dependent exp's argument
    (`expArgHasXFreeExp`, C′'s trigger) and an exp inside an x-free exp's argument
    (`xFreeExpArgHasExp`: such a constant's part is written in another entry's symbol, whose meaning
    changes when that entry is re-based, so the cross-pass argument that a position is re-based at
    most once does not apply). Neither excludes a corpus entry.
  - **The fix, scoped** (ADR 0051 S2b-P2, read-only, 2026-12-07): an ADR 0055 amendment that
    re-bases exp constants inside the pass instead of restarting. A new `ConstOps.rebase j d`
    (σⱼ ↦ σⱼᵈ, an injective ring hom fixing ι(K₀); `FQ` needs a computable, lawful one); `bstep`'s
    `rescaleE` branch replaced by one step mapping the whole state through ψ (tower by
    `TowerK.mapF`, values, ledger aⱼ/den and ψ of log constants, earlier annotations' exponents ×den,
    the mirror), then an integral annotation; `loopStep`'s `rescaleE` arm, `BRun.ediv` and charged
    kind `(1, p)` removed (`fuelOf` unchanged). Pinned definitions (`ConstOps`, `BRun`, `bstep`,
    `loopStep`) and TB-S12b/S12c's statements change (sign-off). TB proofs to redo: the 27 that
    case-split `bstep` gain a case (simple invariants 600–1,000 lines; TB-S8's semantic chain,
    walk replay, symbol-free and realization invariants, which need `visitC`/`walkC` to commute with
    ψ, 800–1,500); about 1,700–3,300 lines in all. No new termination argument. It would restore
    both narrowings above (F1 widened to exp symbols in Q), and S2b-P2's cross-pass simulation (F2)
    can then be deleted.

## 28. `Risch.G5.K.Sound`'s import closure pulls in the Jacobian, torsion and hyperelliptic stacks

- **Where:** `Risch/G5/K/`'s imports. Since debt 21's G5 half, `Risch.G5.Run` imports
  `Risch.K0.G5Compat`, which imports `Risch.G5.K.Sound`.
- **Why it is debt:** `Risch.G5.K.Sound`'s closure includes `Risch.JacK` (94 modules), `Risch.Jac`
  (20), `Risch.Tor` (11) and `Risch.Hyp`/`Risch.HypK` (12). These are likely imports that were never
  narrowed, not real dependencies of the G5 soundness chain.
  - The G5 half grew `Risch.G5.Run`'s closure by 253 modules, 43,656 lines and 184 MiB of `.olean`.
    250 of those modules (182.6 MiB) come in through `Risch.G5.K.Sound`.
  - Importers of `Run` now load that much more. At debt 21's T1, `Test/Adr38Tests.lean`'s peak rose
    +3.96% (+164 MiB) and `Test/Adr38CTests.lean`'s +4.08% (+168 MiB). The lead accepted this as
    import-closure growth, and the measurement is in `notes/2026-11-27-debt21-build.md`.
  - Narrowing those imports could recover most of the 184 MiB.
- **Suggested fix:** a narrowing pass over `Risch/G5/K`'s imports, checked by `check_imports.py` and
  T1 on the watched files (the two `Adr38` tests above among them).
- **Found by:** debt 21's T1 for S5–S8 and the closure measurement (`~/scratch/d21s8/closure.py`),
  2026-11-28; recorded at the lead's request.

## 29. Flake: `run_limited_rusage` can lose the CPU time of a run that ended normally (resolved)

- **What:** `run_limited_rusage` returned CPU time `None` for a command that ran normally (status
  `ok`, exit 0, 1.01 s), so `test_cpu_secs_counts_cpu_not_wall` failed in a gate (record
  `f2cd96a9`, `Busy: no`). It had passed on the previous gate.
- **Where:** `scripts/proclimit.py` (`_RusagePopen`, `run_limited_rusage`); the failing check is
  `scripts/test_proclimit.py` (`test_cpu_secs_counts_cpu_not_wall`).
- **Why it is debt:** a race in reaping, so a gate can fail on a correct merge.
  - `_RusagePopen` records the child's rusage in `_try_wait`, the hook through which `Popen.wait`
    reaps with `os.wait4`.
  - CPython's `Popen.poll()` (`_internal_poll`) reaps with `os.waitpid` directly and never calls
    `_try_wait`.
  - `run_limited_rusage`'s loop calls `p.poll()` between `communicate(timeout=0.05)` slices. If the
    child exits after a slice has timed out, `poll()` reaps it and the rusage is lost.
  - It is not the systemd scope: the run had none, and the reaping path alone reproduces it.
    `poll()` on a child that has already exited returns `0` with `rusage = None`.
- **Suggested fix:** `_RusagePopen.poll()` reaps through `_try_wait` as well, with
  `Popen.wait`'s lock and `ECHILD` handling. The deterministic case `test_poll_keeps_rusage` has a
  negative control: the class without the override loses the rusage on the same path. A
  repetition case is `test_cpu_secs_never_lost_on_short_runs`.
- **Found by:** gate record `f2cd96a9` (2026-11-29); recorded at the lead's request.
- **Resolved:** by the suggested fix, on branch `proclimit-rusage` (gated on its own): its merge
  to `main` carries this line. The new cases fail on the unfixed `proclimit.py`
  (`test_poll_keeps_rusage`: `AssertionError: (0, None)`).

## 30. Three copies of S2 code with one hypothesis dropped (ADR 0058 part A S3)

- **What:** S3 copied three pieces of S2's `K`-side code, proofs verbatim, each with one hypothesis replaced or
  dropped, instead of generalizing the originals:
  - `Risch.G5.K.exists_fibreW_of'` (`Risch/AlgC/M2/FibreW.lean`): `exists_fibreW_of` without `hπf : IsCoprime π f`,
    which its proof never reads (B2's ramified fibres `π ∣ f` need it);
  - `Risch.G5.K.overPl_iff_root_ofσ'` (`Risch/AlgC/M2/PointsW.lean`): `overPl_iff_root_ofσ` with its support
    hypotheses (`SuppFacts`, membership) replaced by the two facts the proof reads, `BasisFacts` and the witness's
    `PlaceCheck` (B2 builds the support from these witnesses);
  - `Risch/AlgC/M2/CertR.lean`: `checkK5RestK`, `discRank5RestK`, `exists_checkK5Rest`, `kprime5_ofK`,
    `checkK5_sound_ofK` with the `DegOnePrimeSystem` lookup replaced by the given prime `R` and `σ` (§9g of ADR 0058
    part A; `torsion_iff_red_bK` has no service over a general `K`).
- **Why it is debt:** two copies of the same proof to maintain; a later fix to an original does not reach its copy.
- **Suggested fix (the lead, 2026-11-30):** each is likely replaceable by generalizing its original: drop `hπf`
  from `exists_fibreW_of`; state `overPl_iff_root_ofσ` from `BasisFacts` and the place check, with the support
  form as a corollary; parameterize S2's certificate lemmas by the prime (`R`, `σ`), with the
  `DegOnePrimeSystem` forms as corollaries. The originals are S2's (trust-base-adjacent K0-3 texts where signed):
  a change to a signed text needs the lead.
- **Found by:** S3's build, 2026-11-29.

## 31. M2-S25K `principal_descentK` carries five hypotheses its proof never reads (ADR 0058 part B B3)

- **What:** `Risch.AlgC.M2.principal_descentK` (`Risch/AlgC/M2/RB/DescKMain.lean`, signed text M2-S25K) takes
  `hK : Algebra.IsAlgebraic ℚ K`, `hs : SuppFacts …`, `hm : checkMults s m = true`, `hdeg : degWK s m = 0` and
  `hD : ⇑D = wdivFun … s m`; its proof reads none of them. It is `principal_descentK_core`, which takes only
  `superM1`, `τ`, the orders `hord` and `hunseen`: CL over `K` gives `a` with `div a ≥ D`, then `a/u` has no
  poles at any place of `L`, so it is a constant (`const_of_noPoles`), and every `K`-place has a place of `L`
  over it (`dplace_surjK`). Milestone 1's M1-S25 needed the degree (its last step is the lifted degree at a
  prime); B3's route does not.
- **Why it is debt:** a signed statement stronger than its callers need asks them for facts they must
  establish (M2-S16 calls the core to avoid that); the extra hypotheses also suggest a dependence that is not
  there.
- **Suggested fix:** a possible simplification (the lead, 2026-11-30): restate M2-S25K as the core (a change to
  a signed text: the lead's), or keep it and let callers use `principal_descentK_core`.
- **Found by:** B3's build, 2026-11-30.

## 32. `expVecs`' coprime-base fuel is a count, not the size (ADR 0055; resolved)

- **What:** `Risch.TB.FQOps.expVecs` builds its coprime base with `cbase (8 * n * n + 8)`, where `n`
  is the number of numerators and denominators: a count. Each `refineStep` peels one common factor,
  so `[2, 6ᵏ]` needs about `k` steps. Past 136 steps (two rationals) `cop` fails and `expVecs` is
  `none`, so `indepAt` is false and `relAt` is `none` at that point. For constant entries the
  values are the same at every point.
- **Where:** `Risch/TB/Interface.lean` (`FQOps.expVecs`, `FQOps.cbase`, `FQOps.refineStep`,
  `FQOps.indepAt`, `FQOps.relAt`, `FQOps.opsFQ`).
- **Why it is debt:** the in-class input `log 2·log 6¹⁴⁰·e^{x²}` gets an uncertified (free) ledger at
  every point, and `log 2·log 2¹⁴⁰·e^{x²}` misses its relation. `integrateC` then answers a false
  `notFree`, and ADR 0051's S2b refuses the input with every point proposer. No point search helps.
- **Suggested fix:** ADR 0055 amendment F (the lead, 2026-11-30): fuel `Nat.log 2 (Π ns) + 1`
  (each step divides the list's product by `g ≥ 2`), with the two inputs as guards and a
  perturbation in the statement check. Built on branch `adr55-amendF`, awaiting the trust-base
  sign-off. Resolve this entry when it merges.
- **Found by:** the re-review of ADR 0051 v3.2 (R-1), 2026-11-30.
- **Resolved:** by ADR 0055 amendment F (fuel `Nat.log 2 (Π ns) + 1`), signed off 2026-12-01 and
  merged through the gate (`5a2fa49d`).

## 33. `integrateC` refuses `log 2·log(c₀+1)·log 3·e^{x²}`: the builder's `logIndep` is whole-list (ADR 0055)

- **What:** for the ledger `[2, c₀+1, 3]`, ADR 0055's builder certifies `3` independent of
  `[2, c₀+1]` only at a point where all three values are independent (`indepAt`, whole list).
  - The two fixed points and amendment S's 64 searched points take `c₀ ∈ {−4, …, 3}`. At each of
    them `[2, c₀+1, 3]` is dependent or has a zero or unit value.
  - Amendment S′ (the per-entry `Nat.find`, after amendment S's search) stops at `c₀ = 0`. There
    `3` is outside the span of `[2, 1]`, but `1`'s vector is `0`, so the whole-list `indepAt` fails.
  - So the ledger is left uncertified, and `integrateC` answers `notFree`. ADR 0051's S2b refuses
    it with the proposer `ptNone`.
- **Where:** `Risch/TB/Interface.lean` (`FQOps.opsFQ`'s `logIndep`, `FQOps.indepAt`,
  `FQOps.searchPt`); `Risch/TB/Indep.lean` (TB-S10a, `logIndepFQ_sound`).
- **Why it is debt:** an in-class input (in ADR 0051's `S2bInR`) that ADR 0055's own run refuses.
  No statement claims `integrateC` answers it, so nothing is false. Only S2b's own proposer `ptDyn`
  answers it (gen `notElementary`), because `ledgerFreeAt` reads `outSpanAt` per entry.
- **Suggested fix:** fix (b) of the re-review: the builder's `logIndep` per entry, accepting
  `outSpanAt` at the searched point. TB-S10a then needs re-proving from the builder's invariant
  that `bs` is already independent, so it is a larger ADR 0055 amendment (trust base: `opsFQ` is
  pinned).
- **Found by:** the re-review of ADR 0051 v3.3 (V-3), 2026-12-01
  (`notes/reviews/2026-12-01-adr51v4.md` on `adr51-s2b`); recorded at the lead's request.

## 34. S2b-E family 2: generic bodies beside today's `ℚ` bodies (duplicated code, ADR 0051)

- **What:** ADR 0051's stage S2b-E writes the exp-path drivers generic over a constants field `K₀`
  (`drvsK`, `paramExpX0K`, `paramExpXK`, `expNDK`, `sdStageK`, `expBDK`, `bdStageK`, `logDeriv3K`,
  `ldAlpha0K`, `limIntExpXK`, `baseParamXK`, `baseParamWK`, `boundBaseParamK`, and the helpers `ofLK`,
  `toLK`, `stripLK`, `strip0K`, `logDerivOK`, `askAtK`, `PLDQ.liftK`) **beside** today's `ℚ` bodies, which
  stay untouched; each `ℚ` pin (`drvsK … = drvs`, …) is proved (by `rfl`, by case analysis on a `match`,
  or by induction on the tower). About 300 lines are duplicated.
- **Where:** `Risch/P11b/Exec.lean`, `Risch/Exp/Driver.lean`, `Risch/Run/Question.lean`; the pins with
  S2b-E.
- **Why it is debt:** two copies of each body must be kept in step; the pins catch a drift at `ℚ`, not
  a change made to both. It was chosen over making today's bodies the `ℚ` specializations of the generic
  ones (option (a)), because that leaked the generic types into many proofs of the signed P11b
  statements (the lead's decision (c), 2026-12-01; ADR 0051, S2b-E family 2 spike).
- **Suggested fix:** once the generic bodies are the ones in use, make today's bodies their `ℚ`
  specializations in one pass, repairing the proofs that reason about the bodies' text.
- **Found by:** ADR 0051 S2b-E's family 2 spike, 2026-12-01; recorded at the lead's request.

## 35. The `FQ k` finder's fast path on non-squarefree input searches its whole grid before Yun (ADR 0059)

- **What:** the fast path (`fastPoint`, M-3) searches the grid `{zig 0, …, zig D}^{k+1}`, `D = fastBound`
  (`totdeg lc + (2n − 1)·e`), for a lucky point. A squarefree `g` always has one there (R-S19). A
  non-squarefree `g` has none, so the search tries all `(D + 1)^{k+1}` points (each a specialization and a gcd
  over `ℚ`) before the slow path (Yun over `FQ k`) runs. For `k = 1` and `D ≈ 90` that is about 8,000 points.
- **Where:** `Risch/Roots/FQ/Code.lean` (`fastPoint`, `searchFrom`).
- **Why it is debt:** cost only (soundness and completeness do not depend on the fast path, R-S13′); the
  producer passes the finder `dyn`'s squarefree part, so it does not reach this case today. A line instead of a
  grid would bound the search by `D + 1` points, but whether a line is suitable is not known without the
  discriminant over `ℤ[c]` (ADR 0059 §5.1).
- **Suggested fix:** if a caller ever passes non-squarefree input, decide squarefreeness first (Yun's
  `gcd(g, g′)` over `FQ k`, or a cheap specialized test) and skip the grid when it fails.
- **Found by:** ADR 0059's M-3 (the review), the grid accepted and this case recorded by the lead, 2026-12-02.

## 36. `g`-parameterized copies of G5's and milestone 2's good-prime lemmas (ADR 0060 S1b)

- **What:** S1b copied three good-prime lemmas, proofs adapted, with `inScope5`/`superM1` (which hold
  only where `gcd(n, deg f) = 1`) replaced by the three facts the proofs read: `|holoIdx n D| = g`,
  `1 ≤ g` and `1 ≤ D`, with `g` a parameter:
  - `Risch/AlgC/M3/PrimeB3.lean` (`exists_good_prime_inv_g`): G5's `exists_good_prime5_inv`
    (`Risch/G5/GoodPrime.lean`);
  - `Risch/AlgC/M3/Prime3.lean` (`cofinite_goodA_g`): milestone 2's `cofinite_goodA`
    (`Risch/AlgC/M2/Prime.lean`);
  - `Risch/AlgC/M3/PrimeRB3.lean` (`cofinite_goodB_g`): milestone 2's `cofinite_goodB`
    (`Risch/AlgC/M2/RB/PrimeRB.lean`).
- **Why it is debt:** two copies of each proof to maintain; a later fix to an original does not reach its
  copy.
- **Suggested fix (the lead, 2026-12-03):** generalize the originals in place, stated for any `g` with
  those three hypotheses, and recover today's forms as the instance `gcd = 1` (where `inScope5` gives
  them). The originals are G5's and milestone 2's (signed texts where signed): a change to a signed text
  needs the lead.
- **Found by:** ADR 0060 S1b's build, 2026-12-02.

## 37. routecheck's path filter is approximate: it depends on all of `Risch`

- **What:** local CI runs the compiled routed check (`routecheck`, ADR 0017 T3) only when a merge changes a
  path in `ROUTECHECK_PATHS` (`scripts/ci_local.sh`): `Risch/Route/`, `Risch/Build/`, `Risch/Sqrt/`, the
  routecheck data, and since 2026-12-03 `Risch.lean`, `lakefile.toml`, `lakefile.lean`,
  `lake-manifest.json`. But `Scripts/RouteCheck/Common.lean` imports all of `Risch`. So a change elsewhere
  can break it unseen: an instance or notation in a file `Risch.lean` already imports transitively, a
  changed definition the routed code calls, or a new import added to a file other than `Risch.lean`.
  Only the daily full run and the release tag's `CI_LOCAL_ROUTECHECK=always` run catch these.
- **Where it happened:** ADR 0059's merge `c124fd19` added `CompPoly.Multivariate.{MvPolyEquiv.Instances,
  Restrict}` to `Risch/Roots/FQ/Code.lean`. CompPoly's `@[default_instance]` `GetElem` instance on
  `Unlawful` then elaborated `Scripts/RouteCheck.lean`'s untyped `let order := …` and `IO.mkRef 0` as
  CompPoly types, and the file failed to compile. Its gate skipped routecheck. The daily full run on
  `0fdb9dd` (record `9a42d839`) failed at step 23.
- **Mitigations so far:** every binding in the template (`scripts/run_route_corpus.py`) is annotated, and
  the path filter covers `Risch.lean` and the lake files.
- **Suggested fix (open):** decide from the import closure instead of a path list, e.g. run routecheck
  when any module in `Scripts.RouteCheck`'s closure changed. Or accept the cost of running it on every
  gate (about 10 min).
- **Found by:** the daily full run, 2026-12-03; recorded at the lead's request, 2026-12-03.

  Signed off by the lead (2026-12-03), conditional on the checks below, which passed. `CI_LOCAL_ROUTECHECK=always scripts/ci_local.sh 9ecdadeb` passed with routecheck run and passing, record `notes/ci-runs/9ecdadeb…md`. The four CI self-tests passed (`test_ci_local.sh`, including the new cases `routecheck-run-risch`, `-manifest`, `-lakefile` and `routecheck-skip-nearby`; `test_docs_only.sh`; `test_gate_merge.sh`; `test_preflight.sh`).

## 38. `checkMaxAt`'s (c4) is exponential in the radical exponent `k` (flagged for class P)

- **What:** GC's local maximality check `checkMaxAt` (G1-E4) verifies `Iᵏ ⊆ pO` by enumerating all
  `nᵏ` products of `k` generators (`List.range (n ^ c.k)`). For the closed-form certificate of `biInf` at
  `t` on K1 (ADR 0060 §6.2) `k = e = n/gcd(n, d)`, so the check costs `nᵉ` products: `n = e = 7` did not
  finish in 25 minutes.
- **Why it is debt:** a general checker that is exponential in the ramification makes the
  "general checker, closed-form producer" shape unusable for class P's certificates in practice; ADR 0060
  chose a direct proof (option (b)) for K1 for this reason.
- **Suggested fix (open):** a (c4) that checks `Iᵏ ⊆ pO` by repeated squaring of the ideal (`I^{2j}` from
  `I^j` with a basis kept in Hermite form), or a certificate carrying a basis of `Iʲ` for each `j ≤ k`, so
  the cost is polynomial in `n` and `log k`. A trust-base change (the checker), for sign-off.
- **Found by:** ADR 0060 S3, the timeboxed check of option (a), 2026-12-03; recorded at the lead's request.
- **Resolved (2026-12-13, branch `adr65-c1b`):** ADR 0065 D-C1-1 replaced (c4)'s enumeration by the (c4′) chain
  check (`checkChain`, `k·n·r` products). The four slowest check files got faster (e.g. `Adr43Checks` 191 → 104 s).

## 39. F1's Zassenhaus recombination is exponential in the number of modular factors

- **What:** `factorQ` (ADR 0052 F-D6) recombines the `r` Hensel lifts by trying subsets, smallest first. Since ADR
  0060 §11as the subsets are enumerated lazily (`recombineL`, proved equal to the signed `recombine`) with a
  constant-term pre-test and an early stop, so a polynomial whose factors are small subsets is fast. But a
  polynomial that is irreducible over ℚ (or whose factors use about half the lifts) while splitting into many
  factors mod `p` still costs about `2^r` subset tests: Swinnerton-Dyer-like polynomials, and the norms Trager's
  algorithm builds (`factorNF`). 1.1.2.4:1689's degree-32 norm has `r = 20` at `p = 11`; before §11as the eager
  recombination took 67 s.
- **Why it is debt:** the run's R-B stages factor such norms over the residue fields, and T10 (an entry over
  300 s) depends on them.
- **Suggested fix (open):** van Hoeij's lattice recombination (knapsack factoring, LLL on traces of the lifts),
  polynomial-time in practice; or choosing, among a few good primes, the one with the fewest modular factors (this
  changes the order of `factorQ`'s output, so it needs a statement review, not only an equality proof).
- **Found by:** ADR 0060 S6a's T10 timing (§11as), 2026-12-06; recorded at the lead's request (2026-12-06).

## 40. C-S3b's hypothesis `hlog`: the simulation lemma that would drop it (ADR 0051 S2b-C2)

- **What:** C-S3b (`integrateE_conservative_builder`, `Risch/S2b/Conservative.lean`) is proved under
  `hlog`: where ADR 0044's producer succeeds (`buildS e₀ = some c`, `repOfS e₀ c = .ok o`), its tower
  is a log tower. Where it succeeds with an exp step, `integrateE` answers `viaP` while `integrateC`
  goes on to ADR 0055's builder, and C-S3b would need the builder never to answer `ranAbs`/`ranGen`
  there. The missing piece is a simulation lemma: the builder's first pass mirrors `buildS` step by step
  (an exp node outside the span gets `genE 1 0 0 []`, the `rw` nodes and log generators match, no
  restart and no event), so its certificate's tower, and by `towEq` the descent's, keeps the exp step,
  and `integrateC` answers `toS2b`.
- **The spike's measurement** (`spike/s2bc3b`, `notes/decisions/0051-draft/s2bc3b-spike/REPORT.md`):
  3294 translated inputs (the corpus and Rubi's exp/log chapters, plus 68 constructed). 326 corpus inputs
  have ADR 0044's producer succeed with an exp step; 304 of them ran to the end, and `integrateC`
  answered `toS2b` on every one (159 with `viaP` `integral`, 143 `notElementary`, 2 with `viaP` timed
  out); 22 timed out. Of the constructed inputs, 46 of 47 such inputs answered `toS2b` and one timed out.
  No `ranAbs`/`ranGen` answer on any of them, and no builder tower whose shape differs from
  `repOfS`'s.
- **Estimate:** about 1,000–1,500 lines (the builder's first pass against `buildS`'s walk, then
  `repOfC`'s descent check).
- **Listed with ADR 0061 (the generic-to-special transfer) and C-S8 (`hyp_nonvacuous`, a formal
  exp-log model) for the later strengthening milestone.**
- **Guard:** `Test/S2bC3b1.lean` and `Test/S2bC3b2.lean` (split from `Test/S2bC3b.lean`, 2026-12-07) check, on 23 such inputs from the spike's families (about 125 s), that ADR
  0044's producer succeeds with an exp step, `integrateC` answers `toS2b`, and the two runs never
  disagree in kind.
- **Found by:** S2b-C2's scoping (finding 3) and the C-S3b spike, 2026-12-03; the lead's option (B),
  2026-12-03.

## 41. Tests that `import Risch` carry the whole library's memory baseline, and it grows

- **What:** 239 of the 511 `Test/*.lean` files import all of `Risch`. Each run then loads every module's
  `.olean`, so its resident memory starts at `import Risch`'s baseline, whatever the file tests. In the
  gate of the merge `33902a7` (ADR 0060 S6b, 2026-12-07), the 235 such files in the parallel phase
  peaked at 5,913–6,311 MB (median 5,985 MB), against a median of 4,545 MB for the 270 files with
  narrower imports. The baseline was about 5.75 GB on 2026-11-26 and grows with the library.
- **Where:** `Test/*.lean` (the files whose import line is `import Risch`); `scripts/run_tests.py`
  (`DEFAULT_RSS_MB`), whose default cap the baseline sets.
- **Why it is debt:** the per-file cap must sit above the baseline, not above the test's own work, so the
  cap had to be raised twice (6,144 → 7,168 MB on 2026-11-26; → 11,008 MB on 2026-12-07, sized to 8 jobs
  in the gate's 90 GB container), and every raise lowers the gate's parallelism (14 → 12 → 8 jobs; the
  parallel phase's estimated time goes from 1,765 s to about 2,600 s). Per-file overrides were added
  for files that crossed the default only because of the baseline (`Test/NoImplementedBy.lean`, ADR
  0060 S6a's eight files; removed with the 2026-12-07 raise).
- **Suggested fix:** narrow each test's imports to the modules it uses (as `Test/Adr57K03Binders.lean`
  and `Test/HiddenMaps.lean` were narrowed for ADR 0057 K0-3), checked by T1's timing and the
  gate's peak-RSS column; then lower `DEFAULT_RSS_MB` again. Files that must see the whole library
  (`Test/NoImplementedBy.lean`, the binder scans) keep `import Risch` with their own override.
- **Found by:** ADR 0060 S6a's per-file memory limits (`notes/decisions/0060-m3-k1.md` § "11av. The
  rational path, partly built…", signed off in § "11aw. The rational path finished…"), and the lead's
  request for this entry with the raise (2026-12-07).

## 42. Two reduction models: milestone 4's plane model sits beside milestone 3's Kummer model

- **What:** there are two reduction models.
  - Milestone 3's Kummer model: `onCurveK3`, `ordK3`.
  - Milestone 4's plane model: `onCurveP`, `ordP` (ADR 0062 P6).
  - Inputs in both classes, such as the Fermat cubic, take the plane path. The plane model does not
    generalize the Kummer one, because P6-L1 (the bridge) was dropped.
- **Where and fix:** `Risch/AlgC/M3/RedModel3.lean` (`onCurveK3`, `ordK3`);
  `Risch/AlgC/M4/P6/Model.lean` (`onCurveP`, `ordP`, `infDatumP`);
  `notes/decisions/0062-m4-plane.md` § "2.27.20 P6-L1 has no consumer: …".
  - Unifying them needs the affine comparison `ordK3 n f b P = ordP (Yⁿ − f) b P` at the smooth
    points of `yⁿ = f`, about 150–400 lines.
  - No proof consumes it. Milestone 3's signed texts stay verbatim, but they are no longer literal
    instances of milestone 4's (decision 2's alternative (b), in place of §1.2 item 2's (a)).
- **Found by:** ADR 0062 § "2.27.20 P6-L1 has no consumer: …" (commit `1f2fea4c`, branch
  `adr62-m4`), on the lead's question whether anything in P6–P8 needs K1 as an instance of the plane
  model. The entry was added at the lead's request (2026-12-10).

## 43. N1-S4's headline `integrateE_completeOn_N1` holds only modulo R2 (`freeE` on the free entries)

- **What:** the signed headline (ADR 0064 N1-S4,
  `ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1 rep e₀) (runE (towerBuilderFQ k) rep)` for
  every lawful `rep`) is **not proved**. On main is `integrateE_completeOn_N1_of_R2`. It has the
  signed statement, plus one hypothesis, R2.
- **R2, exactly.** For every `e₀` with `S2bInN1 rep e₀`, every certificate `c` with
  `buildFQ rep k e₀ = .ok c` and `c.descent = none`, and the run's Smith-form certificate
  (`gensOf c.ledger (splitLedger σ c.ledger).1 (splitLedger σ c.ledger).2 = some (gens, ders)`):
  `freeE rep ptDyn k (nEL e₀) (c.ledger.filter fun ent => !(RadCert.mk gens ders).dep.contains ent.idx) = true`.
  So the free entries, meaning the ledger without the dependent ones, are certified free. This is
  the fourth of the radical route's checks (`radRoute`'s `ok`). The other three are proved
  (`reduceTop_ok`, `radCert_check_ok`, `RadFlatRun` (i)).
- **Where:** `Risch/S2b/RadComplete.lean` (`integrateE_completeOn_N1_of_R2`, `runE_total_N1`,
  `fromBuilder_decided_N1`, `relRoute_decided_N1`: R2 is the hypothesis `hR2`). Also
  `notes/decisions/0064-notfree.md` § "16.24 N1-S4: (R1) and (R3) proved, R2 left as known debt…".
- **Why it is debt:** R2 follows from `freeE_complete` once the free sub-ledger is `LedgerFree`.
  That has two halves:
  - **The exponents' half (Q-independence of the free entries' `a`).** This is likely from
    `splitLedger` itself, but not yet proved. `splitLedger` keeps an exp entry free only when
    `spanQS` finds no coordinates over the earlier free exponents, and every log entry is free with
    `a = c·σ_i` for a fresh symbol `σ_i`. So the free exponents are built greedily as a basis.
    Needed: `spanQS`'s completeness (no coordinates means not in the span), and the freshness of a
    log entry's symbol with respect to the earlier entries' data (the ordering facts of
    `bpass_OI` / `Risch/TB/NL/OrdPass.lean`, linear part only).
  - **The log bases' half (the free log entries' `b` multiplicatively independent up to sign).**
    Step 4 proves `LedgerFree` of the whole ledger through `ledgerFree_of_ord`
    (`Risch/TB/NL/FreeL.lean`, with `OrdPass`/`OrdStep`, about 960 lines). That argument realizes
    the ledger by a **field** homomorphism `κ'' : FQ (k+J) → M(r)`, which is injective. It then
    uses injectivity at every step, for example `rel_zero` and the "`σ_ℓ^z ∉ SymF`" facts read
    through `κ''`.
    - Here no such map exists. N1's readings send the dependent symbols to algebraic values
      (`σ_√2 ↦ √2`), and a field homomorphism must send the independent variables of `FQ` to
      algebraically independent values.
    - So the ledger is read only through `ψ : R_D →+* ℂ` on the subring `R_D = F[σ_D]`, which is
      not injective. Step 4's argument does not transfer as it stands.
    - A proof has to run the structure argument on the free sub-ledger through ψ. It needs ψ's
      readings of the free entries (`LedgerIndepN1`'s consistency), the algebraic independence of
      the free used symbols' values, and the kernel of `E` on `cS r`.
- **Suggested fix:** prove the exponents' half from `splitLedger`, and the log bases' half by a
  ψ-based variant of `ledgerFree_of_ord` restricted to the free entries. Then discharge `hR2` in
  `integrateE_completeOn_N1_of_R2` to obtain the signed `integrateE_completeOn_N1`. Estimate:
  400–700 raw lines (ADR 0064 §16.24). Radical constants are paused (the lead, 2026-12-13), so this
  is not scheduled.
- **Found by:** ADR 0064 N1-S4, §16.23–§16.24.

## 44. C1's Round-2 producer is slow on the §10 test curves (decision 5: speed-ups after measurement)

- **What:** the reference producer `Risch/GC/R2Prod.lean` (with the chain producer `Risch/GC/ChainProd.lean`) is
  correct on every curve tried — its certificates pass the real `checkMax`/`checkMaxAt` — but slow, measured with
  `#eval` (interpreted) on 2026-12-13:
  - small curves (cusp, `C_tri`, E1, the high-multiplicity quartic, finite and at ∞): `Test/Adr65R2Prod.lean`, 6 s;
  - the nodal quartic: ≈ 40 s; the cuspidal quartic of §10.9a.1: ≈ 29 s **without** the (c4′) chain, and more than
    15 min (stopped) once `MaxCert.withChain` builds the chain;
  - the `n = 5` curve of §10.9a.1: more than 60 min (stopped). One round's profile (before the `Cw` fix,
    8cbb7228): 31 s diagonalizing the generator matrix `G` and 57 s solving through it (both now gone:
    `G⁻¹ = diag(1/h)·Vi`), 102 s for the stacked `[Φ mod p ; p·I]` diagonalization (still there).
  - The PARI prototype (§11.10a) runs the same algorithm on the `n = 5` curve in 28 s.
- **Why it is debt:** the producer is the reference finder for class C (decision 1); a reference that takes over an
  hour on a quintic is not usable for the corpus, and tests can only exercise small curves.
- **Suggested fixes (open; none touches the checker):**
  - chain levels `Iʲ + pΛ` instead of `Iʲ` (still a valid chain: `G·(Iʲ + pΛ) ⊆ Iʲ⁺¹ + pΛ` and `Iᵏ + pΛ ⊆ pΛ`), so
    generators can be reduced mod `p` and degrees stay below `deg p`; the chain construction is the current
    bottleneck on the cuspidal quartic;
  - the stacked diagonalization with its top block kept reduced mod `p` during elimination (rows of `p·I` are in
    the matrix), or a Hermite-style pivoting that bounds coefficient growth;
  - a compiled run (`#eval` interprets the imported code).
- **Found by:** ADR 0065 §11.11, C1 checkpoint 3 and after (profiles in `~/scratch/adr65/c1/build/`); recorded at the
  lead's request (2026-12-13: "Record the Round-2 producer's speed (including the n = 5 total) as measured debt
  under decision 5").
- **Update (2026-12-15, ADR 0065 §18.6, §18.8):** `absIrrDecide` on §10.9a's nodal quartic
  `y⁴ + x³y + 2x⁴ + 3y² − 3x² + x³` did not finish in 20 min (interpreted, `rc = 124`;
  `~/scratch/adr65/c5b/t/P2.lean`), so C5b's tests use a quartic where it finishes. **This blocks practical class C use
  on ordinary nodal quartics, and should be fixed before class C is announced** (lead, 2026-12-15). The fix is to be
  estimated when convenient; no build now.
- **Update (2026-12-15, scoping, `notes/2026-12-15-debt44-absirr-profile.md`):** the 20+ min are the (c4′) chain:
  `spanBasis` diagonalizes the products exactly and its coefficients explode (57,000 bits by step 7), although every
  product is ≡ 0 mod `p`. With chain levels `Iʲ + pΛ` the nodal quartic's run takes 17 s and the cuspidal quartic's
  13 s, and every certificate passes the unchanged checkers. Further fixes measured: D1's multipliers computed once
  (14×, proved-equal candidate), fast division (43× on division, 2× inside D1). The `n = 5` curve also needs a fix to
  D1's own coefficient growth. The note has the proposed fixes with size estimates (required core: 190–400 lines) and
  the certificate route's timings on eleven curves (`checkAccept` ≤ 0.5 s on every curve that finished).
- **Update (2026-12-15, ADR 0065 amendment C, `notes/decisions/0065-amendment-C-chain.md` §10):** F1 (chain on
  `Iʲ + pΛ`), F2, F3 and F5 built (branch `adr65-amendC`). `absIrrDecide` on the nodal quartic now takes 3.8 s
  interpreted (cuspidal quartic 3.1 s); the blocker for class C on ordinary nodal quartics is removed. **Still
  open:** F4 (fast CompPoly division) and F6 (content-free basis; a `[BasisNorm K]` binder on the pinned
  `absIrrDecide_complete`), deferred together (lead, decision C2). The `n = 5` curve of §10.9a.1 takes 132 s plus
  22 s for `checkAccept`.

## 45. C2's place producer is slow on large fibres: witness conversion into one `K[z]/(μ)` (measured on the PARI prototype)

- **What:** C2's place producer, measured on the PARI prototype (ADR 0065 §12.6a, §12.7; `~/scratch/adr65/c2/proto/`;
  `nice 19`, 16 GB scope, no lock, 2026-12-14):
  - the `n = 5` nodal curve's degree-18 fibre (§10.9a.1): the Newton–Puiseux producer found its places, `(2, 1)` and
    `(1, 3)`, in **49 min** (2,955 s; `t8.gp` → `t8.out`, once PARI's thread stack was set on the command line). Its
    checker step (`ckFibre`) did not complete: the run's 2-hour limit expired during it (`rc=124`, recorded after
    the run finished; an earlier reading of the half-written log said "no recorded exit status").
  - the same fibre by amendment A (θ-route, `kdw.gp`): the places in 2.3 s (`kd.gp`), but the witness completion
    did not finish within the run's 90-minute limit;
  - the nodal quartic's degree-10 fibre: 157 s (Newton–Puiseux), 169 s (θ-route); the cuspidal quartic's degree-9
    fibre: 71 s and 82 s.
  In both routes the time goes to writing every witness in one simple extension `K[z]/(μ)` of degree up to
  `f·deg π` (54 for the `(1, 3)` place): a primitive element's minimal polynomial and a linear solve over it
  (`toz`, `minpoly`), not to finding the places.
- **Why it is debt:** the witness format (`PlaceWK`: one `μ` over `K`) is the checker's (D-C2-3: unchanged), so the
  producer must convert; at fibres of degree ≥ 10 this dominates, and C2's Lean producer will inherit it (and be
  slower, interpreted).
- **Suggested fixes (open; none touches the checker):** compute the expansions directly over `K[z]/(μ)` once `μ`
  (from `resgen`, §12.2 step 2) is known, instead of over a tower and converting; reduce coefficient size
  (`polredbest`-style choice of the residue generator); lower the precision when `s = ord F_y` is small.
- **Found by:** ADR 0065 §12.6a and §12.7 (the lead, 2026-12-14: "Record the degree-18 fibre's 49 minutes as
  producer speed debt").
- **Update (2026-12-15, scoping, `notes/2026-12-15-debt45-c2-place-producer-profile.md`):** in the Lean producer
  (`fibreC2`), 85–95 % of a linear fibre's time is M4's `placeQP`. Two fixes were measured, neither touching the
  checker:
  - G1, precision from the fibre's largest `e` instead of `n` (the transport lemma needs only that): 5–22× per
    fibre, every fibre still passing `checkFibreK`;
  - G2, a Horner `coefF` with cached `lowᵢ(x(t))`: identical coefficients, 11–18× faster.

  On the number-field path (the nodal quartic's degree-10 fibre), `resNF` takes 108 s, mostly `alphaIn`, a gcd over
  a degree-20 field, and `placeP` modulo the degree-20 `μ` did not finish in 20 minutes. Proposed fixes and sizes:
  the note's §4 (G1 80–180 lines, G2 200–400, G3 200–400).

- **Update (2026-12-15, amendment D, `notes/decisions/0065-amendment-D-places.md` §6.4):** the lead chose option (a):
  build G5 → G1 → G2 → G3 as approved, no G2′. Recorded at the lead's request:
  - **Number-field fibres stay slow.** Fibres like the nodal quartic's degree-10 one remain at about 7–11 minutes
    after amendment D (places 2.5–4 min, transport 0.6–3 min, checker 4.4 min), dominated by coefficient size: a
    residue field of degree 20, with expansions of 4,070 bits.
  - **G4 is the route:** a smaller residue generator (`polredbest`-style), to be scoped later, not now.
  - **Planned shape: verify and fall back, like G3.** An unproved lattice reduction proposes a smaller generator; the
    producer checks that it defines the same field (each generator's image a root of the other's minimal polynomial,
    checked by evaluation) and otherwise keeps the current generator.
  - **The reduction:** a naive, unverified, exact-arithmetic LLL written in Lean (dimension about 20 is small), not a
    new dependency; leanprover/hex's `hex-lll` is a possible later swap-in if its toolchain matches ours.
    Source: Pohst & Zassenhaus §3.3, the LLL-reduction algorithm (3.40), p. 201 (definition (3.38) and Lemma (3.39),
    p. 200; Lemma (3.41), p. 202). To work from: Cohen (GTM 138), the integral LLL Algorithm 2.6.7, p. 93 (§2.6.3
    from p. 91; Definition 2.6.1, p. 84). Details are in amendment D's G4 plan.
  - **Size:** well below the 1,000+ lines of a verified reduction; a rough guess before scoping is 300–600 lines.
  - **Measured at the build** (amendment D §10.5, through the library, under the gate lock): the degree-10 fibre
    takes about 4 minutes in all (`fibreC2` 169 s, `checkFibreK` 71 s, true), below the 7–11 minutes projected from
    the stage measurements; the coefficient sizes are unchanged, so G4 is still the route.

- **Update (2026-12-16, amendment E, `notes/decisions/0065-amendment-E-g4.md`):** G4 is designed and filed, not built
  (the lead chose E-(b)): a usable smaller generator needs an order maximal at every prime of the index (a Round 2
  over ℤ), and gives about 2× on the degree-10 fibre (241 s → 118 s, locked).
- **Update (2026-12-16, precision experiment, no code; `~/scratch/adr65E/Prec.lean`, logs `prec-light.log`,
  `prec-locked.log`):** the transport precision `NC = e_max·(deg normFyE + deg denExcept) + 3` (29 on the degree-10
  fibre) is very loose. Every `NC` from 2 to 15 passes `checkFibreK` there (light runs); the transported places have
  `s = ord F_y` 0 and 1 and denominator orders 0. Under the gate lock, `NC = 5` against `NC = 29`: 21.5 s against
  265.3 s in all (places 13.6 s vs 135.1 s, transport 3.5 s vs 59.2 s, `checkFibreK` 4.4 s vs 71.0 s; both true).
  - **A provable bound:** `order_aeval_le` bounds the order by `e·deg P`; the true order is `e` times the root
    multiplicity of α in `P`, at most `v_π(P)` for separable irreducible `π`. On this fibre `v_π(normFyE) = 1`,
    `v_π(denExcept) = 0`, so `NC = 2·1 + 3 = 5`.
  - **Constraint:** C4's `prec_fibreC2` needs `e·deg denExcept` below the expansion length, so a new bound keeps
    `max(…, e_max·deg denExcept + 1)` or C4 is restated; the other readers of `fibreC2`'s places (C3 `Val`, C4b
    `InfVal`, C4's residue modules) are not yet audited.
  - **Rough size:** 150–300 lines plus that audit (estimate, not designed). Suggested as a possible amendment F,
    awaiting the lead.
- **Update (2026-12-16, amendment F scoped, `notes/decisions/0065-amendment-F-precision.md`, awaiting sign-off):**
  the valuation bound measured on every fibre of six curves (§3): every fibre passes `checkFibreK`; number-field
  fibres 12–16× faster (degree 10: 267 s → 22 s; the cuspidal quartic's degree 9: 140 s → 9 s, locked), fibres over
  `x` at singular points little or not at all. Two findings recorded with it:
  - **The `n = 5` curve's degree-18 fibre stops before precision matters:** in two light runs (60 minutes each) the
    producer never finished `emaxOf`'s factorization of `F(α, Y)` over the degree-18 field `ℚ(α)` (`fibreC2F`
    factors once, with the same cost). F would take its `NC` from 45 to 5, but the factorization is the bottleneck.
  - **A sharper bound** without the factor `e` on the `F_y` part (`s ≤ v_π(N(F_y))/f_P`, from the norm–valuation
    formula) would help fibres over singular points (the two-level curve's: 61 → about 23). Not scoped (amendment F §9).
- **Update (2026-12-16): amendment F signed off and built** (F1–F4, C4 option (ii), (α′): fibres over `π = x`, the
  fibre at infinity among them, keep the degree form; amendment F §11). What stays open here: the factorization
  bottleneck on large residue fields (the `n = 5` degree-18 fibre; amendment E, G4, filed), the sharper bound above,
  and M4's `placeQP` cost on linear fibres. The lead: debt 45 "recorded as noted; not now".

## 46. No expression front end combines several radicals into one curve for the milestone runs

- **What:** the algebraic milestones' runs (`integrateM1` … `integrateM4`) take an `AlgInput`, a single curve with
  the integrand's coefficients in `y`. Nothing in the library builds one from an expression. The corpus conversion
  (ADR 0060's scratch converter, `conv.py`) takes only integrands with a single radical. So an integrand that is a
  product or quotient of radicals over different bases is never combined into the single curve their product
  defines, even when that curve is in a milestone's scope.
  - Example: Rubi 1.1.2.4:1471 and 1473, `x^k·√(3x²−1)/√(2−3x²)`, are `x^k·y/(2−3x²)` on
    `y² = (3x²−1)(2−3x²)`, a milestone-3 curve. `integrateM3` answers `integral` on both when given that curve,
    but no corpus run did. ADR 0011's and ADR 0016's expression front ends refused them ("rule 1"; "irrational
    residue at infinity").
- **Count:** of the 3,655 corpus entries with a radical (Rubi's algebraic files), **1,306** have two or more
  distinct x-dependent radicands. The reach triage (`~/scratch/scope-gc-answers/reach/`) finds a single cyclic curve
  for 1,226 of them (1,203 hyperelliptic, 23 superelliptic). 1,151 of those 1,226 have a recorded CertiRisch answer
  through other routes (mostly ADR 0016's); 75 have none (FriCAS: 21 elementary, 47 unevaluated, 7 other).
  Counted 2026-12-14 (`notes/findings/2026-12-fricas-algebraic-crosscheck.md`).
- **Where:** `Risch/AlgC/Spec.lean` (`AlgInput`); `Risch/AlgC/M3/RunK1.lean` (`integrateM3`); ADR 0060
  § "11as. S6a: the compiled timing harness, T10 and its fixes, the draft body's corpus run" (the converter).
- **Why it is debt:** inputs inside a milestone's proved scope get no answer only because of their syntax.
- **Suggested fix:** an expression front end that factors the radicands, finds the field the radicals generate,
  and, when it is a single cyclic (Kummer) extension, emits that curve and the coefficients, with a checked
  identity between the input and the `AlgInput`. Not to be fixed now (the lead, 2026-12-14).
- **Shared front end:** no expression syntax reaches `integrateM1` … `integrateM4`; they take an `AlgInput`
  (a curve and the integrand's coefficients in `y`) only. The planned fix for this gap and for entries 46 and 48
  together is ADR 0065's stage C7: an expression → plane model translation with a checked birational map
  (ADR 0065 §7's staged plan, row C7, and §5, "The front end's theorem") (the lead, 2026-12-14).
- **Found by:** the FriCAS cross-check (`notes/findings/2026-12-fricas-algebraic-crosscheck.md` §4); entry added
  at the lead's request (2026-12-14).

## 47. C2's place producer covers curves over `ℚ` only; C6 needs a number-field version

- **What:** `supportC2` and `supportC2_total` (ADR 0065 C2, `Risch/GC/C2/SupportC2.lean`) are stated and proved for
  curves over `ℚ`. `fibreC2` runs M4's place producer `fibreP` on the θ-model, and `fibreP` (with
  `checkFibre_fibreP_loc`, `fibreP_ys`) is over `ℚ`. The other C2 pieces are general: A-S1–A-S6 for a Dedekind
  extension, the θ search and the transport (`placeTr`, `fibreTr`, `placeTr_check`, `checkFibreK_fibreTr`) over a
  field `K`.
- **Why it is debt:** C6 runs over `ℚ` and over the residues' number fields `Kᵢ` (ADR 0065 §6); there, `supportC2` has
  no counterpart, so C6 has no place producer with totality over `Kᵢ`.
- **Suggested fix:** a number-field version of the place producer through M4's place producer over number fields
  (its `ℚ(α)` fibres, `fibreNFP`, lifted to a base `Kᵢ`), then `fibreC2`/`supportC2` over `Kᵢ` with the same transport.
- **Found by:** the lead, 2026-12-14, at C2's gate ("Record the ℚ-only scope explicitly").
- **Closed (2026-12-17, branch `adr65-c6a34`, with ADR 0065 C6a-3+4):** by base change instead of a native producer
  (D-C6a-1 (b), §26.6; the suggested fix above was replaced). `Risch.GC.C6a.bcSupp` base-changes any checked
  ℚ-support (C2's `supportC2` or C4's `resSuppC`) to a number field `K = NF P`. `suppFacts_bcSupp` gives its
  `SuppFacts` over `K`, and `listed_bcSupp` its coverage. Both hold for any curve, smooth or not, through the algebraic
  `place_complete_C` and `place_distinct_C` (`Risch/GC/C6a/LocalC.lean`). The residue divisor over each `Kᵢ`
  (`resDivCK`, `resDivCK_spec`) is built on it.

## 48. No front end hands a rational power `exp(q·log u)` (`q ∉ ℤ`, `u` depending on `x`) to the algebraic side

- **What:** `u^q` written `exp(q·log u)`, with `q` rational and not an integer and `u` depending on `x`, is a
  radical: `y = u^q` with `y^d = u^p` (`q = p/d`). No expression front end rewrites it as one and routes it to the
  algebraic milestone runs (`integrateM1` … `integrateM4`, which take an `AlgInput`).
  - **The gap, in short:** over `ℚ`, `Expr` (ADR 0008) already writes radicals as `exp(c·log a)` and ADR
    0014's `toXY` routes them (below). So the gap is the parametric side (`FQ k`), where nothing hands them
    over, and, on both sides, not reaching `integrateM1` … `integrateM4`.
  - **Over `FQ k`** (ADR 0044, 0051, 0055: `ExprK`, `runE`, `towerBuilderFQ`) the transcendental builder refuses
    it, correctly: `exp(½·log x)` (`√x`) gets `refused (builder rootOverLog)` (rechecked compiled on `2ef96c94`, 2026-12-14;
    first seen in ADR 0051's debt 27 sample): its chain is not transcendental, since `√x` is algebraic over `ℂ(x, log x)`.
    Nothing hands it over.
  - **Over `ℚ`** a partial handover exists: ADR 0014's `toXY` reads `exp(c·log a)` as a radical node
    (`radNode?`) and routes the problem to G0, G0-F and the general-curve route (`routeExpr2` … `routeExpr6`).
    It takes one radicand only (`radicand`; several radicands give `none`, compare entry 46), with the
    radicand in `ℚ(x)`, `ℚ(e^{q₀x})` or `ℚ(log x)`. It does not reach the milestone runs.
  - Constant radicands (`e^{½·log 2} = √2`: `eS`, `eZ`, `e₄`) are not this entry's. They are ADR 0064's
    radical constants (N1, the relation route).
- **Branch caveat:** the rewrite is exact for principal branches: `exp(½·log u)` is the principal `√u`, and
  `exp(q·log u)` is the principal `u^q`. But identities such as `(x²)^{1/2} = x`, `√a·√b = √(ab)` and
  `(u^p)^{1/d} = u^{p/d}` do not hold everywhere. The rewrite must not apply them: each node becomes a
  radical of its own radicand, exactly as written, and any combination of radicals (entry 46's single curve)
  needs its own checked identity on a stated domain.
- **Count:** in the 3,362 translated exp/log corpus entries, 4 contain such a node, all constructed: `exp(½·log x)`
  (`x`-dependent radicand) and `eZ`, `eS`, `e₄` (constant radicands). Rubi integrands that mix radicals with
  exp/log were not translated into that corpus, so they are not counted here. Counted 2026-12-14.
- **Where:** `Risch/TB/Builder.lean` (`bpass`, the `rescaleS` split; `buildCT`'s refusals);
  `Risch/S2b/IntegrateE.lean` (`integrateE`); `Risch/Route/XY.lean` (`radNode?`, `radicand`, `toXY`);
  `Risch/GCRoute/Defs.lean` (`routeExpr6`); `Risch/AlgC/Spec.lean` (`AlgInput`).
- **Why it is debt:** inputs that are algebraic functions in a milestone's scope, or that mix such a radical with
  exp/log, get a refusal or no route only because of how they are written.
- **Suggested fix:** a front end that recognizes `exp(q·log u)` nodes (`q ∉ ℤ`, `u` depending on `x`), emits the
  radical `y^d = u^p` with the principal branch, and hands the input to the algebraic side when nothing
  transcendental remains (later: to a mixed tower). It is checked node by node, without the branch-unsafe
  identities above. It is related to entry 46 (several radicals in one curve) and to the roadmap's mixed towers. Not
  to be fixed now (the lead, 2026-12-14).
- **Shared front end:** no expression syntax reaches `integrateM1` … `integrateM4`; they take an `AlgInput`
  (a curve and the integrand's coefficients in `y`) only. The planned fix for this gap and for entries 46 and 48
  together is ADR 0065's stage C7: an expression → plane model translation with a checked birational map
  (ADR 0065 §7's staged plan, row C7, and §5, "The front end's theorem") (the lead, 2026-12-14).
- **Found by:** the `x^c` scoping (ADR 0051's 2026-12-14 update); entry added at the lead's request (2026-12-14).

## 49. A Field-only copy of `Risch/GC/K/Series.lean`'s series section for G2's `@[csimp]`

- **What:** `Risch/AlgC/M4/P6/ApproxF.lean` (namespace `Risch.AlgC.M4.P6.AF`, about 310 lines) copies the series
  section of `Risch/GC/K/Series.lean` (`ev`, `Kμ`, `Approx`, `ZApprox`, the approximation lemmas, `zapprox_G`) with
  unchanged proofs, over `[Field K] [DecidableEq K]` alone. It exists for ADR 0065 amendment D's G2,
  `Risch.AlgC.M4.P6.ysP_eq_ysPF` (`PlaceProdP.lean`).
- **Why it is debt:** every declaration in `Series.lean` carries that file's section instance `[PerfectField K]`
  (since C5c-1, replacing `[CharZero K]`), which the series proofs do not use. A `@[csimp]` lemma must hold over every
  field `ysP` accepts, so G2 cannot use them. The lead's instruction for G2 was to use the generalized lemmas after
  C5c-1, falling back to local copies, not edits to GC/K, if C5c-1 did not cover them; it covers perfect fields only.
- **Suggested fix:** the general-curves session (owner of `Risch/GC/K/`) drops `[PerfectField K]` from the series
  section (`omit [PerfectField K] in`, or a section of its own); then delete `ApproxF.lean` and point G2's proofs at
  `Risch.GC.K`'s lemmas (a rename: `AF.ev` → `ev`, etc.).
- **Found by:** ADR 0065 amendment D's G2 build (2026-12-15, `notes/decisions/0065-amendment-D-places.md` §10).
- **Closed (2026-12-16, branch `adr65-approxf`):** the fix landed on `main` as `219de53f` (the series section of
  `Series.lean` is characteristic-free again); `ApproxF.lean` is deleted and `PlaceProdP.lean` imports
  `Risch.GC.K.Series` and names `Risch.GC.K`'s lemmas in place of `AF.`'s (38 references; the copy's text matched
  `Series.lean`'s section, which also has `lget_map_range_ge` and `approx_congr`). No statement changed.

## 50. C4's residue readings at infinity can fail for lack of precision; nothing ties the ∞ fibre's precision to the integrand

- **What:** `readInfC` (GCInt5's `resInfAt`) reads the quotient series' coefficient `K = e·(1 + S)`, where `S` comes
  from the integrand (`infCoords`), and returns `none` unless `K < #ys`. The places it reads are `fibreC2`'s at
  infinity (`resInfC`: `fibreC2 F S C.atInf Bi mci pX`), whose precision is chosen without reference to the integrand.
  Measured (ADR 0065 amendment F §5.3, `~/scratch/adr65F/Inf.lean`): at today's precision, `y² = x` with `x³/x`
  (`S = 2`) and `x⁶·y/x` (`S = 6`) read `none` at infinity, so `resZeroC` is false there although the residues at
  infinity are zero.
- **Where:** `Risch.GC.C4.readInfC`, `Risch.GC.C4.resInfC` (`Risch/GC/C4/Defs.lean`); `Risch.GCInt5.resInfAt`.
- **Why it is debt:** C4's statements at infinity are iff statements (`resZeroC_iff`, `resRatC_iff`) and stay true, but
  there is no existence lemma for a reading at infinity (as `readFin_root` gives at finite places), so `resZeroC` and
  `resRatC` can be false negatives. Nothing outside C4 uses them yet; C5 will.
- **Suggested fix:** `resInfC` produces the fibre at infinity at `NC_∞ = max(fibreC2's NC, e_max·(1 + S) + 1)`, and a
  lemma states that every reading's index is then in range (amendment F's option (β)). The statements at infinity
  that name `fibreC2 F S C.atInf Bi mci pX` change text with it.
- **Found by:** ADR 0065 amendment F's consumer audit (2026-12-16).

## 51. Genus-0 completeness for residue-free integrands (ADR 0065 CG-5) is not proved

- **What:** on an accepted curve of genus 0, an integrand whose Hermite remainder `r` has every residue zero always has
  an algebraic antiderivative (second-kind differentials on genus 0 are exact). Nothing in the library proves it, so
  C4b's `notElementary` exit (sound through C6-6) is not proved never to fire on genus 0.
- **Where:** ADR 0065 §20.4 (CG-5), §28.33. The full genus-0 corollary, C6c-7's S9 `integral_of_genus0` (hypotheses
  `CG5C` and `ResThmC`), is stated in the ADR, deferred, and not in `Risch/`. The library has only the zero-residue case:
  `Risch.GC.C6c7.integral_of_genus0_resZero` (`Risch/GC/C6c7/Genus0.lean`, through `integrateMC`) and
  `Risch.GC.C6c.integral_of_genus0_MC0_resZero` (`Risch/GC/C6c/CompRun.lean`), both under `CG5C` only. (Corrected
  2026-12-20: the earlier text cited D-CG-3 (iii)'s narrowed corollary, superseded by §20.5 and §28.12.)
- **Why it is debt:** the headline claim of §13.3 (never `notElementary` on genus 0) is narrowed until CG-5 is proved.
  The run's answers are sound either way.
- **Suggested fix:** the different and the canonical divisor (holomorphic at the finite places ⇔ `r ∈ span wᵢ*`,
  `deg div(dx) = 2g − 2`, toward Riemann–Roch), the lead's preferred route (§20.4 (i)); the parametrization route
  (§20.4 (ii)) is the alternative. To be decided at C6's design, with its cost.
- **Found by:** ADR 0065 CG design v1's genus audit (2026-12-16); recorded at the lead's sign-off.
- **Status (2026-12-17, ADR 0065 §28.10–§28.12, the lead):** C6-9 (route (i), the different) is **optional, off the
  headline's critical path.** `completeOn_MC` does not need CG-5. An inconsistent C4b system answers `notElementary`,
  which is proved through C4b-S3 (an iff) and C6-6, with no CG-5 involved. Only the strong genus-0 corollary ("always
  `integral` at genus 0") depends on CG-5. It is kept as an **unpinned** lemma with the hypotheses `CG5C` and `ResThmC`,
  and is pinned only when both are discharged (C6-9 and C6-RT; see known debt 2026-12-17-curve-residue-thm). The text
  of D-CG-3 (iii) is corrected in §20.5: its nonzero-residue case needs CG-5 too.
- **Status (2026-12-20, ADR 0065 §28.33, the lead's sign-off of C6c-7):** `completeOn_MC` is built with no extra
  hypothesis. Making the genus-0 corollary unconditional needs three pieces: C6-9 (CG-5, 2,000–4,000 lines), C6-RT
  (known debt 2026-12-17-curve-residue-thm, 2,500–5,000) and the rest of the class C residue calculus (known debt
  2026-12-17-residue-calculus-c, well over 1,000). None is being built now. The corollary changes no answer of the run.


## 52. ADR 0065 C6-7: C5's ℚ chains are duplicated by their `K`-copies

- **What:** C6-7a (`Risch/GC/C6/Red*.lean`, `Prime.lean`, `Search.lean`), C6-7b and C6-7c port C5a, C5b and C5c to a
  number field `K` as copies beside the ℚ files (D-C6b-1 (a), ADR 0065 §23.7). The ℚ files stay as they are, so
  their pins are visibly unchanged. C5a's chain is about 1,210 lines; C5b's and C5c's will add about 4,800 and 7,000.
- **Why it is debt:** two copies of the same proofs, kept in step by hand.
- **Suggested fix:** once C6 is complete, redefine the ℚ versions as special cases of the `K` versions (the ℚ
  definitions as wrappers, the ℚ lemmas as instances, e.g. at C6-7a's `RedData.ofQ`), with the existing pins checked
  by `rfl`.
- **Found by:** the lead, at the C6b design's sign-off (2026-12-16).

## 2026-12-17-lake-caps-variable-spelling. Scripts spell names indirectly to pass two scanners (test_lean_caps.py, test_docs_only.sh's tripwire)

- **What:** `scripts/test_lean_caps.py`'s shell scan (`shell_problems`) flags any line with a literal
  `lake build|env|exe` that has no cap wrapper. Two scripts pass it by spelling the tool through a
  variable instead of being exempted: `scripts/test_gate_merge.sh` (`tool=lake`, the m3timeguard
  stub's comment) and `scripts/heavy_run.sh` / `scripts/test_heavy_run.sh` (`t=lake`, `L=lake`: the
  `--light` refusal message and its test command lines; 2026-12-17).
  A second instance, the same pattern for another scanner: `scripts/build_run.sh` matches the gate scripts it
  refuses without their `.sh` suffix (`case ${n%.sh} in run_negctl|ci_local|daily_full`), because
  `scripts/test_docs_only.sh`'s tripwire follows script file names in code (`refs`, `SCRIPT`), and a literal
  `ci_local.sh` there (reached through `heavy_run.sh`'s message naming `build_run.sh`) made it read the gate
  scripts as CI-reachable (100+ false documentation mentions; 2026-12-17, branch t1-warm).
- **Where:** `scripts/test_lean_caps.py` (`shell_problems`, `SHELL_EXEMPT`); `scripts/test_docs_only.sh` (the
  tripwire's `refs`); the four scripts above.
- **Why it is debt:** the same trick could hide a real uncapped call, or a real reference to a script
  that reads documentation, from the scanner; an exception should be visible and reviewable.
- **Suggested fix:** one explicit exemption marker both scanners recognize, an inline marker on the line
  or an allowlist entry naming file and line, with its reason; each scanner reports the exemptions it
  honours, and a test per scanner shows a marked line is exempt and an unmarked one is not. Then spell
  `lake` and the script names literally again.
- **Found by:** the lead, reviewing the light-job guard (gate-buildslice, 2026-12-17). Not blocking.
## 53. ∫ log(x)/xⁿ grows about fourfold per unit of n over ℚ (P11b's limited integration)

- **What:** on main at `29f6f106`, the CLI's time on `log(x)/x^n` grows about fourfold with each step of n. Measured
  under the gate lock: n = 2, 4, 6, 7, 8 take 0.1, 0.2, 3.6, 15.4 and 65.5 s, and n = 9 times out (120 s). Its answer
  is short: −log(x)/((n−1)xⁿ⁻¹) − 1/((n−1)²xⁿ⁻¹). Positive powers are instant (`x^9*log(x)`: 0.1 s). Related shapes
  behave the same way: `log(x^2+1)/x^7` takes 22.9 s and `/x^9` times out; `(x^2+1)^3*log(x)/x^8` takes 105.8 s;
  `log(x^2+1)^2/x^8` takes 107 s (`notElementary`).
- **Where:** all 25 gdb samples of `log(x)/x^8` are in `Risch.Run.paramAns` → `Risch.Run.limitedIntegrateX` (P11b's
  limited integration, through `Risch.Run.stepsWit`). 20 of the 25 are in `Risch.Run.liouRunX` /
  `Risch.Rde.constFieldAns` / `Risch.Run.ansCheckX`, and the leaves are mostly `CompPoly` array arithmetic over `Rat`.
  The cause is not yet known.
- **Why it is debt:** these are plausible first tries (an exercise-sized power of x in a denominator), and the user
  sees a timeout where the answer takes two lines. The answers stay sound; only the time is at stake.
- **Suggested fix:** profile the Liouville step's candidate loop on `log(x)/x^n` for n = 6 to 9, to find which count
  grows with n. Then decide between a P14-style fast producer with a checked answer and a change to the untrusted
  search. Not yet scoped.
- **Found by:** the FQ assessment for the lead (2026-12-17; ADR 0051, "B″ and G1 parked").
- **Closed (2026-12-19, branch `debt53-csimp`; the lead approved the fix, 2026-12-19):** the cause was the coefficient
  functions of `Risch.Run.stepsWit` (and its bounded copy `Risch.P11b.stepsWitB`): each level passed `Fin m → Poly K`
  closures built from the previous level's, and compiled code re-evaluated the whole chain at every call, about four
  times per level. `stepsWitM` and `stepsWitBM` bind each level's values to an array (`Array.ofFn`, read back through
  `Risch.Run.arrFn`, `Risch/Run/Memo.lean`), and two proved `@[csimp]` lemmas (`stepsWit_eq_stepsWitM`,
  `stepsWitB_eq_stepsWitBM`) make compiled code run them. No definition, statement or proof changed, and no
  `@[implemented_by]` is used. A first version that stored the array inside a helper `memoFn f := let a := Array.ofFn f;
  fun i => a[i]` did not work: the compiler merged `fun i` into the helper's parameters, so the array was rebuilt at
  every lookup (seen in the generated C; n = 10 still timed out). The array is now bound in the loop itself.
  Measured under the gate lock (`~/scratch/debt53/time.py`, the CLI with `--time-limit 150`; base: `main` at
  `303001bc`): `log(x)/x^n` for n = 2..10 took 0.23, 0.13, 0.25, 0.81, 3.37, 14.82, 63.08 s and over 150 s (n = 9,
  10) before, and 0.10–0.16 s after. `log(x^2+1)/x^7`: 22.03 → 0.15 s; `log(x^2+1)/x^9`: over 150 → 0.19 s;
  `(x^2+1)^3*log(x)/x^8`: 102.39 → 0.15 s; `log(x^2+1)^2/x^8` (`notElementary`): 102.63 → 0.17 s; `x^9*log(x)`:
  0.13 s both. Answers are identical apart from the version field on the 11 inputs where the base finishes.
  `Test/Debt53.lean` guards n = 10 (`integral`, about 2 s). Control: with both `@[csimp]` attributes removed
  and `Risch.Build.Integrate` rebuilt, the same file was still running at 330 s (stopped by `timeout`, exit 124).
  Corpus (correctness, `--no-lock`): `run_expr_corpus.py` gives 296 of 297 answers unchanged, and `S-issue23948`
  moves from a timeout to `integral` (its SymPy check passes); `run_paramcorpus.py --run` (over `FQ k`) gives 453
  of 484 unchanged, and 31 earlier timeouts now answer (11 `integral`, 20 `notElementary`; no answer against Rubi's,
  no `integral`/`notElementary` flip). The committed corpus records were refreshed on `main` after the merge, as a
  separate change (branch `corpus-refresh-d53`; the rule-14 records are in ADR 0008, "Rule 14", and ADR 0047,
  "Corpus record refresh after known debt 53").

## 2026-12-17-ratroots-divisor-search. The CLI's conditions line finds rational zeros by divisor search (`O(√N₀)`): a 27-digit constant term never finishes

- **What:** for `1/(x³ − 998244423x² − 999999874122894849x + 998244297098315791774240327)` (corpus `H-big2`; the roots
  are 1000000007, 998244353 and −999999937) the verified run answers at once, and the CLI then runs for hours (one
  run was stopped after 87 minutes). The time grows like the square root of the denominator's constant term: with the
  denominator expanded, roots near 10⁴ and 10⁵ take 0.7 s, near 10⁶ 2.4 s, near 10⁷ over 120 s. Written as a product
  of factors, the same inputs take 0.7–0.9 s.
- **Where:** gdb on the running CLI: `Risch.Tool.run` → `Risch.Tool.integralOutcome` → `Risch.Tool.whereOf` →
  `Risch.Tool.Where.addZeros` → `Risch.Tool.realZeros` → `Risch.Tool.ratRoots` → `Risch.Poly.rationalRoots` →
  `Risch.Poly.candidatesOf` → `Risch.Poly.divisorsAux` (trial division up to `√N₀`, `lean_nat_big_mod`). The
  conditions line ("Holds except at …") lists the denominator's real zeros, and `Tool/Conditions.lean`'s `ratRoots`
  calls the slow complete search directly, never the fast one. `Tool/QuarticSplit.lean` calls `ratRoots` too.
  Not the same as debt 53 (P11b's limited integration, inside the verified run): this is untrusted tool code, after
  the run, and the cause is known.
- **Why it is debt:** the tool hangs a user on a short rational input whose answer (three logs) is already computed.
  The library has had a proved-complete fast finder since v1.1 (`Risch.Poly.fastRationalRoots`: roots mod a prime
  `p` not dividing an integer Bézout witness, Newton lifting past `2·|G(0)|` of the monic transform, symmetric residue,
  each candidate checked by exact evaluation; `mem_fastRationalRoots`, `mem_fastRationalRoots_of_eval_eq_zero`).
  The slow search also remains inside the library: `integrateRational` (`Risch/Rational/Integrate.lean`, "Known
  limit"), `Risch/S2b/OpsCore.lean`, `Risch/Exp/PolyStages.lean`, `Risch/Exp/OracleCore.lean`,
  `Risch/Exp/ElemForm0.lean`, `Risch/Jac/Defs.lean`, and `fastRationalRoots`' own fallback when `bezoutZ` fails. Since
  the fast finder is complete, the slow search after it never finds a new root: it can only cost time.
- **Suggested fix:** (1) the tool: `ratRoots` calls `fastRationalRoots` (no new proof; ADR 0070, in UR). (2) the
  library: drop the slow search after the fast one, citing `mem_fastRationalRoots_of_eval_eq_zero` where proofs cite
  `mem_rationalRoots_of_eval_eq_zero`; the slow search stays only as `fastRationalRoots`' fallback, which is
  unreachable on a squarefree input. Some stated lemmas name `Poly.rationalRoots` in their text
  (`Risch/Rational/IntegrateSound.lean`, `Risch/Exp/Spec/OracleC.lean`, `Risch/Exp/Spec/WeakNormTotal.lean`), so (2)
  comes for sign-off as its own small stage. (3) the general time limit (ADR 0070 §27, UR) as a backstop.
- **Found by:** ADR 0070's holds audit (the audit run stalled on `H-big2`; 2026-12-17).

## 2026-12-17-rootsumok-gexc13. A degree-8 rational integrand with a degree-6 irreducible factor runs past the CLI corpus limit in the root-sum check

- **What:** corpus `G-Exc13`, `(6x⁷ + 7x⁶ − 38x⁵ − 53x⁴ + 40x³ + 96x² − 38x − 39)/(x⁸ − 10x⁶ − 8x⁵ + 23x⁴ + 42x³ +
  11x² − 10x − 5)`, whose denominator is `(x² − 5)(x⁶ − 5x⁴ − 8x³ − 2x² + 2x + 1)`, times out in the CLI corpus run
  (all three output formats) and is unanswered after 60 s in the holds audit.
- **Where:** gdb at 10 s: `Risch.spanQ` → `Risch.flatQ` → `Risch.P11b.coeffRows` → `Risch.Tower.w` →
  `Risch.RatFn.normalizeRFast` → `RatFn.mulH` → `CPolynomial.divRFast`. At 40 s: `Risch.rootSumOk` →
  `Risch.Run.rootOkG` → `Risch.TowerK.D` → `Risch.Frac.derivation` → `RatFn.normalizeRFast` → `gcdUWithFuel`
  (`Rat` gcds). Inside the verified run, in the root-sum check over the tower for the degree-6 factor's roots, not in
  root finding (2026-12-17-ratroots-divisor-search) and not in limited integration (debt 53).
- **Why it is debt:** a textbook-sized rational integrand (the Lazard–Rioboo–Trager case with an irreducible sextic
  resultant factor) gets no answer.
- **Suggested fix:** not yet known. First measure where the time goes (coefficient growth in `Rat` gcds over the
  tower, against the size of the root sum), then decide between a smaller tower for the check and a checked fast
  producer.
- **Found by:** ADR 0070's CLI corpus check (U4c) and holds audit (2026-12-17).

## 2026-12-17-integratec-bexc22. A degree-10 rational integrand with a factor x² − 2 takes 51.7 s in the constant-field closure's root-sum check

- **What:** corpus `B-Exc2.2`, `(8x⁹ + x⁸ − 12x⁷ − 4x⁶ − 26x⁵ − 6x⁴ + 30x³ + 23x² − 2x − 7)/(x¹⁰ − 2x⁸ − 2x⁷ − 4x⁶ + 7x⁴ +
  10x³ + 3x² − 4x − 2)`, denominator `(x² − 2)(x⁸ − 2x⁵ − 4x⁴ − 4x³ − x² + 2x + 1)`, answers `integral` in 51.7 s
  (alone, no time limit). Under UR's first default limit (10 s) it was not answered; the lead raised the default to
  60 s (ADR 0070 §27.7), so it keeps its answer, with a few seconds' margin only.
- **Where:** gdb at 8 s: `Risch.Tool.closure` → `Risch.Const.integrateC` → `Risch.Build.walk` → `visitOne` →
  `RatFn.normalizeRFast` (`gcdUWithFuel`). At 30 s: `Risch.Const.buildC` → `decideC` → `Risch.Build.decide` →
  `Risch.spanQ` → `Risch.P11b.coeffRows` (`flatQ`, `baseParamX`) → `Risch.Tower.w` → `RatFn.mulH` →
  `normalizeRFast` (`gcdUWithFuel`). Inside the verified run over the constant field with `√2`; the same hot spot as
  `2026-12-17-rootsumok-gexc13` (`spanQ` → `coeffRows` → `Tower.w` → `normalizeRFast`).
- **Why it is debt:** close to the default limit; a slower machine or a busier host turns it into "Not answered
  (time limit)".
- **Suggested fix:** measure it together with `2026-12-17-rootsumok-gexc13`: coefficient growth in the `Rat` gcds of
  `normalizeRFast` over the tower, against the sizes of the spans `spanQ` builds.
- **Found by:** ADR 0070 UR's CLI corpus check under the 10 s limit (2026-12-17).

## 2026-12-17-sturm-hdeg29. The conditions line's positivity test spends most of H-deg29's 11.9 s on Sturm sequences

- **What:** corpus `H-deg29` (degree 14 over degree 15, denominator `35(3x³ − 6x + 11)(2x⁴ + 2x² − 5)(3x⁴ − x + 7)²`)
  answers `integral` in 11.9 s (alone, no time limit).
- **Where:** gdb at 4 s and at 9 s, both after the verified run, in the tool: `Risch.Tool.integralOutcome` →
  `Risch.Tool.whereOf` → `Where.nonzeroOf` → `alwaysPos` → `structPos` → `nonneg` → `ratAlwaysPos` →
  `RealRoots.countReal` → `RealRoots.sturmA` (`Risch.Poly.sqfPart`, `gcdMonic`) and `RealRoots.evalQ`. Exact
  Sturm sequences over `ℚ` on the answer's large polynomials: coefficient growth, untrusted tool code.
- **Why it is debt:** most of the time goes to deciding the conditions line's wording, not to the answer.
- **Suggested fix:** Sturm sequences on primitive integer parts (or subresultants) instead of the rational remainder
  sequence; reuse the squarefree part across the condition checks of one answer; count real roots once per factor.
  Untrusted tool code, no proof change. **Planned (the lead, 2026-12-18):** switch the conditions line to ADR 0071 F3's
  verified Sturm sequences (`sturmSeqC`, proved equal to Mathlib's) and real root isolation (`isolate`/`isolateIcc`), in
  a stage after U6, measuring H-deg29 before and after (ADR 0070 §27.9).
- **Found by:** ADR 0070 UR's CLI corpus check under the 10 s limit (2026-12-17).

## 54. Sq-E′/Sq-RE (and Hyp's A6e-E′/RE) assume the radicands nonzero on `J`, which `e`'s real conditions already imply

- **What:** a radical node `exp(c·log a)` has the condition `logArg a`, whose real reading is `0 < realValAt t a`. So
  `e`'s real conditions on `J` force every radicand positive there. The headlines still take the hypothesis `hP`
  (every `lvlFn Pᵢ` analytic and nonzero on `J`) separately.
- **Where:** ADR 0069 §29.6 correction 2: `sq_e_along`, `sq_e_formB`, `sq_e_formRe` (`Risch/Analytic/SqAlong.lean`), and
  Hyp's six A6e-E′/RE headlines (`Risch/Analytic/HypAlong.lean`). Also G0K's `g0k_e_along`, `g0k_e_real_pos` and
  `g0k_e_formRe_neg` (`Risch/Analytic/G0KAlong.lean`, ADR 0069 §31.12).
- **Why it is debt:** a redundant hypothesis the caller must discharge by hand. The statements are true either way.
- **Suggested fix:** a lemma linking `toLvl0` of a radicand to `realValAt` (`lvlFn (toLvl0 a) t = realValAt t a` where
  defined), then derive `hP` from `hcond` and drop it from the headlines.
- **Companion (repeated roots; ADR 0069 §31.6):** the same hypothesis is also conservative where a radicand has a
  repeated root. For `√((x−1)²(x+1))` the branch `(x−1)√(x+1)` is analytic at `x = 1`, yet `hP` (the radicand nonzero)
  excludes that point, so G0K's (and the other routes') interval statements split `(−1, ∞)` at `1`. The fix there is
  different: state the branch hypothesis (an analytic `Y` with `Yⁿ = a`) instead of `hP`, where `branch_exists` is
  not needed.
- **Found by:** the sq design (ADR 0069 §29.6); recorded at the lead's sign-off (2026-12-17). The companion: the g0k
  design (§31.6), filed under this number at the lead's request (§31.10). Numbered 54 at the merge: 53 was taken on
  `main` by `gate-scope` (68a363e7) first.
## 55. ADR 0065 C6-7c: D-C67c-1's adversarial test shows non-membership on the generators `(f, 0)` only

- **What:** `Test/Adr65C67c.lean` makes the difference between C6-7c-D4's `S[x]`-lattice reduction and C5c's copied
  `ℤ[x]`-lattice reduction visible over `ℚ(√2)`, on `Cc: y² = x² + 2`, at a place `P` over `(√2, 2)`:
  - `x − ξ ∈ redIdealK` at `P`, the place reading;
  - every generator `(f, 0)` of the `ℤ[x]` reading reduces to a multiple of the norm `(x − ξ)(x + ξ)`, which vanishes
    at `−ξ`, where `x − ξ` does not.

  This holds for every accepted basis `B`. It does not show that `x − ξ` lies outside the `ℤ[x]`-lattice's **full**
  ideal.
- **Why it is debt:** the full non-membership is what demonstrates the bug D-C67c-1 avoids. For an arbitrary `B` it
  may even be false: with irrational basis entries the `ℤ[x]`-lattice is not Galois-stable. So it needs a fixed
  rational basis.
- **Suggested fix:** option (a) of the lead's 2026-12-17 decision. About 400–700 lines:
  - fix `B₀ = {1, y}`;
  - compute `redCurveK R Cc = (y² = x² + 2 over 𝔽̄_p)` and `redBasisK R B₀ = {1, ȳ}`;
  - build a place of the reduced curve at `(−ξ, 2)` in characteristic `p`: an evaluation map on
    `𝔽̄_p[X][Y]/(Y² − X² − 2)`, passed to the subring generated by `x` and `ȳ`, then lying-over to the integral
    closure. The library has places at points only in characteristic 0 (`exists_placeAt`);
  - every element of the ideal then vanishes at that place, and `x − ξ` does not (`−2ξ ≠ 0` for `p ≠ 2`).

  Low priority.
- **Found by:** the lead, reviewing checkpoint c-3 (2026-12-17; ADR 0065 §24.10).

## 2026-12-17-interval-taylor-exact-sums. `Risch.Interval.taylor` sums the Taylor series exactly in ℚ and rounds only afterwards

- **What:** `Risch.Interval.taylor z n` computes `Σ_{m<n} zᵐ/m!` exactly in ℚ; `expPt` rounds the result to
  `prec + 8` bits only afterwards (`dDown (s - r) (prec + 8)`). With `z` a dyadic of about `prec` bits and
  `n = prec/2 + 8` terms, the exact partial sums reach about 14,900 bits at `prec = 160` (a Python reconstruction:
  638 bits at 24, 2,914 at 64, 14,861 at 160), where about 170 bits suffice; every addition normalizes with a gcd of
  numbers that size.
- **Where:** `Risch/Interval/Basic.lean`: `Risch.Interval.taylor`, used by `Risch.Interval.expPt` (and through it
  `logLoPt`, `logHiPt`, `logI`, `evalIAt`, `checkRealAt`, `Risch.Const.integrateC`). Signed-off definitions of ADR 0026
  (I3: `taylor`, `halvings`, `expPt`, `expI`); soundness facts `taylor_fst_cast`, `taylor_snd_cast`, `expPt_spec`,
  `expI_mem`, `logI_mem`.
- **Why it is debt:** wasted work that dominates one input: textbook entry T-l05 `1/(x*log(x))` (`prec = 160`, about
  2 × 164 Taylor sums of 88 terms) takes 0.72 s natively (GMP) and 116 s in the browser build without GMP (Node; 103 s
  in Chrome), 161× (the web spike, `~/scratch/adr70/uw-spike/REPORT.md` §2.4, §3).
- **Suggested fix:** outward rounding to dyadics during the summation (term by term `tₘ = tₘ₋₁·z/m` or Horner's form,
  rounded down for the lower sum and up for the upper sum at about `prec + 16` bits; or keep the exact form and add a
  rounding-error bound to the remainder), with the enclosure proof replacing `taylor_fst_cast`/`taylor_snd_cast`'s role
  in `expPt_spec`. It changes a signed-off definition: an ADR (or an ADR 0026 amendment) with the rule 9c and
  degenerate-row checklist, for the lead's sign-off before building. Expected: intermediates ~85× smaller, no gcds.
- **Found by:** the web spike (ADR 0070's browser build, 2026-12-17); the lead asked for the design (2026-12-17),
  scheduled after debt 53.
- **Closed (2026-12-19, branch `taylor-csimp`; the lead chose option E, 2026-12-19):** no definition changed.
  `Risch.Interval.expPtE` computes `expPt`'s Taylor pair as one unnormalized integer fraction (`tLoop`) and rounds each
  bound with one integer floor division (`dDownZ`, `dUpZ`), so no gcd is computed per term; `@[csimp]
  expPt_eq_expPtE` proves `expPt = expPtE`, so compiled code runs it while `taylor`, `expPt` and every statement stay as
  signed off (ADR 0026 I3), and answers cannot change. It sits right after `expPt` in `Risch/Interval/Basic.lean`, so
  `expI`, `logLoPt` and `logHiPt` compile against it (checked in the generated C). Guard `Test/ExpPtE.lean`: the
  compiled `expPt` equals the signed-off body (`expPtRef`, through `taylor`) on 15 points × 6 precisions, and a wrong
  fast path (upper bound rounded down) is caught. Measured under the gate lock: T-l05 natively 0.61 s → 0.12 s (CLI,
  3 runs each); in the browser build (headless Chrome, the site's own worker, 2 runs each) 97.4 s → 0.26 s. The 108
  parity inputs give byte-identical native answers (JSON, text, details) before and after, and T-l05's browser answer
  equals the native one. The integers are still large (~15,000 bits at `prec = 160`); option R (outward rounding, an
  ADR 0026 amendment) was not needed.
## 2026-12-17-b2gen-dup. ADR 0065 C6a-3's `_gen` lemmas duplicate P8's `b2` proofs (about 420 lines)

- **What:** `Risch/GC/C6a/B2Gen.lean`'s `b2_local_gen`, `b2_local_w_gen`, `b2_fibre_ok_gen` and `sepFK_fibre_ok_gen`
  are copies of class P's `b2_local_P`, `b2_local_w_P`, `b2_fibre_ok_P` (`Risch/AlgC/M4/P8/B2P.lean`) and
  `sepFK_fibre_ok_P` (`Risch/AlgC/M4/P8/SepP.lean`). In the copies, the smoothness hypotheses are removed, and the calls
  to `place_complete_P` / `place_distinct_P` are replaced by hypotheses `CompleteBC` / `DistinctBC`
  (`Risch/GC/C6a/BCDefs.lean`). The rest of each proof is the same.
- **Where:** the declarations above.
- **Why it is debt:** two copies of the same argument. A fix to one does not reach the other.
- **Suggested fix:** re-derive P8's four lemmas from the `_gen` ones. Discharge `CompleteBC`/`DistinctBC` either by
  P8's smooth `place_complete_P`/`place_distinct_P` (wrapped into the two Props) or, more simply, by C6a-3's algebraic
  `place_complete_C`/`place_distinct_C` (`Risch/GC/C6a/LocalC.lean`), which hold for any curve. Then delete the copies
  in `B2P.lean` and `SepP.lean`. This touches class P's proofs, not its statements, and needs class P's gate.
- **Found by:** ADR 0065 §27.3, D-C6a34-1 (signed off 2026-12-17: generic copies now, the duplication recorded).
## 2026-12-17-curve-residue-thm. The residue theorem for general accepted curves is not proved (ADR 0065 C6-RT, optional)

- **What:** `Σ_w Tr_{κ(w)/ℚ} res_w(r·dx) = 0` over all places of an accepted class C curve. This is the hypothesis
  `ResThmC` (`Risch/GC/C6c/Defs.lean`), stated in C4's residue readings over the run's residue support. Nothing in the
  library proves it for general curves; only the Kummer cases (M1/M2/M3) are proved, where the sums vanish fibre by
  fibre.
- **Where:** `Risch.GC.C6c.ResThmC`. It is a hypothesis of `Risch.GC.C6c.degWK_resDiv_eq_zero` (C6c-1+2's S9,
  R-C6c-2) and of C6c-7's deferred full genus-0 corollary S9 `integral_of_genus0` (ADR 0065 §28.33; stated in the ADR,
  not in `Risch/`). (Corrected 2026-12-20: the earlier text cited `integral_of_genus0_MC0`, which does not exist; the
  library's zero-residue corollaries `integral_of_genus0_MC0_resZero` and `Risch.GC.C6c7.integral_of_genus0_resZero` do
  not take `ResThmC`.) See also known debt 51 and 2026-12-17-residue-calculus-c, the other two pieces the corollary
  needs.
- **Why it is debt:** without it the library cannot prove that the residue divisor's degree gate never fails, so the
  strong genus-0 corollary ("always `integral` at genus 0") stays a hypothesised, unpinned lemma. `completeOn_MC` does
  not need it: a failed gate answers `notElementary`, proved through `deg_divOf` (a principal divisor has degree 0) and
  C6c-6's structure argument.
- **Suggested fix:** stage C6-RT. Trace each place's residue down to `ℙ¹`: at a finite fibre,
  `Σ_P e_P·Tr A(P) = tr M_A(α)` from `O/(x − α) ≅ ∏ O/P^{e_P}`; at infinity, full trace/residue compatibility. Then
  apply the residue theorem on `ℙ¹` (`residue_sum_abstract`, `Risch/JacK/ResidueAll.lean`). Estimated 2,500–5,000 lines
  (S9 builder, §28.10). Optional (D-C6c12-6 as revised, §28.12).
- **Found by:** ADR 0065 C6c-1+2's S9 build (2026-12-17); recorded at the lead's decision.

## 2026-12-17-remblocks-dup. ADR 0065 C6c-1+2's block-remainder lemmas duplicate class P's (about 450 lines)

- **What:** `Risch/GC/C6c/SoundRem.lean` (`gVal_remBlocksPC` and its supporting lemmas) is a script-made copy of class
  P's `RemValP`/`RemBlocksValP` (P8), `eVal_bReduce_P`/`gVal_remIn_P`/`eVal_bsub_P` (P7) and `eVal_gP` (P4). In the copy,
  `ClassP` is replaced by class C's `CHyp` and GI's realization by `toGC`. Class P's proofs use `ClassP` only through
  the curve's shape and `toGP`.
- **Where:** `Risch.GC.C6c.gVal_remBlocksPC` (and the copied lemmas in `SoundRem.lean`);
  `Risch/AlgC/M4/P8/RemBlocksValP.lean`, `Risch/AlgC/M4/P7/`, `Risch/AlgC/M4/P4/`.
- **Why it is debt:** two copies of the same argument. A fix to one does not reach the other.
- **Suggested fix:** state the P8/P7/P4 lemmas over a hypothesis like `CHyp` (shape plus irreducibility in every
  characteristic-0 field), and derive the class P versions as corollaries from `ClassP`. This touches class P's proofs,
  not its statements, and needs class P's gate.
- **Found by:** ADR 0065 C6c-1+2's S10 build (2026-12-17).

## 2026-12-17-residue-calculus-c. Class C has no residue calculus in C4's readings (the genus-0 corollary's remaining cases)

- **What:** for class C there is no proof that C4's readings are value-level residues of `r·dx` (at the finite places
  and at `∞`), that the residue of `c·du/u` is `c·ord(u)`, or that residues are invariant under Hermite reduction. So
  the run cannot be shown to leave a zero-residue remainder after subtracting its log blocks.
- **Where:** ADR 0065 §28.16. S12 `integral_of_genus0_MC0`'s ℚ and `Kᵢ` branches. Only its zero-residue case
  `integral_of_genus0_MC0_resZero` (`Risch/GC/C6c/CompRun.lean`) is proved. Class P proves its analogue in realization
  terms (`logBlocks_resP`), which does not carry over.
- **Why it is debt:** the strong genus-0 corollary ("always `integral` at genus 0") stays unproved beyond the
  zero-residue case. `completeOn_MC` does not need it (§28.12): the run's answers are proved correct either way.
- **Suggested fix:** a residue calculus for class C. Readings equal residues, by C4's `res_fin_alg`/`res_inf_alg` with
  the expansions; then `res(c·du/u) = c·ord(u)`, and Hermite invariance. It also serves C6-RT (known debt
  2026-12-17-curve-residue-thm). It belongs to the optional genus-0 corollary track with C6-9 and C6-RT. Estimated well
  over 1,000 lines (S12 builder).
- **Found by:** ADR 0065 C6c-1+2's S12 build (2026-12-17); recorded at the lead's decision.
- **Narrowed (2026-12-18, ADR 0065 §28.17 F1 and §28.19, the lead):** the part `completeOn_MC` needs moved onto the
  critical path and is built in C6c-6. That part is: the readings as value-level residues at a `DPlace` (S1
  `resDivC_res`, S2 `resDivCK_res`), the residue of a log block `c·du/u` as `c·ord(u)` (`DPlace.res_logDeriv`), and the
  tails being residue-free (S11 `ratTail_residueFree`, S12 `rbTail_residueFree`). **What remains debt** is only what
  the strong genus-0 corollary needs beyond that: S12-of-C6c-1+2's other cases (`integral_of_genus0_MC0`), that is, the
  run's remainder being zero-residue **in C4's readings** (`resZeroC` of the re-run Hermite remainder), so that `CG5C`
  applies. That needs residue invariance under Hermite reduction and the readings' link in the other direction.


## 2026-12-17-cert-normal-form. `checkAccept` does not bound certificate lengths, so completeness theorems need side conditions (low priority)

- **What:** `checkMax`/`checkMaxAt`, and so `checkAccept`, read `MaxCert` lists (e.g. `mc.one`) only through `lget … j`
  for `j < n`. Certificates with trailing entries pass, and checkers that compare lengths (G4a's `checkPrinRest`, via
  `leqN`) then reject honest queries.
- **Where:** `Risch.GC.AC.checkAccept`, `Risch.GC.K.checkMax`. Completeness theorems carry `hone : mc.one.length ≤ C.n`:
  G4a's `checkPrin_complete` (`Risch/GC/K/PrinComplete.lean`) and ADR 0065 C6c-2's `prinOfC_complete` (§28.13), with the
  run's `absIrrDecide_one_length` discharging it.
- **Why it is debt:** every completeness statement over certificates needs such side conditions, and each needs a
  lemma that the producer meets them. Soundness is unaffected.
- **Suggested fix:** after the headline, either normalize certificates (truncate to the checked length) at the producer
  and the checker, or add a length check to `checkAccept` (a signed checker change, with its pins).
- **Found by:** ADR 0065 C6c-2's S6 build (the padded-certificate counterexample, §28.13; a permanent test in C6c-1+2's
  test file); recorded at the lead's decision, 2026-12-17.


## 2026-12-18-raddisplay-budget. U6's textbook display has a size budget: large routed answers are proved but not printed

- **What:** the routed-answer display (`Tool/RadDisplay.lean`, rules RD1–RD6) did not finish within the tool's 300 s
  limit on `(3*x^2 + 2)*sqrt(x^4 + 5*x^2 + 3)/x^7` (HypK over `ℚ(√3)`: one log term whose `a + b·y` has degrees 26 and
  24; the route itself answers in about 3 s interpreted, and the pieces are built in milliseconds). Profiling within the
  time box did not localize the hang (the step's output never appeared before the kill); the candidates are the
  printing of the large `√3`-log arguments (`eExpr`, `alwaysPos`), RD2's normalization and the numerical checks.
  A first hang of the same kind, on `(1 - x)/((x + 2)*sqrt(x^3 - 1))`, was RD3's arctangent search (repeated double
  angles), now bounded (`bestTrig`, `wdeg`); that input prints in 2 s.
- **Where:** `Risch.Tool.RadDisplay.withinBudget`, `piecesDeg`, `budget` (20); `Tool/Run.lean`'s `radicalOutcome`.
- **Why it is debt:** above the budget the display step is skipped, so the tool says "This integral has an elementary
  antiderivative (proved in Lean), but this version cannot print it yet" (`Explain.routedNotShown`) for an answer it
  has; and the budget is a degree, not a time.
- **Suggested fix:** profile the display on the input above (compiled, with per-step timing), make the slow step
  polynomial in the degree, then raise or drop the budget; or print the plain substitution (`Routed.render`) for
  over-budget answers (its own cost is unmeasured on these).
- **Found by:** ADR 0070 U6's regression run (§14.12), 2026-12-18; budget and record at the lead's decision.

## 2026-12-19-chebyshev-pell. Perturbed Chebyshev radicands time out in the tool: the `hypB` producer's Pell search grows without bound

- **What:** `x/√(x⁴ + 10x² − 96x + c)` and its one-constant neighbours time out in `certirisch` (120–240 s limits tried;
  the web page stops at 60 s) whenever the integral is not elementary: c = −70, −72, −73, +71; 9x², 11x², −10x²;
  −95x, −97x (2026-12-19, native binary of `f41956996f19`). Chebyshev's own c = −71 answers in 0.3 s.
- **Where:** `Tool/Prod/HypB.lean`, `pell` (called by `certifyPell`, then `hypB`): the polynomial continued fraction
  of √P over ℚ((1/x)), at most 300 steps. `perf` on the −72 case: about 95 % of the time in GMP bignum arithmetic.
  Timed by step budget (interpreted `#eval`, `~/scratch/chebprof/Pell.lean`): c = −71 finds the unit (degree 8) in
  1 ms; c = −72 takes 2 ms for 10 steps, 39 ms for 20, 208 ms for 30, 1,226 ms for 40, 5,179 ms for 50, about ×5 per
  10 steps, so 300 steps never finish. Not the prime search, order search, Hermite or principal test: the route
  never gets past this producer.
- **Why it is debt:** these are the inputs readers try next to Chebyshev's, and the library decides them.
  `integrateM3` (milestone 3; `y² = quartic` is class K1), run on the same curves through the C7a measurement's
  harness (`~/scratch/c7a/harness2`), answers all of them: c = −71 `integral` 165 ms; −72 `notElementary` 416 ms,
  −70 1,747 ms, −73 59 ms, 11x² 415 ms, −95x 79 ms; `(x + 1)/√(…)` 173 ms; `1/√(…)` 30 ms. The tool cannot reach
  it: no typed input reaches the milestone runs (ADR 0065 C7; known debts 46, 48).
- **Suggested fix:** (a) the real one, ADR 0065's C7a one-radical case (an input with one radical `p(x)^(1/n)` goes to
  `integrateM3`/`integrateM4`, with the transfer theorem); then these inputs are proved not elementary in under 2 s.
  (b) Interim, untrusted and small: cap `pell` by Mazur's bound when `deg P = 4` and `lc(P)` is a square (the class of
  `∞₊ − ∞₋` is ℚ-rational, so a torsion order is at most 12 and a unit has degree at most 12): stop when the
  convergent's degree passes 12. The timeouts become fast "not answered", not proofs.
- **(b) is applied** (the lead, 2026-12-19; `pell`'s `cap`, `Test/Adr70PellCap.lean`: units of degree 7, 9, 10, 12
  from Kubert's Tate normal forms are still found, Chebyshev's degree-8 unit too, the −72 and −70 radicands give no
  offer at once; a cap of 11 misses the degree-12 unit, the control). **It is not only a stopgap:** under C7a, form 3
  (one radical) tries the routed path first and falls through to `integrateM3`/`integrateM4` only when the routed path
  does not answer, so without the cap a perturbed quartic would spend the whole time limit in this producer before the
  fallback ran. **C7a's design must make every routed producer give up fast when it cannot answer**, so the fallback
  order never costs the time limit (the lead, 2026-12-19); the amendment lists each producer's bound.
- **Found by:** the lead's request (2026-12-19), profiling the c = −72 case; ADR 0070 §28.8.

## 2026-12-19-ordtestc-prinofc-basis. `ordTestC`'s `prinOfC` basis argument: mutant M12 is not shown equivalent and no test reaches it

- **What:** in ADR 0065 C6c-3's `ordTestC`, `prinOfC C0 B0 mc0 Bi0 δ …` reads the accepted basis at infinity `Bi0`.
  The mutant M12 (`Bi0` → `Bs0`, the support's basis) survives every value-level test. It is not shown equivalent:
  `δ` and `precNC` are computed on `Bi0`, so reading `Bs0` mixes coordinates, and whether the answer can differ is open.
- **Where:** `Risch.GC.C6c.Ord.ordTestC` (`Risch/GC/C6c3/Defs.lean`); the mutation spec
  `~/scratch/adr65/c6c/d2p/mutants.json` (M12, listed `required`).
- **Why it is debt:** the only guards are `ordTestC`'s body pin (`Test/Adr65Statements.lean`, `rfl`) and the proofs of
  S4 `ordTestC_complete` and S7 `ordTestC_sound`, which break under it. No `#guard` distinguishes it: a distinguishing
  input needs a non-principal reduced divisor on a curve with `Bi ≠ Bs`, and the candidates took over 15 minutes per
  test (`~/scratch/adr65/c6c/d2p/try/M12b.lean`, stopped).
- **Suggested fix:** revisit if a faster distinguishing input turns up (a smaller curve with `Bi ≠ Bs` and a
  non-principal reduced divisor, or a faster `prinOfC`); add it as a `#guard` and drop the `required` listing.
- **Found by:** ADR 0065 §28.27 (A)'s item 8 (2026-12-19); recorded at the lead's decision, 2026-12-19.

## 2026-12-19-hypk-row-bound. The `hypK` producer's give-up bound: 56 rows (`findUKMaxRows`), and the multiplicities it leaves too large

- **What:** `Tool/Prod/HypK.lean`'s `findUK` and `componentU` now give no offer when the divisor's linear system
  would have more than `findUKMaxRows = 56` rows (`Σ deg q·m·k + m·Kinf`). Before the bound there was no limit:
  - `componentU` built `target = Π q^(m·k)`;
  - `findUK` row-reduced a system of that size over `ℚ(√d)`, for `m = 1..12` and three extra degrees each.
- **Where:** `Tool/Prod/HypK.lean`, `findUKMaxRows`, `findUK`, `componentU`; test `Test/Adr65C7aHypKCap.lean`.
- **The measurement** (C7a step 1, 2026-12-19; compiled, the 2-CPU light slice; `~/scratch/c7a/hypkm`,
  `~/scratch/c7a/hypkcap`):
  - **Corpus (`corpus/route2_hypK_results.json`, 45 entries):** the answers use at most 52 rows (`m = 4`, `k = 13`).
    44 of 45 answer before and after the bound. The one without an offer,
    `x^2/(sqrt(x^4 - 1)*(x^4 + 1))`, has none either way. The slowest entry takes 2.5 s with the bound.
  - **Rubi 1.2.2.3 #643, `sqrt(x^4 + 3*x^2 + 2)/(5*x^2 + 7)^3`:**
    - The residue `1201/4939200` at one place over `ℚ(√210)` gives `M = 4939200`, `k = 1201`, so `2402·m` rows.
    - Before: `componentU`'s power `q^(m·k)` never finished.
    - After: no offer in 0.2 s.
  - **Rubi 1.2.2.4 #639, `x^4/((2*x^2 + 3)*sqrt(2*x^4 + 2*x^2 + 1))`:**
    - `k = 3` with `deg q = 2`: 6·m rows, with a cost of about m³ per call.
    - Before: about 35 s over `m ≤ 12`.
    - After: no offer in 10–14 s (`m ≤ 9`).
  - The 49 tool timeouts (`~/scratch/c7a/timeouts.json`): 41 stalled in `hypK`.
- **Why it is debt:**
  - The bound is a count, not a cost. 56 rows over `ℚ(√d)` still take seconds: #639 takes 10–14 s.
  - The bound also hides the real cause of #643. Its one component's multiplicity is `|r|·M` with
    `M = lcm` of the residues' denominators. With a single component (or residues with a common factor), the divisor
    only needs the residues' ratios, here `k = 1`. That is the Python producer's normalization, ported as is.
- **Suggested fix:**
  - Normalize the multiplicities by the residues' rational gcd (`kᵢ = |rᵢ|/g`; `c` scaled by `g`). #643 then asks
    for 2·m rows.
  - Then lower the bound, measured again on the corpus, so it fits the tool's per-run budget (C7a step 6).
- **Found by:** ADR 0065 C7a, step 1 (producer bounds), approved by the lead 2026-12-19.

## 2026-12-19-c7a-pseudoelliptic-time. Twenty classical pseudo-elliptic integrands take C7a past the tool's time budget

- **What:** 20 corpus entries, refused by the tool in 0.1 s before C7a, now reach C7a's class runs (milestones 3 and
  4), which do not finish within the tool's per-run budget (45 s of the default 60 s limit). The tool answers "This
  integral was tried … did not finish within 45 s" (`c7aTimeOutcome`). They are classical pseudo-elliptic integrals:
  their antiderivatives are elementary, so the goal is to answer them, not to refuse them faster.
- **Where:** `Risch.AlgC.M2.rbFactor` (`Risch/AlgC/M2/RB/Run2.lean`), reached through `Risch.AlgC.M3.integrateM3`
  (`superM1` is true on `y³ = 1 − x²`, so milestone 3 runs `integrateM2`); the tool's budget is `Tool/Main.lean`'s
  `budgetedRun`. The 20 entries are listed in ADR 0065 §29.10.
- **The profile** (`1/((1 − x²)^(1/3)·(x² + 3))`, compiled, 2026-12-19, `~/scratch/c7a/prof`): `integrateM3` answers
  `integral` in 339 s. The residue polynomial `z⁶ + 1/27648` is irreducible, so the residues lie in a field of degree 6.
  - `psiOf`: 2.9 s; `resDivNFC` (the six residue divisors over `K = ℚ[z]/(z⁶ + 1/27648)`): 5.2 s;
  - **the prime search** (`primeRBS`, p = 31): 17 ms; **the order search** (`ordRedK`, orders 1, 1, 1, 1, 3, 1): 32 ms;
  - `supportNK` (4 places, precision 32): 10.7 s;
  - **the principal tests** (`prinOfK`, six divisors, all principal): 4.9, 72.0, 5.7, 6.1, 37.2 and 4.7 s, 130.5 s in
    all;
  - **after the per-factor runs** (a second run, `tail` mode): `logBlocks` 0.1 s; **`remBlocks` 124.5 s** (the
    remainder: the integrand minus each log term's derivative, traced over the factor's field by `ldTr`, for six terms
    over a field of degree 6 with `u` raised to `N = 3`); `bReduce`, `ratPart2` and `solveRest2` under 0.1 s together.
  - **Summary:** two steps take almost all the time, the principal tests (about 131 s) and `remBlocks` (about 125 s).
    The prime search, the order search and the residue divisors take under 6 s together. (The two runs were
    diagnostic, outside the gate lock: the first's total was 339 s, the second's 264 s.)
- **Why it is debt:** the class runs decide these inputs, but the tool cannot show the answer within its budget, and
  the time is spent where the mathematics is easy (every divisor is principal, of order 1 or 3).
- **Suggested fix** (not yet measured):
  - `prinOfK`: the six divisors share one support (`supportNK`), so set up the linear algebra over it once and solve
    for the six multiplicity vectors together; then profile inside `prinOfK` (its 72 s divisor first).
  - `remBlocks`: compute each block's trace once per factor, not once per `(c, u)` pair; or compute the remainder
    modulo primes and reconstruct it, keeping its exact check.
  - Then run the 20 entries again under the tool's budget.
- **Found by:** ADR 0065 C7a, milestone B's conservativity run (§29.10); the lead, 2026-12-19, asked for this entry
  and the profile.
- **Showcase when fixed** (the lead, 2026-12-20): once `1/((1 − x²)^(1/3)·(x² + 3))` answers within the budget, use it
  as a showcase example (a classical pseudo-elliptic integral: elementary, through the class runs); today it ends at
  the 45 s budget in the command-line tool and at the page's 60 s limit in the browser.
## 2026-12-19-trig-t0-slow. A small in-scope trig input runs for over an hour in the trig route (ADR 0075 T0's random test)

- **What:** `(cot²(4x)·(cos x + csc x))⁻¹`, that is `tan²(4x)·sin x/(sin x·cos x + 1)`, which is in T0's scope
  (`InScopeT0`), had no answer after more than an hour (compiled, `lake env lean --run`), with `q = 1`. It is input 158 of
  T0's random test, case multiples `{1, 2, 4}`, depth 3, seed 99 (`~/scratch/adr75/RandS.lean`). The other 157 inputs
  of that case took at most 12 s each (most a few ms). **Not a wrong answer:** no verdict at all was produced.
- **Where:** `Risch/Trig/Run3.lean` (`routeTrig3`): `toTrig` (`Risch/Trig/Defs.lean`) is fast here, and the time goes
  into `routeExpr3` (`Risch/Route/Run3.lean`) on `e_t`. Measured cheaply (`toTrig` alone, `~/scratch/adr75/EtDeg.lean`):
  `e_t` is a single rational function in `t = tan(x/2)` (one term, `γ = 0`), **numerator degree 15, denominator degree
  20**, the denominator `Q₁·Q₂²·Q₃²` with three irreducible quartics over ℚ: `Q₁ = t⁴ − 2t³ + 2t² + 2t + 1` (from
  `sin x·cos x + 1`), `Q₂ = t⁴ − 4t³ − 6t² + 4t + 1` and `Q₃ = t⁴ + 4t³ − 6t² − 4t + 1` (from `cos 4x`). So Hermite
  reduction of the squares and a log part with residues over quartic algebraic numbers: likely integration cost in
  `routeExpr3` on a high-degree rational function in `t` (not profiled).
- **Why it is debt:** such inputs are what users type (`tan`, `cot`, `sec`, `csc` of a few multiples), and T0's
  completeness theorem (`routeTrig3_complete_T0`, ADR 0075, in draft) claims an answer for every in-scope input; an
  answer that takes over an hour is no answer in the tool. The test's other inputs show the route is otherwise fast.
- **Suggested fix:** profile it first (the optimization session, the lead, 2026-12-19). Candidates once profiled: the
  rational integrator's log part on quartic factors (Rothstein–Trager resultants, or Lazard–Rioboo–Trager), and
  whether the denominator could be kept smaller by the choice of the Weierstrass substitution for `tan(4x)`.
- **Found by:** ADR 0075's T0 random test (analytic-model session, 2026-12-19), at the lead's request to add
  `tan`, `cot`, `sec` and `csc` to `T0Expr`; recorded at the lead's request (2026-12-19).
- **Two more slow inputs that did finish** (added at the lead's request, 2026-12-20, so the three are profiled
  together; both answered `integral`, compiled; times from the same random test, `~/scratch/adr75/randS_*.log`):
  - **70.3 s:** input 125 of the same case (multiples `{1, 2, 4}`, depth 3, seed 99):
    `(cos 2x + sec 4x + cos 2x + cos 4x)·(1/sec 2x + sec x + tan x)`, `q = 1`. `e_t`: one term, numerator degree 19,
    denominator degree 22, denominator `(t² + 1)⁷·Q₂·Q₃` (the same two quartics `Q₂`, `Q₃` from `cos 4x` as above).
  - **42.1 s:** input 373 of case multiples `{1, 3}`, depth 3, seed 2024: `(cot² x + 1/cos 3x)⁻¹`, `q = 1`. `e_t`: one
    term, numerator degree 8, denominator degree 12, denominator `(t² + 1)·R` with `R = t¹⁰ − 21t⁸ + 34t⁶ − 58t⁴ + 13t²
    − 1` irreducible over ℚ (degree 10).
  - Every other input of the four cases took under 7 s (1,458 inputs finished in all: 500 + 158 + 400 + 400). What the three share: a single rational
    `e_t` in `t` with an irreducible denominator factor of degree 4 or more (quartics twice, a degree-10 factor once),
    which points again at the log part's algebraic residues; the measurement (`~/scratch/adr75/EtDeg.lean`,
    `EtDeg2.lean`) is `toTrig` alone, the profile is still to be done.
- **A fourth slow input, after T2-gcd** (added at the lead's request, 2026-12-20): `(cos 3x·sin 2x + 1/cos 2x)⁻¹`, input
  167 of case multiples `{2, 3}`, depth 3, seed 99 (`~/scratch/adr75/randG_g1_3_99.log`), in scope with `q = 1` (the gcd
  of 2 and 3, newly reachable since T2-gcd). No answer after 24 minutes (compiled), when the run was stopped to rerun
  with a per-input time limit. `e_t`: one term, numerator degree 12, denominator degree 14, the denominator one
  irreducible polynomial over ℚ of degree 14 (`t¹⁴ + 4t¹³ + 7t¹² − 88t¹¹ + 21t¹⁰ + 508t⁹ + 35t⁸ − 848t⁷ + 35t⁶ + 508t⁵ +
  21t⁴ − 88t³ + 7t² + 4t + 1`; `~/scratch/adr75/EtDeg3.lean`). The same shape as the others: a reciprocal of a sum of
  products, with a high-degree irreducible denominator in `t`.
- **Inputs over 60 s in the depth-3 reruns with a per-input time limit** (the lead, 2026-12-20; `~/scratch/adr75/RandT.lean`,
  logs `~/scratch/adr75/randT_*.log`). Each input runs on its own thread with a 60 s limit; a slow one is recorded and
  skipped. Every input that finished answered `integral` (0 counterexamples). Ten inputs went past the limit, all in
  scope, none answered:
  - multiples `{2, 3}`, seed 99 (281 in scope): 167 `(cos 3x·sin 2x + 1/cos 2x)⁻¹` (above), 183
    `(cos 2x·(cos 3x + csc 3x))⁻¹`, 235 `tan 2x/(cos 3x + csc 3x)`;
  - multiples `{1/2, 1/3}`, seed 2024 (274 in scope): 253 `(cos(x/2) + cos(x/3) + cot(x/2))⁻¹`;
  - multiples `{1, 2, 4}`, seed 99 (464 in scope; the run that stopped at input 158): 158 (the first entry above), 167
    `(cos 2x·sin 4x + 1/cos 4x)⁻¹`, 183 `(cos 4x·(cos x + csc 2x))⁻¹`, 197 `(sec x + cos 4x)·(1 + cot 2x)·(sin x·csc 4x +
    sec 4x)`, 210 `(sec 4x·sin x + sec x + 1)⁻¹`, 235 `tan x/(cos x + csc 4x)`.
  Input 125 of the last case (70.3 s above) took 75.3 s here and finished, past the nominal limit: the limit is a timer
  task, which the busy host delayed. The seed fixes the expression's shape, so seed 99 gives the same shapes for
  `{2, 3}` and `{1, 2, 4}`. Every one is a reciprocal (or quotient) of a sum mixing different multiples.

## 2026-12-20-mc-dispatch-slow. `integrateMC` tries milestones 3 and 4 before class C's run, which can be much slower

- **What:** ADR 0065 C6c-7's `integrateMC` runs `integrateM3`, then `integrateM4`, then class C's own run
  `integrateMCc`, taking the first that does not refuse. Milestones 3 and 4 can be far slower than `integrateMCc` on the
  same input: on `y² = x³ − 2` with `y/(x − 3)·dx`, `integrateM3` did not finish within 400 s, while `integrateMC1`
  decides it inside a 98 s test file (`Test/Adr65C6c5*.lean`). One class P candidate took 111 s in `integrateM4`.
- **Where:** `Risch.GC.C6c7.integrateMC` (`Risch/GC/C6c7/Run.lean`); ADR 0065 §28.33.
- **Why it is debt:** the order is kept so that `integrateMC` gives the same answer as `runC7a` wherever `runC7a`
  answers (S6 `integrateMC_eq_runC7a`), and `integrateMCc` alone is complete on `SC` (S5 `completeOn_MCc`), so the
  milestones cost time without being needed for any verdict.
- **Suggested fix:** at the tool level, run `integrateMCc` in parallel with the milestone chain and take the first
  answer (both are sound, so either answer is correct; only the answer's form can differ). The run's statements need
  no change.
- **Found by:** ADR 0065 C6c-7's design (2026-12-20); recorded at the lead's sign-off, 2026-12-20.
- **Measured (2026-12-21, partial; light mode, not under the gate lock):** each of `integrateM3`, `integrateM4`,
  `integrateMCc` alone, one process per run, 300 s limit (`~/scratch/adr65/dispatch/`: harness `mcrace`, inputs,
  `results.jsonl`, `partial_summary.txt`). 62 of 213 runs finished before the lead stopped the measurement; 20 entries
  have all three runs (the C7a time-limit set). **No verdict disagreements.** First definite answer: milestone 3 on 6,
  milestone 4 on 2 (class P), none within 300 s on 12; `integrateMCc` was never first (slower on all 8 decided, e.g.
  244: 68 s vs 165 s; 255: 217 s vs 258 s). Two entries answer `integral` in a different written form from milestone 3
  and `integrateMCc`, so a race would make the printed form depend on load. Peak memory about 80 MB per run.
  `integrateMCc` has had no tuning of its own (no `@[csimp]` under `Risch/GC/C6c*`), so this does not show it is
  inherently slower.
- **Decision (lead, 2026-12-21):** no parallel run now; revisit after `integrateMCc` is tuned (ADR 0065 §28.47, step 2).
- **Update (2026-12-23, ADR 0065 §28.57–§28.59):** route R's switch made class C's run the field-generic
  `integrateMCcQ`, and the old ℚ run (`integrateMCc`, `integrateMC1`, S5 `completeOn_MCc`) was removed in ADR 0065
  §28.59; the names above are the old run's, kept as the measurement's record. Today's question is the same with
  `integrateMCcQ`: on the 147 class C inputs, milestone 3 answers 58 and milestone 4 one; where they answer, the general
  run is 2.48 times slower on the median and times out on 7. **Decision (lead, 2026-12-23):** milestones 3 and 4 stay in
  front; tuning comes first; later, profile those 7 and the 19.9× case, and check whether the general run alone
  finishes any of the 14 inputs where milestone 3 itself does not finish in 60 s.
- **Related, found while measuring:** `runC7a` (and `integrateMC`, the same body) runs milestone 3 twice on a curve
  outside class P that milestone 3 refuses, since `integrateM4` falls back to `integrateM3` there. A fix that keeps the
  signed body is proved in scratch: `runC7aFast` (milestone 3 once, then milestone 4's class P branches or
  `integrateMCc`) with `@[csimp] runC7a_eq_fast : @runC7a = @runC7aFast`, axioms `propext`, `Classical.choice`,
  `Quot.sound` (`~/scratch/adr65/dispatch/csimp/Fast.lean`). Left here, not merged (lead, 2026-12-21): moot if stage 3
  retires milestones 3 and 4; otherwise it needs the seconds lost per entry measured and a before/after timing on an
  entry that pays the double cost.
## 2026-12-20-trig-negative-q. A trig answer whose substitution multiple `q` is negative is proved but not printed

- **What:** the tool's trig display prints an answer only when the route's multiple `q` (the substitution
  `t = tan(qx/2)`) is positive. When `q < 0`, the tool says "This integral has an elementary antiderivative (proved in
  Lean), but this version cannot print it yet" for an answer the route has. On `main` this happens for
  `sin(-x)*cos(2*x)` and `sin(-2*x)*cos(4*x)`; with ADR 0022's amendment T2-gcd (branch `adr22-t2gcd`, not yet merged)
  also for `sin(-2*x)*cos(3*x)`, whose `chooseQ` is `-1` (the sign of the first argument of least `|r|`). The new
  tests pin today's behaviour (`Test/Adr70TrigGcd.lean` on that branch), so a fix shows up as a deliberate change.
- **Where:** `Tool/Run.lean` (`trigOutcome`: the guard `p.q ≤ 0` before the display, which falls back to its local
  `notShown`); the display helpers it calls (`linText`, `TrigBack.text`, `TrigSinCos.rewrite`, `DispCheck.jumps`)
  take `q` as given.
- **Why it is debt:** `sin(-x)·cos(2x)` is as simple as its positive twin, which prints; the refusal is a display
  limit, not a scope limit, and users will meet it.
- **Suggested fix:** print through `q' = -q`: `tan(qx/2) = -tan(q'x/2)`, so substituting `t ↦ -t'` in the route's
  answer in `t` gives the answer in `t' = tan(q'x/2)` with `q' > 0`; keep DispCheck and the round trip as the gate on
  what is shown, and flip the pins above in the same change (rule 14 records it; no verdict changes).
- **Found by:** the T2-gcd build's tool comparison (ADR 0022, "T2-gcd build record (2026-12-20)"), 2026-12-20;
  recorded at the lead's request.

## 2026-12-20-trig-corpus-rss-cap. The trig-route corpus runner's fixed 6,144 MB cap no longer fits its probe file

- **What:** `scripts/run_trig_route_corpus.py` runs its probe file and its routed files under a fixed
  `RSS_MB = 6144`. The probe file now peaks at 6,151 MB (measured 2026-12-20), over the cap, so the probe step
  is stopped at the cap. For the T2-gcd scan (2026-12-20) the runner was run with the cap raised to 12,288 MB from outside
  (`python3 -I -c` importing the module and setting `RSS_MB`), with the script unchanged; its results there
  (107 entries, 0 verdict changes) are in ADR 0022's T2-gcd build record.
- **Where:** `scripts/run_trig_route_corpus.py` (`RSS_MB`, `run_probe`, `run_routed`, `time_tests`; the probe text is
  built by `probe_file`).
- **Why it is debt:** the runner fails for a reason unrelated to the trig route as the library grows; `time_tests`
  also uses the same constant as its pass bound, so raising it there would weaken that check.
- **Suggested fix:** separate the two uses: a run cap from `proclimit.LEAN_RSS_MB` (as `time_tests` already uses for
  its own runs) or a measured peak plus margin, and keep `RSS_MB` only as `time_tests`' memory bound; or narrow the
  probe file's imports (CLAUDE.md, "New test files import only the Risch modules they use").
- **Found by:** the T2-gcd build's rule-14 scan, 2026-12-20; recorded at the lead's request.

## 2026-12-20-c7a-long-display. A C7a answer over a quadratic μ prints as a ten-line formula

- **What:** `∫ 1/(x·(x³ + 1)^(1/3)) dx` is answered (C7a, form 3, μ = z² + z + 1) with a checked formula of about ten
  lines at width 100: the real logarithm `(1/6)·log|A² + (3/4)·B²|` and the arctangent's argument repeat the
  subexpressions `B = −(1/3)·x³ − 1 + (x³ + 1)^(1/3)` and `A = −(2/3)·x³ − 1 + ((x³ + 1)^(1/3))² − (1/2)·B` several
  times, and `((x³ + 1)^(1/3))²` is not written `(x³ + 1)^(2/3)`. Correct (DispCheck and
  the round trip pass); only long.
- **Where:** `Tool/C7a.lean` (the form-3 printing of `runC7a`'s certificate: real logs and the half-angle arctangent
  over a quadratic μ) and the shared printers it calls (`Routed.render`, `RootSums.expand`).
- **Why it is debt:** a reader cannot check or reuse the answer; the same certificate has a short form.
- **Suggested fix:** with the later display work (ADR 0074): print in `y` first (name `y = (x³ + 1)^(1/3)` once, as the
  curve forms do), simplify `(a^(1/n))^k` to `a^(k/n)`, and give the arctangent the norm form `|A + B·ω|` instead of
  repeating its square-root expansion; keep DispCheck and the round trip as the gate.
- **Found by:** the Preview.2 C7a parity candidates (main session, 2026-12-20); the lead: fine for Preview.2, note it for
  later display work.

## 2026-12-21-gk-duplication. The ℚ class C chain and its generic port coexist until the switch and stage 3

- **What:** ADR 0065's field-generic class C (§28.47–§28.49, route R) ports `integrateMCc`'s closure to a constant
  field `K₀` in new modules (`Risch/GK/`), merged group by group, while the signed ℚ chain stays in place and stays
  the tool's run: `integrateMC` and `runC7a` keep calling `integrateMCc` until the switch. So every ported definition
  exists twice (the ℚ one and the generic one), up to about 379 modules' worth of code (S0's O2 upper bound).
- **Where:** `Risch/GK/` beside `Risch/GC/C3`–`C6c7`, `Risch/AlgC/M1`, `M2` (RB), `M4` (P2, P6), `F2`; ADR 0065 §28.49.
- **Why it is debt:** two copies of the same algorithms; a fix to one has to be checked against the other until the
  ℚ copy is no longer the run.
- **Status (2026-12-23):** step (1) done, route R's switch (merge 7c53175b5, ADR 0065 §28.58); step (2) in part, the
  old run's own 33 declarations removed in ADR 0065 §28.59 (`integrateMCc`, `integrateMC1` and their statements). The
  shared ℚ chain below them (`integrateMC0`, the stages the ports copy) is still used by `integrateMC0`, S8 and
  Analytic.AC4, so this debt stays open for stage 3's question (moving or keeping the rest).
- **Closing steps:** (1) the switch (gate 2, needs the lead's sign-off of the two re-signed bodies): `integrateMC` and
  `runC7a` call `integrateMCcQ`, so the ℚ chain stops being the run; (2) stage 3 (from timings): retire the old ℚ
  chain with milestones 3 and 4, or keep them as ℚ-only fast paths and record that here.
- **Found by:** the lead's sign-off of stage 1 draft v1 (condition 4), 2026-12-21.

## 2026-12-21-negctl-any-failure. Most negative controls accept any compile failure as the expected rejection

- **What:** a negative control compiles a perturbed copy of a statement or check file and counts any failure as the
  rejection it wants: `rc == 0 and "error" not in out` is the only test (e.g. `scripts/test_adr39_statements.py`,
  `scripts/test_adr65c7b_statements.py`; about 92 scripts under `scripts/test_*.py`). A copy that fails for an
  unrelated reason (a syntax slip in the perturbation, a missing import, a process killed from outside) passes the
  control vacuously. A few require the expected kind of failure: `scripts/test_adr57k03_scans_binders.py` and
  `scripts/test_adr57k03_scans_hidden.py` ("failed, but not at a scan"), `scripts/test_adr28R_statements.py`, `scripts/test_run_tests.py`.
- **Where:** `scripts/test_*_statements.py` and the other negative-control drivers that call `proclimit.run_lean`.
- **Why it is debt:** CLAUDE.md rule 9 asks that a control fail for a reason connected to what it tests (checklist
  item 12); a failure of any kind does not show that. The kill case is closed by branch `oom-guard` (`run_lean`
  raises `LeanCapError` on a signal kill; an uncaught one exits 3; `ci_local.sh` makes a passing run with an OOM
  kill an ERROR), but the other causes remain.
- **Suggested fix:** each perturbation names the error it must produce (the pin's message, e.g. the statement
  check's mismatch line, or the elaboration error for a changed binder), and the driver requires it in the output,
  as the scan tests do; a shared helper in `scripts/statement_perturb.py` or beside `proclimit.run_lean` keeps the
  drivers uniform.
- **Found by:** the lead, 2026-12-21, during the `oom-guard` audit (a cgroup OOM kill of a control's compile was
  read as its rejection).

## 2026-12-22-analytic-consolidation. Analytic readings that the display checkers may make unnecessary (plan only)

- **What:** the printed integral's user-facing claim ("holds on each interval where the formula and the integrand are
  defined") is backed today by the analytic readings: rational, trig, exp/log, AC-4, P3, EP, QI-RE (`Risch/Analytic`,
  about 31.9k lines; the `Coverage*` files alone about 5.7k). Once every printed formula is proved by a display
  checker (`checkT`, `checkQ`, `checkR`) against ADR 0072's semantics (D-S3T's reading: an antiderivative on every
  set where the formula's and the integrand's conditions hold), part of that reading layer backs no user-facing claim.
- **Where:** the reading families above; ADR 0074 (`checkT`), ADR 0076 §11–§12 (`checkQ`); `Tool/QIRoute.lean`
  already takes "proved as printed" from the checker's outcome.
- **Why it is debt:** two proofs of the same user-facing claim. The reading layer is costly to maintain, and
  parallel to the algebraic side's stage 3 (2026-12-21-gk-duplication).
- **Expected to stay:** notElementary on intervals (no formula to check); integrals proved but not printed (the
  reading is their only interval meaning); non-vacuity, unless a checker-side lemma (a point where the conditions
  hold, plus openness) replaces it; jump and continuity claims where the printed formula is undefined at the point;
  displays that pass only the numeric check; the proved form under --details.
- **Expected to become unnecessary for user-facing claims:** the real-form interval layers used only to back the
  printed integral's interval claim.
- **Closing steps (plan only; start after the checkers cover most printed answers):** (1) inventory: each reading,
  the claims it backs, whether a checker covers them, measured over the parity set, the Bee and the corpus, with
  today's gaps (`checkT`: fractional trig arguments; `checkQ`: root sums, inadmissible inputs; algebraic answers need
  `checkR`); (2) a retirement estimate from the import graph (modules used only for the interval claim of printed
  integrals); (3) the tool's interval wording taken from the checker's outcome; (4) retire, with the lead's sign-off
  for any signed statement, superseded lemma-map rows and reduced statement checks.
- **Found by:** the lead, 2026-12-22 (plan accepted as drafted by the analytic-model session).

## 2026-12-22-nf-zpow-linear. `NF P`'s compiled ℤ power multiplies linearly

- **What:** `NF.instField` sets no `zpow`, so it takes Mathlib's `DivInvMonoid` default `zpowRec npowRec`: a power
  `c ^ (z : ℤ)` of a number-field constant costs |z| products (Mathlib's own `@[csimp] npowRec_eq_npowBinRec` covers
  only `npowRecAuto`, not this `npowRec`). The ℕ power is already fast: `NF P` is CompPoly's `Ext P`, whose `Pow ℕ` is
  `npowBinRec` (repeated squaring) and whose `CommRing` uses it.
- **Where:** `Risch/NumField/Field.lean`, `NF.instField`; Mathlib's `DivInvMonoid` default (`zpowRec npowRec`).
- **Why it is debt:** a linear compiled power where the ℕ side is logarithmic; `Frac`'s and `FQ`'s powers were made
  logarithmic by the fastpow `@[csimp]`s (branch `fastpow`, F1). Not seen on a hot path yet (not profiled).
- **Suggested fix (only if a profile shows it on a hot path; the lead, 2026-12-22):** the fastpow pattern, no body
  change: `NF.instFieldFast`, equal to `NF.instField` except `zpow := zpowRec npowBinRec`, compiled after it, and
  `@[csimp] @NF.instField = @NF.instFieldFast`, proved field by field (the `zpow` fields agree because
  `npowRec = npowBinRec` in any monoid); an identity test against a verbatim copy of the old power with a
  wrong-version control, and a check in `Test/Adr65C7aCsimpCalls.lean` that compiled callers reach `npowBinRec`.
- **Found by:** the C7a session, 2026-12-22, checking whether the generic levels (`LvlK` over `NF P`, used by `runQ`)
  power linearly as `Frac` did (they do not: `LvlK` is `Frac` and has F1's fix; only `NF P`'s ℤ power is linear).

## 2026-12-23-preflight-case21-count. `test_preflight.sh` case 21 checks a module count, not named modules

- **What:** case 21 replays the T8 binder-scan incident (scan file of `43bcdf6c`) and checks that the old scope
  misses an expected *number* of modules: 41, corrected for RB/ modules added since (`nrbnew`), the M3/M4 files
  (`nm34`) and, since `5ee34ee0b`, RB/ modules the old file reaches only through `Risch.GK` (`nrbgk`).
- **Where:** `scripts/test_preflight.sh`, case 21 (`t8-scope-43bcdf6c`, `-nonew`, `-gk` controls).
- **Why it is debt:** the count breaks on correct changes elsewhere in the import graph. It has broken twice:
  `8581bd331` (2026-12-20, new RB/ modules) and `5ee34ee0b` (2026-12-23, adr65-gk6's `M2.Descent` → `GK.BC.Descent`
  → `M2.RB.DivBCK`/`BCK`). Each fix adds a correction term, so the expected number grows more derived each time.
- **Suggested fix (the lead, 2026-12-23):** check named modules: the case lists the modules the incident's scope
  missed (by name) and checks that the old scope misses each of them and the live scope covers each, with a control
  that removes one name. Trust base: needs the lead's sign-off.
- **Found by:** the lead, 2026-12-23, signing off `5ee34ee0b` (option (a)).

## 2026-12-24-param-numeric-rounding. The numerical check refuses 27 correct parametric answers by rounding

- **What:** 27 of the 45 parametric rational answers the numerical check refused are correct as printed (exact
  check: relative error 10⁻²² at the same points, analytic's exact script and ADR 0078's `checkA`). The check's
  float central difference fails where the integrand is tiny and the formula's terms are large: the sample points
  near a zero of a factor such as `c + d·x` (for `(a + b*x)*(c + d*x)^15` at the negative parameter sample, x = −1.45
  and −0.61, near x ≈ −0.96). They are high-degree polynomial or rational answers; the relative tolerance `1e-5·(1 +
  |f|)` is below the rounding error there. They are shown as "has an elementary antiderivative, but this version
  can't print it yet".
- **Where:** `Tool/Run.lean`, `paramOutcome` (the numerical check `checked`, through `DispCheck.check` at
  `paramSamples`).
- **Why it is debt:** correct formulas are withheld.
- **Fix:** none in the numerical check (the lead, 2026-12-24: no change to the tolerance or the sampling); ADR 0078's
  exact checker accepts all 27, so they come back with it.
- **Found by:** analytic (the 45, `~/scratch/qi/atoms/c45.py`) and tool-main (the rounding cause), 2026-12-24.
## 2026-12-24-pin-block-blank-line. The GK statement control ends a pin at the first blank line

- **What:** `scripts/test_adr65gk_statements.py` (and its parts b–e, `test_adr65gk{b,c,d,e}_statements.py`, which
  import it) accepts a perturbation's failure only if every error lies in the perturbed pin's block, and `block_of`
  takes that block to be the paragraph around the replaced text: it widens to the nearest blank line on each side. A
  pin whose `type_of%` comparison or `#same_binders` line is separated from its statement by a blank line has its
  comparison outside the block, so the honest rejection is reported as "failed, but not only at its comparison".
- **Where:** `block_of` in `scripts/test_adr65gk_statements.py`; the pin layout in `Test/Adr65GKStatements.lean`.
  No other control script uses the rule (`scripts/gen_adr60_statements.py` has a similar loop but is a generator).
- **Why it is debt:** a layout slip, not a wrong statement, fails a gate. It happened once: gate `fb9ef5019`
  (2026-12-24, `adr65-retire`) failed on part e because the new `baseSearchK_spec` pin had a blank line before its
  comparisons (fixed in `7eed3c1c7` by removing the line).
- **Suggested fix:** delimit a pin by its namespace or by the comparison lines that name it (the `example : type_of%
  @X = …` and `#same_binders X …` that follow `theorem X`/`def X`), not by blank lines; or have the honest-copy run
  check the layout (each pinned declaration's comparisons in its paragraph) so a slip fails before the gate with a
  clear message. Trust base: needs the lead's sign-off.
- **Found by:** GC, 2026-12-24, at gate `fb9ef5019`; logged at the lead's request.

## 2026-12-24-g1-mutant-stale. ADR 0065 amendment D's G1 mutation spec has a pattern no longer in the code

- **What:** the mutant "P1 G1 fibreC2 (proofs only) precision from n" in `notes/decisions/0065D-mutants-G1.json`
  replaces the line `let NC := emaxOf F (thetaCurve C.n mc u) π * ((normFyE C B mc).natDegree + …) + 3`, which is no
  longer in its draft file: amendment F's F3 (commit 9898a88a0) changed `fibreC2`'s precision to
  `emaxOf F (thetaCurve C.n mc u) π * precK C B mc π + 3`. Already so on main 7788b12dc, before the generic move.
- **Where:** `notes/decisions/0065D-mutants-G1.json`; `Risch/GC/C2/FibreProd.lean` (`fibreC2`).
- **Why it is debt:** a re-run of the spec (harness rule 10) cannot apply that mutant, so the table recorded in ADR
  0065 for G1 cannot be reproduced as it stands.
- **Suggested fix:** retarget the mutant at the current line (or mark it superseded by amendment F's own spec,
  `notes/decisions/0065F-mutants.json`, which covers the new precision), and re-run the spec with `--strict-listings`.
- **Found by:** OPT, 2026-12-24, searching for checks and specs that name the generic move's source files; logged at
  the lead's request.

## 2026-12-24-k-hyps-built-texts. check_k_hyps treats every labelled text as a K text, compares K texts built since sign-off with themselves, and leaves texts without an original unchecked

- **What:** `scripts/check_k_hyps.py` takes every bold-labelled declaration of an ADR as a K text, and excludes
  only the folders where K texts were built when it was written (`Risch/*/K/`, `Risch/K0/`,
  `Risch/GC/Generic.lean`, `Risch/AlgC/M2/`, and `Risch/AlgC/M3/` for `M3-` labels). Run today, it reports
  SELF-ORIGINAL (the safeguard of 2026-12-24) for 57 texts of ADR 0054, 59 of ADR 0062, 22 of ADR 0057, 17 of ADR
  0018, 16 of ADR 0021, 2 of ADR 0051 and 1 each of ADR 0058 part B and ADR 0060, and NO-ORIGINAL for 104 of ADR
  0060, 53 of ADR 0058 part B, 31 of part A, 19 of ADR 0057, 10 of ADR 0062, 7 of ADR 0054, 6 of ADR 0018, 2 of
  ADR 0021 and 1 of ADR 0051. Before that safeguard both kinds passed silently.
  - **Not every such result is a K text.** A hand audit (`~/scratch/audit-k-texts/REPORT.md`, 2026-12-24) found
    that ADR 0054 has no K statement (milestone 1 over ℚ: its labelled texts are the ℚ originals, so its 57
    SELF-ORIGINAL results are ℚ texts matched with themselves), and that ADR 0062 declares no text as the K
    version of a ℚ original and names no originals (class P is new mathematics). For those, there is nothing
    for checklist item 15 to compare.
  - **The real comparison is ADR 0065's GK ports** (`Risch/GK/`), which a reviewer is doing by hand (the lead,
    2026-12-24).
  - At sign-off: ADRs 0018, 0021 and 0054 were signed before the script existed (2026-11-29); ADR 0051 (signed
    2026-12-01) and ADR 0062 record no run; ADR 0057, 0058 parts A and B and 0060 record clean runs, with 32
    (part A) and 56 (0060) texts unchecked as "new texts with no ℚ original".
- **Where:** `scripts/check_k_hyps.py` (`EXCL`, `EXCL_M3`, `q_find`, and the label scan in `main`); the ADRs
  named above.
- **Why it is debt:** the script's failures mix three cases it cannot tell apart: a text that is not a K
  statement, a K text compared with its own built copy, and a K text whose original it cannot find. So a re-run
  cannot show whether the real K texts keep their originals' hypotheses.
- **Suggested fix:** for a labelled text that is not a K statement (an ADR with no K statements, such as ADR
  0054, or a text the ADR does not state as the K version of a ℚ original, such as ADR 0062's), the script says
  "no K statement" and does not fail. It keeps failing on a K text whose original is itself or missing. Teach it
  the folders where K texts are built now (or read the ℚ original at a stated commit), re-run it on the other ADRs
  it reports on (0018, 0021, 0051, 0057, 0058 and 0060), first checking which of their labelled texts are K
  statements, and report any text whose hypotheses really
  differ from its original's. After Preview.4 (the lead, 2026-12-24).
- **Found by:** OPT, 2026-12-24, while adding the generic-move paths and the safeguards to the script; corrected
  the same day after the hand audit of ADRs 0054 and 0062.

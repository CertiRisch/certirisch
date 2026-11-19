# ADR 0038 amendment F: G5c's fourth milestone (C4 + C5: `Ē = dĀ` at full rank, totality of the run)

**Status:** draft v1, for the lead's review brief. Nothing here is signed off.

- **Branch:** `adr38-amendF` (`~/scratch/wt-adr38f`).
- **Scratch:** `~/scratch/adr38f/` (`Draft.lean`, `Tests.lean`, `mutants.json`, logs).
- **Inputs:** amendment C (C5-S1, G5c's target; C5-D1 `enumProd`, C5-D2 `degW`), amendment D (the
  re-projection; W), amendment E (milestone 3, built on `g5c-m3`), and the certificate language
  (`Risch/G5/Defs.lean`: `KCert5`, `checkK5`, `discRank5`, `inDisc`, `taylorM`, `leftInvP`).
- **Draft environment:** the draft imports milestone 3 (`Risch.G5.RiemReduced`,
  `Risch.G5.RiemTorsRed`), `Risch.G5.PrinComplete` (C4-S1, C4-S2), `Risch.G5.GoodPrime` (G5-S10) and
  `Risch.G5.Run`. It is compiled in `~/scratch/wt-g5c-m3` (`59d2bbab`).

## The lead's decision (2026-11-19), verbatim

> Signed off: commit 820f5cdb (E-S1–E-S5 in Test/Adr38Statements.lean,
> nine negative controls, D-S3c's lengthened pattern). Before the gate,
> correct amendment E's control row for F separable (E-S1 holds without
> it, with the arithmetic genus) so the controls table is true; record
> hF, hgcd and hm as unused, droppable by a later amendment. Refine the
> calibration note: 2× for a new bridge, reuse rate for a bridge
> already built. Then run gate_merge.sh g5c-m3. Next, as agreed:
> amendment F (milestone 4: C4 + C5), drafted with the full checklist;
> stop for my review brief. Keep W (witnesses for E's places) and its
> ZCert-completeness prerequisite as a separate milestone, scoped after
> F.

## The lead's answer on open question 1 (2026-11-19), verbatim

> Open question 1: yes, add a Bézout pair hypothesis to C5-S1 (as in
> E-S2); f with a repeated factor is outside G5's smooth setting. If
> cheap, make it machine-checked: a control on a curve with a repeated
> factor where no certificate passes. Report the gate and the finished
> amendment F when both runs complete.

Done in v1: F-S2 has the Bézout pair (`gw`, `hgw`); **C5-S1's target text gains the same pair**
(amendment C's text plus `(gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)`
after `hf`, recorded here; it is stated in `Risch/` only at milestone W). The control is
machine-checked: `checkK5_false_of_double_root` (draft) and its instance on `C_rep` (tests).

Earlier decisions this amendment follows (amendment D, §Re-projection; the lead's answers on
amendment E): milestone 4 = C4 + C5; **C5-S1 is proved conditional on W's statement until W is
built**; W (witnesses for `E`'s places, with `ZCert` completeness as its prerequisite) is its own
milestone (amendment G); C5's obligation from E-S4/E-S5: choose `p` past the bound that makes the
support's witnesses `p`-integral.

## Summary

- **What milestone 4 delivers.** C5-S1 (`rischG5_total_enum`, amendment C's target) **under W's
  statement** (F-S2), with its two missing pieces:
  - **C4 (F-S1):** at a good prime where the reduced Taylor matrix has full rank `d` (check (ii)), an
    effective divisor of `C̄` linearly equivalent to `dĀ` is `dĀ` (`ℓ(dĀ) = 1`). With E-S5's
    `N·D̄ ∼ 0`, E-S2's `N·D = E + r·A + (a)` and D-S3's specialization, this puts every place of `E`
    in `A`'s residue disc (check (i)).
  - **C5b (F-S3):** a surjective decoder exists, so C5-S1's decoder hypothesis is not vacuous.
- **W's statement is a definition here (F-D3, `WitnessExt`)**, the hypothesis of F-S2, so that its
  exact form is signed off before milestone W proves it. It is the post-assembly form (W1–W5 of
  amendment D's W row): a checked support extends, by replacement and new fibres, to list every place
  of a given set of places reducing into `Ā`, with witnesses passing `inDisc`, and `A`'s place with a
  rational witness at `(x_A, y_A)`, without changing the meaning of old divisors.
- **Finding (v1; resolved by the lead: a Bézout pair is added): C5-S1 as recorded needs `f` squarefree.** `Curve.Valid` and
  `inScope5` do not require it, `checkK5` requires `goodRed5`, and `goodRed5` contains the Bézout
  identity `s·f + t·f′ = 1`, which no prime satisfies when `f` has a repeated factor. On such a curve
  (`y² = x²·h(x)`, `h` a squarefree cubic: arithmetic genus 2, its normalization of genus 1) a
  non-torsion degree-0 class has no certificate at any prime, so the run refuses and C5-S1 is false
  there. **Machine-checked half:** on `C_rep : y² = x²·(x³ + x + 1)` (in scope, `f(0) = f′(0) = 0`)
  every `KCert5` fails `checkK5` (`checkK5_false_of_double_root`: the Bézout identity's constant
  coefficient would be `0 = 1`). The other half, a non-torsion class on such a curve, is argued (the
  normalization has genus 1). **Adopted:** a Bézout pair (`gw`, `hgw`), as in E-S2, in C5-S1 and F-S2.
- **Evidence.** The definitions F-D1, F-D2 are computable and pinned by value (amendment C's
  `#guard` tests on `toyDec`, reproduced, plus one more); F-D3 is a `Prop` pinned by its consumer
  (F-S2) and sanity lemmas; the Bézout control is machine-checked. The shared harness: 7 `#guard` mutants (all caught) and 6 proofs-on mutants (§8).
- **Estimate:** 1,955–4,240 (§Estimate), on the calibration rule as refined by the lead (2× for a new
  bridge, the reuse rate for a bridge already built).

## Definitions for sign-off (`~/scratch/adr38f/Draft.lean`, Appendix A)

| # | names | content | status |
|---|---|---|---|
| F-D1 | `enumProd` | amendment C's C5-D1, verbatim: at prime `p`, the first code `k < K` whose certificate passes its check, a non-torsion one only with `c.p = p` | recorded as C5-S1's target definition (amendment C); proposed for sign-off to build |
| F-D2 | `degW` | amendment C's C5-D2, verbatim: `Σ_w D(w)·deg μ_w` over the listed places, finite and at infinity | as F-D1 |
| F-D3 | `ptBar`, `WitnessExt` | `Ā = (rd x_A, rd y_A)`; W's statement (above; Appendix A's docstring lists the five conjuncts) | proposed |

- **Why W's statement is post-assembly.** C5's proof needs, of the witnesses, exactly what `checkK5`
  reads: `checkRepOld`, `checkSupp` of `s′ = extS (repS inp.s r) ext`, `checkMults`, `discAll`,
  `baseOK`, and the meaning of `inp.D` on `s′`. Stating W at that level keeps C5 a composition and
  puts all witness bookkeeping in milestone W (amendment D's W5). The precision for `checkPrin` is
  not in W: C0-S3 (`exists_rep`) supplies it on top of `s′` (it lengthens `ys`, keeping `μ`, `α`,
  `ys₀`, so `inDisc` and `ratPt` are unchanged; a lemma at milestone 4).
- **Why `V` is a set of places reducing into `Ā`.** These are the places of `E` (all reduce to `Ā` by
  F-S1) and `A`'s own place. Every place over the same `π` is then unramified and non-branch
  (`f(x_P) ≡ y_Aⁿ ≢ 0`), the case W's trigger confines it to.
- **Why at every good prime.** F-S2's hypothesis asks W at every prime `p` with `goodRed5` and `x_A`
  `p`-integral, `y_A` a `p`-unit. W at such a prime needs no further bound: places of `V` have
  `p`-integral presentations (`z = x_P`; all conjugates in the disc; Hensel uniqueness gives
  `y_P ∈ ℤ_(p)[x_P]`), and the replacement re-presents places already in `inp.s` (review of
  amendment C, L-2).

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| F-S1 | `eq_dA_of_linEq` | `goodRed5`, `gcd = 1`, `A = (x_A, y_A)` on `C` with `x_A` `p`-integral and `y_A` a `p`-unit, `1 ≤ d`, `leftInvP p L (taylorM n f x_A y_A d) d`; `E ≥ 0` on `C̄` with `E ∼ dĀ` ⇒ `E = dĀ` | C4a–c |
| F-S2 | `rischG5_total_enum_of_W` | C5-S1's hypotheses, a Bézout pair (finding), and `WitnessExt` at every good prime with `x_A` integral and `y_A` a unit ⇒ `∃ K b, ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r` | C5a |
| F-S3 | `exists_surj_dec` | `∃ dec : ℕ → Option (KCert5 ⊕ TCert5), ∀ c, ∃ k, dec k = some c` | C5b |

C5-S1 (`rischG5_total_enum`, amendment C's text) stays the target: it is F-S2 with W proved, at
milestone W, once the Bézout question is decided.

**Sanity lemmas (proved, in the draft):** `enumProd_inl` (a non-torsion answer passes `checkK5` and
is at the prime asked), `enumProd_inr` (a torsion answer passes `checkTor5`),
`enumProd_isSome_of_tor` (a passing torsion code below `K` makes the producer answer at every prime),
`witnessExt_empty` (W's conclusion is satisfiable: `V = ∅`, the identity replacement and no new
fibres), `redPt_ptBar` (`Ā` is `A`'s reduction), `checkK5_false_of_double_root` (the Bézout
control).

**Tests (Appendix B):** amendment C's `#guard` tests for C5-D1 and C5-D2 (`degW` on `S_e31` and a
synthetic support; `enumProd` on `toyDec` over `iE6` and `iPA`: refusal, the first passing code, a
non-torsion answer only at its prime), with one more guard (the honest `24·D` certificate behind a
refused one). They run on `Test/Adr38CTests.lean`'s data, appended.

**Proof sketches** (*our reading*):

- **F-S1 (C4).**
  - **C4a, `ℓ(dĀ) = 1`.** Suppose `z = b/q` on `C̄` with poles only at `Ā`, of order `≤ d`, not
    constant. For each holomorphic `ωᵢⱼ = xⁱ dx / yʲ` (`holoIdx`), `z·ωᵢⱼ` has its only pole at `Ā`,
    and the sum of its residues is `0`. With `t = x − x̄_A` this is a linear relation, with `z`'s polar
    coefficients (not all `0`), among the first `d` Taylor coefficients of the `ωᵢⱼ` at `Ā`: the
    columns of the reduced Taylor matrix are dependent, against `leftInvP` (rank `d` mod `p`,
    `rank_of_leftInvP`). Without a residue theorem: `res_step`'s character sum over the sheets
    `Y_r = ζʳY₀` ports to `𝓀[𝕂]` (`p ≡ 1 mod n` gives `ζ`; `n` is invertible).
  - **C4b, the reduced Taylor matrix.** `taylorRow`'s entries are the coefficients of
    `(x_A + t)ⁱ·y_A^{−j}·(f(x_A + t)/f(x_A))^{−j/n}`, all `p`-integral (`p ∤ n`, `y_A` a unit); their
    reductions are the coefficients of `xⁱ·Y^{−j}` on the `𝓀[𝕂]`-branch `Y` at `Ā` (`Yⁿ = f̄(x̄_A + t)`,
    `Y(0) = ȳ_A`), by branch uniqueness (`brK_eq`) and `taylorRow_spec`'s description over `ℚ_p`.
  - **C4c.** `E ∼ dĀ`, `E ≥ 0`: `E = dĀ + div z` with `z ∈ L(dĀ)`; C4a makes `z` constant, so
    `div z = 0` (`PrinK`'s equation at every point; milestone 3's `ordK` arithmetic).
- **F-S2 (C5).** If some `m·D` is principal, C4-S2 gives a `TCert5`; it has a code `k` (`hdec`), and
  with `K > k` the producer answers at every prime (`enumProd_isSome_of_tor`), so the run answers
  with `maxP = 0`. Otherwise:
  1. a prime `p` past the bounds: `goodRed5`, `x_A` integral, `y_A` a unit and every `leftInvP` for
     `d ≤ g` (G5-S10 `exists_good_prime5`, with `nonWeier5`), and the support's witnesses
     `p`-integral (E-S4/E-S5's `hint`; finitely many denominators);
  2. E-S5: `N·D̄ ∼ 0` on `C̄` for some `N ≥ 1` (`degW = 0` is E-S5's `hdeg`);
  3. E-S2 for `N·D` and `A`'s place: `N·D = E + r·A + (a)` with `E` maximally reduced; `deg E = −r =
     d` (`deg (a) = 0` on the pullback, milestone 3's `degK_liftDiv_nonneg` both ways) and `d ≤ g`
     (E-S1: `L(E − A) = 0`); `d ≥ 1` and `E ≠ d·A`, else `N·D` is principal;
  4. D-S3 (`redDiv_add`, `red_principal`, `redDiv_single`): `red E ∼ dĀ` on `C̄`; F-S1:
     `red E = dĀ`, so every point over every place of `E` reduces to `Ā`;
  5. W (`hWit`) for `V` = the places of `E` and `A`'s place: `r`, `ext`, the multiplicities `E′` of
     `E` on `s′`, `A`'s indices; C0-S3 on `s′` for `checkPrin`'s precision, and C4-S1 for `pc`;
  6. the certificate `⟨p, N, ext, A, E′, pc, gw, L, r″⟩`: each conjunct of `checkK5` from 1–5; its
     code `k` (`hdec`), `K > k`, `maxP ≥ p`. The search answers at some prime `≤ p`.
- **F-S3 (C5b).** `KCert5 ⊕ TCert5` is countable (its fields are built from `ℕ`, `ℤ`, `ℚ`, lists and
  CompPoly's `CPolynomial ℚ`, which injects into `List ℚ`); `exists_surjective_nat` on a nonempty
  countable type gives `g : ℕ → KCert5 ⊕ TCert5` onto; `dec k = some (g k)`.

## Reuse

| from | what | used for |
|---|---|---|
| amendment E (milestone 3) | E-S1 `riemann_core`, E-S2 `exists_reduced`, E-S5 `redDiv_torsion`, `degK_liftDiv_nonneg`, `liftDiv`, `LinEqK`/`PrinK` arithmetic (`exists_prodRep`, `exists_invRep`, `ordK_mul`) | F-S1, F-S2 |
| amendment D (milestone 2) | D-S3 (`redDiv_add`, `redDiv_single`, `red_principal`), D-S2 (`ordK_bridge`), `brK_eq`, the branch at a non-branch point | F-S1, F-S2 |
| amendment C (milestone 1) | C0-S3 `exists_rep`, C4-S1 `checkPrin_complete`, C4-S2 `checkTor5_complete` | F-S2 |
| ADR 0038 G5a/G5b | `res_step` (the character sum), `taylorRow_spec`, `rank_of_leftInvP`, G5-S10 `exists_good_prime5` | F-S1, F-S2 |
| Mathlib | `exists_surjective_nat`, `Countable`/`Encodable` instances | F-S3 |

## Statement-level controls

| statement | hypothesis | control |
|---|---|---|
| F-S1 | `leftInvP` (full rank `d`) | at a Weierstrass point of `C̄` (rank `< d`), `ℓ(dĀ) ≥ 2` and `E = dĀ + div z` with `z ∈ L(dĀ)` non-constant is effective and `≠ dĀ`. Argued |
| F-S1 | `E ≥ 0` | `E = dĀ + div(x − c)` for `c` with `x − c` not vanishing at `Ā`: `E ∼ dĀ`, `E ≠ dĀ`, not effective. Argued |
| F-S1 | `y_A` a `p`-unit | `Ā` a branch point: `y` is the uniformizer, `taylorM`'s `y_A^{−j}` is not integral. Argued |
| F-S1 | (no degree hypothesis) | `deg E = d` follows from `E ∼ dĀ` (principal divisors have degree `0`), so it is not stated (as `b ≠ 0` in E-D1) |
| F-S2 | a Bézout pair (the lead: adopted) | **machine-checked (`checkK5_false_of_double_root`, instance `C_rep`):** with `f(0) = f′(0) = 0` every non-torsion certificate fails; a non-torsion class on such a curve (normalization of genus 1) is argued |
| F-S2 | `hWit` (W) | without witnesses for `E`'s new places no `KCert5` exists (`checkSupp` lists them). This is W's milestone |
| F-S2 | `degW = 0` | amendment C's H-1 (`RevC.lean` §5 instance): no certificate for a degree-1 `D`. Machine-checked there |
| F-S2 | `nonWeier5` | G5-S10 fails at a Weierstrass `A`: `leftInvP` fails at every prime for `d ≥` the first non-gap (ADR 0038's genus-4 case). Argued |
| F-S3 | — | an existence statement; its proof is the control (C5-S1's decoder hypothesis is satisfiable) |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

No new checker. F-D1 calls `checkK5` and `checkTor5` (signed off, amendment C) on the decoder's
certificates; the input `inp` is the problem, the certificates are witnesses, and nothing is chosen.
F-D3 quantifies over supports and places; F-S2's certificate is built from `inp` and the witnesses W
supplies.

### 2. Degenerate settings

| setting | result | where |
|---|---|---|
| `K = 0` or `dec = none` | the producer answers `none`; the run refuses `noCertificate` | `enumProd` (by `findSome?` on `[]`); guard `toyDec 1` |
| a non-passing code first | skipped; the first passing code wins | guards (`toyDec 2`, `toyDec 4`) |
| non-torsion code at another prime | skipped | guard `enumProd toyDec 4 iPA 6 = none`; `enumProd_inl` |
| `D` torsion (incl. `D = 0`) | the torsion route (C4-S2) | F-S2's sketch; `enumProd_isSome_of_tor` |
| `V = ∅` in W | the identity replacement, no new fibres | `witnessExt_empty` |
| `d = 0`, `E = d·A` | `N·D` principal, so the torsion route | F-S2's sketch |
| `f` not squarefree | no good prime: every `KCert5` fails | `checkK5_false_of_double_root` (machine-checked, `C_rep`) |
| `A` not `p`-integral | W and F-S1 are asked only at primes with `x_A` integral | F-S2's `hWit` |
| characteristic `p ∣ n` | excluded by `goodRed5` (`p ≡ 1 mod n`) | F-S1's `hp` |

### 3. Honest-input controls

The producer answers on honest data (`nonTorsion/7/1` on `iPA`, `torsion/24` on `iE6`).

### 4. No unstated signatures

F-S1–F-S3 and the sanity lemmas are stated. C4a–C4c and C5's steps are lemmas at build (E-T6's
analogue F-T5).

### 5. Path coverage

C5-S1's paths: the torsion route (C4-S2) and the non-torsion route (steps 1–6 above). An end-to-end
test of the non-torsion route exists for one lucky prime (`cPA` at `p = 7` on `C_g5f`); none for the
generic route (`m` in the hundreds; F-4's producer is out of scope).

### 6. Stand-ins

None.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the producer answers a certificate that fails its check | `enumProd_inl`, `enumProd_inr` |
| a passing torsion certificate is missed | `enumProd_isSome_of_tor` |
| `red E ≠ dĀ` although `red E ∼ dĀ` (check (i) fails) | `eq_dA_of_linEq` |
| `E`'s places not witnessed in `A`'s disc | `rischG5_total_enum_of_W`, `witnessExt_empty` |
| the run refuses an in-scope degree-0 input | `rischG5_total_enum_of_W` |
| C5-S1's decoder hypothesis vacuous | `exists_surj_dec` |
| `Ā` is not `A`'s reduction | `redPt_ptBar` |
| a curve with a repeated factor admits no non-torsion certificate | `checkK5_false_of_double_root` |

`check_failure_sites.py` output: §Commands run (8 rows, exit 0).

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr38f/mutants.json` (copied to `notes/decisions/0038F-mutants.json`): 7 `#guard`
mutants on F-D1, F-D2 (helpers `sorry`'d) and 6 proofs-on mutants on F-D3. Command (in
`~/scratch/wt-g5c-m3`, nice 19, no lock):
`python3 scripts/mutate_common.py ~/scratch/adr38f/mutants.json --root ~/scratch/wt-g5c-m3 --strict-listings`.
Printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (141.1 s)
M1 enumProd non-torsion at any prime: 1 #guard failures, 0 other errors -> caught
M2 enumProd without checkK5: 2 #guard failures, 0 other errors -> caught
M3 enumProd without checkTor5: 5 #guard failures, 0 other errors -> caught
M4 enumProd one code more: 3 #guard failures, 0 other errors -> caught
M5 enumProd last code first: 1 #guard failures, 0 other errors -> caught
M6 degW without infinity: 3 #guard failures, 0 other errors -> caught
M7 degW infinity unweighted: 1 #guard failures, 0 other errors -> caught
summary: 7 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (180.3 s)
P1 ptBar coordinates swapped: 0 #guard failures, 1 other errors -> caught (proofs on)
P2 WitnessExt without checkRepOld: 0 #guard failures, 0 other errors -> survives (listed: required by F-S2: checkK5's first conjunct is checkRepOld on the certificate's replacement; argued, pinned at the build by F-S2's proof)
P3 WitnessExt without checkSupp: 0 #guard failures, 0 other errors -> survives (listed: required by F-S2: checkPrin (and discRank5) read checkSupp of the extended support; argued)
P4 WitnessExt without the meaning of old divisors: 0 #guard failures, 0 other errors -> survives (listed: required by F-S2: checkPrin reads m·D as scaleM m (extD inp.D ext) on the extended support, and the claim is about inp.D on inp.s; argued)
P5 WitnessExt without inDisc: 0 #guard failures, 0 other errors -> survives (listed: required by F-S2: discAll (check (i)) asks inDisc for every place of E; argued)
P6 WitnessExt without the rational base witness: 0 #guard failures, 0 other errors -> survives (listed: required by F-S2: baseOK and discAll read A's witness through ratPt; argued)
proofs-on summary: 1 caught, 5 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

- **F-D1, F-D2 are pinned by value** (`#guard` failures, the harness's first mode). M5 (codes in
  reverse order) survived the first run: no test had two passing codes. v1 adds `twoDec` (`24·D`
  before `18·D`, both passing; the first must win), which catches it.
- **F-D3's conjuncts (P2–P6) survive, listed as required by F-S2:** each is read by a conjunct of
  `checkK5` that F-S2's certificate must pass (the reasons are in the spec). A `Prop` hypothesis has
  no computable instance to test; the listing is a debt paid at milestone 4, where F-S2's proof uses
  each conjunct, and checked again when milestone W proves `WitnessExt` (each conjunct must then be
  established).

### 9. Corpus reach

None claimed (C5-S1 is about `enumProd`, not a practical producer).

### 10. Non-vacuity

- F-S2's hypotheses hold on ADR 0038's test inputs (`iPA`: `C_g5f`, `A = (0, 1)` non-Weierstrass,
  `degW = 0`) except `hWit`, which is W's statement.
- F-S3 discharges C5-S1's decoder hypothesis.
- `WitnessExt` is not trivially false: `witnessExt_empty`.

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

The `#guard` mutants change one clause each (a prime test, a check, a range, an order, a weight) and
are caught by a value (§8).

### 13. `ImplSound` and `ImplDecides`

`ImplSound` is unchanged (G5-S2). F-S2 is the conditional `ImplDecides` for `enumProd`; the practical
producer remains out of scope (amendment C, L-1).

### 14. Statement check in CI

At milestone 4's merge, `Test/Adr38Statements.lean` gains F-S1–F-S3 with negative controls (trust
base: proposed with the build). C5-S1 joins at milestone W.

## Estimate (milestone 4)

The calibration rule (amendment D; refined after milestone 3): 0.45× for reuse, ports, composition and
for bridges already built; 0.85× for new infrastructure; 2× for a new bridge, and for bookkeeping over
witnessed supports.

| piece | content | kind | raw | calibrated |
|---|---|---|---|---|
| C4a | `ℓ(dĀ) = 1`: `res_step`'s character sum on `𝓀[𝕂]` | port | 300–700 | 135–315 |
| C4b | reduced `taylorM` = the `𝓀[𝕂]` branch's coefficients | new bridge | 300–700 | 600–1,400 |
| C4c | F-S1's assembly (`Ē = dĀ + div z`, `z` constant) | composition | 300–600 | 135–270 |
| C5a-1 | F-S2's mathematics (steps 1–4: primes, E-S5, E-S2, D-S3, F-S1) | composition | 400–800 | 180–360 |
| C5a-2 | degrees on `Place C` (`deg (a) = 0`, `deg E ≤ g`) | bridge already built (`liftDiv`) | 300–600 | 135–270 |
| C5a-3 | the certificate on `s′` (`repS`/`extS` commuting with C0-S3, `checkK5`'s conjuncts) | bookkeeping over witnessed supports | 200–400 | 400–800 |
| C5b | F-S3: countable certificate types, the decoder | new | 200–500 | 170–425 |
| tests, statement check | | | 200–400 | 200–400 |
| **total** | | | | **1,955–4,240** |

W is not in this milestone (amendment D: 5,600–12,400 at 2×; its `ZCert`-completeness prerequisite is
scoped after F).

## Stop triggers (milestone 4)

ADR 0038's T1–T10 and amendments C–E's triggers apply. In addition:
- **F-T1:** C4b exceeds 2,000 lines.
- **F-T2:** C4a needs a residue theorem or differentials on `C̄` beyond `res_step`'s character sum.
- **F-T3:** F-S2's proof needs a property of witnesses that `WitnessExt` does not give (W's statement
  must then be amended before W is built).
- **F-T4:** the milestone exceeds 1.5× its upper figure (6,360).
- **F-T5:** a new definition beyond F-D1–F-D3 that a statement depends on.

## Open questions for the lead

1. **The Bézout pair in C5-S1.** Resolved (the lead, 2026-11-19): added to C5-S1's target text and
   F-S2; the control is machine-checked.
2. **W's statement (F-D3).** The post-assembly form, at every good prime with `x_A` integral and
   `y_A` a unit, with `V` the places reducing into `Ā`. Acceptable as milestone W's target?
3. **F-D1, F-D2's status.** Amendment C recorded them as C5-S1's target definitions; this amendment
   proposes them for sign-off verbatim, to be built at milestone 4. Is that the right order, or were
   they already signed off with C5-S1's text?

## Commands run (2026-11-19)

All in `~/scratch/wt-g5c-m3` (`59d2bbab`), nice 19, no lock.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr38f/Draft.lean` | 3 `sorry` warnings (F-S1–F-S3), no other message |
| `lake env lean ~/scratch/adr38f/chkT.lean` (Draft + Tests) | 3 `sorry` warnings, every `#guard` passes; 114 s, 4,397,908 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38f/mutants.json --root ~/scratch/wt-g5c-m3 --strict-listings` | first run: M5 survived (exit 1); after `twoDec`: 7 caught, P1 caught, P2–P6 listed survivors; exit 0 (§8) |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38f/Draft.lean --root ~/scratch/wt-g5c-m3` | `failure-site check passed (8 rows, …)`, exit 0 |

## Appendix A: the Lean draft (`~/scratch/adr38f/Draft.lean`, verbatim; v1)

```lean
import Risch.G5.RiemReduced
import Risch.G5.RiemTorsRed
import Risch.G5.PrinComplete
import Risch.G5.GoodPrime
import Risch.G5.Run

/-!
# ADR 0038 amendment F (G5c milestone 4: C4 + C5), draft v1

Definitions for sign-off:
* **F-D1** `enumProd`, **F-D2** `degW`: amendment C's C5-D1 and C5-D2, verbatim (recorded there as
  C5-S1's target definitions; not built).
* **F-D3** `ptBar`, `WitnessExt`: W's statement (milestone W, amendment G): at a good prime, a
  checked support extends (replacement `r`, new fibres `ext`) so that every place of a given finite
  set `V` of places reducing into `Ā` is listed with a witness passing `inDisc`, the base point's
  place is listed with a rational witness at `(x_A, y_A)`, and old divisors keep their meaning.

Statements for sign-off (every `sorry` is a proof to be written at milestone 4):
* **F-S1** `eq_dA_of_linEq` (C4): on `C̄`, at `Ā` with the reduced Taylor matrix of full rank `d`
  (`leftInvP`), an effective divisor linearly equivalent to `dĀ` is `dĀ`.
* **F-S2** `rischG5_total_enum_of_W` (C5): C5-S1 under W's statement and `f` squarefree (Bézout).
* **F-S3** `exists_surj_dec` (C5b): a surjective decoder exists (C5-S1's non-vacuity debt).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

/-! ## F-D1, F-D2 (amendment C's C5-D1, C5-D2, verbatim) -/

/-- **C5-D1 (v2, review L-1).** The enumeration producer over a decoder: at prime `p`, the first
code `k < K` whose certificate passes its check (a non-torsion one only with `c.p = p`). Every
surjective decoder (`∀ c, ∃ k, dec k = some c`) serves C5-S1. -/
def enumProd (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) : Prod5 := fun inp p =>
  (List.range K).findSome? fun k =>
    match dec k with
    | some (.inl c) => if c.p == p && checkK5 inp c then some (.inl c) else none
    | some (.inr t) => if checkTor5 inp t then some (.inr t) else none
    | none => none

/-- **C5-D2.** `Σ_w D(w)·deg μ_w` over the listed places, finite and at infinity (`deg μ_w` is the
place's degree `[κ(w) : ℚ]`). -/
def degW (s : WSupp) (D : Mults) : ℤ :=
  degE s D + ((s.inf.places.zip D.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum

/-! ## F-D3: W's statement -/

section W

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **F-D3.** `Ā`: the reduction of the rational point `(x_A, y_A)`. -/
noncomputable def ptBar (xA yA : ℚ) : PtK 𝓀[𝕂] :=
  some (Risch.JacK.rd (algebraMap ℚ 𝕂 xA), Risch.JacK.rd (algebraMap ℚ 𝕂 yA))

/-- **F-D3 (W's statement; proved at milestone W, amendment G).** For a checked support `s` and a
finite set `V` of finite places all of whose `𝕂`-points reduce to `Ā`, there are a replacement `r`
and new fibres `ext` such that, on `s′ = extS (repS s r) ext`:
* `checkRepOld` and `checkSupp` pass;
* every multiplicity vector `m` on `s` means the same divisor on `s′` (padded by `extD`);
* every place of `V` is listed with a witness that names it and passes `inDisc` (`A`'s disc);
* a place of `V` carrying the point `(x_A, y_A)` is listed with a rational witness (`deg μ = 1`,
  `e = 1`) whose point is `(x_A, y_A)`. -/
def WitnessExt (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (xA yA : ℚ) : Prop :=
  ∀ s : WSupp, checkSupp C B mc Bi mci s = true →
  ∀ V : Finset (HeightOneSpectrum (OC C)),
    (∀ v ∈ V, ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) →
  ∃ (r : SRep) (ext : List FibreW),
    checkRepOld C B Bi s r = true ∧
    checkSupp C B mc Bi mci (extS (repS s r) ext) = true ∧
    (∀ m : Mults, checkMults s m = true →
      wdivFun C (extS (repS s r) ext) (extD m ext) = wdivFun C s m) ∧
    (∀ v ∈ V, ∃ i j,
      PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
      inDisc p xA yA (((extS (repS s r) ext).fins.getD i default).places.getD j default) = true) ∧
    (∀ v ∈ V, OverPl (p := p) C f (.inl v) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) →
      ∃ i j, i < (extS (repS s r) ext).fins.length ∧
        j < (((extS (repS s r) ext).fins.getD i default).places).length ∧
        PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).μ.natDegree = 1 ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).e = 1 ∧
        ratPt (((extS (repS s r) ext).fins.getD i default).places.getD j default) = (xA, yA))

/-- `Ā` is the reduction of `A` (`x_A` integral). -/
lemma redPt_ptBar (xA yA : ℚ) (hx : ‖algebraMap ℚ 𝕂 xA‖ ≤ 1) :
    redPt (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) = ptBar (p := p) xA yA :=
  redPt_int _ _ hx

end W

/-! ## Sanity lemmas -/

section Sanity

/-- The producer returns only passing certificates, a non-torsion one only at its prime. -/
lemma enumProd_inl (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) (inp : TorInput5) (p : ℕ)
    (c : KCert5) (h : enumProd dec K inp p = some (.inl c)) : c.p = p ∧ checkK5 inp c = true := by
  simp only [enumProd] at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  split at hk
  · split_ifs at hk with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq, Sum.inl.injEq] at hk
      subst hk; exact hc
  · split_ifs at hk; simp at hk
  · simp at hk

lemma enumProd_inr (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) (inp : TorInput5) (p : ℕ)
    (t : TCert5) (h : enumProd dec K inp p = some (.inr t)) : checkTor5 inp t = true := by
  simp only [enumProd] at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  split at hk
  · split_ifs at hk; simp at hk
  · split_ifs at hk with hc
    · simp only [Option.some.injEq, Sum.inr.injEq] at hk
      subst hk; exact hc
  · simp at hk

/-- A passing torsion certificate below `K` makes the producer answer at every prime. -/
lemma enumProd_isSome_of_tor (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) (inp : TorInput5) (p : ℕ)
    (k : ℕ) (hk : k < K) (t : TCert5) (hdec : dec k = some (.inr t)) (ht : checkTor5 inp t = true) :
    (enumProd dec K inp p).isSome := by
  rcases hfs : enumProd dec K inp p with _ | x
  · simp only [enumProd, List.findSome?_eq_none_iff] at hfs
    have := hfs k (List.mem_range.2 hk)
    simp [hdec, ht] at this
  · rfl

/-- `WitnessExt`'s conclusion is satisfiable: for `V = ∅` the identity replacement works. -/
lemma witnessExt_empty (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (hs : checkSupp C B mc Bi mci s = true) :
    checkRepOld C B Bi s default = true ∧
      checkSupp C B mc Bi mci (extS (repS s default) []) = true ∧
      ∀ m : Mults, checkMults s m = true → wdivFun C (extS (repS s default) []) (extD m []) = wdivFun C s m := by
  have hd : (default : SRep) = ⟨[], none⟩ := rfl
  have hr : extS (repS s default) [] = s := by
    rw [hd]
    cases s with
    | mk fins inf =>
      simp only [extS, repS, repFibre, List.append_nil, List.getD_eq_getElem?_getD,
        List.getElem?_nil, Option.getD_none]
      congr 1
      exact List.ext_getElem (by simp) fun i _ _ => by simp
  refine ⟨?_, by rw [hr]; exact hs, fun m _ => ?_⟩
  · rw [hd]; simp [checkRepOld]
  · rw [hr]
    cases m
    simp [extD]

/-- **The control for the Bézout pair (open question 1, the lead).** If `f` has a double root at
`0` (`f(0) = f′(0) = 0`), no Bézout pair exists, so no prime is good and **every** non-torsion
certificate fails `checkK5`. -/
lemma checkK5_false_of_double_root (inp : TorInput5) (f : PQ) (hf : superF inp.C = some f)
    (h0 : f.coeff 0 = 0) (h1 : f.coeff 1 = 0) (c : KCert5) : checkK5 inp c = false := by
  have hg : goodRed5 c.p inp.C.n f c.gw = false := by
    by_contra h
    rw [Bool.not_eq_false] at h
    have hb := congrArg (fun P => P.coeff 0) (bezout_toPoly (bezout_of_goodRed5 h))
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_derivative,
      Polynomial.coeff_one_zero] at hb
    rw [CPolynomial.coeff_toPoly] at h0 h1
    simp [h0, h1] at hb
  simp only [checkK5, hf, hg, Bool.and_false, Bool.false_and]

end Sanity

/-! ## Statements -/

section Reduction

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **F-S1 (C4), `ℓ(dĀ) = 1` at full rank.** At a good prime, at a rational non-branch point
`A = (x_A, y_A)` (`x_A` `p`-integral, `y_A` a `p`-unit) where the reduced Taylor matrix has full
rank `d` (`leftInvP`, check (ii)): an effective divisor on `C̄` linearly equivalent to `dĀ` is
`dĀ`. -/
theorem eq_dA_of_linEq (n : ℕ) (f : PQ) (gw : GoodW) (hp : goodRed5 p n f gw = true)
    (hgcd : Nat.gcd n f.natDegree = 1) (xA yA : ℚ)
    (hA : yA ^ n = (CompPoly.CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true)
    (hy : pUnit p yA = true) (d : ℕ) (hd : 1 ≤ d) (L : List (List ℚ))
    (hL : leftInvP p L (taylorM n f xA yA d) d = true) (E : PtK 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)
    (hlin : LinEqK n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) E
      ((d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1)) :
    E = (d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1 := by
  sorry

end Reduction

/-- **F-S2 (C5), C5-S1 under W's statement.** C5-S1's hypotheses, `f` squarefree (a Bézout pair;
v1 finding: without it no prime is good), and W's statement at every good prime with `x_A`
`p`-integral and `y_A` a `p`-unit ⇒ the run on the enumeration producer answers. -/
theorem rischG5_total_enum_of_W (dec : ℕ → Option (KCert5 ⊕ TCert5))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5)
    [Fact (Irreducible inp.C.toPolyK)] (f : PQ) (hf : superF inp.C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hscope : inScope5 inp.C = true)
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true)
    (hdeg : degW inp.s inp.D = 0)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CompPoly.CPolynomial.toPoly f).eval xA)
    (hW : nonWeier5 inp.C.n f xA yA = true)
    (hWit : ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p inp.C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true →
      WitnessExt (p := p) inp.C f inp.B inp.mc inp.Bi inp.mci xA yA) :
    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by
  sorry

/-- **F-S3 (C5b), C5-S1's non-vacuity debt.** A surjective decoder exists. -/
theorem exists_surj_dec : ∃ dec : ℕ → Option (KCert5 ⊕ TCert5), ∀ c, ∃ k, dec k = some c := by
  sorry

end Risch.G5
```

## Appendix B: the tests (amendment F's part of `~/scratch/adr38f/Tests.lean`, verbatim; v1)

`Tests.lean` is `Test/Adr38CTests.lean` (on `main`, from its second line) followed by this section.

```lean
/-! # ADR 0038 amendment F tests (v1): F-D1 `enumProd`, F-D2 `degW` on amendment C's data
(amendment C's draft tests for C5-D1, C5-D2, verbatim apart from the namespace). -/

namespace Risch.G5

open Risch.GC CompPoly

/-! ## F-D2: `degW` -/

#guard degW S_e31 iE6.D == 0 && degW S_e31 iE3.D == 0 && degW S_e31 iInf.D == 0
#guard degW S_e31 ⟨[[0, 0], [1, 0]], [0]⟩ == 1 && degW S_e31 ⟨[[0, 0], [0, 0]], [1]⟩ == 1
#guard degW (repS S_e31 r48) iE6.D == 0
-- `degW` weights each place by `deg μ` at infinity too: a synthetic (unchecked) support with a
-- degree-2 witness at infinity
#guard degW ⟨[], ⟨pX, [{ PW_e31_uinf with μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)] }], []⟩⟩ ⟨[], [1]⟩ == 2

/-! ## F-D1: the enumeration producer on a toy decoder (a lawful partial decoder) -/

def toyCodes : List (KCert5 ⊕ TCert5) :=
  [.inr ⟨24, [], PC_h4, default⟩, .inr ⟨24, [], PC_h4, r48⟩, .inl { cPA with m := 0 }, .inl cPA]
def toyDec (k : ℕ) : Option (KCert5 ⊕ TCert5) := toyCodes[k]?
#guard tag (rischG5 (enumProd toyDec 1) iE6 ⟨3⟩) == "noCertificate/3"
#guard tag (rischG5 (enumProd toyDec 2) iE6 ⟨3⟩) == "torsion/24"
#guard tag (rischG5 (enumProd toyDec 4) iPA ⟨6⟩) == "noCertificate/6"
#guard tag (rischG5 (enumProd toyDec 3) iPA ⟨7⟩) == "noCertificate/7"
#guard tag (rischG5 (enumProd toyDec 4) iPA ⟨7⟩) == "nonTorsion/7/1"
#guard (enumProd toyDec 1 iE6 0).isNone && (enumProd toyDec 4 iPA 6).isNone
#guard match enumProd toyDec 4 iPA 7 with | some (.inl c) => c.m == 1 | _ => false
-- the first passing code wins: the honest `24·D` certificate behind a refused one
#guard match enumProd toyDec 2 iE6 5 with | some (.inr t) => t.rep.fin.length == 2 | _ => false
-- two passing codes: the first one wins (`24·D` before `18·D`; review of order, M5)
def twoDec (k : ℕ) : Option (KCert5 ⊕ TCert5) :=
  [Sum.inr (⟨24, [], PC_h4, r48⟩ : TCert5), Sum.inr (⟨18, [], PC_h3, default⟩ : TCert5)][k]?
#guard checkTor5 iE6 ⟨24, [], PC_h4, r48⟩ && checkTor5 iE6 ⟨18, [], PC_h3, default⟩
#guard tag (rischG5 (enumProd twoDec 2) iE6 ⟨0⟩) == "torsion/24"

/-! ## The Bézout pair (open question 1): `f` with a repeated factor -/

-- `y² = x²·(x³ + x + 1)`: in scope (`gcd(2, 5) = 1`, genus 2 by the formula), `f(0) = f′(0) = 0`
def fRep : PQ := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]
def C_rep : Curve := ⟨2, [-fRep, 0]⟩
#guard inScope5 C_rep && superF C_rep == some fRep
#guard fRep.coeff 0 == 0 && fRep.coeff 1 == 0 && fRep.natDegree == 5
-- no prime is good for any Bézout candidate, e.g. these
#guard !goodRed5 7 2 fRep default && !goodRed5 11 2 fRep ⟨1, 1⟩
theorem hsF : superF C_rep = some fRep := by decide +kernel
theorem h0R : fRep.coeff 0 = 0 := by decide +kernel
theorem h1R : fRep.coeff 1 = 0 := by decide +kernel
-- every non-torsion certificate fails on `C_rep`, whatever the rest of the input
example (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (D : Mults)
    (c : KCert5) : checkK5 ⟨C_rep, B, mc, Bi, mci, s, D⟩ c = false :=
  checkK5_false_of_double_root _ fRep hsF h0R h1R c

end Risch.G5
```

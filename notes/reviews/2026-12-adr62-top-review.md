# Review note: ADR 0062 §2.17–2.18 (milestone 4's top-level statements), 2026-12-08

An independent review of milestone 4's top-level statements (branch `adr62-m4` at `649e5bfe`: ADR 0062
§2.17–§2.18, `Risch/AlgC/M4/TopDefs.lean`, `Risch/AlgC/M4/Top.lean`). The lead requested it, and it ran as a
top-level session. For a top-level review the report file is the canonical copy (CLAUDE.md rule 10).
`~/scratch/review-adr62-top/REPORT.md` (sha256 `0f75db1132aff2caa5570e8fcbfac8e99c0a59f6d818ef4861e144977a7cb727`) is copied below verbatim, between the two `---`
separators. The lead's brief asked this session to write this note itself and commit it on branch
`adr62-top-review`; how each finding is resolved is left to the ADR's author. No statement was edited.

---
# Independent review: ADR 0062 §2.17–2.18, milestone 4's top-level statements

**Reviewer:** an independent top-level review session, 2026-12-08. I did not write ADR 0062 or these statements.
**Reviewed:** branch `adr62-m4` at `649e5bfe`: `Risch/AlgC/M4/TopDefs.lean` (M4-D12 to M4-D30),
`Risch/AlgC/M4/Top.lean` (`pkPrime`, `primeSearch_cofinite`, B1–B4), and ADR 0062 §2.17–§2.18, against the
mathematics of §1.1, §2.1, §2.1a, §2.2 (Lemma 8), §2.5–§2.7 and §2.12.
**Also read, for the comparison with milestone 3:** `kprime5_ofR3` (`Risch/AlgC/M3/TorK3a.lean`),
`torsion_iff_red_bK3` (`TorTexts3.lean`), `completeOn_M3` and `integrateM3` (`CompleteM3.lean`, `RunK1.lean`),
`S3` and `S3_of_S2` (`Scope.lean`, `Norm.lean`), `CompleteOn2` and `S2` (`M2/RB/Answer.lean`),
`AlgInput.Valid` and `AlgRefuse.Meaning` (`AlgC/Spec.lean`), and the library definitions the statements use
(`Curve.toPoly`, `Place.val`, `PrincipalRel`, `DegOnePrime`, `Realizes`, `DegOnePrimeSystem`, `pIntK`, `pUnitK`,
`leftInvPK`, `detK`, `redPolyσ`, `redP`, `InRK`, `evKσ`, and M4-D1 to M4-D11).
**Method:** reading only. I compiled no Lean and ran none of §2.18's checks. The one thing I ran: a script
confirming that §2.17's two `lean` blocks are byte-identical to the two files (both identical). Every claim
below that a statement is true or false is argued, not machine-checked. I changed no statement.

Severity scale (from the brief): **error** (a false statement), **gap**, **unclear**, **minor**.

## Summary

- **T1 (`pkPrime`) says what Theorem PK′ over `k` says.** Each of H1–H10, the setting and the conclusion is
  stated faithfully (table below). I found no hypothesis that is too weak, none that can never hold, and no
  empty quantifier. One hypothesis is stronger than the proof needs (`hK`, M1) and one is redundant (`hd`, M2).
- **`ClassP` and `S4` are faithful to §1.1.** But `completeOn_M4 : CompleteOn2 S4 integrateM4` is **not** the
  same shape as milestone 3's headline in one respect: `S3` contains `S2` (proved, M3-S0c `S3_of_S2`), and `S4`
  does not contain `S3` (G1).
- **One internal statement is false as written:** B2 (`checkI_inDisc`) lacks H5 (E1). T1 itself has H5.
- **The definitions' sanity tests are incomplete and none is in the repo** (G2): eight of the top-level
  definitions have no test, and no Lean instance shows T1's hypotheses can hold together.

Counts: 1 error (internal statement), 2 gaps, 2 unclear, 7 minor.

## H1–H10, the setting and the conclusion of T1, one by one

| item | §2.1 | Lean (`pkPrime`) | verdict |
|---|---|---|---|
| base field | `k` algebraic over ℚ with an embedding `σ : k → ℚ_p` | `hK`, `R`, `σ`, `hR : R.Realizes σ` | faithful; as `kprime5_ofR3`, except `hK` (M1) |
| `F`, `K = Frac R` | monic in `y`, irreducible | `C.toPoly` (monic by construction), `[Fact (Irreducible C.toPolyK)]` | faithful. The `Fact` follows from H4, so it excludes nothing |
| H1 | `deg_y F = deg F = n ≥ 3`, `F` `p`-integral | `ClassPShape C` (`3 ≤ n`, `n` lower coefficients, every monomial `xʲyⁱ` has `i + j ≤ n`), `BivIntK R C.toPoly` | faithful. `deg F = n` because `yⁿ` is present |
| H2 | `F_n(1, Y)` squarefree | `(topF C.n C.toPoly).Separable` | faithful: `topF` reads `[xⁿ⁻ⁱyⁱ]F`, is monic of degree `n`, and separable = squarefree in characteristic 0, over `K` or `K̄` |
| H3 | `p` odd | `R.p ≠ 2` | faithful |
| H4 | `F̄` smooth projective over `𝔽̄_p`, including at infinity | `SmoothProjP C.n (redBivσ σ C.toPoly)` over `𝓀[ℚ̄_p]` | faithful. Affine part: `F̄ = 0` implies `F̄_x ≠ 0` or `F̄_y ≠ 0`. At `(1:β:0)`: in the chart `X = 1` the curve is `Σ_k F_k(1, y)·z^{n−k}`, with partials `F_n′(1, β)` and `F_{n−1}(1, β)` at `z = 0`, which is what `topF`/`subTopF` read. `(0:1:0)` is off the curve (monic). "Or", not "and", at infinity is right: §2.9 says `F̄_n` need not be squarefree. See M3 |
| H5 | `x_A, y_A` `p`-integral | `hxA`, `hyA` | faithful |
| `A ∈ C(k)` | | `hA : evalAt C.toPoly xA yA = 0`; `vA` with `IsPlaceAt C vA xA yA` | faithful. `vA` exists by `hA`, and is unique because `F_y(A) ≠ 0` (from `hchart` and `hR`), so `A` is a regular point (M4) |
| H6 | `F(x_A, y)` squarefree | `(fibre C xA).Separable` | faithful |
| H7 | every point of `E` is affine and reduces to `Ā` | `hE0`, `hEaff`, `hix`, `hiy` | faithful, through Lemma 8 and its converse. `normCoord` is `Π_v charpoly_{κ(v)/K}(c̄)^{E(v)}`, whose roots are `c(P)` over the `K̄`-points of `E` with multiplicity; it is a function of `E` (rule 9c). `CheckI` also forces `deg E = d` (`u` is monic and `res 1 = 1` under `hR`), which §2.1 assumes |
| H8 | `E ≠ d·A` | `hDA` | faithful |
| H9 | the `g × d` Taylor matrix has rank `d` mod `p` | `hL : leftInvPK R L (taylorP C xA yA d) d` | faithful. `holoIdxP` lists the `g` pairs `i + j ≤ n − 3`; `taylorEntry … i j k` is the coefficient of `sᵏ` in `xⁱyʲ/F_y` on A's branch, `k < d`; `leftInvPK` checks `L·M ≡ I_d`, all entries `p`-integral, which is rank `d` mod `p`. Same shape as `kprime5_ofR3`'s `hL`. `branchA` is a choice, unique because `F_y(A) ≠ 0` |
| H10 | `F̄_y(Ā) ≠ 0` | `hchart : pUnitK R (evalAt (derivative C.toPoly) xA yA)` | faithful (`derivative` of the outer variable is `∂/∂y`) |
| conclusion | `N·X` is not principal over `k`, `N ≥ 1` | `¬ ∃ a, PrincipalRel C (N • (E − d • single (.inl vA) 1)) 0 a` | faithful, and it is `torsion_iff_red_bK3`'s form. `kprime5_ofR3` writes the same thing with `∃ Y, ⇑Y = N * wdivFun …` |

**Compared with `kprime5_ofR3`.** The same shape where it should be: `R`, `σ`, `hR`; `hd`; `hDA`; `hL` with
`leftInvPK`; `N`, `hN`; the conclusion. The differences are the intended ones:
- no `p ≡ 1 (mod n)` and no unit leading coefficient (`goodRed5K`): class P has neither;
- `hchart` replaces `pUnitK R yA`;
- `E` is a `Divisor` with `Prop` hypotheses (`normCoord`, `CheckI`), where milestone 3 has a witness (`c.E`) with
  Boolean checks (`checkMults`, `discAllK`). That is the stronger, witness-free statement, and P2's checker lemma
  composes with it (§2.17 decision 3). I agree with it.

## Findings

### E1 (error; internal statement B2). `checkI_inDisc` is false without H5

**Location:** `Top.lean`, `checkI_inDisc` (M4-B2).
**The issue.** The statement has no `pIntK R xA` or `pIntK R yA`. `Realizes` constrains `R.res` only on
`σ`-integral elements (`res_eq` takes `‖σ a‖ ≤ 1`), so `R.res xA` is arbitrary when `xA` is not integral, and
`CheckI R u xA d` then compares `ū` with an arbitrary residue.
**Counterexample (argued, not compiled).** `K = ℚ`, any prime `p`, `C : y³ = x³ + x` (irreducible by Eisenstein at
`x`), `v` the place of the regular point `(0, 0)`, `E = single (.inl v) 1`, `d = 1`, `xA = 1/p`, `yA = 0`, and `R`
the usual reduction with `R.res a := 0` for non-integral `a` (it realizes `ℚ → ℚ_p`). Then both coordinate norms
are `T`, both `CheckI` hold (`T = (T − R.res (1/p))¹`), `(0, 0)` is over `v`, and the conclusion asks
`‖0 − 1/p‖ = p < 1`.
**Suggested fix.** Add `(hxA : pIntK R xA = true) (hyA : pIntK R yA = true)`. T1 already has both, so T1 is not
affected. Then add this as a row of the statement check's negative control (B2 without H5).

### G1 (gap). `S4` does not contain `S3`: T2 is not milestone 3's shape

**Location:** `TopDefs.lean`, `S4` (M4-D27′); §2.17 T2.
**The issue.** §2.17 calls `completeOn_M4 : CompleteOn2 S4 integrateM4` "milestone 3's form". Milestone 3's
headline is cumulative: `S3` contains `S2` (`S3_of_S2`, M3-S0c), and `integrateM3` runs `integrateM2` first. `S4`
is class P alone. `y² = x³ + 1` is in `S2` and `S3` and not in `S4` (`ClassPShape` needs `3 ≤ n`, and
`deg F = 3 ≠ deg_y F`). So `CompleteOn2 S4 integrateM4`:
- does not imply `completeOn_M3`'s totality for `integrateM4`: a run that refuses every K1 input outside class P
  satisfies it (`total` says nothing there, and `.outOfScope`'s meaning `¬ S4 inp` is true);
- conversely, a cumulative `integrateM4` is fine, but nothing states that it is one.
**Suggested fix.** Either `S4 inp := S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0)` with `S4_of_S3` as M3-S0c's
analogue (one headline, milestone 3's shape), or keep `S4` as class P alone and state the headline as two
theorems about the same run, `CompleteOn2 S3 integrateM4` and `CompleteOn2 S4 integrateM4` (both can hold for a
cumulative run: `.outOfScope` is then returned only outside both scopes). This is the lead's choice, and it
should be made before `S4` is signed off.

### G2 (gap). The top-level definitions' sanity tests, and non-vacuity

**Location:** §2.18, "Sanity tests", "Degenerate settings".
**The issue.**
- §2.18 lists as not yet tested: `ClassPShape`, `charpolyAt`, `normCoord`, `IsPlaceAt`, `branchA`, `taylorEntry`,
  `CheckI`, `resPoly`. So the definitions that carry H1, H7 and H9 have no test, and the tests that exist are in
  scratch (`top/TopTests.lean`), not in `Test/` (CLAUDE.md, "Definitions need human sign-off").
- The degenerate rows are "argued only" (checklist item 2 asks for machine-checked rows where feasible).
- No Lean instance shows that T1's hypotheses hold together. The spike's passing cases show it mathematically;
  the Lean reading of H7 and H9 on one real curve is what is untested.
**Suggested fix.** Before sign-off, in `Test/` (narrow imports), at least statement-level lemmas that need no
computed place:
- `branchA`'s specification and uniqueness when `F_y(A) ≠ 0`; `taylorEntry … 0 0 0 = 1/F_y(A)`;
- `IsPlaceAt` is satisfied by exactly one place when `F(A) = 0` and `F_y(A) ≠ 0`;
- `charpolyAt` is monic of degree `[κ(v) : K]`, and equals `T − c(A)` at a rational place; `normCoord C 0 c = 1`;
  `normCoord` of `d • single vA` is `(T − c(A))ᵈ`;
- `CheckI` and `resPoly` at `K = ℚ` with the library's `ℚ` prime: one accepted and one rejected polynomial;
- `ClassPShape` accepts the Fermat cubic and rejects `y³ = x⁴ + 1` and `n = 2`.
One full instance of T1's hypotheses (non-vacuity) can wait for P2's computed places, but it should be recorded
as owed, with the stand-in rule (checklist item 6).

### U1 (unclear). `ClassP` is a noncomputable `Prop`; `S3` is a Boolean test

**Location:** `TopDefs.lean`, `ClassP` (M4-D27).
**The issue.** `S3` is `kumIn inp.C = true`. `ClassP` quantifies over points of `ℚ̄`. It is a predicate on the
input alone (R1), and it is the right mathematical definition. But `CompleteOn2.refused_meaning` makes
`.outOfScope` mean `¬ S4 inp`, so the run must prove non-membership: a singular point of the closure, or
`F_n` not squarefree, or the wrong shape. §2.17 mentions only P1's certificate for smoothness.
**Suggested fix.** Say in §2.17 that P1 owes a decision procedure with checked answers in both directions
(a Nullstellensatz certificate for "smooth"; for "not smooth", for example a nontrivial gcd or a vanishing
resultant), or a computable `classP : Curve → Bool` with `classP C = true ↔ ClassP C`.

### U2 (unclear). What signing off `S4` commits the run to

**Location:** §2.17 T2; §1.2 item 1; §2.12 (c).
**The issue.** `total` on `S4` has no condition on rational points or on residues. So `integrateM4` must answer
on class P curves with no `ℚ`-point satisfying H6 that is not a Weierstrass point (§2.12 (c)'s "completeness
boundary"; base points over an extension, as milestone 3's `tora_K`), and on every residue field (§1.2 item 1:
"the R-B path refuses until P7"). Both are consistent with decision (A′), but §2.17 does not say so.
**Suggested fix.** One sentence in §2.17: `completeOn_M4` is claimed only for the final run (P8), no interim run
satisfies `total` on `S4`, and base points over extensions are in scope.

### Minor

- **M1 (`hK`; §2.17 decision 5).** `hK : Algebra.IsAlgebraic ℚ K` makes T1 weaker than it need be. `kprime5_ofR3`
  has no such hypothesis; `hK` belongs to the consumer `torsion_iff_red_bK3`. §2.1a's transfer uses only `σ`
  (`𝒪_σ` is a DVR with residue field `𝔽_p` for any subfield of `ℚ_p`, and `σ` extends to `K̄ → ℂ_p` for any `K`).
  Suggested: drop it from T1, for the same shape as milestone 3's Theorem K′.
- **M2 (`hd`).** `1 ≤ d` follows from the other hypotheses: at `d = 0`, `CheckI` forces `normCoord = 1`, so `E = 0`
  (with `hE0`, `hEaff`), against `hDA`. Harmless, and `kprime5_ofR3` has it too. Keep.
- **M3 (`SmoothProjP`).** It quantifies over points of `L` itself, and reads `n` as the total degree with `yⁿ`
  present. Every use is at an algebraically closed field with `ClassPShape`, so the statements are right; the
  definition alone is weaker than its docstring ("is smooth"). Suggested: say "at `L`-points; `L` algebraically
  closed and `deg F = n` at every use" in the docstring, or add `[IsAlgClosed L]`.
- **M4 (`IsPlaceAt`).** At a singular point of the affine curve over `K`, several places can satisfy it. In T1
  that cannot happen (`F_y(A) ≠ 0`). The uniqueness lemma should be one of G2's tests, since `hDA` and the
  conclusion read `vA`.
- **M5 (C2, `primeSearch_cofinite`).** Faithful to §2.12 (c): every prime-dependent hypothesis of T1 is in the
  conclusion (H3, H1's integrality, H4, H5, H10) with `det M_g` a unit. I believe it is true as stated (`isInt 0`
  comes from `realizes`; the rest from `cofinite` and `gt`). Two remarks: `[NumberField K]` is not used by the
  statement once `S` is given (it scopes the statement, as §2.1a asks); and the consumer needs
  `∀ d ≤ g, ∃ L, leftInvPK R L (taylorP … d) d` (milestone 3's `hL`), so the bridge "`det M_g` a unit implies a
  left inverse for every `d ≤ g`" should be in §2.11's list.
- **M6 (B1, B3, B4).** I found nothing wrong in them; they are internal and I read them once only.
- **M7 (housekeeping).** `TopDefs.lean`'s header says "M4-D12 to M4-D27"; the file goes to M4-D30. `Risch.lean`
  on `adr62-m4` imports `Top.lean` and `L6.lean`, which contain `sorry`, so the branch cannot merge as it is
  (rule 2); the ADR says it is a draft.

**On §2.17 decision 2** (H2, H4, H6 as Mathlib `Prop`s): keep the `Prop`s in T1. They are the mathematical
hypotheses, they carry no witness, and P1's lemmas (certificate passes implies the `Prop`) compose with T1
without restating it.

## Verdict

- **`pkPrime` (T1):** the Lean says what Theorem PK′ over `k` says. I have no objection to signing off its text
  and M4-D12 to M4-D26, with M1 decided (decision 5) and G2's tests added first or recorded as owed.
- **`ClassP`:** faithful to §1.1. No objection, with U1 answered in the ADR.
- **`S4` and `completeOn_M4`'s statement:** not yet. G1 needs the lead's decision (cumulative scope or not), and
  U2 a sentence.
- **B2:** fix E1 before any proof starts from it. It does not affect T1's text.
---

# S2b spike: the exp integrality lemma over `K₀` (2026-11-23)

Requested by the lead (2026-11-23): a paper proof of the integrality lemma over `K₀` (ADR 0051
decision 4, "new mathematics, small"), its exact Lean dependencies (what the repository has, what
Mathlib lacks), and how it interacts with the tower builder's conditional completeness (SF versus
the independence hypothesis). Timebox: a couple of hours. Scratch only; no repository file changed.

Files: `~/scratch/s2b-int/IntK.lean` (Lemma II, proved, 122 lines). It was compiled in `wt-tb`
(main at `bff96877`) with `lake env lean` under the 16 GB scope: exit 0, no warnings.
`#print axioms` on `noPosIntRoot_iff` and `eval_eq_zero_iff` gives `[propext, Classical.choice,
Quot.sound]`.

## 1. Where integrality is used on the exp path (read on `origin/main` f6482579)

The exp oracles use integrality at three places. Only one of them is incomplete over `K₀`.

| site | what it decides | over `K₀` |
|---|---|---|
| `stripG` (`Exp/OracleCore.lean:46`): residues of `α = Dz/z` are integers | `readMonic` of the RT resultant in `ℚ[y]`, roots with denominator 1 | **Already field-generic.** `stripG_of_logDeriv`/`stripG_not` (`Exp/Spec/OracleC.lean:670,767`) need only `ToRatLawful K`. The integrality fact is `model_rt_int`: the monic resultant of a logarithmic derivative is `∏(y − e)` with `e ∈ ℤ`, for any constant field. |
| `candG`/`intOfG` (`OracleCore.lean:40,76`): `m ∈ ℤ` in `α = m·η + Dv/v` | `intOfG s`: `none` (`s` is not an integer) gives "no solution" | **Already generic**, given a lawful reader (`intOfG_sound`, `intOfG_int`, `Exp/Spec/OracleAB.lean:219,233`). |
| the weak normalizer (`WeakNormEvX`, `Exp/PolyStages.lean`; P8's `NoPosIntRootEv`, `Rde/Basic.lean`): no positive integer residue | the witness `r₀ : Poly ℚ` with `r₀ = A·r + B·κ_D r` and `noPosIntRootX r₀` | **Incomplete over `K₀`.** The type `ℚ[z]` is the problem: see the counterexample below. |

**The missing piece for the first two sites is a lawful `ℚ`-reader on `LvlK K₀ n`.** The `K₀` run
today installs `dumToRat` (always `none`; `Const/TotalK.lean:188`). That reader is sound but not
complete, so `stripG` would answer "not a logarithmic derivative" on every non-trivial pole.
`ConstSpan` gives one: `c ∈ ℚ` iff `frame [1, c] c = q • frame [1, c] 1` for some `q`. Read `q` off a
coordinate where `frame [1,c] 1 ≠ 0`, then compare vectors. It is sound by `frame_inj` on the
combination `c − q·1` and complete by `frame_lin`. It lifts to every level through
`fracToConst_lawful`/`toRatLawful_frac` (both exist).

**Counterexample to the `ℚ[z]` witness over `K₀`.** Take a simple normal pole whose residue is a
parameter `c₁ ∈ FQ k`. The squarefree resultant's constant part is
`g = gcd(r, κ_D r) = z − c₁ ∈ K₀[z]`. Then `(r, κ_D r) ∩ ℚ[z] = (z − c₁)·k[z] ∩ ℚ[z] = 0`, because
`c₁` is transcendental over `ℚ`. So no `r₀ ≠ 0` exists, `NoPosIntRootQ` fails, and the driver takes
`err` (`weakNorm_total_*`'s exit), although `c₁` is visibly not a positive integer. In the code, the
witness's `r₀ := (readMonic gk.g).getD 1` fails on `gk.g = z − c₁`.
`good_and_check`'s `hsome` (`WeakNormTotal.lean:278–345`) is exactly "every constant is read into
`ℚ`", which is false over `K₀`. This is the stage comparison's risk 2: "a non-integer coefficient
of the monic resultant is read by `ConstSpan`'s frame".

## 2. Paper proof

**Setting.**
- `K₀` is a characteristic-0 field with `ConstSpan` (D1: per finite family `F`, a `ℚ`-linear map
  `frame F : K₀ → ℚ^w`, injective on `F`'s `ℚ`-span).
- `ι : K₀ →+* k` embeds it in a differential field `k`.
- `κ_D` is the coefficient-wise derivation on `k[z]`.

**Lemma I (exists: `model_rt_int`).** If `α = Dz/z` with normal denominator `D`, the monic
`res_t(D, A − y·DD)` is `∏(y − eᵢ)` with `eᵢ ∈ ℤ`. Proof: the residues are the orders of `z`. No
hypothesis on the constants.

**Lemma II (new; proved, `IntK.lean`).** Let `g = Σᵢ aᵢ zⁱ ∈ K₀[z]` and let `F = (a₀, …, a_d)`.
The coordinate polynomials are `g_j = Σᵢ frame F (aᵢ) j · zⁱ ∈ ℚ[z]`. Then:
- (a) for every `q ∈ ℚ`: `g(q) = 0 ⇔ ∀ j, g_j(q) = 0`;
- (b) `g ≠ 0 ⇔ ∃ j, g_j ≠ 0`;
- (c) hence "`g ≠ 0` and no positive integer root" is equivalent to "some `g_j ≠ 0`, and every
  `n ≥ 1` has some `j` with `g_j(n) ≠ 0`".

Proof.
- (a) `g(q) = Σᵢ qⁱ·aᵢ` is a `ℚ`-combination of `F`. By `frame_lin`,
  `frame F (g(q)) j = Σᵢ qⁱ·frame F (aᵢ) j = g_j(q)`. For (⇒), `frame F 0 = 0` (`frame_lin` with
  zero coefficients). For (⇐), `frame_inj`.
- (b) For (⇒), let `aᵢ ≠ 0`. `aᵢ` is the indicator combination of `F`, so `frame_inj` gives
  `frame F aᵢ ≠ 0`. Some coordinate `j` is nonzero, and it is the `zⁱ` coefficient of `g_j`.
  (⇐) is immediate.

So the decision is over `ℚ` and exact. The common positive integer roots of the `g_j` are the
positive integer roots of `gcd_ℚ(g_j)`, so today's `noPosIntRootX`, or `factorQ` per known-debt
entry 1, applies unchanged.

**Lemma III (exists: `mapCoeffs_eq_zero_of_gcd`, `WeakNormTotal.lean:135`).** Let `r ∈ k[z]` be
squarefree and `g` the monic `gcd(r, κ_D r)`. Then `κ_D g = 0`, so `g`'s coefficients are
constants.

Proof: write `r = g·h` with `gcd(g, h) = 1`. From `g | κ_D r = κ_D g·h + g·κ_D h` we get
`g | κ_D g`, and `deg κ_D g < deg g`.

If `Const(k) = ι(K₀)`, then `g ∈ ι(K₀)[z]`, and it is read by `readMonicK` along a lawful
`ToConst` (`lvlToConst_lawful`, which exists).

**Lemma IV (re-typed; soundness, any witness).** Suppose `r₀ ∈ K₀[z]`, `A, B ∈ k[z]`,
`ι(r₀) = A·r + B·κ_D r`, and `r₀` has no positive integer root (decided by Lemma II (c)). Then
`r` has no positive integer root.

Proof: P8's `NoPosIntRootEv.sound` with `algebraMap ℚ k` replaced by `ι`.
1. A root `n` of `r` is a root of `κ_D r`, since `n` is a constant (`deriv_aeval_eq`).
2. So `ι(r₀(n)) = 0`.
3. Since `ι` is injective, `r₀(n) = 0`, a contradiction.

**No hypothesis on the constants. Rule 9c holds:** `r₀`, `A` and `B` are witnesses, and the
check recomputes `r` from `f`.

**Theorem (integrality over `K₀`; completeness of the weak-normality check).** Let `r` be
squarefree and nonzero with `Const(k) = ι(K₀)`. Take `r₀ := readMonicK(gcd(r, κ_D r))` with its
Bézout pair. Then the check passes iff `r` has no positive integer root.

Proof:
- (⇐) Lemma IV.
- (⇒) Lemma III gives `ι(r₀) = g | r`. A positive integer root of `r₀` is then one of `r`.

Over `ℚ` (`K₀ = ℚ`, the frame being the identity coordinate), this is today's statement:
conservativity holds by `ofConstCoords_frame`.

## 3. Lean dependencies

**In the repository (`origin/main`), reused as is:**
- `ConstSpan` with `frame_lin` and `frame_inj` (`Const/Span.lean`);
- `instConstSpan : ConstSpan (FQ k)` (`FF/Span.lean:1132`) and `ConstSpan (QT k)` (`Const/QT.lean:38`);
- `readMonicK`, `ToConstLawful`, `lvlToConst_lawful`, `fracToConst_lawful` (`Const/Reader.lean`);
- `toRatLawful_frac` (`Const/Lawful.lean`);
- `model_rt_int`, `stripG_of_logDeriv`, `stripG_not` (generic in `K`);
- `intOfG_sound`, `intOfG_int`;
- `mapCoeffs_eq_zero_of_gcd`;
- `noPosIntRootX_iff`, `Rde.cauchyBound`, `natRoot_lt_sumBound`.

**In the repository, re-typed (`ℚ ↦ K₀`; in-place churn under decision 1):**
- `NoPosIntRootEv` and `.sound` (`Rde/Basic.lean`): `r₀ : K₀[X]` along `ι`;
- `WeakNormEvX.r₀ : Poly K₀`, `check`, `check_map`, `pm_toK` (`Exp/PolyStages.lean`);
- `readMonic_of_const` → `readMonicK` with `ToConstLawful`;
- `good_and_check`'s `hsome` becomes "every constant is read into `K₀`", which is no new constants
  over `K₀` at the level (`WeakNormTotal.lean`);
- `Good.root`/`Good.residue` with `K₀` residues.

**New:**

| item | content | raw lines |
|---|---|---|
| N1 | `spanToRat : K₀ → Option ℚ` from the frame, and its lawfulness; the level reader `lvlToRatK` and its lawfulness | 80–150 |
| N2 | Lemma II (proved in scratch: 122 lines with the corollary) plus the executable `noPosIntRootK` over `Poly K₀` and its `iff` | 150–250 |
| N3 | Lemma IV (`NoPosIntRootEvK.sound`) | 40–80 |
| N4 | the completeness theorem's `K₀` form (the `hsome` replacement threaded through `good_and_check`) | 100–300 |
| | **total** | **370–780** |

This exceeds the stage comparison's "integrality 200–500". The excess is N1 and N4, which that
estimate counted as churn. It fits inside ADR 0051's in-place range: no change to the estimate's
bounds.

**Mathlib lacks nothing for this lemma.** The scratch proof uses only:
- `Polynomial.eval_eq_sum_range`;
- `Fin.sum_univ_eq_sum_range`;
- `Polynomial.eval_finsetSum`;
- `Polynomial.finsetSum_coeff`;
- `coeff_C_mul`, `coeff_X_pow`;
- `coeff_eq_zero_of_natDegree_lt`.

All of these compiled on the pinned Mathlib. (`eval_finset_sum` and `finset_sum_coeff` are
deprecated there; use the `finsetSum` names.)

**Runtime note.** `FQ k`'s frame works by independence tests (F-D7). Each `noPosIntRootK` call
frames the resultant's coefficient family once. The family is small (at most the number of poles
plus 1), but it is a new cost per exp level. Measure it in R2's set.

## 4. Interaction with the tower builder's conditional completeness

**S2b inherits the same split, and adds no new hypothesis and no new class of conditional answer.**

1. **The lemma is formal and unconditional.** Every hypothesis concerns the formal tower over
   `K₀ = FQ(k+J)`:
   - the frame (`ConstSpan (FQ (k+J))`, which exists);
   - the lawful readers (N1 and the existing ones);
   - `Const(LvlK K₀ n) = K₀`, which holds by regularity of the built tower: the builder's checked
     `ResultC`, plus S2b's own exp-step model obligation (Thm 5.1.2 over `K₀`, already in S2b's
     scope as "the model and realizations at exp steps").

   None of these mentions the ledger symbols' realized values, so the integrality decisions hold in
   `FQ(k+J)` whether the entry is SF or conditional.
2. **The split enters at transfer to the realized constants.** A "no" over `K₀` is a statement
   about the formal field. These are: a residue not an integer, no positive integer root, `m ∉ ℤ`,
   and ultimately `notElementary`. Each transfers to the realization (symbols ↦ `log 2`, `e^{1/2}`,
   …) only if `ℚ(c, t_ledger) →` realized constants is injective.
   - **SF entries:** no ledger symbol is in the run, so `K₀ = FQ k` with generic parameters. The
     map is injective, and the answer is unconditional.
   - **Conditional entries:** the hypothesis `IndepRun` (algebraic independence of the ledger
     symbols over `ℚ(c)`) gives injectivity, so the answer is conditional on the same hypothesis.

   "Yes" answers (integer residues found, a checked integral) are equalities. They transfer under
   any differential homomorphism, so they are unconditional on both kinds of entry.
3. **What integrality actually uses is weaker.** The "no" side of Lemma II needs only `ℚ`-linear
   independence of the realized frame family: finitely many monomials in the symbols, given by
   `frame_inj` on the realization. That is weaker than `IndepRun`.

   I do not propose exploiting it. Monomials of degree ≥ 2 in logarithms need open algebraic
   independence facts, e.g. that `log 2` and `log 3` are algebraically independent. Even the
   linear case `{1, log p₁, …}` needs a Hermite/Lindemann-type transcendence input, which is not in
   the repository; its Mathlib status is unverified.

   So, as in ADR 0055 v2: SF ⇒ unconditional; otherwise the answer is conditional on `IndepRun`.
4. **Measurement hook.** On ADR 0055's sample, 156 of 158 builds are SF and 2 are conditional (both
   abs). With the same sample, S2b's unconditional and conditional counts are the builder's: the
   integrality lemma moves no entry between them. S2b's draft can state its meaning theorem as
   ADR 0055's `ResultC.Hyp`'s `(SFrun ∨ IndepRun)` disjunct, carried through unchanged.

## 5. For the lead

- **Item for S2b's draft:**
  - integrality over `K₀` = N1–N4, 370–780 raw, with Lemma II already proved in scratch;
  - the `ℚ`-typed weak-normality witness (`r₀ : Poly ℚ`) must become `Poly K₀`. That is a type
    change to P8's `NoPosIntRootEv` and to `WeakNormEvX`; neither is a signed-off provenance body,
    but `NoPosIntRootEv` is P8 S26's stated witness;
  - the counterexample above becomes a permanent guard (residue `c₁`).
- **Not investigated (timebox):**
  - K1's `IsQLogForm` over `K₀` (ADR 0051 lists it separately);
  - `intLimFrom` (`P11b/Exec.lean:356`) was read but its proof was not checked. Its
    `toRat? c = none → .no` exit answers "is the limited integral's constant `c` an integer"
    (p.227's degree bound).
    - Over `K₀` it is correct given N1's lawful reader, because `c` is unique at a regular
      primitive level (`η₀` is not a derivative). A `c ∈ K₀ ∖ ℚ` is then never an integer.
    - Under today's `dumToRat` it would answer `.no` on every integer `c`. That is a completeness
      loss, not a soundness one. It is why ADR 0051 lists `intLimFrom`'s path in S2b's scope.
    - Same lemma family, no new mathematics.

## 6. Addendum: K1 (`IsQLogForm`) over `K₀`, scoped only (the next S2b item; not a proof)

What I read on `origin/main`:
- **What K1 is.** `IsQLogForm α := α = Dc + Σ qᵢ·Dhᵢ/hᵢ` with `qᵢ ∈ ℚ`. It is K1-D1, signed off
  2026-11-08, in `QLog/Basic.lean:26`.
- **What it serves.** K1 serves B1's decidedness on exp levels (never-`unknown`), not soundness.
  ADR 0039 M-1 put it outside S10 and into S2b: over `K₀`, `x^c` (`Db = c·x′/x`, `c ∉ ℚ`) is not of
  ℚ-log form.
- **Where it is used.** `QLog/` is 4,405 lines in 8 files. The hypothesis "constants are `ℚ`"
  (`∃ q : ℚ, a = q`) appears 11 times: Drv 1, Param 5, Residue 5. Examples are `ppR1_qlog`'s
  `hreg` and `qlog_log_descent`'s `hT`.

The natural generalization is `IsK₀LogForm`: coefficients in the constant field `K₀` instead of
`ℚ`.
- **It needs sign-off.** It is a new definition that a headline statement depends on (CLAUDE.md,
  "Definitions need human sign-off"), and K1-D1 is signed off.
- **It moves the residue argument.** The residue lemma (`exists_const_residue`) moves from
  "residues in `ℚ`" to "residues in `K₀`". That needs only that residues are constants, so it is
  probably easier, not harder.
- **It interacts with the builder.** Its coefficients can be ledger symbols (for example `c = log 2`
  in `x^{log 2}`). As in §4, the formal statement is unconditional, and the transfer to the
  realized constants carries the SF/`IndepRun` split.

Estimate: not made (timebox). The 11 hypothesis sites plus re-typing `QLog/` is a part of S2b's
"K1 over `K₀`, 500–1,500" row, which the stage comparison already has.

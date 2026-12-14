# Schanuel's conjecture: OpenAI's claimed proof, our proposition, and what it would discharge (2026-12-13)

Status: **signed off by the lead, 2026-12-13** (`SchanuelConj`, its sanity tests, the statement check and its wiring; CLAUDE.md reworded).
Nothing in `Risch/` assumes Schanuel's conjecture, and no axiom was added: the project's
claim that it depends only on `propext`, `Classical.choice` and `Quot.sound` is unchanged.

## 1. The claim, from primary sources

Nothing was cloned, downloaded or compiled. I read specific files over the web and the repository
metadata through the GitHub API.

- **Repository.** <https://github.com/openai/math>, commit
  `0a7d702ba75db81ba09de7600adeefcd637588c1` ("Add December 12 mathematics manuscripts and Lean
  formalizations", merged 2026-12-12 17:28 UTC). The preprint is
  `preprints/Schanuels-conjecture-December-11-2026/paper.pdf` at that commit (not read).
- **Versions they name.** `lean/lean-toolchain`: `leanprover/lean4:v4.34.1`.
  `lean/lake-manifest.json`: Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Ours is Lean 4.35
  and Mathlib v4.35.0.
- **Formal statement.** `lean/ComparatorChallenges/Schanuel.lean` (Apache-2.0, adapted from Formal
  Conjectures) declares `OAI.NumberTheory.Transcendence.schanuel`:
  for `n : ℕ`, `z : Fin n → ℂ` and `h : LinearIndependent ℚ z`, it concludes
  `n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))`.
  The file has no definitions of its own; its terms are Mathlib's. The proof in the challenge file
  is `sorry`, as for every Comparator challenge. `Schanuel.json` names the solution module
  `OAI.NumberTheory.Transcendence.Schanuel`, lists `definition_names: []`, permits only `propext`,
  `Quot.sound` and `Classical.choice`, and sets `enable_nanoda: false`.
- **Related challenges, not used here.** `PadicSchanuel.lean` (`trdeg_ge_rationalRank` over `ℂ_[p]`
  within the exponential's radius) and `SchanuelDiscrepancies.lean` (Kähler-differential lemmas).
- **Independent checking: still running.** Primary source: Andrew Sutherland's page
  <https://math.mit.edu/~drew/schanuel/>, "last updated 2026-12-12 22:01 UTC" when read on
  2026-12-13. It is linked from <https://math.mit.edu/~drew/>. The page covers commit `0a7d702`,
  Lean v4.34.1 and Mathlib `d13f23b7`: 5,993 modules and 1,410,020 lines above Mathlib.
  - Its top line reads "Current state: running".
  - All nine Schanuel-family challenges pass every check run on their exports: Comparator with the
    paranoid, nanoda, con-leche and con-ron kernels, each of those kernels separately, and the Lean
    kernel replaying the export.
  - The sandboxed build passed. `#print axioms` lists only the three standard axioms.
  - The whole-closure `lean4lean --fresh` replay passed.
  - The whole-closure Lean kernel replay (`leanchecker --fresh`) is **still running**.
  - Sutherland's own caveat: whether the challenge statements say what the papers claim "is a
    separate question, not settled by these checks".
- **Secondary sources that overstate.** Wikipedia (as of 2026-12-13) says Sutherland "confirmed on
  December 12 that the Lean proof is correct". The primary page says "running". Some news reports
  give replay figures stopped for lack of memory (1,896 and 1,177 modules); those figures are not
  on the primary page. Human review of the 21-page paper had not been published as of this note.

**Assessment.** The formal statement is the standard one and uses only Mathlib definitions. Of the
external checks, all are green except one still running. Machine checking makes the formal proof
credible. The statement is short enough to read directly; §2 compares ours with it.

## 2. `SchanuelConj` (signed off 2026-12-13)

`Risch/Transcendence/Schanuel.lean` defines `Risch.Transcendence.SchanuelConj : Prop` with OpenAI's
statement as its body. Two cosmetic changes: the binders `(n) (z) (h)` are written as
`∀ n z, h →`, and `cexp` is spelled `Complex.exp`. It uses Mathlib definitions only and is imported
from `Risch.lean`.

The statement check is `Test/SchanuelStatement.lean`:

- It pins the body by `rfl`.
- It proves OpenAI's text, copied verbatim with their `open`s and `cexp`, from `SchanuelConj`, and
  proves the converse. So the two are equivalent as elaborated against **our** Mathlib.
- Sanity tests:
  - the `n = 0` instance holds;
  - dropping the linear-independence hypothesis makes the statement false (at `z = ![0]`);
  - replacing `n` by `n + 1` makes it false (at `n = 0`).

  So neither the hypothesis nor the bound is idle.

Its negative control is `scripts/test_schanuel_statement.py`, which uses 6 perturbations:

1. independence over `ℝ`;
2. `<` in place of `≤`;
3. `z` dropped from the field;
4. `2·trdeg` in place of `trdeg`;
5. `exp` dropped from their statement;
6. `n + 1` in their statement.

It also has 2 honest copies. The control is wired into `fullsuite.sh` and `ci.yml`'s trust-base
self-test step together (pre-sign-off item 14).

**Caveat on "faithful".** Their statement elaborates against Mathlib `d13f23b7`, ours against
v4.35.0. Transferring their proof would need the two Mathlib versions to agree on
`Algebra.trdeg`, `LinearIndependent`, `IntermediateField.adjoin` and `Complex.exp`. That is
plausible, but unchecked, and out of scope (no import).

## 3. Scope: which of our conditional hypotheses `SchanuelConj` discharges (no changes)

**Corrected in §4 (2026-12-13).** (P) never holds: `FQ k` has indeterminates, so κ is injective. Independence over `κ.fieldRange` is a genericity condition on κ. Parameter-dependent entries go through Ax's theorem. (E) and (M) replace (L). Family 5 is empty.

**The common shape.** Each hypothesis below contains a clause saying that the values `s` of the
run's ledger symbols are **algebraically independent over `κ(FQ k)`**. `κ.fieldRange` is the
subfield of `ℂ` generated by the parameter values. The hypotheses:

- `LedgerIndep`, `Risch/TB/Interface.lean:424` (ADR 0063 S4-D1h). It is used by `RefuseC.Meaning`'s
  `rootOverLog` clause, by `TowerBuilderFQ.complete`, and by `InTransClassI` (`:462`, S4-D4).
- `LedgerIndepN1`, `Risch/S2b/CompleteOn.lean`, with `InTransClassN1` (`:143`, N1-D7⁗). It requires
  the free symbols to be independent, with the dependent radical symbols read by `ψ`.
- `ResultE.Hyp` for `ranGen`/`ranGenW`, `Risch/S2b/Meaning.lean` (C-D4). It requires a ring hom
  `κ' : FQ (k+J) →+* ℂ` extending `κ`. A ring hom out of a rational function field exists exactly
  when the symbols' images are algebraically independent over the image of `FQ k`, so this is the
  same clause.
- `HypRad`, `Risch/S2b/Meaning.lean:115` (N1-D6), for `ranRel`. It requires `κ'` as above, and the
  radical monomials linearly independent over `κ'(F)`.

The other clauses ("there are values `s` that read every ledger entry consistently in `cS r`") are
analytic facts about the actual constants: take `s` to be the actual values `e^{a}`, `log b` (the
branch `cS r` uses), and so on. Schanuel's conjecture is not needed for them.

### 3.1 The general reduction (sketch)

**Setting.** Let the ledger's used symbols be `σ₁, …, σ_m` in pass order. Entry `i` says
`E(aᵢ) = bᵢ` (or `E(2aᵢ) = bᵢ²` for the square-root form). Here `aᵢ, bᵢ ∈ ι(FQ k)(σ_{<i})`, and
`σᵢ` is `bᵢ` for an exp entry and `aᵢ` for a log entry.

**Claim.** Suppose:

1. **(P) algebraic parameters:** every `κ(cⱼ)` is algebraic over `ℚ`, so that
   `κ.fieldRange ⊆ ℚ̄`. This holds trivially for `k = 0`, where `FQ 0 = ℚ`.
2. **(L) formal linear independence:** the exponents `a₁, …, a_m`, viewed formally in the field
   `ℚ̄(σ₁, …, σ_m)` (with `κ` applied to the coefficients), are `ℚ`-linearly independent.

Then `SchanuelConj` implies that `s₁, …, s_m` are algebraically independent over `ℚ̄`, and so over
`κ.fieldRange`.

**Proof sketch, by induction on `m`.**

1. By the induction hypothesis, `s_{<m}` are independent over `ℚ̄`. So evaluation
   `ℚ̄(σ_{<m}) → ℂ`, `σ ↦ s`, is a field embedding, and it carries the formal `aᵢ` to their values
   `κ'(aᵢ)` injectively and `ℚ`-linearly.
2. So (L) gives `ℚ`-linear independence of the values `z = (κ'(a₁), …, κ'(a_m))`.
3. `SchanuelConj` gives `trdeg_ℚ ℚ(z, e^z) ≥ m`.
4. Every `zᵢ` and every `e^{zᵢ} = κ'(bᵢ)` lies in `ℚ̄(s₁, …, s_m)`: for each `i`, `κ'(aᵢ)` and
   `κ'(bᵢ)` are either `sᵢ` or elements of `ℚ̄(s_{<i})`.
5. Hence `trdeg_ℚ ℚ̄(s) ≥ m`, so the `m` values `s` are algebraically independent.

**Where it fails, and why the hypotheses are genuine.**

- If (L) fails, independence can be false, and then our hypotheses are false too, correctly:
  `log 2`, `log 4`; `e`, `e²`. Whether the run's dedup and normalization reduce such ledgers so
  that (L) always holds is not checked here. It is the first thing to establish before using this.
- If (P) fails, `SchanuelConj` alone does not decide independence over `κ.fieldRange`. Example:
  `κ c = log 2` makes the symbol `log 2` lie in `κ.fieldRange`.
- For transcendental `κ`, Ax's theorem (the functional Schanuel statement, already a theorem) plus
  a countability argument should give independence for all but countably many parameter values.
  That is a different route and out of this note's scope.

### 3.2 Per family

1. **Logs of multiplicatively independent positive rationals or real algebraic numbers**
   (`log 2`, `log 3`, `log 5`, …), with `k = 0` or algebraic `κ`. Multiplicative independence of
   the `qᵢ` is exactly `ℚ`-linear independence of the `log qᵢ`. Take `zᵢ = log qᵢ`, so that
   `e^{zᵢ} = qᵢ ∈ ℚ̄`. Then `trdeg ℚ(log q) ≥ m`, and the `log qᵢ` are independent.
   **Discharged: `LedgerIndep`, the `ranGen` clause, and `LedgerIndepN1`'s free part.**
2. **Exponentials of `ℚ`-linearly independent algebraic numbers** (`e`, `e^{√2}`). This is
   Lindemann–Weierstrass, already a theorem. `SchanuelConj` implies it as well. Whether Mathlib
   has Lindemann–Weierstrass in the form needed was not checked. **Discharged** (unconditionally,
   if formalized).
3. **Mixed exp/log of algebraic numbers** (`e`, `log 2`; `e^{√2}`, `log 3`). Take `z = (1, log 2)`.
   These are `ℚ`-linearly independent because `log 2 ∉ ℚ` (Hermite–Lindemann). Then
   `trdeg ℚ(log 2, e) ≥ 2`. **Discharged**, under (L) in general.
4. **Nested towers of constants** (`e, e^e, e^{e^e}`; `log log 3`; `exp(1/log 2)`, as in E3's
   example). Use the induction of §3.1: at each stage, (L) for the formal exponents (`1, e, e^e`,
   …, or `1/σ₀`) follows from independence at the earlier stages. **Discharged under (L).**
   Nothing short of Schanuel's conjecture is known to give `e, e^e` independent.
5. **Constants together with algebraic parameter values** (`k ≥ 1`, each `κ(cⱼ)` algebraic).
   Same as families 1–4, with `ℚ̄` absorbing `κ.fieldRange`.
6. **Transcendental parameter values** (`k ≥ 1`, `κ(cⱼ)` transcendental, e.g. a real parameter
   left free). **Not discharged** by `SchanuelConj`. The `κ c = log 2` example above shows the
   hypothesis can genuinely fail. The route is Ax's theorem (above).
7. **`HypRad`'s independence of radical monomials over `κ'(F)`.** This clause is Kummer degree
   data. By N1-D7's docstring it follows from `KummerRun` together with `LedgerIndepN1`: the
   evaluation on the free field is an embedding, and the degree of an algebraic extension is
   preserved under embedding. So `SchanuelConj` discharges `HypRad` exactly where it discharges
   `LedgerIndepN1`'s free part, i.e. families 1–5. The extension of §3.1's induction to exponents
   that involve the dependent radical symbols uses the same embedding argument over the Kummer
   field (`KummerRun` makes it a field).
8. **`InTransClassI` and `InTransClassN1`.** These are existential in `κ` and `r`. Their
   `ChainTrans` clause is about functions (it is stated over `ℂ` as constants) and is untouched by
   Schanuel's conjecture. Their ledger clause is discharged where families 1–5 apply at the chosen
   `κ`. Since these classes are existential, an input with real-algebraic parameter values at which
   it is defined (with `ChainTrans` holding there) is in the class under `SchanuelConj` plus (L).

**What a follow-up would build (not proposed here).** Lean lemmas of the form
`SchanuelConj → (P) → (L) → LedgerIndep cf e₀ κ r`, one per hypothesis, with (L) stated as a
decidable check on the formal ledger. Each headline would then gain a `SchanuelConj`-conditional
corollary without the independence hypothesis. Those corollaries are results conditional on
`SchanuelConj`, and stay conditional while the proof is unimported.

## 4. Does the run's ledger dedup guarantee (L)? (2026-12-13, docs only; corrects §3)

**Short answer: no.** The dedup guarantees (L) only on some paths. On the others the run *checks*
freedom (`ledgerFreeB`) instead of guaranteeing it. Two corrections to §3 come first, because
they change what (L) has to be.

### 4.1 Corrections to §3

1. **(P) never holds.** `FQ k` is `ℚ(c₀, …, c_k)`: `k + 1` indeterminates, even for `k = 0`
   (`Risch/FF/Field.lean`, ADR 0047 part F). So `FQ 0` is `ℚ(c₀)`, not `ℚ`, as §3.1 wrongly said.
   - A ring hom `κ : FQ k →+* ℂ` out of a field is injective. So the values `t = κ(c)` are
     algebraically independent over `ℚ`, and `κ.fieldRange = ℚ(t)` has transcendence degree
     `k + 1`.
   - So §3.1's condition (P), "every `κ(cⱼ)` algebraic", is never met, and §3.2's family 5 is
     empty.
2. **(L) as stated says nothing about log entries.** A log entry's formal exponent is its own
   symbol `σᵢ`, a fresh indeterminate. Formal `ℚ`-independence of the exponents therefore says
   nothing about whether `log bᵢ` depends on the earlier exponents' values.
   - §3.1's induction transfers formal relations to values only for elements of
     `ℚ(c, σ_{<i})`, and `σᵢ` is not one of them.
   - Example: with witness generators, the run gives `log 2` and `log 4` two fresh symbols. The
     exponents are formally independent, yet the values satisfy `s₁ = 2 s₀`.

### 4.2 The right formal condition

The induction runs over the entries in pass order. Its hypothesis is that `(t, s_{<i})` are
algebraically independent over `ℚ`, so that evaluation `ℚ(c, σ_{<i}) → ℂ` is injective. Assume a
`ℚ`-relation among the values `z₁, …, zᵢ` with a nonzero coefficient on `zᵢ`.

- **Exp entry** (`aᵢ ∈ ℚ(c, σ_{<i})`). Every `z_j` with `j ≤ i` is the value of an element of
  `ℚ(c, σ_{<i})`, so the relation is a formal one. That is excluded by **(E)**: the exponents are
  formally `ℚ`-independent. This is `LedgerFree`'s second clause.
- **Log entry** (`zᵢ = sᵢ`, a logarithm of `bᵢ ∈ ℚ(c, σ_{<i})`). Exponentiating gives
  `bᵢᴺ = Π_{log j<i} b_jⁿʲ · Π_{exp e<i} σ_eⁿᵉ` among values, hence formally by the induction
  hypothesis. That is excluded by **(M)**: each log entry's `bᵢ` is multiplicatively independent,
  modulo `±1` (the torsion of `ℚ(c, σ)ˣ`), of the earlier log entries' `b_j` **and of the earlier
  exp symbols `σ_e`**.

`LedgerFree` (`Risch/TB/Interface.lean:156`) states (E), and states (M) against the other log
entries' `b`s only. **It does not mention the exp symbols.**

### 4.3 What the run guarantees, path by path (`Risch/TB/Builder.lean`)

- **Exp entry, `bstep`'s `.exp` branch.** A new `expK` entry is pushed only when the constant `Q`
  is not in the `ℚ`-span of the current exponents (`spanQS`, exact). That keeps (E), **except** on
  the `newE` fallback.
  - The fallback fires when the coordinates are fractional on a log entry (`e^{½ log 2}`, an
    algebraic constant) or the position is charged.
  - It then pushes an entry inside the span, which breaks (E) deliberately. The code comment
    says so: "the ledger not free".
- **Log entry without witness generators, `logConstAnn`.**
  - `splitSym` divides out the exp symbols' integer valuations (`ordV`, read from the untrusted
    representative). The result is checked only for `κ₀ · Π σ^{n} = κ`, not for having valuation
    zero.
  - Then `logRel` searches for a relation with the earlier log `b`s, at fixed points and then by
    search (`relAt`). It is untrusted and **incomplete**: a relation it misses gives a new entry
    that breaks (M).
  - If `splitSym`'s valuations are exact, the exp-symbol half of (M) holds by construction:
    `bᵢ` has valuation `0` at every earlier `σ_e`, and later `σ_e` do not occur in it.
- **Log entry with witness generators.** Every log rewrite gets a fresh entry
  (`logConstAnn`'s first branch). There is no dedup at all, so (M) can fail, as with `log 2`,
  `log 4`.
- **The check.** `ledgerFreeB` (`Builder.lean:921`) tests both of `LedgerFree`'s clauses:
  - (E), exactly, by `spanQS`;
  - (M) against the log `b`s, soundly but incompletely, by `logIndep`/`indepAt`: values at
    rational points, factored over primes. Independence at a point implies independence as
    rational functions.

  S2b's `ranGen` is gated on it, or on `ledgerFreeAt` (`Risch/S2b/IntegrateE.lean:88`).
  `LedgerIndep` in `RefuseC.Meaning` and `InTransClassI`, and `LedgerIndepN1`, are hypotheses about
  whatever ledger the run built. Where the ledger is not free they are simply false, so the input
  is outside the class. That is sound, but narrower than it need be.

### 4.4 Plan for a Schanuel discharge stage (deferred; the lead, 2026-12-13)

Fixes 1–4 below are the plan for a later Schanuel discharge stage. The lead deferred that stage
until two things happen: Sutherland's whole-closure kernel replay finishes, and the meaning of the
statement has been reviewed. **There is no change to TB-D7 (`LedgerFree`) or to the builder now.**

1. **Close the exp-symbol gap in the check.** Add the exp symbols to `logIndep`'s list in
   `ledgerFreeB`/`ledgerFreeAt`, so that each log `bᵢ` is tested against `logBs ++ expSyms`, and
   add the matching clause to `LedgerFree`.
   - Alternatively, re-check `splitSym`'s result: valuation `0` of `κ₀` at each exp symbol,
     decided on a reduced fraction.
   - Either way (M) becomes checked rather than assumed of an untrusted proposer.
   - This touches `LedgerFree` (TB-D7) and the builder, so it needs sign-off when the stage is
     taken up.
2. **Make the dedup complete for `FQ`, so that a free ledger is always found when one exists.**
   A multiplicative relation among elements of `ℚ(c, σ)ˣ` is decidable exactly:
   - factor numerators and denominators into irreducibles in `ℚ[c, σ]`, and rational contents into
     primes;
   - solve the integer linear system on exponent vectors.

   `logRel` and `logIndep` evaluate at points instead. That is sound for independence, but can
   miss relations and can fail to certify independence. Exact factorization is a large piece of
   untrusted work, but its output is checkable: a relation by multiplying back, an independence
   by a point where `indepAt` succeeds. Such a point is expected to exist when the `b`s are independent (a specialization argument, not checked here).
3. **Do not try to guarantee (L) where it is false.** On the `newE` fallback and in witness mode
   the ledger is genuinely dependent. Those runs should stay outside, as `ranGen` does now via
   `ledgerFreeB`.
4. **State the Schanuel discharge against the check, not the dedup.** The follow-up lemma would
   take the check's result as a hypothesis, `ledgerFreeB' cf L = true` (with item 1). It would not
   need a property of the builder:

   `SchanuelConj → ledgerFreeB' cf L = true → (genericity of κ, §4.5) → LedgerIndep cf e₀ κ r`

### 4.5 What `SchanuelConj` then gives (restating §3.1)

Under (E) and (M), induction with `SchanuelConj` gives the following.

- **Constant ledgers** (no exponent or `b` involves the parameters `c`): the values `s` are
  algebraically independent over `ℚ`. This is §3.1's argument with `ℚ(σ)` for `ℚ̄(σ)`; it does not
  need (P).
  - Independence over `κ.fieldRange = ℚ(t)` is then equivalent to `t` being algebraically
    independent over `ℚ(s)`.
  - That is a **genericity condition on κ**. It holds for all real `t` outside a Lebesgue-null set,
    since `ℚ(s)` is countable. It fails for specific `t`, for example `κ c₀ = log 2` when `log 2`
    is a symbol.
  - So under `SchanuelConj` the condition holds for almost every `κ`. That is enough for the
    existential classes `InTransClassI`/`N1` and for `RefuseC.Meaning`'s hypothesis. For a given
    `κ` in `ranGen`'s `Hyp`, it is a condition on that `κ`.
- **Ledgers whose exponents or `b`s involve `c`** (`e^{c₀}`, `log(c₀ + 1)`): `SchanuelConj` alone
  does not suffice.
  - Applied with `t` among the `z`s, it brings in `e^{t}` and loses `k + 1` degrees.
  - For generic `t` the route is Ax's theorem (the functional Schanuel statement; J. Ax, *On Schanuel's conjectures*, Ann. of Math. 1971; citation unverified),
    plus specialization: a nonzero polynomial relation in `(t, s(t))` cuts out a null set, and
    there are countably many relations.
  - Ax is unconditional, so for these entries `SchanuelConj` is not the missing ingredient.
  - Mixed ledgers combine the two arguments. That combination is a sketch, not checked here.

**Net effect on §3.2.**
- Families 1–4 (logs of rationals, exponentials of algebraics, mixed, nested constant towers) are
  discharged by `SchanuelConj` + (E) + (M) + generic `κ`.
- Family 5 is empty.
- Family 6, ledgers that depend on the parameters, is a matter for Ax plus genericity, not for
  Schanuel's conjecture.
- `HypRad` (family 7) follows as stated, from `LedgerIndepN1`'s free part.

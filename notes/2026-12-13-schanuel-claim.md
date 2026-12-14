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

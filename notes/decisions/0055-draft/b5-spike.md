# Spike: TB-S8 (the tower builder's completeness), paper proof and dependencies

Scratch, 2026-11-22. Draft under test: `~/scratch/adr55/Draft.lean` (ADR 0055 v1, branch
`adr55-tower-builder` at 081c1631). Lean checks: `~/scratch/adr55-spike/SpikeA.lean` (the draft plus
CE1–CE3, `#eval`, 0 errors; compiled 2026-11-23) and `SpikeB.lean` (CE4), `Checks.lean` / `Checks2.lean` (Mathlib names).

## 1. Result in one paragraph

TB-S8 as drafted (`ValidC ∧ InTransClass ∧ RepWith (cfFQ k) ⇒ buildC` returns a certificate) is
**false**, and so are three clauses of TB-S6: see the counterexamples in §2. They come from the
builder's bounded searches, not from the exchange argument. Widening the searches does not make the
statement provable. The exchange argument would compare two certificates whose symbols mean
different constants, and no field map relates them (§3.1). The analytic class `InTransClass` is
decided in ℂ, while the builder decides over `K'` with formal symbols. Moving between the two needs
the symbols' actual values (log 2, e, …) to be algebraically independent, which is open
(Schanuel-type) (§3.2). §4 proposes a restated builder and theorem that are provable, with a paper
proof. §5 lists their exact Lean dependencies: what exists, what is in Mathlib, and what is
missing. §6 re-estimates B5.

## 2. Counterexamples (draft builder, `FQ 0 → FQ 3`)

| id | input | `buildC` | a certificate passing `repOfC` | falsifies |
|---|---|---|---|---|
| CE1 | `e¹ + e⁷ + e⁹ + e¹¹` (exps of constants) | `tooMany` | ledger `[expK 0 1]`, each node `rwE [] [c]`: `ok` (no descent) | TB-S8; TB-S6 `tooMany ↦ ¬RepWith` |
| CE1b | `log 2 + log 3 + log 6 + log 5` | `tooMany` | ledger `[log 2, log 3, log 5]`, `log 6` as `rwL 1 [] [1,1]`: `ok` (no descent) | TB-S8; TB-S6 `tooMany` |
| CE2 | `exp(½·log x²)` (= ±x ∈ ℂ(x, log x²)) | `rootOverLog` | — | TB-S6 `rootOverLog ↦ ¬InTransClass` |
| CE3 | `eˣ + exp(x/2 + ½·log(x²eˣ))` (the second = x·eˣ) | `rootOverLog` | — | TB-S6 `rootOverLog` |
| CE4 | `eˣ + e^{x/2} + e^{x/3} + … + e^{x/37}` (12 primes) | **not confirmed**: interpreted `#eval` did not finish in 1 h (`timeout 3600`, exit 124; an earlier attempt ran 6.5 h before being stopped); the claim is on paper only | — | TB-S6 `internal ↦ False` (outside the class) |
| CE4′ | the same with 11 primes | not run (CE4 did not finish) | — | (control: 12 passes suffice) |

Why each is in the class, or why the meaning fails:

- **CE1, CE1b.** The values are constants, so they lie in `F` (adjoined over ℂ) and `ChainTrans`
  holds. `ValidC` holds in the real germ model at `r > 0`. The searches `solveA`/`solveB` try one
  entry with `|m| ≤ 6`, so they miss `7·1` and `2·3`; each miss spends a symbol.
- **CE2.** In the germ model at `r > 0`, `E(½·Lg x²)² = x²`, so the value is `±x ∈ F`, and the
  input is in the class. `spanQS [2/x] (1/x) = [½]` on a log generator, and no exp generator absorbs
  it, so the builder answers `rootOverLog`. (I believe no certificate exists either. `log x²` can
  only be a `genL` at level 0, and `rwE` needs integral `k`. So the gap is in the certificate
  language, not only in the builder.)
- **CE3.** The value is `exp(x + log x) = x·eˣ ∈ F`, so the input is in the class. The log
  generator's argument `x²·eˣ` is not "primitive": it is `eˣ` times a square. The builder rescales
  `eˣ` to `e^{x/2}` with a rebase onto a log generator that does not exist yet at that position
  (`cv` drops it). It then meets `½` on the log generator and answers `rootOverLog`.
- **CE4.** Out of the class, because `e^{x/2}` is algebraic over `ℚ(x, eˣ)` and the order puts `eˣ`
  first. But TB-S6 claims `internal ↦ False` with no class hypothesis. Each prime costs one restart,
  and the fuel is 12.

Side observation: `InTransClass` depends on the order of the subterms. `eˣ + e^{x/2}` is out of the
class, while `e^{x/2} + eˣ` is in it. C3 (`e^{2x}·eˣ`, built by rescaling) is out of the class.
The 115 rebased R-T entries are mostly out of the class, so TB-S8 says nothing about them.

## 3. Why the drafted statement is not provable even with complete searches

### 3.1 The exchange argument compares symbols that mean different constants

Suppose `RepWith` holds through a certificate `c*`. Its symbols `σ*ᵢ` stand for its ledger's
constants. The builder's `σᵢ` stand for the builder's constants: for example `log 2, log 3, log 6`
against `c*`'s `log 2, log 3, log 5`. A rank argument ("the builder's ledger is independent and
every builder constant lies in the saturation of `c*`'s lattice") needs a map sending `σᵢ` to a
combination of the `σ*`'s. Such a map is not a field homomorphism `K' → K'`: the images can be
dependent (`σ₂ ↦ σ*₀ + σ*₁`). It is at best a specialization (a place). The two towers also differ
in their generators (positions, shifts `h`, scales `d`), so the comparison has to be made inside a
common differential field where both are realized. There are two candidates:

- **A formal exp/log model** of `c*`'s tower: an `ExpLog` structure on an algebraic extension of
  `LvlK K' n*` with `QDiv`. This needs derivations on infinite algebraic extensions and a coherent
  system of roots of the generators. Mathlib has the unique extension for finite-dimensional
  extensions only (`Differential.uniqueDifferentialAlgebraFiniteDimensional`, checked); the direct
  limit and the coherent roots are missing.
- **The germ model.** Realizing either certificate there with a ring homomorphism `κ' : K' →+* ℂ`
  forces the symbols' actual values to be algebraically independent over `κ(K₀)`, because a ring
  homomorphism from a field is injective. That is open for, e.g., `log 2` and `e`.

### 3.2 The class is analytic; the builder is formal

The builder decides `spanQS` membership and regularity over `K'`, where the symbols are
independent transcendentals. `InTransClass` is decided in ℂ. Two transfers are needed:

- Completeness needs "fractional coefficient formally ⇒ algebraic but not in `F_p` actually".
- The refusal meanings need the same transfer.

Both need the realized generators to stay algebraically independent over ℂ(x). That follows from
formal regularity over `K'` only when `κ'` is injective, which is again the symbols'
independence.

The transfer is unconditional in exactly one case: no symbol reaches the tower's derivation data.
Call this **condition SF**: every `wⱼ` lies in the lift of `LvlK K₀`. Then the tower is a lift
`mapF ι T₀`, and the repository's `RealizationK.algebraicIndependent` (over `K₀`, where `κ` is
injective) gives independence. R-T's "156 need a log parameter" entries are exactly the ones that
fail SF. Example: `x^{log 2}`, where `σ₀` enters an exp argument.

## 4. A provable restatement, with its paper proof

### 4.1 Changes (each one is a decision for the lead)

- **(R1) Unbounded symbols.** Set `J(e₀)` to the number of exp/log subterms of `e₀`, so
  `K' = FQ (k + J(e₀))`. Each node adds at most one entry, so `tooMany` disappears, and with it the
  ledger exchange argument. `solveA`/`solveB` become untrusted accelerators: a miss costs a symbol,
  never a refusal. The cost is that redundant symbols (log 6 beside log 2, log 3) can block a
  descent (more `ranGen`). The `TowerBuilder` interface's `cf` becomes per input. This conflicts
  with the lead's "FQ(k+3)"; the alternative is (R1′) in §6.
- **(R2) Split log arguments into a squarefree coprime base.** A new annotation makes a log
  generator `log u` for a witness `u`, not a subterm value. The checker verifies that the subterm's
  argument is `c·Π uᵢ^{eᵢ}·Π ρⱼ^{kⱼ}` (an identity: rule 9c is respected, since `u` is a witness
  checked against computed values). This is Bronstein's practice for log arguments. CE2 and CE3
  become `log x` generators. A certificate-language change: it amends D1's `RepCertC` (still
  beside `RepCertK`).
- **(R3) Restarts only outside the class.** A rescale or rebase request becomes the refusal
  `outOfClass`, with meaning `¬InTransClass` (lemma L5 below). This replaces the fuel's `internal`.
  Rescaling stays available as an untrusted retry before refusing.
- **(R4) The class hypothesis carries SF or an explicit independence hypothesis `IndepSyms`.**
  `IndepSyms` says the ledger's actual values are algebraically independent over `κ(K₀)`, the
  pattern ARCHITECTURE.md's S2 row already names for conditional answers.
- **(R5) TB-S8′.** `ValidC e₀ → InTransClass e₀ → (SF ∨ IndepSyms) → ∃ c, buildC′ e₀ = .ok c`.
  There is no `RepWith` hypothesis: the theorem is about the input. The refusals:
  - `undefined ↦ ¬ValidC`;
  - `rootOverLog` and `outOfClass ↦ ¬InTransClass` (under the same `SF ∨ IndepSyms`);
  - `internal ↦ False`.

### 4.2 The paper proof of TB-S8′

**Setting.** Fix `(κ, r, S)` from `InTransClass`. Let `v̂_p` be the subterms' actual values in
`M = M(r)`, and `F_p = ℂ(x, v̂_q : q < p)`. The builder visits in post-order and runs pass 1 only;
pass 2 and the descent are irrelevant to `∃ c`, because pass 2 falls back to `c1`. Invariants after
position `p`:

- **(I1) Regularity.** The builder's `T_p` is regular over `K'`. A generator is added only when
  `spanQS` says "not in span". By `deriv_isLogDerivRadical_iffS` and `stepCheckS_spec` this is
  exactly the condition for the extended tower to be regular. Rescaling by `d` and rebasing by a
  ℚ-combination of the `θ`'s keep "not in span".
- **(I2) Purity.** `Γ_p = ⟨ρⱼ⟩·K'^×` is pure in `(LvlK K' n_p)^×`: if `y^M ∈ Γ_p` then
  `y ∈ ±Γ_p`. By (R2) the log generators' `u`'s are a squarefree coprime base at each level, the
  exp generators' `t`'s are special monomials, and purity follows from unique factorization in
  `LvlK_{n-1}[t]`.
- **(I3) Realization.** There is a differential ring homomorphism `φ_p` from the builder's level to
  `M`, sending each visited value to `v̂_q`, the constants `K₀` by `κ`, and each symbol to its
  ledger value. Under `IndepSyms`, `κ'` exists and TB-S1's construction applies. Under SF, use
  TB-S2's specialization instead (`SpecDefined` from L3 below).
- **(I4) Image.** `φ_p(level)·ℂ` generates `F_p`, and the realized generators are algebraically
  independent over ℂ(x). This is `RealizationK.algebraicIndependent`, over `K₀` (SF) or over `K'`
  (`IndepSyms`). Purity transfers to ℂ because a squarefree coprime base stays squarefree and
  coprime over ℂ (`PerfectField.separable_iff_squarefree` and `Polynomial.Separable.map`, both
  checked; gcd is preserved under field extension).

**Step at an exp node `p` with argument value `v`.**

- *Not in span.* Add `genE 1 [] q m`. In pass 1 there are no shifts, so `try2`'s `solveA(0)`
  succeeds. (I1) is kept; (I2) is kept because a new special monomial is pure.
- *In span, `D v = Σ rⱼ wⱼ`, all `rⱼ` integral.* Since `v − Σ kⱼθⱼ` has derivative 0, it is a
  constant `q` (I1); `constOfK` returns it, so `"exp: not a constant"` never happens. The ledger
  either finds `q` or adds an entry (R1). The node becomes `rwE`.
- *In span with a fractional `r`.* This case is impossible in the class.
  1. Let `ŷ = E(v̂_p)`. Specializing `D v = Σ r w` through `φ` gives `ŷ′/ŷ = Σ rⱼ φ(wⱼ)`.
  2. With `M'` a common denominator, `ŷ^{M'}/Π φ(ρⱼ)^{M' rⱼ}` has derivative 0. It is therefore a
     constant `c ∈ ℂ` (`Risch.Analytic` `constants`, Germ.lean:163), so `ŷ` is algebraic over
     `F_p`.
  3. `ChainTrans` gives `ŷ ∈ F_p`.
  4. By (I4), `ŷ^{M'} ∈ ⟨φρ⟩·ℂ^×`. Purity over ℂ gives `ŷ ∈ ±⟨φρ⟩·ℂ^×`, with exponents `k`.
  5. By independence (I4), the exponent vector is unique, so `M'·k = M'·r` and `r` is integral,
     a contradiction.

  So `rootOverLog` and `outOfClass` are never reached, and (R3)'s meaning is this same argument
  read contrapositively.

**Step at a log node.**

- *Not in span.* Split by (R2) and add the coprime-base generators, keeping (I1) and (I2).
- *In span.* `N`, `k` and `κ = v^N / Π ρ^k` give a constant (`D(κ) = 0` by the identity and (I1)),
  so `"log: not a constant"` never happens. The ledger finds `κ` or adds an entry (R1).

**Other nodes.**

- `inv` and `zpow` refuse `undefined` only on a formal `0`, which specializes to an actual `0`.
  That contradicts `Defined`, so this never happens under `ValidC`.
- `x`, `cst`, `add`, `mul` and `neg` are total.

**End of the run.** Every builder step is the checker's own `visitC` (`BSt.apply`), so `walkC`
replays the annotations to the same state. `ledgerOK` holds by construction: entries are appended
at their index, `c = 1`, `κ ≠ 0` because `v ≠ 0`, and the length is at most `J(e₀)`. The descent
is attached only after `BSt.cert` has run `towEq` and the top-value check, and otherwise is `none`,
which falls back to `regularS T` (I1). The re-check therefore passes, and `internal` is never
returned.

**Termination.** Pass 1 has no restarts in the class (the fractional case is impossible), so one
pass suffices.

## 5. Exact Lean dependencies

The repository names below were found with grep in `~/scratch/wt-adr53` (main at 3a0ffb57 plus
the ADR 0053 merge). The Mathlib names were `#check`ed on the pinned version.

| lemma | content | exists | missing / new |
|---|---|---|---|
| L1 (I1) | "not in span" ⇔ the extended tower is regular | `stepCheckS_spec`, `deriv_isLogDerivRadical_iffS`, `spanQS_spec`, `regularS_iff` (Risch/Const/CheckSpanK.lean, Risch/ParamFront/Sound.lean) | rescale/rebase invariance of "not in span" (small) |
| L2 (I2) | purity of `⟨ρ⟩·K'^×` with a squarefree coprime base; stable under constant extension | Mathlib: UFD of `K[X]` (instance found), `PerfectField.separable_iff_squarefree`, `Polynomial.Separable.map`; CompPoly: `gcdMonic_toPoly_eq_normalize_gcd` | **missing**: multiplicative structure of `LvlK` modulo constants (free on monic irreducibles and special monomials, per level); purity lemma; base change |
| L3 (I3) | realization in the germ model | TB-S1 (generic, `IndepSyms`) and TB-S2 (specialization, SF): both already in this ADR; `Risch.Analytic` `constants` | the SF case of TB-S1 via TB-S2's `SpecDefined` (shared with TB-S2) |
| L4 (I4) | realized generators independent; image generates `F_p` | `RealizationK.algebraicIndependent`, `RealizationK.equivModel_*` (Risch/Const/UniqK.lean) | glue to `IntermediateField.adjoin` over ℂ (as TB-S3's `hgen`) |
| L5 | fractional coefficient ⇒ algebraic, not in `F_p` | `IsLogDerivRadical` (Risch/Const), Mathlib `IsAlgebraic` | the argument of §4.2 (new) |
| L6 | coprime-base splitting of log arguments (R2) | CompPoly univariate `gcdMonic` with its spec | **missing**: computable coprime base over each level (recursion through contents), certificate annotation and checker clause, TB-S1/TB-S2 cases for it |
| L7 | the builder's steps replay through `repOfC` | `visitC` is shared (`BSt.apply`) | walk-equality induction, `ledgerOK`, descent fallback (bookkeeping) |
| L8 | class transfer under `IndepSyms` | none | the hypothesis's statement (a definition: needs sign-off) |

Not needed under (R1): any lattice algorithm (HNF/Smith), verified multivariate gcd over `FQ`, or
the cross-certificate comparison of §3.1.

## 6. Estimate (raw lines, as ADR 0055's table)

| piece | raw lines |
|---|---|
| L1 + L7 (regularity invariant, replay, no `internal`) | 400–800 |
| L2 purity and base change | 600–1,200 |
| L3 + L4 glue (realization, image, SF via specialization) | 300–600 beyond TB-S1/TB-S2 |
| L5 the fractional case | 300–600 |
| L6 splitting: algorithm, annotation, checker, soundness cases | 800–1,500 |
| R1 interface change (`J(e₀)`), R3 refusal | 200–400 |
| **total (R1–R5)** | **2,600–5,100** |

This compares with ADR 0055's 1,500–3,000 for B5 (the drafted statement, which is false as
stated). Keeping `FQ(k+3)` instead (**R1′**) adds the exchange argument of §3.1. That needs a
formal exp/log model (derivations on algebraic closures, coherent roots: not in Mathlib) or
`IndepSyms` throughout, plus complete lattice searches (HNF/Smith: computable, not in the
repository) and a verified multiplicative-relation finder over `FQ k` (multivariate gcd or
factorization: not verified in the repository; `FF` divides with checked hints). That is an
unknown addition, at least 3,000 more. **Recommendation: R1 (unbounded symbols); R2 and R3 as
above; R4 with SF unconditional and `IndepSyms` otherwise.**

## 7. Aside: the generic answers' hypothesis

`ResultC.Hyp` for `ranGen` asks for a ring homomorphism `κ' : K' →+* C` consistent with the ledger.
That implies the symbols' actual values are algebraically independent over `κ(K₀)`. The
hypothesis:

- is false whenever the builder's symbols are formally redundant (CE1b's `log 6` beside `log 2`,
  `log 3`), so those `ranGen` answers are vacuous;
- is open for, e.g., `log 2` and `e`.

This does not affect soundness (it is a hypothesis), but TB-S7-style non-vacuity holds only for
`ranAbs`.

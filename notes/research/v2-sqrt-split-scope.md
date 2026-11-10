# Scoping: several square roots by symmetry splitting (2026-11-10, read-only; for the lead's review)

Status: **scoping note, no library change.** The lead's request (2026-11-10): integrands with `k`
independent square roots `yᵢ = √Pᵢ`, split by the automorphisms `yᵢ ↦ −yᵢ` into `2ᵏ` components,
each a single-radical problem routed to G0 (ADRs 0009/0010/0012) or Hyp (ADRs 0011/0013). Five
questions: the splitting lemma, independence, the front-end rules, a triage of the 1,204
square-root entries of Rubi's algebraic files (`v2-stage2b-scope.md` §9), and cost and stages.
Everything marked *our reading* is this session's interpretation; the triage is untrusted.

## Summary

- **The lemma is H4's proof with `(ℤ/2)ᵏ` for `ℤ/2`.** `f = Σ_S c_S·y_S` (`y_S = ∏_{i∈S} yᵢ`,
  `c_S ∈ C(x)`), and `f` has an elementary integral iff every component `c_S·y_S` does (averaging
  Liouville forms over the characters). A second step, by trace and norm, brings a component's
  Liouville form down to its own field `C(x, y_S)`; that is where the cost is (§1).
- **The corpus barely needs the splitting.** Of the 1,204 entries, **1,198 have a single
  non-rational component**: they are one radical `√(P₁⋯P_r)` written as a product of roots (e.g.
  `1/(√(1 − x)·√(1 + x))`). Only 6 split into two or three genuine components, all genus 0.
- **Predicted answers (untrusted), against Rubi:** **567 `integral`** (all Rubi elementary) and
  **587 `notElementary`** (all Rubi special) agree. **33 are refused** (31 Rubi special and 2
  elementary: irrational residues of a `y² = P` component). **17 entries have no Rubi
  antiderivative** (`0` in Rubi's file): 8 are predicted `notElementary` by stage 2a, 9 refused.
  **0 differences** from Rubi.
- **Independence never fails** in the corpus (0 dependent radicands), and only 2 entries have
  branch-sensitive square factors.
- **Plan:** a cheap first stage answers `integral` by the identity alone (no descent: 567 entries);
  `notElementary` needs the descent lemma (587 more). 2,500–6,000 Lean lines in all (§5).

## 1. The splitting lemma

**Setting** (*our reading*). A realization: a differential field `L ⊇ C(x)` (`x′ = 1`, constants
`C`, algebraically closed of characteristic 0) with `y₁ … y_k ∈ L`, `yᵢ² = Pᵢ(x)`, and
`L = C(x)(y₁, …, y_k)`. If the `Pᵢ` are **independent** (§2), `[L : C(x)] = 2ᵏ` and for each
`J ⊆ {1 … k}` there is a field automorphism `σ_J` of `L` over `C(x)` with `σ_J(yᵢ) = −yᵢ` for
`i ∈ J`, `yᵢ` otherwise. Each `σ_J` commutes with `′`: the derivation of `C(x)` extends uniquely
to the algebraic extension `L`, so `σ_J ∘ ′ ∘ σ_J⁻¹ = ′` (H4's `sigma_deriv`, `Split.lean:159`,
for `k = 1`). Concretely, `yᵢ′ = (Pᵢ′/(2Pᵢ))·yᵢ`, and `σ_J` respects it.

**Components.** Every `f ∈ L` is `Σ_S c_S·y_S` uniquely (`c_S ∈ C(x)`, `y_S = ∏_{i∈S} yᵢ`), and
`c_S·y_S = 2⁻ᵏ·Σ_J (−1)^{|S∩J|}·σ_J(f)`.

**Lemma A (splitting).** `f` has an elementary integral over `L` (any constants) iff every
`c_S·y_S` does; the same with constants `C`.
- (⇐) A sum of Liouville forms is one (`HasLF.add`).
- (⇒) Liouville (`liouville_anyConstants`, constants algebraically closed) gives
  `f = v′ + Σ cᵢ·uᵢ′/uᵢ` in `L`. Each `σ_J` is a differential automorphism fixing `C`, so
  `σ_J(f) = σ_J(v)′ + Σ cᵢ·σ_J(uᵢ)′/σ_J(uᵢ)`. The character average is a ℚ-linear combination
  of Liouville forms: `c_S·y_S = (2⁻ᵏ Σ ± σ_J(v))′ + Σ_{i,J} (±2⁻ᵏcᵢ)·σ_J(uᵢ)′/σ_J(uᵢ)`; then
  `hasElementaryIntegral_of_liouville`. For `k = 1` this is H4's proof (`hasElementaryIntegral_odd_iff`).

**Lemma B (descent to the component's field).** For `g ∈ L_S := C(x)(y_S)`: `g` has an elementary
integral over `L` iff over `L_S`.
- (⇐) An elementary extension of `L_S` maps into one of `L`; *our reading*: this needs a transport
  lemma along a differential embedding (ADR 0009 has one for isomorphisms,
  `hasElementaryIntegral_transport`).
- (⇒) The trace from `L` to `L_S`: with `H = Gal(L/L_S)` (the `σ_J` with `|S∩J|` even),
  `|H|·g = Σ_{σ∈H} σ(g) = (Tr v)′ + Σ cᵢ·N(uᵢ)′/N(uᵢ)`, `Tr v`, `N(uᵢ) = ∏_σ σ(uᵢ) ∈ L_S`.
  So `g` has a Liouville form in `L_S`.

**Statement sketch for sign-off** (*our reading*):
- `split_iff`: for a realization `R` of a multi-radical input with independent radicands, and the
  components `compOf S` computed by the run from the stored integrand,
  `HasElementaryIntegralAnyConstants L R.srcVal ↔ ∀ S, HasElementaryIntegralAnyConstants L (R.val (compOf S))`,
  and the same for `HasElementaryIntegral`.
- `descend`: for each `S`, a realization of the component's single-radical input (H10 / G5 in a
  subfield, or Lemma B), so that H8's and G3's meanings transfer.
- The **`integral` direction needs neither**: a component's certificate identity (F3's meaning)
  is an identity in `L` once `y_S := ∏ yᵢ`, since `y_S² = ∏ Pᵢ` and `y_S′ = (Σ Pᵢ′/(2Pᵢ))·y_S`
  hold in `L`; summing the components' identities gives the source's. Only `notElementary` needs
  Lemmas A and B.

## 2. Independence

- **The condition:** no non-empty subset product `∏_{i∈S} Pᵢ` is `c·(square)` in `C(x)` with `c`
  a constant. Over `C(x)` (realizations), constants are squares, so the condition is modulo
  constants: `√(2x)` and `√x` are dependent there. Over `ℚ(x)` the factor sets decide it: write
  each `Pᵢ` by its distinct irreducible `ℚ`-factors with odd exponent; independence iff these sets
  are linearly independent over `𝔽₂` (distinct monic irreducible `ℚ`-polynomials share no roots, so
  the same holds over `C`).
- **A certificate** (*our reading*): pairwise coprime, squarefree, non-constant radicands are
  independent (every subset product is squarefree and non-constant). Bézout pairs for squarefree
  (as `checkCurve`) and for pairwise coprimality; the front end first rewrites radicands to a
  coprime basis (§3), which is where branch questions enter.
- **When it fails:** some `y_j = r·∏_{i∈S} yᵢ` for a rational `r`, up to sign. In a realization
  that sign is a choice: the source `√(x² + x)` and `√x·√(x + 1)` are equal only on part of the
  real line. The field is then generated by a basis, and the source's meaning depends on which
  sign the realization picks. Proposal: the front end refuses dependent radicands (as ADR 0009's
  rule 1 refuses branch-sensitive square factors), unless the source writes the product itself.
  **Corpus: 0 dependent entries** (§4), so the refusal costs nothing here.
- **Constant radicands** (`√2·…`, 83 entries in §9's "general") are constants, not radicals:
  ADR 0012's constant fields, not this splitting.

## 3. Front-end rules (proposed)

1. **Keep products as products.** `√P₁·√P₂` stays two generators; the run forms `y_S = y₁y₂`
   itself. Never merge into `√(P₁P₂)`: the merge is branch-sensitive on the reals, while
   `y₁y₂` is exact in every realization (`(y₁y₂)² = P₁P₂`).
2. **One generator per distinct radicand**, after ADR 0009's rule 1 on each: `√(s²·P) = s·√P` only
   for a positive rational `s`; a non-constant square factor (`√((x+1)²·x)`) is refused, as in
   ADRs 0009/0011 (2 corpus entries).
3. **Independence** checked as in §2; dependent radicands refused; a constant radicand is a
   constant (ADR 0012) or refused.
4. **The numerical cross-check** (ADR 0009's rule 3) at 12 points, with each `√` on its principal
   branch, as now.
5. **The source type.** `XYExpr` has one `y`; the source needs `y i` nodes (a new source type, so
   a definition for sign-off), or one radical per `XYExpr.gen`-like index.

## 4. Triage of the 1,204 square-root entries (untrusted)

**Method:** `notes/research/v2-sqrt-split/split_triage.py` (self-test: 10 cases, exact
recombination, a dependent radicand, a predicted `integral`, and a genus-1 negative control that
must come out `notElementary`). For each entry, exact arithmetic in the multiquadratic algebra
(products; inverses through the `2ᵏ` conjugates and the norm), the components `c_S·y_S`, and
each routed through the **current** front ends and producers: `S = ∅` to v1 (rational); `deg ≤ 2`
to G0-Q's front end, then ADR 0012's; `deg ≥ 3` to stage 2a's producer, then ADR 0013's log
producer (240 s per component). The prediction follows Lemma A. Rubi's kind as in the corpus
runners, except that an antiderivative of `0` (Rubi's "no result") is counted as **no answer**,
not "elementary" (36 entries in the files; 17 here).

| | entries |
|---|---|
| square-root entries (§9's "several radical fields", square roots only) | 1,204 |
| `k` = 1 / 2 / 3 / 4 independent radicands (after reduction) | 1 / 794 / 383 / 26 |
| dependent radicands; branch-sensitive square factors | 0; 2 |
| **one non-rational component** (a single radical in disguise) | **1,198** |
| two or three non-rational components (all genus 0; e.g. `1/(√x + √(x + 1))`) | 6 |

**Components** (1,234 in all): 652 on `y² = P` (595 `notElementary` by stage 2a, 7 `integral` by
stage 2a, 8 `integral` by stage 2b-1, 42 refused for irrational residues: 29 at infinity, 13
finite), 559 genus 0 (all `integral` by G0-Q), 23 rational (v1).

**Predicted answers against Rubi:**

| predicted | Rubi elementary | Rubi special | Rubi: no answer (`0`) |
|---|---|---|---|
| `integral` | **567** | 0 | 0 |
| `notElementary` | 0 | **587** | 8 |
| refused | 2 | 31 | 9 |

- **0 differences.** The 8 `notElementary` entries with no Rubi answer (e.g.
  `√(3 − x + 2x²)/(2 + 3x + 5x²)^(3/2)`, 1.2.1.5 lines 273, 302–304, 309–312) are single genus-1
  radicals `√(Q₁Q₂)` with a stage-2a inconsistency vector: a proved `notElementary` once routed,
  where Rubi returns nothing. (Untrusted until Lean checks them.)
- **The refusals** need number-field constants (irrational residues): ADR 0012's next levels.
- **A side finding for the existing runners:** `rubi_kind` in `scripts/run_hypcorpus.py` and
  `scripts/run_g0qrubialg.py` counts Rubi's `0` as "elementary". No committed answer is affected:
  the 17 such entries in Hyp's corpus are all refused by the front end (rule 1), and none is
  genus 0. A runner that answers them (this splitting) must treat `0` as "no answer".

## 5. Cost and stages (sketch)

| stage | content | reach | Lean lines (*estimate*) | risk |
|---|---|---|---|---|
| **Q1** | definitions: a multi-radical input (radicands, a source with `y i` nodes, the stored components), the independence check (squarefree and pairwise-coprime Bézout pairs), the components computed by the run (exact multiquadratic arithmetic in `Lvl 0`), the meaning (F3's form) | — | 600–1,500 | low–medium (sign-off of the source type) |
| **Q2** | `integral` by the identity: each component's certificate identity (G0's `certVal`, Hyp's `(h + b)·y`, 2b-1's log form) read in `L` with `y_S := ∏ yᵢ`; the sum is the source's | 567 `integral` | 400–1,000 | low |
| **Q3** | `notElementary`: Lemma A (the `σ_J` on `L`, generalizing H4's `liftH`; averaging) and Lemma B (trace and norm to `L_S`, or a realization of the component in a differential subfield) | 587 (+8) `notElementary` | 1,200–3,000 | **medium** (the subfield/transport machinery) |
| **Q4** | front end (§3), runner, corpus files, README | the corpus | 300–500 (+ Python 500–900) | low |

- **Total:** 2,500–6,000 Lean lines; caps of about 3 + 2 + 5 + 2 working days.
- **Order:** Q1, Q2 first (identity only, no new theory), then Q3.
- **A shortcut** (*our reading*): since 1,198 of the 1,204 have one non-rational component, a
  front-end rewrite `√P₁·√P₂ ↦ √(P₁P₂)` would route them to the existing entry points with no
  splitting at all, but that rewrite is branch-sensitive (§3, rule 1) and would need its own
  numerical guard and a statement about which branch the source means. Keeping the product and
  proving Lemma A–B is the sound route; the shortcut is listed for comparison only.

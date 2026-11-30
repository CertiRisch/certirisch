# ADR 0028: integration over nonlinear monomials with classified specials; first instance G0X (`yⁿ = a·e^{qx} + b`)

**Status:** **Signed off (lead, 2026-11-14) as draft v3.** The lead's instruction after the
targeted re-review of v2 ("ready for sign-off"): fix L-1′, L-2′, N-1′, N-2′, re-run the checklist,
and "if no statement changed beyond B5's hypothesis, record ADR 0028 as signed off". v2 → v3
changes only B5's hypothesis (`hK : ConstantsAlgClosed K`), docstrings, plans and the estimate
(the `diff` is in Appendix C), and the checklist re-run is unchanged ("Sign-off record" below).
Nothing is in `Risch/` yet; the build follows the stages and stop triggers of §8.
- **Amended by** `0028-amendment-R-routing.md` (routing, amendments R and R2) and
  `0028-amendment-F-full-certificate.md` (amendment F, signed off 2026-11-20: X9's `integral`
  identity integrates the remainder `w` by ADR 0011 amendment A's `baseInt`; X9 takes `C` with
  `[CharZero C]`; X-S7, X-S9, X-S10 restated over it with their hypotheses unchanged).
- **History:**
  - v1 (`526fe62`) was the lead's brief. The lead answered §11's questions on 2026-11-14
    ("Lead's answers" below).
  - v2 follows the independent review of v1 (`notes/reviews/2026-11-14-adr28.md`: H-1, M-1, M-2,
    L-1, L-2, N-1, N-2), as the lead resolved it ("Review of draft v1" below).
  - v3 follows the targeted re-review of v2 (`notes/reviews/2026-11-14-adr28v2.md`: L-1′, L-2′,
    N-1′, N-2′), as the lead resolved it ("Review of draft v2" below). **The only statement
    change is B5's new hypothesis `ConstantsAlgClosed K`**; the rest is plans and docstrings.
- **Branch:** `adr28-nonlinear-monomial` (`~/scratch/wt-adr28`).
- **Number:** 0028, reserved on `main` in `08b15e3` (rule 14b). 0027 is the torsion-complete
  session's, recorded in the same commit from observation of `adr27-torsion-complete`.
- **Files:**
  - draft `~/scratch/adr28/Draft.lean` (Appendix A);
  - tests `~/scratch/adr28/CorpusBody.lean` and `TestsBody.lean` (Appendix B);
  - mutants `~/scratch/adr28/mutants.json`;
  - commands and outputs (Appendix C);
  - statement-level controls `~/scratch/adr28/Ctrl.lean` (Appendix D, new in v2: the review's
    `d/Ctrl.tail`, adapted).
- **Follows:**
  - the spike `spike/mixed-core` (`~/scratch/spike-mixed-core/REPORT.md`, 2026-11-14), whose
    first target G0X the lead agreed (2026-11-14);
  - the lead's instruction to assess the general nonlinear framing first (§1).
- **Cites:**
  - ADR 0004 (D2 `MonomialExt`; H7, H8);
  - ADR 0005 (S23 `IsSpecialPoly`; Phase 3's `Frac.derivation`, `rdeBase`);
  - ADR 0008 (`Expr`, `ExpLog`, `integrateExpr_sound`'s hypotheses);
  - ADR 0010 (F3: `integral` states the identity);
  - ADR 0014 (F1 `radNode?`, `linExp?`);
  - ADR 0022 (T2 `chooseQ`);
  - ADR 0024 / ChangeGen (`not_changeGen_tower`).

## Summary

- **Framing (§1).**
  - **Generic layer:** the reduced-form theorem **G1**, for any nonlinear monomial `t` (`deg η ≥ 2`)
    whose specials are *classified* by a polynomial `S` (N2) with no cancellation at `S`'s factors
    (N3). The classification is a **proved lemma per family**, never a run-time certificate.
  - **One family: Bernoulli monomials** `Dt = α·t + β·t^{n+1}`, the form of every radical linear in
    an exp or log monomial (B1–B4).
  - **One instance: G0X** (X1–X9), integrands over `ℚ(x)(e^{qx}, (a·e^{qx} + b)^{1/n})`.
  - **Fully general nonlinear `η` is not cheap at the decision layer**, and is not proposed (§1).
- **The instance's input type and realization (for sign-off):**
  - an `Expr` front end `toG0X`, computed from `e` (rule 9c);
  - the model `ℚ(x)(t)` (`Lvl 1`) with the derivation `Dη = Frac.derivation η`, a local value and
    **not an instance**;
  - the realization statement X-S1, an injective `ρ : ℚ(x)(t) → L` respecting `Dη`.
- **The decision:** the chain (X7), ADR §2.4 of the spike. **v2 restates it functionally**
  (review L-1): a recursion per class, returning `Except`.
  - Classes `j ≢ 0 (mod n)` by division alone.
  - Class 0 by v1's `rdeBase` over `ℚ(x)`.
  - `integral` is returned only after an exact identity check in `ℚ(x)(t)`.
  - X-S2 and X-S3 are now **proved** in the draft (the calibration L-1 asked for).
- **The meaning (v2, review H-1):** X9's `∃ ρ` now carries the source equation `e = ρ(F)`.
  - With it the meaning reads the certificate exactly (X-S9) and in every realization (X-S10),
    the `∃ R ∧ ∀ R` pattern of ADRs 0014/0017. Both are proved.
  - v1's form held, for `n = 2`, for the certificate read on the other square root.
- **The guard (X4):** `b` is not a `d`-th power for any prime `d ∣ n`, checked on Yun's
  multiplicities. Its control is O3: without it, the chain answers `notElementary` on the
  elementary `(x − 2)/√(eˣ + x²)`.
- **Reach, measured through the draft's Lean run (`runG0X`):**
  - **16 of 16** shape-(c) entries: 10 `integral`, 6 `notElementary`. These are exactly Rubi's
    answer kinds (10 elementary, 6 no result).
  - Today's Lean entry points answer **reports** on all 16: `integrateExpr` `expRoot`
    (rootOverLog), and the router `report rootOverLog` (`corpus/explog_expr_results.json`,
    `route_results.json`, `d374cbf`).
  - So these are report → answer changes. No `integral`/`notElementary` flip (rule 14).
- **Tests and mutants (v2):**
  - 87 `#guard`s in Appendix B and 17 in Appendix D, all pass;
  - 32 mutants from the shared harness (§6 item 8).
- **Estimate (v2):** 6 stages, caps 2 + 6 + 4 + 3 + 4 + 2 = 21 days, 3,500–7,000 Lean lines. X4
  is split in two (review L-2). The generic framing costs about +400–800 of them (§1).

## 1. Framing: nonlinear monomials in general?

**Question (lead, 2026-11-14):** can the ADR be framed for nonlinear monomials in general (`Dt` a
polynomial of degree ≥ 2, with a checked classification of the specials), with `yⁿ = aθ + b` as
the first instance, at little extra cost?

**Answer: yes for the reduction layer and for the Bernoulli family; no for the decision layer for
arbitrary `η`.** So the ADR is framed in three layers.

| layer | general in | cost over a G0X-only ADR | why |
|---|---|---|---|
| **G1, the reduced form** | any `η`, `deg η ≥ 2`, given N2 + N3 | small (+200–400) | its proof is Bronstein SI-I Thm 5.7.1's argument at normal places, already generic in `η` in `Risch/Monomial/` (`valuation_le_one_of_deriv_le`, `eq_zero_of_valuation_sum_le_one`, Liouville form), plus N3 at `S`'s factors. G0X's proof needs exactly this anyway |
| **B1–B5, Bernoulli monomials** | any differential field `K`, char 0; any `α, β` with **`α` integrable over `K`** (v2, review M-1) | ≈ 0 (+100–300 for B2′, B5) | Lemmas D, E (spike, proved) are already stated for arbitrary `K, α, β, b`. B2′ (no particular solution: only `t` is special) is Lemma A′, a ten-line variant. It covers radicals linear in **any** exp or log monomial over **any** tower base: there `−nα = a′/a + θ′/θ` with `θ′/θ = g′`, so `α` is integrable (the review's observation). Without `hα`, B4 is false (counterexamples (a), (b), §5) |
| **the decision (chain)** | Bernoulli only | — | see below |

**Why not the decision layer for general `η`:**
1. **No checkable classification of specials.** Special polynomials are the invariant algebraic
   curves of `t′ = η(t)` (Darboux polynomials). There is no general degree bound (the Poincaré
   problem), so no run-time certificate can say "these are all". A classification is a theorem
   per family (B2 here), which is what N2 makes explicit.
2. **Poles at non-linear specials need RDEs over algebraic extensions of `K`** (the residue field
   `K[t]/(p)`), i.e. a Risch DE on a curve (B90 p.150's Laurent matching). For G0X the only
   special pole is at `θ = 0` (`1 − btⁿ`), and the first input type excludes it (stage X5c).
3. **The coefficient system is banded, not graded.**
   - For Bernoulli `η`, `D(tᵐ)` touches only degrees `m` and `m + n`, so the eigenclasses
     `m mod n` decouple. Classes `j ≠ 0` are solved by division; class 0 by first-order RDEs.
   - For general `η` the free `v₀` couples into every lower degree, giving a higher-order linear
     ODE over `K`, which is not in the repo.
   - Several special logs also need ConstantSystem.
- **The extra cost of the general decision layer:** points 2–3 are new mathematics (an RDE on a
  curve, rational solutions of linear ODEs). That is not "little extra cost", and there is no
  second instance in the corpus.

**What the framing buys:**
- G1 and B1–B4 are reusable as they stand for the next instances: a radical linear in `log x`;
  linear in a deeper monomial (`k = ℚ(x, θ₁)`); or the non-elementary nonlinear monomials of
  Bronstein ch. 5.11.
- Each future family adds only its classification lemma (N2), its no-cancellation lemma (N3) and
  its chain.

## 2. Context

- **The spike** (`spike/mixed-core`, REPORT.md §§1–2):
  - every shape-(c) corpus entry has a radicand linear in `θ = eˣ`;
  - so `ℚ(x)(θ, y) = ℚ(x)(t)`, `t = y⁻¹`, is a single nonlinear monomial over `ℚ(x)`;
  - Bronstein SI-I calls the nonlinear case with specials incomplete (p.136). Here the specials
    are explicit, and no torsion, B90 or RDE on a curve is needed.
- **Today:** `integrateExpr` and the router refuse all 16 with a checked report (`rootOverLog`):
  the radicand contains `eˣ`, so v1's towers cannot hold it.
- **ADR 0010** handles a radical in `θ₀` alone (`x` allowed outside). A radicand with constant `b`
  is ADR 0010's domain. Here `b` must be non-constant and not a power (X4).
- **Correction to the spike's REPORT.md §3:** "`√(e^{3x} + x)` needs torsion over `ℚ(x)`" is
  wrong.
  - With `e^{3x}` the only exponential, `q = 3` and the radicand is linear in `θ = e^{3x}`; it is
    in G0X (test: `1/√(e^{3x} + x)` → `notElementary`; `D√(e^{3x} + x)` → `integral`).
  - A genuinely cubic radicand needs another exponent present, e.g. `e^{3x} + eˣ + x`, or `eˣ`
    elsewhere in the integrand. Both are refused here (tests).
  - The spike's report is corrected accordingly.

## 3. Definitions for sign-off (Lean text: Appendix A)

| | name | what |
|---|---|---|
| N1 | `IsNonlinear` | `2 ≤ deg η` |
| N2 | `SpecialSupport η S` | every monic irreducible special `p ≠ t` divides `S` (uses ADR 0005's S23 `IsSpecialPoly`) |
| N3 | `NoCancelAt η p` | with `Dp = λp`, `p ∤ w`, `k ≥ 1`: `p ∤ Dw − kλw` |
| N4 | `IsLaurent` | `f·tˢ` is a polynomial, in ADR 0004's `MonomialExt K η` |
| B1 | `bernoulliEta`, `HExp` | `η = αX + βX^{n+1}`; (F3): no nonzero `f ∈ K` with `f′ = N(−nα)f`, `N ≥ 1` |
| X1 | `etaP`, `Dη` | `η` over `ℚ(x)`, executable; `Dη = Frac.derivation (etaP α β n)` on `Lvl 1`. **Not an instance** |
| X2 | `G0XProblem`, `thetaRs`, `radNodes` | the problem `(q, A, n, a, b, F)`, all computed from `e`; the exponents (ADR 0014's `linExp?`); the radical nodes with `c ∉ ℤ` (ADR 0014's `radNode?`) |
| X3 | `Term`, `addTerm`, `addSum`, `mulSum`, `powSum`, `nf` | the normal form `Σ c_γ(θ)·A^γ`, `c_γ ∈ ℚ(x)(θ)`: `exp(rx) ↦ θ^{r/q}`, `exp(c·log A) ↦ A^c`, `x` allowed anywhere; refuses another `exp`/`log`, a non-multiple exponent, and the inverse or negative power of a multi-`γ` sum |
| X4 | `linTheta`, `sqfMults`, `notPowerGuard` | `A = a·θ + b` (degree exactly 1); **the guard** (§4) |
| X5 | `substTheta`, `IsLaurentB`, `toG0X` | `θ ↦ (t^{−n} − b)/a`, `A^γ ↦ t^{−nγ}`; Laurent check; the front end. `q` is ADR 0022's `chooseQ`; `n` the lcm of the radical denominators |
| X6 | `alphaOf`, `betaOf` | `α = −(a′/a + q)/n`, `β = ((a′/a + q)b − b′)/n` |
| X7 | `ChainOut`, `ChainErr`, `tPow`, `coeffAt`, `look`, `classDesc`, `topDown`, `classNZ`, `classesNZ`, `bottomUp`, `chainCore`, `chain` | the decision (§5). **v2: functional** (review L-1), a recursion per class returning `Except ChainErr`. `notElementary` cites the failing equation `E_deg`, `deg ≡ cls (mod n)` (review N-1) |
| X8 | `G0XResult`, `runG0X` | front end, then chain; `failed` becomes `refused` |
| X9 | `G0XResult.Holds` | the meaning (below; **v2: with the source equation**, review H-1) |

**The meaning (X9):**
- **`integral`:**
  - `HasElementaryIntegral L (e.eval S X)` (constants contained, as v1's `integral`), **and**
  - the certificate's identity in `L` (ADR 0010 F3's style): for some ring hom
    `ρ : ℚ(x)(t) → L` with `ρ x = X`, `ρ ∘ Dη = ′ ∘ ρ`, `ρ(t)⁻ⁿ = A`'s value **and
    `e = ρ(F)` (the source equation, v2)**, `e = (ρ v)′ + c₀·ρ(t)′/ρ(t) + ρ(w)`.
  - **Why the source equation (review H-1):**
    - `ρ(t)⁻ⁿ = A` pins `ρ(t)` only up to an `n`-th root of unity. For `n = 2` the flip
      `t ↦ −t` respects `Dη`.
    - So v1's form held for the certificate read on the other branch (`−2x·√u` for R-exp-1244),
      which the run's own check rejects.
    - With `e = ρ(F)` and `ρ` injective, the meaning holds only if the certificate's identity is
      exactly `F` (X-S9, proved), and then the identity holds in every realization that reads
      `e` as `F` (X-S10, proved). That is the `∃ R ∧ ∀ R` of ADRs 0014/0017.
- **`notElementary`:** `¬ HasElementaryIntegralAnyConstants L (e.eval S X)`.
- **`refused`:** nothing.

## 4. The "b is not a power" guard (X4) and its control

**What it checks.**
- `n = 2` or `n` is odd.
- For every prime `d ∣ n`, some non-constant squarefree factor of `b`'s numerator or denominator
  (Yun, validated by `squarefreeFactor`) has multiplicity not divisible by `d`.
- If Yun's check fails, the guard fails, and so the input is refused.

**Why it suffices (X-S6, Capelli).**
- Squarefree factors stay squarefree over `C ⊇ ℚ`, so `b` is not a `d`-th power in `C(x)`.
- So `Xⁿ − b⁻¹`, hence `1 − btⁿ`, is irreducible over `C(x)`.
- **The Mathlib lemmas** (`#check`ed, Appendix C): `X_pow_sub_C_irreducible_of_prime` for `n = 2`,
  and `X_pow_sub_C_irreducible_iff_forall_prime_of_odd` for odd `n`. Mathlib has no lemma for even
  `n ≥ 4`: that is Capelli's `−4c⁴` case, mathematically covered by `d = 2` since
  `−4 = (1 + i)⁴` in `C`, but it would be new library work. So **even `n ≥ 4` is refused** (a
  follow-up). The corpus has `n ∈ {2, 3}`.
- Then the only specials are `t` and `1 − btⁿ` (B2), and the log span collapses to `c₀·t′/t + w`
  (B4).

**What it excludes** (refused, with tests):
- `b = x²` (n = 2); `b = x³` (n = 3); any `b` with even `n ≥ 4` (e.g. `x` with `n = 4`);
- `b` constant: constants are powers in `C`. With `b ∈ ℚ` the input is ADR 0010's shape anyway.

**The control (O3, Appendix B):**
- `(x − 2)/√(eˣ + x²) = D log((y − x)/(y + x))` is elementary: `1 ∓ x·t` are specials whose logs
  have class-1 components.
- The front end refuses it (guard).
- The chain run *without* the guard on the same `F = (x − 2)·t` (`a = 1`, `b = x²`) answers
  `notElementary`, which is wrong. So the guard is necessary, and this is a permanent test.
- The control's control: the same chain on `b = x` (N2's `F = t`) answers `notElementary`, which is
  correct there.

**Mutants:** M1 (guard removed), M2 (`any → all`), M3 (denominator ignored), M23 (the
`n = 2 ∨ n odd` condition removed); see §6 item 8.

## 5. Statements for sign-off (Appendix A)

| | name | statement |
|---|---|---|
| G1 | `nl_reduced_iff` | any nonlinear `η` with `SpecialSupport η S`, `S ≠ 0`, N3 at `S`'s monic irreducible factors, constants `C` algebraically closed (`hconst`, `hC`): a Laurent `f` has an elementary integral (any constants) iff `f = v′ + Σ cᵢ·uᵢ′/uᵢ`, `v` Laurent, `cᵢ ∈ C`, `uᵢ ≠ 0` dividing a power of `t·S` |
| B2 | `bernoulli_specialSupport` | `b′ = −nαb − nβ`, (F3) ⇒ `SpecialSupport η (1 − btⁿ)` (**Lemma D; proved in the spike**, `special_dvd`) |
| B2′ | `bernoulli_special_eq_X` | no `s ∈ K` with `s′ = −nαs − nβ` ⇒ `SpecialSupport η 1` (Lemma A′) |
| B3 | `bernoulli_noCancel` | `NoCancelAt η p` for monic irreducible `p ∣ 1 − btⁿ` (**Lemma E; core proved in the spike**, `no_cancel_at_special`) |
| B4 | `bernoulli_reduced_iff` | Theorem NL: with `β, b ≠ 0`, `hb`, (F3), `1 − btⁿ` irreducible, **and `hα : α` integrable over `K` (v2, review M-1)**: Laurent `f` integrable ⇔ `f = v′ + c₀·t′/t + w`, `v` Laurent, `c₀ ∈ C`, `w ∈ K` integrable over `K` |
| B5 | `hasElementaryIntegralAnyConstants_lincomb` | **v2:** `C`-linear combinations of integrable elements of `K` are integrable (the closure lemma B4's proof uses). **v3 (re-review L-1′): assumes `ConstantsAlgClosed K`** |
| X-S1 | `toG0X_sound` (amended: A1) | **the realization**: injective `ρ : ℚ(x)(t) → L`, `ρ x = X`, `ρ ∘ Dη = ′ ∘ ρ`, `ρ(t)⁻ⁿ = A(X)`, `A(X) = a(X)·e^{qX} + b(X)`, `e(X) = ρ(F)` |
| X-S2 | `runG0X_integral_eq`, `runG0X_notElementary_eq` | provenance: the answer is the chain's on the computed problem. **Proved (v2)** |
| X-S3 | `chain_integral` | the chain's `integral` is its identity `Dη v + c₀·Dη t/t + w = F` (exact, in `Lvl 1`). **Proved (v2)** |
| X-S4 | `chain_notElementary` | on every computed problem, `notElementary` ⇒ no Laurent `v`, `c₀ ∈ ℚ`, `w ∈ ℚ(x)` with that identity |
| X-S5 | `g0x_side` | every computed problem has `n ≥ 2`, `β ≠ 0`, `b ≠ 0`, `b′ = −nαb − nβ`, and (F3) |
| X-S6 | `notPowerGuard_irreducible` | guard ⇒ `1 − b·tⁿ` irreducible over `C(x)`, `C` algebraically closed (Mathlib's Kummer lemmas; `n = 2` or odd) |
| X-S7 | `runG0X_sound` | every answer holds, under `integrateExpr_sound`'s hypotheses (`C`, `hconst`, `hC`, `S`, `X`, `hX`, `hgen`, `hdef`) |
| X-S8 | `runG0X_total` | on an accepted input, the run never refuses |
| X-S9 | `integral_holds_reads` | **v2 (review H-1, R1):** if X9 holds, the certificate's identity is exactly `F` in `ℚ(x)(t)`, for every `n`. **Proved** (with the helper `rho_ident`) |
| X-S10 | `integral_holds_forall` | **v2 (review H-1, R3):** if X9 holds, the identity holds in every realization that respects `Dη` and reads `e` as `F` (the `∀ R` half). **Proved** |

**Proof plans.**
- **B2, B3:** the spike's `special_dvd` and `no_cancel_at_special` (`spike/mixed-core/lean/AlgExp.lean`),
  restated with N2/N3's shape.
- **B2′:** Lemma A′. For algebraic `s` with `s′ = As + B`, the minimal polynomial's
  `p_{d−1}` satisfies `(−p_{d−1}/d)′ = A(−p_{d−1}/d) + B`, the same `R = cP` argument as
  `minpoly_coeff_deriv`.
- **G1 (⇒):**
  1. Liouville over `K(t)` with constants `C` (ADR 0004's H4/H7).
  2. At a normal `p`, `v` has no pole and the residues `Σ cᵢ·ord_p uᵢ = 0`; the repo's generic
     lemmas apply, and a ℚ-basis rewrite drops normal factors (Bronstein Thm 5.7.1).
  3. At `p ∣ S`, N3 gives no pole of `v`.
  4. So `v` is Laurent and the `uᵢ` are special or in `K`, and by N2 they divide `(t·S)^N`.
- **G1 (⇐):** H8.
- **B4 (v2):**
  - (⇒) G1 with `S = 1 − btⁿ`, irreducible. The log span is
    `{t′/t, S′/S} + {κ′/κ : κ ∈ K}`, and `S′/S = nβtⁿ = n(t′/t − α)`. So
    `f = v′ + (c₀ + nc₁)·t′/t + w` with `w = −nc₁α + Σ dⱼκⱼ′/κⱼ`.
  - `w` is integrable over `K` by `hα`, the logs, and B5. **This is where `hα` is needed**
    (review M-1). v1's proof sketch claimed `w`'s integrability "by B4's own reduced form",
    which is circular and false: counterexamples (a) and (b).
  - (⇐) **v3 (re-review L-1′):** H7 (`liouville_anyConstants`) puts `w` in Liouville form over
    `K` (`ConstantsAlgClosed K` follows from `hconst` and `hC`: `Const(K) ⊆ Const(K(t)) = C`).
    Adding `v′ + c₀·t′/t` gives `f`'s Liouville form over `K(t)`, and H8
    (`hasElementaryIntegral_of_liouville`) gives the integral. v2's "with `w`'s integral
    adjoined" would have needed lifting an extension of `K` to one of `K(t)`.
- **B5 (v3):** H7 for `a` and `b` (needs `ConstantsAlgClosed K`), the `C`-combination of the two
  Liouville forms (`c·cᵢ` is constant by `hconst`), then H8. About 20 lines.
- **X-S1:**
  - `q·X ∈ S.A`: `q` is one of `e`'s exponents, so `exp(qX)` is a node, defined by `hdef`.
  - **The branch:** the radical nodes `exp(cᵢ·ℓ)`, `ℓ = log A`, lie in `S.A`, hence so does
    `g·ℓ` for `g = gcd(cᵢ) = d/n` (with `gcd(d, n) = 1`). Then `y := E(gℓ)^u·A^w` with
    `1/n = u·g + w` (Bézout), and `E(cᵢℓ) = y^{n·cᵢ}`.
  - **Transcendence:**
    - `X` is transcendental over `ℚ`, since `X′ = 1`.
    - `t = y⁻¹` is transcendental over `ℚ(X)`. If not, `θ = (t⁻ⁿ − b)/a` would be algebraic over
      `C(X)` with `θ′ = qθ`, and Lemma B with Lemma C over `C(X)` rules that out.
    - So `ρ` (Frac's universal property) is an injective ring hom.
  - `ρ ∘ Dη = ′ ∘ ρ`: the chain rule on `t = A^{−1/n}` (spike §2.1).
  - `e = ρ(F)`: `nf`'s evaluation (as ADR 0022's S2).
- **X-S3: proved in v2.** `unfold chain`, split on `chainCore`'s result, then `split_ifs`: the
  only `.integral` is under the identity `if`. Three cases, no loop reasoning (review L-1's
  calibration).
- **X-S2: proved in v2,** by the same unfolding of `runG0X`.
- **X-S4 (v2: on the functional chain):** one induction per recursion (`topDown`, `bottomUp`,
  `classesNZ`), with the association list's invariant `look acc m = v_m`.
  - **Its first lemma (v3, re-review L-2′): the coefficient formula.** For Laurent `v ∈ Lvl 1`,
    `coeffAt (Dη v) m = v_m′ + mα·v_m + (m − n)β·v_{m−n}`. That is Bronstein Lemma 3.4.2's
    computation on `Frac`/`CompPoly` representations: `tPow`, `num.coeff`, and `Frac.derivation`
    on a monic `tˢ` denominator. No repo lemma gives it for `Frac.derivation` with a general `η`.
    It is in X4a's estimate.
  - **The dispatch of `chainCore`'s `noSol` exits** (the re-review's calibration,
    `~/scratch/review-adr28v2/d/Loop2.lean`, about 80 lines, standard axioms): a `noSol j m`
    comes from one class (`classNZ_error`, `classesNZ_error`), from `bottomUp`, or is the `c₀`
    exit `(0, n)` (`chainCore_noSol`). Adopted at X4a.
  - Class `j ≠ 0`:
    - `v` is determined top-down. Each step is forced, since `(m − n)β ≠ 0`.
    - The top degree is `≤ hi − n` (Bronstein Lemma 3.4.2).
    - Below `lo`, `v_m = 0`: `v_m′ = −mα·v_m` and (F3) on `v_mⁿ`.
    - So the chain's `v` is the only candidate, and its bottom check is exact.
  - Class 0:
    - `rdeBase_no` is exact.
    - Each class-0 RDE solution is unique by (F3).
    - `c₀` is forced, and must be in `ℚ = Const(ℚ(x))`.
- **X-S5:** Lemma C (`eq_zero_of_wronskian_eq`, spike, proved) on `f/aᴺ`, with `q ≠ 0`; `β = 0`
  would give `(b/a)′ = q·(b/a)`.
- **X-S6:** reverse `1 − btⁿ` to `tⁿ − b⁻¹`; then `X_pow_sub_C_irreducible_of_prime` (`n = 2`) or
  `X_pow_sub_C_irreducible_iff_forall_prime_of_odd` (odd `n`). Both are `#check`ed or located
  (Appendix C). Their hypothesis "not a `d`-th power in `C(x)`" follows from the multiplicities
  (squarefree factors stay squarefree over `C`).
- **X-S7:**
  - `integral`: X-S1 and X-S3 give the identity in `L`. H8 then gives `HasElementaryIntegral L`:
    `w ∈ ℚ(X)` integrates with `C ⊆ L`'s constants, and `log ρ(t)` adds none.
  - `notElementary`: B4 over `K = C(X)` (with X-S5, X-S6, and `hα` because `α ∈ C(X)`), plus X-S4
    transferred from `ℚ(x)` to `C(x)` **exit by exit** (v2, review L-2; the v1 plan's "basis
    component of a ℚ-basis of constants" fails for transcendental constants such as
    `1/(x − π)`):
    - **class `j ≢ 0` and `c₀`:** these values are computed from `F` by field operations, and
      the chain's uniqueness argument holds over `C(x)` (same (F3), same `β ≠ 0`). So the same
      values are forced over `C(x)`: the class-`j` bottom check and the requirement
      `c₀ ∈ C ∩ ℚ(x) = ℚ` transfer;
    - **the class-0 RDEs:** a solution `y ∈ C(x)` of `y′ + fy = g` with `f, g ∈ ℚ(x)` has
      poles only at poles of `f, g` (and the bounded part at `∞`), so `y ∈ C ⊗_ℚ ℚ(x)`. Its
      component on `1` in a ℚ-basis of `C` containing `1` solves the RDE over `ℚ(x)`. So
      `rdeBase_no` transfers;
    - **(F3) over `C(X)` (v3, re-review N-2′):** B4's `hexp` is used over `K = C(X)`, while X-S5
      states (F3) over `ℚ(x)`. Lemma C's core `eq_zero_of_wronskian_eq` is generic in the field,
      so (F3) holds over `C(X)` by the same argument (`f/aᴺ` with `g′ = Nq·g`, `q ≠ 0`); `hb` is
      an identity carried by the field map `ℚ(x) → C(X)`;
    - then no elementary integral over the subfield `B = C(X, t) ⊆ L`.
  - **Then `L`:** by `hgen`, `L = B(ℓ)` with `ℓ = log A`. So `L` is an elementary tower over `B`
    (one log), and `not_changeGen_tower` with `s = 1` transfers the answer to `L`.
- **X-S8:** `rdeBase_spec` (`NoUndec`, no `err`), and the identity holds by construction of `w`.

## 6. Pre-sign-off checklist (CLAUDE.md), run on draft v3

### 1. Rule 9c table

| input | kind | where from |
|---|---|---|
| `e` | problem | the user |
| `q`, `A`, `n`, `a`, `b`, `F` (`G0XProblem`) | problem data | **computed from `e`** by `toG0X` (X2–X5) |
| `α`, `β` | problem data | computed from `P` (X6) |
| `v`, `c₀`, `w` | witnesses | **computed by the chain** (X7) and checked there by the exact identity. No producer, no supplied data |
| the RDE answers | sub-problems | `rdeBase (mα) rhs` with `m`, `rhs` computed by the chain from `F` |

There are no untrusted producers. `notElementary` cites `(cls, deg)`, an equation of the
computed problem.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | result |
|---|---|
| no `θ` (`x·√(x+1)`) | refused (that is G0's domain) |
| no radical (`x·eˣ`) | refused (v1's domain) |
| two radicands | refused (also mutant M9) |
| radicand quadratic in `θ` (`e^{2x} + eˣ + x`) | refused |
| radicand cubic in `θ` (`e^{3x} + eˣ + x`, and `e^{3x} + x` with `eˣ` outside) | refused: genus ≥ 1 over `ℚ(x)`, the follow-up of §9 |
| `b = 0` (`√(x·eˣ)`, `√(eˣ)`) | refused (reducible: `y` hyperexponential) |
| `a = 0` (no `θ` in the radicand) | refused |
| integer exponents only (`exp(2·log u)`) | refused |
| pole at `θ = 0` (`e^{−x}/√u`) | refused (stage X5c) |
| a normal place (`1/(1 + √u)`) | refused (stage X5b) |
| another `log`; `exp(x + 1)` | refused |
| zero integrand (`0·√u`) | `integral` (`v = 0`, `c₀ = 0`, `w = 0`: degenerate witnesses accepted correctly) |
| `q = 1/2` | `integral` on `D√(e^{x/2} + x)` |
| `q` not the first exponent (`e^{2x}·√u`) | `q = 1` by `chooseQ` (mutant M21) |
| radical exponents `1/2` and `1/3` together | `n = 6` (mutant M22) |
| `b` a power (`x²`, `x³` with `n = 3`, a constant); any even `n ≥ 4` | refused (guard) |
| characteristic `p` | excluded: `ℚ(x)` with `d/dx` is fixed by the input type; B1–B5 assume char 0 |
| **the zero derivation (v2, corrected; review M-1)** | v1's row said B1–B4's hypotheses exclude it because "(F3) fails when `α = 0`". **That was wrong:** (F3) holds under the zero derivation whenever `α ≠ 0`. The review's counterexample (a) (**v3, re-review N-1′:** `K = C` algebraically closed, e.g. `ℚ̄`, zero derivation, `α = 1`, `β = −1`, `b = 1`, `n = 1`; v2 wrote `K = ℚ`, which cannot satisfy B4's `IsAlgClosed C` and `hC`) satisfies every hypothesis of v1's B4, while v1's B4 is false there. v2's B4 adds `hα`, which fails there (`1` has no elementary integral over `(C, 0)`). **Machine-checked, over `ℚ ⊂ C`** (the identities are rational, so they hold verbatim over `C`), in Appendix D §6: `ceA_hb`, `ceA_hexp`, `ceA_irr` (the other hypotheses hold; standard axioms), and `#guard`s in the executable model `Frac ℚ` (`t′ = t − t²`; `(log(t/(1 − t)))′ = 1`, so the left side is integrable; `S′/S = −t`). The failure of `hα` is argued, not machine-checked |

**Inputs outside the call-site shape.**
- X-S3 is stated for any `α, β, n, F`.
- X-S4 states the call-site invariants as its hypothesis `toG0X e = some P`, which is where its
  proof needs (F3) and `β ≠ 0` (X-S5).

### 2b. Statement-level controls (v2; Appendix D, `~/scratch/adr28/Ctrl.lean`)

Compiled after A and B. Sections 1–4 and R2 are the review's `d/Ctrl.tail`, adopted. Every theorem
is on the standard axioms, except R2, which uses the draft's `sorry`'d X-S1 by design.

| control | what it shows |
|---|---|
| `#guard`s §1 | R-exp-1244's certificate `v = 2x·t⁻¹`; its identity is `F`; the branch forgery `−2x·t⁻¹`'s identity is not `F` but is exactly `F` flipped; the perturbations `c₀ + 1`, `w + 1`, `v + t⁻¹` give neither |
| `HoldsV1` (local copy of v1's X9) | what v1's meaning was |
| F1 `holds_flip`, `holds_forgery_1244` | **v1's meaning** holds for `t ↦ −t` of any certificate when `n = 2`, concretely for the forgery (the finding H-1) |
| F2 `holds_reads_upto_flip`, F3 `holds_w_succ_false` | v1's meaning read the certificate only up to the flip, and rejected `w + 1` |
| **F1′ `holds_v2_rejects_forgery`** (new) | **v2's meaning rejects the forgery**: by X-S9, given the `#guard`ed `ident ≠ F` |
| R2 `holds_exists_from_plan` | v2's `∃ ρ` part follows from X-S1 (sorry'd) and X-S3 (proved) |
| R1, R3 | are now the draft's X-S9 `integral_holds_reads` and X-S10 `integral_holds_forall`, proved |
| M-1 (a): `ceA_hb`, `ceA_hexp`, `ceA_irr` and 3 `#guard`s | counterexample (a) to v1's B4 satisfies B4's other hypotheses (above) |

**Negative controls on the controls:** the review ran `d/Ctrl_neg{1,2,3}.lean` (each exit 1).
For v2 the meaning-level negative control is mutant M25 (the source equation removed): it breaks
X-S9's proof (Appendix C).

### 3. Honest-input controls

- **For the `notElementary` exits:**
  - class `j ≠ 0` bottom: C3, C4, C5, C6, C7 and the corpus' 10;
  - class-0 RDE `no`: C10, C11 (RDE solvable);
  - `c₀ ∉ ℚ`: C9 (`c₀ = −2`).
- **For the refusals:**
  - `e^{2x} + x` and `e^{3x} + x` are *accepted*, since they are linear in `θ = e^{qx}`;
  - `q = 1/2` is accepted.

### 4. No unstated signatures

Every definition is covered by a statement:
- N1–N4 by G1;
- B1 by B2–B4;
- X1–X9 by X-S1–X-S8.

### 5. Path coverage

- **End to end:** R-exp-1244 goes `toG0X` → chain, class 1 only → identity → `integral`.
- **Class-0 RDE path:** C10 (`eˣ` gives an RDE at degree −2).
- **v2 (review M-2): the paths v1 overstated, each now tested by the review's X1–X4 (Appendix B):**
  - two coupled class-0 RDEs (X2, `D(u²/(x² − x) + √u)`, degrees −4 and −2);
  - class 0 at degrees `≥ 2n` (X1, `D(1/u + √u)`);
  - a non-constant `a` (X3, `D√(x²·u)`, `a = x²`);
  - `.inv` of a radical (X4, R-exp-1244 written with `.inv`).
  
  v1's "class-0 RDE path: C10" exercised one degree, and nothing reached the class-0 top-down
  part.
- **The `notElementary` exits:**
  - class bottom: R-exp-1246, 1247, 1248, 1251, 1255, 1266;
  - RDE `no`: N7;
  - `c₀`: N8.
- **The guard:** O1, O3.
- **Fate table against the README:** G0X is new and makes no README claim to check. The README
  row for the mixed case is written at stage X5.

### 6. Stand-ins

None. The chain calls v1's `rdeBase`; nothing is hand-supplied.

### 7. Failure-site table

| failure site | effect | excluded by |
|---|---|---|
| the radical nodes read with different roots (branches) | `e ≠ ρ(F)` | `toG0X_sound` |
| `x` read as a constant, or `θ` as `x` | a wrong problem | `toG0X_sound` |
| a radicand not linear in `θ` read as linear | a wrong `a`, `b` | `toG0X_sound` (`A(X) = a(X)·e^{qX} + b(X)`) |
| `q` not dividing an exponent | `θ^{r/q}` with `r/q ∉ ℤ` | `toG0X_sound` |
| a pole at `θ = 0` or a normal place dropped | `F` not `e` | `toG0X_sound` (`e = ρ F`) |
| `b` a power: specials `1 ∓ ct` missed | a false `notElementary` (O3) | `notPowerGuard_irreducible`, `bernoulli_reduced_iff` |
| a special polynomial outside `{t} ∪ factors(1 − btⁿ)` | a missed log term | `bernoulli_specialSupport` |
| `v` with a pole at `θ = 0` cancelling | a missed `v` | `bernoulli_noCancel` |
| cancellation in a homogeneous RDE (F3 fails) | a non-unique or missed solution | `g0x_side`, `chain_notElementary` |
| `β = 0` (a linear `t`) | division by zero in the chain | `g0x_side` |
| algebraic constants in the Liouville form | `notElementary` too strong | `bernoulli_reduced_iff`, `runG0X_sound` |
| `rdeBase` `undecided`/`err` read as `no` | a false `notElementary` | `chain_notElementary`, `runG0X_total` |
| `c₀` not a constant accepted | a false `integral` | `chain_integral` |
| an `integral` without its identity | a false `integral` | `chain_integral`, `runG0X_sound` |
| `notElementary` true over `ℚ(x)(t)` but not over `L` (which contains `log A`) | an `L`-level overclaim | `runG0X_sound` (via `not_changeGen_tower`) |
| a chosen sub-problem (rule 9c) | a cited equation not from `e` | `runG0X_integral_eq`, `runG0X_notElementary_eq` |
| **the certificate read on the other branch (`n` even; v2, review H-1)** | a false `integral` certificate (`−2x·√u` for R-exp-1244) | `integral_holds_reads` (X9's source equation; X-S9), `integral_holds_forall` |
| a refusal on an accepted input | lost reach | `runG0X_total` |

`check_failure_sites.py` passes (Appendix C).

### 8. Mutation table (shared harness `scripts/mutate_common.py`, spec `~/scratch/adr28/mutants.json`)

**Command** (`main`'s harness, run on draft v2; tests: `CorpusBody.lean`, `TestsBody.lean`, `Ctrl.lean`;
helpers `sorry`'d: `chain_integral`, `runG0X_integral_eq`, `runG0X_notElementary_eq`, `rho_ident`,
`integral_holds_reads`, `integral_holds_forall`):
`python3 scripts/mutate_common.py ~/scratch/adr28/mutants.json --root ~/scratch/wt-adr28`
(spec committed as `notes/decisions/0028-mutants.json`).

**Result: exit 0. 32 mutants: 25 caught, 5 equivalent with reasons, 2 required by a statement, 0 unexplained survivors.** **v3:** the run on draft v3 prints the same 32 per-mutant lines (`diff` of the two logs: identical; 515 s, exit 0). Printed table (verbatim, with `/usr/bin/time`'s line and the exit code appended):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 guard: removed: 5 #guard failures, 0 other errors -> caught
M2 guard: any → all: 3 #guard failures, 0 other errors -> caught
M3 guard: denominator ignored: 1 #guard failures, 0 other errors -> caught
M4 front end: b = 0 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: b = 0 cannot pass the guard: notPowerGuard reads Yun on 0, squarefreeFactor 0 = none, so the guard is false and toG0X refuses either way)
M5 front end: a = 0 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: linTheta requires natDegree = 1, so the θ-coefficient a = coeff 1 is nonzero: a = 0 never reaches the check)
M6 front end: Laurent check removed: 2 #guard failures, 0 other errors -> caught
M7 front end: n < 2 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: radNodes keeps only exponents with denominator ≠ 1, and the head? step requires one, so n (an lcm of denominators ≥ 2) is ≥ 2)
M8 front end: shared-radicand check removed: 0 #guard failures, 0 other errors -> survives (equivalent: nf refuses every radical node whose radicand is not rad (the `if A = rad` branch), so an input with a second non-integer radicand is refused by nf either way; integer-exponent ones are not in radNodes at all (M9's test))
M9 nf: any radicand read as rad: 1 #guard failures, 0 other errors -> caught
M10 nf: non-multiple exponent accepted: 0 #guard failures, 0 other errors -> survives (equivalent: chooseQ only returns a q dividing every exponent in thetaRs e, and nf's exp nodes are exactly those exponents, so m.den = 1 always (as ADR 0022's M7))
M11 chain: class j≠0 bottom check removed: 21 #guard failures, 0 other errors -> caught
M12 chain: c₀ not required rational: 2 #guard failures, 0 other errors -> caught
M13 chain: RDE no read as 0: 2 #guard failures, 0 other errors -> caught
M14 chain: identity check removed: 0 #guard failures, 0 other errors -> survives (required by chain_integral: X-S3's conclusion is exactly this check: the chain returns integral only under it. chain_integral is proved in v2, and its proof fails with the check removed (checked by hand, Appendix C); no test reaches the else branch, since the chain builds w so that the identity holds (X-S8))
M15 β: sign of b′: 29 #guard failures, 0 other errors -> caught
M16 α: sign: 29 #guard failures, 0 other errors -> caught
M17 substTheta: t^n for t^(−n): 29 #guard failures, 0 other errors -> caught
M18 front end: A^γ as t^(+nγ): 19 #guard failures, 0 other errors -> caught
M19 chain: class 1 skipped: 42 #guard failures, 0 other errors -> caught
M20 chain: w's sign: 2 #guard failures, 0 other errors -> caught
M21 front end: q = the first exponent: 1 #guard failures, 0 other errors -> caught
M22 front end: n = max for lcm: 1 #guard failures, 0 other errors -> caught
M23 guard: n = 2 ∨ n odd removed: 3 #guard failures, 0 other errors -> caught
P1 chain: RDE recursion descending (review M-2): 1 #guard failures, 0 other errors -> caught
P2 chain: class-0 top-down skipped (review M-2): 1 #guard failures, 0 other errors -> caught
P3 chain: c₀ without v_n (review M-2): 1 #guard failures, 0 other errors -> caught
P6 chain: RDE rhs without the coupling (review M-2): 1 #guard failures, 0 other errors -> caught
P10 α: a′/a dropped (review M-2): 1 #guard failures, 0 other errors -> caught
P11 β: a′/a dropped (review M-2): 1 #guard failures, 0 other errors -> caught
P12 nf: inv keeps γ's sign (review M-2): 1 #guard failures, 0 other errors -> caught
M24 chain: cites lo, not the failing equation (review N-1): 2 #guard failures, 0 other errors -> caught
M25 X9: the source equation removed (review H-1): 0 #guard failures, 0 other errors -> survives (required by integral_holds_reads: X-S9's proof uses the source equation e = ρ F (ρ injective); a meaning is a Prop, so no #guard reads it. integral_holds_reads is proved in v2, and its proof fails without the conjunct (checked by hand, Appendix C))
summary: 25 caught, 5 equivalent, 2 required by a statement, 0 unexplained survivors []
485.87 s 3486192 KB
exit 0
```

- **Equivalent, with reasons (in the spec):** M4, M5, M7, M8, M10, as in v1 (the review checked each).
- **Required, with the rule-7 debt already discharged:**
  - M14 (identity check removed): `chain_integral` is proved, and with the mutant its proof fails (Appendix C).
  - M25 (X9's source equation removed): `integral_holds_reads` is proved, and with the mutant its proof fails (Appendix C).
- **New in v2:**
  - the review's P1–P3, P6, P10–P12, re-targeted to the functional chain (P10–P12 verbatim), all caught by X1–X4;
  - M24 (N-1's citation), caught by the citation guards;
  - M25.
  - The chain mutants M11–M14, M19 and M20 are re-targeted to the functional chain, with the same meaning.
- **v1 (for the record):** 23 mutants: 17 caught, 5 equivalent, 1 required; exit 0. The review's probe found 7 more surviving (M-2).

### 9. Corpus reach through the Lean entry points

**v2:** unchanged. The 16 corpus guards (Appendix B) pass on the functional chain with the same
answers.

- **Through the draft's own Lean run** (`runG0X` on the `Expr` the Lean corpus run recorded,
  converted by `scripts/expr2lean.py` with a round-trip check):
  - **16 of 16** answered: 10 `integral`, 6 `notElementary`;
  - the `integral` identities were checked exactly in `ℚ(x)(t)` by the chain;
  - 5.2 s for all 16 (Appendix C).
- **Agreement:** with both untrusted prototypes (`nlmono.py`, `theta_check.py`), and with Rubi's
  answer kinds.
- **Through today's entry points** (committed results, `d374cbf`, not re-run): all 16 are
  reports: `integrateExpr` `expRoot` (10 with `n = 2`, 6 with `n = 3`), and router
  `report rootOverLog`.

## 7. Corpus impact

| entries | today (Lean) | G0X (draft run) | Rubi |
|---|---|---|---|
| R-exp-1226, 1243, 1244, 1245, 1250, 1253, 1254, 1257, 1258, 1295 | report `expRoot` / `rootOverLog` | `integral` | elementary |
| R-exp-1246, 1247, 1248, 1251, 1255, 1266 | report `expRoot` / `rootOverLog` | `notElementary` | no result |

- **Rule 14:** these are report → answer changes. No test expectation flips between `integral` and
  `notElementary`.
- **At stage X5:** the corpus result files change for these 16 rows, recorded old/new in the build
  log.

## 8. Stages, caps, stop triggers

| stage | content | Lean lines | cap |
|---|---|---|---|
| X1 | definitions verbatim (`Risch/NLM/Defs.lean`); Appendix B as `Test/NLMChecks.lean`; the statement check `Test/Adr28Statements.lean` with its negative control; X-S2, X-S3 | 300–600 | 2 days |
| X2 | B2, B2′, B3 (from the spike's Lemmas A–E), G1, B4 | 1,500–3,000 | 6 days |
| X3 | X-S1 (realization: branch, transcendence, `ρ`), X-S5 | 600–1,200 | 4 days |
| X4a | X-S4 on the functional chain: first the coefficient formula for `Dη` on Laurent elements (re-review L-2′, 150–300 lines), then the `noSol` dispatch (the re-review's `Loop2.lean`) and one induction per recursion; X-S8 | 650–1,200 | 3 days |
| X4b | X-S6 (Mathlib's Kummer lemmas over `RatFunc C`; "squarefree over `C`"), X-S7 (the per-exit descent, review L-2; `not_changeGen_tower`) | 500–1,000 | 4 days |
| X5 | the corpus run through `runG0X` standalone (`scripts/run_*` taking the lock); results files; README; the build log. No routing (lead's answer 2: a later amendment once ADR 0024 has landed) | 200–500 + Python 100–300 | 2 days |
| **total** | | **3,650–7,300** | **21 days** |

The generic framing (G1, N2, N3, B2′) accounts for about 400–800 of these lines.

**Stop and report:**
1. G1 or B4 needs more than: the repo's Liouville form and its generic normal-place lemmas,
   Lemmas D/E/A′, and the constants descent.
2. X-S1 needs a global `Differential` instance, a change to `ExpLog`/`Expr`, or the branch
   bookkeeping fails (a radical node not a power of the one root).
3. Any Lean answer differs from `nlmono.py`/`theta_check.py` or from Rubi's answer kind. That is a
   flip: stop (rule 14).
4. Reach through `runG0X` on the 16 drops below 16.
5. X-S4's proof on the functional chain exceeds 2× X4a's cap. (v2: the chain is functional
   already, review L-1, and X-S3 is proved; v1's trigger 5 was about the imperative loops.)
6. A stage exceeds its cap.
7. Any signed-off definition or statement has to change.
8. An unexplained mutant survivor.

## 9. Follow-ups (recorded, not in this ADR)

1. **Our own test cases where the curve over the base has genus ≥ 1** (lead, 2026-11-14). The
   corpus has none, and that is where the hard pieces begin: torsion over `ℚ(x)`, B91's open
   numerator bound, Puiseux at `θ = ∞`.
   - Examples must have a radicand genuinely of degree ≥ 3 in `θ = e^{qx}` *after* `chooseQ`,
     e.g. `√(e^{3x} + eˣ + x)`, or `√(e^{3x} + x)` with `eˣ` elsewhere. Note that `√(e^{3x} + x)`
     alone is linear in `e^{3x}`.
   - **Construction:**
     - (a) honest `integral` cases by differentiating `v + Σ c log u` with `v, u ∈ K(θ, y)`;
     - (b) torsion log parts from principal divisors (Cantor over `ℚ(x)`);
     - (c) `notElementary` cases only with a proof: a non-torsion residue divisor via the
       specialization route of the spike's §3, or residue-free integrands with no algebraic part.
   - **Each case records** its genus, its residue divisor and its expected answer with the
     argument.
2. Normal denominators (X5b; generic Hermite/RT, `hermiteReduceM η`), and poles at `θ = 0` (X5c;
   Laurent matching in `ℚ(x)(b^{1/n})`).
3. `b` a power: the parametric special logs `log(1 ∓ ct)` (O3's class). Even `n ≥ 4`: Capelli's
   `−4c⁴` case as a library lemma, then lift the guard's `n = 2 ∨ n odd`.
4. The log case `θ = log x` (B2′: only `t` is special); no corpus entry.
5. The spike's PX (10 trig entries, `x` primitive over a constant-coefficient curve) and SQ (4,
   `u = x²`).
6. Torsion over `ℚ(x)` (the spike's §3, route R1), deferred by the lead with the plan recorded.

## 10. Risks

- **R1 (X-S4).** v2's chain is functional (review L-1), and X-S2/X-S3 are proved in the draft.
  X-S4 remains: inductions over `topDown`/`bottomUp` with an association-list invariant. Stop
  trigger 5 bounds it.
- **R2 (the branch in X-S1).** The radical nodes must be powers of one root, through
  `E`-additivity on `S.A`. If `gℓ ∉ S.A` could happen, X-S1 needs a hypothesis. *Our reading:*
  `S.A` is a subgroup containing every `cᵢℓ`, so it contains `gℓ`.
- **R3 (non-vacuity).**
  - ADR 0008's real model on `I = (0, 1)` hosts all 16 entries: `x + eˣ > 0` and
    `x³ + 5eˣ > 0` there, so every node is defined. Unlike ADR 0022's trig class, no complex
    model is needed.
  - The formal witness (an `ExpLog` on a model field) is deferred, as in ADR 0017 N7 and
    ADR 0022.
- **R4 (`rdeBase` totality on these inputs).** `rdeBase_spec` gives `NoUndec` and no `err` under
  the proved weak-normalization totality; X-S8 relies on it.

## Sign-off record (lead, 2026-11-14)

- **Signed off as draft v3**, per the lead's conditional instruction.
- **Definitions:** N1–N4, B1, X1–X9 as in Appendix A.
- **Statements:** G1, B2, B2′, B3, B4, B5, X-S1–X-S10 as in Appendix A.
  - B5 carries `hK : ConstantsAlgClosed K` (v3).
  - X-S2, X-S3, X-S9 and X-S10 are proved in the draft.
- **The meaning:** X9 with the source equation (v2).
- **The scope:**
  - the first input type is Laurent-only;
  - `n = 2` or `n` odd;
  - `b` not a power;
  - `exp(0·x)` refused;
  - `runG0X` standalone.
- **The stages, caps and stop triggers:** §8, 21 days.
- **Routing:** into `routeExpr3` (ADR 0024, now landed), as a separate amendment after the
  build.
- **Checked before recording:**
  - **v2 → v3 statements:** `diff` of `Draft.lean` (Appendix C): B5's added `hK` line, plus
    docstrings. No other declaration line changed.
  - **A ++ B ++ D:** exit 0, 12 `sorry`, 87 + 17 `#guard`s.
  - **Mutation:** identical to v2 (25 / 5 / 2 / 0, exit 0).
  - **Failure sites:** 18 rows, exit 0.

## Amendments during the build

**A1 (X-S1 strengthened; found at stage X3, lead 2026-11-14).** The proof of X-S1 uses neither
v3's `[IsAlgClosed C]` nor `hconst`: `C` only supplied characteristic 0 (through the injective
`algebraMap C L`), and the transcendence of `t` over `ℚ(X)` needs only Lemma C on `ℚ(x)`
(`θ = e^{qX}`, `θ′ = qθ`, `q ≠ 0`), not Lemmas B/C over `C(X)` as v3's docstring said. The lead
asked for both to be dropped. Without them `C` no longer appears, so the statement assumes
`[CharZero L]` directly. It is a strengthening: v3's hypotheses imply `CharZero L`. This text
supersedes Appendix A's X-S1, which stays as signed off. Callers supply `CharZero L` from `C`
(`integral_holds`, control R2). The statement check restates A1's text, and the negative control
has a perturbation adding `hconst` back, which must fail (it does).

```lean
/-- **X-S1. The transfer (realization).** In any exp/log structure with `X′ = 1` over a field of
characteristic 0: for a problem the front end computed from `e`, there is an injective
`ρ : ℚ(x)(t) → L` with `ρ x = X`, `ρ ∘ Dη = ′ ∘ ρ`, `ρ(t)⁻ⁿ` the radicand's value
`a(X)·e^{qX} + b(X)`, and `e`'s value `ρ F`. (`q·X ∈ S.A` because `q` is one of `e`'s own
exponents; `t` is transcendental over `ℚ(X)` because `θ = e^{qX}` is, by Lemma C on `ℚ(x)`; the
radical nodes' values are powers of one `n`-th root by the `E`-additivity on `S.A`.) Amendment A1
(build, lead 2026-11-14): v3's constants `C` (algebraically closed) and `hconst` are dropped,
unused; only `CharZero L` is needed. -/
theorem toG0X_sound [CharZero L] (e : Expr) (P : G0XProblem) (hP : toG0X e = some P)
    (S : ExpLog L) (X : L) (hX : X′ = 1) (hdef : e.Defined S X) :
    ∃ ρ : Lvl 1 →+* L, Function.Injective ρ ∧ ρ (Lvl.x 1) = X ∧
      (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
      (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
      P.rad.eval S X = ρ (Lvl.up P.a) * S.E ((P.q : L) * X) + ρ (Lvl.up P.b) ∧
      e.eval S X = ρ P.F
```

**Trust-base sign-offs during the build (lead, 2026-11-14).** In `scripts/test_adr28_statements.py`:
the perturbations added for X-S1, X-S8, X-S4 and X-S6, and the X-S9 "`= 0`" pattern anchored at its
line start (X-S4's text contains the same line, indented further). In `scripts/fullsuite.sh`: the
merge-conflict resolutions that keep every signed-off step line (ADR 0024's, the tor/jac producer
self-tests, and ADR 0028's). **Caps:** X4b's line overrun is accepted within its 4-day cap.

## Build log (stages X1–X5, 2026-11-14)

All of Appendix A's statements are proved (X-S1 as amended: A1), each restated verbatim by
`Test/Adr28Statements.lean` (18 statements; negative control 2 positive, 32 negative), with
`propext`, `Classical.choice`, `Quot.sound` only. No stop trigger fired. Times are well within
every cap; line counts:

| stage | content | files | lines (estimate) |
|---|---|---|---|
| X1 | definitions verbatim; Appendix B (`Test/NLMChecks.lean`); the statement check; X-S2, X-S3, X-S9, X-S10 | `Defs`, `Basic` | (300–600) |
| X2 | B2, B2′, B3, G1, B4, B5 | `Special`, `Reduced` | (1,500–3,000) |
| X3 | X-S5, X-S1 (the realization: normal form, branch by Bézout, transcendence by Lemma C on `ℚ(x)`); control R2 | `Side`, `Realize` (963) | 600–1,200 |
| X4a | the coefficient formula for `Dη`; X-S8; X-S4 | `Coeff`, `Chain`, `Exact` (1,530) | 650–1,200 |
| X4b | X-S6 (Kummer); X-S7 (B4 over `C(X)` inside `L`, the descent `C(x) → ℚ(x)`, one log and one algebraic step to `L`) | `Kummer`, `Sound`, `Descent`, `DescentC`, `Model`, `Tower`, `SoundNE` (1,893) | 500–1,000 |
| X5 | the corpus run (`scripts/run_g0x_corpus.py`), results, README, this log | `corpus/G0X_RESULTS.md` | 200–500 + Python |

`Risch/NLM/` totals 6,005 lines. The X4a and X4b overruns were reported; the lead accepted X4b's
within its cap (2026-11-14).

- **Milestones.** X1+X2 merged through `gate_merge.sh` as `0c3a8c4` (local CI record `dc3681d`,
  passed) after two attempts stopped at `fullsuite.sh` merge conflicts with other sessions' merges
  (resolved by keeping every signed-off step line; signed off). X3–X5 are on branch `adr28-x3`.
- **Proof notes.**
  - X-S1 needs only characteristic 0 (amendment A1).
  - X-S7's per-exit transfer (review L-2) is done for all exits at once: a `C(x)` solution of the
    chain's coefficient equations descends to `ℚ(x)` (`descent_coeffs`: the pole lemma puts every
    coefficient's denominator among powers of the data's, then a ℚ-linear `λ : C → ℚ` with
    `λ(1) = 1`, applied coefficientwise, maps the equations to `ℚ(x)`), and X-S4's core
    (`chain_no_coeffs`, split out of X-S4's proof) excludes it.
  - The tower from the model to `L` uses `y₁ = E(ℓ/n)` (algebraic) beside `ℓ = log A`, so the
    radical nodes are powers of `y₁` without matching X-S1's root `ρ(t)⁻¹`.
- **The corpus (X5, rule 14).** `runG0X` answers the 16 G0X entries exactly as section 7's table
  (10 `integral`, 6 `notElementary`; Rubi's kinds) and refuses the other 244 entries with an
  expression (`corpus/G0X_RESULTS.md`, 7.4 s). Old: each of the 16 is a report (`integrateExpr`
  `expRoot`, router `rootOverLog`; `corpus/explog_expr_results.json`, `corpus/route_results.json`,
  unchanged, since there is no routing yet). New: `runG0X`'s answer, in its own results file. No
  flip. Corpus runs no longer take the gate lock (CLAUDE.md rule 12, lead 2026-11-11), which
  supersedes section 8's "taking the lock".
- **Follow-ups:** routing into `routeExpr3` (a separate amendment, ADR 0024 has landed); section
  9's genus ≥ 1 test cases; the input types X5b/X5c (normal places of `ℚ(x)(t)`, poles at `θ = 0`).

## Lead's answers (2026-11-14)

1. **The framing (§1): accepted.** G1 for any nonlinear `η` with classified specials, the
   Bernoulli family B1–B4, and the decision for Bernoulli only.
2. **Entry point:** `runG0X` **standalone first**. Routing into `routeExpr2` comes in a later
   amendment, **once ADR 0024 has landed**. Stage X5 therefore has no routing: the corpus run
   calls `runG0X` directly.
3. **The `integral` meaning:** the `∃ ρ` form **provisionally**, pending the independent review's
   check that the meaning reads the certificate, in the `∃ R ∧ ∀ R` pattern of ADRs 0014/0017
   (a realization exists, and the identity holds in every realization). If the review finds that
   `∃ ρ` alone does not read the certificate, X9 is restated in that pattern, with sign-off.
4. **The first input type is Laurent-only: yes.** Normal denominators in `t` (X5b) and poles at
   `θ = 0` (X5c) are follow-ups (§9 item 2). Even `n ≥ 4` and `b` a power stay refused (§4;
   §9 item 3).

## Review of draft v1 (`notes/reviews/2026-11-14-adr28.md`; lead's resolution, 2026-11-14)

The independent review of `526fe62`: **not ready; one high, two medium, two low, two nits.** The
lead's instructions and their resolution in v2:

| finding | lead's instruction | v2 |
|---|---|---|
| **H-1** X9 holds for the other branch when `n = 2` | add the source equation inside `∃ ρ`; record F1 and R1/R3 as controls; add the branch row | X9 has `e.eval S X = ρ P.F`. X-S9 (R1) and X-S10 (R3) are **proved** draft statements. Appendix D adopts the review's `Ctrl.tail` (F1–F3 on v1's meaning `HoldsV1`), plus F1′ (v2 rejects the forgery). New failure-site row. M25 (conjunct removed) is `required`, and its debt is checked: X-S9's proof fails without it |
| **M-1** B4 false in general; zero-derivation row wrong | add `hα` (with a closure lemma) or keep G1's log form; correct the row; counterexample (a) as a test | B4 has `hα : HasElementaryIntegralAnyConstants K α`; B5 (closure) is stated; B4's proof plan is corrected. Checklist 2's row is corrected. Counterexample (a) is machine-checked in Appendix D §6: its other hypotheses hold, and its left side is integrable |
| **M-2** four untested decision paths | add X1–X4 and P1–P3, P6, P10–P12 | X1–X4 are in Appendix B (the review's `TestsExtra.lean`, verbatim). The 7 mutants are re-targeted to the functional chain (P10–P12 unchanged); §6 item 8 |
| **L-1** imperative chain | restate X7 functionally (recursion per class, `Except`); calibrate by proving X-S3 | X7 is `topDown`, `classNZ`, `classesNZ`, `bottomUp`, `chainCore`, `chain`. **X-S3 and X-S2 are proved** in the draft. Behaviour is unchanged: all of v1's guards pass on v2 unchanged |
| **L-2** the descent needs `C ⊗ ℚ(x)` | record the per-exit argument; raise or split X4's cap | X-S7's plan has the per-exit argument. X4 is split into X4a (3 days) and X4b (4 days); the total is 21 days |
| **N-1** citation | cite the failing equation's degree, or fix the docstring | the citation is now `E_deg` with `deg ≡ cls (mod n)` (`noSol j (p.1 + n)`); 6 guards and mutant M24 |
| **N-2** `exp(0·x)` | drop `r = 0` from `thetaRs` | **already so:** `linExp?` (ADR 0014 F1) returns `none` for `q = 0`, so `thetaRs` never lists 0 and `chooseQ` never sees it. The review's input is refused by `nf`, which reads no `exp(0·x)` node. Recorded as behaviour (reach only), with 2 guards (`thetaRs … = [1]`; refused). No code change: a filter on `r ≠ 0` would be dead code. **Lead (2026-11-14): keep the refusal, recorded as is** |

**Not changed:** N1–N4, B1–B3, G1, X1–X6, X8, and the statements X-S1, X-S4–X-S8 (only
docstrings). `diff` v1 → v2 of `Draft.lean` is in Appendix C.

## Review of draft v2 (`notes/reviews/2026-11-14-adr28v2.md`; lead's resolution, 2026-11-14)

The targeted re-review of `4d44820`: **ready for sign-off.** Every v1 finding was resolved, and
two lows and two nits are new. The lead's instructions and their resolution in v3:

| finding | lead's instruction | v3 |
|---|---|---|
| **L-1′** B5 is not "H8's construction" | add `ConstantsAlgClosed K` to B5 (or derive it in B4 from `hconst` and `hC`); name H7 and H8 in B5's and B4's plans | B5 has `hK : ConstantsAlgClosed K`, the only statement change. B4 derives it from `hconst`/`hC` (docstring and plan). H7 `liouville_anyConstants` and H8 `hasElementaryIntegral_of_liouville` are named in both plans |
| **L-2′** X-S4's core lemma unnamed | list the coefficient formula as X-S4's first lemma, in X4a's estimate | X-S4's plan lists it first. X4a is now 650–1,200 lines (cap unchanged, 3 days). The re-review's `noSol` dispatch (`Loop2.lean`) is adopted at X4a |
| **N-1′** counterexample (a) stated over `ℚ` | restate with `K = C` algebraically closed, zero derivation, identities checked over `ℚ ⊂ C` | restated in checklist 2 and in Appendix D §6's docstring; the checked identities are unchanged |
| **N-2′** (F3) over `C(X)` | add the transferring line to X-S7's plan | added |

The re-review also withdrew its v1 N-2 as worded: the author's analysis of `exp(0·x)` was right,
and the lead had already decided to keep the refusal.

## 11. Questions for the lead (answered 2026-11-14: "Lead's answers" above)

1. **The framing (§1):**
   - G1 for any nonlinear `η` with classified specials;
   - the Bernoulli family B1–B4;
   - the decision for Bernoulli only.

   Accept?
2. **Entry point:** `runG0X` as a standalone entry point first, with routing into
   `routeExpr2` (ADR 0017's router, signed off) as a later small amendment? The alternative is to
   route it in stage X5 now.
3. **The `integral` meaning:** `HasElementaryIntegral L` plus the identity through `∃ ρ`
   (ADR 0010 F3's style). Is the `∃ ρ` form, with `ρ(t)⁻ⁿ = A` pinning the root, acceptable, or
   should `ρ` be a named definition?
4. **The first input type is Laurent only:** no normal denominators in `t`, no poles at `θ = 0`;
   these are stages X5b/X5c as follow-ups. It reaches all 16 corpus entries.

## Appendix A: the Lean draft v3 (`~/scratch/adr28/Draft.lean`, verbatim)

```lean
import Risch.Route.XY
import Risch.Trig.Defs
import Risch.Exp.Driver
import Risch.Rational.Squarefree
import Risch.Build.EndToEnd
import Risch.DifferentialAlgebra.MonomialExt
import Risch.Monomial.Hermite
import Risch.ChangeGen

/-!
# ADR 0028 draft v1: nonlinear monomials with classified specials; first instance G0X

Nothing here is in `Risch/`. Definitions N1–N4 (generic), B1 (Bernoulli) and X1–X8 (the
instance G0X) are for sign-off; statements are `sorry` (the draft compiles), except where a
proof is noted. Scratch prototype of Lemmas A–E: `spike/mixed-core/lean/AlgExp.lean`.

**The class G0X.** An exp/log expression `e` (ADR 0008's `Expr`) whose exponentials are
`exp(r·x)` (`r ∈ ℚ`, all multiples of one `q`), with **one radicand** `A` in radical nodes
`exp(c·log A)`, where `A = a·θ + b` is **linear in `θ = e^{qx}`** (`a, b ∈ ℚ(x)`, `a, b ≠ 0`),
`x` allowed anywhere else (that is what makes the class mixed). With `y = A^{1/n}` (`n` the
lcm of the radical exponents' denominators) and `t = y⁻¹`, `ℚ(x)(θ, y) = ℚ(x)(t)` and
`Dt = α t + β t^{n+1}`, `α = −(a′/a + q)/n`, `β = ((a′/a + q)·b − b′)/n` (a **Bernoulli
monomial**; nonlinear since `n ≥ 1`, `β ≠ 0`).
-/

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp CompPoly
open scoped Differential

universe u


/-! ## Part N: the generic layer (any nonlinear monomial; Mathlib side)

The model is ADR 0004's `MonomialExt K η` (signed off, D2). `IsSpecialPoly` is ADR 0005's S23. -/

section Generic

open Polynomial

variable {K : Type u} [Field K] [Differential K]

/-- **N1.** `t` is nonlinear: `deg η ≥ 2` (Bronstein SI-I, p.88: `δ(t) ≥ 2`). -/
def IsNonlinear (η : K[X]) : Prop := 2 ≤ η.natDegree

/-- **N2. A classification of the specials.** Every monic irreducible special `p ≠ t` divides
`S`. Supplied per family by a proved lemma (B2 for Bernoulli monomials), never at run time. -/
def SpecialSupport (η S : K[X]) : Prop :=
  ∀ p : K[X], p.Monic → Irreducible p → p ≠ X → IsSpecialPoly η p → p ∣ S

/-- **N3. No cancellation at `p`.** With `Dp = λ·p`: for `p ∤ w` and `k ≥ 1`,
`p ∤ Dw − k·λ·w`, i.e. `D(w/pᵏ)` keeps a pole of order exactly `k` at `p`. Supplied per
family (B3). -/
def NoCancelAt (η p : K[X]) : Prop :=
  ∀ lam w : K[X], Differential.implicitDeriv η p = lam * p → ¬ p ∣ w → ∀ k : ℕ, 0 < k →
    ¬ p ∣ Differential.implicitDeriv η w - C (k : K) * lam * w

/-- **N4.** `f` is a Laurent polynomial in `t`: `f·tˢ` is a polynomial. -/
def IsLaurent {η : K[X]} (f : MonomialExt K η) : Prop :=
  ∃ (s : ℕ) (p : K[X]), f * MonomialExt.t ^ s = aeval (MonomialExt.t : MonomialExt K η) p

/-- **G1. The reduced form (any nonlinear monomial with classified specials).** Over a field
`K` whose constants contain an algebraically closed `C` that is all of `K(t)`'s constants: if
the specials are supported by `S` (N2) with no cancellation at `S`'s factors (N3), then a Laurent
`f` has an elementary integral (any constants) iff `f = v′ + Σ cᵢ·uᵢ′/uᵢ` with `v` Laurent,
`cᵢ ∈ C`, and every `uᵢ ∈ K[t]` a nonzero divisor of a power of `t·S`. (The proof is Bronstein
SI-I Thm 5.7.1's argument at normal places, generic in `η` in `Risch/Monomial/`, plus N3 at the
factors of `S`.) -/
theorem nl_reduced_iff {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C K]
    {η : K[X]} (hη : IsNonlinear η)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0)
    (hC : ∀ y : MonomialExt K η, y′ = 0 → y ∈ (algebraMap C (MonomialExt K η)).range)
    {S : K[X]} (hS0 : S ≠ 0) (hS : SpecialSupport η S)
    (hnc : ∀ p : K[X], p.Monic → Irreducible p → p ∣ S → NoCancelAt η p)
    {f : MonomialExt K η} (hf : IsLaurent f) :
    HasElementaryIntegralAnyConstants (MonomialExt K η) f ↔
      ∃ v : MonomialExt K η, IsLaurent v ∧ ∃ (m : ℕ) (c : Fin m → C) (u : Fin m → K[X]),
        (∀ i, u i ≠ 0 ∧ ∃ N : ℕ, u i ∣ (X * S) ^ N) ∧
        f = v′ + ∑ i, algebraMap C (MonomialExt K η) (c i) *
          Differential.logDeriv (aeval (MonomialExt.t : MonomialExt K η) (u i)) := by
  sorry

end Generic

/-! ## Part B: Bernoulli monomials `Dt = α·t + β·t^(n+1)` (`s = t^(−n)` solves `s′ = −nα·s − nβ`) -/

section Bernoulli

open Polynomial

variable {K : Type u} [Field K] [CharZero K] [Differential K]

/-- **B1.** `η = α·X + β·X^(n+1)`. -/
noncomputable def bernoulliEta (α β : K) (n : ℕ) : K[X] := C α * X + C β * X ^ (n + 1)

/-- **(F3)** for `−nα`: no nonzero `f ∈ K` with `f′ = N·(−nα)·f`, `N ≥ 1`. -/
def HExp (α : K) (n : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : K, f′ = (N : K) * (-(n : K) * α) * f → f = 0

/-- **B2 (Lemma D; proved in the spike, `AlgExp.lean` `special_dvd`).** If `b` solves
`b′ = −nαb − nβ` and (F3) holds, every monic irreducible special `p ≠ t` divides `1 − b·tⁿ`. -/
theorem bernoulli_specialSupport {α β b : K} {n : ℕ} (hn : 0 < n)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n) :
    SpecialSupport (bernoulliEta α β n) (1 - C b * X ^ n) := by
  sorry

/-- **B2′ (Lemma D′).** If `s′ = −nα·s − nβ` has no solution in `K`, `t` is the only monic
irreducible special. (An algebraic solution `s` gives `−p_{d−1}/d ∈ K`, a solution: Lemma A′.) -/
theorem bernoulli_special_eq_X {α β : K} {n : ℕ} (hn : 0 < n)
    (hno : ∀ s : K, s′ ≠ -(n : K) * α * s - n * β) :
    SpecialSupport (bernoulliEta α β n) 1 := by
  sorry

/-- **B3 (Lemma E; core proved in the spike, `no_cancel_at_special`).** No cancellation at the
factors of `1 − b·tⁿ`. -/
theorem bernoulli_noCancel {α β b : K} {n : ℕ} (hn : 0 < n) (hb0 : b ≠ 0)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n)
    (p : K[X]) (hmon : p.Monic) (hirr : Irreducible p) (hp : p ∣ 1 - C b * X ^ n) :
    NoCancelAt (bernoulliEta α β n) p := by
  sorry

/-- **B5. Closure** (v2, review M-1; v3, re-review L-1′): `C`-linear combinations of elements
of `K` with elementary integrals (any constants) have one, when `K`'s constants are
algebraically closed. Proof: H7 (`liouville_anyConstants`, needs `ConstantsAlgClosed K`) gives
Liouville forms for `a` and `b`; their `C`-combination is one (`c·cᵢ` is constant by
`hconst`); H8 (`hasElementaryIntegral_of_liouville`) gives the integral. Without
`ConstantsAlgClosed K` the two antiderivatives' extensions would need amalgamating. -/
theorem hasElementaryIntegralAnyConstants_lincomb {C : Type u} [Field C] [Algebra C K]
    (hK : ConstantsAlgClosed K)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0) {a b : K} (c d : C)
    (ha : HasElementaryIntegralAnyConstants K a) (hb : HasElementaryIntegralAnyConstants K b) :
    HasElementaryIntegralAnyConstants K (algebraMap C K c * a + algebraMap C K d * b) := by
  sorry

/-- **B4. Theorem NL (Bernoulli).** With `β ≠ 0`, `b ≠ 0`, `b′ = −nαb − nβ`, (F3), `1 − b·tⁿ`
irreducible (the guard X4 gives this for G0X), **and `α` integrable over `K`** (`hα`; v2, review
M-1: the log of `S = 1 − btⁿ` is `S′/S = n·t′/t − nα`, and folding it into `c₀·t′/t` moves
`−nα·c₁` into `w`; without `hα` B4 is false, by the review's counterexamples (a), the zero
derivation, Appendix D §6, and (b), `K = C(x, eˣ)`): a Laurent `f` has an elementary integral
(any constants) iff `f = v′ + c₀·t′/t + w` with `v` Laurent, `c₀ ∈ C`, and `w ∈ K` having an
elementary integral over `K`. For G0X (`K = C(X)`) `hα` holds: every element of `C(X)` has an
elementary integral. (v3, re-review L-1′: `ConstantsAlgClosed K` follows from `hconst` and `hC`,
since `Const(K) ⊆ Const(K(t)) = C`; the proof uses it for H7 on `w`, then H8 over `K(t)`.) -/
theorem bernoulli_reduced_iff {C : Type u} [Field C] [IsAlgClosed C] [Algebra C K]
    {α β b : K} {n : ℕ} (hn : 0 < n) (hβ : β ≠ 0) (hb0 : b ≠ 0)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0)
    (hC : ∀ y : MonomialExt K (bernoulliEta α β n), y′ = 0 →
      y ∈ (algebraMap C (MonomialExt K (bernoulliEta α β n))).range)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n)
    (hirr : Irreducible (1 - Polynomial.C b * X ^ n))
    (hα : HasElementaryIntegralAnyConstants K α)
    {f : MonomialExt K (bernoulliEta α β n)} (hf : IsLaurent f) :
    HasElementaryIntegralAnyConstants (MonomialExt K (bernoulliEta α β n)) f ↔
      ∃ v : MonomialExt K (bernoulliEta α β n), IsLaurent v ∧ ∃ (c₀ : C) (w : K),
        HasElementaryIntegralAnyConstants K w ∧
        f = v′ + algebraMap C _ c₀ * Differential.logDeriv (MonomialExt.t :
          MonomialExt K (bernoulliEta α β n)) + algebraMap K _ w := by
  sorry

end Bernoulli

/-! ## Part X: the instance G0X (executable) -/

section G0X

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.Exp.ElemForm0`). -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- **X1.** `η = α·t + β·t^(n+1)` over `ℚ(x)`, executable. -/
def etaP (α β : Lvl 0) (n : ℕ) : Poly (Lvl 0) :=
  CPolynomial.C α * CPolynomial.X + CPolynomial.C β * CPolynomial.X ^ (n + 1)

/-- **X1.** The model derivation on `ℚ(x)(t)` (`Lvl 1`, reduced fractions over `ℚ(x)`) with
`t′ = η`: `Frac.derivation` (Phase 3, computable; `toRF_derivFun` identifies it with
`MonomialExt`'s). **Not an instance.** -/
def Dη (α β : Lvl 0) (n : ℕ) : Derivation ℤ (Lvl 1) (Lvl 1) :=
  Frac.derivation (etaP α β n)

/-- **X2.** The problem computed from `e` (problem data only, rule 9c). -/
structure G0XProblem where
  /-- `θ = e^{q x}`. -/
  q : ℚ
  /-- The radicand `A`, as written in `e`. -/
  rad : Expr
  /-- `y = A^{1/n}`. -/
  n : ℕ
  /-- `A = a·θ + b`. -/
  a : Lvl 0
  b : Lvl 0
  /-- `e = F(t)`, `t = y⁻¹`, as an element of `ℚ(x)(t)` (`Lvl 1`, `t` = `Lvl.t 0`). -/
  F : Lvl 1

/-- **X2.** The exponents `r` of the linear exponentials `exp(r·x)` of `e` (ADR 0014's F1
`linExp?`), in subterm order. -/
def thetaRs (e : Expr) : List ℚ := e.subterms.filterMap linExp?

/-- **X2.** The radical nodes `exp(c·log A)` of `e` with `c ∉ ℤ` (ADR 0014's F1 `radNode?`). -/
def radNodes (e : Expr) : List (ℚ × Expr) :=
  e.subterms.filterMap fun s => match radNode? s with
    | some (c, a) => if c.den = 1 then none else some (c, a)
    | none => none

/-- **X3.** A term `c(θ)·A^γ`: `γ ∈ ℚ`, `c ∈ ℚ(x)(θ)` (`Lvl 1`, `θ` read as `Lvl.t 0`). -/
abbrev Term := ℚ × Lvl 1

/-- Add a term (merging equal `γ`; zero coefficients dropped). -/
def addTerm (s : List Term) (t : Term) : List Term :=
  if t.2 = 0 then s else
  match s.find? (·.1 = t.1) with
  | some u =>
    let c := u.2 + t.2
    let s' := s.filter (·.1 ≠ t.1)
    if c = 0 then s' else s' ++ [(t.1, c)]
  | none => s ++ [t]

def addSum (s t : List Term) : List Term := t.foldl addTerm s

def mulSum (s t : List Term) : List Term :=
  s.foldl (fun acc u => t.foldl (fun acc v => addTerm acc (u.1 + v.1, u.2 * v.2)) acc) []

def powSum (s : List Term) : ℕ → List Term
  | 0 => [(0, 1)]
  | k + 1 => mulSum (powSum s k) s

/-- **X3.** The normal form `Σ c_γ(θ)·A^γ` of `e`, reading `exp(r·x)` as `θ^{r/q}` and the
radical nodes `exp(c·log A)` (the one radicand `rad`) as `A^c`. `none` on: another `exp` or
any `log` (outside radical nodes), an exponent not a multiple of `q`, the inverse or a
negative power of a sum of several `γ`-terms. `x` is allowed everywhere else. -/
def nf (q : ℚ) (rad : Expr) : Expr → Option (List Term)
  | .x => some [(0, Lvl.x 1)]
  | .rat r => some (addTerm [] (0, (r : Lvl 1)))
  | .add a b => do pure (addSum (← nf q rad a) (← nf q rad b))
  | .mul a b => do pure (mulSum (← nf q rad a) (← nf q rad b))
  | .neg a => do pure ((← nf q rad a).map fun t => (t.1, -t.2))
  | .inv a => do
      match ← nf q rad a with
      | [(g, c)] => pure [(-g, c⁻¹)]
      | _ => none
  | .zpow a k => do
      let s ← nf q rad a
      if 0 ≤ k then pure (powSum s k.toNat)
      else match s with
        | [(g, c)] => pure [(g * k, c ^ k)]
        | _ => none
  | e@(.exp _) =>
      match linExp? e with
      | some r =>
        let m := r / q
        if m.den = 1 then some [(0, (Lvl.t 0 : Lvl 1) ^ m.num)] else none
      | none =>
        match radNode? e with
        | some (c, A) => if A = rad then some [(c, 1)] else none
        | none => none
  | .log _ => none

/-- **X4.** `a·θ + b` from a polynomial of degree exactly 1 in `θ`. -/
def linTheta (c : Lvl 1) : Option (Lvl 0 × Lvl 0) :=
  if c.1.den = 1 ∧ c.1.num.natDegree = 1 then some (c.1.num.coeff 1, c.1.num.coeff 0) else none

/-- **X4.** The multiplicities of the non-constant squarefree factors (Yun, validated). -/
def sqfMults (p : Poly ℚ) : Option (List ℕ) := do
  let l ← Poly.squarefreeFactor p
  pure ((l.zipIdx).filterMap fun (f, i) => if 0 < f.natDegree then some (i + 1) else none)

/-- **X4. The "b is not a power" guard.** `n = 2` or `n` odd, and for every prime `d ∣ n`, some
non-constant squarefree factor of `b`'s numerator or denominator has multiplicity not divisible
by `d`. Then `b` is not a `d`-th power in `C(x)` for any algebraically closed `C ⊇ ℚ`
(squarefree stays squarefree over `C`), so `1 − b·tⁿ` is irreducible over `C(x)` (Mathlib's
`X_pow_sub_C_irreducible_of_prime` for `n = 2`, `X_pow_sub_C_irreducible_iff_forall_prime_of_odd`
for odd `n`; even `n ≥ 4`, Capelli's `−4c⁴` case, has no Mathlib lemma and is refused). `false`
if Yun's check fails. -/
def notPowerGuard (b : Lvl 0) (n : ℕ) : Bool :=
  (n == 2 || n % 2 == 1) &&
  match sqfMults b.1.num, sqfMults b.1.den with
  | some m₁, some m₂ => (n.primeFactorsList.dedup).all fun d => (m₁ ++ m₂).any (· % d ≠ 0)
  | _, _ => false

/-- **X5.** `θ ↦ (t^{−n} − b)/a` on `c(θ) ∈ ℚ(x)(θ)`, giving an element of `ℚ(x)(t)`. -/
def substTheta (a b : Lvl 0) (n : ℕ) (c : Lvl 1) : Lvl 1 :=
  let θt : Lvl 1 := ((Lvl.t 0 : Lvl 1) ^ (-(n : ℤ)) - Lvl.up b) / Lvl.up a
  CPolynomial.eval₂ Lvl.up θt c.1.num / CPolynomial.eval₂ Lvl.up θt c.1.den

/-- **X5.** `F` is a Laurent polynomial in `t`: its (monic) denominator is `t^s`. -/
def IsLaurentB (F : Lvl 1) : Bool :=
  F.1.den == CPolynomial.monomial F.1.den.natDegree (1 : Lvl 0)

/-- **X5. The front end** (all data computed from `e`, rule 9c). `q` is ADR 0022's
`chooseQ` on `thetaRs e`; the radicand is the first radical node's, and every radical node
must share it; `n` is the lcm of the radical exponents' denominators. Refuses (`none`):
no `θ`, no radical, two radicands, a radicand not of the form `a·θ + b` with `a, b ≠ 0`, `b` a
power (`notPowerGuard`), `n < 2`, and an `F` with a denominator other than a power of `t`
(normal places of `ℚ(x)(t)` and poles at `θ = 0`: stages X5b/X5c, not this ADR's first
input type). -/
def toG0X (e : Expr) : Option G0XProblem := do
  let q ← Trig.chooseQ (thetaRs e)
  let (_, A) ← (radNodes e).head?
  if !(radNodes e).all (·.2 = A) then none
  let n := ((radNodes e).map (·.1.den)).foldl Nat.lcm 1
  if n < 2 then none
  let cA ← match nf q A A with
    | some [(0, c)] => some c
    | _ => none
  let (a, b) ← linTheta cA
  if a = 0 ∨ b = 0 then none
  if !notPowerGuard b n then none
  let s ← nf q A e
  let mut F : Lvl 1 := 0
  for (g, c) in s do
    let m := g * n
    if m.den ≠ 1 then none
    F := F + substTheta a b n c * (Lvl.t 0 : Lvl 1) ^ (-m.num)
  if !IsLaurentB F then none
  pure ⟨q, A, n, a, b, F⟩

/-- **X6.** `α = −(a′/a + q)/n` and `β = ((a′/a + q)·b − b′)/n`. -/
def alphaOf (P : G0XProblem) : Lvl 0 := -(Tower.base.D P.a / P.a + (P.q : Lvl 0)) / (P.n : Lvl 0)
def betaOf (P : G0XProblem) : Lvl 0 :=
  ((Tower.base.D P.a / P.a + (P.q : Lvl 0)) * P.b - Tower.base.D P.b) / (P.n : Lvl 0)

/-- **X7.** The chain's answer on `F = Σ F_m t^m`. -/
inductive ChainOut where
  /-- `F = Dη v + c₀·(Dη t)/t + w`, checked by the chain itself (exact equality in `Lvl 1`). -/
  | integral (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
  /-- The equation `E_deg` (of the computed problem; `deg ≡ cls mod n`) has no solution. -/
  | notElementary (cls : ℕ) (deg : ℤ)
  | failed (msg : String)

/-- **X7.** Why the chain stops early: `E_deg` has no solution, or an internal failure. -/
inductive ChainErr where
  | noSol (cls : ℕ) (deg : ℤ)
  | failed (msg : String)

/-- The `t`-order of the denominator `t^s` of a Laurent `F`. -/
def tPow (F : Lvl 1) : ℕ := F.1.den.natDegree

/-- `F_m`, the coefficient of `t^m` of a Laurent `F`. -/
def coeffAt (F : Lvl 1) (m : ℤ) : Lvl 0 :=
  let s : ℤ := tPow F
  if m + s < 0 then 0 else F.1.num.coeff (m + s).toNat

/-- The value at `m` of a finite assignment (`0` if absent; the first entry wins). -/
def look (v : List (ℤ × Lvl 0)) (m : ℤ) : Lvl 0 := ((v.find? (·.1 = m)).map (·.2)).getD 0

/-- The degrees `m ∈ [lo, hi]` with `m ≡ j (mod n)`, descending. -/
def classDesc (lo hi : ℤ) (n j : ℕ) : List ℤ :=
  ((List.range (hi - lo + 1).toNat).map fun i => hi - (i : ℤ)).filter fun m => m % (n : ℤ) = j

/-- **X7, top-down step.** For `m` in `ms` (descending), solve `E_m` for `v_{m−n}` by division:
`v_{m−n} := (F_m − v_m′ − mα·v_m)/((m − n)β)`, prepending to `acc`. -/
def topDown (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : List ℤ → List (ℤ × Lvl 0) → List (ℤ × Lvl 0)
  | [], acc => acc
  | m :: ms, acc =>
    let vm := look acc m
    let rest := coeffAt F m - Tower.base.D vm - ((m : ℚ) : Lvl 0) * α * vm
    topDown α β n F ms ((m - n, rest / ((((m - n : ℤ) : ℚ) : Lvl 0) * β)) :: acc)

/-- **X7, one class `j ≠ 0`.** Top-down over `[lo, hi]`; then every computed `v_k` with
`k < lo` must vanish (no `v` below `F`'s support). If one does not, `E_{k+n}` (the equation
that produced it, `k + n ≡ j`) has no solution. -/
def classNZ (α β : Lvl 0) (n : ℕ) (F : Lvl 1) (lo hi : ℤ) (j : ℕ) :
    Except ChainErr (List (ℤ × Lvl 0)) :=
  let vj := topDown α β n F (classDesc lo hi n j) []
  match vj.find? (fun p => p.1 < lo ∧ p.2 ≠ 0) with
  | some p => .error (.noSol j (p.1 + n))
  | none => .ok (vj.filter (fun p => lo ≤ p.1))

/-- **X7, all classes `j = 1, …, n − 1`.** -/
def classesNZ (α β : Lvl 0) (n : ℕ) (F : Lvl 1) (lo hi : ℤ) :
    List ℕ → Except ChainErr (List (ℤ × Lvl 0))
  | [] => .ok []
  | j :: js => do
    let vj ← classNZ α β n F lo hi j
    let rest ← classesNZ α β n F lo hi js
    pure (vj ++ rest)

/-- **X7, class 0 below degree 0.** For `m` in `ms` (ascending), `v_m` from v1's
`rdeBase (mα) (F_m − (m − n)β·v_{m−n})` over `ℚ(x)`. -/
def bottomUp (α β : Lvl 0) (n : ℕ) (F : Lvl 1) :
    List ℤ → List (ℤ × Lvl 0) → Except ChainErr (List (ℤ × Lvl 0))
  | [], acc => .ok acc
  | m :: ms, acc =>
    let rhs := coeffAt F m - (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n)
    match rdeBase (((m : ℚ) : Lvl 0) * α) rhs with
    | .sol y => bottomUp α β n F ms ((m, y) :: acc)
    | .no => .error (.noSol 0 m)
    | _ => .error (.failed "rdeBase: undecided or err")

/-- **X7, the certificate** `(v, c₀, w)` before the check (ADR §2.4). Class `j ≠ 0`:
`classesNZ`. Class 0: `bottomUp` for `m < 0`, `topDown` for `m ≥ 2n`, then
`c₀ := (F_n − v_n′ − nα v_n)/β ∈ ℚ` (else `E_n` has no solution), `v₀ := 0`,
`w := F₀ + nβ·v_{−n} − c₀α`. -/
def chainCore (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : Except ChainErr (Lvl 1 × ℚ × Lvl 0) := do
  if β = 0 ∨ n = 0 then throw (.failed "β = 0 or n = 0")
  let N : ℤ := n
  let lo : ℤ := -(tPow F : ℤ)
  let hi : ℤ := (F.1.num.natDegree : ℤ) - tPow F
  let v₁ ← classesNZ α β n F lo hi ((List.range n).drop 1)
  let vneg ← bottomUp α β n F (classDesc lo (-1) n 0).reverse []
  let v₀ := topDown α β n F (classDesc (2 * N) hi n 0) vneg
  let vn := look v₀ N
  let c := (coeffAt F N - Tower.base.D vn - (N : Lvl 0) * α * vn) / β
  let some c₀ := Risch.Build.ratOf c | throw (.noSol 0 N)
  let w := coeffAt F 0 + (N : Lvl 0) * β * look v₀ (-N) - (c₀ : Lvl 0) * α
  let vT : Lvl 1 := (v₁ ++ v₀).foldl (fun acc p => acc + Lvl.up p.2 * (Lvl.t 0 : Lvl 1) ^ p.1) 0
  pure (vT, c₀, w)

/-- **X7. The chain**: `chainCore`, then the exact identity check
`F = Dη v + c₀·Dη t / t + w` in `Lvl 1`; `integral` only if it holds. -/
def chain (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : ChainOut :=
  match chainCore α β n F with
  | .ok (v, c₀, w) =>
    if Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F then
      .integral v c₀ w
    else .failed "identity check"
  | .error (.noSol j m) => .notElementary j m
  | .error (.failed msg) => .failed msg

/-- **X8. The run**: the front end, then the chain on the computed problem (rule 9c). -/
inductive G0XResult (e : Expr) where
  | integral (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
  | notElementary (P : G0XProblem) (h : toG0X e = some P) (cls : ℕ) (deg : ℤ)
  | refused (msg : String)

/-- **X8.** -/
def runG0X (e : Expr) : G0XResult e :=
  match h : toG0X e with
  | none => .refused "not in G0X (toG0X)"
  | some P =>
    match chain (alphaOf P) (betaOf P) P.n P.F with
    | .integral v c₀ w => .integral P h v c₀ w
    | .notElementary j m => .notElementary P h j m
    | .failed msg => .refused msg

/-- The verdict, for tests. -/
def G0XResult.verdict {e : Expr} : G0XResult e → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused m => "refused: " ++ m

/-! ### X9: the meaning, and the statements for sign-off -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **X9. The meaning of an answer** in `S` at `X`.
* `integral`: an elementary integral in `L` (constants contained, as v1's `integral`), **and**
  the certificate's identity in `L` through a realization `ρ` of the model `ℚ(x)(t)` that sends
  `x ↦ X`, respects `Dη`, sends `t` to an inverse `n`-th root of the radicand's value, **and
  reads the problem as `e` (`e = ρ F`, the source equation; v2, review H-1)**. Without the
  source equation the root condition pins `ρ(t)` only up to an `n`-th root of unity, and for
  `n = 2` the meaning held for the certificate read on the other branch (the review's F1). With
  it the meaning reads the certificate exactly (X-S9) and in every realization (X-S10), the
  `∃ R ∧ ∀ R` pattern of ADRs 0014/0017.
* `notElementary`: no elementary integral over `L`, even with new constants.
* `refused`: nothing. -/
def G0XResult.Holds {e : Expr} (S : ExpLog L) (X : L) : G0XResult e → Prop
  | .integral P _ v c₀ w =>
      HasElementaryIntegral L (e.eval S X) ∧
      ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧
        (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
        (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
        e.eval S X = ρ P.F ∧
        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w)
  | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
  | .refused _ => True

end Meaning

section Statements

open Polynomial

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **X-S1. The transfer (realization).** In any exp/log structure with `X′ = 1` and constant
`C`: for a problem the front end computed from `e`, there is an injective `ρ : ℚ(x)(t) → L`
with `ρ x = X`, `ρ ∘ Dη = ′ ∘ ρ`, `ρ(t)⁻ⁿ` the radicand's value `a(X)·e^{qX} + b(X)`, and
`e`'s value `ρ F`. (`q·X ∈ S.A` because `q` is one of `e`'s own exponents; `t` is
transcendental over `ℚ(X)` by Lemma B and (F3) over `C(X)`; the radical nodes' values are
powers of one `n`-th root by the `E`-additivity on `S.A`.) -/
theorem toG0X_sound (e : Expr) (P : G0XProblem) (hP : toG0X e = some P)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined S X) :
    ∃ ρ : Lvl 1 →+* L, Function.Injective ρ ∧ ρ (Lvl.x 1) = X ∧
      (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
      (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
      P.rad.eval S X = ρ (Lvl.up P.a) * S.E ((P.q : L) * X) + ρ (Lvl.up P.b) ∧
      e.eval S X = ρ P.F := by
  sorry

/-- **X-S2. Provenance** (rule 9c): the answer is the chain's on the computed problem.
**Proved** (draft v2). -/
theorem runG0X_integral_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P} {v : Lvl 1}
    {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w) :
    chain (alphaOf P) (betaOf P) P.n P.F = .integral v c₀ w := by
  unfold runG0X at hr
  split at hr
  · cases hr
  · split at hr
    · rename_i hc
      cases hr
      exact hc
    · cases hr
    · cases hr

theorem runG0X_notElementary_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P}
    {j : ℕ} {m : ℤ} (hr : runG0X e = .notElementary P h j m) :
    chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m := by
  unfold runG0X at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · rename_i hc
      cases hr
      exact hc
    · cases hr

/-- **X-S3. The chain's `integral` is its identity** (exact equality in `Lvl 1`). **Proved**
(draft v2; review L-1's calibration). -/
theorem chain_integral {α β : Lvl 0} {n : ℕ} {F v : Lvl 1} {c₀ : ℚ} {w : Lvl 0}
    (h : chain α β n F = .integral v c₀ w) :
    Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F := by
  unfold chain at h
  split at h
  · split_ifs at h with hid
    cases h
    exact hid
  · cases h
  · cases h

/-- **X-S4. The chain's `notElementary` is exact** on every problem the front end computes:
no Laurent `v ∈ ℚ(x)(t)`, `c₀ ∈ ℚ`, `w ∈ ℚ(x)` give `F = Dη v + c₀·Dη t / t + w`. (Uses
`rdeBase_no`, (F3) for `P` (X-S5), `β ≠ 0` and uniqueness of every step; ADR §2.4.) -/
theorem chain_notElementary (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) {j : ℕ} {m : ℤ}
    (h : chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m) :
    ¬ ∃ v : Lvl 1, IsLaurentB v = true ∧ ∃ (c₀ : ℚ) (w : Lvl 0),
      Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
        (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F := by
  sorry

/-- **X-S5. (F3) and the side conditions for every computed problem**: `n ≥ 2`, `β ≠ 0`,
`b ≠ 0`, `b′ = −nαb − nβ`, and no nonzero `f ∈ ℚ(x)` with `f′ = N·(−nα)·f` (`N ≥ 1`):
`−nα = a′/a + q` with `q ≠ 0` (Lemma C on `f/aᴺ`). -/
theorem g0x_side (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) :
    2 ≤ P.n ∧ betaOf P ≠ 0 ∧ P.b ≠ 0 ∧
    Tower.base.D P.b = -(P.n : Lvl 0) * alphaOf P * P.b - (P.n : Lvl 0) * betaOf P ∧
    ∀ N : ℕ, 0 < N → ∀ f : Lvl 0,
      Tower.base.D f = (N : Lvl 0) * (-(P.n : Lvl 0) * alphaOf P) * f → f = 0 := by
  sorry

/-- **X-S6. The guard gives irreducibility** of `1 − b·tⁿ` over `C(x)`, `C` algebraically
closed (Capelli), for the image of `b` under any ring hom `φ : ℚ(x) → C(x)` with `φ x = x`. -/
theorem notPowerGuard_irreducible (b : Lvl 0) (n : ℕ) (hn : 2 ≤ n)
    (hg : notPowerGuard b n = true) (φ : Lvl 0 →+* RatFunc C) (hφ : φ (Lvl.x 0) = RatFunc.X) :
    Irreducible (1 - Polynomial.C (φ b) * X ^ n : (RatFunc C)[X]) := by
  sorry

/-- **X-S7. Soundness** (the house hypotheses of `integrateExpr_sound`): every answer holds. -/
theorem runG0X_sound (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (runG0X e).Holds S X := by
  sorry

/-- **X-S8. Completeness on the class**: on an input the front end accepts, the run never
refuses (the chain never answers `failed`: `rdeBase` has no `undecided`/`err` on `ℚ(x)`,
`rdeBase_spec`; the identity check passes by X-S3's construction). -/
theorem runG0X_total (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) :
    ∀ msg, runG0X e ≠ .refused msg := by
  sorry

/-- `ρ` of the certificate's identity, for any `ρ` respecting `Dη` (helper; proved). -/
theorem rho_ident (P : G0XProblem) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) =
      ρ (Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
        (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w) := by
  simp only [map_add, map_mul, map_div₀, map_ratCast, ← hD, Differential.logDeriv]

/-- **X-S9. The `integral` meaning reads the certificate** (v2, review H-1; the review's R1).
For every `n`: if X9 holds, the certificate's identity is exactly `F` in `ℚ(x)(t)`. So the branch
forgery of R-exp-1244 (`−2x·√u`, whose identity is not `F`) fails X9 (Appendix D, F1′).
**Proved.** -/
theorem integral_holds_reads {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
    (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (H : (G0XResult.integral P h v c₀ w).Holds S X) :
    Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F := by
  obtain ⟨-, ρ, -, hD, -, hF, hid⟩ := H
  rw [rho_ident P ρ hD] at hid
  exact ρ.injective (hid.symm.trans hF)

/-- **X-S10. The `∀ ρ` form** (the review's R3): if X9 holds, the identity holds in **every**
realization that respects `Dη` and reads `e` as `F`. **Proved.** -/
theorem integral_holds_forall {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
    (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (H : (G0XResult.integral P h v c₀ w).Holds S X)
    (ρ' : Lvl 1 →+* L) (hD' : ∀ g, ρ' (Dη (alphaOf P) (betaOf P) P.n g) = (ρ' g)′)
    (hF' : e.eval S X = ρ' P.F) :
    e.eval S X = (ρ' v)′ + (c₀ : L) * Differential.logDeriv (ρ' (Lvl.t 0)) + ρ' (Lvl.up w) := by
  rw [rho_ident P ρ' hD', integral_holds_reads S X P h v c₀ w H, hF']

end Statements

end G0X

end Risch.NLM
```

## Appendix B: the tests v3 (verbatim; unchanged from v2)

`~/scratch/adr28/CorpusBody.lean` (generated by `~/scratch/adr28/scripts/expr2lean.py` from `corpus/explog_expr_results.json`, the Lean corpus run's own `Expr` text, with a round-trip check):

```lean
namespace Risch.NLM.Corpus

/-- R-exp-1226: `((exp(x) + (1)))*((exp(((1/2))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1226 : Risch.Build.Expr := (.mul (.add (.exp .x) (.rat (1/1 : ℚ))) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1243: `((exp(x))*((exp(((1/2))*(log((x + exp(x))))))**(-1)) + ((1))*((exp(((1/2))*(log((x + exp(x))))))**(-1)))` -/
def R_exp_1243 : Risch.Build.Expr := (.add (.mul (.exp .x) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul (.rat (1/1 : ℚ)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))))

/-- R-exp-1244: `(((x)*((exp(x) + (1))))*((exp(((1/2))*(log((x + exp(x))))))**(-1)) + ((2))*(exp(((1/2))*(log((x + exp(x)))))))` -/
def R_exp_1244 : Risch.Build.Expr := (.add (.mul (.mul .x (.add (.exp .x) (.rat (1/1 : ℚ)))) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul (.rat (2/1 : ℚ)) (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x)))))))

/-- R-exp-1245: `((((x)*(exp(x)))*((exp(((1/2))*(log((x + exp(x))))))**(-1)) + (x)*((exp(((1/2))*(log((x + exp(x))))))**(-1))) + ((2))*(exp(((1/2))*(log((x + exp(x)))))))` -/
def R_exp_1245 : Risch.Build.Expr := (.add (.add (.mul (.mul .x (.exp .x)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul .x (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))) (.mul (.rat (2/1 : ℚ)) (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x)))))))

/-- R-exp-1246: `((x)*((exp(x) + (1))))*((exp(((1/2))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1246 : Risch.Build.Expr := (.mul (.mul .x (.add (.exp .x) (.rat (1/1 : ℚ)))) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1247: `(((x)*(exp(x)))*((exp(((1/2))*(log((x + exp(x))))))**(-1)) + (x)*((exp(((1/2))*(log((x + exp(x))))))**(-1)))` -/
def R_exp_1247 : Risch.Build.Expr := (.add (.mul (.mul .x (.exp .x)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul .x (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))))

/-- R-exp-1248: `((x)*(exp(x)))*((exp(((1/2))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1248 : Risch.Build.Expr := (.mul (.mul .x (.exp .x)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1250: `((((x)**(2))*((((3))*((x)**(2)) + ((5))*(exp(x)))))*((((5))*(exp(((1/2))*(log(((x)**(3) + ((5))*(exp(x))))))))**(-1)) + ((((4))*(x))*(exp(((1/2))*(log(((x)**(3) + ((5))*(exp(x))))))))*(((5))**(-1)))` -/
def R_exp_1250 : Risch.Build.Expr := (.add (.mul (.mul (.zpow .x (2)) (.add (.mul (.rat (3/1 : ℚ)) (.zpow .x (2))) (.mul (.rat (5/1 : ℚ)) (.exp .x)))) (.zpow (.mul (.rat (5/1 : ℚ)) (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add (.zpow .x (3)) (.mul (.rat (5/1 : ℚ)) (.exp .x))))))) (-1))) (.mul (.mul (.mul (.rat (4/1 : ℚ)) .x) (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add (.zpow .x (3)) (.mul (.rat (5/1 : ℚ)) (.exp .x))))))) (.zpow (.rat (5/1 : ℚ)) (-1))))

/-- R-exp-1251: `(((x)**(2))*(exp(x)))*((exp(((1/2))*(log(((x)**(3) + ((5))*(exp(x)))))))**(-1))` -/
def R_exp_1251 : Risch.Build.Expr := (.mul (.mul (.zpow .x (2)) (.exp .x)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add (.zpow .x (3)) (.mul (.rat (5/1 : ℚ)) (.exp .x)))))) (-1)))

/-- R-exp-1253: `(((-1) + ((-1))*(exp(x))))*((exp(((1/3))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1253 : Risch.Build.Expr := (.mul (.add (.rat (-1/1 : ℚ)) (.mul (.rat (-1/1 : ℚ)) (.exp .x))) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1254: `(((x)*((exp(((1/3))*(log((x + exp(x))))))**(-1)) + ((-1))*(exp(((2/3))*(log((x + exp(x))))))) + ((-1))*(((1))*((exp(((1/3))*(log((x + exp(x))))))**(-1))))` -/
def R_exp_1254 : Risch.Build.Expr := (.add (.add (.mul .x (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul (.rat (-1/1 : ℚ)) (.exp (.mul (.rat (2/3 : ℚ)) (.log (.add .x (.exp .x))))))) (.mul (.rat (-1/1 : ℚ)) (.mul (.rat (1/1 : ℚ)) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))))

/-- R-exp-1255: `(x)*((exp(((1/3))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1255 : Risch.Build.Expr := (.mul .x (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1257: `((((5))*(x) + ((((2))*(x) + (3)))*(exp(x))))*((exp(((1/3))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1257 : Risch.Build.Expr := (.mul (.add (.mul (.rat (5/1 : ℚ)) .x) (.mul (.add (.mul (.rat (2/1 : ℚ)) .x) (.rat (3/1 : ℚ))) (.exp .x))) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1258: `((((((2))*(x))*(exp(x)))*((exp(((1/3))*(log((x + exp(x))))))**(-1)) + (((2))*(x))*((exp(((1/3))*(log((x + exp(x))))))**(-1))) + ((3))*(exp(((2/3))*(log((x + exp(x)))))))` -/
def R_exp_1258 : Risch.Build.Expr := (.add (.add (.mul (.mul (.mul (.rat (2/1 : ℚ)) .x) (.exp .x)) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul (.mul (.rat (2/1 : ℚ)) .x) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))) (.mul (.rat (3/1 : ℚ)) (.exp (.mul (.rat (2/3 : ℚ)) (.log (.add .x (.exp .x)))))))

/-- R-exp-1266: `((x)**(2))*((exp(((1/2))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1266 : Risch.Build.Expr := (.mul (.zpow .x (2)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1295: `(((((5))*((x)**(2)) + ((3))*(exp(((1/3))*(log((x + exp(x))))))) + ((((2))*((x)**(2)) + ((3))*(x)))*(exp(x))))*(((x)*(exp(((1/3))*(log((x + exp(x)))))))**(-1))` -/
def R_exp_1295 : Risch.Build.Expr := (.mul (.add (.add (.mul (.rat (5/1 : ℚ)) (.zpow .x (2))) (.mul (.rat (3/1 : ℚ)) (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))))) (.mul (.add (.mul (.rat (2/1 : ℚ)) (.zpow .x (2))) (.mul (.rat (3/1 : ℚ)) .x)) (.exp .x))) (.zpow (.mul .x (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x)))))) (-1)))

end Risch.NLM.Corpus
```

`~/scratch/adr28/TestsBody.lean`:

```lean
/-! # ADR 0028 draft v1: tests (Appendix B). Compiled after the draft and `Corpus.lean`. -/

namespace Risch.NLM.Tests

open Risch Risch.Build Risch.NLM Risch.NLM.Corpus

abbrev E := Risch.Build.Expr
def q (r : ℚ) : E := .rat r
def ex : E := .exp .x
def exq (r : ℚ) : E := .exp (.mul (.rat r) .x)
def rt (c : ℚ) (A : E) : E := .exp (.mul (.rat c) (.log A))
def u : E := .add .x ex                 -- x + eˣ
def up : E := .add (q 1) ex              -- u′ = 1 + eˣ
def sq (A : E) : E := rt (1/2) A
def isq (A : E) : E := .zpow (sq A) (-1)
def v (e : E) : String := (runG0X e).verdict

/-! ## The corpus (16 entries, the Lean run's own `Expr` text; Rubi: 10 el, 6 no result) -/
#guard v R_exp_1226 == "integral"
#guard v R_exp_1243 == "integral"
#guard v R_exp_1244 == "integral"
#guard v R_exp_1245 == "integral"
#guard v R_exp_1246 == "notElementary"
#guard v R_exp_1247 == "notElementary"
#guard v R_exp_1248 == "notElementary"
#guard v R_exp_1250 == "integral"
#guard v R_exp_1251 == "notElementary"
#guard v R_exp_1253 == "integral"
#guard v R_exp_1254 == "integral"
#guard v R_exp_1255 == "notElementary"
#guard v R_exp_1257 == "integral"
#guard v R_exp_1258 == "integral"
#guard v R_exp_1266 == "notElementary"
#guard v R_exp_1295 == "integral"

/-! ## Honest-input controls (checklist 3): every `notElementary` exit has integrable neighbours -/
-- C3: D(x√u)
#guard v (.add (sq u) (.mul (.mul .x up) (.mul (q (1/2)) (isq u)))) == "integral"
-- C4: D(x²√u) + 1/x
#guard v (.add (.add (.mul (.mul (.zpow .x 2) up) (.mul (q (1/2)) (isq u)))
    (.mul (.mul (q 2) .x) (sq u))) (.inv .x)) == "integral"
-- C5: D(u^{−1/2}) = −u′/(2u^{3/2})
#guard v (.mul (.mul (q (-1/2)) up) (rt (-3/2) u)) == "integral"
-- C6: D(x³u^{1/3})
#guard v (.add (.mul (.mul up (.zpow .x 3)) (.mul (q (1/3)) (rt (-2/3) u)))
    (.mul (.mul (q 3) (.zpow .x 2)) (rt (1/3) u))) == "integral"
-- C7: D(u^{3/2})
#guard v (.mul (.mul (q (3/2)) up) (sq u)) == "integral"
-- C9: D(log u + 2√u), a nonzero c₀
#guard v (.add (.mul up (.inv u)) (.mul up (isq u))) == "integral"
-- C10: D(eˣ + 2√u), a class-0 RDE at degree −2
#guard v (.add ex (.mul up (isq u))) == "integral"
-- C11: D((x−1)eˣ + x√u)
#guard v (.add (.add (.mul .x ex) (.mul (.mul up .x) (.mul (q (1/2)) (isq u)))) (sq u)) == "integral"
-- q = 1/2: D(√(e^{x/2} + x))
#guard v (.mul (.add (.mul (q (1/2)) (exq (1/2))) (q 1))
    (.mul (q (1/2)) (isq (.add (exq (1/2)) .x)))) == "integral"
-- 0·√u
#guard v (.mul (q 0) (sq u)) == "integral"

/-! ## Negative controls -/
#guard v (sq u) == "notElementary"                                   -- N1 √u
#guard v (isq u) == "notElementary"                                  -- N2 1/√u
#guard v (.add (.add (sq u) (.mul (.mul .x up) (.mul (q (1/2)) (isq u)))) (isq u))
    == "notElementary"                                               -- N3 C3 + 1/√u
#guard v (.mul ex (isq u)) == "notElementary"                        -- N4 eˣ/√u
#guard v (rt (1/3) u) == "notElementary"                             -- N5 u^{1/3}
#guard v (.add (.mul ex (.inv .x)) (.mul up (isq u))) == "notElementary"  -- N7 (Ei: RDE no)
#guard v (.add (.mul (.mul .x up) (.inv u)) (.mul up (isq u)))
    == "notElementary"                                               -- N8 c₀ = −2x

/-! ## Degenerate settings and refusals (checklist 2) -/
#guard v (.mul (exq 2) (sq u)) == "notElementary"   -- q must be 1 (chooseQ), not the first exponent 2
#guard v (.add (rt (1/3) u) (rt (1/5) u)) == "notElementary"   -- n = lcm(3, 5) = 15 (mutant M22: max gives 5)
#guard v (.add (sq u) (rt (1/3) u)) == "refused: not in G0X (toG0X)"   -- n = 6: even n ≥ 4 refused
#guard v (.mul .x (sq (.add .x (q 1)))) == "refused: not in G0X (toG0X)"            -- no θ
#guard v (.mul .x ex) == "refused: not in G0X (toG0X)"                              -- no radical
#guard v (.mul (sq u) (sq (.add .x (exq 2)))) == "refused: not in G0X (toG0X)"       -- two radicands
-- `e^{2x} + x` and `e^{3x} + x` ARE in the class: the only exponent is 2 (resp. 3), so q = 2
-- (resp. 3) and the radicand is linear in θ = e^{qx}
#guard v (isq (.add (exq 2) .x)) == "notElementary"
#guard v (isq (.add (exq 3) .x)) == "notElementary"
#guard v (.mul (.add (q 1) (.mul (q 3) (exq 3))) (.mul (q (1/2)) (isq (.add (exq 3) .x)))) == "integral"
-- genuinely quadratic / cubic in θ = eˣ (another exponent present): refused (genus ≥ 1 for cubic)
#guard v (isq (.add (.add (exq 2) ex) .x)) == "refused: not in G0X (toG0X)"
#guard v (.mul ex (isq (.add (exq 3) .x))) == "refused: not in G0X (toG0X)"
#guard v (isq (.add (.add (exq 3) ex) .x)) == "refused: not in G0X (toG0X)"
#guard v (sq (.mul .x ex)) == "refused: not in G0X (toG0X)"                          -- b = 0 (reducible)
#guard v (.mul ex (isq (.add .x (q 1)))) == "refused: not in G0X (toG0X)"            -- a = 0
#guard v (.mul ex (.exp (.mul (q 2) (.log u)))) == "refused: not in G0X (toG0X)"     -- integer exponent only
#guard v (.mul (.exp (.neg .x)) (isq u)) == "refused: not in G0X (toG0X)"            -- exp(−x): not linExp?
#guard v (.mul (.inv ex) (isq u)) == "refused: not in G0X (toG0X)"                   -- 1/θ: pole at θ = 0 (stage X5c; IsLaurentB)
#guard v (.mul (.inv (.add u (q 1))) (sq u)) == "refused: not in G0X (toG0X)"        -- 1/(u + 1): a normal place (X5b; IsLaurentB)
#guard v (.mul (sq u) (.exp (.mul (q 2) (.log (.add .x (q 1)))))) == "refused: not in G0X (toG0X)"  -- (x+1)² as exp(2·log(x+1)): another radicand, integer exponent
#guard v (.mul .x (isq (.add ex (q 5)))) == "refused: not in G0X (toG0X)"            -- b constant (ADR 0010's shape; guard)
#guard v (.inv (.add (q 1) (sq u))) == "refused: not in G0X (toG0X)"                 -- normal place (stage X5b)
#guard v (.mul (.log .x) (sq u)) == "refused: not in G0X (toG0X)"                    -- another log
#guard v (.mul (.exp (.add .x (q 1))) (sq u)) == "refused: not in G0X (toG0X)"       -- exp(x + 1): not linear
#guard v (sq (.add (q 0) ex)) == "refused: not in G0X (toG0X)"                       -- radicand eˣ: b = 0

/-! ## The "b is not a power" guard (X4) and its control -/
def xL : Lvl 0 := Lvl.x 0
#guard notPowerGuard xL 2
#guard !notPowerGuard (xL ^ 2) 2
#guard notPowerGuard (xL ^ 3) 2
#guard !notPowerGuard (xL ^ 3) 3
#guard notPowerGuard (xL ^ 2) 3
#guard !notPowerGuard (xL ^ 6 / (xL + 1) ^ 2) 2
#guard notPowerGuard (xL ^ 2 * (xL + 1)) 2
#guard !notPowerGuard (4 : Lvl 0) 2          -- constants are powers in C
#guard notPowerGuard (1 / xL) 2               -- the denominator counts
#guard !notPowerGuard ((-4) * xL ^ 4) 4       -- even n ≥ 4 refused (Capelli's −4c⁴ case)
#guard !notPowerGuard xL 4                      -- even n ≥ 4 refused even for b = x
#guard notPowerGuard xL 5                       -- odd n
#guard v (rt (1/4) u) == "refused: not in G0X (toG0X)"   -- u^{1/4}: n = 4
-- O1, O3: b = x² is refused
#guard v (isq (.add ex (.zpow .x 2))) == "refused: not in G0X (toG0X)"
#guard v (.mul (.add .x (q (-2))) (isq (.add ex (.zpow .x 2)))) == "refused: not in G0X (toG0X)"
/-- **The guard's control (O3).** `(x − 2)/√(eˣ + x²) = D log((y − x)/(y + x))` is elementary,
but the chain *without the guard* (on the same `F = (x − 2)·t`, `a = 1`, `b = x²`, `n = 2`)
answers `notElementary`: the special logs `log(1 ∓ x·t)` are outside its log span. -/
def o3F : Lvl 1 := Lvl.up (xL - 2) * Lvl.t 0
def o3α : Lvl 0 := -1 / 2
def o3β : Lvl 0 := (xL ^ 2 - 2 * xL) / 2
#guard match chain o3α o3β 2 o3F with | .notElementary .. => true | _ => false
-- and the same chain on the guarded radicand b = x (N2's F = t) also says notElementary,
-- which is correct there (control of the control: the chain itself is not broken)
#guard match chain (-1/2) ((xL - 1) / 2) 2 (Lvl.t 0) with | .notElementary .. => true | _ => false

/-! ## The chain's identity on an integral answer (X-S3 on an example) -/
#guard match chain (-1/2) ((xL - 1) / 2) 2 ((Lvl.t 0) ^ (-1 : ℤ) * 0 + (Lvl.t 0) ^ (-1 : ℤ)) with
  | .integral _ _ _ => false | _ => true    -- 1/t = √u alone is N1: not integral


/-! ## v2: `notElementary` cites the failing equation `E_deg`, `deg ≡ cls (mod n)` (review N-1) -/
def cite {e : E} : G0XResult e → Option (ℕ × ℤ)
  | .notElementary _ _ j m => some (j, m)
  | _ => none
#guard ([R_exp_1246, R_exp_1247, R_exp_1248, R_exp_1251, R_exp_1266].map fun e => cite (runG0X e))
  == [some (1, -1), some (1, -1), some (1, -1), some (1, -1), some (1, 1)]
#guard cite (runG0X R_exp_1255) == some (1, 1)                 -- n = 3
#guard cite (runG0X (sq u)) == some (1, -1)                    -- N1
#guard cite (runG0X (rt (1/3) u)) == some (2, -1)              -- N5: −1 ≡ 2 (mod 3)
#guard cite (runG0X (.add (.mul ex (.inv .x)) (.mul up (isq u)))) == some (0, -2)          -- N7: RDE at E_{−2}
#guard cite (runG0X (.add (.mul (.mul .x up) (.inv u)) (.mul up (isq u)))) == some (0, 2)  -- N8: c₀ at E_n

/-! ## v2: `exp(0·x)` (review N-2). `linExp?` (ADR 0014's F1) already drops `r = 0`, so `thetaRs`
never lists `0` and `chooseQ` never sees it; the refusal comes from `nf`, which reads no
`exp(0·x)` node. Recorded as behaviour (reach only). -/
def e0 : E := .exp (.mul (q 0) .x)
#guard thetaRs (.mul e0 (.mul up (isq u))) == [1]
#guard v (.mul e0 (.mul up (isq u))) == "refused: not in G0X (toG0X)"

end Risch.NLM.Tests


/-! # ADR 0028 review: tests for the paths the probe mutants found untested (all honest `integral`s) -/
namespace Risch.NLM.Tests
-- X1: D(1/u + √u) = −u′/u² + u′/(2√u): class 0 at degree 2n (top-down division; c₀ reads v_n)
#guard v (.add (.mul (.neg up) (.zpow u (-2))) (.mul (.mul (q (1/2)) up) (isq u))) == "integral"
-- X2: D(u²/(x² − x) + √u): coupled class-0 RDEs at degrees −4 and −2 (the coupling is needed)
#guard v (.add (.add (.mul (.mul (q 2) (.mul u up)) (.inv (.add (.zpow .x 2) (.neg .x))))
    (.neg (.mul (.zpow u 2) (.mul (.add (.mul (q 2) .x) (q (-1)))
      (.zpow (.add (.zpow .x 2) (.neg .x)) (-2))))))
    (.mul (.mul (q (1/2)) up) (isq u))) == "integral"
-- X3: a non-constant: D√(x²·u) = D(x√u) (a = x², b = x³)
#guard v (.mul (.add (.mul (.mul (q 2) .x) ex) (.add (.mul (.zpow .x 2) ex) (.mul (q 3) (.zpow .x 2))))
    (.mul (q (1/2)) (isq (.add (.mul (.zpow .x 2) ex) (.zpow .x 3))))) == "integral"
-- X4: R-exp-1244 written with `.inv` on the radical (not `zpow · (−1)`)
#guard v (.add (.mul (.mul .x up) (.inv (sq u))) (.mul (q 2) (sq u))) == "integral"
end Risch.NLM.Tests
```

## Appendix C: commands and outputs (drafts v1–v3, 2026-11-14)

### Draft v3 (2026-11-14)

1. **Compile:** A ++ B ++ D (`RunCtrl.lean`): exit 0, 12 `sorry` warnings, 87 + 17 `#guard`s
   pass; 15.1 s, 3.48 GB.
2. **Mutants:** the same spec, on v3: exit 0; 25 caught, 5 equivalent, 2 required,
   0 unexplained; 515 s. The 32 per-mutant lines are identical to v2's (`diff` of
   `~/scratch/adr28/mutants-v2.out` and `mutants-v3.out`).
3. **Failure sites:** 18 rows, exit 0.
4. **The re-review note's provenance:** `python3 -I ~/scratch/adr28/prov28v2.py <transcript>`:
   3 writes, `replayed == file: True`; the final message contains the file.
5. **`diff -u` of the draft, v2 → v3** (verbatim):

```diff
--- Draft-v2.lean	2026-11-14 13:12:58.767551622 -0500
+++ Draft.lean	2026-11-14 13:12:58.776665862 -0500
@@ -120,10 +120,14 @@
     NoCancelAt (bernoulliEta α β n) p := by
   sorry
 
-/-- **B5. Closure** (v2, review M-1): `C`-linear combinations of elements of `K` with elementary
-integrals (any constants) have one. (Adjoin both logs/antiderivatives in one tower; H8's
-construction.) -/
+/-- **B5. Closure** (v2, review M-1; v3, re-review L-1′): `C`-linear combinations of elements
+of `K` with elementary integrals (any constants) have one, when `K`'s constants are
+algebraically closed. Proof: H7 (`liouville_anyConstants`, needs `ConstantsAlgClosed K`) gives
+Liouville forms for `a` and `b`; their `C`-combination is one (`c·cᵢ` is constant by
+`hconst`); H8 (`hasElementaryIntegral_of_liouville`) gives the integral. Without
+`ConstantsAlgClosed K` the two antiderivatives' extensions would need amalgamating. -/
 theorem hasElementaryIntegralAnyConstants_lincomb {C : Type u} [Field C] [Algebra C K]
+    (hK : ConstantsAlgClosed K)
     (hconst : ∀ c : C, (algebraMap C K c)′ = 0) {a b : K} (c d : C)
     (ha : HasElementaryIntegralAnyConstants K a) (hb : HasElementaryIntegralAnyConstants K b) :
     HasElementaryIntegralAnyConstants K (algebraMap C K c * a + algebraMap C K d * b) := by
@@ -136,7 +140,8 @@
 derivation, Appendix D §6, and (b), `K = C(x, eˣ)`): a Laurent `f` has an elementary integral
 (any constants) iff `f = v′ + c₀·t′/t + w` with `v` Laurent, `c₀ ∈ C`, and `w ∈ K` having an
 elementary integral over `K`. For G0X (`K = C(X)`) `hα` holds: every element of `C(X)` has an
-elementary integral. -/
+elementary integral. (v3, re-review L-1′: `ConstantsAlgClosed K` follows from `hconst` and `hC`,
+since `Const(K) ⊆ Const(K(t)) = C`; the proof uses it for H7 on `w`, then H8 over `K(t)`.) -/
 theorem bernoulli_reduced_iff {C : Type u} [Field C] [IsAlgClosed C] [Algebra C K]
     {α β b : K} {n : ℕ} (hn : 0 < n) (hβ : β ≠ 0) (hb0 : b ≠ 0)
     (hconst : ∀ c : C, (algebraMap C K c)′ = 0)
```

6. **`diff -u` of the controls, v2 → v3** (verbatim; docstrings only):

```diff
--- Ctrl-v2.lean	2026-11-14 13:12:58.768401190 -0500
+++ Ctrl.lean	2026-11-14 13:12:58.776837275 -0500
@@ -1,5 +1,5 @@
 
-/-! # ADR 0028 draft v2: statement-level controls (Appendix D)
+/-! # ADR 0028 draft v3: statement-level controls (Appendix D)
 
 Sections 1–4 and the repair controls are the independent review's `d/Ctrl.tail`
 (`~/scratch/review-adr28/`, 2026-11-14), adopted with these changes only: v1's meaning is kept
@@ -313,12 +313,15 @@
 
 /-! ## 6. Review M-1, counterexample (a): B4 needs `hα` (the zero derivation)
 
-`K = ℚ` with the zero derivation, `n = 1`, `α = 1`, `β = −1`, `b = 1`: `t′ = t − t²`. Every
-hypothesis of v1's B4 holds (below: `hb`, (F3), `β ≠ 0`, `b ≠ 0`, `1 − t` irreducible; no new
-constants is the review's argument), and `1 = (log(t/(1 − t)))′` is integrable over `K(t)`
-(`#guard` below, in the executable model `Frac ℚ`). But B4 v1's right side forces `w = 1`, and
-`1` has no elementary integral over `(ℚ, 0)` (every element of an elementary extension of a
-field with the zero derivation is a constant; argued, not machine-checked). v2's B4 assumes
+`K = C` algebraically closed (e.g. `ℚ̄`), with the zero derivation, `n = 1`, `α = 1`, `β = −1`,
+`b = 1`: `t′ = t − t²`. (v3, re-review N-1′: v2 said `K = ℚ`, which cannot satisfy B4's
+`IsAlgClosed C` and `hC`.) Every hypothesis of v1's B4 holds: `hb`, (F3), `β ≠ 0`, `b ≠ 0`,
+`1 − t` irreducible, and no new constants (the review's argument). And `1 = (log(t/(1 − t)))′` is
+integrable over `K(t)`. **The identities are rational, so they are checked over `ℚ ⊂ C`:**
+`ceA_hb`, `ceA_hexp`, `ceA_irr` and the `#guard`s below, in the executable model `Frac ℚ`, are
+stand-ins that hold verbatim over `C`. But B4 v1's right side forces `w = 1`, and `1` has no
+elementary integral over `(C, 0)` (every element of an elementary extension of a field with the
+zero derivation is a constant; argued, not machine-checked). v2's B4 assumes
 `hα : HasElementaryIntegralAnyConstants K α`, which fails here (`α = 1`): the counterexample is
 excluded by the new hypothesis. -/
 
```

### Draft v2 (2026-11-14)

1. **Compile:** A ++ B ++ D (`RunCtrl.lean`): exit 0.
   - 87 `#guard`s in B and 17 in D pass; 14.8 s, 3.48 GB RSS.
   - `sorry` warnings: one per unproved statement. Proved: X-S2 (both), X-S3, X-S9, X-S10, the
     helper `rho_ident`.
   - `#print axioms` (Appendix D's tail): `[propext, Classical.choice, Quot.sound]` for
     `holds_flip`, `holds_forgery_1244`, `holds_reads_upto_flip`, `holds_w_succ_false`,
     `holds_v2_rejects_forgery`, `ceA_hb`, `ceA_hexp`, `ceA_irr`; `holds_exists_from_plan` adds
     `sorryAx` (X-S1 is `sorry`'d).
2. **Debts of the `required` mutants, by hand:** each mutant applied to the draft, with no proof
   `sorry`'d (`~/scratch/adr28/debt/M14.lean`, `M25.lean`):
   - M14 gives `error: Type mismatch` at line 526, inside `chain_integral` (lines 519–530);
   - M25 gives "Tactic `cases` failed" at line 587, inside `integral_holds_reads` (from line 582).
3. **Mutants:** `python3 scripts/mutate_common.py ~/scratch/adr28/mutants.json --root ~/scratch/wt-adr28`:
   exit 0; 25 caught, 5 equivalent, 2 required, 0 unexplained; 486 s (§6 item 8; log
   `~/scratch/adr28/mutants-v2.out`).
4. **Failure sites:** see below; 18 rows.
5. **N-1's citations and N-2's behaviour:** printed by `~/scratch/adr28/Probe2.lean`
   (`[some (1, -1) ×4, some (1, 1), some (1, 1)]` for the six corpus `notElementary`; `(0, −2)`
   for N7, `(0, 2)` for N8; `thetaRs (exp(0·x)·u′/√u) = [1]`), then `#guard`ed in Appendix B.
6. **The review note's provenance:** `python3 -I ~/scratch/adr28/prov28b.py <transcript>`.
   Results are in the note.
7. **`diff -u` of the draft, v1 → v2** (`~/scratch/adr28/draft-v1-v2.diff`, verbatim):

```diff
--- Draft-v1.lean	2026-11-14 12:01:44.125397387 -0500
+++ Draft.lean	2026-11-14 12:05:21.194483553 -0500
@@ -120,10 +120,23 @@
     NoCancelAt (bernoulliEta α β n) p := by
   sorry
 
-/-- **B4. Theorem NL (Bernoulli).** With `β ≠ 0`, `b ≠ 0`, `b′ = −nαb − nβ`, (F3), and
-`1 − b·tⁿ` irreducible (the guard X4 gives this for G0X): a Laurent `f` has an elementary
-integral (any constants) iff `f = v′ + c₀·t′/t + w` with `v` Laurent, `c₀ ∈ C`, and `w ∈ K`
-having an elementary integral over `K`. -/
+/-- **B5. Closure** (v2, review M-1): `C`-linear combinations of elements of `K` with elementary
+integrals (any constants) have one. (Adjoin both logs/antiderivatives in one tower; H8's
+construction.) -/
+theorem hasElementaryIntegralAnyConstants_lincomb {C : Type u} [Field C] [Algebra C K]
+    (hconst : ∀ c : C, (algebraMap C K c)′ = 0) {a b : K} (c d : C)
+    (ha : HasElementaryIntegralAnyConstants K a) (hb : HasElementaryIntegralAnyConstants K b) :
+    HasElementaryIntegralAnyConstants K (algebraMap C K c * a + algebraMap C K d * b) := by
+  sorry
+
+/-- **B4. Theorem NL (Bernoulli).** With `β ≠ 0`, `b ≠ 0`, `b′ = −nαb − nβ`, (F3), `1 − b·tⁿ`
+irreducible (the guard X4 gives this for G0X), **and `α` integrable over `K`** (`hα`; v2, review
+M-1: the log of `S = 1 − btⁿ` is `S′/S = n·t′/t − nα`, and folding it into `c₀·t′/t` moves
+`−nα·c₁` into `w`; without `hα` B4 is false, by the review's counterexamples (a), the zero
+derivation, Appendix D §6, and (b), `K = C(x, eˣ)`): a Laurent `f` has an elementary integral
+(any constants) iff `f = v′ + c₀·t′/t + w` with `v` Laurent, `c₀ ∈ C`, and `w ∈ K` having an
+elementary integral over `K`. For G0X (`K = C(X)`) `hα` holds: every element of `C(X)` has an
+elementary integral. -/
 theorem bernoulli_reduced_iff {C : Type u} [Field C] [IsAlgClosed C] [Algebra C K]
     {α β b : K} {n : ℕ} (hn : 0 < n) (hβ : β ≠ 0) (hb0 : b ≠ 0)
     (hconst : ∀ c : C, (algebraMap C K c)′ = 0)
@@ -131,6 +144,7 @@
       y ∈ (algebraMap C (MonomialExt K (bernoulliEta α β n))).range)
     (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n)
     (hirr : Irreducible (1 - Polynomial.C b * X ^ n))
+    (hα : HasElementaryIntegralAnyConstants K α)
     {f : MonomialExt K (bernoulliEta α β n)} (hf : IsLaurent f) :
     HasElementaryIntegralAnyConstants (MonomialExt K (bernoulliEta α β n)) f ↔
       ∃ v : MonomialExt K (bernoulliEta α β n), IsLaurent v ∧ ∃ (c₀ : C) (w : K),
@@ -303,10 +317,15 @@
 inductive ChainOut where
   /-- `F = Dη v + c₀·(Dη t)/t + w`, checked by the chain itself (exact equality in `Lvl 1`). -/
   | integral (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
-  /-- Equation `E_deg` of eigenclass `cls` (`deg ≡ cls mod n`) has no solution. -/
+  /-- The equation `E_deg` (of the computed problem; `deg ≡ cls mod n`) has no solution. -/
   | notElementary (cls : ℕ) (deg : ℤ)
   | failed (msg : String)
 
+/-- **X7.** Why the chain stops early: `E_deg` has no solution, or an internal failure. -/
+inductive ChainErr where
+  | noSol (cls : ℕ) (deg : ℤ)
+  | failed (msg : String)
+
 /-- The `t`-order of the denominator `t^s` of a Laurent `F`. -/
 def tPow (F : Lvl 1) : ℕ := F.1.den.natDegree
 
@@ -315,61 +334,82 @@
   let s : ℤ := tPow F
   if m + s < 0 then 0 else F.1.num.coeff (m + s).toNat
 
+/-- The value at `m` of a finite assignment (`0` if absent; the first entry wins). -/
 def look (v : List (ℤ × Lvl 0)) (m : ℤ) : Lvl 0 := ((v.find? (·.1 = m)).map (·.2)).getD 0
 
 /-- The degrees `m ∈ [lo, hi]` with `m ≡ j (mod n)`, descending. -/
 def classDesc (lo hi : ℤ) (n j : ℕ) : List ℤ :=
   ((List.range (hi - lo + 1).toNat).map fun i => hi - (i : ℤ)).filter fun m => m % (n : ℤ) = j
 
-/-- **X7. The chain** (Theorem NL's decision; ADR §2.4). Equations, for every `m`:
-`E_m : F_m − [m = 0](c₀α + w) − [m = n]·c₀β = v_m′ + mα·v_m + (m − n)β·v_{m−n}`.
-* class `j ≠ 0`: `v_{m−n} := (F_m − v_m′ − mα v_m)/((m − n)β)` for `m` from `hi` down to `lo`;
-  then `v_k = 0` is required for `k ∈ [lo − n, lo)` (B4: no `v` below `F`'s support);
-* class `0`: for `m < 0` ascending, `v_m` from `rdeBase (mα) (F_m − (m − n)β v_{m−n})`;
-  for `m ≥ 2n` descending, `v_{m−n}` by division; `c₀ := (F_n − v_n′ − nα v_n)/β` must be in
-  `ℚ`; `v₀ := 0` and `w := F₀ + nβ·v_{−n} − c₀α`.
-* the answer `integral` is returned only if `F = Dη v + c₀·Dη t / t + w` holds exactly. -/
-def chain (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : ChainOut := Id.run do
-  let D0 := Tower.base.D
+/-- **X7, top-down step.** For `m` in `ms` (descending), solve `E_m` for `v_{m−n}` by division:
+`v_{m−n} := (F_m − v_m′ − mα·v_m)/((m − n)β)`, prepending to `acc`. -/
+def topDown (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : List ℤ → List (ℤ × Lvl 0) → List (ℤ × Lvl 0)
+  | [], acc => acc
+  | m :: ms, acc =>
+    let vm := look acc m
+    let rest := coeffAt F m - Tower.base.D vm - ((m : ℚ) : Lvl 0) * α * vm
+    topDown α β n F ms ((m - n, rest / ((((m - n : ℤ) : ℚ) : Lvl 0) * β)) :: acc)
+
+/-- **X7, one class `j ≠ 0`.** Top-down over `[lo, hi]`; then every computed `v_k` with
+`k < lo` must vanish (no `v` below `F`'s support). If one does not, `E_{k+n}` (the equation
+that produced it, `k + n ≡ j`) has no solution. -/
+def classNZ (α β : Lvl 0) (n : ℕ) (F : Lvl 1) (lo hi : ℤ) (j : ℕ) :
+    Except ChainErr (List (ℤ × Lvl 0)) :=
+  let vj := topDown α β n F (classDesc lo hi n j) []
+  match vj.find? (fun p => p.1 < lo ∧ p.2 ≠ 0) with
+  | some p => .error (.noSol j (p.1 + n))
+  | none => .ok (vj.filter (fun p => lo ≤ p.1))
+
+/-- **X7, all classes `j = 1, …, n − 1`.** -/
+def classesNZ (α β : Lvl 0) (n : ℕ) (F : Lvl 1) (lo hi : ℤ) :
+    List ℕ → Except ChainErr (List (ℤ × Lvl 0))
+  | [] => .ok []
+  | j :: js => do
+    let vj ← classNZ α β n F lo hi j
+    let rest ← classesNZ α β n F lo hi js
+    pure (vj ++ rest)
+
+/-- **X7, class 0 below degree 0.** For `m` in `ms` (ascending), `v_m` from v1's
+`rdeBase (mα) (F_m − (m − n)β·v_{m−n})` over `ℚ(x)`. -/
+def bottomUp (α β : Lvl 0) (n : ℕ) (F : Lvl 1) :
+    List ℤ → List (ℤ × Lvl 0) → Except ChainErr (List (ℤ × Lvl 0))
+  | [], acc => .ok acc
+  | m :: ms, acc =>
+    let rhs := coeffAt F m - (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n)
+    match rdeBase (((m : ℚ) : Lvl 0) * α) rhs with
+    | .sol y => bottomUp α β n F ms ((m, y) :: acc)
+    | .no => .error (.noSol 0 m)
+    | _ => .error (.failed "rdeBase: undecided or err")
+
+/-- **X7, the certificate** `(v, c₀, w)` before the check (ADR §2.4). Class `j ≠ 0`:
+`classesNZ`. Class 0: `bottomUp` for `m < 0`, `topDown` for `m ≥ 2n`, then
+`c₀ := (F_n − v_n′ − nα v_n)/β ∈ ℚ` (else `E_n` has no solution), `v₀ := 0`,
+`w := F₀ + nβ·v_{−n} − c₀α`. -/
+def chainCore (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : Except ChainErr (Lvl 1 × ℚ × Lvl 0) := do
+  if β = 0 ∨ n = 0 then throw (.failed "β = 0 or n = 0")
   let N : ℤ := n
   let lo : ℤ := -(tPow F : ℤ)
   let hi : ℤ := (F.1.num.natDegree : ℤ) - tPow F
-  if β = 0 ∨ n = 0 then return .failed "β = 0 or n = 0"
-  let mut v : List (ℤ × Lvl 0) := []
-  -- classes j ≠ 0: top-down by division
-  for j in (List.range n).drop 1 do
-    let mut vj : List (ℤ × Lvl 0) := []
-    for m in classDesc lo hi n j do
-      let vm := look vj m
-      let rest := coeffAt F m - D0 vm - ((m : ℚ) : Lvl 0) * α * vm
-      vj := (m - N, rest / (((m - N : ℤ) : ℚ) * β : Lvl 0)) :: vj
-    if vj.any (fun p => p.1 < lo ∧ p.2 ≠ 0) then
-      return .notElementary j lo
-    v := v ++ vj.filter (fun p => lo ≤ p.1)
-  -- class 0, negative degrees: bottom-up by RDEs over ℚ(x)
-  let mut v0 : List (ℤ × Lvl 0) := []
-  for m in (classDesc lo (-1) n 0).reverse do
-    let rhs := coeffAt F m - (((m - N : ℤ) : ℚ) : Lvl 0) * β * look v0 (m - N)
-    match rdeBase (((m : ℚ) : Lvl 0) * α) rhs with
-    | .sol y => v0 := (m, y) :: v0
-    | .no => return .notElementary 0 m
-    | _ => return .failed "rdeBase: undecided or err"
-  -- class 0, degrees ≥ 2n: top-down by division
-  for m in classDesc (2 * N) hi n 0 do
-    let vm := look v0 m
-    let rest := coeffAt F m - D0 vm - ((m : ℚ) : Lvl 0) * α * vm
-    v0 := (m - N, rest / ((((m - N : ℤ) : ℚ) : Lvl 0) * β)) :: v0
-  let vn := look v0 N
-  let c := (coeffAt F N - D0 vn - (N : Lvl 0) * α * vn) / β
-  let some c₀ := Risch.Build.ratOf c | return .notElementary 0 N
-  let w := coeffAt F 0 + (N : Lvl 0) * β * look v0 (-N) - (c₀ : Lvl 0) * α
-  v := v ++ v0
-  let vT : Lvl 1 := v.foldl (fun acc p => acc + Lvl.up p.2 * (Lvl.t 0 : Lvl 1) ^ p.1) 0
-  let D := Dη α β n
-  let tt : Lvl 1 := Lvl.t 0
-  if D vT + (c₀ : Lvl 1) * (D tt / tt) + Lvl.up w = F then
-    return .integral vT c₀ w
-  else return .failed "identity check"
+  let v₁ ← classesNZ α β n F lo hi ((List.range n).drop 1)
+  let vneg ← bottomUp α β n F (classDesc lo (-1) n 0).reverse []
+  let v₀ := topDown α β n F (classDesc (2 * N) hi n 0) vneg
+  let vn := look v₀ N
+  let c := (coeffAt F N - Tower.base.D vn - (N : Lvl 0) * α * vn) / β
+  let some c₀ := Risch.Build.ratOf c | throw (.noSol 0 N)
+  let w := coeffAt F 0 + (N : Lvl 0) * β * look v₀ (-N) - (c₀ : Lvl 0) * α
+  let vT : Lvl 1 := (v₁ ++ v₀).foldl (fun acc p => acc + Lvl.up p.2 * (Lvl.t 0 : Lvl 1) ^ p.1) 0
+  pure (vT, c₀, w)
+
+/-- **X7. The chain**: `chainCore`, then the exact identity check
+`F = Dη v + c₀·Dη t / t + w` in `Lvl 1`; `integral` only if it holds. -/
+def chain (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : ChainOut :=
+  match chainCore α β n F with
+  | .ok (v, c₀, w) =>
+    if Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F then
+      .integral v c₀ w
+    else .failed "identity check"
+  | .error (.noSol j m) => .notElementary j m
+  | .error (.failed msg) => .failed msg
 
 /-- **X8. The run**: the front end, then the chain on the computed problem (rule 9c). -/
 inductive G0XResult (e : Expr) where
@@ -402,8 +442,12 @@
 /-- **X9. The meaning of an answer** in `S` at `X`.
 * `integral`: an elementary integral in `L` (constants contained, as v1's `integral`), **and**
   the certificate's identity in `L` through a realization `ρ` of the model `ℚ(x)(t)` that sends
-  `x ↦ X`, respects `Dη`, and sends `t` to an inverse `n`-th root of the radicand's value
-  (ADR 0010 F3's style: the identity is stated, not only existence).
+  `x ↦ X`, respects `Dη`, sends `t` to an inverse `n`-th root of the radicand's value, **and
+  reads the problem as `e` (`e = ρ F`, the source equation; v2, review H-1)**. Without the
+  source equation the root condition pins `ρ(t)` only up to an `n`-th root of unity, and for
+  `n = 2` the meaning held for the certificate read on the other branch (the review's F1). With
+  it the meaning reads the certificate exactly (X-S9) and in every realization (X-S10), the
+  `∃ R ∧ ∀ R` pattern of ADRs 0014/0017.
 * `notElementary`: no elementary integral over `L`, even with new constants.
 * `refused`: nothing. -/
 def G0XResult.Holds {e : Expr} (S : ExpLog L) (X : L) : G0XResult e → Prop
@@ -412,6 +456,7 @@
       ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧
         (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
         (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
+        e.eval S X = ρ P.F ∧
         e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w)
   | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
   | .refused _ => True
@@ -441,22 +486,46 @@
       e.eval S X = ρ P.F := by
   sorry
 
-/-- **X-S2. Provenance** (rule 9c): the answer is the chain's on the computed problem. -/
+/-- **X-S2. Provenance** (rule 9c): the answer is the chain's on the computed problem.
+**Proved** (draft v2). -/
 theorem runG0X_integral_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P} {v : Lvl 1}
     {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w) :
     chain (alphaOf P) (betaOf P) P.n P.F = .integral v c₀ w := by
-  sorry
+  unfold runG0X at hr
+  split at hr
+  · cases hr
+  · split at hr
+    · rename_i hc
+      cases hr
+      exact hc
+    · cases hr
+    · cases hr
 
 theorem runG0X_notElementary_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P}
     {j : ℕ} {m : ℤ} (hr : runG0X e = .notElementary P h j m) :
     chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m := by
-  sorry
+  unfold runG0X at hr
+  split at hr
+  · cases hr
+  · split at hr
+    · cases hr
+    · rename_i hc
+      cases hr
+      exact hc
+    · cases hr
 
-/-- **X-S3. The chain's `integral` is its identity** (exact equality in `Lvl 1`). -/
+/-- **X-S3. The chain's `integral` is its identity** (exact equality in `Lvl 1`). **Proved**
+(draft v2; review L-1's calibration). -/
 theorem chain_integral {α β : Lvl 0} {n : ℕ} {F v : Lvl 1} {c₀ : ℚ} {w : Lvl 0}
     (h : chain α β n F = .integral v c₀ w) :
     Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F := by
-  sorry
+  unfold chain at h
+  split at h
+  · split_ifs at h with hid
+    cases h
+    exact hid
+  · cases h
+  · cases h
 
 /-- **X-S4. The chain's `notElementary` is exact** on every problem the front end computes:
 no Laurent `v ∈ ℚ(x)(t)`, `c₀ ∈ ℚ`, `w ∈ ℚ(x)` give `F = Dη v + c₀·Dη t / t + w`. (Uses
@@ -499,6 +568,37 @@
     ∀ msg, runG0X e ≠ .refused msg := by
   sorry
 
+/-- `ρ` of the certificate's identity, for any `ρ` respecting `Dη` (helper; proved). -/
+theorem rho_ident (P : G0XProblem) (ρ : Lvl 1 →+* L)
+    (hD : ∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
+    (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) =
+      ρ (Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
+        (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w) := by
+  simp only [map_add, map_mul, map_div₀, map_ratCast, ← hD, Differential.logDeriv]
+
+/-- **X-S9. The `integral` meaning reads the certificate** (v2, review H-1; the review's R1).
+For every `n`: if X9 holds, the certificate's identity is exactly `F` in `ℚ(x)(t)`. So the branch
+forgery of R-exp-1244 (`−2x·√u`, whose identity is not `F`) fails X9 (Appendix D, F1′).
+**Proved.** -/
+theorem integral_holds_reads {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
+    (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
+    (H : (G0XResult.integral P h v c₀ w).Holds S X) :
+    Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
+      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F := by
+  obtain ⟨-, ρ, -, hD, -, hF, hid⟩ := H
+  rw [rho_ident P ρ hD] at hid
+  exact ρ.injective (hid.symm.trans hF)
+
+/-- **X-S10. The `∀ ρ` form** (the review's R3): if X9 holds, the identity holds in **every**
+realization that respects `Dη` and reads `e` as `F`. **Proved.** -/
+theorem integral_holds_forall {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
+    (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
+    (H : (G0XResult.integral P h v c₀ w).Holds S X)
+    (ρ' : Lvl 1 →+* L) (hD' : ∀ g, ρ' (Dη (alphaOf P) (betaOf P) P.n g) = (ρ' g)′)
+    (hF' : e.eval S X = ρ' P.F) :
+    e.eval S X = (ρ' v)′ + (c₀ : L) * Differential.logDeriv (ρ' (Lvl.t 0)) + ρ' (Lvl.up w) := by
+  rw [rho_ident P ρ' hD', integral_holds_reads S X P h v c₀ w H, hF']
+
 end Statements
 
 end G0X
```

### Draft v1 (2026-11-14)

All Lean runs: `lake env lean` in `~/scratch/wt-adr28` (`main` at `cf9fd6f` merged; `.lake/packages`
symlinked from the shared checkout; `.lake/build` copied read-only from `~/scratch/wt-adr24`,
whose `Risch/` tree, lakefile, manifest and toolchain equal `main`'s. `lake build` replayed
3,079 jobs in 2.0 s with no rebuild). No gate lock: short single-process runs, none of them a
load-sensitive script under rule 12. No `Risch/` change.

1. **The draft compiles:** `lake env lean ~/scratch/adr28/Draft.lean`. No errors; only "declaration
   uses `sorry`" warnings, one per statement.
2. **The corpus through the draft's Lean run.**
   - Commands:
     - `python3 -I ~/scratch/adr28/scripts/expr2lean.py ~/scratch/wt-adr28 R-exp-1226 … R-exp-1295 > Corpus.lean`
       (16 definitions; each round-trips: the source text without spaces and parentheses equals
       the parsed term's flat print);
     - then `lake env lean EvalCorpus.lean`: Draft plus Corpus plus 16 `#eval`s, 5.21 s, 3.39 GB
       RSS.
   - Output:
     ```
     ("R-exp-1226", "integral")      ("R-exp-1250", "integral")
     ("R-exp-1243", "integral")      ("R-exp-1251", "notElementary")
     ("R-exp-1244", "integral")      ("R-exp-1253", "integral")
     ("R-exp-1245", "integral")      ("R-exp-1254", "integral")
     ("R-exp-1246", "notElementary") ("R-exp-1255", "notElementary")
     ("R-exp-1247", "notElementary") ("R-exp-1257", "integral")
     ("R-exp-1248", "notElementary") ("R-exp-1258", "integral")
                                     ("R-exp-1266", "notElementary")
                                     ("R-exp-1295", "integral")
     ```
3. **The tests:** `lake env lean RunTests.lean` (Draft, then `CorpusBody.lean`, then
   `TestsBody.lean`). 75 `#guard`s, no errors.
   - **Found while writing them:** `e^{2x} + x` and `e^{3x} + x` are in the class (§2's
     correction). Their guards were first written expecting a refusal and failed; they now
     expect the run's answers (`notElementary` for `1/√·`, `integral` for `D√(e^{3x} + x)`).
4. **Mutants:** `python3 scripts/mutate_common.py ~/scratch/adr28/mutants.json --root ~/scratch/wt-adr28`
   (`main`'s harness). The table is §6 item 8; the run log is `~/scratch/adr28/mutants.out`.
5. **Failure sites:** `python3 scripts/check_failure_sites.py notes/decisions/0028-nonlinear-monomials.md --section "Failure-site table" --draft ~/scratch/adr28/Draft.lean --root ~/scratch/wt-adr28`.
   Output: 17 rows `ok`, "failure-site check passed (17 rows …)", exit 0.
6. **Names (hard rule 1):** `lake env lean ~/scratch/adr28/Checks.lean` `#check`s:
   - Mathlib: `X_pow_sub_C_irreducible_of_prime`, `X_pow_sub_C_irreducible_iff_of_prime`;
     `X_pow_sub_C_irreducible_iff_forall_prime_of_odd` is in `Mathlib/FieldTheory/KummerExtension.lean`
     (grep), and no lemma covers even composite `n` (hence the guard's `n = 2 ∨ n odd`);
   - repo: `Risch.Exp.rdeBase_spec`, `rdeBase_no`, `rdeBase_sol`,
     `Risch.ChangeGen.not_changeGen_tower`, `Risch.Frac.toRF_derivFun`,
     `Risch.Poly.squarefreeFactor_spec`, `Risch.valuation_le_one_of_deriv_le`,
     `Risch.eq_zero_of_valuation_sum_le_one`, `Risch.hasElementaryIntegral_of_liouville`.
7. **The spike's Lean** (`spike/mixed-core/lean/AlgExp.lean`, `Instance.lean`): unchanged since the
   spike report; the axioms there are `[propext, Classical.choice, Quot.sound]`.
8. **The reservation:**
   - `~/scratch/adr28/reserve_on_main.sh` under `flock ~/scratch/ci-local/lock timeout 900`:
     "docs_only: docs-only", pushed `08b15e3`, exit 0;
   - an earlier queued attempt (merging the branch) was stopped before it ran, since the branch
     reservation would have conflicted with 0027's row; it left nothing behind.

## Appendix D: statement-level controls v3 (`~/scratch/adr28/Ctrl.lean`, verbatim; compiled after A and B)

```lean

/-! # ADR 0028 draft v3: statement-level controls (Appendix D)

Sections 1–4 and the repair controls are the independent review's `d/Ctrl.tail`
(`~/scratch/review-adr28/`, 2026-11-14), adopted with these changes only: v1's meaning is kept
as the local copy `HoldsV1` (the draft's X9 now has the source equation), the controls F1–F3 are
stated on `HoldsV1` (what v1's meaning was), R1/R3 are the draft's X-S9/X-S10 (proved there),
and §§5–6 are new (v2's meaning rejects the forgery; review M-1's counterexample (a)).

Compiled after the draft (Appendix A), `CorpusBody` and `TestsBody` (Appendix B).
`sg` is the `ℚ(x)`-automorphism `t ↦ −t` of `ℚ(x)(t)` (`Lvl 1`), built from Mathlib's
`RatFunc.liftAlgHom` through `Frac.toRFEquiv` (the repo's `Risch.G0.substRF`). -/

namespace Risch.NLM.ReviewCtrl

open Risch Risch.Build Risch.NLM Risch.NLM.Corpus
open scoped Differential

local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-! ## 1. Computed witnesses (R-exp-1244, `n = 2`) -/

def cert (e : Expr) : Option (Lvl 1 × ℚ × Lvl 0) :=
  match runG0X e with
  | .integral _ _ v c₀ w => some (v, c₀, w)
  | _ => none

def probOf (e : Expr) : G0XProblem :=
  match toG0X e with
  | some P => P
  | none => ⟨0, .x, 0, 0, 0, 0⟩

abbrev x0 : Lvl 0 := Lvl.x 0
abbrev tt : Lvl 1 := Lvl.t 0

/-- The certificate's identity, exactly as the chain checks it. -/
def ident (P : G0XProblem) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) : Lvl 1 :=
  Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) * (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) /
    Lvl.t 0) + Lvl.up w

/-- `t ↦ −t`, computably (the same construction as `substTheta`), for `#guard`s only. -/
def flipC (c : Lvl 1) : Lvl 1 :=
  CompPoly.CPolynomial.eval₂ Lvl.up (-tt) c.1.num / CompPoly.CPolynomial.eval₂ Lvl.up (-tt) c.1.den

def P1244 : G0XProblem := probOf R_exp_1244
/-- The run's certificate for R-exp-1244: `v = 2x·t⁻¹ = 2x·√(x + eˣ)` (Rubi: `2x√(eˣ + x)`). -/
def v1244 : Lvl 1 := Lvl.up (2 * x0) * tt ^ (-1 : ℤ)
/-- The branch forgery: `v` read on the other square root, `−2x·t⁻¹`. -/
def v1244f : Lvl 1 := -(Lvl.up (2 * x0) * tt ^ (-1 : ℤ))

#guard (toG0X R_exp_1244).isSome
#guard P1244.n == 2
#guard cert R_exp_1244 == some (v1244, 0, 0)          -- the run's certificate
#guard ident P1244 v1244 0 0 == P1244.F                -- its identity (X-S3)
#guard ident P1244 v1244f 0 0 != P1244.F               -- the run's own check rejects the forgery
#guard flipC P1244.F != P1244.F                        -- F is not even in t
#guard ident P1244 v1244f 0 0 == flipC P1244.F         -- the forgery is exact for the flipped F
#guard flipC (flipC P1244.F) == P1244.F
-- perturbation forgeries (rejected by the meaning, §4 below): not F, not flip F
#guard ident P1244 v1244 0 1 != P1244.F
#guard ident P1244 v1244 0 1 != flipC P1244.F
#guard ident P1244 v1244 1 0 != P1244.F
#guard ident P1244 v1244 1 0 != flipC P1244.F
#guard ident P1244 (v1244 + tt ^ (-1 : ℤ)) 0 0 != P1244.F
#guard ident P1244 (v1244 + tt ^ (-1 : ℤ)) 0 0 != flipC P1244.F

/-! ## 2. The automorphism `sg : t ↦ −t` of `Lvl 1` -/

theorem negX_nonconst : ¬∃ c, (-RatFunc.X : RatFunc (Lvl 0)) = RatFunc.C c := by
  rintro ⟨c, h⟩
  have hX : (RatFunc.X : RatFunc (Lvl 0)) = algebraMap (Lvl 0) (RatFunc (Lvl 0)) (-c) := by
    rw [RatFunc.algebraMap_eq_C, map_neg, ← h, neg_neg]
  have halg : IsAlgebraic (Lvl 0) (RatFunc.X : RatFunc (Lvl 0)) := by
    rw [hX]; exact isAlgebraic_algebraMap (-c)
  exact RatFunc.transcendental_X halg

noncomputable def sigmaRF : RatFunc (Lvl 0) →ₐ[Lvl 0] RatFunc (Lvl 0) :=
  Risch.G0.substRF (-RatFunc.X) negX_nonconst

noncomputable def sg : Lvl 1 →+* Lvl 1 :=
  (Frac.toRFEquiv (K := Lvl 0)).symm.toRingHom.comp
    (sigmaRF.toRingHom.comp (Frac.toRFEquiv (K := Lvl 0)).toRingHom)

theorem sg_apply (g : Lvl 1) :
    sg g = (Frac.toRFEquiv (K := Lvl 0)).symm (sigmaRF (Frac.toRFEquiv (K := Lvl 0) g)) := rfl

theorem sg_up (c : Lvl 0) : sg (Lvl.up c) = Lvl.up c := by
  rw [sg_apply]
  apply (Frac.toRFEquiv (K := Lvl 0)).injective
  rw [RingEquiv.apply_symm_apply]
  change sigmaRF (Frac.toRF (Frac.C c : Frac (Lvl 0))) = Frac.toRF (Frac.C c : Frac (Lvl 0))
  rw [Frac.toRF_C, ← RatFunc.algebraMap_eq_C, AlgHom.commutes]

theorem sg_t : sg tt = -tt := by
  rw [sg_apply]
  apply (Frac.toRFEquiv (K := Lvl 0)).injective
  rw [RingEquiv.apply_symm_apply]
  change sigmaRF (Frac.toRF (Frac.X : Frac (Lvl 0))) = Frac.toRF (-Frac.X : Frac (Lvl 0))
  rw [Frac.toRF_X, Frac.toRF_neg, Frac.toRF_X]
  exact Risch.G0.substRF_X _ _

theorem sg_x : sg (Lvl.x 1) = Lvl.x 1 := sg_up (Lvl.x 0)

theorem sg_sg (g : Lvl 1) : sg (sg g) = g := by
  have h := ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 1) (sg.comp sg) (RingHom.id _)
    (fun c => by rw [eq_ratCast (algebraMap ℚ (Lvl 1)) c, map_ratCast, map_ratCast])
    (by
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Lvl.gens_last]
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [sg_t, map_neg, sg_t, neg_neg]
      · rw [Lvl.gens_castSucc]
        simp only [RingHom.comp_apply, RingHom.id_apply, sg_up])
  exact congrArg (fun f : Lvl 1 →+* Lvl 1 => f g) h

/-- `toRF` on level 1, typed as a ring hom out of `Lvl 1` (as `LvlK.transcendental_t` does). -/
noncomputable def toRF1 : Lvl 1 →+* RatFunc (Lvl 0) := Frac.toRFHom (K := Lvl 0)

theorem toRF1_injective : Function.Injective toRF1 := Frac.toRFHom_injective

/-- `Dη` on `t` (the model derivation's defining value). -/
theorem Deta_t (α β : Lvl 0) (n : ℕ) :
    Dη α β n tt = Lvl.up α * tt + Lvl.up β * tt ^ (n + 1) := by
  apply toRF1_injective
  rw [map_add, map_mul, map_mul, map_pow]
  have hup : ∀ c : Lvl 0, toRF1 (Lvl.up c) = RatFunc.C c := fun c => Frac.toRF_C c
  have ht : toRF1 tt = RatFunc.X := Frac.toRF_X
  rw [hup, hup, ht]
  change Frac.toRF (Frac.derivation (etaP α β n) Frac.X) = _
  rw [Frac.toRF_derivation, Frac.toRF_X, Frac.monomialDeriv_X']
  simp only [Frac.tpRF, etaP, CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.X_toPoly,
    map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

theorem Deta_up (α β : Lvl 0) (n : ℕ) (c : Lvl 0) :
    Dη α β n (Lvl.up c) = Lvl.up (Tower.base.D c) := Frac.derivation_C _ c

/-! ## 3. v1's meaning (local copy) is invariant under the branch flip (`n = 2`) -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **v1's X9** (local copy, for the controls): no source equation. -/
def HoldsV1 {e : Expr} (S : ExpLog L) (X : L) : G0XResult e → Prop
  | .integral P _ v c₀ w =>
      HasElementaryIntegral L (e.eval S X) ∧
      ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧
        (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
        (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w)
  | r => r.Holds S X

/-- If `ρ` respects `Dη` (`n = 2`), so does `ρ ∘ sg`. -/
theorem compat_flip (α β : Lvl 0) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη α β 2 g) = (ρ g)′) : ∀ g, ρ (sg (Dη α β 2 g)) = (ρ (sg g))′ := by
  have hq : ∀ q : ℚ, Dη α β 2 (algebraMap ℚ (Lvl 1) q) = 0 := fun q => by
    rw [eq_ratCast (algebraMap ℚ (Lvl 1)) q]; exact derivation_ratCast _ q
  have key := deriv_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 1) (ρ.comp sg)
    (fun g => ρ (sg (Dη α β 2 g))) (fun g => (ρ (sg g))′)
    (fun a b => by simp only [map_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, RingHom.comp_apply])
    (fun a b => by simp only [map_add])
    (fun a b => by
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, RingHom.comp_apply])
    (fun q => by simp only [hq, map_zero])
    (fun q => by
      rw [eq_ratCast (algebraMap ℚ (Lvl 1)) q, map_ratCast, ← hD, ← eq_ratCast (algebraMap ℚ (Lvl 1)) q,
        hq, map_zero])
    (by
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Lvl.gens_last]
        show ρ (sg (Dη α β 2 tt)) = (ρ (sg tt))′
        rw [sg_t, map_neg, Derivation.map_neg, ← hD, Deta_t]
        simp only [map_add, map_mul, map_pow, map_neg, sg_up, sg_t]
        ring
      · rw [Lvl.gens_castSucc]
        show ρ (sg (Dη α β 2 (Lvl.up _))) = (ρ (sg (Lvl.up _)))′
        rw [Deta_up, sg_up, sg_up, ← hD, Deta_up])
  intro g
  exact congrFun key g

/-- **Control F1 (the finding).** For `n = 2`, the `integral` meaning is invariant under the
branch flip: whenever it holds for `(v, c₀, w)`, it holds for `(sg v, c₀, w)`. -/
theorem holds_flip {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P)
    (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) (hn : P.n = 2)
    (H : HoldsV1 S X (G0XResult.integral P h v c₀ w)) :
    HoldsV1 S X (G0XResult.integral P h (sg v) c₀ w) := by
  obtain ⟨hint, ρ, hx, hD, hroot, hid⟩ := H
  refine ⟨hint, ρ.comp sg, ?_, ?_, ?_, ?_⟩
  · rw [RingHom.comp_apply, sg_x, hx]
  · rw [hn] at hD ⊢
    exact compat_flip _ _ ρ hD
  · rw [RingHom.comp_apply, show Lvl.t 0 = tt from rfl, sg_t, map_neg, hn]
    rw [hn] at hroot
    rw [inv_neg, neg_sq]; exact hroot
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, sg_sg, sg_up,
      show Lvl.t 0 = tt from rfl, sg_t, map_neg]
    rw [hid]
    congr 2
    simp only [Differential.logDeriv, Derivation.map_neg, neg_div_neg_eq]

/-- The concrete forgery is `sg` of the run's certificate. -/
theorem sg_v1244 : sg v1244 = v1244f := by
  simp only [v1244, v1244f, map_mul, zpow_neg_one, map_inv₀, sg_up, sg_t, inv_neg, mul_neg]

/-- **Control F1, concrete.** Whenever the meaning holds for the run's certificate of R-exp-1244,
it holds for the branch forgery `−2x·√u`, which the run's own identity check rejects
(`#guard ident P1244 v1244f 0 0 != P1244.F`). -/
theorem holds_forgery_1244 (S : ExpLog L) (X : L) (h : toG0X R_exp_1244 = some P1244)
    (hn : P1244.n = 2) (H : HoldsV1 S X (G0XResult.integral P1244 h v1244 0 0)) :
    HoldsV1 S X (G0XResult.integral P1244 h v1244f 0 0) := by
  rw [← sg_v1244]; exact holds_flip S X P1244 h v1244 0 0 hn H

/-! ## 4. What the meaning does read: the identity up to `sg` (`n = 2`) -/

theorem rho_eval_ident (P : G0XProblem) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) =
      ρ (ident P v c₀ w) := by
  simp only [ident, map_add, map_mul, map_div₀, map_ratCast, ← hD, Differential.logDeriv]

/-- **Control F2.** Given a reference realization `ρ₀` with `e = ρ₀ F` (X-S1 provides one), the
`integral` meaning for `n = 2` holds only if the certificate's identity is `F` or `sg F`. -/
theorem holds_reads_upto_flip {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
    (h : toG0X e = some P) (hn : P.n = 2)
    (ρ₀ : Lvl 1 →+* L) (h0x : ρ₀ (Lvl.x 1) = X)
    (h0root : (ρ₀ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X) (h0F : e.eval S X = ρ₀ P.F)
    (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) (H : HoldsV1 S X (G0XResult.integral P h v c₀ w)) :
    ident P v c₀ w = P.F ∨ sg (ident P v c₀ w) = P.F := by
  obtain ⟨-, ρ, hx, hD, hroot, hid⟩ := H
  rw [rho_eval_ident P ρ hD, h0F] at hid
  rw [hn] at hroot h0root
  have hsq : (ρ (Lvl.t 0))⁻¹ ^ 2 = (ρ₀ (Lvl.t 0))⁻¹ ^ 2 := hroot.trans h0root.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · left
    have hρ : ρ = ρ₀ := ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 1) ρ ρ₀
      (fun c => by rw [eq_ratCast (algebraMap ℚ (Lvl 1)) c, map_ratCast, map_ratCast])
      (by
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Lvl.gens_last]; exact inv_inj.mp h1
        · rw [Lvl.gens_castSucc]
          have : Lvl.gens 0 j = Lvl.x 0 := rfl
          rw [this]; exact hx.trans h0x.symm)
    subst hρ
    exact ρ.injective hid.symm
  · right
    have hρ : ρ = ρ₀.comp sg := ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 1) ρ (ρ₀.comp sg)
      (fun c => by rw [eq_ratCast (algebraMap ℚ (Lvl 1)) c, map_ratCast, map_ratCast])
      (by
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Lvl.gens_last, RingHom.comp_apply, show Lvl.t 0 = tt from rfl, sg_t, map_neg]
          rw [← inv_neg] at h1; exact inv_inj.mp h1
        · rw [Lvl.gens_castSucc]
          have : Lvl.gens 0 j = Lvl.x 0 := rfl
          rw [this, RingHom.comp_apply, sg_up]; exact hx.trans h0x.symm)
    subst hρ
    apply ρ₀.injective
    rw [hid]; rfl

/-- **Control F3 (σ-even perturbation rejected).** With the run's identity (X-S3) and `ρ₀`
(X-S1), the forgery `w ↦ w + 1` fails the meaning. -/
theorem holds_w_succ_false {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
    (h : toG0X e = some P) (hn : P.n = 2)
    (ρ₀ : Lvl 1 →+* L) (h0x : ρ₀ (Lvl.x 1) = X)
    (h0root : (ρ₀ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X) (h0F : e.eval S X = ρ₀ P.F)
    (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) (hrun : ident P v c₀ w = P.F) :
    ¬ HoldsV1 S X (G0XResult.integral P h v c₀ (w + 1)) := by
  intro H
  have hw : ident P v c₀ (w + 1) = P.F + 1 := by
    rw [← hrun]; simp only [ident, map_add, map_one]; ring
  rcases holds_reads_upto_flip S X P h hn ρ₀ h0x h0root h0F v c₀ (w + 1) H with h1 | h1
  · rw [hw] at h1; exact one_ne_zero (left_eq_add.mp h1.symm)
  · rw [hw, map_add, map_one] at h1
    have h2 := congrArg sg h1
    rw [map_add, sg_sg, map_one] at h2
    have h3 : (2 : Lvl 1) = 0 := by linear_combination h2 + h1
    exact two_ne_zero h3

/-! ## 5. v2's meaning (the draft's X9, with the source equation) -/

/-- **Control F1′ (the forgery fails v2's meaning).** The branch forgery of R-exp-1244 does not
satisfy X9 v2: by X-S9 its identity would be `F`, which the `#guard` above refutes
(`ident P1244 v1244f 0 0 != P1244.F`). -/
theorem holds_v2_rejects_forgery (S : ExpLog L) (X : L) (h : toG0X R_exp_1244 = some P1244)
    (hne : ident P1244 v1244f 0 0 ≠ P1244.F) :
    ¬ (G0XResult.integral P1244 h v1244f 0 0).Holds S X :=
  fun H => hne (integral_holds_reads S X P1244 h v1244f 0 0 H)

/-- **Control R2 (v2's meaning is as provable as v1's).** Its `∃ ρ` part follows from X-S1
(`toG0X_sound`, sorry'd) and X-S3 (`chain_integral`, proved in v2). -/
theorem holds_exists_from_plan {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined S X) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ)
    (w : Lvl 0) (hr : runG0X e = .integral P h v c₀ w) :
    ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧
        (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
        (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
        e.eval S X = ρ P.F ∧
        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) := by
  obtain ⟨ρ, -, hx, hD, hroot, -, hF⟩ := toG0X_sound (C := C) e P h hconst S X hX hdef
  have hc := chain_integral (runG0X_integral_eq hr)
  refine ⟨ρ, hx, hD, hroot, hF, ?_⟩
  rw [rho_eval_ident P ρ hD, hF]
  exact congrArg ρ hc.symm

end Meaning

/-! ## 6. Review M-1, counterexample (a): B4 needs `hα` (the zero derivation)

`K = C` algebraically closed (e.g. `ℚ̄`), with the zero derivation, `n = 1`, `α = 1`, `β = −1`,
`b = 1`: `t′ = t − t²`. (v3, re-review N-1′: v2 said `K = ℚ`, which cannot satisfy B4's
`IsAlgClosed C` and `hC`.) Every hypothesis of v1's B4 holds: `hb`, (F3), `β ≠ 0`, `b ≠ 0`,
`1 − t` irreducible, and no new constants (the review's argument). And `1 = (log(t/(1 − t)))′` is
integrable over `K(t)`. **The identities are rational, so they are checked over `ℚ ⊂ C`:**
`ceA_hb`, `ceA_hexp`, `ceA_irr` and the `#guard`s below, in the executable model `Frac ℚ`, are
stand-ins that hold verbatim over `C`. But B4 v1's right side forces `w = 1`, and `1` has no
elementary integral over `(C, 0)` (every element of an elementary extension of a field with the
zero derivation is a constant; argued, not machine-checked). v2's B4 assumes
`hα : HasElementaryIntegralAnyConstants K α`, which fails here (`α = 1`): the counterexample is
excluded by the new hypothesis. -/

section CounterA

open scoped Risch

theorem ceA_hb : (1 : ℚ)′ = -((1 : ℕ) : ℚ) * 1 * 1 - ((1 : ℕ) : ℚ) * (-1) := by
  rw [rat_deriv_eq_zero]; norm_num

theorem ceA_hexp : HExp (1 : ℚ) 1 := by
  intro N hN f hf
  rw [rat_deriv_eq_zero] at hf
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℚ) * (-((1 : ℕ) : ℚ) * 1) * f = 0 := hf.symm
  simpa [hN'] using this

theorem ceA_irr : Irreducible (1 - Polynomial.C (1 : ℚ) * Polynomial.X ^ 1) := by
  apply Polynomial.irreducible_of_degree_eq_one
  compute_degree!

/-- The zero derivation on `ℚ`, locally, for the executable model `Frac ℚ` with `t′ = t − t²`. -/
local instance : Differential ℚ := ⟨0⟩
def ceA_D : Derivation ℤ (Frac ℚ) (Frac ℚ) :=
  Frac.derivation (CompPoly.CPolynomial.X - CompPoly.CPolynomial.X ^ 2 : Poly ℚ)
def ceA_t : Frac ℚ := Frac.X
def ceA_s : Frac ℚ := ceA_t / (1 - ceA_t)
#guard ceA_D ceA_t == ceA_t - ceA_t ^ 2                   -- t′ = αt + βt² with α = 1, β = −1
#guard ceA_D ceA_s / ceA_s == 1                           -- (log(t/(1 − t)))′ = 1: LHS integrable
#guard ceA_D (1 - ceA_t) / (1 - ceA_t) == -ceA_t          -- S′/S = −t (special)

end CounterA

/-! ## Axioms of the controls (the draft's sorry'd statements appear only in R2 and F1′'s use of X-S9 is proved) -/
#print axioms holds_flip
#print axioms holds_forgery_1244
#print axioms holds_reads_upto_flip
#print axioms holds_w_succ_false
#print axioms holds_v2_rejects_forgery
#print axioms holds_exists_from_plan
#print axioms ceA_hb
#print axioms ceA_hexp
#print axioms ceA_irr

end Risch.NLM.ReviewCtrl
```

## Mutation spec re-targeted at the library (2026-11-20)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: `0028-mutants.json` now
names the merged code instead of the scratch draft (`~/scratch/adr28/Draft.lean`), whose `import
Risch` redeclared it.

- **Draft:** 6 modules of `Risch/NLM/`, in dependency order: `Defs`, `Basic`, `Special`, `Reduced`,
  `Side`, `Realize`.
  - All 32 mutant patterns are in `Defs`.
  - The helpers and both `required` statements (`chain_integral`, `integral_holds_reads`) are in
    `Basic`.
  - `Special` to `Realize` are listed because the tests import `Realize`, which is downstream of
    `Defs` (rule 10's chain check).
- **Tests:** `Test/NLMChecks.lean`: Appendix B (`CorpusBody`, `TestsBody`) and Appendix D (`Ctrl`)
  against the library, 108 `#guard`s. Its `import Risch` is narrowed to `import Risch.NLM.Basic` and
  `import Risch.NLM.Realize`. Both are draft files, so the harness drops both imports.
  - With `Basic` alone the file is not equivalent: control R2 uses `toG0X_sound`, from `Realize`.
  - **Equivalence check (both imports):** the same messages and the same 85 constants. One hash
    differs, the auto-generated `ReviewCtrl.sigmaRF._proof_1`, and the check confirmed that one is
    definitionally equal under `import Risch`. Peak memory went from 4564 MB to 3388 MB.
  - **Negative control:** the same check with corpus entry `R_exp_1226`'s `1/1` changed to `2/1`
    reports the two versions not equivalent.
- **M17's pattern** now carries the prefix `let θt : Lvl 1 := `, so it matches only `substTheta`'s
  body in `Defs`. The mutation itself is unchanged.
  - Without the prefix, the pattern also occurs in the statement of `Realize`'s `substTheta_eval`.
  - Rule 12 keeps statements, so it would match twice: a harness error.
- **Rule 12** sorries 81 library proofs in the executable phase and keeps none.
- **Result:** this run used main's harness (e2727aa7), at nice 19, in 8 min. It matches the table in
  §6 item 8 mutant for mutant: 25 caught, 5 equivalent, 2 required, exit 0, with no unexplained
  survivors, timeouts, or stale or orphan listings.

```
$ python3 scripts/mutate_common.py notes/decisions/0028-mutants.json --strict-listings
proofs sorried (rule 12): 81; kept: []
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (14.7 s)
M1 guard: removed: 5 #guard failures, 0 other errors -> caught
M2 guard: any → all: 3 #guard failures, 0 other errors -> caught
M3 guard: denominator ignored: 1 #guard failures, 0 other errors -> caught
M4 front end: b = 0 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: b = 0 cannot pass the guard: notPowerGuard reads Yun on 0, squarefreeFactor 0 = none, so the guard is false and toG0X refuses either way)
M5 front end: a = 0 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: linTheta requires natDegree = 1, so the θ-coefficient a = coeff 1 is nonzero: a = 0 never reaches the check)
M6 front end: Laurent check removed: 2 #guard failures, 0 other errors -> caught
M7 front end: n < 2 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: radNodes keeps only exponents with denominator ≠ 1, and the head? step requires one, so n (an lcm of denominators ≥ 2) is ≥ 2)
M8 front end: shared-radicand check removed: 0 #guard failures, 0 other errors -> survives (equivalent: nf refuses every radical node whose radicand is not rad (the `if A = rad` branch), so an input with a second non-integer radicand is refused by nf either way; integer-exponent ones are not in radNodes at all (M9's test))
M9 nf: any radicand read as rad: 1 #guard failures, 0 other errors -> caught
M10 nf: non-multiple exponent accepted: 0 #guard failures, 0 other errors -> survives (equivalent: chooseQ only returns a q dividing every exponent in thetaRs e, and nf's exp nodes are exactly those exponents, so m.den = 1 always (as ADR 0022's M7))
M11 chain: class j≠0 bottom check removed: 21 #guard failures, 0 other errors -> caught
M12 chain: c₀ not required rational: 2 #guard failures, 0 other errors -> caught
M13 chain: RDE no read as 0: 2 #guard failures, 0 other errors -> caught
M14 chain: identity check removed: 0 #guard failures, 0 other errors -> survives (required by chain_integral: X-S3's conclusion is exactly this check: the chain returns integral only under it. chain_integral is proved in v2, and its proof fails with the check removed (checked by hand, Appendix C); no test reaches the else branch, since the chain builds w so that the identity holds (X-S8))
M15 β: sign of b′: 29 #guard failures, 0 other errors -> caught
M16 α: sign: 29 #guard failures, 0 other errors -> caught
M17 substTheta: t^n for t^(−n): 29 #guard failures, 0 other errors -> caught
M18 front end: A^γ as t^(+nγ): 19 #guard failures, 0 other errors -> caught
M19 chain: class 1 skipped: 42 #guard failures, 0 other errors -> caught
M20 chain: w's sign: 2 #guard failures, 0 other errors -> caught
M21 front end: q = the first exponent: 1 #guard failures, 0 other errors -> caught
M22 front end: n = max for lcm: 1 #guard failures, 0 other errors -> caught
M23 guard: n = 2 ∨ n odd removed: 3 #guard failures, 0 other errors -> caught
P1 chain: RDE recursion descending (review M-2): 1 #guard failures, 0 other errors -> caught
P2 chain: class-0 top-down skipped (review M-2): 1 #guard failures, 0 other errors -> caught
P3 chain: c₀ without v_n (review M-2): 1 #guard failures, 0 other errors -> caught
P6 chain: RDE rhs without the coupling (review M-2): 1 #guard failures, 0 other errors -> caught
P10 α: a′/a dropped (review M-2): 1 #guard failures, 0 other errors -> caught
P11 β: a′/a dropped (review M-2): 1 #guard failures, 0 other errors -> caught
P12 nf: inv keeps γ's sign (review M-2): 1 #guard failures, 0 other errors -> caught
M24 chain: cites lo, not the failing equation (review N-1): 2 #guard failures, 0 other errors -> caught
M25 X9: the source equation removed (review H-1): 0 #guard failures, 0 other errors -> survives (required by integral_holds_reads: X-S9's proof uses the source equation e = ρ F (ρ injective); a meaning is a Prop, so no #guard reads it. integral_holds_reads is proved in v2, and its proof fails without the conjunct (checked by hand, Appendix C))
summary: 25 caught, 5 equivalent, 2 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```

## Mutation spec: helper names updated (2026-11-25)

The re-runs of known-debt 24 (`sorry_helper`) found that two of the spec's helpers,
`integral_holds_reads` and `integral_holds_forall`, are no longer declared in its draft list. Amendment
F renamed v2's theorems (to `integral_holdsOdd_*`, then `integral_holdsPre_*` at `47442bf3`, both in
`Risch/NLM/Basic.lean`) and reused the old names in `Risch/NLM/EvenPart.lean` for X-S9/X-S10 over the
amended X9. The spec now names `integral_holdsPre_reads` and `integral_holdsPre_forall` (the same
proofs), and M25's `required` statement is `integral_holdsPre_reads`. M25's pattern lies in
`HoldsPre`, the pre-amendment body kept for S-G3, so this is the theorem whose proof reads the
conjunct. Re-checked with proofs on: with M25 applied, `lake build Risch.NLM.Basic` fails only at
`integral_holdsPre_reads`'s `obtain` (`notes/research/sorry-helper-rerun/adr28_m25_proofs.out`).

```
$ python3 scripts/mutate_common.py notes/decisions/0028-mutants.json --root . --strict-listings
proofs sorried (rule 12): 81; kept: []
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (14.8 s, peak 4294 MB)
summary: 25 caught, 5 equivalent, 2 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

Each of the 32 verdicts is the 2026-11-20 table's. Only M25's listing text changed. Full output:
`notes/research/sorry-helper-rerun/adr28.out`. The signed-off X9 (`Holds`, as amended by F) has the same
conjunct (`e.eval S X = ρ P.F`). Amendment F's spec removes it there with proofs-on mutant Q2,
which is caught (amendment F, item 8, "Q2 re-checked (2026-11-25)"). An earlier version of this
paragraph said no spec covered it: it had read only `0028F-mutants.json`'s `mutants`, not its
`prop_mutants`.

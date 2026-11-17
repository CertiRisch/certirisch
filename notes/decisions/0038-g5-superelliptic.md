# ADR 0038: G5 on superelliptic curves (the single-disc Theorem K′, with completeness)

**Status:** draft v1 (2026-11-17), for the lead's review brief. Number reserved on `main`
(`bbdc768b`, rule 14b). Branch `adr38-g5` (`~/scratch/wt-adr38`); draft files in `~/scratch/adr38/`.
Nothing here is built; no repo file other than this ADR and `RESERVED.md` changes.

## The lead's instruction (2026-11-17)

> Excellent prototype. Next: draft the G5 ADR (reserve the number, rule 14b) for superelliptic
> curves, stating the single-disc form of Theorem K′. Face completeness explicitly: an analogue of
> ADR 0027's T20 (good primes where the rank check passes always exist, so the run never gets
> stuck on flexes mod p), scoped as carefully as the soundness. State the exclusions as hypotheses
> or stop triggers: p = 2, discs at infinity, branch points and of higher degree, genus ≥ 5, plane
> models (a follow-up after a non-superelliptic prototype). Estimates with the 2× calibration for
> composition proofs (ADR 0036's actuals). Full checklist; stop for my review brief.

## Summary

- **The question.** ADR 0035 refuses an integrand with rational residues whose log part it cannot
  certify, citing `logPartUnproved D`; the cited question is "is some positive multiple of `D`
  principal?", with pessimistic answer `PessTorsion C s D` (GI5-D5). This ADR decides that question
  on **superelliptic curves** `yⁿ = f(x)`, `gcd(n, deg f) = 1`, genus 1–4, by one prime.
- **Two certificates** (witnesses only, rule 9c):
  - **torsion** (`TCert5`): `m ≥ 1` and a principal-divisor certificate for `m·D` (ADR 0029's
    `checkPrin`). Meaning: `m·D` is principal (G5-S4).
  - **non-torsion** (`KCert5`): a prime `p`, `m ≥ 1`, and `X = E − d·A` with `m·D = X + (a)`
    (`checkPrin`), where
    - `A` is a listed **rational, unramified, affine, non-branch** place (`y_A` a `p`-unit);
    - **check (i)**, the single disc: every place of `E ≥ 0` lies in `A`'s residue disc **on
      `A`'s sheet** (`x − x_A` and `y − y_A` topologically nilpotent in each place's residue
      algebra mod `p`; exact, over `ℚ`);
    - **check (ii)**, the rank: the `g × d` Taylor matrix of the holomorphic differentials
      `xⁱ dx/yʲ` at `A` (computed by the checker from `f` and `A`) has a left inverse mod `p`;
    - `p` eligible: odd prime, **`p ≡ 1 (mod n)`**, `f` `p`-integral with unit leading
      coefficient, a Bézout pair for `f̄` squarefree.

    Meaning: `PessTorsion C s D` (G5-S3), through **Theorem K′ in its single-disc form** (G5-S1).
- **The main simplification over the scoping report** (from the prototype,
  `~/scratch/spike-g5proto/REPORT.md` §2): the lift `ψ̃`, the multi-disc bookkeeping, the
  degree-0 lemma and ADR 0029's `reduced_principal` are all gone. With `V = Tᵈ`, Step 8's `δ = 0`
  is already `E = d·A`.
- **Superelliptic structure makes every analytic piece explicit** (§The mathematics):
  - with `p ≡ 1 (mod n)`, `ζₙ ∈ ℤ_p` and the `x`-disc of `A` is `n` sheets
    `y = ζʳ·Y₀(t)` over `ℤ_p⟦t⟧`;
  - **Lemma S′** (`φ̄` constant) needs no specialization theory: Weierstrass degrees per sheet, a
    Vandermonde in `ζ̄`, and "units of `F_p[x, y]/(yⁿ − f̄)` are constant";
  - **the residue step** (tiny Abel's `hres`) is a single pole at `A` and a weighted-degree count:
    no residue theorem on the curve.
- **Completeness, faced** (§Completeness):
  - **G5-S10 (T20′), stage G5b:** if `A` is not a Weierstrass point of `C` (`nonWeier5`: the
    `g × g` Taylor determinant is nonzero over `ℚ`), then **arbitrarily large eligible primes
    exist at which the rank check passes for every `d ≤ g`**. Flexes mod `p` occur at finitely many
    primes only (those dividing the determinant's numerator). Proof: Mathlib's
    `Nat.exists_prime_gt_modEq_one` and one `p`-integral inverse (its first `d` rows are the left
    inverse for every `d`). 500–1,000 lines.
  - **G5-S11 (T19′) and G5-S12 (T21′), stage G5c:** certificate completeness at such a prime. It
    needs Riemann's inequality over `ℚ` and `F_p`, the reduction homomorphism at every point of
    `C̄` (branch points, `∞`, points of higher degree: exactly the discs the soundness avoids), and
    `checkPrin`'s completeness. **10,500–21,000 lines; recommended deferred**, with its own scoping
    (Open question 1).
  - **What completeness cannot give:** a rational non-branch, non-Weierstrass `A` may not exist
    (Faltings: `C(ℚ)` is finite for `g ≥ 2`). Such inputs end in `noCertificate`, honestly
    characterized (G5-S7).
- **Evidence:**
  - the prototype: 132 kernel cases on 235 curves, 157 controls, `FAILS = 0`;
  - **the draft compiles** (definitions complete, 12 statements `sorry`);
  - **95 `#guard`s pass** (`Tests.lean` on generated ADR 0029 data, 85 s, max RSS 4.31 GiB) on the
    test curve `y³ = x⁴ − 7x³ + 1` at `p = 7`, whose base point `A = (0, 1)` is a **flex**. Among
    them **the principal forgery** `Z − 3A = div(1 + 7g)` (every point in `A`'s disc, `μ` finite,
    `checkPrin` passing) is refused **by the rank check alone**, and the same `D` passes the torsion
    check;
  - the shared mutation harness: **50 caught, 7 argued equivalent, 1 required (K1, structural), 0
    unexplained survivors** (§8); four mutants were reached only after a search built new test curves.
- **Corpus reach: none claimed** (no Lean entry point routes to ADR 0035's run or to `rischG5`).
  Of the corpus's 132 superelliptic entries refused for a nonzero finite residue, **40** have
  `gcd(n, deg f) = 1` (all genus 1, `y³ = quadratic`); 92 have `gcd ≠ 1` (several places at `∞`), out
  of this ADR's scope (Follow-up F-2).
- **Plan:** G5a (soundness) 7,600–14,700 lines, G5b (T20′) 500–1,000, G5c (T19′, T21′; deferred)
  10,500–21,000, composition rows already doubled (§Stages).

## Context

- **The prototype** (`spike-g5proto`, `5d7ca425`; `~/scratch/spike-g5proto/REPORT.md`, 2026-11-17).
  Theorem K′ held on every case, with all controls as predicted. Main finding: on the passing side
  of the rank check `ℓ(dĀ) = 1`, so `X̄ ∼ 0` forces `Ē = dĀ`: one disc. In 9 of 79 Picard cases `Ā`
  was a flex mod `p` and the rank check correctly failed.
- **The scoping report** (`~/scratch/g5scope/REPORT.md`, 2026-11-15): the multi-disc K′ with
  `ψ̃ ∈ L(dA)`, 18,000–40,000 lines, superelliptic first.
- **ADR 0027** (genus 2–3 hyperelliptic, on `main`): Theorem K, `kcheck`, T19–T21. What carries
  over is generic (the third explorer's map, this session): `tiny_abel` (`Risch/JacK/Cp/TinyAbel.lean`),
  `Disc.Hyp`, `discOf_hyp`, `log_congr` (T1), `kernel_core` (T6), `res_change`,
  `residue_sum_abstract`, the `Cp` series and base change, `Unram` (`𝒪_r`), `exists_branch_gen`
  (square roots; an `n`-th-root version is a small edit). What does not: every Lemma S piece
  (`spec_global` etc.: norm parity and `ι`), `tr`/`WDiscRes` (ramification index 2), `hrank_std`
  (the `H dx/y` basis), `divisor_factsT8`, `HypRealization`.
- **ADR 0029** (G3–G4, on `main`): `Divisor`, `PrincipalRel`, `wdivFun`, `checkPrin` (D-S6
  `prin_sound`). **Everything is over `ℚ`**: no curve, divisor or `L(D)` over `F_p`, no good-reduction
  notion.
- **ADR 0035** (GI5a, on `main`): the cited `D` (GI5-S7: `N` times `g`'s residues at the listed
  places) and `PessTorsion` (GI5-D5). Its §13 leaves to G5's ADR `PessFaithful`'s controls (a `D`
  where `Pess` holds, one where it fails).
- **ADR 0019** (`Risch/Super/`): the superelliptic realization, `sig` (`y ↦ ζy`), the isotypic
  decomposition `decomp`, `exists_root_ps`. Over a realization's constants, not over `ℤ_p`: reused
  for the algebra, not for the discs.
- **ADR 0034 §6.1** (the lead, 2026-11-17): estimates apply about **2×** to composition proofs.

## Sources (read for this ADR)

| source | what | how read |
|---|---|---|
| Coleman, *Torsion points on curves and p-adic Abelian integrals*, Annals 121 (1985), Lemma 3.2, p. 131 | the kernel of reduction is torsion-free for `p ≠ 2` (unramified) | **not re-read for this ADR**; ADR 0027's reading (page image checked there). Theorem K′ is proved here from the library's tiny Abel and T6, not cited |
| Silverman, AEC (2nd ed.), Application VII.3.5, p. 194 | a 2-torsion point in `E₁(ℚ₂)`: `p = 2` genuinely excluded | ADR 0027's reading (not re-read) |
| `~/scratch/spike-g5proto/REPORT.md` and its outputs | the numerical evidence | this session's own work |
| `~/scratch/g5scope/REPORT.md` | the multi-disc K′; §3.3 (completeness and Weierstrass points) | this session's own work |
| Mathlib on the pin | `Nat.exists_prime_gt_modEq_one`, `PowerSeries.exists_isWeierstrassFactorization`, `IsAdicComplete.henselianRing`, `PowerSeries.binomialSeries`, `Polynomial.resultant`, `Matrix.nonsing_inv_mul`, `Polynomial.IsDistinguishedAt` | `#check`ed 2026-11-17 (`~/scratch/adr38/checks.lean`) |

The holomorphic basis `xⁱ dx/yʲ` (`1 ≤ j ≤ n − 1`, `n·i ≤ j·deg f − n − 1`) is derived, not cited: at
`∞` (one place, `e = n`, `ord x = −n`, `ord y = −deg f`) `ord(xⁱ y⁻ʲ dx) = −n·i + j·deg f − n − 1`;
affinely `dx/yʲ` is regular at the branch points (`ord dx = n − 1`, `ord y = 1`) for `j ≤ n − 1`.
The count is `g` (guarded on a grid, `Tests.lean`).

## Scope

**In:**
- curves `C = ⟨n, [−f, 0, …, 0]⟩` (ADR 0029's `Curve`), `n ≥ 2`, `gcd(n, deg f) = 1`, genus 1–4,
  with ADR 0029's base certificates (maximal order, the order at `∞`, a checked support);
- any `D : Mults` on the support (ADR 0035's cited `D` in particular);
- non-torsion certificates at one rational, unramified, affine, non-branch base place `A`, at an
  eligible prime `p` (odd, `p ≡ 1 mod n`, good reduction).

**The lead's exclusions, each as a hypothesis or a stop trigger:**

| exclusion | how | where |
|---|---|---|
| `p = 2` | **hypothesis**: `goodRed5` requires `p ≠ 2` (and `p ≡ 1 mod n`) | G5-D3; guarded (`!goodRed5 2 …`) |
| discs at infinity | **hypothesis**: `A` is a finite listed place (`baseOK` indexes `s.fins`); `E` has no multiplicity at `∞` (`discAll`) | G5-D5, G5-D6; guarded |
| discs at branch points | **hypothesis**: `y_A` a `p`-unit (`baseOK`), so `A` and all of `E` (in `A`'s disc) are non-branch mod `p` | G5-D6 |
| discs of higher degree | **hypothesis**: `A` rational (`deg μ = 1`). `E`'s places may have any degree, but all their conjugates lie in `A`'s (degree-1) disc (check (i)); no other disc is read | G5-D5, G5-D6; guarded (`qz` has degree 3, `π` Eisenstein: its points are ramified over `ℚ_7`, inside the disc) |
| genus `≥ 5` | **the run's scope** (`inScope5`: `outOfScope`); the checker has no genus conjunct (as ADR 0027 v1.1) because Theorem K′'s proof does not use it | G5-D1, G5-D7; stop trigger T8 if a proof needs it |
| plane models | **out**: `superF` recognizes `yⁿ − f` only; a non-superelliptic prototype first (Follow-up F-1) | G5-D1; guarded |
| `gcd(n, deg f) ≠ 1` | **hypothesis** (checker and scope): several places at `∞`; the holomorphic basis and Lemma S′'s "units are constant" change | Follow-up F-2 (92 corpus entries) |
| `p ≢ 1 (mod n)` | **hypothesis** (`goodRed5`): a proof convenience, not a truth condition (the sheets would need `𝒪_r`, ADR 0027's `Unram`) | stop trigger T8 if a proof needs other primes |

**Out (not attempted):** the integration consequence `PessTorsion → ¬ elementary` (ADR 0035 line
512 calls it "S3's/G5's"; Open question 3); a Lean producer (the producer is untrusted Python, as
ADR 0029's); routing.

## Decisions proposed

1. **Recognize, don't redefine.** G5 works on ADR 0029's `Curve`, `Divisor`, `PrincipalRel`,
   `wdivFun`, `checkPrin` and ADR 0035's `PessTorsion`, unchanged. A superelliptic curve is a
   `Curve` with `low = [−f, 0, …, 0]` (`superF`). New files only (`Risch/G5/`).
2. **The single-disc certificate** (G5-D6). The checker computes `s' = s ++ ext`, `D'` padded, `m·D'`,
   `d = deg E`, `X = E − d·A`, `(x_A, y_A)` from `A`'s witness, the holomorphic basis and the
   Taylor matrix. The certificate supplies only `p`, `m`, `ext`, `A`'s index, `E`, the `PCert`, the
   Bézout pair and the left inverse.
3. **Check (i) is exact algebra over `ℚ`** (`nilP`): for a place with residue field `ℚ[z]/(μ)`, `μ`
   monic and `p`-integral, `a ∈ ℤ_(p)[z]/(μ)` has every conjugate in the open disc iff `ā` is
   nilpotent in `F_p[z]/(μ̄)`, iff `ā^{deg μ} = 0`. Applied to `α − x_A` and `ys₀ − y_A`: the place's
   points lie in `A`'s `x`-disc and on `A`'s sheet (`y ≡ y_A`; the other sheets have `y ≡ ζʳ y_A`,
   distinct mod `p` since `p ∤ n` and `y_A` is a unit). No `p`-adic root finding.
4. **Check (ii) is a left inverse over `ℚ`, read mod `p`** (`leftInvP`): `L·M ≡ I (mod p)` with `L`,
   `M` `p`-integral. `L` is a witness; `M` is computed (`taylorM`, exact power series for
   `(xA + t)ⁱ·y_A⁻ʲ·(f(xA + t)/f(xA))^{−j/n}` by the recurrence `F s′ = α F′ s`; checked against
   `sympy.series` independently).
5. **`p ≡ 1 (mod n)`.** Then `ζₙ ∈ ℤ_p` (Hensel on `Xⁿ − 1`, `p ∤ n`), and the `n` points over `x̄_A`
   are `F_p`-rational. Every disc the proof touches (the `n` sheets over `A`'s `x`-disc) is over
   `ℤ_p`. Cost: primes only; T20′ uses Mathlib's primes `≡ 1 (mod n)`.
6. **The checker has no genus conjunct**; `inScope5` (genus 1–4) is the run's. Theorem K′ holds in
   any genus (§The mathematics); genus `≥ 5` is excluded because nothing was tested there (the lead).
7. **The run** (G5-D7; provenance bodies for sign-off: `stepG5`, `searchG5`, `rischG5`): primes in
   increasing order up to `maxP`; at each, the producer's candidate is kept only if it passes its
   check (and, for a non-torsion certificate, names that prime). Refusals: `outOfScope`,
   `noCertificate b`. Soundness holds for every producer (G5-S6).
8. **The meaning** (G5-D8): `nonTorsion` ⇒ `PessTorsion C s D`; `torsion c` ⇒ `c.m·D` principal;
   refusals claim nothing. Realization-free: statements about `FF C` (no realization quantifier, so
   no non-vacuity of realizations is owed; item 10).

## The mathematics: Theorem K′, single disc, superelliptic (our construction; unreviewed)

**Setting.** `yⁿ = f(x)` over `ℚ`, `gcd(n, deg f) = 1`, `R = ℚ[x, y]/(yⁿ − f)` (the maximal order,
`f` squarefree). `p` odd, `p ≡ 1 (mod n)`, `f ∈ ℤ_(p)[x]`, `lc f` a unit, `f̄` squarefree.
`A = (x_A, y_A)` rational, `y_A` a `p`-unit. `t = x − x_A`. `E ≥ 0` of degree `d ≥ 1`, defined over
`ℚ`, `E ≠ d·A`, every point of `E` in `A`'s disc on `A`'s sheet; the Taylor matrix has rank `d` mod `p`.
**Claim:** `N·(E − d·A)` is not principal for any `N ≥ 1`.

**Proof sketch.** Suppose `N·(E − dA) = div φ`, `φ ∈ FF C`.
1. **Sheets (piece P1).** `Y₀ ∈ ℤ_p⟦t⟧` with `Y₀ⁿ = f(x_A + t)`, `Y₀(0) = y_A` (Hensel: `n y_A^{n−1}` a
   unit); `ζ ∈ ℤ_p` a primitive `n`-th root of 1. Sheet `r`: `y ↦ ζʳ Y₀`. These are the `n` ring maps
   `R → ℤ_p⟦t⟧[1/p]`, `σʳ`-conjugate.
2. **The `y`-free reduction (P3, P4).** `ψ := (x − x_A)^{Nd}·φ` and `ψ′ := φ⁻¹·u_E(x)^N` have no poles
   at finite places, so they lie in `R`: `ψ = Σ_k b_k(x) yᵏ`, `b_k ∈ ℚ[x]` (`u_E` is `E`'s `x`-norm;
   `ψ ψ′ = (x − x_A)^{Nd} u_E^N`). Scale `ψ` to Gauss norm 1.
3. **Weierstrass degrees per sheet (P2, P3).** On sheet `r ≠ 0`, the point `t = 0` is `σʳA`, which is
   not in `div φ` (`E` is on sheet 0 by check (i)), so `φ_r` has `t`-order 0 and `ψ_r = tᴺᵈ·φ_r` has
   order exactly `Nd`; since `ψ_r ∈ ℤ_p⟦t⟧`, `φ_r ∈ ℤ_p⟦t⟧`. On sheet 0, the valuations of `φ` at
   `E`'s places make `ψ₀` divisible by `W(t)^N` (`W = u_E(x_A + t)`, `≡ tᵈ mod p` by check (i)). So
   `wdeg ψ_r ≥ Nd` for every `r` (each `ψ̄_r ≠ 0`: the branch expansions of the nonzero `ψ̄` are
   injective). The norm `∏_r ψ_r = Nm(ψ)(x_A + t) = c·t^{(n−1)Nd}·W^N` has Weierstrass degree `nNd`.
   Hence **`wdeg ψ_r = Nd` for every `r`**: `φ_r` is a unit power series for `r ≠ 0`, and
   `ψ₀ = (unit)·W^N`.
4. **Lemma S′ (P4).** Let `ψ′ := (x − x_A)^{Nd}·u_E^N/ψ = φ⁻¹·u_E^N ∈ R` (Gauss norm 1, as `ψ ψ′` is
   monic). By step 3, both `ψ̄` and `ψ̄′` have order `≥ Nd` on each of the `n` branches of
   `R̄ = F_p[x, y]/(yⁿ − f̄)` over `x̄_A`. An `s = Σ s_j yʲ ∈ R̄` with order `≥ Nd` on every branch
   is divisible by `(x − x̄_A)^{Nd}`: the branch conditions are a Vandermonde system in `ζ̄ʳ`
   (invertible, `p ∤ n`), giving `tᴺᵈ ∣ s_j(x̄_A + t)`. So `ψ̄ = (x − x̄_A)^{Nd}·χ`,
   `ψ̄′ = (x − x̄_A)^{Nd}·χ′` with `χ, χ′ ∈ R̄`, and `χ χ′ = 1` (from
   `ψ̄ ψ̄′ = (x − x̄_A)^{Nd}·ū_E^N = (x − x̄_A)^{2Nd}`). A unit of `R̄` is constant: its norm is in
   `F_p[x]ˣ`, and with one place at `∞` the weighted degree `max(n·deg s_j + j·deg f)` of a
   non-constant element is positive. So `φ̄ = χ = c̄` and, on sheet 0, `ψ₀/c − tᴺᵈ ∈ p·ℤ_p⟦t⟧`:
   **`φ/c = u·W^N/tᴺᵈ` with `u·W^N = tᴺᵈ + p·B`**, tiny Abel's `Disc.Hyp.spec` with `Z = W^N`,
   `D = tᴺᵈ`, `u = ψ₀/(c·W^N)` a unit.
5. **The residue step (P5).** Tiny Abel's `hres` asks `res_{t=0}(ω_j (φ/c − 1)ᵏ) = 0` on sheet 0 for
   `k ≥ 1`. The differential `η = ω_j (φ/c − 1)ᵏ` has its only pole at `A`. Write
   `(φ/c − 1)ᵏ = ψ_k/(x − x_A)^{kNd}` (`ψ_k ∈ R`) and `ω_j = xⁱ y⁻ʲ dx`. Summing the sheets kills
   every `yᵐ`-component with `n ∤ m`, and sheets `r ≠ 0` contribute no residue (step 3). So the
   residue is `n·res_{x_A}(xⁱ b(x)/(x − x_A)^{kNd} dx)`, where `b` is `ψ_k`'s `yʲ`-coefficient. The
   weighted degree of `ψ_k` is at most `n·kNd` (no pole at `∞`), so
   `deg(xⁱ b) ≤ kNd − 1 − 1/n`, i.e. `≤ kNd − 2`, and the residue is 0. No residue theorem on `C`.
6. **Tiny Abel (reused).** `Λ_j := Σ_{zeros} F_j − Σ_{poles} F_j = 0` for each `ω_j`, `F_j = ∫ω_j`
   on sheet 0 (`ω_j` integral there: binomial coefficients `\binom{−j/n}{k}` are `p`-integral for
   `p ∤ n`). With `N`-fold zeros, `Λ_j(N X) = N·Λ_j(X)`, so `Λ_j(X) = 0`.
7. **Lemma L and T6 (reused, P7).** `Λ ≡ M·δ (mod p^{μ+1})` with `δ_k = e_k(W)` (`μ ≥ 1` by check (i)),
   `M_{j,k} = (−1)^{k+1} c_{j,k−1}` (the Taylor matrix up to column signs); `kernel_core` with
   `hrank` from `leftInvP` gives `δ = 0`, so `W = tᵈ`: every point of `E` is `A`, `E = d·A`,
   contradicting `E ≠ d·A`. ∎

**What makes it single-disc.** Steps 3–4 read only the `n` sheets over `A`'s `x`-disc. No branch
point, no `∞` disc (only a degree count at `∞`) and no disc of degree `> 1` (the sheets are over
`ℤ_p` because `p ≡ 1 mod n`).

## Definitions for sign-off (Lean text: Appendix A)

| # | names | content | why sign-off |
|---|---|---|---|
| G5-D1 | `superF`, `supGenus`, `inScope5` | superelliptic recognition, genus, the run's scope | headline statements depend on them |
| G5-D2 | `pInt`, `pZero`, `pUnit`, `polyInt`, `polyZero` | exact `p`-adic reading of rationals | checker |
| G5-D3 | `GoodW`, `goodRed5` | eligible prime and good reduction | checker |
| G5-D4 | `holoIdx`, `sget`, `sMul`, `shiftC`, `powSer`, `taylorRow`, `taylorM`, `leftInvP`, `detQ`, `nonWeier5` | the holomorphic basis, the Taylor matrix, check (ii); non-Weierstrass (G5-S10/S12's hypothesis) | checker; computed sub-data (rule 9c) |
| G5-D5 | `powMod`, `nilP`, `inDisc`, `ratPt` | check (i) | checker |
| G5-D6 | `TorInput5`, `KCert5`, `TCert5`, `extS`, `extD`, `scaleM`, `degE`, `xMults`, `discAll`, `notDA`, `baseOK`, `checkK5`, `checkTor5`, `discRank5` | the certificates and checks | certificate language |
| G5-D7 | `Bounds5`, `G5Refuse`, `G5Result`, `Prod5`, **`stepG5`, `searchG5`, `rischG5`** | the run; **provenance bodies** | rule 9c (which prime and certificate are cited) |
| G5-D8 | `G5Result.Holds` | the meaning | headline |

No proof-side definition is signed off: the statements use only the checks above and ADR 0029/0035's
signed-off `Divisor`, `PrincipalRel`, `wdivFun`, `PessTorsion`. The proof's internal objects (sheets,
`ψ`, the tiny-Abel discs) stay internal (as ADR 0027 K1b's `𝒪₂`).

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| G5-S1 | `kprime5` | **Theorem K′** (single disc): `discRank5` passes ⇒ no `N ≥ 1` has `N·X` principal | G5a |
| G5-S2 | `checkK5_discRank` | `checkK5` contains `discRank5` (including `checkSupp`, from `checkPrin`) | G5a |
| G5-S3 | `checkK5_sound` | `checkK5` ⇒ `PessTorsion C s D` | G5a |
| G5-S4 | `checkTor5_sound` | `checkTor5` ⇒ `c.m·D` principal | G5a |
| G5-S5 | `checkK5_checkTor5` | the two certificates exclude each other | G5a |
| G5-S6 | `rischG5_sound` | every answer holds, every producer, all bounds | G5a |
| G5-S7 | `rischG5_src` | where every answer comes from; both refusals characterized (iff) | G5a |
| G5-S8 | `checkK5_nonvacuous` | some input and certificate pass `checkK5` | G5a |
| G5-S9 | `checkTor5_nonvacuous` | some input and certificate pass `checkTor5` | G5a |
| G5-S10 | `exists_good_prime5` | **T20′**: `A` non-Weierstrass ⇒ arbitrarily large eligible primes with full rank for every `d ≤ g` | G5b |
| G5-S11 | `certificate_complete5` | **T19′**: at such a prime, a certificate of the right kind exists | G5c (deferred) |
| G5-S12 | `rischG5_total` | **T21′**: with such an `A`, some producer and bound make the run answer | G5c (deferred) |

**Proof sketches** (*our reading*).
- **S1:** §The mathematics, steps 1–7. `checkSupp` (in `discRank5`) makes `wdivFun` meaningful;
  `discAll` gives `E ≥ 0` with every point in the disc (via `nilP`'s lemma: P8); the gcd conjunct
  gives the holomorphic basis.
- **S2:** projection (`checkPrin` contains `checkSupp`).
- **S3:** `prin_sound` gives `m·D′ = X + (a)` on `s′`; `wdivFun` of the padded `D′` on `s′` equals
  `D`'s on `s` (zeros on the extra fibres; `checkSupp` on `s′` keeps the fibres distinct). If
  `k·D = (b)`, then `k·X = k·m·D − (aᵏ) = (bᵐ/aᵏ)`, contradicting S1 with `N = k`.
- **S4:** `prin_sound` with `mE = 0`, and the padding lemma.
- **S5:** S3 and S4.
- **S6, S7:** unfolding `rischG5`/`searchG5`/`stepG5`; S3, S4.
- **S8, S9:** the test certificates `cPA` (`P − A` on `C_g5f`) and `tZ`, by `decide +kernel`
  (risk: stop trigger T5).
- **S10:** let `Δ = det M_g ≠ 0` (`nonWeier5`; `detQ` is `Matrix.det` by Laplace, a lemma). Let `S` be
  the primes dividing `num Δ`, `den Δ`, the denominators of `f`, `s`, `t`, `x_A`, `y_A`, `num(lc f)`,
  `num y_A`, `n`, and the denominators of `M_g`'s entries. `Nat.exists_prime_gt_modEq_one` (with
  `n` and `max(B, S)`) gives `p > B`, `p ≡ 1 (mod n)`, `p ∉ S`. Then `M_g` is invertible over
  `ℤ_(p)` (`Matrix.nonsing_inv_mul`); `L_d := ` the first `d` rows of `M_g⁻¹` is `p`-integral and
  `L_d · M_d = I_d` exactly (`M_d` = the first `d` columns), so `leftInvP` passes for every `d ≤ g`.
  `goodRed5`: `s·f + t·f′ = 1` with `p`-integral data.
- **S11 (deferred):** §Completeness.
- **S12 (deferred):** S10 and S11; the producer returning S11's certificate at S10's prime.

## Completeness (the lead: "scoped as carefully as the soundness")

### What T20′ (G5-S10) gives, and what it does not

- **Gives:** for a non-Weierstrass rational `A`, the rank check passes at every `d ≤ g` at all but
  finitely many eligible primes. So **flexes mod `p` (and every Weierstrass degeneration of `Ā`) are
  a finite set of primes**, avoided by taking `p` large: the prototype's 9 multi-disc cases are of
  this kind.
- **Exact hypothesis:** `nonWeier5` (computable), not "`A` is not a flex" in words. For a plane
  quartic (`n = 3`, `deg f = 4`, or `n = 4`, `deg f = 3`) they agree; in genus 4 the determinant is the
  right notion (the prototype's `wdata` ties it to `ℓ(dĀ)` by Riemann–Roch numerically).
- **Does not give a certificate.** At such a prime, a certificate also needs `X = red(m·D)` to lie in
  `A`'s disc (check (i)), i.e. T19′.
- **Does not apply** when `A` is Weierstrass over `ℚ` (e.g. the test curve's flex `A`). There
  `d ≥` the first non-gap fails at every prime; the run can still succeed for classes with small `d`
  (the test's `2P − 2A`), but no completeness is claimed.

### What T19′ (G5-S11) needs (stage G5c, deferred)

| piece | content | lines (guess) |
|---|---|---|
| C1 | Riemann's inequality over `ℚ` (`ℓ(D) ≥ deg D − g + 1`) for superelliptic curves, so `red_A(m·D)` exists (ADR 0029 proves uniqueness, D-S8, not existence) | 1,500–3,000 |
| C2 | the reduction homomorphism: `m·D̄ = 0` in `Pic⁰(C̄)` ⇒ `X̄ ∼ 0`. Specialization of principal divisors at **every** point of `C̄`, including branch points, `∞` and points of degree `> 1` (`𝒪_r`): the discs the soundness avoids. ADR 0027's K6 needed 6,350 lines for the hyperelliptic analogue | 5,000–10,000 |
| C3 | `Pic⁰(C̄)(F_p)` finite (an `m` exists): pigeonhole on reduced representatives along `Ā` over `F_p` (Riemann's inequality over `F_p`) | 1,000–2,000 |
| C4 | `ℓ(dĀ) = 1` from full rank (the residue pairing on `C̄`, step 5's argument in characteristic `p`), so `X̄ ∼ 0` gives `Ē = dĀ`; `p`-integral place witnesses for `E` exist; `checkPrin` is complete (a `PCert` exists for every principal relation) | 2,000–4,000 |
| C5 | assembly (composition, ×2) | 1,000–2,000 |
| **total** | | **10,500–21,000** |

**Recommendation:** build G5a (soundness) and G5b (T20′) first, merge at that milestone, and scope
G5c separately (its own report, as ADR 0027's K6 plan). Without G5c the run is sound, its refusal is
characterized (G5-S7), and T20′ shows the rank check is not the obstacle.

### What no completeness theorem can give in this design

- **No base point.** `A` must be rational, affine, non-branch and (for T20′) non-Weierstrass. For
  `g ≥ 2`, `C(ℚ)` is finite (Faltings) and may contain only `∞`. Such inputs end in `noCertificate`.
  The corpus: of the 40 in-scope targets (all genus 1, `y³ = quadratic`, 5 curves), 34 have a
  rational non-branch point of small height (`|num| ≤ 30`, `den < 8`); 6 (two curves,
  `y³ = 27x² + 4`, `y³ = 27x² − 54x + 52`) have none in that box. A base point over a number field
  (split at `p`) is Follow-up F-3.
- **Torsion `D` is answered** whenever a principal certificate for some `m·D` is produced; the run
  does not search for `m` itself (the producer does).

## Statement-level controls

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| S1, S3 | check (ii) (`leftInvP`) | **the principal forgery**: `Z − 3A = div(1 + 7g)` on `C_g5f`, `p = 7`: every other conjunct passes (guarded one by one), `checkK5` refuses (guard), `checkTor5` accepts it (guard); mutant K10 accepts it |
| S1, S3 | `E ≠ d·A` (`notDA`) | `E = A`, `D = 0`: `X = 0` is principal; only `notDA` refuses (guard; mutant K8) |
| S1, S3 | `d ≥ 1` | `E = 0`: `X = 0` principal (guard; mutant K7) |
| S1, S3 | check (i) (`discAll`/`inDisc`) | **argued, partly machine-checked.** Over `ℚ`, `ℓ(dA) ≤ ℓ(dĀ)`, so with the rank passing no `N = 1` counterexample exists: (i) matters for `N ≥ 2`. A torsion `X = E − dA` with `E` off the disc (orders prime to `p` reduce injectively, so they are never in the kernel) would pass (ii) for small `d`. Machine-checked: `P′ − 2A` (`P′ = (7, ζ)`, off `A`'s sheet) passes `checkPrin` and the rank and is refused by (i) alone (guards; mutant K6); whether it is torsion is not known |
| S1 | `p ≠ 2` | argued: Silverman Application VII.3.5 (`E₁(ℚ₂)` has 2-torsion); T1 fails at `p = 2` (ADR 0027's TC4) |
| S1 | good reduction (`f̄` squarefree, `lc f` a unit) | argued: ADR 0027's TC3 (torsion with the disc pattern at a singular point, `p = 3`); here `13 ∣ disc f` and `goodRed5 13` fails (guard) |
| S1 | `y_A` a `p`-unit (non-branch) | argued: at a branch point the sheets coincide mod `p`; step 3's per-sheet count fails. `baseOK` refuses the genuine rational place `(1, 7)` on `C_g5q` at `p = 7` (guard; mutant B4); in `checkK5` the Taylor matrix's `1/y_A` entries are not `p`-integral (guard), so `leftInvP` refuses too |
| S1 | `gcd(n, deg f) = 1` | argued: with several places at `∞`, `xⁱ dx/yʲ` with these indices need not be holomorphic, and step 5's degree count fails. Machine-checked that the conjunct is live: on `C_g5q` (`gcd = 2`) every other conjunct passes and only the gcd refuses (guards; mutant K2) |
| S1 | `p ≡ 1 (mod n)` | **not necessary for truth** (Theorem K′ holds for `p ∤ n` through `𝒪_r`); a proof convenience. No control |
| S10 | `nonWeier5` | the flex `A` on `C_g5f`: the determinant is 0 (guard); at `d = 3` no left inverse exists at any prime (column 2 of `taylorM` is zero, guard) |
| S10 | `y_A ≠ 0` | at a branch point `y_A = 0`, `pUnit` fails at every prime |

## Evidence

- **The prototype** (`spike-g5proto`, `5d7ca425`): §0 of its report. 132 kernel cases (119 single-disc,
  all passing every check; 13 multi-disc, where the rank check fails), 157 controls, `FAILS = 0`.
- **The draft** (Appendix A): `lake env lean ~/scratch/adr38/Draft.lean` compiles; 12 `sorry`
  warnings (the statements), no error.
- **The tests** (Appendix B; data `prod/G5Data.lean`, generated by ADR 0029's producer with one added
  curves, `prod/prod.py --g5 …`): **95 `#guard`s pass**, 84.5 s, max RSS 4,516,396 kB (4.31 GiB).
  Four curves: `C_g5f` (the main one), `C_g5fk` (`C_g5f` with the fibre `x² − x + 7`), `C_g5q`
  (`y² = x⁴ − 5x³ − 25x² + 77x + 1`, `gcd(2, 4) = 2`) and `C_g5x` (`y³ = 49x² + 7`); the last three
  were found by the survivor searches (§8).
  - **Honest:** `P − A`, `2P − 2A`, `P − A` with `m = 2`, `A − P` (base point `P`), `P − A` with the
    third fibre supplied as `ext`; the torsion certificate for `Z − 3A`; the run on each.
  - **Forgeries and controls:** the principal forgery; `3P − 3A` at the flex (honest, refused: the
    completeness boundary); `m = 0`; the wrong multiple; a bad prime; a wrong Bézout pair; the base
    point at a degree-2 place; `E` off the sheet; `E = 0`; `E = A`; a negative multiplicity with
    `d = 1`; a multiplicity at `∞`; a malformed `E`; wrong left inverses; a non-superelliptic curve;
    the run with a certificate at the wrong prime, a forged certificate, a torsion certificate for the
    wrong `D`, an out-of-scope curve.
  - **Independent expectations:** the Taylor matrices against `sympy.series` (`prod/tay.py`); the
    principal function's divisor by hand (`f − 1 = x³(x − 7)`; `(50 − 7x)³ − f = −(x − 7)·π`).
- **A defect caught while writing the tests:** my first inverse for `1 + 7g` used
  `y² + cy + c²` for `(y + c)⁻¹·(y³ + c³)`; `checkTor5` refused it (the product check). Fixed
  (`y² − cy + c²`).

## The certificates and their sizes (untrusted)

The test certificates are small (`m ≤ 2`, `d ≤ 3`). In the prototype `m ≈ p^g` (up to 132) and
the exact heights of `X` grow like `m²`; ADR 0029's `PCert` for `h` with `div h = m·D − X` is the
large part. Not measured in Lean here: stop trigger T6 covers test memory.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | of | kind |
|---|---|---|
| `C`, `B`, `mc`, `Bi`, `mci`, `s` | `checkK5`, `checkTor5` | ADR 0035's base certificate (witnesses of the curve's maximal orders and support), passed through; `checkSupp` re-checks them (inside `checkPrin`) |
| `D` | same | **problem data, computed by ADR 0035's run** (`scaleD (denLcm ρ) ρ`, GI5-S7); G5's statements hold for any `D` |
| `p`, `m` | `KCert5`, `TCert5` | witnesses (any value whose check passes is sound) |
| `ext` | same | witnesses (fibre witnesses, each re-checked by `checkSupp` on `s′`) |
| `A` (an index) | `KCert5` | witness; `x_A`, `y_A` **computed** from the indexed place |
| `E` | `KCert5` | witness (the effective part of `X`) |
| `pc` | both | witness (`checkPrin`) |
| `gw` | `KCert5` | witness (Bézout pair) |
| `L` | `KCert5` | witness (left inverse) |
| `s′`, `D′`, `m·D′`, `d`, `X`, the holomorphic basis, the Taylor matrix, `f` | — | **computed** by the checker |
| the producer | `rischG5` | untrusted; supplies witnesses only |

No sub-problem is cited: the answers carry certificates, and the refusals carry only the bounds.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | result | where |
|---|---|---|
| `p = 2`, `p ∣ n`, `p ≢ 1 (mod n)`, `p` composite (`49 ≡ 1 mod 3`) | refused by `goodRed5` | guards |
| bad reduction (`p = 13 ∣ disc f`) | refused (Bézout pair not 13-integral) | guard |
| `D = 0` | non-torsion impossible (`E = 0`: `d ≥ 1` fails; `E = A`: `notDA` fails); torsion with `a = 1` passes (`0` is principal) | guards |
| `m = 0` | refused (both checks) | guards |
| `E = 0`, `E = d·A`, `E` negative, `E` at `∞`, `E` malformed | refused | guards |
| empty `L`, zero rows of `L` | refused (`leftInvP`) | guards |
| wrong Bézout pair; a zero `PCert` (`a = 0`) | refused | guards |
| `a = 1` where the divisor is not 0 | refused by `checkPrin`'s orders | guard (`checkTor5 iZ {tZ with pc := PC_1}`) |
| genus 0 | `holoIdx` empty, so `leftInvP` needs `L·0 = I`: impossible; `inScope5` false | argued (genus-0 curves have no test data; `holoIdx` length guarded on a grid) |
| repeated factors in `E` (`2P`) | handled | guards |
| non-superelliptic or `gcd ≠ 1` curves | refused / out of scope | guards |
| `D` not from ADR 0035 (outside the call-site shape) | statements hold for any `D` | every test uses hand-made `D` |
| the zero derivation, characteristic `p` | not applicable: no derivation; `p` enters only through the checks | — |

### 3. Honest-input controls (every reject exit)

- `outOfScope`: `C_g5f` (genus 3), `y³ = x² + 1` and `y² = x³ + 1` (genus 1) are in scope (guards).
- `noCertificate`: an honest producer at `p = 7` makes the run answer `nonTorsion/7/1`; a torsion
  producer makes it answer `torsion/1` (guards).
- every `checkK5` conjunct: the honest certificates `cPA`, `c2PA`, `cPAm2`, `cAP` and the `ext` case
  pass (guards).

### 4. No unstated signatures

Every stage has stated lemmas (S1–S12). The proof pieces P1–P8 of S1 are proof-internal; their
statements are fixed at build (they involve no signed-off definition). **Open for the review:**
whether P3 (the bridge) and P4 (Lemma S′) should be stated now as Lean signatures, as ADR 0027 did
for T7/T8 (Open question 2).

### 5. Path coverage

`rischG5`: `inScope5` → `searchG5` → `stepG5` → (`checkK5` | `checkTor5` | none) → answer or
`noCertificate`. Every branch is a stated statement's case (S6, S7). End-to-end path tests: the run on
`iPA` (non-torsion), `iZ` (torsion), and refusals (guards). **Not through ADR 0035's run**: see item 6.

### 6. Stand-ins

- **`D` is hand-supplied** in every test, not computed by `rischGC5`'s `logPartUnproved`. Before G5a's
  sign-off of completeness-free soundness this does not matter (S3 holds for any `D`); for the end-to-end
  claim, re-run with a curve where `rischGC5` refuses with `logPartUnproved D` (to be built at G5a).

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a false `nonTorsion`: `X` principal up to a multiple | `kprime5`, `checkK5_sound` |
| `X` not linearly equivalent to `m·D` | `checkK5_sound` (through `prin_sound`) |
| a point of `E` outside `A`'s disc or on another sheet | `kprime5` (`discRank5`'s `discAll`) |
| `A` a branch point, at `∞`, or of higher degree | `kprime5` (`baseOK`) |
| a bad or even prime | `kprime5` (`goodRed5`) |
| rank deficiency (a Weierstrass `Ā`) | `kprime5` (`leftInvP`) |
| a false `torsion` | `checkTor5_sound` |
| both answers on one `D` | `checkK5_checkTor5` |
| a run answer not from a passing certificate | `rischG5_src`, `rischG5_sound` |
| the padded `D` on the extended support differs from `D` | `checkK5_sound`, `checkTor5_sound` |
| the meaning vacuous (no input passes) | `checkK5_nonvacuous`, `checkTor5_nonvacuous` |
| "never stuck on flexes" false | `exists_good_prime5` |
| the run stuck at a good prime | `certificate_complete5`, `rischG5_total` (G5c, deferred) |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness)

**Spec:** `~/scratch/adr38/mutants_final.json` (copied to `notes/decisions/0038-mutants.json`): 58
mutants of `Draft.lean`, tests `prod/G5Data*.lean` + `Tests.lean`. Three runs of
`python3 scripts/mutate_common.py <spec> --root ~/scratch/wt-adr38`:

| run | tests | result | exit |
|---|---|---|---|
| 1 (`mutate.log`) | 72 guards | 38 caught, 20 unexplained survivors | 1 |
| 2 (`mutate2.log`, after adding tests for 8 survivors and recording 7 equivalent, 5 required) | 85 guards | **46 caught, 7 equivalent, 5 required, 0 unexplained** | 0 |
| 3 (`mutate_t.log`, the 5 required ones only, after the survivor searches) | 95 guards | K2, K4, B3, B4 **caught**; K1 survives | 1 (K1 not listed in that targeted spec) |

**Combined (run 2 + run 3): 50 caught, 7 argued equivalent, 1 required by a statement (K1,
structural), 0 unexplained survivors.** The final spec lists K1 as the only `required` entry.

**Caught (50):** K2–K4, K6, K8–K13, T1, T2, G1, G3–G7, D2, D3, N1–N4, A1–A3, B1, B3, B4, L1–L4, H2–H4,
W1, E1–E4, S1–S3, R1–R5.

**The survivor searches (the lead, 2026-11-17).** Each of the five "required" survivors of run 2 was
searched for an input that changes a check's outcome:

| mutant | search | result | kind |
|---|---|---|---|
| K2 (`gcd(n, deg f) = 1` dropped) | the family `y² = x⁴ + a x³ − (65 + 8a)x² + (112 + 7a)x + 1` (rational points `(0, ±1)`, `(7, ±1)`, `(1, ±7)`), `a ∈ [−6, 6]`, for `f̄` squarefree mod 7 | `a = −5`: `C_g5q`; `P − A` passes every conjunct but the gcd | **reached; caught** |
| K4 (`baseOK` dropped) | places of degree `> 1` whose witness makes `ratPt` read a point in a disc that holds a listed place: `C_g5f` with the fibre `x² − x + 7` (a `ℚ_7`-point `≡ (0, 1)`); generator `w = y − 1`, so `r = −μ₀/μ₁ = 16807/633 ≡ 0` | `C_g5fk`: base `qa6` (degree 6), `E = A`; every conjunct but `baseOK` passes | **reached; caught** |
| B3 (`pInt p x_A` dropped) | a rational place with `x_A ∉ ℤ_(7)`, `y_A` a 7-unit | `y³ = 49x² + 7`, `(1/7, 2)` (`C_g5x`, `checkSupp` passes): only `pInt x_A` refuses at `baseOK` | **reached at `baseOK`; caught**. In `checkK5` it cannot change the outcome (`goodRed5` makes `f` integral with a unit leading coefficient, so `v(f(x_A)) < 0` and `y_A` is not a unit): structural there |
| B4 (`pUnit p y_A` weakened to `pInt`) | a rational place with `7 ∣ y_A ≠ 0` | `C_g5q`'s `(1, 7)`: only the unit conjunct refuses at `baseOK` | **reached at `baseOK`; caught**. In `checkK5` structural (row `(0, n−1)` of the Taylor matrix is `y_A^{−(n−1)}`, not `p`-integral, guarded) |
| K1 (`m ≥ 1` dropped) | none possible | with `m = 0`, `checkPrin` says `X` is principal; a certificate passing the rest would contradict G5-S1 itself (N = 1) | **required (structural)**, by `checkK5_sound` |

**Argued equivalent (7):**

| mutant | reason |
|---|---|
| K5 (`checkMults s′ E`) | `checkPrin` checks `checkMults s′ (xMults E A d)`, and `xMults` keeps `E`'s shape |
| K7 (`1 ≤ d`) | `discAll` (`E ≥ 0`) and `notDA` (a positive multiplicity) give `d ≥ deg μ ≥ 1` (`checkSupp`: every `μ` irreducible) |
| G2 (`p ≠ 2`) | `p % n == 1` with `n ≥ 2` (`superF` needs `C.Valid`) already excludes `p = 2` |
| D1 (`e = 1` in `inDisc`) | a ramified finite place lies over a root of `f`, where `ys₀ ≡ 0`; `ys₀ − y_A ≡ −y_A` (a unit) is not nilpotent |
| B2 (`e = 1` in `baseOK`) | as D1: then `y_A = 0`, refused by `pUnit` |
| B5 (index bounds) | an out-of-range index gives the default witness (`μ = 0`), refused by `deg μ = 1` |
| H1 (`n·i + n + 1 ≤ j·d` → `n·i + n ≤ j·d`) | `n(i + 1) = j·d` is impossible for `gcd(n, d) = 1`, `j < n`; every caller has the gcd |

Each `equivalent` and `required` listing is a debt for the build: remove the conjunct and confirm
that the named statement's proof (or the argued reason) fails, and record it here.


### 9. Corpus reach

None claimed. No Lean entry point reaches `rischGC5` or `rischG5`. The corpus's superelliptic
torsion targets (132 entries refused for a nonzero finite residue by ADR 0019's run): 40 in this ADR's
class (genus 1, `gcd = 1`), 92 with `gcd(n, deg f) ≠ 1` (F-2). Measured with
`corpus/sup_results.json` (Commands run), not through Lean.

### 10. Non-vacuity

The meaning is realization-free (`PessTorsion` and `PrincipalRel` are about `FF C`), so no
realization quantifier needs a witness. Non-vacuity of the checks: S8, S9 (failure-site row "the
meaning vacuous").

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

| control | why it is near an honest certificate |
|---|---|
| the principal forgery `cZ` | every conjunct but the rank passes (guarded separately: `checkPrin`, `discAll`, `notDA`, `degE = 3`, `baseOK`) |
| `E` off the sheet (`P′ − 2A`) | `checkPrin` and the rank pass (guarded) |
| `E = A` | `degE = 1` passes; only `notDA` refuses (guarded) |
| a negative multiplicity with `d = 1` | `checkPrin` passes (guarded) |
| the wrong multiple (`c2PA` with `m = 1` on `P − A`) | `discRank5` passes (guarded) |
| `3P − 3A` at the flex | an honest non-torsion class; only the rank refuses (completeness boundary) |
| the bad prime 13 | a genuinely bad prime (`13 ∣ disc f`) |
| the run with `cZ` | the forgery through the provenance body |

### 13. `ImplSound` and `ImplDecides`

- G5 does not yet implement a level's questions; S3 (the integrator) will present it as the torsion
  question's implementation. **Its negative answer is checkable** (`KCert5`, re-checked by `checkK5`),
  and S3 gives `Pess`: `ImplSound` holds by S3's statement (`checkK5_sound`). No producer determines a
  negative.
- **`ImplExact`/`ImplDecides`:** owed only with a completeness claim, i.e. at G5c (S11, S12). G5a/G5b
  make none about the run (S10 is about primes).
- **`PessFaithful` controls** (ADR 0035 §13: "belong to G5's ADR"): `Pess` holds at `P − A` on `C_g5f`
  (S8's certificate, through S3) and fails at `Z − 3A` (S9's, through S4); both guarded.

### 14. Statement check in CI

At G5a's merge, `Test/Adr38Statements.lean` and its negative-control script join `fullsuite.sh` and
`ci.yml`'s trust-base self-tests step in the same merge.

## Stages, estimate, stop triggers

**Calibration.** Composition rows (assembling pieces into a statement, refinement, the run's
soundness) are **doubled** (ADR 0034 §6.1); per-piece rows are not.

**G5a (soundness):**

| piece | content | lines (guess) |
|---|---|---|
| P0 | definitions (Appendix A, verbatim) | 400 |
| P1 | `n`-th-root branch over `ℤ_p⟦t⟧` (`exists_branch_gen` with `n·y₀^{n−1}`), `ζ ∈ ℤ_p`, the sheets | 300–600 |
| P2 | sheet expansions `R → ℤ_p⟦t⟧`, integrality, reduction; `Σ_r` sheet `r` `= n·(y⁰-part)` | 600–1,200 |
| P3 | **the bridge to ADR 0029**: valuations `≥ 0` at finite places ⇒ coordinates in `ℚ[x]` (the checked maximal basis); a place passing `inDisc` with valuation `≥ k` ⇒ its `x`-norm`ᵏ` divides the sheet-0 expansion; `A`'s and `σʳA`'s places ↔ `t = 0` on the sheets | 1,500–3,000 |
| P4 | Lemma S′ (steps 2–4) | 800–1,600 |
| P5 | the residue step (step 5) | 400–800 |
| P6 | tiny-Abel discs (`discOf_hyp`), `Λ` as power sums | 300–600 |
| P7 | `taylorM`'s correctness (`powSer`), `hrank` from `leftInvP`, `log_congr`/`kernel_core` | 1,000–2,000 |
| P8 | `nilP` ⇒ conjugates in the open disc | 200–400 |
| S1 | assembly (composition ×2: 500–1,000) | 1,000–2,000 |
| S2–S7 | checker and run soundness, padding, characterization (composition ×2: 500–900) | 1,000–1,800 |
| S8, S9 | non-vacuity (`decide +kernel`) | 100–300 |
| **total** | | **7,600–14,700** |

**G5b (T20′):** `detQ = Matrix.det`, the prime, the inverse's rows (S10): **500–1,000**.

**G5c (T19′, T21′; deferred):** **10,500–21,000** (§Completeness).

**Comparison:** ADR 0027 (genus 2–3 hyperelliptic, K0–K6) estimated 12,500–25,400; its K1–K5 added
14,214 lines and K6 about 6,350.

**Stop triggers:**
- T1: a signed-off statement or definition needs a change.
- T2: P3 exceeds 3,000 lines, or needs places other than finite unramified ones (`PlaceIs` at
  ramified places or at `∞`).
- T3: Lemma S′ (P4) needs a disc at a branch point, at `∞`, or of degree `> 1` (the lead's
  exclusions).
- T4: the residue step needs a general residue theorem on `C`.
- T5: `decide +kernel` for S8/S9 exceeds 300 s or the parallel memory cap; fallback: prove the
  instances by `norm_num`/`simp` on the unfolded checks.
- T6: test memory above the parallel cap (6,144 MB; now 4.31 GiB).
- T7: a stage exceeds 1.5× its upper estimate (cumulative).
- T8: a proof needs primes `p ≢ 1 (mod n)` (`𝒪_r`) or genus `≥ 5`.
- T9: G5c starts only after its own scoping report and the lead's decision.

## Open questions for the lead

1. **G5c (T19′/T21′):** defer it (recommended: build G5a + G5b, merge, then scope G5c), or include it
   now at 10,500–21,000 lines?
2. **Proof-internal statements:** state P3 (the bridge) and P4 (Lemma S′) as Lean signatures in v2,
   for the review to check before the build (ADR 0027 style), or leave them build-internal?
3. **The integration consequence** `PessTorsion → ¬ elementary` (ADR 0035, line 512): S3's
   (integrator) or this ADR's (a G5-S13, needing Liouville's theorem on general curves and the link from
   `DPlace` residues to ADR 0029's `PlaceIs`)?
4. **`p ≡ 1 (mod n)`:** keep it (simpler proof, primes only), or drop it and use `𝒪_r` sheets?

## Follow-ups

- **F-1:** plane models (a non-superelliptic prototype first; the lead).
- **F-2:** `gcd(n, deg f) ≠ 1` (several places at `∞`): 92 of the corpus's 132 superelliptic torsion
  targets. The single-disc K′ is unchanged; the holomorphic basis and Lemma S′'s "units are constant"
  need the places at `∞`.
- **F-3:** a base point over a number field (split at `p`): for curves with no small rational
  non-branch point (Faltings).
- **F-4:** the untrusted producer for `KCert5` (`m` over `F_p`, `red_A(m·D)`, `p`-integral place
  witnesses, the `PCert`), from the prototype's GP and ADR 0029's Python.

## Commands run (2026-11-17)

All from `~/scratch/wt-adr38` (branch `adr38-g5` at `bbdc768b`, `.lake/build` seeded from
`wt-adr26-construn` and rebuilt: `lake build Risch`, 4,611 jobs, exit 0).

| command | result |
|---|---|
| `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/adr38-reserve-merge.sh` | `bbdc768b` on `main` (the reservation, docs-only) |
| `~/venvs/risch/bin/python -I prod/prod.py --g5 > prod/G5Data.lean` | exit 0 (ADR 0029's producer, `curve_data("g5f")` added in the scratch copy) |
| `~/venvs/risch/bin/python -I prod/wit.py`, `prod/tay.py` | the Bézout pair, `PC_F`; the Taylor matrices (sympy) |
| `lake env lean ~/scratch/adr38/checks.lean` | the seven Mathlib names exist |
| `lake env lean ~/scratch/adr38/Draft.lean` | compiles; 12 `sorry` warnings; no error |
| `~/venvs/risch/bin/python -I prod/prod.py --g5 g5fk g5q > prod/G5Data2.lean`; `… --g5 g5x > prod/G5Data3.lean` | exit 0 (the search curves) |
| `~/scratch/adr38/assemble.sh && /usr/bin/time lake env lean ~/scratch/adr38/All.lean` | **95 `#guard`s pass**, no error, 12 `sorry` warnings; 84.5 s, max RSS 4,516,396 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38/mutants.json --root ~/scratch/wt-adr38` (twice) and `… mutants_t.json …` | §8: runs 1–3; combined 50 caught, 7 equivalent, 1 required, 0 unexplained |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38/Draft.lean` | 13 rows, exit 0 (`failure-site check passed`) |
| corpus scan (`corpus/sup_results.json`, sympy) | 132 residue-refused entries: 40 with `gcd = 1` (genus 1), 92 with `gcd ≠ 1`; small rational base points on 3 of the 5 in-scope curves |

## Appendix A: the Lean draft (`~/scratch/adr38/Draft.lean`, verbatim; draft v1)

```lean
import Risch

/-!
# ADR 0038 draft (G5 on superelliptic curves): the single-disc Theorem K′

The torsion question on ADR 0035's cited divisor `D` (`logPartUnproved D`, `PessTorsion`), for
superelliptic curves `yⁿ = f(x)` (`gcd(n, deg f) = 1`), decided by one prime:
- **torsion:** a principal-divisor certificate for `m·D` (ADR 0029's `checkPrin`);
- **non-torsion:** `m·D ~ X = E − d·A` (ADR 0029's `checkPrin`), where `A` is a rational non-branch
  affine place, every point of `E` lies in `A`'s residue disc mod `p` (check (i): exact
  nilpotency of `x − x_A` and `y − y_A` in each place's residue algebra mod `p`), and the Taylor
  matrix of the holomorphic differentials `xⁱ dx/yʲ` at `A` has rank `d` mod `p` (check (ii): a
  left inverse over `F_p`, checked exactly over `ℚ`).

Everything a certificate carries is a witness (rule 9c): `p`, `m`, the extra fibres, `A`'s index,
`E`, the principal-divisor certificate, the Bézout pair, the left inverse. `X`'s multiplicities,
`m·D`, `d`, `x_A`, `y_A`, the Taylor matrix and the holomorphic basis are computed by the checker.

Definitions complete; statements `sorry` (draft).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly

/-! ## G5-D1: superelliptic curves (recognized from ADR 0029's `Curve`) -/

/-- **G5-D1.** `C` is `yⁿ − f(x)`: `low = [−f, 0, …, 0]`. Returns `f`. -/
def superF (C : Curve) : Option PQ :=
  if C.Valid && (C.low.drop 1).all (· == 0) then some (-(C.low.getD 0 0)) else none

/-- **G5-D1.** The genus `(n − 1)(deg f − 1)/2` (when `gcd(n, deg f) = 1`). -/
def supGenus (n d : ℕ) : ℕ := (n - 1) * (d - 1) / 2

/-- **G5-D1.** The run's scope (not the checker's): superelliptic, `gcd(n, deg f) = 1`,
`1 ≤ genus ≤ 4` (the lead's exclusion of genus `≥ 5`, 2026-11-17). -/
def inScope5 (C : Curve) : Bool :=
  match superF C with
  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ supGenus C.n f.natDegree &&
      supGenus C.n f.natDegree ≤ 4
  | none => false

/-! ## G5-D2: `p`-adic reading of rationals (exact) -/

/-- `q ∈ ℤ_(p)`. -/
def pInt (p : ℕ) (q : ℚ) : Bool := q.den % p != 0
/-- `q ∈ p·ℤ_(p)`. -/
def pZero (p : ℕ) (q : ℚ) : Bool := pInt p q && q.num % (p : ℤ) == 0
/-- `q ∈ ℤ_(p)ˣ`. -/
def pUnit (p : ℕ) (q : ℚ) : Bool := pInt p q && q.num % (p : ℤ) != 0
/-- Every coefficient of `a` is `p`-integral. -/
def polyInt (p : ℕ) (a : PQ) : Bool := (List.range (a.natDegree + 1)).all fun i => pInt p (a.coeff i)
/-- Every coefficient of `a` lies in `p·ℤ_(p)`. -/
def polyZero (p : ℕ) (a : PQ) : Bool := (List.range (a.natDegree + 1)).all fun i => pZero p (a.coeff i)

/-! ## G5-D3: good reduction -/

/-- **G5-D3.** The Bézout witness for `f̄` squarefree: `s·f + t·f′ = 1`. -/
structure GoodW where
  s : PQ
  t : PQ
deriving Inhabited

/-- **G5-D3.** `p` is an eligible prime for `yⁿ = f`: prime, odd, `p ≡ 1 (mod n)` (so `p ∤ n`
and the `n` sheets over `A`'s `x`-disc are defined over `ℤ_p`), `f`, `s`, `t` `p`-integral,
`lc f` a `p`-unit, `s·f + t·f′ = 1` (so `f̄` is squarefree of the same degree). -/
def goodRed5 (p n : ℕ) (f : PQ) (w : GoodW) : Bool :=
  decide p.Prime && p != 2 && p % n == 1 &&
  polyInt p f && polyInt p w.s && polyInt p w.t && pUnit p (f.coeff f.natDegree) &&
  w.s * f + w.t * CPolynomial.derivative f == 1

/-! ## G5-D4: the holomorphic differentials and their Taylor matrix at `A` -/

/-- **G5-D4.** The indices `(i, j)` of the holomorphic differentials `xⁱ dx / yʲ` on `yⁿ = f`,
`gcd(n, deg f) = 1`: `1 ≤ j ≤ n − 1`, `n·i ≤ j·deg f − n − 1`. There are `g` of them. -/
def holoIdx (n d : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 1)).flatMap fun j' =>
    let j := j' + 1
    (List.range (j * d + 1)).filterMap fun i => if n * i + n + 1 ≤ j * d then some (i, j) else none

/-- Truncated power series over `ℚ` (coefficient lists). -/
def sget (a : List ℚ) (k : ℕ) : ℚ := a.getD k 0
def sMul (K : ℕ) (a b : List ℚ) : List ℚ :=
  (List.range K).map fun k => ((List.range (k + 1)).map fun i => sget a i * sget b (k - i)).sum

/-- The first `K` coefficients of `f(a + t)`. -/
def shiftC (f : PQ) (a : ℚ) (K : ℕ) : List ℚ :=
  (List.range K).map fun k =>
    ((List.range (f.natDegree + 1)).map fun i =>
      if k ≤ i then f.coeff i * (Nat.choose i k : ℚ) * a ^ (i - k) else 0).sum

/-- `F^α` to `K` terms for `F₀ = 1`, from `F·s′ = α·F′·s`:
`(k + 1)·s_{k+1} = Σ_{i ≤ k} (α(i + 1) − (k − i))·F_{i+1}·s_{k−i}`. -/
def powSer (α : ℚ) (F : List ℚ) (K : ℕ) : List ℚ :=
  (List.range K).foldl (fun s k =>
    if k + 1 < K then
      s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
        (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)]
    else s) [1]

/-- **G5-D4.** Row `(i, j)` of the Taylor matrix at `A = (x_A, y_A)`, parameter `t = x − x_A`,
columns `0 … K − 1`: the coefficients of `(x_A + t)ⁱ · y_A⁻ʲ · (f(x_A + t)/f(x_A))^{−j/n}`. -/
def taylorRow (n : ℕ) (f : PQ) (xA yA : ℚ) (K : ℕ) (ij : ℕ × ℕ) : List ℚ :=
  let fA := f.eval xA
  let F := (shiftC f xA K).map (· / fA)
  let xi := shiftC (pX ^ ij.1) xA K
  sMul K xi ((powSer (-(ij.2 : ℚ) / n) F K).map (· * yA⁻¹ ^ ij.2))

/-- **G5-D4.** The `g × K` Taylor matrix (rows: `holoIdx`). -/
def taylorM (n : ℕ) (f : PQ) (xA yA : ℚ) (K : ℕ) : List (List ℚ) :=
  (holoIdx n f.natDegree).map (taylorRow n f xA yA K)

/-- **G5-D4.** `L·M ≡ I_K (mod p)` for the `K` columns of `M`: every entry of `L` and `M` is
`p`-integral and each entry of `L·M − I` lies in `p·ℤ_(p)` (so `M̄` has rank `K` over `F_p`). -/
def leftInvP (p : ℕ) (L : List (List ℚ)) (M : List (List ℚ)) (K : ℕ) : Bool :=
  L.length == K && L.all (fun r => r.length == M.length && r.all (pInt p)) &&
  M.all (fun r => r.all (pInt p)) &&
  (List.range K).all fun a => (List.range K).all fun b =>
    pZero p ((((L.getD a []).zip M).map fun lr => lr.1 * sget lr.2 b).sum - if a = b then 1 else 0)

/-- Laplace determinant over `ℚ` (G5-S10's hypothesis: `A` non-Weierstrass). -/
def detQ : List (List ℚ) → ℚ
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (if j % 2 = 0 then (1 : ℚ) else -1) * sget r j * detQ (rs.map fun row => row.eraseIdx j)).sum
termination_by M => M.length

/-- **G5-D4.** `A` is not a Weierstrass point of `C` (over `ℚ̄`): the `g × g` Taylor matrix (the
Wronskian of the holomorphic basis at `A`, up to factorials) is nonsingular. -/
def nonWeier5 (n : ℕ) (f : PQ) (xA yA : ℚ) : Bool :=
  detQ (taylorM n f xA yA (supGenus n f.natDegree)) != 0

/-! ## G5-D5: the disc check (check (i)) -/

/-- `a^k mod μ`. -/
def powMod (μ a : PQ) : ℕ → PQ
  | 0 => nred μ 1
  | k + 1 => nred μ (powMod μ a k * a)

/-- **G5-D5.** `a ∈ ℤ_(p)[z]/(μ)` is topologically nilpotent: `μ` monic and `p`-integral, `a mod μ`
`p`-integral, and `(a mod μ)^{deg μ} ≡ 0 (mod p, μ)`. Then every conjugate of `a` in `ℚ̄_p` has
norm `< 1`. -/
def nilP (p : ℕ) (μ a : PQ) : Bool :=
  μ.coeff μ.natDegree == 1 && polyInt p μ && polyInt p (nred μ a) &&
  polyZero p (powMod μ (nred μ a) μ.natDegree)

/-- **G5-D5.** The listed finite place `w` lies in `A`'s residue disc on `A`'s sheet: unramified
(`e = 1`), and `x − x_A`, `y − y_A` are topologically nilpotent at it (`α`, `ys₀` in its residue
field `ℚ[z]/(μ)`). -/
def inDisc (p : ℕ) (xA yA : ℚ) (w : PlaceW) : Bool :=
  w.e == 1 && nilP p w.μ (w.α - pC xA) && nilP p w.μ (lget w.ys 0 - pC yA)

/-- `A`'s coordinates from its witness (a rational finite place: `deg μ = 1`, root `r`). -/
def ratPt (w : PlaceW) : ℚ × ℚ :=
  let r := -(w.μ.coeff 0) / w.μ.coeff 1
  ((w.α).eval r, (lget w.ys 0).eval r)

/-! ## G5-D6: inputs, certificates, the checks -/

/-- **G5-D6.** The torsion question: ADR 0035's curve, base certificate parts, support and cited
`D` (`logPartUnproved D`). -/
structure TorInput5 where
  C : Curve
  B : OrderBasis
  mc : MaxCert
  Bi : OrderBasis
  mci : MaxCert
  s : WSupp
  D : Mults
deriving Inhabited

/-- **G5-D6.** The non-torsion certificate (witnesses only). -/
structure KCert5 where
  p : ℕ
  m : ℕ
  ext : List FibreW
  A : ℕ × ℕ
  E : Mults
  pc : PCert
  gw : GoodW
  L : List (List ℚ)
deriving Inhabited

/-- **G5-D6.** The torsion certificate: `m·D = (a)`. -/
structure TCert5 where
  m : ℕ
  ext : List FibreW
  pc : PCert
deriving Inhabited

/-- The support extended by the certificate's fibres. -/
def extS (s : WSupp) (ext : List FibreW) : WSupp := ⟨s.fins ++ ext, s.inf⟩
/-- `D` padded with zeros on the extra fibres. -/
def extD (D : Mults) (ext : List FibreW) : Mults :=
  ⟨D.fin ++ ext.map fun fw => fw.places.map fun _ => 0, D.inf⟩
/-- `k·D`. -/
def scaleM (k : ℤ) (D : Mults) : Mults := ⟨D.fin.map (·.map (k * ·)), D.inf.map (k * ·)⟩

/-- `deg E` over the finite places: `Σ mult · deg μ`. -/
def degE (s : WSupp) (E : Mults) : ℤ :=
  ((s.fins.zip E.fin).flatMap fun fm => (fm.1.places.zip fm.2).map fun wk =>
    wk.2 * (wk.1.μ.natDegree : ℤ)).sum

/-- `X = E − d·A` (multiplicities). -/
def xMults (E : Mults) (A : ℕ × ℕ) (d : ℤ) : Mults :=
  ⟨E.fin.modify A.1 (·.modify A.2 (· - d)), E.inf⟩

/-- The listed places with positive multiplicity in `E` all pass `inDisc`; every multiplicity is
`≥ 0`; `E` is zero at infinity. -/
def discAll (p : ℕ) (xA yA : ℚ) (s : WSupp) (E : Mults) : Bool :=
  E.fin.all (·.all (0 ≤ ·)) && E.inf.all (· == 0) &&
  (s.fins.zip E.fin).all fun fm => (fm.1.places.zip fm.2).all fun wk =>
    wk.2 == 0 || inDisc p xA yA wk.1

/-- `E ≠ d·A`: some place other than `A` has positive multiplicity. -/
def notDA (E : Mults) (A : ℕ × ℕ) : Bool :=
  (List.range E.fin.length).any fun i => (List.range (E.fin.getD i []).length).any fun j =>
    (i, j) != A && 0 < (E.fin.getD i []).getD j 0

/-- **G5-D6.** The base point: a listed finite rational unramified place, `y_A` a `p`-unit
(so `A` is not a branch point, mod `p` either), `x_A` `p`-integral. -/
def baseOK (p : ℕ) (s : WSupp) (A : ℕ × ℕ) : Bool :=
  A.1 < s.fins.length && A.2 < ((s.fins.getD A.1 default).places).length &&
  let w := (s.fins.getD A.1 default).places.getD A.2 default
  w.μ.natDegree == 1 && w.e == 1 && pInt p (ratPt w).1 && pUnit p (ratPt w).2

/-- **G5-D6. The non-torsion check** (the checker; no genus conjunct: the scope is the run's).
`m ≥ 1`; superelliptic with `gcd(n, deg f) = 1`; `p` eligible (G5-D3); the base point; `E ≥ 0`,
finite, every point in `A`'s disc (check (i)); `d = deg E ≥ 1` and `E ≠ d·A`; `m·D = X + (a)`
with `X = E − d·A` (ADR 0029's `checkPrin` on the extended support); the left inverse of the
Taylor matrix's `d` columns mod `p` (check (ii)). -/
def checkK5 (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS inp.s c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPt w).1
    let yA := (ratPt w).2
    let d := degE s' c.E
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p xA yA s' c.E &&
    1 ≤ d && notDA c.E c.A &&
    checkPrin inp.C inp.B inp.mc inp.Bi inp.mci s' (scaleM c.m (extD inp.D c.ext)) (xMults c.E c.A d) c.pc &&
    leftInvP c.p c.L (taylorM inp.C.n f xA yA d.toNat) d.toNat

/-- **G5-D6. The torsion check:** `m ≥ 1` and `m·D = 0 + (a)`. -/
def checkTor5 (inp : TorInput5) (c : TCert5) : Bool :=
  let s' := extS inp.s c.ext
  1 ≤ c.m &&
  checkPrin inp.C inp.B inp.mc inp.Bi inp.mci s' (scaleM c.m (extD inp.D c.ext))
    (scaleM 0 (extD inp.D c.ext)) c.pc

/-! ## G5-D7: the run (provenance bodies: `stepG5`, `searchG5`, `rischG5`) -/

/-- **G5-D7.** Bounds: primes are tried in increasing order up to `maxP`. -/
structure Bounds5 where
  maxP : ℕ
deriving Inhabited

/-- **G5-D7.** Refusals: out of scope (not superelliptic, `gcd(n, deg f) ≠ 1`, genus `0` or
`≥ 5`), or no certificate passed at any prime `≤ maxP`. -/
inductive G5Refuse
  | outOfScope
  | noCertificate (b : Bounds5)

inductive G5Result
  | nonTorsion (c : KCert5)
  | torsion (c : TCert5)
  | refused (r : G5Refuse)

/-- The producer (untrusted): per prime, a candidate certificate of either kind. -/
abbrev Prod5 := TorInput5 → ℕ → Option (KCert5 ⊕ TCert5)

/-- **G5-D7.** One prime: the producer's candidate, kept only if its check passes and its prime
is `p` (for a non-torsion certificate). -/
def stepG5 (prod : Prod5) (inp : TorInput5) (p : ℕ) : Option G5Result :=
  match prod inp p with
  | some (.inl c) => if c.p == p && checkK5 inp c then some (.nonTorsion c) else none
  | some (.inr t) => if checkTor5 inp t then some (.torsion t) else none
  | none => none

/-- **G5-D7.** The search: the first `p ≤ maxP` whose step answers. -/
def searchG5 (prod : Prod5) (inp : TorInput5) (b : Bounds5) : Option G5Result :=
  ((List.range (b.maxP + 1)).filterMap (stepG5 prod inp)).head?

/-- **G5-D7. The run.** -/
def rischG5 (prod : Prod5) (inp : TorInput5) (b : Bounds5) : G5Result :=
  if !inScope5 inp.C then .refused .outOfScope
  else match searchG5 prod inp b with
    | some r => r
    | none => .refused (.noCertificate b)

/-! ## G5-D8: the meaning -/

section Meaning

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- **G5-D8.** `nonTorsion` claims `PessTorsion` (ADR 0035's GI5-D5) of the cited `D`;
`torsion c` claims `c.m·D` principal; refusals claim nothing. -/
def G5Result.Holds : G5Result → Prop
  | .nonTorsion _ => PessTorsion inp.C inp.s inp.D
  | .torsion c => ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a
  | .refused _ => True

end Meaning

/-! ## Statements (sorry; for sign-off) -/

section Statements

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- The disc and rank part of `checkK5` (everything but `checkPrin`), with `checkSupp`. -/
def discRank5 (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS inp.s c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degE s' c.E
    checkSupp inp.C inp.B inp.mc inp.Bi inp.mci s' &&
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p (ratPt w).1 (ratPt w).2 s' c.E && 1 ≤ d && notDA c.E c.A &&
    leftInvP c.p c.L (taylorM inp.C.n f (ratPt w).1 (ratPt w).2 d.toNat) d.toNat

/-- **G5-S1 (Theorem K′, single disc, superelliptic).** If the disc and rank checks pass, no
positive multiple of `X = E − d·A` is principal. -/
theorem kprime5 (c : KCert5) (h : discRank5 inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS inp.s c.ext)
        (xMults c.E c.A (degE (extS inp.s c.ext) c.E)) P) ∧ PrincipalRel inp.C Y 0 a := by
  sorry

/-- **G5-S2.** `checkK5` contains `discRank5` (projection). -/
theorem checkK5_discRank (c : KCert5) (h : checkK5 inp c = true) : discRank5 inp c = true := by
  sorry

/-- **G5-S3 (soundness of the non-torsion certificate).** -/
theorem checkK5_sound (c : KCert5) (h : checkK5 inp c = true) : PessTorsion inp.C inp.s inp.D := by
  sorry

/-- **G5-S4 (soundness of the torsion certificate).** -/
theorem checkTor5_sound (c : TCert5) (h : checkTor5 inp c = true) :
    ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by
  sorry

/-- **G5-S5 (consistency).** The two certificates exclude each other on the same `D`. -/
theorem checkK5_checkTor5 (c : KCert5) (t : TCert5) :
    ¬ (checkK5 inp c = true ∧ checkTor5 inp t = true) := by
  sorry

/-- **G5-S6 (the run's soundness).** Every answer holds, for every producer and all bounds. -/
theorem rischG5_sound (prod : Prod5) (b : Bounds5) : (rischG5 prod inp b).Holds inp := by
  sorry

/-- **G5-S7 (where every answer comes from).** Unconditional. -/
theorem rischG5_src (prod : Prod5) (b : Bounds5) :
    (∀ c, rischG5 prod inp b = .nonTorsion c →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5 inp c = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (∀ t, rischG5 prod inp b = .torsion t →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5 inp t = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) ∧
    (rischG5 prod inp b = .refused (.noCertificate b) ↔
      inScope5 inp.C = true ∧ ∀ p ≤ b.maxP, stepG5 prod inp p = none) := by
  sorry

end Statements

/-! ## Completeness (stage G5b: T20′; stage G5c: T19′ and T21′) -/

/-- **G5-S10 (T20′: good primes where the rank check passes exist).** For a superelliptic curve in
scope, a rational affine point `A` with `y_A ≠ 0` that is not a Weierstrass point (`nonWeier5`),
and a Bézout pair over `ℚ`, there are arbitrarily large eligible primes at which `A` is integral
and non-branch and the Taylor matrix has a left inverse mod `p` for **every** `d ≤ g`. So the run
is never stuck on flexes mod `p`: they occur at finitely many primes only. -/
theorem exists_good_prime5 (C : Curve) (f : PQ) (hf : superF C = some f)
    (hs : inScope5 C = true) (xA yA : ℚ) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5 C.n f xA yA = true) (B : ℕ) :
    ∃ p, B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p xA = true ∧ pUnit p yA = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f xA yA d) d = true := by
  sorry

/-- **G5-S11 (T19′: certificate completeness at a good prime; stage G5c).** In scope, with a
listed base point `A` passing `baseOK` at an eligible prime `p` whose Taylor matrix has full rank
for every `d ≤ g` (G5-S10's conclusion): if `D` is torsion, some torsion certificate passes; if
not, some non-torsion certificate at `p` passes. -/
theorem certificate_complete5 (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]
    (hs : inScope5 inp.C = true) (f : PQ) (hf : superF inp.C = some f)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (p : ℕ) (gw : GoodW) (hp : goodRed5 p inp.C.n f gw = true) (A : ℕ × ℕ) (hA : baseOK p inp.s A = true)
    (hrk : ∀ d, 1 ≤ d → d ≤ supGenus inp.C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM inp.C.n f (ratPt ((inp.s.fins.getD A.1 default).places.getD A.2 default)).1
        (ratPt ((inp.s.fins.getD A.1 default).places.getD A.2 default)).2 d) d = true) :
    (¬ PessTorsion inp.C inp.s inp.D → ∃ t : TCert5, checkTor5 inp t = true) ∧
    (PessTorsion inp.C inp.s inp.D → ∃ c : KCert5, c.p = p ∧ checkK5 inp c = true) := by
  sorry

/-- **G5-S12 (T21′: totality, stage G5c).** In scope with such a base point, some producer and
bound make the run answer (never `noCertificate`). The producer is untrusted; this is a statement
about the checks, not about `scripts/`' producer. -/
theorem rischG5_total (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]
    (hs : inScope5 inp.C = true) (f : PQ) (hf : superF inp.C = some f)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (A : ℕ × ℕ) (hA1 : A.1 < inp.s.fins.length)
    (hA : let w := (inp.s.fins.getD A.1 default).places.getD A.2 default
      w.μ.natDegree = 1 ∧ w.e = 1 ∧ (ratPt w).2 ≠ 0 ∧ nonWeier5 inp.C.n f (ratPt w).1 (ratPt w).2 = true)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) :
    ∃ (prod : Prod5) (b : Bounds5), ∀ r, rischG5 prod inp b ≠ .refused r := by
  sorry

/-! ## Non-vacuity and `PessFaithful`'s controls (ADR 0035 §13: "belong to G5's ADR") -/

/-- **G5-S8 (non-vacuity of G5-S1/S3).** Some input and certificate pass `checkK5` (the test
curve `C_g5f`'s `P − A`; proof: `decide +kernel` on the certificate, risk S6). -/
theorem checkK5_nonvacuous : ∃ (inp : TorInput5) (c : KCert5), checkK5 inp c = true := by
  sorry

/-- **G5-S9 (non-vacuity of G5-S4).** Some input and certificate pass `checkTor5`. -/
theorem checkTor5_nonvacuous : ∃ (inp : TorInput5) (c : TCert5), checkTor5 inp c = true := by
  sorry

end Risch.G5
```

## Appendix B: the tests (`~/scratch/adr38/Tests.lean`, verbatim)

The curve data `prod/G5Data.lean`, `G5Data2.lean`, `G5Data3.lean` (generated by `prod/prod.py --g5 …`)
are not reproduced; they are appended between Appendix A and B when compiling (`assemble.sh`).

```lean
/-! # ADR 0038 tests (appended after `Draft.lean` and `prod/G5Data.lean`)

Test curve `C_g5f`: `y³ = x⁴ − 7x³ + 1` (genus 3), with `p = 7` (`7 ≡ 1 mod 3`, `f̄ = x⁴ + 1`
squarefree; `disc f = −13·4967`). `A = (0, 1)` is a **flex** (`f − 1 = x³(x − 7)`: the line `y = 1`
meets `C` at `A` three times and at `P = (7, 1)`), so `ℓ(3A) = 2` and the Taylor rank at `d = 3` is
2 (columns: `taylorM` below; the expected values were computed independently with `sympy.series`,
`prod/tay.py`). Support `S_g5f`: fibres `x` (`q01 = A`, `q0w = (0, ζ)`), `x − 7` (`q71 = P`,
`q7w = (7, ζ)`), `π = x³ + 343x² − 4949x + 17857` (`qz = Z`, the zeros of `1 + 7g`,
`g = (x − 7)/(y − 1) ∈ L(3A)`, on the line `y = 50 − 7x`; `qw6`, degree 6), and `∞`.
`π` is Eisenstein at 7: `Z`'s points lie in a ramified extension of `ℚ_7`, inside `A`'s disc. -/

namespace Risch.G5

open Risch.GC CompPoly

def fG : PQ := ofList [1, 0, 0, -7, 1]
def GW_g5f : GoodW := ⟨ofList [(1 : ℚ), (0 : ℚ), (-2352/64571 : ℚ)], ofList [(-112/64571 : ℚ), (-21545/64571 : ℚ), (-1029/64571 : ℚ), (588/64571 : ℚ)]⟩
/-- `a = 1 + 7g = (y + 7x − 50)/(y − 1)`, `div a = Z − 3A`; `a⁻¹ = (y − 1)/(y + 7x − 50)`. -/
def PC_F : PCert := ⟨[ofList [(-49 : ℚ), (7 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(-49 : ℚ), (7 : ℚ)], ofList [(-49 : ℚ), (7 : ℚ)]], [3, 1, 0], [ofList [(-2499 : ℚ), (700 : ℚ), (-49 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(2450 : ℚ), (-693 : ℚ), (49 : ℚ)], ofList [(49 : ℚ), (-7 : ℚ)]], [0, 1, 1]⟩
/-- `a = 1`. -/
def PC_1 : PCert := ⟨[1, 0, 0], [0, 0, 0], [1, 0, 0], [0, 0, 0]⟩

def mk (fin : List (List ℤ)) : Mults := ⟨fin, [0]⟩
def inpOf (D : Mults) : TorInput5 := ⟨C_g5f, B_g5f, MC_g5f, Bi_g5f, MCi_g5f, S_g5f, D⟩

-- the inputs: `P − A`, `2P − 2A`, `A − P`, `Z − 3A` (principal), `P′ − 2A`, `0`
def iPA := inpOf (mk [[-1, 0], [1, 0], [0, 0]])
def i2PA := inpOf (mk [[-2, 0], [2, 0], [0, 0]])
def iAP := inpOf (mk [[1, 0], [-1, 0], [0, 0]])
def iZ := inpOf (mk [[-3, 0], [0, 0], [1, 0]])
def iPw := inpOf (mk [[-2, 0], [0, 1], [0, 0]])
def i0 := inpOf (mk [[0, 0], [0, 0], [0, 0]])

def L1 : List (List ℚ) := [[1, 0, 0]]
def L2 : List (List ℚ) := [[1, 0, 0], [0, 0, 1]]
def L3bad : List (List ℚ) := [[1, 0, 0], [0, 0, 1], [0, 1, 0]]

/-- honest: `P − A` is not torsion (`d = 1`, `m = 1`, `X = D`, `a = 1`). -/
def cPA : KCert5 := ⟨7, 1, [], (0, 0), mk [[0, 0], [1, 0], [0, 0]], PC_1, GW_g5f, L1⟩
/-- honest: `2P − 2A` (`d = 2`: below the flex's first non-gap 3). -/
def c2PA : KCert5 := ⟨7, 1, [], (0, 0), mk [[0, 0], [2, 0], [0, 0]], PC_1, GW_g5f, L2⟩
/-- honest, `m = 2` on `P − A`: `X = 2P − 2A = 2·D`. -/
def cPAm2 : KCert5 := ⟨7, 2, [], (0, 0), mk [[0, 0], [2, 0], [0, 0]], PC_1, GW_g5f, L2⟩
/-- honest, base point `P`: `A − P` (`E = A`). -/
def cAP : KCert5 := ⟨7, 1, [], (1, 0), mk [[1, 0], [0, 0], [0, 0]], PC_1, GW_g5f, L1⟩
/-- **the principal forgery** (rule 9b): `X = Z − 3A = div(1 + 7g)`; every point of `Z` in `A`'s
disc, `μ` finite; only the rank check refuses it (rank 2 < 3 at the flex). -/
def cZ : KCert5 := ⟨7, 1, [], (0, 0), mk [[0, 0], [0, 0], [1, 0]], PC_1, GW_g5f, L3bad⟩
/-- torsion: `1·(Z − 3A) = (1 + 7g)`. -/
def tZ : TCert5 := ⟨1, [], PC_F⟩

/-! ## G5-D1, G5-D4: scope, holomorphic basis, Taylor matrix -/

#guard superF C_g5f == some fG && inScope5 C_g5f
#guard supGenus 3 4 == 3 && supGenus 2 5 == 2 && supGenus 4 3 == 3 && supGenus 3 5 == 4 && supGenus 2 11 == 5
#guard holoIdx 3 4 == [(0, 1), (0, 2), (1, 2)]
#guard holoIdx 2 5 == [(0, 1), (1, 1)]
#guard holoIdx 4 3 == [(0, 2), (0, 3), (1, 3)]
#guard holoIdx 3 5 == [(0, 1), (0, 2), (1, 2), (2, 2)]
-- `#holoIdx = genus` on a grid (gcd(n, d) = 1)
#guard ((List.range 6).flatMap fun n => (List.range 9).map fun d => (n + 2, d + 2)).all fun nd =>
  Nat.gcd nd.1 nd.2 != 1 || (holoIdx nd.1 nd.2).length == supGenus nd.1 nd.2
-- scope: genus 5 and genus 6 are out; gcd ≠ 1 is out; genus 1 is in; a non-superelliptic curve is out
#guard !inScope5 ⟨2, [ofList [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], 0]⟩
#guard !inScope5 ⟨3, [ofList [-1, 0, 0, 0, 0, 0, 0, -1], 0, 0]⟩
#guard !inScope5 ⟨3, [ofList [-1, 0, 0, -1], 0, 0]⟩
#guard inScope5 ⟨3, [ofList [-1, 0, -1], 0, 0]⟩ && inScope5 ⟨2, [ofList [-1, 0, 0, -1], 0]⟩
#guard !inScope5 ⟨3, [ofList [-1, 0, 0, 0, -1], ofList [0, 1], 0]⟩
-- the Taylor matrices (sympy.series, independently): the flex and a non-Weierstrass point
#guard taylorM 3 fG 0 1 3 == [[1, 0, 0], [1, 0, 0], [0, 1, 0]]
#guard taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 3 == [[1, 1/3, 2/9], [1, 2/3, 5/9], [0, 1, 2/3]]
#guard !nonWeier5 3 fG 0 1
#guard nonWeier5 3 (ofList [1, -1, 0, 0, 1]) 0 1
-- G5-S10's conclusion at p = 7 for y³ = x⁴ − x + 1, A = (0, 1): rank 1, 2, 3
#guard leftInvP 7 [[1, 0, 0]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 1) 1
#guard leftInvP 7 [[1, 0, -1/3], [0, 0, 1]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 2) 2
#guard leftInvP 7 [[1, 0, -1/3], [6, -6, 3], [-9, 9, -3]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 3) 3
-- ... but not at p = 3 (`L` not 3-integral; the determinant −1/9 is not a 3-unit)
#guard !leftInvP 3 [[1, 0, -1/3], [6, -6, 3], [-9, 9, -3]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 3) 3
-- at the flex: rank 2 at d = 2, no left inverse at d = 3 for any of these
#guard leftInvP 7 L2 (taylorM 3 fG 0 1 2) 2
#guard !leftInvP 7 L3bad (taylorM 3 fG 0 1 3) 3
#guard !leftInvP 7 [[1, 0, 0], [0, 0, 1], [0, 0, 0]] (taylorM 3 fG 0 1 3) 3

/-! ## G5-D2, G5-D3, G5-D5: reading rationals, good reduction, the disc check -/

#guard pInt 7 (1/3) && !pInt 7 (1/7) && pZero 7 14 && !pZero 7 (14/7) && pUnit 7 (3/5) && !pUnit 7 0
#guard goodRed5 7 3 fG GW_g5f
-- `p = 13 ≡ 1 (mod 3)` divides `disc f`: the Bézout pair is not 13-integral
#guard !goodRed5 13 3 fG GW_g5f
-- `p = 5 ≢ 1 (mod 3)`; `p = 3 ∣ n`; `p = 2`; a non-prime `49 ≡ 1 (mod 3)`
#guard !goodRed5 5 3 fG GW_g5f && !goodRed5 3 3 fG GW_g5f && !goodRed5 2 3 fG GW_g5f && !goodRed5 49 3 fG GW_g5f
-- a wrong Bézout pair
#guard !goodRed5 7 3 fG ⟨GW_g5f.s, GW_g5f.t + 1⟩
-- the disc check on each listed place (fibres x, x − 7, π)
#guard (S_g5f.fins.map fun fw => fw.places.map (inDisc 7 0 1)) == [[true, false], [true, false], [true, false]]
-- `P` is not in `A`'s disc mod 13, 5; `Z` (Eisenstein, ramified points) is in it mod 7
#guard !inDisc 13 0 1 PW_g5f_q71 && !inDisc 5 0 1 PW_g5f_q71 && inDisc 7 0 1 PW_g5f_qz
-- nilP: a non-monic μ; a non-integral residue
#guard !nilP 7 (ofList [0, 2]) pX && !nilP 7 pX (pC (1/7)) && nilP 7 (ofList [-7, 0, 1]) pX && !nilP 7 (ofList [-1, 0, 1]) pX
#guard baseOK 7 S_g5f (0, 0) && baseOK 7 S_g5f (1, 0) && !baseOK 7 S_g5f (0, 1) && !baseOK 7 S_g5f (2, 0)
#guard ratPt PW_g5f_q01 == (0, 1) && ratPt PW_g5f_q71 == (7, 1)

/-! ## G5-D6: the checks (honest certificates) -/

#guard checkK5 iPA cPA
#guard checkK5 i2PA c2PA
#guard checkK5 iPA cPAm2
#guard checkK5 iAP cAP
#guard checkTor5 iZ tZ
#guard discRank5 iPA cPA && discRank5 i2PA c2PA

/-! ## Controls (each refused for its own reason; item 12) -/

-- **the principal forgery** `Z − 3A`: refused, and only by the rank check
#guard !checkK5 iZ cZ
#guard checkPrin C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f S_g5f (scaleM 1 iZ.D) (xMults cZ.E cZ.A 3) PC_1
#guard discAll 7 0 1 S_g5f cZ.E && notDA cZ.E cZ.A && degE S_g5f cZ.E == 3 && baseOK 7 S_g5f (0, 0)
-- `3P − 3A` (non-torsion, by cPA): honest, but refused at the flex (the completeness boundary)
#guard !checkK5 (inpOf (mk [[-3, 0], [3, 0], [0, 0]])) ⟨7, 1, [], (0, 0), mk [[0, 0], [3, 0], [0, 0]], PC_1, GW_g5f, L3bad⟩
-- `m = 0`
#guard !checkK5 iPA { cPA with m := 0 }
-- the wrong multiple: `X = 2P − 2A` against `D = P − A` with `m = 1` (checkPrin only)
#guard !checkK5 iPA { c2PA with m := 1 } && discRank5 iPA { c2PA with m := 1 }
-- a bad prime (13 ∣ disc f); a wrong Bézout pair
#guard !checkK5 iPA { cPA with p := 13 } && !checkK5 iPA { cPA with gw := ⟨GW_g5f.s, GW_g5f.t + 1⟩ }
-- the base point at a degree-2 place
#guard !checkK5 iPw { cPA with A := (0, 1), E := mk [[0, 0], [0, 1], [0, 0]] }
-- `E` at `P′ = (7, ζ)` (degree 2, off `A`'s sheet): `X = P′ − 2A = D`, `a = 1`, rank 2: only `inDisc`
#guard !checkK5 iPw ⟨7, 1, [], (0, 0), mk [[0, 0], [0, 1], [0, 0]], PC_1, GW_g5f, L2⟩
#guard checkPrin C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f S_g5f (scaleM 1 iPw.D) (xMults (mk [[0, 0], [0, 1], [0, 0]]) (0, 0) 2) PC_1
#guard leftInvP 7 L2 (taylorM 3 fG 0 1 2) 2
-- `E = 0` (`X = 0`): refused by `1 ≤ d`
#guard !checkK5 i0 ⟨7, 1, [], (0, 0), mk [[0, 0], [0, 0], [0, 0]], PC_1, GW_g5f, []⟩
-- `E = A` (`X = A − A = 0`): refused by `notDA` only
#guard !checkK5 i0 ⟨7, 1, [], (0, 0), mk [[1, 0], [0, 0], [0, 0]], PC_1, GW_g5f, L1⟩
#guard !notDA (mk [[1, 0], [0, 0], [0, 0]]) (0, 0) && degE S_g5f (mk [[1, 0], [0, 0], [0, 0]]) == 1
-- `E` negative somewhere (`X = −P + 2A − A`): refused
#guard !checkK5 iAP { cAP with A := (0, 0), E := mk [[0, 0], [-1, 0], [0, 0]] }
-- `E` with a negative multiplicity and `d = 1`: `E = 2P − A`, `X = E − A = 2(P − A) = D`: only `E ≥ 0`
#guard !checkK5 i2PA ⟨7, 1, [], (0, 0), mk [[-1, 0], [2, 0], [0, 0]], PC_1, GW_g5f, L1⟩
#guard checkPrin C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f S_g5f (scaleM 1 i2PA.D) (xMults (mk [[-1, 0], [2, 0], [0, 0]]) (0, 0) 1) PC_1
-- the extra fibres: `π`'s fibre supplied by the certificate (`ext`), `D` on the base support
def iPAs : TorInput5 := ⟨C_g5f, B_g5f, MC_g5f, Bi_g5f, MCi_g5f, ⟨S_g5f.fins.take 2, S_g5f.inf⟩, ⟨[[-1, 0], [1, 0]], [0]⟩⟩
#guard checkK5 iPAs { cPA with ext := S_g5f.fins.drop 2 }
#guard checkK5 iPAs { cPA with E := ⟨[[0, 0], [1, 0]], [0]⟩, pc := ⟨[1, 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩ }
#guard !checkK5 iPAs cPA
-- `E` with a multiplicity at infinity
#guard !discAll 7 0 1 S_g5f ⟨[[0, 0], [1, 0], [0, 0]], [1]⟩
-- a malformed `E` (wrong shape)
#guard !checkK5 iPA { cPA with E := mk [[0], [1, 0], [0, 0]] }
-- the wrong left inverse
#guard !checkK5 iPA { cPA with L := [[0, 0, 1]] } && !checkK5 iPA { cPA with L := [[1, 0, 0], [0, 0, 0]] }
-- a non-superelliptic curve (`low₁ ≠ 0`) with the same certificate
#guard !checkK5 { iPA with C := ⟨3, [ofList [-1, 0, 0, 7, -1], ofList [0, 1], 0]⟩ } cPA
-- the torsion check: `m = 0`; the wrong function (`a = 1` on `Z − 3A`); `P − A` with `a = 1`
#guard !checkTor5 iZ { tZ with m := 0 } && !checkTor5 iZ { tZ with pc := PC_1 } && !checkTor5 iPA ⟨1, [], PC_1⟩
-- degenerate rows (item 2): `D = 0` is torsion (`a = 1`); a zero `PCert` (`a = 0`) is refused
#guard checkTor5 i0 ⟨1, [], PC_1⟩
#guard !checkTor5 iZ { tZ with pc := ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩ }
-- consistency (G5-S5) on the same `D`: `Z − 3A` is torsion and its non-torsion forgery fails
#guard checkTor5 iZ tZ && !checkK5 iZ cZ

/-! ## G5-D7: the run -/

def prodK (c : KCert5) (p0 : ℕ) : Prod5 := fun _ p => if p = p0 then some (.inl c) else none
def prodT (t : TCert5) : Prod5 := fun _ _ => some (.inr t)

def tag (r : G5Result) : String :=
  match r with
  | .nonTorsion c => s!"nonTorsion/{c.p}/{c.m}"
  | .torsion t => s!"torsion/{t.m}"
  | .refused .outOfScope => "outOfScope"
  | .refused (.noCertificate b) => s!"noCertificate/{b.maxP}"

#guard tag (rischG5 (prodK cPA 7) iPA ⟨10⟩) == "nonTorsion/7/1"
#guard tag (rischG5 (prodK cPA 7) iPA ⟨6⟩) == "noCertificate/6"
-- a certificate offered at the wrong prime is not taken
#guard tag (rischG5 (prodK cPA 11) iPA ⟨20⟩) == "noCertificate/20"
-- the forgery through the run
#guard tag (rischG5 (prodK cZ 7) iZ ⟨10⟩) == "noCertificate/10"
#guard tag (rischG5 (prodT tZ) iZ ⟨10⟩) == "torsion/1"
#guard tag (rischG5 (prodT tZ) iPA ⟨10⟩) == "noCertificate/10"
#guard tag (rischG5 (prodK cPA 7) { iPA with C := ⟨2, [ofList [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], 0]⟩ } ⟨10⟩) == "outOfScope"

/-! ## Survivors of the first mutation run (v1, 2026-11-17): tests that separate each conjunct -/

-- `checkTor5`'s `m ≥ 1`: with `m = 0`, `0·D = 0` holds for every `D` (T1)
#guard !checkTor5 iPA ⟨0, [], PC_1⟩
-- `goodRed5`: `f` not `p`-integral, everything else passing (G4); `lc f` not a unit (G6)
#guard !goodRed5 7 3 (ofList [1, 1/7, 0, 0, 1])
  ⟨ofList [614656/614629, -65856/614629, 7056/614629], ofList [-189/614629, -153664/614629, 16464/614629, -1764/614629]⟩
#guard !goodRed5 7 3 (ofList [1, 1, 0, 0, 7])
  ⟨ofList [1792/1765, -1344/1765, 1008/1765], ofList [-27/1765, -448/1765, 336/1765, -252/1765]⟩
-- the same pairs are Bézout pairs (so only the integrality / unit conjunct refuses)
#guard ofList [614656/614629, -65856/614629, 7056/614629] * ofList [1, 1/7, 0, 0, 1] +
  ofList [-189/614629, -153664/614629, 16464/614629, -1764/614629] * CPolynomial.derivative (ofList [1, 1/7, 0, 0, 1]) == 1
#guard ofList [1792/1765, -1344/1765, 1008/1765] * ofList [1, 1, 0, 0, 7] +
  ofList [-27/1765, -448/1765, 336/1765, -252/1765] * CPolynomial.derivative (ofList [1, 1, 0, 0, 7]) == 1
-- `nilP`: `μ` not `p`-integral (N2); `a mod μ` not `p`-integral (N3), each with `a^{deg μ} ≡ 0`
#guard !nilP 7 (ofList [-1/7, 0, 1]) (ofList [0, 7])
#guard !nilP 7 (ofList [-343, 0, 1]) (ofList [0, 1/7])
-- `leftInvP`: `L` not `p`-integral with `L·M = I` (L1); `M` not `p`-integral with `L·M = I` (L2)
#guard !leftInvP 7 [[1/7, 6/7, 0]] (taylorM 3 fG 0 1 1) 1
#guard !leftInvP 3 [[2, -1, 0], [0, 0, 1]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 2) 2
-- `shiftC` at `x_A ≠ 0` (H4): the Taylor matrix of `y³ = x⁴ − x + 1` at `(1, 1)` (sympy)
#guard shiftC (pX ^ 2) 1 3 == [1, 2, 1]
#guard taylorM 3 (ofList [1, -1, 0, 0, 1]) 1 1 3 == [[1, -1, 0], [1, -2, 1], [1, -1, -1]]

/-! ## Searches for the "required" survivors (the lead, 2026-11-17)

Data `prod/G5Data2.lean` (`prod.py --g5 g5fk g5q`): `C_g5fk` is `C_g5f` with the extra fibre
`x² − x + 7` (one place `qa6` of degree 6, its witness written in `w = y − 1`:
`μ(w) = w⁶ + 6w⁵ + 15w⁴ − 193w³ − 624w² − 633w + 16807`, `x = (w³ + 3w² + 3w − 91)/29`); `C_g5q` is
`y² = x⁴ − 5x³ − 25x² + 77x + 1` (genus 1, `gcd(2, 4) = 2`, two rational places at `∞`; `f̄` squarefree
mod 7; rational points `(0, ±1)`, `(7, ±1)`, `(1, ±7)`). -/

def fQ : PQ := ofList [1, 77, -25, -5, 1]
def GW_q : GoodW := ⟨ofList [1509349/86509341, 100808/28836447, -119536/86509341], ofList [1103896/86509341, -265487/28836447, -112961/86509341, 29884/86509341]⟩
def PC_1q : PCert := ⟨[1, 0], [0, 0, 0], [1, 0], [0, 0, 0]⟩

-- **K2 reached**: `P − A` on `C_g5q` (`gcd(n, deg f) = 2`); every conjunct but the gcd passes
def iQ : TorInput5 := ⟨C_g5q, B_g5q, MC_g5q, Bi_g5q, MCi_g5q, S_g5q, ⟨[[-1, 0], [1, 0], [0, 0]], [0, 0]⟩⟩
def cQ : KCert5 := ⟨7, 1, [], (0, 0), ⟨[[0, 0], [1, 0], [0, 0]], [0, 0]⟩, PC_1q, GW_q, [[1]]⟩
#guard superF C_g5q == some fQ && !inScope5 C_g5q
#guard !checkK5 iQ cQ
#guard goodRed5 7 2 fQ GW_q && baseOK 7 S_g5q (0, 0) && checkMults S_g5q cQ.E && discAll 7 0 1 S_g5q cQ.E &&
  notDA cQ.E cQ.A && degE S_g5q cQ.E == 1 && leftInvP 7 [[1]] (taylorM 2 fQ 0 1 1) 1 &&
  checkPrin C_g5q B_g5q MC_g5q Bi_g5q MCi_g5q S_g5q (scaleM 1 iQ.D) (xMults cQ.E cQ.A 1) PC_1q

-- **B4 reached** (at `baseOK`): the rational place `(1, 7)`: `y_A` is 7-integral, not a unit
#guard ratPt PW_g5q_r17 == (1, 7) && !baseOK 7 S_g5q (2, 0) && baseOK 11 S_g5q (2, 0)
-- ... and structural at `checkK5`: with `7 ∣ y_A` the Taylor matrix is not 7-integral (`1/y_A`)
#guard !(taylorM 2 fQ 1 7 1).all (·.all (pInt 7))

-- **K4 reached**: base point `qa6` (degree 6); `ratPt` reads `(x_A, y_A) ≡ (0, 1) (mod 7)` from its
-- witness, `E = A = (0, 1)` lies in that disc, `D = X = A − qa6`; only `baseOK` refuses
def iK : TorInput5 := ⟨C_g5fk, B_g5fk, MC_g5fk, Bi_g5fk, MCi_g5fk, S_g5fk, ⟨[[1, 0], [0, 0], [0, 0], [-1]], [0]⟩⟩
def cK : KCert5 := ⟨7, 1, [], (3, 0), ⟨[[1, 0], [0, 0], [0, 0], [0]], [0]⟩,
  ⟨[1, 0, 0], [0, 0, 0, 0], [1, 0, 0], [0, 0, 0, 0]⟩, GW_g5f, [[17440/633, 0, 0]]⟩
#guard ratPt PW_g5fk_qa6 == (5281104259396/7355447973, 17440/633)
#guard !checkK5 iK cK && !baseOK 7 S_g5fk (3, 0)
#guard goodRed5 7 3 fG GW_g5f && checkMults S_g5fk cK.E &&
  discAll 7 (5281104259396/7355447973) (17440/633) S_g5fk cK.E && notDA cK.E cK.A && degE S_g5fk cK.E == 1 &&
  leftInvP 7 cK.L (taylorM 3 fG (5281104259396/7355447973) (17440/633) 1) 1 &&
  checkPrin C_g5fk B_g5fk MC_g5fk Bi_g5fk MCi_g5fk S_g5fk (scaleM 1 iK.D) (xMults cK.E cK.A 1) cK.pc

-- **B3 reached** (at `baseOK`): `y³ = 49x² + 7` (data `prod/G5Data3.lean`), the rational place
-- `(1/7, 2)`: `y_A` a 7-unit, `x_A` not 7-integral; only `pInt p x_A` refuses. (At `checkK5` it is
-- structural: `goodRed5` makes `f` 7-integral with a unit leading coefficient, and then
-- `v(f(x_A)) = deg f·v(x_A) < 0`, so `y_A` cannot be a unit.)
#guard checkSupp C_g5x B_g5x MC_g5x Bi_g5x MCi_g5x S_g5x
#guard ratPt PW_g5x_s12 == (1/7, 2) && !baseOK 7 S_g5x (0, 0) && pUnit 7 2 && baseOK 5 S_g5x (0, 0)

end Risch.G5
```

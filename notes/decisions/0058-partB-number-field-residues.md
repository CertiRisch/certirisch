# ADR 0058 part B: Milestone 2: number-field residues (R-B)

- **Status:** **draft v2** (2026-11-30, documentation only), for the lead's review brief. v2 answers
  the review of v1 (`notes/reviews/2026-11-28-adr58.md`; findings H-1, H-2, M-1, M-4–M-6, L-1, L-2,
  L-5, L-7, as listed in the lead's decision, part A §9c) and applies the call-site generality sweep
  to every part B text (the lead, 2026-11-30: §10). Every new statement has a Lean text, type-checked
  against `main` (Appendix A, §12); the computable definitions are machine-checked (Appendix B).
  Not signed off.
- **Route (a) is done** (part A, `0058-partA-route-a.md`: complete, `completeOn_A : CompleteOn S1
  integrateA`, merged `d996e90`). v1's route (a) texts (its §3 and A.3) are superseded and removed
  here; part B builds on `integrateA`.
- **What v2 changes in the design (each a question for the lead, §11c):**
  1. **H-1:** the rational part `g₀` with irrational residues gets its log part from the tower
     integrator's base case (`baseInt`, ADR 0011 amendment A, already signed off and built: total
     on `ℚ(x)`), as A-D2′ root-sum blocks (§3). No new integration algorithm.
  2. **M-1:** `ψᵢ` is computed by a linear system over ℚ whose coefficients need only `Kᵢ`
     arithmetic and the factorizations of each `R_j` over each `Kᵢ` that §4.2's test already makes
     (R10). No compositum, no extra factorization (§4.4). Measured (§4.4).
  3. **M-4:** the closure walk from M1-S9/S10/S10s/S11/S19/S25 prices R-B's completeness over `Kᵢ`
     at ≈ 7,000–13,200 `K` lines beyond v1's S2 subset, almost all in M1's own layer (§5). This
     triples S5's port estimate.
  4. **Sweep:** v1's (and v2's first) texts over `K` dropped hypotheses their ℚ originals carry
     (M1-S10/S10s's `hint`, `hsep`; M1-S11's `precP`), and the chain lacked "residues are roots of
     `R`" and the R-B prime. v2 states them all (§10).
- **Builds on:** ADR 0052 (A-D1–A-D6), ADR 0054 (milestone 1), ADR 0056 (F2), ADR 0057 (K0), ADR
  0043 (GI5b root sums), ADR 0011 amendment A (`baseInt`), part A (route (a), the service, Schur,
  the K-side TD-S `torsion_iff_red_bK` with A1–A3).


## 0. Resolution of the review's findings

| finding | resolution in v2 |
|---|---|
| H-1 (`g₀`'s irrational residues refused) | §3: `ratPart2` (M2-D14) from `baseInt`, blocks per `factorQ` factor of each root sum; M2-S15, M2-S15b; `solveRest2` (M2-D2c) on every branch; stage B1; failure-site and degenerate rows (§9.7, §9.2); the review's `RatPart.lean` kept as a guard (Appendix B), with v2's answer `integral` on its `1/(x² − 2)`. Its third input `i2` does **not** exercise H-1: after `red`, its rational part has rational residues (`#guard`ed) |
| H-2 (chain unstated) | §4.5: a Lean text for every link (table): M2-S21 (residues are roots), M2-S9, M2-S19K, M2-S25K (descent `Ck → Kᵢ`), M2-S16 (the "only if"), TD-S over `Kᵢ` (part A's built `torsion_iff_red_bK` at `K = Kᵢ`, its hypotheses supplied: §10), M2-S10K/S10sK (`ordRedK`), M2-S11K (`prinOfK`), M2-S12/S12a/S12b (reconstruction), M2-S17 (blocks carry the residues), M2-S18 (remainder), M2-S8a/S8b (`avgOver` linear, equivariant) |
| M-1 (`ψᵢ` may need composita) | §4.4: trace equations in `Kᵢ` arithmetic (M2-D11b–d), checked (`checkPsi`, M2-S12a) and produced (`psiOf`, M2-S12b); measured on every multi-factor corpus entry (five `[2, 3]`, one `[2, 4]`, one `[2, 2]`) and a synthetic `[6, 6]` (the corpus has none) |
| M-4 (completeness over `Kᵢ` unplaced) | §5: the walk (sub-agent spike, report quoted); stage B3 priced from it |
| M-5 (`resDivNF`'s `P` free) | `resField inp i` (M2-D9a) fixes `Kᵢ` from `inp`; `resDivNF F W inp i` (M2-D9) and its spec M2-S19K read it. `divBC`'s half: part A |
| M-6 (guards; `--strict-listings`) | Appendix B: `toR2` on each constructor, `resFactors` on `y/(x² − 2)` reduced and unreduced; the mutation table (§9.8) has the review's X1, X3, X4 (T1, T4, T5) caught, run with `--strict-listings` |
| L-1 (estimate total) | §6: v1's upper total was 46,400, not 46,300; v2's table re-estimates part B alone |
| L-2 (T11 ambiguous; measure R10) | §7 T11 per entry; R10 measured (§4.4, §8) |
| L-5 (sanity tests, non-vacuity) | `avgOver_rat`, `avgOver_self`, `avgOver_zero_sqrt2`, `holds2_sqrt2` (a hand-built `±√2` answer that holds), `exists_algReal` (realizations exist); proofs owed with B2 (Test/) |
| L-7 (Maschke) | M2-S11's proof plan replaced by L-7's averaging; the same averaging, with the trace form on `End_G(V)`, gives M2-S12's existence (§4.3, §4.4) |


## 1. Context

Milestone 2 = on G5's curves (`superM1`), integrands over `ℚ(x, y)` whose residues are algebraic
over ℚ (not necessarily rational), on curves with or without a rational base point; inputs over ℚ
(constant fields out, lead 2026-11-26). Part A made curves without a base point work for rational
residues (`completeOn_A : CompleteOn S1 integrateA`). Part B removes `RationalResidues`.


## 2. Scope and headline

**Scope** (M2-D1, v1's text): `S2 inp := superM1 inp.C = true ∧ inp.den ≠ 0`.
**Headline** (M2-S1): `completeOn_M2 : CompleteOn2 S2 integrateM2`, `CompleteOn2` A-D6 for A-D2′
answers (v1's texts, B.2, unchanged).

**The run** (M2-D2, v2): part A's `integrateA` with the `resRational = false` refusal removed:

```
integrateM2 inp :=
  if superM1 then if den = 0 then zeroDenominator
  else if isMonoZ (resPoly (upper (red inp))) then solveRest2 inp (red inp) []   -- H-1
  else resBranch2 inp (red inp) h                                                 -- R-B / part A
  else outOfScope
```

- `solveRest2` (M2-D2c): where `ratCert` answers (rational residues of `g₀`), milestone 1's
  `solveRest` (through `toR2`, extra blocks appended by `addBlocks`); otherwise `baseInt`'s answer
  for `g₀` (§3) and M1⁰'s linear system for the `y^{≥1}` part (unchanged: `g₀` does not enter it).
- `resBranch2` (M2-D2b, body S5's, signed off then): rational residues of the upper part → part A's
  `resBranchA` with its `ratCert` tail through `ratPart2`; irrational → R-B (§4).
- **Conservativity** (M2-S13, v1's owed text, now stated): on `S1`, `integrateM2 inp = toR2
  (integrateA inp)` (so on `S1b`, `= toR2 (integrateM1 inp)` by part A's `integrateA_eq`).
- **Still refused on `S2`:** nothing. Outside: `superM1 = false` → `outOfScope`, `den = 0` →
  `zeroDenominator`.


## 3. The rational part with irrational residues (H-1)

**The gap** (review H-1, reproduced): `solveRest` and `resBranch` end in `ratCert J`, which is
`integrateRational g₀`'s certificate and is `none` when `g₀` has irrational residues
(`needsAlgebraicExtension`); they then refuse. `1/(x² − 2)` on `y² = x³ + 1` is in `S2` and is
refused by `integrateM1` (`#guard`, Appendix B).

**Design.** `g₀ ∈ ℚ(x)` always has an elementary integral over `ℚ̄`. The repository already computes
it: ADR 0011 amendment A's **`baseInt A`** (D-E1, signed off 2026-11-20) is v1's `risch` on
`Tower.base`, which always answers `integral` (S-E1 `baseInt_check`, from
`G0F.risch_base_integral`), and its value in any realization `ev : ℚ(x) → L` with `(ev x)′ = 1` is
`ev A` (S-E2 `certVal_baseInt`). Its certificate is S14′'s: `v₀`, rational logs `(c, u)`, and root
sums `Σ_{R(α)=0} α·log S(α)` (`R ∈ ℚ[z]` squarefree by `rootOkG`'s Bézout pair, `S ∈ ℚ(x)[z]`).

- **M2-D14 `ratPart2 J`** (computed from `g₀` alone, rule 9c): `v₀`; the block `(z, [(c, u)])` of
  the rational logs; and for each root sum and each irreducible factor `μ` of its `R` (F1's
  `factorQ`, made monic), the block `(μ, [(z, S)])`, `S` as an `AElt` with `x`-denominators cleared
  (`zPolyAElt`, no gcd). Since `R` is squarefree, `Σ_{R(α)=0} = Σ_μ Σ_{μ(α)=0}`, and A-D5′ requires
  each block's `μ` monic irreducible: one block per factor.
- **M2-S15 `ratPart2_sound`:** in every realization, the blocks' `μ` are monic irreducible, every
  denominator and every `S(α)` is nonzero (`S·A − B = R·Q`, `B ≠ 0`), and `g₀ = (v₀)′ + Σ blockVal`.
- **M2-D14b `ratLd2`, M2-S15b:** `g₀ − (v₀)′ ∈ ℚ(x)`, computed; the remainder (§4.6) subtracts it,
  so the remainder's rational part is `(v₀)′`, residue-free, and `ratCert` answers on it.
- **The branches:** `solveRest2` uses `ratPart2` where `ratCert` is `none`; `resBranch2`'s tails use
  `ratLd2` in place of `rc.logs` in the remainder and `ratPart2`'s blocks in the answer.

**Example** (Appendix B): `ratPart2 (1/(x² − 2))` has the block `(z² − 1/8, [(z, ·)])`: residues
`±1/(2√2)`, i.e. `Σ_{ρ² = 1/8} ρ·log S(ρ)`; `solveRest2` answers `integral` with blocks `[z, z² − 1/8]`.
With `v₀ ≠ 0` (`g₀ = 1/(x² − 2) + 1/x²`): `v₀ = −1/x`, `ratLd2 = 1/(x² − 2)` (`#guard`s).

**Not in the corpus:** S0-ii's scan found no corpus entry whose `g₀` has irrational residues (every
`resPolyQ` there has degree 0). H-1 is a soundness-of-the-headline fix, not a coverage gain.

**Stage B1** (§6): 600–1,500 lines (the root-sum splitting over `factorQ`'s factors, `zPolyAElt`'s
value lemma, S-E2's realization map built from `AlgReal`: `Φ₀` on `Frac`).


## 4. Number-field residues (R-B)

### 4.1–4.2 The per-factor test (v1's §4.1–4.2, unchanged; the review found it correct and complete)

`R = resPoly (upper (red inp)) = Π Rᵢ` over ℚ (`resFactors`, M2-D7, monic; M2-S7c gives the
call-site facts: distinct, monic, irreducible, nonconstant, roots of `R`). For a root `ρ` of `Rᵢ`,
`π_ρ` averages over the conjugates over `ℚ(ρ)` (`avgOver`, M2-D8). The divisors
`Δ_{i,k} = Σ_P coord_k(π_{ρᵢ}(res_P))·P` are ℚ-divisors over `Kᵢ = ℚ[z]/(Rᵢ)`. **The integral is
elementary iff every `Δ_{i,k}` is torsion over `Kᵢ`** and the remainder is elementary (the review's
brief, Q1: true for every pattern of ℚ-relations tried).

### 4.3 The averaging maps: linearity, equivariance, separation (H-2 item 6, L-7)

- **M2-S8a `avgOver_add`, `avgOver_smul`:** for `ρ`, `v`, `w` algebraic, `π_ρ(v) = Tr_{M/ℚ(ρ)}(v) /
  [M : ℚ(ρ)]` for any finite `M ⊇ ℚ(ρ, v)` (transitivity of the trace), so `π_ρ` is ℚ-linear on
  `ℚ̄ ⊆ Ck`. Residues are algebraic (M2-S21), so §4.2's functionals `coord_k ∘ π_ρ` are ℚ-linear on
  `V`, and extend to `Ck →ₗ[ℚ] ℚ` (M2-S9's `λ`).
- **M2-S8b `avgOver_map`:** `π_{σρ}(σv) = σ(π_ρ(v))` for every automorphism `σ` of `Ck` (the
  minimal polynomial over `ℚ(σρ)` of `σv` is `σ` of `v`'s over `ℚ(ρ)`).
- **M2-S11 `avgOver_separates`** (v1's text; L-7's proof): let `G = Gal(Ω/ℚ)`, `Ω` the splitting
  field of `R`, `V` the ℚ-span of the roots, `E : V → V` a `G`-equivariant projection onto
  `N = ∩_ρ ker π_ρ` (Maschke: average any projection over `G`). For each root `ρ`, `E(ρ) ∈ N` is
  `H_ρ`-fixed (`E` commutes with `H_ρ`, which fixes `ρ`), so `E(ρ) = π_ρ(E(ρ)) = 0`. The roots span
  `V`, so `E = 0` and `N = 0`. T12's Frobenius reciprocity is not needed.
- **Sanity tests (L-5):** `avgOver_rat` (`π_ρ(r) = r`), `avgOver_self` (`π_ρ` fixes `ℚ(ρ)`; e.g.
  `π_{√2}(−√2) = −√2`), `avgOver_zero_sqrt2` (`π_0(√2) = 0`: not the identity).

### 4.4 The reconstruction `ψᵢ` (M-1)

**What is needed.** If every `Δ_{i,k}` is torsion, `N·m·Δ_{i,k} = div u_{i,k}` over `Kᵢ`. The log
part is `Σᵢ Σ_{Rᵢ(ρ)=0} Σ_k c_{i,k}(ρ)/(m·N)·log u_{i,k}(ρ)`, one A-D2′ block `(Rᵢ, …)` per factor,
for `c_{i,k} ∈ ℚ[z]/(Rᵢ)` such that **`E(v) := Σᵢ Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(v)) = v` on `V`**, with
`ψᵢ(w) = Σ_k c_{i,k}·coord_k(w)` (`reconE`, M2-D11). Then the residue of the log part at `P` is
`E(res_P) = res_P` (M2-S17: `ord_P u_{i,k}(ρ) = N·m·coord_k^{(ρ)}(π_ρ(res_P))` by M2-S8b and
M2-S19K).

**Existence (M2-S12, L-7's averaging).** `E` is `G`-equivariant for every choice of `ψ`, and lies in
`End_G(V)`. With the trace form `⟨A, B⟩ = tr_V(AB)`, nondegenerate on the semisimple algebra
`End_G(V)` (characteristic 0), a `B ∈ End_G(V)` orthogonal to every averaged `ψᵢ ∘ π_{ρᵢ}` has
`π_{ρᵢ} B π_{ρᵢ} = B π_{ρᵢ} = 0` (B commutes with `H_{ρᵢ}`), so `B` kills `V^{H_{ρᵢ}}` ∋ `ρᵢ` and,
equivariantly, every root: `B = 0`. So the identity is in the span: some `ψ` gives `E = id`.

**The algorithm (M2-D11b–d).** Unknowns: the matrices of `ψᵢ` (`Σ dᵢ²` rationals). Equations: for
each factor `j` with root `β_j` and each `l < d_j`, `Tr_{K_j/ℚ}(w^l·E(β_j)) = Tr_{K_j/ℚ}(w^l·β_j) =
p_{l+1}(R_j)`. These determine `E(β_j)`, because `E(β_j)` is `H_{β_j}`-fixed (equivariance), so in
`K_j`, where the trace form is nondegenerate; and `E(β) = β` on one root per factor gives it on all
(equivariance) and on `V` (the roots span). **Their coefficients need only `Kᵢ` arithmetic:**
grouping the pairs `(ρ, β)` by the factors `S_c` of `R_j` over `Kᵢ` (F2),

`Tr_{K_j/ℚ}(γ·E(β_j)) = Σᵢ Σ_c Tr_{Kᵢ/ℚ}(ψᵢ(π_c)·Tr_{S_c}(γ))`, with `π_c = −S_{c,d−1}/(d·lc S_c)`
and `Tr_{S_c}(w^l) = p_l(S_c)` (Newton, in `Kᵢ`).

So the factorizations of `R_j` over `Kᵢ` that the test makes (R10) are all it needs: **no
compositum, no factorization beyond R10.** `checkPsi` (M2-D11c) checks a candidate (shape, reduced
encodings, the equations; no gcd); `psiOf` (M2-D11d) solves by Gaussian elimination (untrusted;
checked). M2-S12a: a passing `cs` gives `E = id` on `V` (needs F2's factors irreducible and monic,
which `FactorSystem.spec` gives, and `Rᵢ` monic irreducible: M2-S7c). M2-S12b: on distinct monic
irreducible `Rᵢ`, `psiOf` answers and passes (M2-S12 makes the system consistent).

**Machine-checked (Appendix B):** `psiOf … [z² − 2, z² − 2z − 1] = some [[1/2, z/2], [0, 0]]` (the
review's `√2`, `1 + √2`: checked by hand, `E(a + b√2) = 2·(1/2)·a + 2·(1/2)·√2·b`); passing answers
on `±√2`, on `1, √2, 1 + √2`, on an `S₃` cubic, and on corpus entry 1.1.2.4:1595; negative controls
(zero maps, a wrong `ψ₁`, a short list, an over-long inner list, a non-canonical `1/2 + (z² − 2)`), the
adversarial `1/2 + z²` (its low coefficients solve the equations, which read only those, but
`cval √2` reads `5/2`: the degree check rejects it), and a reducible `z² − 1` (no answer; no `cs`
passes, `p₂ = 2 ≠ 0`).

**Measured (M-1, L-2: R10 and `ψ`).** Spike `~/scratch/adr58/v2/psi/` (`gen.py`, `E*.lean`, the
draft's algorithm; each run under the gate lock with `timeout 900`, `MemoryMax=16G`; `run2.out`).
Factors from the repository's `resPoly`/`factorQ` (`fac.out`). The corpus has **no `[6, 6]` entry**:
its multi-factor entries are the seven below (factor degrees, linear ones included; the factor `z`
is the residue `0`).

| entry | factors | largest cross pair `R_j` over `Kᵢ` (`i ≠ j`) | own-field `Rᵢ` over `Kᵢ` (max) | system | consistent | `ψ` solve | spike total (each block evaluated twice) |
|---|---|---|---|---|---|---|---|
| 1.1.2.3:271 | 2, 4, 1 | 0.21 s (quartic over `K₂`, factors `[2, 2]`) | 2.6 s (quartic) | 7×21 | yes | 0 ms | 6.1 s |
| 1.1.2.3:275 | 1, 2, 1, 2, 1 | 0.02 s | 0.02 s | 7×11 | yes | 0 ms | 0.2 s |
| 1.1.2.4:1595 | 1, 2, 3, 1 | 0.08 s | 0.25 s | 7×15 | yes | 0 ms | 0.8 s |
| 1.1.2.4:1597 | 1, 2, 3, 1 | 0.08 s | 0.50 s | 7×15 | yes | 0 ms | 1.4 s |
| 1.1.2.4:1610 | 1, 2, 3, 1 | 0.08 s | 0.43 s | 7×15 | yes | 0 ms | 1.2 s |
| 1.1.2.4:1611 | 1, 2, 3, 1 | 0.14 s | 0.36 s | 7×15 | yes | 0 ms | 1.4 s |
| 1.1.2.4:1612 | 1, 2, 3, 1 | 0.17 s | 0.79 s | 7×15 | yes | 1 ms | 2.4 s |
| synthetic `[6, 6]` (`z⁶ ± 1/27648`) | 6, 6 | 20.6 s (factors `[2, 2, 2]`) | 56.0 s | 12×72 | yes | 0 ms | 307 s |

Also single-factor entries (1.1.2.3:241 `[6, 1]`: own field 55.5 s, spike total 111 s; 1.1.2.3:247
`[3, 1]`) and the synthetic patterns `±√2`, `√2 & 1+√2`, `1 & √2 & 1+√2`, `S₃` cubic, `S₃` cubic and
`ℚ(√−23)`: all consistent. **Findings:** (1) R10's extra factorizations (cross pairs) cost at most
0.21 s on the corpus; the own-field factorizations are S0-ii's (R9), already priced. (2) The `ψ`
solve is ≤ 1 ms everywhere. (3) A `[6, 6]` entry would add ≈ 41 s of cross pairs to two own-field
factorizations of ≈ 56 s each (≈ 153 s of factorization per run; the spike's 307 s total evaluates
each block twice, once timed and once in the system); T11 (per entry, 300 s) would not fire on that
alone, but could once `ordRedK` and `prinOfK` over two sextic fields are added. (4) The spike's first run had a bug in Newton's identities (the `p₀` term included at
`m ≤ d`), which made every system with a nonzero next coefficient inconsistent; it is pinned by two
`#guard`s and mutant T17.

### 4.5 R-B's chain (H-2): one Lean text per link

As milestone 1's (M1-S9 → S25 → S12ᵇ → S10/S10s → S11), per nonlinear factor `i` and coordinate `k`:

| link | statement (Appendix A) | ℚ original | what it gives |
|---|---|---|---|
| residues are roots of `R` | **M2-S21 `res_root`** | M1-S13's argument | residues in `V` (algebraic) |
| Trager for ℚ-linear `λ` | **M2-S9 `trager_span`** (v1) | M1-S9 `trager_super` | `ord_p u = m·λ(res_p)` in `L` |
| linearity, equivariance | **M2-S8a, M2-S8b** | — | `λ = coord_k ∘ π_{τz}` is ℚ-linear on `V`, extends to `Ck` |
| the per-factor divisor | **M2-D9 `resDivNF`, M2-S19K `resDivNF_spec`** | M1-S19 `resDiv_spec` | `SuppFacts` (A2's form), `checkMults`, `degWK = 0`, and `m·coord_k(π(res_p)) = e·Δ_{i,k}(Q)` over `DOverK` |
| descent `Ck → Kᵢ` | **M2-S25K `principal_descentK`** | M1-S25 `principal_descent` | `m·Δ_{i,k}` principal over `Kᵢ` |
| the "only if", assembled | **M2-S16 `torsion_of_elementary`** | M1g-b case (b) | elementary ⇒ `Δ_{i,k}` torsion |
| TD-S over `Kᵢ` | part A's **`torsion_iff_red_bK`** at `K = Kᵢ` (built) | M1-S12ᵇ | torsion ⟺ `N·Δ` principal, `N` from the reduction |
| the order over `Kᵢ` | **M2-D13 `ordRedK`, M2-S10sK, M2-S10K** | M1-S10s, M1-S10 | `N·Δ̄` principal on the reduced curve; the search answers |
| principality over `Kᵢ` | **M2-D16 `prinOfK`, M2-S11K** | M1-S11 `prinOf_spec` | a certificate iff principal |
| the prime | **M2-D15/15b/15c, M2-S22, M2-S22a** | M1-S23ᵇ, part A's M1-S23ᵃ | a degree-1 prime of `Kᵢ` with D5's conditions, past every bound |
| `hint`, `hsep`, precision over `K` | **M2-D21–D24, M2-S23** | amendment E items 4, 6; M1-D13p | the run's prime past `boundNF` meets them |
| reconstruction | **M2-S12, M2-S12a, M2-S12b** | — (§4.4) | `E = id` on `V` |
| the blocks carry the residues | **M2-D17 `logBlocks`, M2-S17** | M1's log term (G3) | the remainder is residue-free |
| the remainder over ℚ | **M2-D18 `remBlocks`, M2-S18** | M1's `remB2`, `gVal_rem`; GI5b's `ldTrace` | its value, so M1⁰'s path decides it |
| the rational part | **M2-S15, M2-S15b** (§3) | M1g-a G1 | `g₀`'s blocks |

New definitions a statement depends on (sign-off with this ADR, bodies given now): `embRK`
(M2-D19, `embR` over `K` through `τ`), `DOverK` (M2-D20), `HintK`, `SepRedK`, `precPK`, `boundNF`,
`resField`, `reconE`/`psiAt`/`coordAt`, `checkPsi`. Bodies owed with their stage (Q3 as v1): `resDivNF`,
`ordRedK`, `prinOfK`, `logBlocks`, `remBlocks` (each read by a statement that pins its meaning:
M2-S19K, M2-S10K/S10sK, M2-S11K, M2-S17, M2-S18), `resBranch2`, `divBCK`.

### 4.6 The combination case (D1; L-6 adopted)

No base point and irrational residues: TD-S for `Δ_{i,k}` over `Kᵢ` needs a point over `Kᵢ`. Route
(a)'s point `(x₀, α)` is over `ℚ(α) = ℚ[Y]/(G)` (part A, M2-S14). TD-S runs over a compositum
`NF P'` ⊇ `Kᵢ`, `ℚ(α)` (**M2-S20 `exists_compositum`, proof only**), then descends `K' → Kᵢ`
(**M2-D12 `divBCK`, M2-S7K `principal_of_baseChangeK`**: part A's `divBC`/M2-S7 one level up). **The
run builds no compositum** (L-6): at a prime with `primeOKA` (so `Yⁿ − a` splits in `ℚ_p`: `p ≡ 1
(mod n)` and `a` an `n`-th power residue, `p ∤ na`) and a degree-1 prime of `Kᵢ` (`primeOKRBA`,
M2-D15b), the pair of `ℚ_p`-roots gives an embedding `K' → ℚ_p`, i.e. a degree-1 prime of `K'`;
the reduction is computed over `𝔽_p` from `Kᵢ`'s side. Existence (M2-S22a): Schur for a primitive
element of `Kᵢ(ζₙ, α)` (proof only). v1's R1 (relative factorization) and its rule-9c row are
dropped.

## 5. Completeness over `Kᵢ`: the closure walk (M-4)

v1's S2 subset (the 42 modules, S0-i) was rooted at route (a)'s TD-S and is built (part A S2). R-B's
`total` needs milestone 1's residue chain over `Kᵢ` as well. **Walk** (sub-agent spike, read-only,
2026-11-30, `~/scratch/adr58/v2/walk/REPORT.md`; WalkA's closure rule on `main`'s tree at
`cf61598d`): roots M1-S11 (`prinOf_spec`, `prinOf_sound`), M1-S19 (`resDiv_spec`, `degW_resDivOf`,
`resDiv_forall`), M1-S10 (`ordRed_complete`), M1-S10s (`ordRed_sound`), M1-S25
(`principal_descent`), M1-S9 (`trager_super`), and the chain lemmas of `RunNEMain` and the residue
branch's totality (`notElem_prinNone`, `primeOfB_exists`, `primeRun_spec`, `polyInt_of_witBound`,
`sepRed_of_sepBound`, `wdivFun_fibreOfN`, `precP_supportN`, `checkSuppP_resDivOf`,
`checkMults_resDivOf`, `res_unseen`, `res_unseen₀`, `elementary_iff_upper`). Controls: an empty root
list gives 0 declarations; the classifier's ℚ test and K-copy matching were each checked on known
declarations (the report's tables).

Closure 8,089 declarations; 5,174 beyond S0-i. Classified by a stricter ℚ rule than S0-i's (K0-2
made `Curve`, `FF`, `OrderBasis` generic in place, so S0-i's type test now over-flags K-clean
ports):

| class | decls | ℚ lines |
|---|---|---|
| (a) reads ℚ, no `K` version | 349 | 2,154: G5 305 (GoodPrime, RiemFrob, RiemTorsRed); factoring over ℚ through `factorSystemNF` 983; ℚ→K bridges that stay 508; the integrator's base that stays 358 |
| (b) milestone 1's own layer | 1,614 | 12,966: `ordRed` 3,358; `resDiv` and fibres 2,117; Hermite/M1⁰ 1,798 (stays over ℚ); Trager and residues 1,723; `prinOf` 1,708; descent 1,697; prime and run 565 |
| (c) has a `K` copy | 1,456 | 9,880 (25 by name, the rest generic G5.K/GC.K modules) |
| (d) no ℚ in the type | 1,456 | 8,437 |
| (e) NumField / GCInt | 299 | 1,150 |

- **Port estimate** (`K` lines = ℚ lines × 0.61–1.15): the core (G5 305 + the residue stages
  11,168) is **≈ 7,000–13,200 `K` lines**; with factoring over `Kᵢ` if needed, ≈ 7,600–14,300.
- **ADR 0057's texts:** the walk reaches K0-H2, H4, H5, H8, H9, H9′, H11–H17 (all already in S0-i's
  closure, built over `K` in part A's S2, except H2: no `hom_polyK`). It reaches **neither H1, H3,
  H6, H10a–d nor G1–G10** (G8, G10 included): milestone 1's checked support comes from its own
  `checkSuppP_resDivOf` (fibre modules, class (b)), not H6. So the review's guess (H6, H1–H3, G8)
  does not match the dependency graph; the cost sits in M1-S19's 2,117 lines and the factoring
  family. H6's `K` version is built anyway (`G5.K.exists_checked_of_resMapK`).
- **Caveats** (the report's): `K` copies matched by name; the M1 → M2 match finds none by
  construction (part A's names are prefixed); class (b) assigned by module; the ratio was measured
  on G5/GC ports, not on M1-style code; the closure includes everything the ℚ proofs use.


## 6. Stages and estimate (L-1)

v1's table had an upper total of 46,400 (not 46,300: L-1). Part A (v1's S1–S3) is built: 9,121
lines in `Risch/AlgC/M2/` for S3, against 7,300–19,300. Part B's stages:

| stage | content | estimate (lines) | basis |
|---|---|---|---|
| **B0** | this ADR (statements, checklist) | docs | — |
| **B1** | H-1: `ratPart2`, `zPolyAElt`, `ratLd2`, `solveRest2`, `addBlocks`, M2-S15/S15b, A-D2′ (B.2: M2-S0, S0b, `holds2_sqrt2`, `exists_algReal`) | 600–1,500 | `baseInt` built; GI5b's `Run` files as size reference (1,493 lines for root sums with a trace); unverified |
| **B2** | the averaging maps and the reconstruction: M2-S8a/b, S11 (L-7), S12, S12a/b, sanity tests; `checkPsi`/`psiOf` (written: Appendix A) | 1,500–3,500 | Mathlib's trace and Galois API; my estimate, unverified |
| **B3** | the residue chain over `Kᵢ`: M2-S21, S9, S19K + `resDivNF`, S25K, S16, `ordRedK` + S10K/S10sK, `prinOfK` + S11K, M2-D21–D24 + S23, the R-B prime M2-S22 | 7,000–13,200 (+ 600–1,130 if fibres over `Kᵢ` need F2 beyond what it does: R11) | the walk (§5) |
| **B4** | the run: `logBlocks` + M2-S17, `remBlocks` + M2-S18 (a trace, as GI5b's `ldTrace`), `resBranch2`, `integrateM2`, M2-S13, M2-S1 | 2,000–4,500 | M1's run files (`RunM1`…`RunNERem`, 1,223 lines) and part A's `Run`/`RunA` ×1.5–3 |
| **B5** | D1: M2-S20, `divBCK` + M2-S7K, M2-S7Kb, M2-S22a | 1,900–3,200 | part A's base change and descent chain (1,594 lines) ×1–1.5, plus the prime 300–800 |
| **total** | | **≈ 13,000–25,900** | |

**Calibration:** measured builds came in low against their upper estimates (M1g 0.34–0.5, K0-3 ≈ 0.5,
part A S3 0.47). B3 is the first estimate from a closure walk of M1-style code.


## 7. Stop triggers (each stops for the lead)

- **T1, T6, T8, T10:** as v1 (T6: a stage's lines exceed 1.5× its upper estimate).
- **T7 (a statement false or short of a hypothesis):** any signed text of this ADR or ADR 0057's
  deferred texts; in particular any K-side text found to need a hypothesis its ℚ original has (the
  sweep's lesson, §10).
- **T11 (R-B's cost; L-2, now per entry):** on a corpus entry, one factorization of some `R_j` over
  some `Kᵢ` exceeds 300 s, or one entry's whole run (all factorizations, `ψ`, every factor's
  `ordRedK`/`prinOfK`) exceeds 300 s.
- **T12 (§4.3–4.4):** M2-S11's averaging, M2-S12's trace-form argument or M2-S12a's trace identity
  needs more than its text.
- **T13 (new, R11):** the fibres of `resDivNF`'s support over `Kᵢ` need residue fields that F2 (simple
  extensions of ℚ, `resNF`'s primitive-element shift) cannot represent.
- **M2-specific (v0's):** a corpus residue factor of degree > 8 (none; the largest is 6).


## 8. Risks

- **R2 Performance over `NF P`** (v1): known debt 15's 493 s `ordRed` worst case, now per factor.
- **R7 Answer-type change** (v1): A-D2′ beside A-D2 (Q2, v1).
- **R8 Memory headroom** (v1).
- **R9 F2 on degree-6 fields** (v1): own-field sextics 55–56 s in this run (S0-ii: median 88.7 s).
- **R10 R-B's extra factorizations: measured** (§4.4): ≤ 0.21 s on the corpus; ≈ 20.6 s per cross
  pair on a synthetic `[6, 6]`.
- **R11 (new) Residue fields over `Kᵢ`.** The places of `C ⊗ Kᵢ` over a fibre have residue fields
  `Kᵢ[t]/(μ)`, relative extensions; milestone 1 represents fibres' residue fields as absolute number
  fields by Trager's shift (`resNF`, `FibreDefs.lean:97`). The same is planned over `Kᵢ` (norm from
  `Kᵢ[t]` to `ℚ[t]`, then F2); T13 watches it.
- **R12 (new) The walk's matching.** By name; class (b) by module (§5 caveats). The estimate could move
  by the 9,880 lines of class (c) if some of them are not generic after all.
- **R1 (v1, relative factorization) is dropped** (L-6, §4.6).


## 9. Pre-sign-off checklist (CLAUDE.md)

Run on v2's draft (`~/scratch/adr58/v2/AppA.lean`, `TestsAll.lean`; §12).

### 9.1 Rule 9c table

| input of | input | kind |
|---|---|---|
| `integrateM2` | `inp` | problem data |
| H-1 | `v₀`, the logs, the root sums | computed: `baseInt (g₀)` (`risch` on `Tower.base`) |
| H-1 | the blocks' `μ` | computed: `factorQ` of each root sum's `R` |
| R-B | the factors `Rᵢ` | computed: `resFactors` (`factorQ` of `resPoly (upper (red inp))`) |
| R-B | `Kᵢ` | computed: `resField inp i` (M-5) |
| R-B | `R_j`'s factors over `Kᵢ` | computed: F2's `factorSystemNF` (certified: `FactorSystem.spec`) |
| R-B | `ψ` | computed: `psiOf`; any `cs` passing `checkPsi` is accepted (M2-S12a holds for every passing `cs`) |
| R-B | `m`, the support, the multiplicities over `Kᵢ` | computed: `resDivNF F W inp i` |
| R-B | the prime | computed: `primeOfRB` on `primeOKRB`/`primeOKRBA` past `boundNF` and M1's bounds |
| R-B | `N` | computed: `ordRedK` at the service's degree-1 prime `nfAt P p` |
| R-B | `u_{i,k}` | computed: `prinOfK` (certificates checked) |
| D1 | the compositum | proof only (M2-S20); the run builds none |

No input is supplied by a producer: `integrateM2` takes none.

### 9.2 Degenerate settings (machine-checked where computable: Appendix B)

| setting | expected | check |
|---|---|---|
| `g₀` with irrational residues, upper part residue-free (`1/(x² − 2)`) | `integral` with the block `z² − 1/8` (milestone 1 refuses) | `#guard`s (and the review's `RatPart.lean`) |
| `g₀` with irrational residues and `v₀ ≠ 0` (`1/(x² − 2) + 1/x²`) | `v₀ = −1/x`, `ratLd2 = 1/(x² − 2)` | `#guard`s |
| `g₀` with rational residues (`1/x`) | `solveRest2` is milestone 1's | `#guard` |
| the review's `i2` (upper residues and `1/(x² − 2)`) | after `red`, rational part's residues rational (`ratCert` answers): not an H-1 input | `#guard`s |
| an unreduced input (`x²·y/(x⁴ − 2x²)`) | `resFactors` reads `red`: same factors as `y/(x² − 2)` | `#guard` |
| residues `±√2` in one factor | `ψ` exists (`E = id`), `Δ` uses `P − P′` | `#guard` (`psiOf`/`checkPsi`) |
| ℚ-dependent residues across factors (`√2`, `1 + √2`; `1, √2, 1 ± √2`) | `ψ = (1/2, z/2), 0`; consistent | `#guard`s |
| an `S₃` cubic (trace 0) | consistent | `#guard` |
| the residue `0` (the factor `z`, every corpus entry) | a linear factor: `π_0` is the `G`-average | the spike (all consistent) |
| a reducible `R` in `ψ`'s input | no answer; no `cs` passes | `#guard`s |
| a zero, short, over-long, or non-canonical `ψ` | rejected | `#guard`s (rule 9b: `1/2 + z²`) |
| zero residue divisor (`isMonoZ`) | `solveRest2` | `#guard` |
| every factor linear (rational residues) | `integrateM2 = toR2 ∘ integrateA` | M2-S13 (statement) |
| `π_ρ` at a rational `ρ` on an irrational `v` | not the identity (`π_0(√2) = 0`) | `avgOver_zero_sqrt2` (statement; proof B2) |

### 9.3 Honest-input controls

`1/x` on the H-1 branch is not refused (`#guard`, the review's control kept); `psiOf` answers and
passes on every consistent pattern and on corpus entry 1.1.2.4:1595; the spike's systems are
consistent on all seven multi-factor corpus entries (§4.4).

### 9.4 No unstated signatures

Every link of §4.5 has a Lean text. Owed bodies (each pinned by a statement): `resDivNF` (M2-S19K),
`ordRedK` (M2-S10K/S10sK), `prinOfK` (M2-S11K), `logBlocks` (M2-S17), `remBlocks` (M2-S18), `divBCK`
(M2-S7K, M2-S7Kb), `resBranch2` (the headline, M2-S13). Proofs inside `embRK`'s and `resField`'s bodies
(the nonzero-divisor and curve-equation facts, `2 ≤ 2`) are `sorry` in the draft.

### 9.5 Path coverage

Machine-checked now: the H-1 branch end to end (`solveRest2` answers `integral` on `1/(x² − 2)`);
`ψ` on the corpus's multi-factor factors. Owed (B4, B5): (a) a corpus entry with residues in
`ℚ(√d)` through R-B end to end, (b) a `[2, 3]` entry, (c) the combination (D1). `integrateM2` itself
cannot be `#guard`ed in the draft (`resBranch2` is `sorry`).

### 9.6 Stand-ins

None.

### 9.7 Failure-site table

| failure site | excluded by |
|---|---|
| `g₀` with irrational residues refused (review H-1) | `ratPart2_sound`, `ratLd2_val`, `ratPart2`, `solveRest2` |
| a root sum's `R` read as one block though reducible (A-D5′ needs irreducible `μ`) | `ratPart2_sound`, `ratPart2` |
| `π_ρ` applied off the algebraic numbers, or nonlinear where §4.2 uses it | `res_root`, `avgOver_add`, `avgOver_smul` |
| a per-root test where residues are ℚ-dependent (v0's slip) | `trager_span`, `avgOver_separates`, `avgOver_map` |
| `ψ` that does not reconstruct the residues | `checkPsi_sound`, `exists_recon`, `checkPsi` |
| `ψ` search fails on a valid input | `psiOf_spec`, `exists_recon` |
| `Kᵢ` chosen by the producer (M-5) | `resDivNF_spec`, `resField` |
| principality over `Ck` taken for principality over `Kᵢ` | `principal_descentK` |
| elementary integral but some `Δ_{i,k}` non-torsion claimed | `torsion_of_elementary` |
| `ordRedK` at a prime where the witnesses are not integral or the fibres collide | `ordRedK_sound`, `ordRedK_complete`, `hint_sepRed_of_boundNF`, `HintK`, `SepRedK` |
| `prinOfK` below its precision | `prinOfK_spec`, `precPK` |
| no prime with a degree-1 prime of `Kᵢ` | `exists_primeOKRB`, `exists_primeOKRBA` |
| the log blocks leave residues | `logBlocks_res` |
| the remainder computed wrongly over ℚ | `gVal_remBlocks` |
| D1: TD-S over the compositum not transferred to `Kᵢ` | `principal_of_baseChangeK`, `redEq_baseChangeK`, `exists_compositum` |
| milestone 1 / part A answers changed | `integrateM2_eq`, `toR2_holds`, `completeOn2_of_completeOn` |
| a vacuous meaning (no realization, or no answer holds) | `exists_algReal`, `holds2_sqrt2` |
| a vacuous headline | `S2`, `completeOn_M2` |

### 9.8 Mutation table

The shared harness on `~/scratch/adr58/v2/mutants.json` (29 mutants on the computable definitions;
the review's X1, X3, X4 are T1, T4, T5); output in §12.


## 10. The call-site generality sweep (the lead, 2026-11-30)

For every part B text, its hypotheses against what its callers supply. Part A's amendments: A1 (`hK
: Algebra.IsAlgebraic ℚ K`), A2 (`SuppFacts` in place of `checkSuppK … = true`), A3 (`superM1` in
B3-type bridges).

| text | hypotheses | caller(s) | supplied by |
|---|---|---|---|
| M2-S15, S15b | `superM1`, `den ≠ 0` | `solveRest2`, `resBranch2` (headline) | `S2` |
| M2-S7c `resFactors_spec` | `superM1`, `den ≠ 0`, a residue | every R-B text on `Rᵢ` | `S2`, the branch test `isMonoZ = false` |
| M2-S21 `res_root` | `S2`, `hlen` | M2-S9's `λ`, M2-S8a (algebraic residues) | `S2`; `hlen` from `red` (as M1-S9) |
| M2-S8a/b | `IsAlgebraic` of `ρ`, `v`, `w` | M2-S16, M2-S17 | M2-S21 (residues), roots of `Rᵢ ≠ 0` |
| M2-S11, S12, S12a/b | `Rᵢ` nonzero / monic irreducible / distinct | M2-S17, `resBranch2` | M2-S7c |
| M2-S19K | `S2`, `hlen`, `i` in range, `deg Rᵢ ≥ 2`, `Fact` irreducible `Kᵢ`'s modulus and `C_{Kᵢ}` | M2-S16, B3/B4 | M2-S7c with `checkIrrZ_complete`; `irreducible_baseChange_superF` |
| M2-S25K | **A1** `hK`, **A2** `SuppFacts`, `checkMults`, `degWK = 0`, `τ` | M2-S16 | `NF.isAlgebraic`; M2-S19K; an embedding `Kᵢ → Ck` (`Ck` algebraically closed) |
| TD-S (`torsion_iff_red_bK` at `Kᵢ`) | A1, A2, base point over `Kᵢ`, `goodRed5K`, `pIntK`, `pUnitK`, `leftInvPK` at a degree-1 prime | `resBranch2`'s totality | the rational base point cast; B1 (`goodRed5K_of_goodRed5`) and part A's M2-S2c/d at `K = Kᵢ`; `primeOKRB` (M2-S22) |
| M2-S10K, S10sK | A1, A2, **`HintK`, `SepRedK`** (M1-S10/S10s's `hint`, `hsep`: **added by this sweep**) | `resBranch2` | M2-S23 past `boundNF` |
| M2-S11K | A1, A2, **`precPK`** (M1-S11's `precP`: **added**) | `resBranch2` | `resDivNF`'s precision (as M1's `precP_supportN`), owed with B3 |
| M2-S17 | `checkPsi` passing, the `u`'s orders | `resBranch2` | M2-S12b; M2-S11K's certificates with M2-S19K |
| M2-S22 | `superM1`, `basePt`, Bézout `gw` | `resBranch2` | M1's |
| M2-S22a | `superM1`, `nonWeierA`, Bézout `gw` | `resBranch2` (D1) | part A's `x0A` |
| M2-S7K | `hK`, `hK'` (A1 on both fields) | D1 | `NF.isAlgebraic` |
| **M2-S7Kb** (B3 one level up) | **A3 `superM1`** | D1 | `S2` |
| M2-S13 | `S1` | — | — |

**What the sweep found (all fixed in this draft, before review):**
1. M2-S10K/S10sK lacked M1-S10/S10s's `hint` and `hsep` (amendment E items 4, 6): new `HintK`,
   `SepRedK`, and the bound that meets them (`boundNF`, M2-S23).
2. M2-S11K lacked M1-S11's precision hypothesis: new `precPK` (M1-D13p over `K`).
3. The chain lacked "residues are roots of `R`" (needed for `π_ρ`'s linearity on residues): M2-S21.
4. The chain lacked the R-B prime (TD-S over `Kᵢ` needs a degree-1 prime of `Kᵢ` with D5's
   conditions): M2-D15/15b/15c, M2-S22, M2-S22a.
5. D1's descent needs part A's B3 one level up, with A3's `superM1`: M2-S7Kb.
6. A1 and A2 are carried by every `K`-side text (M2-S25K, S10K, S10sK, S11K, S19K).
7. The `Fact` instances (`Kᵢ`'s modulus irreducible; `C_{Kᵢ}` irreducible) are dischargeable at the
   call sites (`checkIrrZ_complete`, `irreducible_baseChange_superF`), as `psiBlock` and part A do.


## 11. Decisions

### 11a. The lead's decisions on v0 and on the spikes (v1's §10a, §10b, verbatim)

#### v1 §10a. The lead's decisions on draft v0 (2026-11-26), verbatim

> ADR 0058 decisions: D1 include the combination case, built last; D2
> (A); D3 keep M1-S23 as a corollary; D4 prove the Wronskian criterion
> (build the n-row Wronskian); D5 decided by the spike, leaning R-B;
> D6 the subset route (a) needs, from the closure walk; D7 run the
> spikes now, alongside S1 (read-only, no gating). Record the decisions
> in ADR 0058; stop at S1's gate for trust-base sign-off and at the
> spikes' results.

So: `S2` includes the combination case (irrational residues on a curve without a ℚ-base point),
built last (S5's end); M1-S12 is amended by option (A), `torsion_iff_red_a` with the route-(a) prime
as a hypothesis; M1-S23 stays, as a corollary of `exists_goodRed5_a`; a1's existence is proved by the
Wronskian criterion, with an n-row Wronskian built here (Mathlib's `Polynomial.wronskian` is pairs
only, §11); the residue span (R-A or R-B) is decided by the measurement spike, leaning R-B; S2 ports
only the scope-(b) subset route (a) needs, as the K-side closure walk finds; both spikes (the closure
walk and the residue-span measurement) run now, read-only, alongside debt 21's GC S1 ("S1" there is
debt 21's stage, not this ADR's S1).

#### v1 §10b. The spikes' results and the lead's decisions on them (2026-11-27)

> Confirmed: D5 R-B; D6 the 42-module subset, with ADR 0058's S2
> estimate reduced to ~2,500–4,700 lines (flag H9′'s gap as the likely
> T7 stop). Record F2's degree-6 factorization cost (median 89 s) as a
> known S5 risk in ADR 0058 and notes/known-debt.md.

**S0-i, the `K`-side closure walk (D6).** From M1-S12ᵇ `torsion_iff_red_b` and its five G5 roots
(§5), statements and proofs, minus scope (a): 586 declarations.

| class | decls | ℚ lines | fate |
|---|---|---|---|
| G5/GC, reads ℚ, no `K` version | 188 | 4,122 | **ported in S2** (42 modules) |
| M1's own ℚ layer (`AlgC.M1.*`) | 53 | 865 | rewritten in S3 (≈ 530–1,000 `K` lines) |
| already has a `K` copy | 82 | 1,203 | reused |
| no ℚ in the type | 222 | 2,965 | reused unchanged |
| NumField certificates / GCInt helpers | 38 | 545 | replaced or rewritten |

- Largest modules to port: `PlaceWitDisc` 551, `PlaceWit` 431, `WAssembly` 344, `CompCertK` 235,
  `RedPrincipal` 221, `RedDeg` 177 (ℚ lines; `~/scratch/m2spike/port_needed_mods.tsv`).
- Signed ADR 0057 Appendix D texts reached: H5, H13, H14 (`PlaceWit`); H8, H9, H9′, H15
  (`PlaceWitDisc`). **H9′ has an unrefuted gap: if its proof needs more than its signed text, T7
  stops S2.** Not reached: K0-G8, G10, H1–H3, H6 (so the subset leaves completeness out of S2).
- Caveat: "already has a `K` copy" was matched by name; false matches could move up to ≈ 1,200 ℚ lines
  into the port (then ≈ 3,200–6,100 `K` lines).

**S0-ii, the residue span (D5).** 63 corpus entries in M1's scope with irrational residues; factor
degrees from the repository's `resPoly`/`factorQ`, splitting-field degrees from PARI/GP's
`nfsplitting` (untrusted); one F2 factorization timed per entry, capped at 300 s.

| field degree | R-B: entries, median / max | R-A: entries, median / max |
|---|---|---|
| 2 | 23, 25 ms / 38 ms | 16, 24 ms / 212 ms |
| 3 | 22, 0.35 s / 0.89 s | — |
| 4 | 1, 2.7 s | 1, 14.5 s |
| 6 | 11, 88.7 s / 221.6 s | 33, 7.7 s / 198.4 s |
| 12 | — | 1, timed out |

- R-B's field is never larger than R-A's and smaller for 26 of 63 entries (the 19 cubic and 5 mixed
  [2, 3] entries go to degree 6 under R-A; 1.1.2.3:244 to degree 12).
- Totals: R-B 1,176 s, no timeouts; R-A 1,575 s on its passing runs plus two timeouts (the degree-12
  entry, and 1.1.2.4:1618, which R-B finished in 221.6 s). R-A is slower or times out on 44 of the
  56 entries whose cost differs.
- The M2-specific stop trigger (a residue factor of degree > 8) did not fire: R-B's largest is 6.
- Not measured: whole-run times (each figure is one factorization); R-A's degree-12 entry past the
  cap. Data: `~/scratch/m2spike/compare.tsv`, `spl.out`, `f2_rb.txt`, `f2_ra.txt`.
- **F2 over degree-6 fields (median 88.7 s) is S5's performance risk** (R9; known debt 26).

So: D5 is R-B with A-D2′ (R-A's compositum only for D1's combination case); S2 ports the 188
declarations above, estimate 2,500–4,700 `K` lines.

### 11b. The lead's decision on the review (2026-11-28), verbatim (part A §9c)

> Part B v2 afterwards: H-1 (g₀'s irrational residues: design, stage,
> estimate, failure-site and degenerate rows, RatPart.lean as a guard);
> H-2 (Lean texts for every chain link: descent of principality to Kᵢ,
> TD-S over Kᵢ, ordRed and prinOf over Kᵢ, the §4.3 reconstruction,
> avgOver's ℚ-linearity and equivariance); M-1 (an algorithm for ψᵢ,
> measured on the [6, 6] and [2, 3] entries); M-4 (closure walk from
> M1-S11/S19/S10 over K, modules placed and priced); M-5 (divBC's
> defining property now; resDivNF's P fixed from inp); M-6 (guards on
> toR2 and resFactors, --strict-listings); L-1, L-2 (measure R10 now),
> L-5, and L-7 (Maschke's averaging for M2-S11 and §4.3).

And (2026-11-30): "Then part B v2, applying the call-site generality sweep to every part B text
before review."

### 11c. Questions for the lead on v2

1. **Q1 (H-1):** take `g₀`'s log part from `baseInt` (ADR 0011 amendment A's signed-off `risch` on
   `Tower.base`) as A-D2′ blocks, one per `factorQ` factor of each root sum's `R`?
2. **Q2 (M-1):** `ψ` as a checked witness (`checkPsi`, M2-S12a) with an untrusted producer (`psiOf`),
   the trace equations over `Kᵢ` (§4.4)?
3. **Q3 (M-4):** B3 re-estimated from the walk at 7,000–13,200 lines; total 13,000–25,900. Proceed
   with B1–B2 first (H-1 and the reconstruction, independent of B3)?
4. **Q4 (bodies):** sign off now the new definitions with bodies (§4.5's list); the owed bodies with
   their stages, each pinned by its statement?
5. **Q5 (the corpus has no `[6, 6]` entry):** accept the synthetic `[6, 6]` measurement (§4.4) for
   M-1's "[6, 6]"?

## 12. Compile record and appendices

**Compile** (2026-11-30): `cat AppA.lean TestsAll.lean > All.lean; lake env lean All.lean` in
`~/scratch/wt-adr58s3` (`cf61598d`; `git diff cf61598d origin/main -- Risch lakefile.toml
lake-manifest.json lean-toolchain` is empty: `main` `e1a588ab`'s code) under `MemoryMax=16G`: exit
0, no error, 45 warnings, each `declaration uses 'sorry'` (Appendix A's statements and owed bodies,
and the proofs inside `embRK`'s and `resField`'s bodies); none in Appendix B. Every `#guard` passes
(6.4 s, peak 4.8 GB). Every Mathlib and repository name of Appendix A therefore exists on the pinned
versions (rule 1).

**Failure-site table:** `python3 scripts/check_failure_sites.py <ADR> --section "9.7 Failure-site
table" --draft AppA.lean`: 18 rows ok, "failure-site check passed", exit 0.

**Mutation table** (`python3 scripts/mutate_common.py ~/scratch/adr58/v2/mutants.json
--strict-listings --memory-max 16000`, through `scripts/heavy_run.sh`), printed output:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (6.4 s, peak 5478 MB)
T1 toR2: notElementary becomes a refusal (review X1): 1 #guard failures, 0 other errors -> caught
T2 toR2: integral drops the logs: 1 #guard failures, 0 other errors -> caught
T3 toR2: the block's μ replaced by z: 1 #guard failures, 0 other errors -> caught
T4 resFactors: unreduced input (review X3): 1 #guard failures, 0 other errors -> caught
T5 resFactors: drops the last factor (review X4): 2 #guard failures, 0 other errors -> caught
T6 ratPart2: root-sum blocks dropped: 5 #guard failures, 0 other errors -> caught
T7 ratPart2: root-sum coefficient z replaced by 1: 1 #guard failures, 0 other errors -> caught
T8 ratPart2: rational logs' block dropped: 5 #guard failures, 0 other errors -> caught
T9 zPolyAElt: denominator dropped: 1 #guard failures, 0 other errors -> caught
T10 zPolyAElt: numerators not cross-multiplied: 1 #guard failures, 0 other errors -> caught
T11 ratLd2: v0' not subtracted: 1 #guard failures, 0 other errors -> caught
T12 g0Lvl: constantly 0: 9 #guard failures, 0 other errors -> caught
T13 solveRest2: ratPart2's blocks dropped: 2 #guard failures, 0 other errors -> caught
T14 solveRest2: ratCert's branch refused (conservativity): 1 #guard failures, 0 other errors -> caught
T15 solveRest2: v0 dropped: 1 #guard failures, 0 other errors -> caught
T16 addBlocks: existing blocks dropped: 1 #guard failures, 0 other errors -> caught
T17 psGen: p0 term at m <= d (the spike's bug): 8 #guard failures, 0 other errors -> caught
T18 psiBlockNF: pi's sign: 4 #guard failures, 0 other errors -> caught
T19 psiBlockNF: pi not divided by d: 1 #guard failures, 0 other errors -> caught
T20 psiBlockQ: pi's sign: 1 #guard failures, 0 other errors -> caught
T21 psiSystem: right side p_l, not p_(l+1): 8 #guard failures, 0 other errors -> caught
T22 checkPsi: degree check dropped (forgery 1/2 + z^2): 1 #guard failures, 0 other errors -> caught
T23 checkPsi: outer length check dropped: 1 #guard failures, 0 other errors -> caught
T24 checkPsi: inner length check dropped: 1 #guard failures, 0 other errors -> caught
T25 checkPsi: equations not checked: 3 #guard failures, 0 other errors -> caught
T26 solveQ: solution written at the row index: 6 #guard failures, 0 other errors -> caught
T27 psiOfVec: transposed: 1 #guard failures, 0 other errors -> caught
T28 psiVec: transposed: 1 #guard failures, 0 other errors -> caught
T29 psiBlockNF: trace of z^m dropped: 8 #guard failures, 0 other errors -> caught
summary: 29 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

History (each run recorded): the first run (`mut.out`) left six survivors: T4 (`resFactors` on the
unreduced input: `y/(x² − 2)` reduced and unreduced give the same factors; `y²/(x² − 2)` separates
them, now guarded), T12 (ill-typed as first written, compile errors, not a `#guard` failure; replaced
by "`g0Lvl` constantly `0`"), T15 (no guard read `v₀`; now guarded on `g₀ = 1/(x² − 2) + 1/x²`), T19,
T20 (only self-consistency guards reached those blocks; now exact hand-checked `ψ`: the `S₃` cubic's
`ψ(z) = 2z/3`, and `[1], [0, z/2], 0` on `1, √2, 1 + √2`), T23 (an extra trailing map was rejected
only by the outer check; now guarded). The second run left T12 (still ill-typed with a type
ascription); the third is above. Exit 0.


### Appendix A (the draft, `~/scratch/adr58/v2/AppA.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0058 part B v2, Appendix A (draft): R-B, number-field residues

Every new statement of part B v2, type-checked against `main` (proofs `sorry`: a draft, not for
`Risch/`). Namespace `Risch.AlgC.M2` (beside part A's built route (a)). Route (a) is part A's
(`integrateA`, `completeOn_A`, built); part B builds on it.

* B.1 the scope and the headline (M2-D1, M2-D2, M2-S1, M2-S13);
* B.2 the answer type A-D2′ (v1's text) and its sanity tests (L-5);
* B.3 the rational part with irrational residues (H-1): `ratPart2` from `baseInt`;
* B.4 the residue factors and the averaging maps (M2-D7, M2-D8; linearity, equivariance,
  separation; H-2 items 6, L-7);
* B.5 the reconstruction maps `ψᵢ` (M-1): `reconE`, the check `checkPsi`, the producer `psiOf`;
* B.6 the per-factor divisors over `Kᵢ` and R-B's chain (H-2): `resField`, `embRK`, `DOverK`,
  `resDivNF` (M-5: `P` fixed from `inp`), M2-S19K, M2-S9, M2-S25K, M2-S16, the order and principality
  over `Kᵢ` (M2-S10K, M2-S10sK, M2-S11K), the log blocks and the remainder (M2-S17, M2-S18);
* B.7 the combination case (D1): the compositum (proof only), relative base change and descent;
* B.8 the run.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open scoped Differential

/-! ## B.1 The scope -/

/-- **M2-D1 (v1 text). Milestone 2's scope `S₂`.** G5's curves, any residues (algebraic over ℚ:
the input is over ℚ), with or without a rational base point. A predicate on the input alone (R1). -/
def S2 (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0

/-! ## B.2 The answer type A-D2′ (v1's text, unchanged) -/

/-- **A-D2′.** `v + Σ_b Σ_{μ_b(ρ) = 0} Σ_{(c, u) ∈ b} c(ρ)·log u(ρ)`. -/
structure AlgAntider2 where
  v : AElt
  blocks : List (PQ × List (PQ × AElt))
deriving Inhabited

/-- **A-D3′.** -/
inductive AlgResult2 (inp : AlgInput) where
  | integral (a : AlgAntider2)
  | notElementary
  | refused (why : AlgRefuse)
deriving Inhabited

section Meaning

variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- A block's value: `Σ_{ρ ∈ roots μ} Σ_{(c, u)} c(ρ)·u(ρ)′/u(ρ)` in `L`. -/
noncomputable def blockVal (R : AlgReal inp Ck L) (b : PQ × List (PQ × AElt)) : L :=
  ∑ ρ ∈ rootsZ Ck b.1,
    (b.2.map fun cu => algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum

/-- **A-D5′.** -/
def AlgResult2.Holds (R : AlgReal inp Ck L) : AlgResult2 inp → Prop
  | .integral a =>
      (∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      R.kx 0 a.v.den ≠ 0 ∧
      (∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockVal R)).sum
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-- **A-S4′.** -/
theorem holds2_integral_explicit (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : (AlgResult2.integral a : AlgResult2 inp).Holds R) :
    ∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1) :=
  h.1

end Meaning

/-- **A-D6′.** -/
structure CompleteOn2 (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult2 inp) : Prop where
  sound : ∀ (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (run inp).Holds R
  total : ∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why
  refused_of_invalid : ∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why
  refused_meaning : ∀ inp why, run inp = .refused why → why.Meaning S inp

/-- Milestone 1's answers as A-D3′ answers: the single `μ` becomes one block. -/
def toR2 {inp : AlgInput} : AlgResult inp → AlgResult2 inp
  | .integral a => .integral ⟨a.v, [(a.μ, a.logs)]⟩
  | .notElementary => .notElementary
  | .refused w => .refused w

/-- **M2-S0 (v1 text).** -/
theorem toR2_holds {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (r : AlgResult inp) (hμ : ∀ a, r = .integral a → a.μ = pX) :
    (toR2 r).Holds R ↔ r.Holds R := by
  sorry

/-- **M2-S0b (v1 text).** -/
theorem completeOn2_of_completeOn (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp)
    (h : CompleteOn S run) (hμ : ∀ inp a, run inp = .integral a → a.μ = pX) :
    CompleteOn2 S (fun inp => toR2 (run inp)) := by
  sorry

/-! ### L-5: A-D5′ is not vacuous (an explicit `±√2` answer that holds) -/

/-- The input `1/(x² − 2)` on `y² = x³ + 1`: residues `±√2/4·…` of the rational part (H-1's example). -/
def inpSqrt2 : AlgInput := ⟨⟨2, [-(pX ^ 3 + 1), 0]⟩, [1], pX ^ 2 - pC 2⟩

/-- Its hand-built answer: `Σ_{ρ² = 2} (ρ/4)·log(x − ρ)`, one block over `ℚ(√2)`. -/
def ansSqrt2 : AlgAntider2 :=
  ⟨⟨[], [1]⟩, [(pX ^ 2 - pC 2, [(pC (1 / 4) * pX, ⟨[[-pX, 1]], [1]⟩)])]⟩

/-- **L-5 (new; non-vacuity of A-D5′).** The hand-built answer holds in every realization. -/
theorem holds2_sqrt2 {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inpSqrt2 Ck L) :
    (AlgResult2.integral ansSqrt2 : AlgResult2 inpSqrt2).Holds R := by
  sorry

/-- **L-5 (new; realizations exist, checklist 10).** A-D5′ quantifies over realizations; on G5's
curves they exist (A-D4's existence argument, `AlgebraicClosure` of `ℚ` and the function field of
the curve over it), so `CompleteOn2.sound` is not vacuous. -/
theorem exists_algReal (inp : AlgInput) (h : superM1 inp.C = true) :
    ∃ (Ck L : Type) (_ : Field Ck) (_ : IsAlgClosed Ck) (_ : CharZero Ck) (_ : Field L)
      (_ : Differential L) (_ : Algebra Ck L) (_ : CharZero L), Nonempty (AlgReal inp Ck L) := by
  sorry

/-! ## B.3 The rational part with irrational residues (H-1) -/

/-- `g₀ = num₀/den` at level `0` (`ℚ(x)`, `Tower.base`). -/
def g0Lvl (J : AlgInput) : Lvl 0 :=
  if h : J.den = 0 then 0 else Frac.mk (g0Fn J h)

/-- An element of `ℚ(x)` (level `0`) as `(numerator, denominator)` over `ℚ[x]`. -/
def lvl0Pair (a : Lvl 0) : PQ × PQ := ((show Frac ℚ from a).1.num, (show Frac ℚ from a).1.den)

/-- A polynomial in `z` with coefficients in `ℚ(x)` as an `AElt` (`y⁰` only): `x`-denominators
cleared by their product (no gcd). -/
def zPolyAElt (S : Poly (Lvl 0)) : AElt :=
  let cs := (List.range (S.natDegree + 1)).map fun j => lvl0Pair (S.coeff j)
  let d : PQ := (cs.map (·.2)).prod
  let nj : List PQ := (List.range cs.length).map fun j =>
    (cs.getD j (0, 1)).1 * ((cs.eraseIdx j).map (·.2)).prod
  let maxX := (nj.map (·.natDegree)).foldl max 0
  ⟨[(List.range (maxX + 1)).map fun k =>
      ((List.range nj.length).map fun j => pC ((nj.getD j 0).coeff k) * pX ^ j).sum],
    (List.range (d.natDegree + 1)).map fun k => pC (d.coeff k)⟩

/-- **M2-D14 (new; H-1). The rational part's antiderivative** from `baseInt` (ADR 0011 amendment A
D-E1: `risch` on `Tower.base`, always `integral`, S-E1): `v₀`, the block `μ = z` of its rational
logs, and one block per irreducible factor (F1's `factorQ`) of each root sum's `R` with the entry
`(z, S(z))` (`Σ_{R(α)=0} α·log S(α)` splits over `R`'s factors: `R` is squarefree). Computed
(rule 9c: from `g₀` alone). -/
def ratPart2 (J : AlgInput) : (PQ × PQ) × List (PQ × List (PQ × AElt)) :=
  let ic := Risch.Hyp.EvenPart.baseInt (g0Lvl J)
  (lvl0Pair ic.v,
    (pX, ic.logs.map fun cu => (pC cu.1, zPolyAElt (CPolynomial.C cu.2))) ::
      ic.roots.flatMap fun rs =>
        (factorQ rs.R).map fun fe =>
          (CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1, [(pX, zPolyAElt rs.S)]))

/-- `v₀` as an `AElt` (`y⁰` only, constant in `z`). -/
def ratV2 (J : AlgInput) : AElt :=
  let v0 := (ratPart2 J).1
  ⟨[(List.range (v0.1.natDegree + 1)).map fun k => pC (v0.1.coeff k)],
    (List.range (v0.2.natDegree + 1)).map fun k => pC (v0.2.coeff k)⟩

/-- **M2-D14b (new; H-1). The rational part's log-derivative part** `g₀ − v₀′ ∈ ℚ(x)`, computed
(the remainder subtracts it, so the remainder's rational part is `v₀′`, residue-free). -/
def ratLd2 (J : AlgInput) : PQ × PQ :=
  let ic := Risch.Hyp.EvenPart.baseInt (g0Lvl J)
  lvl0Pair (g0Lvl J - Tower.base.D ic.v)

/-- **M2-S15 (new; H-1, `ratPart2` is sound).** On G5's curves with `den ≠ 0`, in every realization:
every block's `μ` is monic irreducible, every denominator and every `u(ρ)` is nonzero, and
`g₀ = (v₀)′ + Σ_b blockVal b` (from S-E1 `baseInt_check`, S-E2 `certVal_baseInt`, and the root
sums' splitting over `factorQ`'s factors; `R` squarefree by `rootOkG`'s Bézout pair). -/
theorem ratPart2_sound {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) :
    (∀ b ∈ (ratPart2 J).2, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
    R.kx 0 (ratV2 J).den ≠ 0 ∧
    (∀ b ∈ (ratPart2 J).2, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
      R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
    g0Val R = (R.eval 0 (ratV2 J))′ + ((ratPart2 J).2.map (blockVal R)).sum := by
  sorry

/-- **M2-S15b (new; H-1).** `ratLd2` is the log part's value: `g₀ − (v₀)′` (its denominator nonzero
in every realization). -/
theorem ratLd2_val {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) :
    R.vx (ratLd2 J).2 ≠ 0 ∧
    R.vx (ratLd2 J).1 / R.vx (ratLd2 J).2 = g0Val R - (R.eval 0 (ratV2 J))′ := by
  sorry

/-! ## B.4 The residue factors and the averaging maps -/

/-- **M2-D7 (v1 text; M-6: guarded in Appendix B).** The residue polynomial's irreducible factors
over ℚ, monic. -/
def resFactors (inp : AlgInput) : List PQ :=
  (factorQ (resPoly (upper (red inp)))).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1

/-- **M2-S7c (new; the call-site facts for every `Rᵢ`, sweep).** On G5's curves with a residue,
the factors are monic, irreducible, pairwise distinct, nonconstant, and their roots are the roots
of the residue polynomial (`factorQ_spec`). -/
theorem resFactors_spec (inp : AlgInput) (h : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hR : isMonoZ (resPoly (upper (red inp))) = false) :
    (resFactors inp).Nodup ∧ ∀ Ri ∈ resFactors inp, (CPolynomial.toPoly Ri).Monic ∧
      Irreducible (CPolynomial.toPoly Ri) ∧ 1 ≤ Ri.natDegree ∧
      ∀ {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ : Ck),
        cval ρ Ri = 0 → cval ρ (resPoly (upper (red inp))) = 0 := by
  sorry

section Span

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **M2-D8 (v1 text). The averaging map `π_ρ`** (semantic). -/
noncomputable def avgOver (ρ v : Ck) : Ck :=
  (-((minpoly (IntermediateField.adjoin ℚ {ρ}) v).nextCoeff : Ck)) /
    ((minpoly (IntermediateField.adjoin ℚ {ρ}) v).natDegree : Ck)

/-- **M2-S8a (new; H-2 item 6: `π_ρ` is ℚ-linear on algebraic elements).** For `ρ` algebraic,
`π_ρ(v) = Tr_{M/ℚ(ρ)}(v)/[M : ℚ(ρ)]` for any finite `M ⊇ ℚ(ρ, v)`, so additive and ℚ-homogeneous. -/
theorem avgOver_add (ρ v w : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v)
    (hw : IsAlgebraic ℚ w) : avgOver ρ (v + w) = avgOver ρ v + avgOver ρ w := by
  sorry

theorem avgOver_smul (ρ v : Ck) (q : ℚ) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v) :
    avgOver ρ ((q : Ck) * v) = (q : Ck) * avgOver ρ v := by
  sorry

/-- **M2-S8b (new; H-2 item 6: equivariance `π_{σρ} ∘ σ = σ ∘ π_ρ`).** For a field automorphism
`σ` of `Ck` (it fixes ℚ), the minimal polynomial of `σ v` over `ℚ(σ ρ)` is `σ` of `v`'s over
`ℚ(ρ)`. -/
theorem avgOver_map (σ : Ck ≃+* Ck) (ρ v : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v) :
    avgOver (σ ρ) (σ v) = σ (avgOver ρ v) := by
  sorry

/-- **L-5 (new; sanity): `π_ρ` fixes rationals.** -/
theorem avgOver_rat (ρ : Ck) (r : ℚ) : avgOver ρ (r : Ck) = r := by
  sorry

/-- **L-5 (new; sanity): `π_ρ` fixes `ℚ(ρ)`** (in particular `π_{√2}(−√2) = −√2`). -/
theorem avgOver_self (ρ v : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : v ∈ IntermediateField.adjoin ℚ {ρ}) :
    avgOver ρ v = v := by
  sorry

/-- **L-5 (new; sanity, not the identity): `π_0(√2) = 0`** (the average of `±√2` over ℚ). -/
theorem avgOver_zero_sqrt2 (s : Ck) (hs : s ^ 2 = 2) : avgOver 0 s = 0 := by
  sorry

/-- **M2-S11 (v1 text; proof by L-7's averaging).** The maps `π_ρ` separate the span `V` of the
roots: let `E` be a `G`-equivariant projection onto `N = ∩ ker π_ρ` (Maschke: average a projection
over `G = Gal(Ω/ℚ)`); `E(ρ) ∈ N` is `H_ρ`-fixed, so `E(ρ) = π_ρ(E(ρ)) = 0`; the roots span `V`. -/
theorem avgOver_separates (Rs : List PQ) (hRs : ∀ R ∈ Rs, CPolynomial.toPoly R ≠ 0) (v : Ck)
    (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)))
    (h0 : ∀ R ∈ Rs, ∀ ρ ∈ rootsZ Ck R, avgOver ρ v = 0) : v = 0 := by
  sorry

/-- **M2-S10a (v1 text).** `π_ρ` lands in `ℚ(ρ)`. -/
theorem avgOver_mem (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (τ : NF P →+* Ck) (v : Ck) (hv : IsAlgebraic ℚ v) :
    ∃ a : NF P, τ a = avgOver (τ NF.gen) v := by
  sorry

/-! ## B.5 The reconstruction maps `ψᵢ` (M-1; §4.3) -/

/-- The coordinates of `w` in the basis `1, ρ, …, ρ^{d−1}` (semantic; `0` off `ℚ(ρ)`). -/
noncomputable def coordAt (d : ℕ) (ρ w : Ck) (k : ℕ) : ℚ :=
  open Classical in
  if h : ∃ a : Fin d → ℚ, w = ∑ j, (a j : Ck) * ρ ^ (j : ℕ) then
    if hk : k < d then Classical.choose h ⟨k, hk⟩ else 0
  else 0

/-- `ψ^{(ρ)}(w) = Σ_k c_k(ρ)·coord_k(w)`: `ψ`'s conjugate at the root `ρ` (`c_k ∈ ℚ[z]`). -/
noncomputable def psiAt (c : List PQ) (d : ℕ) (ρ w : Ck) : Ck :=
  ∑ k ∈ Finset.range d, cval ρ (c.getD k 0) * (coordAt d ρ w k : Ck)

/-- **M2-D11 (new; §4.3). The reconstruction** `E(v) = Σᵢ Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(v))`. -/
noncomputable def reconE (Rs : List PQ) (cs : List (List PQ)) (v : Ck) : Ck :=
  ∑ i ∈ Finset.range Rs.length,
    ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v)

/-- **M2-S12 (new; the reconstruction exists; L-7's averaging).** For distinct monic irreducible
`Rᵢ`, some `ψᵢ` make `E` the identity on the span of the roots (the trace form on `End_G(V)` is
nondegenerate: a `B ∈ End_G(V)` orthogonal to every `ψᵢ ∘ π_{ρᵢ}` kills each `V^{H_ρ}`, so each
root, so `V`). -/
theorem exists_recon (Rs : List PQ) (hnd : Rs.Nodup)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R)) :
    ∃ cs : List (List PQ), cs.length = Rs.length ∧
      (∀ i < Rs.length, (cs.getD i []).length = (Rs.getD i 0).natDegree) ∧
      ∀ v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)), reconE Rs cs v = v := by
  sorry

end Span

/-- ℚ power sums `p₀ … p_{N−1}` of a monic polynomial given by coefficients (Newton). -/
def psGen {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d N : ℕ) :
    Array R := Id.run do
  let mut p : Array R := #[]
  for m in [0:N] do
    if m = 0 then p := p.push (cast d) else
    let mut s : R := 0
    for k in [1:(min (m - 1) d) + 1] do
      s := s + a[d - k]! * p[m - k]!
    if m ≤ d then s := s + cast m * a[d - m]!
    p := p.push (-s)
  return p

/-- The trace equations' block of the pair `(i, j)` (`Rᵢ` of degree `≥ 2`, `Kᵢ = NF P`): entry
`[m·dᵢ + k][l] = Σ_c π_{c,k}·Tr_{Kᵢ/ℚ}(z^m·p_l(S_c))`, `S_c` the factors of `R_j` over `Kᵢ` (F2),
`π_c = −S_{c,d−1}/(d·lc)`. `Kᵢ` arithmetic only (no compositum). -/
def psiBlockNF (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (Ri Rj : PQ) : Array (Array ℚ) := Id.run do
  let di := Ri.natDegree
  let dj := Rj.natDegree
  let psRi := psGen id ((List.range (di + 1)).map fun k => Ri.coeff k).toArray di di
  let trQ : NF P → ℚ := fun x =>
    ((List.range di).map fun k => (if h : k < P.d then x.coord ⟨k, h⟩ else 0) * psRi[k]!).sum
  let crd : NF P → ℕ → ℚ := fun x k => if h : k < P.d then x.coord ⟨k, h⟩ else 0
  let mut blk : Array (Array ℚ) := Array.replicate (di * di) (Array.replicate dj 0)
  for fe in (F P).factor (Risch.AlgC.F2.liftQ (P := P) Rj) do
    let S := fe.1
    let d := S.natDegree
    let a : Array (NF P) := ((List.range (d + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray
    let pi := -(a[d - 1]!) * NF.ofRat ((d : ℚ)⁻¹)
    let ts := psGen NF.ofRat a d dj
    for m in [0:di] do
      for k in [0:di] do
        for l in [0:dj] do
          let v := crd pi k * trQ (NF.gen ^ m * ts[l]!)
          blk := blk.modify (m * di + k) fun row => row.modify l (· + v)
  return blk

/-- The block for a linear `Rᵢ` (`Kᵢ = ℚ`): one component, `R_j` itself. -/
def psiBlockQ (Rj : PQ) : Array (Array ℚ) :=
  let dj := Rj.natDegree
  let a := ((List.range (dj + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray
  let pi := -(a[dj - 1]!) / (dj : ℚ)
  let ts := psGen id a dj dj
  #[(List.range dj).toArray.map fun l => pi * ts[l]!]

/-- The pair `(i, j)`'s block: through F2 at `Kᵢ = ℚ[z]/(Rᵢ)` when `Rᵢ`'s irreducibility certificate
checks (`checkIrrZ`), as `resNF` does. -/
def psiBlock (F : FactorDeliverable) (Ri Rj : PQ) : Array (Array ℚ) :=
  if Ri.natDegree ≤ 1 then psiBlockQ Rj else
  if h : 2 ≤ Ri.natDegree ∧ checkIrrZ Ri (zcertOf Ri) = true then
    haveI := fact_irreducible_of_checkIrrZ Ri h.1 (zcertOf Ri) h.2
    psiBlockNF F (nfParams Ri h.1) Ri Rj
  else #[]

/-- **M2-D11b (new; M-1). The trace equations** `A·c = b` for the unknown matrices `ψᵢ` (columns
`(i, m, k)`, `ψᵢ(z^k) = Σ_m c_{i,m,k} z^m`), one row per `(j, l)`: `Tr_{K_j/ℚ}(w^l·E(β_j)) =
Tr_{K_j/ℚ}(w^l·β_j) = p_{l+1}(R_j)` (`E(β_j) ∈ K_j` by equivariance, and the trace form is
nondegenerate). -/
def psiSystem (F : FactorDeliverable) (Rs : List PQ) : Array (Array ℚ) × Array ℚ := Id.run do
  let ds := Rs.map (·.natDegree)
  let n := Rs.length
  let colOff := (List.range n).map fun i => ((ds.take i).map fun d => d * d).sum
  let nc := (ds.map fun d => d * d).sum
  let mut A : Array (Array ℚ) := #[]
  let mut b : Array ℚ := #[]
  for j in [0:n] do
    let Rj := Rs.getD j 0
    let dj := Rj.natDegree
    let ps := psGen id ((List.range (dj + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray dj (dj + 1)
    let blks := (List.range n).map fun i => psiBlock F (Rs.getD i 0) Rj
    for l in [0:dj] do
      let mut row : Array ℚ := Array.replicate nc 0
      for i in [0:n] do
        let di := ds.getD i 0
        for mk in [0:di * di] do
          row := row.set! (colOff.getD i 0 + mk) ((((blks.getD i #[])[mk]?).getD #[])[l]?.getD 0)
      A := A.push row
      b := b.push ps[l + 1]!
  return (A, b)

/-- The unknown vector as `ψᵢ`'s coefficient lists `cs[i][k] = ψᵢ(z^k) ∈ ℚ[z]`. -/
def psiOfVec (Rs : List PQ) (x : Array ℚ) : List (List PQ) :=
  let ds := Rs.map (·.natDegree)
  (List.range Rs.length).map fun i =>
    let off := ((ds.take i).map fun d => d * d).sum
    let di := ds.getD i 0
    (List.range di).map fun k =>
      ((List.range di).map fun m => pC (x.getD (off + m * di + k) 0) * pX ^ m).sum

/-- The vector of `ψᵢ`'s coefficient lists. -/
def psiVec (Rs : List PQ) (cs : List (List PQ)) : Array ℚ :=
  let ds := Rs.map (·.natDegree)
  ((List.range Rs.length).flatMap fun i =>
    let di := ds.getD i 0
    (List.range (di * di)).map fun mk => ((cs.getD i []).getD (mk % di) 0).coeff (mk / di)).toArray

/-- **M2-D11c (new; M-1). The check** (computable, no gcd): `cs` has the right shape and solves
the trace equations. -/
def checkPsi (F : FactorDeliverable) (Rs : List PQ) (cs : List (List PQ)) : Bool :=
  let sys := psiSystem F Rs
  let x := psiVec Rs cs
  cs.length == Rs.length &&
  (List.range Rs.length).all (fun i => (cs.getD i []).length == (Rs.getD i 0).natDegree &&
    (cs.getD i []).all fun c => decide (c.natDegree < (Rs.getD i 0).natDegree)) &&
  (List.range sys.1.size).all fun r =>
    ((List.range x.size).map fun c => (sys.1.getD r #[]).getD c 0 * x.getD c 0).sum == sys.2.getD r 0

/-- Gaussian elimination over ℚ: one solution of `A x = b`, if consistent (untrusted: its answer is
checked by `checkPsi`). -/
def solveQ (A : Array (Array ℚ)) (b : Array ℚ) : Option (Array ℚ) := Id.run do
  let rows := A.size
  let cols := (A.getD 0 #[]).size
  let mut M : Array (Array ℚ) := (List.range rows).toArray.map fun r => (A.getD r #[]).push (b.getD r 0)
  let mut piv : Array ℕ := #[]
  let mut r := 0
  for c in [0:cols] do
    if r < rows then
      match (List.range (rows - r)).find? (fun i => (M.getD (r + i) #[]).getD c 0 != 0) with
      | none => pure ()
      | some i =>
        let tmp := M.getD (r + i) #[]
        M := (M.set! (r + i) (M.getD r #[])).set! r tmp
        let inv := ((M.getD r #[]).getD c 0)⁻¹
        M := M.set! r ((M.getD r #[]).map (· * inv))
        for i2 in [0:rows] do
          if i2 != r then
            let f := (M.getD i2 #[]).getD c 0
            if f != 0 then
              M := M.set! i2 ((List.range (cols + 1)).toArray.map fun cc =>
                (M.getD i2 #[]).getD cc 0 - f * (M.getD r #[]).getD cc 0)
        piv := piv.push c
        r := r + 1
  if (List.range rows).any fun i => i ≥ r && (M.getD i #[]).getD cols 0 != 0 then return none
  let mut x : Array ℚ := Array.replicate cols 0
  for i in [0:r] do
    x := x.set! (piv.getD i 0) ((M.getD i #[]).getD cols 0)
  return some x

/-- **M2-D11d (new; M-1). The producer** (untrusted; `checkPsi` checks it): solve the trace
equations. -/
def psiOf (F : FactorDeliverable) (Rs : List PQ) : Option (List (List PQ)) :=
  let sys := psiSystem F Rs
  (solveQ sys.1 sys.2).map (psiOfVec Rs)

/-- **M2-S12a (new; M-1, the check is sound).** For monic irreducible `Rᵢ` and F2's deliverable
(its factors are monic irreducible over `Kᵢ` with product `R_j`: `FactorSystem.spec`), a passing
`cs` makes `E` the identity on the span of the roots (§4.3's trace argument: for `γ ∈ K_j`,
`Tr_{K_j/ℚ}(γ·E(β_j)) = Σᵢ Σ_c Tr_{Kᵢ/ℚ}(ψᵢ(π_c)·Tr_{S_c}(γ))`; `E(β_j) ∈ K_j` by M2-S8b). -/
theorem checkPsi_sound (F : FactorDeliverable) (Rs : List PQ)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R))
    (cs : List (List PQ)) (hc : checkPsi F Rs cs = true)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (v : Ck)
    (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) :
    reconE Rs cs v = v := by
  sorry

/-- **M2-S12b (new; M-1, the producer answers and passes).** For distinct monic irreducible `Rᵢ`
(M2-S7c at the call site), `psiOf` finds a `cs` that passes (M2-S12's existence makes the system
consistent; `solveQ` is complete on consistent systems). -/
theorem psiOf_spec (F : FactorDeliverable) (Rs : List PQ) (hnd : Rs.Nodup)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R)) :
    ∃ cs, psiOf F Rs = some cs ∧ checkPsi F Rs cs = true := by
  sorry

/-! ## B.6 The per-factor divisors over `Kᵢ` and R-B's chain (H-2) -/

/-- **M2-D9a (new; M-5: `Kᵢ` fixed from `inp`).** The parameters of `Kᵢ = ℚ[z]/(Rᵢ)`, `Rᵢ` the
`i`-th residue factor (`resFactors inp`), for `deg Rᵢ ≥ 2`; `ℚ[z]/(z² + 1)` otherwise (never read:
linear factors take the rational path). -/
def resField (inp : AlgInput) (i : ℕ) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ ((resFactors inp).getD i 0).natDegree then nfParams ((resFactors inp).getD i 0) h
  else nfParams (pX ^ 2 + 1) (by sorry)

section Chain

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **M2-D19 (new). The embedding over `K`** of a realization, through `τ : K →+* Ck`
(`x ↦ R.x`, `y ↦ R.y`, `c ↦ τ c`): M1-D21 `embR` over `K`. -/
noncomputable def embRK (K : Type) [Field K] [DecidableEq K] [CharZero K]
    [Fact (Irreducible (inp.C.baseChange K).toPolyK)] (R : AlgReal inp Ck L) (τ : K →+* Ck) :
    FF (inp.C.baseChange K) →+* L :=
  AdjoinRoot.lift
    (RatFunc.liftRingHom (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
      (fun _ hp => by sorry))
    R.y (by sorry)

/-- **M2-D20 (new). `p` lies over the `K`-place `Q` via `τ`, index `e`** (M1's `DOver` over `K`). -/
def DOverK (K : Type) [Field K] [DecidableEq K] [CharZero K]
    [Fact (Irreducible (inp.C.baseChange K).toPolyK)] (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (a : FF (inp.C.baseChange K)) (j : ℤ), a ≠ 0 →
    Risch.GC.K.Place.val (inp.C.baseChange K) Q a = WithZero.exp (-j) →
    (p.φ (embRK K R τ a)).order = (e : ℤ) * j

end Chain

/-- **M2-D9 (new; v1's `resDivNF` with `P` fixed from `inp`, M-5).** The `i`-th factor's divisors
over `Kᵢ = NF (resField inp i)`: the common denominator `m`, the support (fibres of the remainder's
denominator over `Kᵢ`, with irreducibility witnesses of type `W`, F2), and for each coordinate
`k < deg Rᵢ` the multiplicities of `m·coord_k(π_ρ(res))` (`ρ` the class of `z`). Body: S5's
(signed off then). -/
noncomputable def resDivNF (F : FactorDeliverable) (W : Type) (inp : AlgInput) (i : ℕ)
    [Fact (Irreducible (resField inp i).poly)] :
    ℕ × Risch.GC.K.WSuppK (NF (resField inp i)) W × List Mults :=
  sorry

/-- **M2-S19K (new; H-2, M1-S19 over `Kᵢ`).** `resDivNF`'s support satisfies `SuppFacts` (as
amended by part A's A2), each coordinate's multiplicities check and have degree `0`, and at every
`DPlace` over a `Kᵢ`-place `Q` via an embedding `τ` (index `e`), `m·coord_k(π_{τ z}(res)) =
e·Δ_{i,k}(Q)`. Hypotheses as the call site has them: `S2`, `hlen`, the factor nonlinear (M2-S7c).
-/
theorem resDivNF_spec (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    (S : IrrCertSystem (NF (resField inp i)) Unit) :
    ∃ (B : Risch.GC.OrderBasis (NF (resField inp i))) (mc : Risch.GC.MaxCert (NF (resField inp i)))
      (Bi : Risch.GC.OrderBasis (NF (resField inp i))) (mci : Risch.GC.MaxCert (NF (resField inp i))),
    1 ≤ (resDivNF F Unit inp i).1 ∧
    Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField inp i))) B mc Bi mci
      (resDivNF F Unit inp i).2.1 ∧
    (resDivNF F Unit inp i).2.2.length = ((resFactors inp).getD i 0).natDegree ∧
    ∀ k < ((resFactors inp).getD i 0).natDegree,
      Risch.GC.K.checkMults (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) = true ∧
      degWK (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) = 0 ∧
      ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
        [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resField inp i) →+* Ck)
        (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField inp i)))) (e : ℕ),
        DOverK (NF (resField inp i)) R τ p Q e →
        ∃ a : NF (resField inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
          ((resDivNF F Unit inp i).1 : ℚ) * a.coord ⟨k, by sorry⟩ =
            (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i)))
              (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) Q : ℚ) := by
  sorry

/-- **M2-S21 (new; H-2, sweep: the residues are roots of `R`).** On `S₂`, every residue of the
`y^{≥1}` part at a `DPlace` is `0` or a root of the residue polynomial (M1-S13's argument, the
soundness of `resRational`, without its rationality step). So the residues lie in `V`, the span of
the roots of `resFactors` (M2-S7c), where `π_ρ` is linear (M2-S8a) and `E` is the identity. -/
theorem res_root {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - g0Val R) = 0 ∨ cval (p.res (R.gVal - g0Val R)) (resPoly (upper inp)) = 0 := by
  sorry

/-- **M2-S9 (v1 text; Trager for ℚ-linear functionals).** -/
theorem trager_span {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) (lam : Ck →ₗ[ℚ] ℚ) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : ℚ) = (m : ℚ) * lam (p.res (R.gVal - g0Val R)) := by
  sorry

/-- **M2-S25K (new; H-2 link 1: descent of principality from `Ck` to `K`; M1-S25 over `K`).**
On G5's curves, with `K` algebraic over ℚ (A1's `hK`) and an embedding `τ : K →+* Ck`: if `u ≠ 0`
has order `e·D(Q)` at every `DPlace` over a `K`-place `Q` (via `τ`, index `e`) and order `0` where
it sees no element of `FF(C_K)`, and `D` has degree `0`, then `D` is principal over `K`. -/
theorem principal_descentK {inp : AlgInput} (hS : superM1 inp.C = true)
    (K : Type) [Field K] [DecidableEq K] [CharZero K] (hK : Algebra.IsAlgebraic ℚ K)
    [Fact (Irreducible (inp.C.baseChange K).toPolyK)] {W : Type} [Inhabited W]
    (S : IrrCertSystem K W) (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K)
    (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S (inp.C.baseChange K) B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (D : Risch.GC.K.Divisor (inp.C.baseChange K))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange K) s m)
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ),
      DOverK K R τ q Q e → (q.φ u).order = (e : ℤ) * D Q)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange K), a ≠ 0 →
      (q.φ (embRK K R τ a)).order = 0) → (q.φ u).order = 0) :
    ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange K) D 0 a := by
  sorry

/-- **M2-S16 (new; H-2: the "only if" of §4.2's test, assembled).** If the `y^{≥1}` part has an
elementary integral (new constants allowed), every per-factor divisor `Δ_{i,k}` is torsion over
`Kᵢ` (M2-S9 with `λ` extending `coord_k ∘ π_{τ z}` from the span of the roots, linear there by
M2-S8a; M2-S19K; M2-S25K). -/
theorem torsion_of_elementary (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R))
    (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree)
    (D : Risch.GC.K.Divisor (inp.C.baseChange (NF (resField inp i))))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i)))
      (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resField inp i))) (N • D) 0 a := by
  sorry

/-- `Π π` over a `K`-support. -/
def piProdK {K : Type} [Field K] [DecidableEq K] {W : Type} (s : Risch.GC.K.WSuppK K W) : Poly K :=
  (s.fins.map (·.π)).prod

/-- **M2-D21 (new; sweep: M1-S10's `hint` over `K`).** The witnesses are integral at the degree-1
prime `R`. -/
def HintK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}
    (R : Risch.GC.K.DegOnePrime K) (s : Risch.GC.K.WSuppK K W) : Prop :=
  ∀ fw ∈ s.fins, ∀ w ∈ fw.places, Risch.GC.K.polyIntK R w.μ = true ∧
    Risch.GC.K.polyIntK R w.α = true ∧ Risch.GC.K.polyIntK R (lget w.ys 0) = true

/-- **M2-D22 (new; sweep: M1-S10's `hsep`, amendment E item 6, over `K`).** Separated reduction at
`R` (through `σ`): `π`s integral, `Π π` reduces separably, each `π` divides `f` or reduces coprime
to `f̄`. -/
def SepRedK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (s : Risch.GC.K.WSuppK K W) (f : Poly K) : Prop :=
  (∀ fw ∈ s.fins, Risch.GC.K.polyIntK R fw.π = true) ∧
  (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (piProdK s))).Separable ∧
  ∀ fw ∈ s.fins, CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f ∨
    IsCoprime (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly fw.π))
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))

/-- `clearExp` over `K`. -/
def clearExpK {K : Type} [Zero K] {W : Type} (fw : Risch.GC.K.FibreWK K W) (ds : List ℤ) : ℕ :=
  ((fw.places.zip ds).map fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0

/-- **M2-D23 (new; sweep: M1-S11's precision `precP` over `K`, M1-D13p's text).** -/
def precPK {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) :
    Bool :=
  ((s.fins.zip mD.fin).all fun fd =>
    (fd.1.places.zip fd.2).all fun wd =>
      decide (((clearExpK fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        clearExpK fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)) &&
  s.inf.places.all fun w => decide (w.e * C.infExp * (C.n - 1) < w.ys.length)

/-- **M2-D24 (new).** The run's bound for `HintK`/`SepRedK` over `Kᵢ = NF P`: past every coordinate
of every listed coefficient and of `P`'s modulus (then `z` and the coefficients are integral at every
prime above `p`), and of the Bézout pairs of `Π π`, `(Π π)′` and of each `π`, `f` (`normXgcd` over
`NF P`). -/
def boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (f : Poly (NF P)) : ℕ :=
  let crds : NF P → List ℚ := fun x => (List.range P.d).map fun k =>
    if h : k < P.d then x.coord ⟨k, h⟩ else 0
  let Pp := piProdK s
  let bz := CPolynomial.normXgcd Pp (CPolynomial.derivative Pp) 0
  let polys : List (Poly (NF P)) := [Pp, bz.2.1, bz.2.2] ++ (s.fins.flatMap fun fw =>
    let bz' := CPolynomial.normXgcd fw.π f 0
    [fw.π, bz'.2.1, bz'.2.2] ++ fw.places.flatMap fun w => [w.μ, w.α, lget w.ys 0])
  ratBound ((List.range P.d).map (fun k => P.lowerCoeffNat k) ++
    polys.flatMap fun a => (List.range (a.natDegree + 1)).flatMap fun k => crds (a.coeff k))

/-- **M2-S23 (new; sweep: `HintK` and `SepRedK` met by the run).** On a `SuppFacts` support over
`NF P`, past `boundNF`, every degree-1 prime with `goodRed5K` meets both. -/
theorem hint_sepRed_of_boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} [Inhabited W] (S : IrrCertSystem (NF P) W) (C : Curve (NF P))
    [Fact (Irreducible C.toPolyK)] (f : Poly (NF P)) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK (NF P)) (B : Risch.GC.OrderBasis (NF P)) (mc : Risch.GC.MaxCert (NF P))
    (Bi : Risch.GC.OrderBasis (NF P)) (mci : Risch.GC.MaxCert (NF P))
    (s : Risch.GC.K.WSuppK (NF P) W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (R : Risch.GC.K.DegOnePrime (NF P)) [Fact R.p.Prime] (σ : NF P →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hp : boundNF P s f < R.p) :
    HintK R s ∧ SepRedK R σ s f := by
  sorry

/-- **M2-D13 (new). The order search over `Kᵢ`**: M1's `ordRed` on a `Kᵢ`-support, reduced through
a degree-1 prime `R` of `Kᵢ` (`σ`'s residue map). Body: S5's (with its own sign-off). -/
noncomputable def ordRedK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (fuel : ℕ) : Option ℕ :=
  sorry

/-- **M2-S10sK (new; H-2, M1-S10s over `K`).** The order search over `K` is sound: an answer `N`
has `N·D̄` principal on the reduced curve (`σ`'s reduction). Hypotheses: M1-S10s's, over `K`, with
part A's `hK` (A1) and `SuppFacts` (A2). -/
theorem ordRedK_sound {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hsep : SepRedK R σ s f)
    (fuel N : ℕ) (hN : ordRedK R C s m fuel = some N)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    1 ≤ N ∧ LinEqK C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
      (N • Risch.G5.K.redDivσ σ C f D) 0 := by
  sorry

/-- **M2-S10K (new; H-2, M1-S10 over `K`).** The order search over `K` answers at the fuel
`ordFuel`. -/
theorem ordRedK_complete {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hsep : SepRedK R σ s f)
    (fuel : ℕ) (hfuel : ordFuel R.p C.n f.natDegree ≤ fuel) :
    ∃ N, ordRedK R C s m fuel = some N := by
  sorry

/-- **M2-D16 (new). Principality over `K`** (`prinOf` over `K`: the `L(D)` system over `K`; S4's
GCInt over `K`). Body: S5's. -/
noncomputable def prinOfK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  sorry

/-- **M2-S11K (new; H-2, M1-S11 over `K`).** `prinOfK` decides principality: its certificates pass
`checkPrinK`, and a principal `D` gives one. Hypotheses: M1-S11's over `K`, with `hK`, `SuppFacts`. -/
theorem prinOfK_spec {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hp : precPK C s m = true) :
    (∀ pc, prinOfK C s m = some pc → ∃ a : FF C, a ≠ 0 ∧
      ∀ Q, Risch.GC.K.Place.val C Q a = WithZero.exp (-(Risch.GC.K.wdivFun C s m Q))) ∧
    ((∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
        Risch.GC.K.PrincipalRel C E 0 a) → (prinOfK C s m).isSome) := by
  sorry

/-- **M2-D17 (new; §4.3). The log blocks** of the per-factor answer: for each nonlinear factor
`Rᵢ`, the block `(Rᵢ, [(ψᵢ(z^k)/(m·N), u_{i,k})])`, `u_{i,k}` read from `prinOfK`'s certificates
(as `AElt`s with `z`-coefficients); the linear factors' rational block as M1's. Body: S5's. -/
noncomputable def logBlocks (inp : AlgInput) (cs : List (List PQ)) (ms Ns : List ℕ)
    (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=
  sorry

/-- **M2-S17 (new; H-2, §4.3: the blocks carry the residues).** With `ψ` passing `checkPsi` and
`N·m·Δ_{i,k} = div u_{i,k}` over `Kᵢ` for every `i, k`, the integrand minus the blocks' values has
residue `0` at every `DPlace` (`E = id` on the residues, M2-S12a; `ord_P u_{i,k}(ρ) = N·m·
coord_k^{(ρ)}(π_ρ(res_P))` by M2-S8b and M2-S19K). -/
theorem logBlocks_res (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (cs : List (List PQ))
    (hcs : checkPsi F (resFactors inp) cs = true) (ms Ns : List ℕ) (us : List (List AElt))
    (hu : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (i : ℕ), i < (resFactors inp).length →
      ∀ k < ((resFactors inp).getD i 0).natDegree, ∀ ρ ∈ rootsZ Ck ((resFactors inp).getD i 0),
      ∀ p : DPlace Ck L, ((p.φ (R.eval ρ ((us.getD i []).getD k default))).order : ℚ) =
        (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) *
          coordAt ((resFactors inp).getD i 0).natDegree ρ (avgOver ρ (p.res (R.gVal - g0Val R))) k)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - g0Val R - ((logBlocks inp cs ms Ns us).map (blockVal R)).sum) = 0 := by
  sorry

/-- **M2-D18 (new). The remainder over ℚ**: `g − Σ_b blockVal b − (g₀ − v₀′)` on `powB`, each block's
value a trace `Tr_{Kᵢ(x,y)/ℚ(x,y)}(Σ c·u′/u)` (GI5b's `ldTrace` with `c(z)` in place of `z/e`).
Body: S5's. -/
noncomputable def remBlocks (J : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  sorry

/-- **M2-S18 (new).** The remainder's value: in every realization, `remIn J (remBlocks J bs)`'s
integrand is `g − Σ blockVal − (g₀ − v₀′)` (blocks whose `u(ρ) ≠ 0` and denominators nonzero at
every root). -/
theorem gVal_remBlocks {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (hlen : J.num.length ≤ J.C.n) (bs : List (PQ × List (PQ × AElt)))
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :
    (R.toRem (remBlocks J bs)).gVal =
      R.gVal - (bs.map (blockVal R)).sum - (g0Val R - (R.eval 0 (ratV2 J))′) := by
  sorry

/-! ### The R-B prime (sweep: TD-S over `Kᵢ` needs a degree-1 prime of `Kᵢ` with D5's conditions) -/

/-- **M2-D15 (new). An R-B prime for `Kᵢ = NF P`, with a rational base point `(x₀, y₀)`:** M1's
`primeOKB` (D5's conditions) and a degree-1 prime of `NF P` above `p` (`isDegOnePrime`, the service's
test: `P`'s coefficients `p`-integral and a simple root mod `p`). Computed from the input (rule 9c). -/
def primeOKRB (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) (f : PQ) (gw : GoodW)
    (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  primeOKB n f gw x₀ y₀ p && Risch.GC.K.isDegOnePrime P 1 p

/-- **M2-D15b (new).** Without a rational base point (D1): part A's `primeOKA` at `x₀ = x0A` and a
degree-1 prime of `NF P` (then `Yⁿ − a` splits in `ℚ_p`, so the compositum `Kᵢ(α)` has a degree-1
prime above `p`: L-6). -/
def primeOKRBA (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ)
    (p : ℕ) : Bool :=
  primeOKA n f gw x₀ p && Risch.GC.K.isDegOnePrime P 1 p

/-- **M2-D15c (new). The R-B prime search**: the least `p ∈ (B, B + fuel]` passing `ok`. -/
def primeOfRB (ok : ℕ → Bool) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? ok

/-- **M2-S22 (new; R-B primes exist past every bound).** With a base point: Schur (K0-P2) for `P`'s
modulus and the cofiniteness of D5's conditions (M1-S23ᵇ). -/
theorem exists_primeOKRB (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : basePt C = some (x₀, y₀)) (B : ℕ) :
    ∃ p, B < p ∧ primeOKRB P C.n f gw x₀ y₀ p = true := by
  sorry

/-- **M2-S22a (new; D1).** Without a base point: Schur for a primitive element of the compositum of
`NF P`, `ℚ(ζₙ)` and `ℚ(α)`, `αⁿ = T(x₀)` (proof only), with part A's M1-S23ᵃ's cofiniteness. -/
theorem exists_primeOKRBA (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKRBA P C.n f gw x₀ p = true := by
  sorry

/-! ## B.7 The combination case (D1): no rational base point and irrational residues -/

/-- **M2-S20 (new; D1, proof only: the compositum).** For `Kᵢ = NF P` and route (a)'s `a = T(x₀)`
with `Yⁿ − a`'s Hensel factor `G` (part A, M2-S14), there is a number field `NF P'` with embeddings
of `NF P` and of `ℚ[Y]/(G)` (primitive element theorem). The run builds neither (L-6). -/
theorem exists_compositum (P G : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible G.poly)] :
    ∃ (P' : CompPoly.Extension.ExtensionParams ℚ) (_ : Fact (Irreducible P'.poly)),
      Nonempty (NF P →+* NF P') ∧ Nonempty (NF G →+* NF P') := by
  sorry

/-- **M2-D12 (new; D1). Relative base change of divisors** `K → K'` along `ι : K →+* K'`: at a
place `Q'` over `Q` with index `e`, `e·D(Q)` (M2-D10 over `K`). Body: S5c's. -/
noncomputable def divBCK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (D : Risch.GC.K.Divisor C) :
    Risch.GC.K.Divisor C' :=
  sorry

/-- **M2-S7K (new; D1, descent `K' → K`; M2-S7 over `K`).** For number fields `K ⊆ K'` (`ι`) and
`C'` the curve with coefficients mapped by `ι`, a `K`-divisor whose base change is principal over
`K'` is principal over `K`. -/
theorem principal_of_baseChangeK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) (hK' : Algebra.IsAlgebraic ℚ K')
    (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K')
    [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) (h : ∃ a, Risch.GC.K.PrincipalRel C' (divBCK ι C C' D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C D 0 a := by
  sorry

/-- **M2-S7Kb (new; D1, sweep: part A's B3 one level up, so A3's `superM1` is inherited).** The
reduction of a `Kᵢ`-divisor's base change to the compositum `K'` is its reduction, at compatible
degree-1 primes (`σ' ∘ ι = σ`): so `ordRedK`'s `N` over `Kᵢ` gives `hred` for TD-S over `K'`. On
`superM1` curves only (A3's counterexample: `y² = x²(x + 2)`, `K = ℚ(√2)`, `p = 7`). -/
theorem redEq_baseChangeK (P P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible P'.poly)] (ι : NF P →+* NF P') (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) [Fact (Irreducible (C.baseChange (NF P)).toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P')).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : NF P →+* ℚ_[p]) (σ' : NF P' →+* ℚ_[p]) (hσ : σ'.comp ι = σ)
    (D : Risch.GC.K.Divisor (C.baseChange (NF P))) (N : ℕ)
    (hred : LinEqK (C.baseChange (NF P)).n
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ (C.baseChange (NF P)) (CPolynomial.mapRingHom (Rat.castHom _) f) D) 0) :
    LinEqK (C.baseChange (NF P')).n
      (Risch.G5.K.redPolyσ σ' (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ' (C.baseChange (NF P')) (CPolynomial.mapRingHom (Rat.castHom _) f)
        (divBCK ι (C.baseChange (NF P)) (C.baseChange (NF P')) D)) 0 := by
  sorry

/-! ## B.8 The run -/

/-- Extra blocks appended to an `integral` answer (other answers unchanged). -/
def addBlocks {inp : AlgInput} : AlgResult2 inp → List (PQ × List (PQ × AElt)) → AlgResult2 inp
  | .integral a, bs => .integral ⟨a.v, a.blocks ++ bs⟩
  | r, _ => r

/-- **M2-D2c (new; H-1). The residue-free branch** with the rational part from `ratPart2`
(`baseInt`), so irrational residues of `g₀` are not refused: the `y^{≥1}` part by M1⁰'s system.
Where `ratCert` answers (rational residues), it is milestone 1's `solveRest` (conservativity). -/
def solveRest2 (inp : AlgInput) (J : AlgInput) (extra : List (PQ × List (PQ × AElt))) :
    AlgResult2 inp :=
  match ratCert J with
  | some _ => addBlocks (toR2 (solveRest inp J [])) extra
  | none =>
    match (gcertOf J).lin with
    | .sol cs => .integral ⟨addAnti (gcertOf J).B.num.length (antiNs (gcertOf J) cs)
        (antiDd (gcertOf J)) (ratPart2 J).1.1 (ratPart2 J).1.2, (ratPart2 J).2 ++ extra⟩
    | .incons _ => .notElementary

/-- **M2-D2b (new; S5's body, signed off then).** The residue branch on `S₂` with residues:
rational residues → part A's `resBranchA` (base point or route (a)), its `ratCert` tail through
`ratPart2` (H-1); irrational residues → R-B: `psiOf`, per factor `resDivNF`, a prime with a
degree-1 prime of `Kᵢ` (and of the compositum without a base point, D1), `ordRedK`, `prinOfK`,
`logBlocks`, `remBlocks`, `solveRest2`. -/
def resBranch2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) :
    AlgResult2 inp :=
  sorry

/-- **M2-D2 (new; v2). Milestone 2's run**: part A's `integrateA` with the `resRational = false`
refusal removed: residue-free upper parts go to `solveRest2` (H-1), the rest to `resBranch2`. -/
def integrateM2 (inp : AlgInput) : AlgResult2 inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if isMonoZ (resPoly (upper (red inp))) then solveRest2 inp (red inp) []
    else resBranch2 inp (red inp) h
  else .refused .outOfScope

/-- **M2-S13 (new; conservativity, v1's owed text).** On `S1` (rational residues, with or without a
base point), milestone 2's run is part A's. -/
theorem integrateM2_eq (inp : AlgInput) (h : S1 inp) : integrateM2 inp = toR2 (integrateA inp) := by
  sorry

/-- **M2-S1 (the headline).** -/
theorem completeOn_M2 : CompleteOn2 S2 integrateM2 := by
  sorry

end Risch.AlgC.M2
```

### Appendix B (the tests, `~/scratch/adr58/v2/TestsAll.lean`, verbatim; appended to Appendix A)

```lean

/-! # ADR 0058 part B v2: machine-checked tests of the draft's computable definitions (checklist 2, 3; M-6) -/

namespace Risch.AlgC.M2.T58B
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M2

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
abbrev Tp : PQ := q [1, 0, 0, 1]
abbrev F2 : FactorDeliverable := Risch.AlgC.F2.factorSystemNF

/-! ## M-6: `toR2` on each constructor -/
def aM1 : AlgAntider := ⟨q [1, 0, 1], ⟨[], [1]⟩, [(pC 2, ⟨[[pX]], [1]⟩)]⟩
#guard match (toR2 (.integral aM1 : AlgResult inpSqrt2)) with
  | .integral a => a.blocks.length == 1 && (a.blocks.getD 0 default).1 == q [1, 0, 1] &&
      ((a.blocks.getD 0 default).2.map (·.1)) == [pC 2]
  | _ => false
#guard match (toR2 (.notElementary : AlgResult inpSqrt2)) with | .notElementary => true | _ => false
#guard match (toR2 (.refused .zeroDenominator : AlgResult inpSqrt2)) with
  | .refused .zeroDenominator => true | _ => false

/-! ## M-6: `resFactors` reads the reduced input (X3) and keeps every factor (X4) -/
-- `y/(x² − 2)` on `y² = x³ + 1`: its residues `±y(±√2)/(2√2)` are the roots of `z⁴ − z²/4 − 7/64`
def iY : AlgInput := ⟨sup 2 Tp, [0, 1], q [-2, 0, 1]⟩
#guard resFactors iY == [q [-7/64, 0, -1/4, 0, 1], q [0, 1]]
-- the same integrand unreduced (`x²·y/(x⁴ − 2x²)`): `red` first, so the same factors (X3's mutant reads
-- `upper inp` and gets `z⁴ − z² − 7/4` here)
def iYu : AlgInput := ⟨sup 2 Tp, [0, q [0, 0, 1]], q [0, 0, -2, 0, 1]⟩
#guard resFactors iYu == resFactors iY
-- `y²/(x² − 2)`: `red` moves `y² = x³ + 1` into the rational part, so the upper part is residue-free
-- (`[z]`); read unreduced it would be `[z² − 2z + 7/8, z]` (X3)
def iY2 : AlgInput := ⟨sup 2 Tp, [0, 0, 1], q [-2, 0, 1]⟩
#guard resFactors iY2 == [q [0, 1]]

/-! ## H-1: the rational part with irrational residues -/
-- `1/(x² − 2)` on `y² = x³ + 1`: the upper part is residue-free, `g₀` has residues `±√2/4`
#guard superM1 inpSqrt2.C
#guard isMonoZ (resPoly (upper (red inpSqrt2)))
#guard (ratCert (red inpSqrt2)).isNone
-- milestone 1 refuses it (the review's H-1) ...
#guard match integrateM1 inpSqrt2 with | .refused .outOfScope => true | _ => false
-- ... `ratPart2` gives the root-sum block over `ℚ(√2)` (`z² − 1/8`: residues `±1/(2√2)`) ...
#guard ((ratPart2 inpSqrt2).2.map (·.1)) == [pX, q [-1/8, 0, 1]]
#guard ((ratPart2 inpSqrt2).2.map (·.2.length)) == [0, 1]
#guard ((ratPart2 inpSqrt2).2.getD 1 default).2.map (·.1) == [pX]
-- ... and the branch answers `integral` (not refused)
#guard match solveRest2 inpSqrt2 (red inpSqrt2) [] with
  | .integral a => (a.blocks.map (·.1)) == [pX, q [-1/8, 0, 1]] | _ => false
-- the log-derivative part is `g₀` itself here (`v₀ = 0`)
#guard ratLd2 inpSqrt2 == (q [1], q [-2, 0, 1])
-- `v₀ ≠ 0`: `g₀ = 1/(x² − 2) + 1/x²`, `v₀ = −1/x`, the log-derivative part `1/(x² − 2)`
def iV : AlgInput := ⟨sup 2 Tp, [q [-2, 0, 2]], q [0, 0, -2, 0, 1]⟩
#guard (ratCert (red iV)).isNone
#guard (ratPart2 iV).1 == (q [-1], pX)
#guard ratLd2 iV == (q [1], q [-2, 0, 1])
-- the answer carries `v₀`: `(2x² − x⁴)/(x⁵ − 2x³) = −1/x`
#guard match solveRest2 iV (red iV) [] with
  | .integral a => a.v.den.length == 6 && (a.v.num.getD 0 []).length == 5 | _ => false
-- `zPolyAElt` clears `x`-denominators: `z/x + 1/(x + 1) = (x + (x + 1)·z)/(x² + x)`
def S1 : Poly (Lvl 0) := CPolynomial.C ((Lvl.x 0)⁻¹) * CPolynomial.X + CPolynomial.C ((Lvl.x 0 + 1)⁻¹)
#guard (zPolyAElt S1).num == [[pX, 1 + pX]]
#guard (zPolyAElt S1).den == [0, 1, 1]
-- honest control (rational residues, `1/x`): `solveRest2` is milestone 1's
def iX : AlgInput := ⟨sup 2 Tp, [1], pX⟩
#guard (ratCert (red iX)).isSome
#guard match solveRest2 iX (red iX) [], toR2 (solveRest iX (red iX) []) with
  | .integral a, .integral b => a.v.num == b.v.num && a.v.den == b.v.den &&
      (a.blocks.map (·.1)) == (b.blocks.map (·.1))
  | _, _ => false
-- `addBlocks` appends to `integral` only
#guard match addBlocks (.notElementary : AlgResult2 iX) [(pX, [])] with | .notElementary => true | _ => false

/-! ## M-1: the reconstruction maps `ψᵢ` (checked; the producer's answers pass) -/
-- Newton's power sums (the spike's first version included `p₀` at `m ≤ d`; these pin it)
#guard psGen (R := ℚ) id #[-1, -1, 0, 1] 3 5 == #[3, 0, 2, 3, 2]
#guard psGen (R := ℚ) id #[-1, -2, 1] 2 4 == #[2, 2, 6, 14]
-- `±√2`: one factor
def RsA : List PQ := [q [-2, 0, 1]]
#guard (psiOf F2 RsA).map (checkPsi F2 RsA) == some true
-- `√2` and `1 + √2` (ℚ-dependent across factors, the review's case): `ψ₁ = (1/2, z/2)`, `ψ₂ = 0`
def RsB : List PQ := [q [-2, 0, 1], q [-1, -2, 1]]
#guard psiOf F2 RsB == some [[pC (1/2), pC (1/2) * pX], [0, 0]]
#guard checkPsi F2 RsB [[pC (1/2), pC (1/2) * pX], [0, 0]]
-- `1, ±√2, 1 ± √2`
def RsC : List PQ := [q [-1, 1], q [-2, 0, 1], q [-1, -2, 1]]
#guard (psiOf F2 RsC).map (checkPsi F2 RsC) == some true
-- a hand-checked `ψ` with `ψ₁ ≠ 0` on the linear factor (`π_1(a + b√2) = a`): `E(a + b√2) = a + b√2`
#guard checkPsi F2 RsC [[pC 1], [0, pC (1/2) * pX], [0, 0]]
-- an `S₃` cubic with trace `0`
def RsD : List PQ := [q [-1, -1, 0, 1]]
#guard (psiOf F2 RsD).map (checkPsi F2 RsD) == some true
-- hand-checked: `ψ(z) = 2z/3`; `π_{ρ₂}(ρ₁) = −ρ₂/2` (trace 0), so `E(ρ₁) = 2ρ₁/3 − (ρ₂ + ρ₃)/3 = ρ₁`
#guard psiOf F2 RsD == some [[0, pC (2/3) * pX, 0]]
-- corpus entry 1.1.2.4:1595 (factors `z − 1/3`, `z² + z/3 + 1/9`, `z³ + 1/864`, `z`)
def Rs1595 : List PQ := [q [-1/3, 1], q [1/9, 1/3, 1], q [1/864, 0, 0, 1], q [0, 1]]
#guard (psiOf F2 Rs1595).map (checkPsi F2 Rs1595) == some true
-- negative controls (rule 9, 9b): zero maps, the wrong `ψ₁`, a short list, a non-canonical encoding
-- (`1/2 + (z² − 2)`, degree `≥ deg R`), and a reducible `R` (no `cs` passes: `p₂(z² − 1) = 2 ≠ 0`)
#guard !checkPsi F2 RsB [[0, 0], [0, 0]]
#guard !checkPsi F2 RsB [[pC (1/2), pC (1/2)], [0, 0]]
#guard !checkPsi F2 RsB [[pC (1/2), pC (1/2) * pX]]
#guard !checkPsi F2 RsB [[pC (1/2) + (pX ^ 2 - pC 2), pC (1/2) * pX], [0, 0]]
#guard !checkPsi F2 RsB [[pC (1/2), pC (1/2) * pX, 0], [0, 0]]
-- an extra trailing map (non-canonical length)
#guard !checkPsi F2 RsB [[pC (1/2), pC (1/2) * pX], [0, 0], [0]]
-- adversarial (rule 9b): `1/2 + z²` has the right low coefficients (the equations read only those)
-- but is not reduced: `cval √2` reads `5/2`; the degree check rejects it
#guard !checkPsi F2 RsB [[pC (1/2) + pX ^ 2, pC (1/2) * pX], [0, 0]]
#guard (psiOf F2 [q [-1, 0, 1]]).isNone
#guard !checkPsi F2 [q [-1, 0, 1]] [[pC (1/2), pC (1/2) * pX]]

end Risch.AlgC.M2.T58B

/-! ## The review's H-1 guard (`~/scratch/review-adr58/RatPart.lean`, verbatim but for its import and the three `#eval`s, which are `#guard`s here), with v2's answer -/
namespace Risch.AlgC.M2.RevTest
open CompPoly Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1
def q (cs : List ℚ) : PQ := ofList cs
def C3 : Curve := ⟨2, [ofList [-1, 0, 0, -1], 0]⟩
/-- g = 1/(x² − 2) on y² = x³ + 1: in S2 (superM1, den ≠ 0). -/
def i1 : AlgInput := ⟨C3, [q [1]], q [-2, 0, 1]⟩
def refused? {inp : AlgInput} : AlgResult inp → Bool
  | .refused .outOfScope => true
  | _ => false
#guard superM1 i1.C
#guard i1.den != 0
-- the y^{≥1} residue polynomial is a monomial: ADR 0058's integrateM2 takes the
-- `toR2 (solveRest inp (red inp) [])` branch, never reaching resBranch2
#guard isMonoZ (resPoly (upper (red i1)))
-- the rational part's residue polynomial has an irreducible quadratic factor
#guard (factorQ (resPolyQ (red i1))).any (fun fe => fe.1.natDegree == 2)
-- and solveRest refuses (ratCert = none: integrateRational needs an algebraic extension)
#guard (ratCert (red i1)).isNone
#guard refused? (solveRest i1 (red i1) [])
-- negative control: 1/x (rational residue) is not refused on the same branch
def i0 : AlgInput := ⟨C3, [q [1]], q [0, 1]⟩
#guard isMonoZ (resPoly (upper (red i0)))
#guard !(refused? (solveRest i0 (red i0) []))
-- mixed: y-part with rational residue (N = 1 example) plus rational part 1/(x²−2):
-- reaches resBranch2 in ADR 0058, but integrateM1's resBranch calls ratCert J and refuses
def i2 : AlgInput := ⟨C3, [q [3, 0, 0, 3] * q [-2,0,1] , q [3] * q [-2,0,1]], q [0, 2, 0, 0, 2] * q [-2, 0, 1]⟩
-- v2 finding: after `red`, `i2`'s rational part has rational residues only (the review `#eval`ed these)
#guard (factorQ (resPolyQ (red i2))).map (fun fe => fe.1.natDegree) == [1]
#guard (factorQ (resPoly (upper (red i2)))).map (fun fe => fe.1.natDegree) == [1, 1, 1]
#guard (ratCert (red i2)).isSome

-- v2 (H-1): the same input is answered, with the root-sum block over `ℚ(√2)`
#guard match solveRest2 i1 (red i1) [] with
  | .integral a => (a.blocks.map (·.1)) == [pX, q [-1/8, 0, 1]] | _ => false
end Risch.AlgC.M2.RevTest
```

## 13. Names

**Mathlib (pinned v4.35.0) and repository names** used by Appendix A are checked to exist by its
compile against `main` (rule 1; §12). New Mathlib names beyond v1's list (v1 §12): `AdjoinRoot.lift`,
`RatFunc.liftRingHom`, `Polynomial.eval₂RingHom`, `Polynomial.Separable`, `IsCoprime`,
`Algebra.IsAlgebraic`, `WithZero.exp`. Repository names new to part B: `Risch.Hyp.EvenPart.baseInt`
(ADR 0011 amendment A D-E1), `Frac.mk`, `Tower.base`, `Lvl`, `RootSumG` (via `baseInt`'s certificate),
`factorQ`, `ratCert`, `solveRest`, `gcertOf`, `addAnti`, `antiNs`, `antiDd`, `integrateA` (part A),
`primeOKA`, `nonWeierA` (part A), `primeOKB`, `basePt`, `ordFuel`, `ratBound`, `lget`,
`Risch.GC.K.{Place, Place.val, Divisor, PrincipalRel, WSuppK, FibreWK, wdivFun, checkMults,
SuppFacts, DegOnePrime, polyIntK, goodRed5K, GoodWK, superF, isDegOnePrime}`,
`Risch.G5.K.{redPolyσ, redDivσ}`, `degWK`, `LinEqK`, `Risch.GC.PCert`, `Risch.GC.{OrderBasis,
MaxCert}`, `IrrCertSystem`, `FactorDeliverable`, `Risch.AlgC.F2.{liftQ, factorSystemNF}`, `NF`,
`NF.gen`, `NF.coord`, `NF.ofRat`, `nfParams`, `checkIrrZ`, `zcertOf`, `fact_irreducible_of_checkIrrZ`,
`DPlace`, `rootsZ`, `cval`, `g0Val`, `g0Fn`, `remIn`, `AlgReal.toRem`, `BElt`.

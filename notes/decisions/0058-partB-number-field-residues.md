# ADR 0058 part B: Milestone 2: number-field residues (R-B)

> **Split (lead, 2026-11-28).** After the review (`notes/reviews/2026-11-28-adr58.md`), ADR 0058 is
> split. Route (a) (§3, A.3 below) is **part A**, `0058-partA-route-a.md` (draft A-v2, which
> supersedes this file's route (a) texts). This file is v1 as reviewed, renamed; its v2 (R-B, with
> the review's H-1, H-2, M-1, M-4–M-6, L-1, L-2, L-5, L-7) follows part A's confirmation.


- **Status:** **draft v1** (2026-11-28, documentation only), for the lead's review brief. v1 folds in
  the lead's decisions D1–D7 on draft v0 (2026-11-26, §10a) and on the spikes' results (2026-11-27,
  §10b), gives a Lean text for every new statement (Appendix A, **type-checked** against `main`:
  §11), and runs the pre-sign-off checklist (§9). Not signed off.
- **One finding of v1 changes v0's design (§4.2): the per-root torsion test of v0's R-B is wrong when
  residues satisfy ℚ-linear relations** (e.g. `±√2`, or `√2` and `1 + √2`). v1 replaces it by a
  per-factor test through averaging maps `π_ρ` (M2-D8, M2-S9, M2-S11) that keeps R-B's fields (degree
  `deg Rᵢ`, no splitting field) and needs one more computation: each residue factor factored over
  each residue field (F2). This is a question for the lead (§10c, Q1).
- **Decided by the lead (2026-11-26):** constant fields (inputs over a number field `K`) are out of
  milestone 2; the M1-S12 amendment (route (a) proves TD-S only at primes where `K` has a degree-1
  prime) and the residue-span design are in. ADR 0057's number-field service, Schur's lemmas and
  GCInt over `K` are deferred to milestone 2 (recorded in ADR 0057).
- **Builds on:** ADR 0052 (the algebraic-case plan; A-D1–A-D6), ADR 0054 (milestone 1:
  `completeOn_M1 : CompleteOn S1b integrateM1`), ADR 0056 (F2: factorization over `ℚ(α)`), ADR 0057
  (K0: the generic stack; scope (a) merged `2f28b73c`; Appendix D's deferred texts), ADR 0043 (GI5b:
  root sums over ℚ; its Q6 argument is the model for §4.2).
- **Ordering:** debt 21's GC stages are merged (S1–S3, 2026-11-27); its G5 stages (S4–S8) are in
  progress. This ADR's S2 and S5 port further ℚ chains, so they start after debt 21's G5 stages
  (lead, 2026-11-26: debt 21 first); S0 (this ADR) and S1 are independent of it.


## 1. Context: what milestone 2 is

No earlier document defines "milestone 2". The definition here comes from:
- ADR 0052's order of work, item 4: "number-field residues and constant fields"
  (`notes/decisions/0052-alg-complete.md:249`). The lead removed "constant fields" from it.
- Milestone 1's status note, "What remains", items 1–2 (`notes/2026-11-23-adr54-m1-status.md:46-52`):
  1. **number-field residues** (residues in `ℚ(α)`; the log part over the residues' field):
     `integrateM1` refuses them today as `outOfScope` (`resRational inp = false`,
     `Risch/AlgC/M1/RunM1.lean:66`);
  2. **curves without a base point** (route (a)): the 2 corpus entries on `y² = x³ − 1` and
     `y² = −x³ − 1`, whose only affine rational points are branch points, so `basePt` finds none and
     `resBranch` refuses (`RunM1.lean:38-60`).

**Milestone 2 =** on G5's curves (`superM1`: `yⁿ = T`, `gcd(n, deg T) = 1`, genus ≥ 1, `T`
squarefree), integrands over `ℚ(x, y)` whose residues are **algebraic over ℚ** (not necessarily
rational), and curves **with or without** a rational base point. Inputs stay over ℚ.


## 2. Scope and headline

**Today:** `completeOn_M1 : CompleteOn S1b integrateM1` (`Risch/AlgC/M1/RunNEMain.lean:170`), with
`S1 inp := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp` (`Scope.lean:37`) and
`S1b inp := S1 inp ∧ (basePt inp.C).isSome = true` (`BasePt.lean:49`).

**Milestone 2's scope** (M2-D1): `S2 inp := superM1 inp.C = true ∧ inp.den ≠ 0`. That is `S1`
without `RationalResidues` and without `basePt`. Residues are algebraic over ℚ automatically. **D1
(decided): the combination "irrational residues and no rational base point" is in `S2`, built last**
(stage S5c).

**Headline (M2-S1):** `completeOn_M2 : CompleteOn2 S2 integrateM2`.
- `CompleteOn2` is A-D6's `CompleteOn` for A-D2′'s answers (§4.4, A.2): the four fields verbatim, the
  answer type changed. Milestone 1 carries over: `completeOn2_of_completeOn` (M2-S0b) gives
  `CompleteOn2 S1b (toR2 ∘ integrateM1)`, since every `integral` of `integrateM1` has `μ = z`.
- `integrateM2` (M2-D2) is `integrateM1` with its two `outOfScope` refusals on `S2` replaced by
  `resBranch2` (M2-D2b): `resRational inp = false` (number-field residues, §4) and `basePt J.C = none`
  in `resBranch` (route (a), §3).
- **Still refused:** nothing on `S2` (`total`). Outside `S2`: `superM1 = false` stays `outOfScope`
  (general curves, milestone 3+); `inp.den = 0` stays `zeroDenominator`.
- **Out of scope, stated:** constant fields (inputs over `K`); curves outside `superM1`.
- **Conservativity (M2-S13, Appendix A.5; to be stated with `resBranch2`'s body):** on `S1b`,
  `integrateM2 inp = toR2 (integrateM1 inp)`. Not in v1's draft (the body is S3/S5's); listed in §9
  item 4 as a statement owed.

## 3. Route (a): TD-S without a rational base point

### 3.1 The paper proof (TD-S spike, `~/scratch/spike-tds/REPORT.md` steps a1–a4; ADR 0057 §3)

- **a1, the point.** `x₀ ∈ ℤ` the first integer in the order `0, 1, −1, 2, …` (`zOrder`) with
  `T(x₀) ≠ 0` and `Ŵ(x₀) ≠ 0` (`nonWeierA`, M2-D3), where `Ŵ(x₀) = detQ (taylorM n T x₀ 1 g)` is G5's
  Taylor determinant at `y_A = 1`. `a = T(x₀)`, `α` a root of `Yⁿ − a`, `K = ℚ(α)`, `A = (x₀, α)`.
  **The run never builds `K`:** route (a)'s TD-S is a theorem; the run's computation stays over ℚ
  and `𝔽_p`.
- **a2, the prime.** The least prime `p > B` passing `primeOKA` (M2-D4): `goodRed5`, `a` a `p`-unit
  with an `n`-th root mod `p` (K0-P3's predicate, decided by `powResMod`), and D5's left inverses of
  the Taylor matrix at `(x₀, 1)`. Since `p ≡ 1 (mod n)`, `Yⁿ − a` splits mod `p` and Hensel lifts the
  root to `y_A ∈ ℤ_pˣ`: a degree-1 prime of `K` through which `A` reduces to a non-Weierstrass point
  (the left inverses at `(x₀, 1)` and at `(x₀, y_A)` differ by unit row scalings, M2-S2). Existence:
  M1-S23ᵃ, from K0-P3 (ADR 0057 A.11) and the cofiniteness of the other conditions.
- **a3, over `K`.** M1-S12ᵇ's argument over `K` at the degree-1 prime: Hess reduction
  (`exists_reducedK`, built), `red E = d·Ā` (RiemDAp's `eq_dA_of_linEq`, ported in S2), K′
  (`kprime5K`, built), reducedness forces `d = 0`.
- **a4, descent.** `L_K(D) = L_ℚ(D) ⊗_ℚ K`, so principal over `K` ⇒ principal over ℚ (M2-S7,
  through M2-D10's base change of divisors).

### 3.2 The M1-S12 amendment (D2: option (A))

**As signed off** (ADR 0054 Appendix A, `0054:3575`), M1-S12 `torsion_iff_red` claims TD-S at
**any** good odd prime, with no base point; nothing in the plan proves that. **D2 (decided): option
(A)**, the route (a) prime's conditions as hypotheses. **M1-S12ᵃ `torsion_iff_red_a`** (A.3) is
M1-S12ᵇ `torsion_iff_red_b`'s text (signed off, built: `Risch/AlgC/M1/TorB.lean:86`) with the base
point's hypotheses (`hA : basePt C = some (x₀, y₀)`, `hx`, `hy`, `hL` at `(x₀, y₀)`) replaced by the
route (a) prime's at an integer `x₀`:
- `ha : pUnit p (T(x₀))`, `hroot : ∃ y : ZMod p, yⁿ·den(a) = num(a)` (K0-P3's predicate);
- `hL : ∀ d ∈ [1, g], ∃ L, leftInvP p L (taylorM n T x₀ 1 d) d` (D5's, at `y = 1`).

No rational point is needed. `nonWeierA` is not a hypothesis: `hL` at `d = g` gives `Ŵ(x₀) ≠ 0`, and
`ha` gives `T(x₀) ≠ 0`. v0's text (`0058` v0 A.2) lacked M1-S12ᵇ's support hypotheses (`s`, `m`,
`hs`, `hm`, `hdeg`, `hD`); v1 has them, as M1-S12ᵇ does. **M1-S12 as signed is retired** (not built),
superseded by M1-S12ᵃ; ADR 0054's record says so at S3's merge (R5).

**M1-S23 (D3, decided: kept as a corollary).** M1-S23ᵃ `exists_goodRed5_a` (A.3): for every `B`
there is `p > B` with `primeOKA`. M1-S23 (`exists_goodRed5`) follows by dropping conjuncts and is
built as that corollary. **M2-S4 `primeOfA_spec`** is the run's version (as M1-S23ᵇ `primeOfB_spec`).

### 3.3 Step a1 (D4, decided: prove the Wronskian criterion)

- **M2-S2 `detQ_taylorM_scale`** (row scaling): `detQ (taylorM n f x₀ y_A K) = y_A^{−e}·detQ (taylorM
  n f x₀ 1 K)`, `e = taylorExp n (deg f) = Σ_{(i,j) ∈ holoIdx} j`, for every `K`. Proof: row `(i, j)`
  is `y_A⁻ʲ` times its value at `1` (`taylorRow`: the factor `yA⁻¹ ^ ij.2` multiplies the series, and
  `sMul` is linear), and `detQ` (Laplace along the first row) is multilinear in rows. No hypothesis
  is needed: at `y_A = 0` both sides are `0` (`0⁻¹ = 0`; every row has `j ≥ 1`). Checked on
  instances by `#guard` (Tests: `y_A ∈ {2, −3, 1/2, 0}`).
- **M2-D6 `wronskianN`, M2-S5 `wronskianN_ne_zero`:** the `g`-row Wronskian `det (f_i^{(j)})` of
  power series, and the criterion: linearly independent over a field of characteristic 0 ⇒ nonzero.
  Mathlib has only the two-polynomial `Polynomial.wronskian` (§12). Proof plan (500–1,500 lines, D4):
  Gaussian elimination over `K` gives a basis `h_1, …, h_g` of the span with strictly increasing
  orders `a_1 < … < a_g` (the Wronskian changes by the nonzero determinant of the change of basis);
  the lowest-order term of `W(h)` is `Π_{i<j} (a_j − a_i) · Π lc(h_i) · t^{Σ a_i − g(g−1)/2}`, nonzero in
  characteristic 0 (a Vandermonde in the `a_i`).
- **M2-S3 `exists_nonWeierA`:** on `superM1`, some `zOrder k` passes `nonWeierA`. Proof: `Ŵ(x₀)` is a
  rational function `N(x₀)/T(x₀)^m` (Taylor coefficients of `xⁱ·T^{−j/n}`); at a generic point it is,
  up to `Π j!`, the Wronskian of the holomorphic basis `xⁱ dx/yʲ` in the local parameter, which is
  nonzero by M2-S5 (the basis is linearly independent: `holoIdx`'s `g` differentials); so `N ≢ 0`,
  and `T·N` has finitely many integer roots.
- `x0A` (M2-D3b) is `zOrder (Nat.find …)`: the run's abscissa, total by M2-S3.

### 3.4 Base change and descent (step a4)

- **M2-D10 `divBC`** (new definition): a ℚ-divisor of `C` pulled back to `C.baseChange K`
  (`Risch/GC/K/BaseChange.lean`, K0-B1): `e·D(P)` at a place `Q` over `P` with index `e`. Its body,
  through `Risch.GC.K`'s places, is S3's, signed off with S3 (it is a definition a statement depends
  on, CLAUDE.md "Definitions need human sign-off").
- **M2-S7 `principal_of_baseChange`:** for `K = NF P` a number field, `divBC D` principal over `K` ⇒
  `D` principal over ℚ. Proof: M1-S25's rank argument (`L(D)`'s conditions are a ℚ-linear system on
  power-basis coordinates; solvable over `K` ⇒ over ℚ).

## 4. Number-field residues (D5, decided: R-B with A-D2′)

### 4.1 What is needed

The Rothstein–Trager resultant `R(z) ∈ ℚ[z]` of the integrand's `y^{≥1}` part (M1's `resPoly (upper
(red inp))`) has irrational roots. `integrateM1` refuses (`resRational = false`). The log part must be
built over the residues' fields, and `notElementary` proved with new constants allowed
(`HasElementaryIntegralAnyConstants`). R-B (decided, §10b): factor `R = Π Rᵢ` over ℚ (F1, M2-D7) and
work over `Kᵢ = ℚ[z]/(Rᵢ)` (degree `deg Rᵢ`; no splitting field), with the answer as implicit root sums
(GI5b, ADR 0043).

### 4.2 v1's finding: the per-root test is wrong; the per-factor test through `π_ρ`

**v0's text** (§4): "the residue divisor `Σ_{Rᵢ(β)=0} β·D_β` is defined over `Kᵢ` (one conjugate
class), its order by TD-S over `Kᵢ`, the log term `Σ β log uᵢ(β)`". Read literally (decide whether a
multiple of `D_β`, the places with residue `β`, is principal), it is **wrong**:
- **Within one factor.** `R = z² − 2`, residues `√2` at `P`, `−√2` at `P′`. `D_{√2} = P` is effective
  and nonzero, so no multiple is principal; yet the integral can be elementary (`√2·log u` with
  `div u = P − P′` up to torsion). The right divisor is `P − P′`. (ADR 0043's Q6 records the same
  slip in GI5b's v1: "the divisor of the places with residue ρ is effective and nonzero".)
- **Across factors.** Residues `√2` (from `z² − 2`) and `1 + √2` (from `z² − 2z − 1`) span `ℚ ⊕ ℚ√2`
  together; a per-factor test that ignores the other factor's residues tests the wrong divisors.

**The correct criterion** (Risch, Trager; basis-free form). Let `V` be the ℚ-span of all residues and
`Δ = Σ_P res_P ⊗ P ∈ V ⊗ Div`. The integral is elementary iff for **every** ℚ-linear `λ : V → ℚ`, a
multiple of `Σ_P λ(res_P)·P` is principal (and then the remainder is decided over ℚ). The forward
direction is **M2-S9 `trager_span`** (A.4), generalizing M1-S9 (`trager_super`, `λ = id` on ℚ).

**R-B's per-factor form.** For a root `ρ` of `Rᵢ`, let `π_ρ : V → ℚ(ρ)` average over the conjugates
over `ℚ(ρ)`: `π_ρ(v) = −nextCoeff/deg` of `v`'s minimal polynomial over `ℚ(ρ)` (**M2-D8 `avgOver`**).
It is ℚ-linear, well defined on `V`, and `π_{σρ} ∘ σ = σ ∘ π_ρ`. Then:
- `Δᵢ := (π_ρ ⊗ 1)(Δ) = Σ_P π_ρ(res_P)·P` is a divisor with coefficients in `Kᵢ`, defined over `Kᵢ`
  (invariant under `Gal(·/ℚ(ρ))`); its `ℚ`-coordinates in the basis `1, ρ, …, ρ^{d−1}` are `d` ℚ-divisors
  `Δ_{i,0}, …, Δ_{i,d−1}` over `Kᵢ` (**M2-D9 `resDivNF`**).
- **M2-S11 `avgOver_separates`:** the maps `π_ρ` (one root per factor suffices, the others are
  conjugate) followed by coordinates **separate `V`**. Proof (Frobenius reciprocity): `N = ∩_ρ ker π_ρ`
  is a `G`-submodule of `V` with `N^{H_ρ} = π_ρ(N) = 0` for every `ρ`, so `N` shares no constituent
  with any `ℚ[G/H_ρ]`; but `V` is a quotient of `⊕_ρ ℚ[G/H_ρ]` (`e_ρ ↦ ρ`), so `N = 0`.
- So **the integral is elementary iff every `Δ_{i,k}` is torsion over `Kᵢ`** (and the remainder is
  elementary over ℚ): "only if" by M2-S9 with `λ = coord_k ∘ π_ρ`; "if" by M2-S11 (the functionals
  span `V*`, so every `λ` is a ℚ-combination of them).
- **Example.** `z² − 2`, residues `±√2`: over `ℚ(√2)`, `π_{√2}(±√2) = ±√2`, so `Δ₁ = √2·(P − P′)`, and
  the test is `P − P′` torsion (right). Rational residues `r`: `π_ρ(r) = r` for every `ρ`, so they
  enter every `Δᵢ`'s constant coordinate (the cross-factor coupling is kept).

**Computing `π_ρ` on the residues** (S5): for each pair `(i, j)`, factor `R_j` over `Kᵢ` (F2,
`Risch/AlgC/F2`); a root of the `Kᵢ`-irreducible factor `S` maps to `−S_{d−1}/(d·lc S)`, and the
places with residue a root of `S` are the fibres over `S` (over `Kᵢ`). So R-B costs, beyond v0's plan,
`Σ_{i,j}` factorizations of `R_j` over `Kᵢ` (degrees ≤ 6 on the corpus, S0-ii); this adds to R9 (§8,
R10).

### 4.3 The answer (A-D2′)

If every `Δ_{i,k}` is torsion, `N·Δ_{i,k} = div u_{i,k}` over `Kᵢ`. The log part is rebuilt by an
equivariant left inverse of `v ↦ (π_ρ(v))_ρ` (Maschke; by Frobenius it is given by ℚ-linear maps
`ψᵢ : Kᵢ → V^{H_ρ} ⊆ Kᵢ`), so it has the form `Σᵢ Σ_{Rᵢ(ρ)=0} Σ_k c_{i,k}(ρ)·log u_{i,k}(ρ)` with
`c_{i,k} ∈ ℚ[z]/(Rᵢ)`: one block per factor, over `Kᵢ`. Then `g − (log part)′` is residue-free and M1⁰'s
path decides it over ℚ (ADR 0043 Q6 step 5). **A-D2′ `AlgAntider2`** (A.2): `v` and a list of blocks
`(μ_b, [(c, u)])`, each read as `Σ_{μ_b(ρ)=0} Σ c(ρ)·log u(ρ)`; a rational log term is the block
`μ = z`. **A-D5′ `AlgResult2.Holds`** sums over **all** roots of each `μ_b` (as GI5b's `rootPart`),
where A-D5 had one `∃ ρ`; at `μ = z` the two agree (M2-S0 `toR2_holds`). It is a signed-off
definition change (ADR 0052's A-D2, A-D5, A-D6), made as new types beside the old ones so milestone
1's statements stand (Q2, §10c).

### 4.4 The combination case (D1, S5c)

No rational base point and irrational residues: TD-S for `Δ_{i,k}` over `Kᵢ` needs a base point over
`Kᵢ` or route (a) over `Kᵢ`. Route (a)'s point is over `ℚ(α)`; TD-S runs over the compositum
`Kᵢ(α)` (a primitive element by F2), at a degree-1 prime of it (ADR 0057's service over `NF P`). R1:
the compositum's degree (`deg Rᵢ · n` at most); no corpus entry has measured it.

## 5. The dependency on ADR 0057's scope (b) (D6, decided: the 42-module subset)

Route (a)'s step a3 and R-B's TD-S over `Kᵢ` run M1-S12ᵇ's proof over `K`. Its roots
(`nontorsion_red`, `exists_checkK5_of`, `witnessExt_holds_of`, `exists_placeW_of`,
`exists_placeW_disc_of`) are in scope (b) modules. **D6:** S2 ports only what the `K`-side closure
walk (spike S0-i, §10b) reaches: **188 declarations in 42 G5/GC modules** (4,122 ℚ lines). It reaches
ADR 0057's signed texts K0-H5, H13, H14 (`PlaceWit`) and H8, H9, **H9′**, H15 (`PlaceWitDisc`).
**H9′ has an unrefuted gap: the likely T7 stop of S2** (R4). Not reached: K0-G8, G10, H1–H3, H6 (S2
leaves completeness out). The deferred K0 items (number-field service K0-R8–R10, P4; Schur K0-P1–P3;
GCInt over `K`) are this ADR's S1 and S4, with their signed texts unchanged.

## 6. Stages and estimate

Each stage is gated on its own (local CI, `gate_merge.sh`), after trust-base sign-off of its
statement checks.

| stage | content | estimate (lines) | basis |
|---|---|---|---|
| **S0** | this ADR (v1: statements, checklist); the spikes (done, §10b) | docs | — |
| **S1** | number-field service + Schur: K0-R8–R10, P1–P4 (ADR 0057 Appendix D, signed) | 1,400–3,000 | ADR 0057 D-6 row (`0057:4154`); unmeasured |
| **S2** | scope (b) subset over `K` (D6): 188 declarations, 42 modules; H9′ the likely T7 stop | 2,500–4,700 | S0-i: 4,122 ℚ lines × 0.61–1.15 (K0-3's measured ratios) |
| **S3** | route (a): `zOrder`/`nonWeierA`/`x0A` (M2-D3), M2-S2, M2-D6/S5 (Wronskian), M2-S3, `primeOKA`/`primeOfA` + M1-S23ᵃ, M2-S4, `divBC` + M2-S7, M1-S12ᵃ over `K`, the run on `S1` curves without a base point | 3,300–8,900 | a1 1,000–3,000 (spike ×2; the Wronskian 500–1,500 of it); glue 700–1,700 (spike); base change 1,000–3,000, descent 300–800 (unverified guesses); checks 300–400 |
| **S4** | GCInt executable over `K` (D.7) and `RatPart` for `NF P`, only if S5 reads residues over `K` | 0 or 1,400–2,600 | ADR 0057 D-6 row (`0057:4155`) |
| **S5** | R-B: (a) M2-D7–D9, factoring each `R_j` over each `Kᵢ`, the per-factor divisors over `Kᵢ`; (b) TD-S over `Kᵢ`, `prinOf` over `Kᵢ`, the blocks (§4.3), M2-S9, M2-S11, A-D2′ and M2-S0; (c) the combination case (D1); the run `integrateM2`, M2-S13, the headline M2-S1 | 13,100–27,200 | v0's 12,600–25,700 (M1's residue modules ≈ 15,300 ℚ lines × 0.65–1.15, plus new theory 2,700–8,100, unverified), plus §4.2's averaging maps and their Frobenius argument 500–1,500 (my estimate, unverified) |
| **total** | | **≈ 20,300–46,300** | route (a) alone (S1–S3): 7,200–16,600 |

**Calibration caveat.** Measured builds came in low: M1g at 0.34–0.5 of its estimate
(`0054:1643-1655`), K0-3 at ≈ 0.5. The low ends are plausible.

## 7. Stop triggers (each stops for the lead)

- **T1 (test headroom):** at every stage, `scripts/t1_interleave.sh` (main then branch, file by file)
  on the hand list and `t1_watch.py`'s data list; stop if a projected gate time exceeds 80% of its
  limit, or a kernel peak exceeds its cap less 2,000 MB.
- **T6 (size):** a stage's lines exceed 1.5× its upper estimate.
- **T7 (a statement false):** any signed text (this ADR's or ADR 0057's deferred texts) found false,
  or needing a hypothesis beyond its text. **H9′ in S2 is the likeliest** (§5).
- **T8 (binder classes):** a new map binder outside ADR 0057 D-4's classes, by the pinned scans
  `Test/Adr57K03Binders.lean`/`HiddenMaps.lean` extended to the new modules.
- **T10 (the service needs more):** `degOnePrimeNF`'s `realizes`/`cofinite`/`least` need more than
  the signed texts.
- **T11 (new, R-B's cost):** in S5, factoring some `R_j` over some `Kᵢ` on a corpus entry exceeds
  300 s, or a whole corpus run exceeds known debt 15's 493 s.
- **T12 (new, §4.2):** M2-S11's Frobenius argument or M2-S9's derivation from Liouville needs more
  than its text (e.g. a hypothesis on the residues' field), before S5(b) builds on it.
- **M2-specific (v0's, kept):** a corpus residue factor of degree > 8 (S0-ii: none; the largest is 6).

## 8. Risks

- **R1 Relative factorization (D1).** The combination case factors over `ℚ(α, β)`; F2 covers simple
  extensions of ℚ (`Risch/AlgC/F2/Defs.lean:91`). Mitigation: a primitive element of the compositum.
- **R2 Performance over `NF P`.** 9–10× slower arithmetic, inverses ~1000× (`0052:252-258`);
  `ordRed`'s worst case 493 s at `p = 101` (known debt 15).
- **R3 `Ŵ ≢ 0`.** M2-S5/S3's proof is new to the repo (§3.3).
- **R4 Class-A lemmas needing hypotheses.** K0-H9′'s unrefuted gap: the likely T7 stop in S2.
  K0-H6's `hspan` is not reached (D6).
- **R5 M1-S12's amendment.** The signed text is retired for M1-S12ᵃ (D2); its consumers (none
  built) are unaffected; ADR 0054's record says so.
- **R6 Debt 21 interaction.** S2/S5 add copied chains unless they land after debt 21's G5 stages.
- **R7 Answer-type change.** A-D2′ is a signed-off definition change (ADR 0052). v1 adds it beside
  A-D2 (Q2); every `Holds`-reading statement of milestone 2 uses A-D5′.
- **R8 Memory headroom.** `import Risch` peaks near 5.75 GB in the gate's container; re-run
  `scripts/check_memory_headroom.py` at each stage.
- **R9 F2 on degree-6 residue fields (S5).** One fibre factorization over a degree-6 `Kᵢ`: 88.7 s at
  the median (11 entries; max 221.6 s; S0-ii); a run factors several (known debt 26).
- **R10 (new, §4.2) R-B's extra factorizations.** `π_ρ` needs each `R_j` factored over each `Kᵢ`:
  for a corpus entry with factors of degrees `[6, 6]`, two sextic factorizations over sextic fields
  beyond R9's fibres. Not measured; T11 watches it. Mitigation: skip `(i, j)` pairs where `R_j` is
  linear (`π_ρ(r) = r`), and `i = j`'s known root `z − ρ`.

## 9. Pre-sign-off checklist (CLAUDE.md)

Run on v1's draft (`~/scratch/adr58/v1/AppA.lean`, `Tests.lean`; §11 has the commands and outputs).

### 9.1 Rule 9c table

| input of | input | kind |
|---|---|---|
| `integrateM2` | `inp` | problem data |
| route (a) | `x₀` | computed: `x0A` (the first `zOrder k` with `nonWeierA`) |
| route (a) | `α`, `K = ℚ(α)` | proof only (the run never builds `K`) |
| route (a) | `p` | computed: `primeOfA`'s least prime past `B` (`B` as M1's: `witBound`, `sepBound` of the computed support) |
| both | `gw` | computed (`gwOf`, `normXgcd`); any Bézout pair is accepted (`hgw`) |
| both | `s`, `m` | computed (`resDivOf`; over `Kᵢ`, `resDivNF`) |
| both | `N` | computed (`ordRed`, over `𝔽_p` at a degree-1 prime) |
| R-B | the factors `Rᵢ` | computed (`resFactors`: `factorQ` of `resPoly (upper (red inp))`) |
| R-B | `R_j`'s factors over `Kᵢ` | computed (F2's `factorSystemNF`; its certificates are checked, ADR 0056) |
| R-B | `π_ρ`'s values, `Δ_{i,k}` | computed from the factors (§4.2) |
| R-B | `u_{i,k}`, the coefficients `c_{i,k}` | computed (`prinOf` over `Kᵢ`; linear algebra, §4.3) |
| D1 | the compositum's primitive element | computed (F2) |

No input is supplied by a producer: `integrateM2` takes none (as `integrateM1`).

### 9.2 Degenerate settings (machine-checked where computable: Tests.lean)

| setting | expected | check |
|---|---|---|
| `Ŵ(x₀) = 0` at the first integer (`y³ = x⁴ + 1`: `Ŵ(0) = 0`, `Ŵ(1) = 5/9`) | `nonWeierA` false at 0, true at 1; `x0A` moves on | `#guard`s |
| `T(x₀) = 0` (`y² = x³ − x`: `x₀ ∈ {0, 1, −1}`) | `nonWeierA` false there | `#guard`s |
| `y_A ∈ {2, −3, 1/2, 0}` in M2-S2 | the identity holds (at `0` both sides `0`) | `#guard`s |
| `a` a perfect `n`-th power (`y² = x³ + 1`, `x₀ = 0`, `a = 1`) | every good prime is a route (a) prime (`K = ℚ`: the base point's path) | `#guard` at `p = 7` |
| `a = −1`, `n = 2` | route (a) primes are `≡ 1 (mod 4)`; `goodRed5` alone accepts `p = 7`, `primeOKA` rejects it | `#guard`s |
| `a` non-integral (`3/2`) in `powResMod` | reads `num`, `den` | `#guard` |
| `deg Rᵢ = 1` for every `i` (rational residues) | `π_ρ = id`: one divisor over ℚ, M1's path (M2-S13) | M2-S13 owed (§9.4) |
| residues `β`, `−β` in one factor | `Δ` uses `P − P′`, not `P` (§4.2's example) | S5's test (F2 over `ℚ(√2)`); not computable in v1 (`avgOver` is semantic) |
| ℚ-dependent residues across factors (`√2`, `1 + √2`) | coupled through `π_ρ` | S5's test |
| zero residue divisor | `isMonoZ`: M1⁰'s path (unchanged) | `integrateM2`'s body |
| `y_A = 0` / `T(x₀) = 0` in M1-S12ᵃ | excluded by `ha` (`pUnit`) | statement |

### 9.3 Honest-input controls

- Route (a): on `y² = x³ − 1` (no base point, `basePt = none` by `#guard`), `primeOfA` finds a prime
  (`#guard … isSome`), so route (a) is not refused; on `y³ = x⁴ + 1` (genus 3), `x₀ = 1`, `p = 31`
  passes all four of `primeOKA`'s conjuncts (`#guard`). Each conjunct is also shown rejecting alone,
  with the other three checked true (`goodRed5` at `p = 3, 9`; `pUnit a` at `x₀ = 2, p = 7`; the left
  inverses at the Weierstrass point `x₀ = 0` and at `x₀ = 7` mod `7`), and the search's lower end
  (`primeOfA … 0 7 40 = some 11`, though `7` passes).
- R-B: an elementary integrand with residues `±√2` on `y² = x³ + 1` must reach `integral`, not
  `notElementary` (S5's path test; needs `integrateM2`'s body).

### 9.4 No unstated signatures

Every stage's lemmas are in Appendix A, **except** (owed, each with its stage's sign-off):
- **M2-S10**, the place form of M2-D9's bridge (as M1-S19 over `Kᵢ`, through a `DOver` for
  `Risch.GC.K` places): fixed with M2-D9's body in S5. v1 states M2-S10a (`avgOver_mem`, `π_ρ` lands
  in `ℚ(ρ)`).
- **M2-S13** (`integrateM2` agrees with `integrateM1` on `S1b`) and the run's branch lemmas: with
  `resBranch2`'s body (S3, S5).
- **The bodies** of `divBC` (M2-D10, S3), `resDivNF` (M2-D9, S5) and `resBranch2` (M2-D2b, S3 and
  S5): definitions with statements depending on them, each signed off with its stage.

### 9.5 Path coverage

End-to-end tests owed (S3, S5): (a) a corpus entry on `y² = ±x³ − 1` through route (a); (b) one with
residues in `ℚ(√d)` through R-B; (c) the combination (D1). v1's `#guard`s cover route (a)'s run pieces
on `y² = x³ − 1` up to the prime.

### 9.6 Stand-ins

None.

### 9.7 Failure-site table

| failure site | excluded by |
|---|---|
| route (a) picks a Weierstrass point or `T(x₀) = 0` | `nonWeierA`, `exists_nonWeierA`, `x0A` |
| the route (a) prime has no degree-1 prime of `ℚ(α)` above it (no `n`-th root of `a` mod `p`) | `primeOKA`, `powResMod`, `primeOfA_spec` |
| TD-S claimed at a prime route (a) does not prove (M1-S12 as signed) | `torsion_iff_red_a` |
| the route (a) prime search does not terminate | `exists_goodRed5_a`, `primeOfA_spec` |
| `Ŵ` read at `y_A = 1` where the point has `y_A ≠ 1` | `detQ_taylorM_scale` |
| `Ŵ ≡ 0` on some curve (no non-Weierstrass integer) | `wronskianN_ne_zero`, `exists_nonWeierA` |
| principality over `K` taken for principality over ℚ | `principal_of_baseChange`, `divBC` |
| a per-root divisor `D_β` tested where residues are ℚ-dependent (v0's slip, §4.2) | `trager_span`, `avgOver_separates`, `avgOver` |
| a log block over a constant field that is not a field | `holds2_integral_explicit`, `AlgResult2.Holds` |
| milestone 1's answers read differently under A-D5′ | `toR2_holds`, `completeOn2_of_completeOn` |
| a vacuous headline (scope through the run) | `S2`, `completeOn_M2` |

### 9.8 Mutation table

`scripts/mutate_common.py ~/scratch/adr58/v1/mutants.json` (14 mutants on the computable
definitions, M14 argued equivalent by M2-S2); output in §11.


## 10. Decisions

### 10a. The lead's decisions on draft v0 (2026-11-26), verbatim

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

### 10b. The spikes' results and the lead's decisions on them (2026-11-27)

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


### 10c. Questions for the lead on v1

1. **Q1 (§4.2): the per-factor test.** Accept the averaging maps `π_ρ` (M2-D8) and the per-factor
   divisors `Δ_{i,k}` over `Kᵢ` (M2-D9), with M2-S9 (Trager for ℚ-linear functionals) and M2-S11
   (the maps separate the span), in place of v0's per-root test? It keeps R-B's fields and adds the
   factorizations of each `R_j` over each `Kᵢ` (R10, T11).
2. **Q2 (§4.3): A-D2′ as new types beside A-D2** (`AlgAntider2`, `AlgResult2`, A-D5′, `CompleteOn2`),
   with milestone 1 transferred by M2-S0/S0b, rather than changing ADR 0052's A-D2/A-D5/A-D6 in place
   (which would restate milestone 1's built headline). Recommended: beside.
3. **Q3 (§9.4): owed statements and bodies** (M2-S10's place form, M2-S13, the bodies of `divBC`,
   `resDivNF`, `resBranch2`) signed off with their stages (S3, S5), not in this ADR's sign-off?
4. **Q4:** M1-S12ᵃ without a `nonWeierA` hypothesis (it follows from `hL` and `ha`, §3.2): fine?


## 11. Compile record and Appendix A

**Compile** (2026-11-28, against `main` `67c4ead1` built in `~/scratch/wt-debt21s4`, branch
`debt21-g5-s5` at `main`): `cat AppA.lean Tests.lean > All.lean; lake env lean All.lean` under
`MemoryMax=16G`: exit 0, no error; 16 warnings, each `declaration uses 'sorry'`: Appendix A's 13
theorems and its 3 `sorry`-bodied definitions `divBC`, `resDivNF`, `resBranch2` (owed, §9.4); none
in Appendix B.
Every `#guard` of Appendix B passes. First compile: 5 errors, fixed (`ExtensionParams` is
`CompPoly.Extension.ExtensionParams`; `PowerSeries.derivative`'s ring is implicit, `(R := K)`).
Every Mathlib and repository name of Appendix A is therefore checked to exist on the pinned versions
(rule 1).

**Failure-site table** (`python3 scripts/check_failure_sites.py <ADR> --section "9.7 Failure-site
table" --draft AppA.lean`): 11 rows ok, "failure-site check passed", exit 0.

**Mutation table** (`python3 scripts/mutate_common.py ~/scratch/adr58/v1/mutants.json --memory-max
16000`), printed output:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.7 s, peak 5327 MB)
M1 zOrder: positive branch off by one: 1 #guard failures, 0 other errors -> caught
M2 zOrder: negative branch sign: 1 #guard failures, 0 other errors -> caught
M3 nonWeierA: T(x0) clause dropped: 3 #guard failures, 0 other errors -> caught
M4 nonWeierA: Taylor determinant at y = 0: 4 #guard failures, 0 other errors -> caught
M5 nonWeierA: determinant clause dropped: 1 #guard failures, 0 other errors -> caught
M6 taylorExp: counts rows, not j: 3 #guard failures, 0 other errors -> caught
M7 powResMod: den factor dropped: 1 #guard failures, 0 other errors -> caught
M8 powResMod: exponent n - 1: 5 #guard failures, 0 other errors -> caught
M9 primeOKA: power-residue clause dropped: 1 #guard failures, 0 other errors -> caught
M10 primeOKA: goodRed5 dropped: 3 #guard failures, 0 other errors -> caught
M11 primeOKA: pUnit a dropped: 1 #guard failures, 0 other errors -> caught
M12 primeOKA: left inverses dropped: 2 #guard failures, 0 other errors -> caught
M13 primeOfA: search starts at B: 1 #guard failures, 0 other errors -> caught
M14 nonWeierA: Taylor determinant at y = 2: 0 #guard failures, 0 other errors -> survives (equivalent: M2-S2 (detQ_taylorM_scale): the determinant at y_A = 2 is 2⁻¹^taylorExp times the one at 1, a nonzero factor, so `!= 0` is unchanged)
summary: 13 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

Exit 0. Two mutants of the first spec were themselves equivalent and are recorded: M1 as first written
(`(k + 2) / 2` for `(k + 1) / 2` at odd `k`, equal under floor division; replaced by `(k + 3) / 2`),
and M4 at `y_A = 2` (kept as M14, equivalent by M2-S2; M4 now reads `y_A = 0`). The first run also
left M10–M13 surviving (no test separated `primeOKA`'s conjuncts or the search's lower end); the
tests of §9.3's second item were added for them.

### Appendix A (the draft, `~/scratch/adr58/v1/AppA.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0058 v1, Appendix A (draft): milestone 2's statements

Every new statement of ADR 0058, type-checked against `main` (proofs `sorry`: a draft, not for
`Risch/`). Names marked **new**. Namespace `Risch.AlgC.M2`.

* A.1 the scope and the headline (M2-D1, M2-D2, M2-S1);
* A.2 the answer type A-D2′ (R-B: per-factor root-sum blocks; a signed-off definition change of
  ADR 0052's A-D2, A-D5, A-D6; M2-S0 lifts milestone 1);
* A.3 route (a): the point (M2-D3, M2-S2, M2-S3), the Wronskian (M2-D6, M2-S5), the prime (M2-D4,
  M2-D5, M2-S4, M1-S23ᵃ), TD-S at a route (a) prime (M1-S12ᵃ, replacing M1-S12), base change and
  descent (M2-D10, M2-S7);
* A.4 the residue span (R-B): factors (M2-D7), the averaging map (M2-D8), Trager's theorem for
  ℚ-linear functionals (M2-S9), the averaging maps separate the span (M2-S11), the per-factor
  divisor and its bridge (M2-D9, M2-S10).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open scoped Differential

/-! ## A.1 The scope and the headline -/

/-- **M2-D1 (new). Milestone 2's scope `S₂`.** G5's curves, any residues (algebraic over ℚ: the
input is over ℚ), with or without a rational base point. A predicate on the input alone (R1). -/
def S2 (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0

/-! ## A.2 The answer type A-D2′ (R-B) -/

/-- **A-D2′ (new; replaces A-D2's `AlgAntider` for milestone 2 on).** An antiderivative
`v + Σ_b Σ_{μ_b(ρ) = 0} Σ_{(c, u) ∈ b} c(ρ)·log u(ρ)`: `v` over ℚ (read at `z = 0`), and log
blocks, each over its own constant field `ℚ[z]/(μ_b)`, as implicit root sums over the roots of
`μ_b` (GI5b's root terms, ADR 0043). A rational log term is a block with `μ = z`. -/
structure AlgAntider2 where
  v : AElt
  blocks : List (PQ × List (PQ × AElt))
deriving Inhabited

/-- **A-D3′ (new).** Answers with A-D2′'s antiderivatives; refusal reasons unchanged (A-D3). -/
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

/-- **A-D5′ (new). What an answer means.** `integral`: every block's `μ` monic and irreducible
over ℚ (the constant fields are explicit number fields, A-S4′), `v`'s denominator nonzero, at every
root `ρ` of every block's `μ` every `u`'s denominator and `u(ρ)` nonzero, and the integrand is
`v′ + Σ_b blockVal b`. `notElementary`: as A-D5. Refusals claim nothing here. -/
def AlgResult2.Holds (R : AlgReal inp Ck L) : AlgResult2 inp → Prop
  | .integral a =>
      (∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      R.kx 0 a.v.den ≠ 0 ∧
      (∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockVal R)).sum
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-- **A-S4′ (new).** In an `integral` answer that holds, every block's constant field is an
explicit number field. -/
theorem holds2_integral_explicit (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : (AlgResult2.integral a : AlgResult2 inp).Holds R) :
    ∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1) :=
  h.1

end Meaning

/-- **A-D6′ (new).** `CompleteOn` for A-D3′'s answers: A-D6's four fields, verbatim but for the
answer type. Its sign-off rules R1–R2 (ADR 0052) apply unchanged. -/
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

/-- **M2-S0 (new; milestone 1 carries over).** For answers whose `μ` is `z` (every `integral` of
`integrateM1`: `solveRest` answers with `pX`), the two meanings agree. -/
theorem toR2_holds {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (r : AlgResult inp) (hμ : ∀ a, r = .integral a → a.μ = pX) :
    (toR2 r).Holds R ↔ r.Holds R := by
  sorry

/-- **M2-S0b (new).** So milestone 1's headline transfers to A-D6′. -/
theorem completeOn2_of_completeOn (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp)
    (h : CompleteOn S run) (hμ : ∀ inp a, run inp = .integral a → a.μ = pX) :
    CompleteOn2 S (fun inp => toR2 (run inp)) := by
  sorry

/-! ## A.3 Route (a): TD-S without a rational base point -/

/-- The fixed order of integers `0, 1, −1, 2, −2, …` (the `k`-th). -/
def zOrder (k : ℕ) : ℤ := if k % 2 = 1 then (((k + 1) / 2 : ℕ) : ℤ) else -((k / 2 : ℕ) : ℤ)

/-- **M2-D3 (new). A route (a) abscissa:** `T(x₀) ≠ 0` and `Ŵ(x₀) ≠ 0`, with `Ŵ(x₀)` G5's
Taylor determinant at `y_A = 1` (G5-D4). -/
def nonWeierA (n : ℕ) (f : PQ) (x₀ : ℤ) : Bool :=
  f.eval (x₀ : ℚ) != 0 && detQ (taylorM n f x₀ 1 (supGenus n f.natDegree)) != 0

/-- **M2-S3 (new; step a1, D4 (i)).** On G5's curves a route (a) abscissa exists in the fixed
order (`Ŵ` is a nonzero rational function of `x₀`, by the Wronskian criterion M2-S5). -/
theorem exists_nonWeierA (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) :
    ∃ k, nonWeierA C.n f (zOrder k) = true := by
  sorry

/-- **M2-D3b (new). The run's abscissa:** the first in the fixed order. -/
def x0A (C : Curve) (f : PQ) (hex : ∃ k, nonWeierA C.n f (zOrder k) = true) : ℤ :=
  zOrder (Nat.find hex)

/-- The scaling exponent `e = Σ_{(i, j) ∈ holoIdx} j`. -/
def taylorExp (n d : ℕ) : ℕ := ((holoIdx n d).map Prod.snd).sum

/-- **M2-S2 (new; row scaling).** Row `(i, j)` of the Taylor matrix carries the factor `y_A⁻ʲ`
(G5-D4), and `detQ` is multilinear in rows: the determinant at `y_A` is `y_A^{−e}` times its value
at `1`, for every `K` (so for `y_A` a lift in `ℤ_p` of `y` with `yⁿ = T(x₀)`, `Ŵ(x₀) ≠ 0` decides
"non-Weierstrass" for every point over `x₀`). -/
theorem detQ_taylorM_scale (n : ℕ) (f : PQ) (x₀ yA : ℚ) (K : ℕ) :
    detQ (taylorM n f x₀ yA K) = yA⁻¹ ^ taylorExp n f.natDegree * detQ (taylorM n f x₀ 1 K) := by
  sorry

/-- **M2-D6 (new; D4: the `g`-row Wronskian, not in Mathlib).** `det (f_i^{(j)})_{i, j < g}`. -/
noncomputable def wronskianN {K : Type*} [CommRing K] {g : ℕ} (f : Fin g → PowerSeries K) :
    PowerSeries K :=
  (Matrix.of fun i j : Fin g => (⇑(PowerSeries.derivative (R := K)))^[(j : ℕ)] (f i)).det

/-- **M2-S5 (new; the Wronskian criterion, D4).** Over a field of characteristic `0`, linearly
independent power series have a nonzero Wronskian. -/
theorem wronskianN_ne_zero {K : Type*} [Field K] [CharZero K] {g : ℕ} (f : Fin g → PowerSeries K)
    (hf : LinearIndependent K f) : wronskianN f ≠ 0 := by
  sorry

/-- `y` with `yⁿ = a` mod `p` exists (`a = num/den`, `p ∤ den`): K0-P3's predicate, decided. -/
def powResMod (p n : ℕ) (a : ℚ) : Bool :=
  (List.range p).any fun y => decide (((y : ZMod p) ^ n * (a.den : ZMod p)) = (a.num : ZMod p))

/-- **M2-D4 (new). A route (a) prime at `x₀`:** `goodRed5`; `a = T(x₀)` a `p`-unit with an `n`-th
root mod `p` (so, with `p ≡ 1 (mod n)`, `Yⁿ − a` splits mod `p` and Hensel gives `y_A ∈ ℤ_pˣ`: a
degree-1 prime of `ℚ(α)`, `αⁿ = a`); and D5's left inverses of the Taylor matrix at `(x₀, 1)`
(equivalently at `(x₀, y_A)`, rows scaled by units, M2-S2). Every condition is computed from the
input, `x₀` and `p` (rule 9c). -/
def primeOKA (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  goodRed5 p n f gw && pUnit p (f.eval (x₀ : ℚ)) && powResMod p n (f.eval (x₀ : ℚ)) &&
  (List.range (supGenus n f.natDegree)).all fun d' =>
    leftInvP p ((taylorInv n f x₀ 1).take (d' + 1)) (taylorM n f x₀ 1 (d' + 1)) (d' + 1)

/-- **M2-D5 (new). The route (a) prime search** (computed): the least `p ∈ (B, B + fuel]` passing
`primeOKA`. -/
def primeOfA (C : Curve) (f : PQ) (gw : GoodW) (x₀ : ℤ) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? (primeOKA C.n f gw x₀)

/-- **M1-S23ᵃ (new; D3: M1-S23 stays, as its corollary).** Route (a) primes exist past every bound
(K0-P3 for `a = T(x₀)`, with the cofiniteness of `goodRed5`'s and D5's other conditions). -/
theorem exists_goodRed5_a (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKA C.n f gw x₀ p = true := by
  sorry

/-- **M2-S4 (new; the route (a) prime search answers, and its answer is a route (a) prime).** -/
theorem primeOfA_spec (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    (∃ fuel p, primeOfA C f gw x₀ B fuel = some p) ∧
    ∀ fuel p, primeOfA C f gw x₀ B fuel = some p →
      B < p ∧ goodRed5 p C.n f gw = true ∧ pUnit p (f.eval (x₀ : ℚ)) = true ∧
      (∃ y : ZMod p, y ^ C.n * ((f.eval (x₀ : ℚ)).den : ZMod p) = ((f.eval (x₀ : ℚ)).num : ZMod p)) ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f x₀ 1 d) d = true := by
  sorry

/-- **M1-S12ᵃ (new; D2 option (A): TD-S at a route (a) prime; supersedes M1-S12).** As M1-S12ᵇ
(`torsion_iff_red_b`), with the base point's conditions replaced by the route (a) prime's at an
integer `x₀` (no rational point needed): for a checked degree-0 support and `N ≥ 1` with `N·D̄`
principal on the reduced curve, `N·D` is principal over ℚ iff `D` is torsion. -/
theorem torsion_iff_red_a (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (x₀ : ℤ) (p : ℕ) [Fact p.Prime] (hp5 : goodRed5 p C.n f gw = true)
    (ha : pUnit p (f.eval (x₀ : ℚ)) = true)
    (hroot : ∃ y : ZMod p,
      y ^ C.n * ((f.eval (x₀ : ℚ)).den : ZMod p) = ((f.eval (x₀ : ℚ)).num : ZMod p))
    (hL : ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM C.n f x₀ 1 d) d = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
      (N • redDiv (p := p) C f D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  sorry

/-- **M2-D10 (new; base change of divisors, ℚ → `K`).** `D` pulled back to the curve over `K`:
at a place `Q` over `P` with ramification index `e`, `e·D(P)`. Its definition (through
`Risch.GC.K`'s places over `C.baseChange K`) is fixed in S3, with its own sign-off. -/
noncomputable def divBC (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (D : Divisor C) : Risch.GC.K.Divisor (C.baseChange K) :=
  sorry

/-- **M2-S7 (new; descent, step a4).** For a number field `K`, a ℚ-divisor whose base change is
principal over `K` is principal over ℚ (`L_K(D) = L_ℚ(D) ⊗ K`; M1-S25's rank argument). -/
theorem principal_of_baseChange (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (D : Divisor C)
    (h : ∃ a, Risch.GC.K.PrincipalRel (C.baseChange (Risch.NumField.NF P))
      (divBC (Risch.NumField.NF P) C D) 0 a) :
    ∃ a, PrincipalRel C D 0 a := by
  sorry

/-! ## A.4 The residue span (R-B) -/

/-- **M2-D7 (new).** The residue polynomial's irreducible factors over ℚ (F1's `factorQ`), as the
run reads them: each nonlinear one is a block's `μ`, the linear ones form the rational block. -/
def resFactors (inp : AlgInput) : List PQ :=
  (factorQ (resPoly (upper (red inp)))).map Prod.fst

section Span

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **M2-D8 (new). The averaging map `π_ρ`** (semantic): `π_ρ(v)` is the mean of the conjugates
of `v` over `ℚ(ρ)`, `−nextCoeff/deg` of `v`'s minimal polynomial over `ℚ(ρ)`. On the residues it
is computed by factoring each `R_j` over `ℚ(ρ)` (F2): a root of the `ℚ(ρ)`-factor `S` maps to
`−S_{d−1}/(d·lc S)`. -/
noncomputable def avgOver (ρ v : Ck) : Ck :=
  (-((minpoly (IntermediateField.adjoin ℚ {ρ}) v).nextCoeff : Ck)) /
    ((minpoly (IntermediateField.adjoin ℚ {ρ}) v).natDegree : Ck)

/-- **M2-S11 (new; the per-factor tests suffice).** The maps `π_ρ` (`ρ` over the roots of the
residue polynomial's factors), followed by `ℚ`-coordinates, separate the span `V` of the
residues: `v ∈ V` with `π_ρ(v) = 0` for every root `ρ` is `0` (Frobenius reciprocity: `V` is a
quotient of `⊕_ρ ℚ[G/H_ρ]`, and `∩_ρ ker π_ρ` is a `G`-submodule with no `H_ρ`-fixed vector). -/
theorem avgOver_separates (Rs : List PQ) (hRs : ∀ R ∈ Rs, CPolynomial.toPoly R ≠ 0) (v : Ck)
    (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)))
    (h0 : ∀ R ∈ Rs, ∀ ρ ∈ rootsZ Ck R, avgOver ρ v = 0) : v = 0 := by
  sorry

/-- **M2-S9 (new; Trager's theorem for ℚ-linear functionals; generalizes M1-S9).** On G5's curves,
if the `y^{≥1}` part has an elementary integral (new constants allowed), then for **every**
ℚ-linear functional `λ` on the constants, a multiple of the divisor `Σ_P λ(res_P)·P` is principal.
(M1-S9 is `λ = id` on rational residues.) -/
theorem trager_span {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) (lam : Ck →ₗ[ℚ] ℚ) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : ℚ) = (m : ℚ) * lam (p.res (R.gVal - g0Val R)) := by
  sorry

end Span

/-- **M2-D9 (new). The per-factor residue divisor over `Kᵢ = ℚ[z]/(Rᵢ)`** (computed): for each
`ℚ`-coordinate `k < deg Rᵢ`, the support (fibres of the remainder's denominator over `Kᵢ`, F2) and
the multiplicities of `coord_k(π_ρ(res_P))` (`ρ` the class of `z`), with their common denominator.
Witness type `W` of the support's irreducibility certificates over `Kᵢ`. The body is S5's (a
definition sign-off then). -/
noncomputable def resDivNF (P : CompPoly.Extension.ExtensionParams ℚ) (W : Type) (inp : AlgInput) :
    List (ℕ × Risch.GC.K.WSuppK (Risch.NumField.NF P) W × Mults) :=
  sorry

/-- **M2-S10a (new).** `π_ρ` lands in `ℚ(ρ)`: for an embedding `τ : Kᵢ → Ck`, `π_{τ(z)}(v)` is
`τ` of an element of `Kᵢ` (whose `ℚ`-coordinates M2-D9 reads). -/
theorem avgOver_mem (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (τ : Risch.NumField.NF P →+* Ck)
    (v : Ck) (hv : IsAlgebraic ℚ v) :
    ∃ a : Risch.NumField.NF P, τ a = avgOver (τ Risch.NumField.NF.gen) v := by
  sorry

/-! ## A.5 The run and the headline -/

/-- **M2-D2b (new; S3 and S5's body).** The residue branch on `S₂`: on a curve with `basePt`,
M1's branch for rational residues and the per-factor branch (A.4) for the others; on a curve
without, route (a)'s prime (A.3) in place of `primeOfB`, and the compositum `ℚ(α, β)` for the
combination case (D1, built last). A provenance body (rule 9c), signed off with S3/S5's builds. -/
def resBranch2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult2 inp :=
  sorry

/-- **M2-D2 (new). Milestone 2's run** (no producer argument): `integrateM1`'s with the
`resRational = false` refusal and `resBranch`'s `basePt = none` refusal replaced by `resBranch2`. -/
def integrateM2 (inp : AlgInput) : AlgResult2 inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if isMonoZ (resPoly (upper (red inp))) then toR2 (solveRest inp (red inp) [])
    else resBranch2 inp (red inp) h
  else .refused .outOfScope

/-- **M2-S1 (new; the headline).** -/
theorem completeOn_M2 : CompleteOn2 S2 integrateM2 := by
  sorry

end Risch.AlgC.M2
```

### Appendix B (the tests, `~/scratch/adr58/v1/Tests.lean`, verbatim; appended to Appendix A)

```lean

/-! # ADR 0058 v1: machine-checked tests of the draft's computable definitions (checklist 2, 3) -/

namespace Risch.AlgC.M2.T58
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M2

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

/-! ## The fixed order -/
#guard (List.range 7).map zOrder == [0, 1, -1, 2, -2, 3, -3]

/-! ## M2-D3 on `y³ = x⁴ + 1` (genus 3): `Ŵ(0) = 0` (a Weierstrass point), `Ŵ(1) ≠ 0` -/
abbrev T34 : PQ := q [1, 0, 0, 0, 1]
#guard superM1 (sup 3 T34)
#guard supGenus 3 T34.natDegree == 3
-- degenerate: the first integer is Weierstrass, so the search must move on
#guard nonWeierA 3 T34 0 == false
#guard nonWeierA 3 T34 1 == true
#guard detQ (taylorM 3 T34 1 1 3) == 5 / 9

-- degenerate: `T(x₀) = 0` (`y² = x³ − x` at `0, 1, −1`), the first good abscissa is `2`
abbrev Tx : PQ := q [0, -1, 0, 1]
#guard nonWeierA 2 Tx 0 == false
#guard nonWeierA 2 Tx 1 == false
#guard nonWeierA 2 Tx (-1) == false
#guard nonWeierA 2 Tx 2 == true

/-! ## M2-S2 (row scaling), checked on instances (degenerate `y_A` included) -/
#guard taylorExp 3 4 == 5
#guard detQ (taylorM 3 T34 1 2 3) == (2 : ℚ)⁻¹ ^ taylorExp 3 4 * detQ (taylorM 3 T34 1 1 3)
#guard detQ (taylorM 3 T34 1 (-3) 3) == (-3 : ℚ)⁻¹ ^ taylorExp 3 4 * detQ (taylorM 3 T34 1 1 3)
#guard detQ (taylorM 3 T34 2 (1/2) 2) == (1/2 : ℚ)⁻¹ ^ taylorExp 3 4 * detQ (taylorM 3 T34 2 1 2)
-- `y_A = 0` (`0⁻¹ = 0` in Lean): every row is `0`, both sides `0`
#guard detQ (taylorM 3 T34 1 0 3) == (0 : ℚ)⁻¹ ^ taylorExp 3 4 * detQ (taylorM 3 T34 1 1 3)

/-! ## Route (a)'s corpus curves `y² = x³ − 1` and `y² = −x³ − 1`: no base point -/
abbrev Tm : PQ := q [-1, 0, 0, 1]
abbrev Tn : PQ := q [-1, 0, 0, -1]
#guard superM1 (sup 2 Tm)
#guard (basePt (sup 2 Tm)).isNone
#guard (basePt (sup 2 Tn)).isNone
-- the first abscissa: `x₀ = 0` (`T(0) = −1`, genus 1: `Ŵ = 1`)
#guard nonWeierA 2 Tm 0 == true
#guard nonWeierA 2 Tn 0 == true

/-! ## K0-P3's predicate, decided -/
-- `−1` is a square mod `p` iff `p ≡ 1 (mod 4)`
#guard powResMod 5 2 (-1) == true
#guard powResMod 13 2 (-1) == true
#guard powResMod 7 2 (-1) == false
#guard powResMod 11 2 (-1) == false
-- cubes mod 7 are `{0, 1, 6}`
#guard powResMod 7 3 2 == false
#guard powResMod 7 3 6 == true
-- a rational `a = 3/2`: `y² · 2 = 3` mod 5 has `y = 2` (`8 ≡ 3`)
#guard powResMod 5 2 (3/2) == true

/-! ## M2-D4 / M2-D5 on `y² = x³ − 1`, `x₀ = 0`, `a = −1` -/
-- honest-input control: a route (a) prime exists and the search finds the least one
#guard (primeOfA (sup 2 Tm) Tm (gwOf Tm) 0 2 40).isSome
-- the answer is `≡ 1 (mod 4)` (an `n`-th root of `a` mod `p` is required) ...
#guard ((primeOfA (sup 2 Tm) Tm (gwOf Tm) 0 2 40).getD 0) % 4 == 1
-- ... while `goodRed5` alone also accepts `p ≡ 3 (mod 4)` primes, which `primeOKA` rejects
#guard goodRed5 7 2 Tm (gwOf Tm) == true
#guard primeOKA 2 Tm (gwOf Tm) 0 7 == false
-- degenerate: `a` an `n`-th power (`y² = x³ + 1`, `x₀ = 0`, `a = 1`): every good prime is a route
-- (a) prime at `x₀ = 0` (`K = ℚ`, the base point's path)
abbrev Tp : PQ := q [1, 0, 0, 1]
#guard goodRed5 7 2 Tp (gwOf Tp) == true
#guard primeOKA 2 Tp (gwOf Tp) 0 7 == true

/-! ## Each conjunct of `primeOKA` rejects on its own (the other three hold): mutation targets -/
-- `goodRed5` alone rejects: `p = 3` (the Bézout coefficients of `x³ + 1` are not `3`-integral), `p = 9`
#guard (pUnit 3 1, powResMod 3 2 1, goodRed5 3 2 Tp (gwOf Tp)) == (true, true, false)
#guard primeOKA 2 Tp (gwOf Tp) 0 3 == false
#guard primeOKA 2 Tp (gwOf Tp) 0 9 == false
-- `pUnit a` alone rejects: `y² = x³ − 1` at `x₀ = 2`, `a = 7`, `p = 7` (`y = 0` is an `n`-th root of `a`)
#guard (goodRed5 7 2 Tm (gwOf Tm), pUnit 7 (Tm.eval 2), powResMod 7 2 (Tm.eval 2)) == (true, false, true)
#guard primeOKA 2 Tm (gwOf Tm) 2 7 == false
-- the left inverses alone reject: `y³ = x⁴ + 1` at the Weierstrass point `x₀ = 0`, and at `x₀ = 7` mod `7`
#guard (goodRed5 7 3 T34 (gwOf T34), pUnit 7 (T34.eval 0), powResMod 7 3 (T34.eval 0)) == (true, true, true)
#guard primeOKA 3 T34 (gwOf T34) 0 7 == false
#guard (pUnit 7 (T34.eval 7), powResMod 7 3 (T34.eval 7)) == (true, true)
#guard primeOKA 3 T34 (gwOf T34) 7 7 == false
-- honest-input control on the same curve: `x₀ = 1`, `p = 31` passes all four
#guard primeOKA 3 T34 (gwOf T34) 1 31 == true
-- the search starts above `B`: `7` passes, the answer past `B = 7` is `11`
#guard primeOfA (sup 2 Tp) Tp (gwOf Tp) 0 7 40 == some 11

end Risch.AlgC.M2.T58
```

## 12. Names

**Mathlib (pinned v4.35.0), `#check`ed for v1 (§11):** `PowerSeries.derivative`, `Matrix.det`,
`Matrix.of`, `LinearIndependent`, `minpoly`, `Polynomial.nextCoeff`, `IntermediateField.adjoin`,
`Submodule.span`, `IsAlgebraic`, `ZMod`, `Nat.find`; v0's 17 (2026-11-26, `~/scratch/adr58/names.lean`,
all exist): `Nat.exists_prime_gt_modEq_one`, `hensels_lemma`, `Field.primitive_element_inf_aux`,
`Field.exists_primitive_element`, `IntermediateField.mem_adjoin_simple_iff`, `minpoly.dvd`,
`Polynomial.isRoot_cyclotomic_iff`, `Polynomial.cyclotomic`, `orderOf`, `Polynomial.wronskian` (the
two-polynomial Wronskian only), `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`,
`KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map`,
`AlgebraicClosure`, `IsAlgClosed`, `Polynomial.SplittingField`, `ZMod`, `Polynomial.eval`.

**Repository (used by Appendix A, so checked by its compile on `main`):** `superM1`, `superF`,
`basePt`, `resPoly`, `upper`, `red`, `isMonoZ`, `solveRest`, `factorQ`, `integrateM1`, `CompleteOn`,
`AlgResult`, `AlgRefuse`, `AlgReal`, `AElt`, `cval`, `AlgReal.eval`, `AlgReal.kx`, `AlgReal.gVal`,
`g0Val`, `DPlace`, `rootsZ`, `HasElementaryIntegralAnyConstants`, `goodRed5`, `GoodW`, `gwOf`, `pUnit`,
`leftInvP`, `taylorM`, `taylorInv`, `holoIdx`, `detQ`, `supGenus`, `checkSuppP`, `WSupp`, `Mults`,
`checkMults`, `degW`, `wdivFun`, `Divisor`, `PrincipalRel`, `LinEqK`, `redPoly`, `redDiv`,
`Curve.baseChange`, `Risch.GC.K.Divisor`, `Risch.GC.K.PrincipalRel`, `Risch.GC.K.WSuppK`,
`ExtensionParams`, `NF`, `NF.gen`, `pX`.

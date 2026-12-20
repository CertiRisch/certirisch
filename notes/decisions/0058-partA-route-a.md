# ADR 0058 part A: Milestone 2, route (a): TD-S without a rational base point

- **Status:** **complete** (2026-11-30): S1, S2 and S3 built and merged (S3: merge `d996e90`, local CI record
  `notes/ci-runs/d996e90….md`; build note `notes/2026-11-29-adr58a-s3-build.md`), the headline
  `completeOn_A : CompleteOn S1 integrateA` proved. Signed off (lead, 2026-11-28, §9f) as **A-v3**, with
  **amendment A1** (S3's T7 stop: `hK` in `torsion_iff_red_bK`; lead, 2026-11-29, §9g), **amendment A2**
  (`SuppFacts` in place of `checkSuppK` in `torsion_iff_red_bK` and B2; §9h) and **amendment A3** (`superM1 C`
  in B3; §9i). A-v3 is A-v2 with the confirmation's M-A1, M-A2 (two hypotheses), M-A3 (step a3's `K`-side lemma
  and bridges, §3.6), L-A1, L-A2.
- **Part A's headline:** milestone 1's **original** scope `S1` (rational residues, with or without a
  rational base point), `completeOn_A : CompleteOn S1 integrateA` (M2A-S1): ADR 0054's M1-S20 text
  with route (a) in place of the `S1b` amendment's base-point condition. The answer type is A-D2's,
  unchanged; A-D2′, `S2` and the headline `completeOn_M2` are part B's.
- **Builds on:** ADR 0052 (A-D1–A-D6), ADR 0054 (`completeOn_M1 : CompleteOn S1b integrateM1`), ADR
  0057 (K0: scope (a) merged; Appendix D's deferred texts), ADR 0038 (G5: `taylorM`, `goodRed5`).
- **Ordering:** debt 21's G5 stages (S4 merged `f79a0af`; S5 in progress) come first (lead,
  2026-11-26). Part A's S2 ports further ℚ chains, so it starts after them; S0 (this ADR) and S1 do
  not depend on them.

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

Part A covers item 2 (curves without a base point); part B covers item 1.

## 2. Scope and headline (part A)

**Today:** `completeOn_M1 : CompleteOn S1b integrateM1` (`Risch/AlgC/M1/RunNEMain.lean:170`), with
`S1 inp := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp` (`Scope.lean:37`) and
`S1b inp := S1 inp ∧ (basePt inp.C).isSome = true` (`BasePt.lean:49`).

**Part A (A.1):**
- **M2A-D1 `integrateA`:** `integrateM1` with `resBranch`'s `basePt J.C = none` refusal
  (`RunM1.lean:38-60`) replaced by route (a). Its body is S3's (a provenance body: it fixes which
  point and prime are cited, rule 9c), signed off with S3.
- **M2A-S1 `completeOn_A : CompleteOn S1 integrateA`**: ADR 0054's original M1-S20 statement
  (`0054:3633`) for the new run. The two corpus entries on `y² = ±x³ − 1` (no base point) move from
  `refused` to answered.
- **M2A-S2 `integrateA_eq`:** where `basePt` finds a point, `integrateA = integrateM1`
  (conservativity; milestone 1's answers and their tests stand).
- Still refused on `S1`'s complement as today (`RationalResidues` false: `outOfScope`, part B's
  domain; `superM1 = false`; `den = 0`).

## 3. Route (a): TD-S without a rational base point

### 3.1 The paper proof (TD-S spike, `~/scratch/spike-tds/REPORT.md` steps a1–a4; ADR 0057 §3)

- **a1, the point.** `x₀ ∈ ℤ` the first integer in the order `0, 1, −1, 2, …` (`zOrder`) with
  `T(x₀) ≠ 0` and `Ŵ(x₀) ≠ 0` (`nonWeierA`, M2-D3), where `Ŵ(x₀) = detQ (taylorM n T x₀ 1 g)` is G5's
  Taylor determinant at `y_A = 1`. `a = T(x₀)`.
- **a2, the prime.** The least prime `p > B` passing `primeOKA` (M2-D4): `goodRed5`, `a` a `p`-unit
  with an `n`-th root `y` mod `p` (K0-P3's predicate, decided by `powResMod`), and D5's left inverses
  of the Taylor matrix at `(x₀, 1)`. `goodRed5` gives `p` prime and `p ≡ 1 (mod n)`, so `p ∤ n·a` and
  `y` is a simple root of `Yⁿ − a` mod `p`. Existence: M1-S23ᵃ, from K0-P3 (ADR 0057 A.11) and the
  cofiniteness of the other conditions.
- **The field `K` (review L-3, M2-S14).** `Yⁿ − a` can be reducible without `a` being an `n`-th
  power (`Y⁴ + 4 = (Y² + 2Y + 2)(Y² − 2Y + 2)`; `Y⁶ − 8`), and the run can land there: on
  `y⁴ = x³ + x − 4` (no rational base point) `x0A = 0`, `a = −4` (Tests, `#guard`s). So **`K =
  ℚ[Y]/(F)` for `F` the monic irreducible factor of `Yⁿ − a` that has the Hensel root**: M2-S14
  `exists_hensel_factor` gives `F` and `β ∈ ℤ_p` with `β ≡ y`, `F(β) = 0`; `α` is `F`'s root in `K`,
  `[K : ℚ] = deg F ≤ n`, `A = (x₀, α)`, and `β` defines the degree-1 prime `R` of `K` above `p`
  (`σ : K →+* ℚ_p`, `α ↦ β`). M2-S7's `Irreducible P.poly` is `F`'s irreducibility. `F` depends on
  which root `y` mod `p` the proof takes: at `a` an `n`-th power, the root `a^{1/n}` gives `F = Y − a^{1/n}`
  and `K = ℚ` (the base point's path), but another root can give another factor (`Y³ − 1` with a
  primitive cube root of unity mod `p`: `F = Y² + Y + 1`). M2-S14 holds for every `y`.
- **The run never builds `K`** (review L-6, confirmed): `K`, `α`, `R` and `σ` occur in proofs only.
  The run's computations are over ℚ and `𝔽_p`: `x0A`, `primeOfA`, `ordRed` at the prime, and M1's
  checks. The same holds in part B's combination case (D1): if `Rᵢ` and `Yⁿ − a` both have simple
  roots mod `p` (both decidable over `𝔽_p`), Hensel gives embeddings of `Kᵢ` and `ℚ(α)` into `ℚ_p`, and
  the compositum they generate there (the one meant by "`Kᵢ(α)`": `Kᵢ ⊗ ℚ(α)` need not be a field)
  has a degree-1 prime above `p`. Only this direction is used (the converse fails when `p` divides a
  discriminant); the compositum is needed by the proof only. Part B's v2 drops R1 and the
  rule-9c row "the compositum's primitive element".
- **a3, over `K`.** M1-S12ᵇ's argument over `K` at `R`: Hess reduction (`exists_reducedK`, built),
  `red E = d·Ā` (RiemDAp's `eq_dA_of_linEq`, ported in S2), K′ (`kprime5K`, built), reducedness forces
  `d = 0`: the lemma is **M1-S12ᵇK `torsion_iff_red_bK`** (A.6). Its hypotheses come from the run's ℚ
  ones: `leftInvPK` at `A` by M2-S2e (§3.5); `goodRed5K`, the checked `K`-support of `divBC D`, and the
  reduction equation by the bridges B1–B3 (§3.6). So `divBC` is needed in a3, not only in a4.
- **a4, descent.** `L_K(D) = L_ℚ(D) ⊗_ℚ K`, so principal over `K` ⇒ principal over ℚ (M2-S7,
  through M2-D10's base change of divisors).

### 3.2 The M1-S12 amendment (D2: option (A))

**As signed off** (ADR 0054 Appendix A, `0054:3575`), M1-S12 `torsion_iff_red` claims TD-S at
**any** good odd prime, with no base point. That is true (the review, L-4: TD-S holds at every odd
prime of good reduction), but nothing in the plan proves it. **D2 (decided): option (A)**, the route
(a) prime's conditions as hypotheses. **M1-S12ᵃ `torsion_iff_red_a`** (A.2) is M1-S12ᵇ
`torsion_iff_red_b`'s text (signed off, built: `Risch/AlgC/M1/TorB.lean:86`) with the base point's
hypotheses replaced by the route (a) prime's at an integer `x₀`:
- `ha : pUnit p (T(x₀))`, `hroot : ∃ y : ZMod p, yⁿ·den(a) = num(a)` (K0-P3's predicate);
- `hL : ∀ d ∈ [1, g], ∃ L, leftInvP p L (taylorM n T x₀ 1 d) d` (D5's, at `y = 1`).

The run discharges every hypothesis (review L-4): `primeOfA_spec` gives `hp5`, `ha`, `hroot`, `hL`;
`goodRed5` gives `p` prime, `p ≡ 1 (mod n)`; `s`, `m`, `hred` come from the run as in M1; neither
M1-S12ᵇ nor M1-S12ᵃ has a `B` hypothesis. **M1-S12 as signed is retired** (not built), superseded by
M1-S12ᵃ (R5 names the texts that cite it).

**M1-S23 (D3, decided: kept as a corollary).** M1-S23ᵃ `exists_goodRed5_a`: for every `B` there is
`p > B` with `primeOKA`. M1-S23 follows by dropping conjuncts. **M2-S4 `primeOfA_spec`** is the run's
version.

### 3.3 Step a1 (D4: prove the Wronskian criterion), restated (review M-2)

v1's plan went from "the Wronskian of the holomorphic basis is a nonzero power series" (M2-S5) to
"`Ŵ` is not identically zero". The review (M-2) found the gap: `Ŵ(x₀)` is the series' **constant
term**, and a nonzero series with a zero constant term is exactly a Weierstrass point. v2 works at a
**generic** abscissa instead, with `d/dx₀` as the derivation (A.3):

1. **M2-D11 `taylorDetR`:** G5's Taylor determinant at `y_A = 1` computed over `ℚ(X)` at the
   generic abscissa `X` (`taylorMK` over `K = ℚ(X)`).
2. **M2-S3a `taylorDetR_eval` (specialization):** at `x₀` with `T(x₀) ≠ 0`, `taylorDetR`'s
   denominator does not vanish and its value is `Ŵ(x₀)` (the entries' denominators are powers of
   `T(x₀)` and factorials).
3. **M2-S3b `taylorDetR_normal` (the `y_A = 1` normalization):** for `gcd(n, deg T) = 1`
   (confirmation M-A1: otherwise `holoIdx` has fewer rows than `supGenus` columns; `n = 3`, `T = x³ + 1`
   is a counterexample, `#guard`ed), in a differential field with `x′ = 1`, `x` transcendental, `yⁿ = T(x)`: `taylorRow` expands `(T(x₀ + t)/T(x₀))^{−j/n}`, i.e.
   `y(x₀)ʲ·(xⁱ y⁻ʲ)(x₀ + t)`, so `taylorDetR(x) = y^e · det(coeff_k(taylor(xⁱ y⁻ʲ)))`,
   `e = taylorExp` (the factor `T(x₀)^{j/n}` the review points to).
4. **M2-S5a `det_taylorPS` (the Taylor shift):** at a generic point the `t`-coefficients are the
   derivatives of the constant term: `det(coeff_k(taylor h_i)) = Π_{k<g} 1/k! · W(h)`, `W` the
   Wronskian along `′` (M2-D6′ `wronskianD`, over a differential field; it replaces v1's power-series
   `wronskianN`).
5. **M2-S5b `holoFn_linIndep` (Kummer independence):** the `xⁱ·y⁻ʲ` are independent over the
   constants, since `1, y, …, y^{n−1}` are independent over `k[x]` (`Yⁿ − T` irreducible over
   `k(x)` for every `k`, by `gcd(n, deg T) = 1`).
6. **M2-S5′ `wronskianD_ne_zero` (the criterion):** over a differential field of characteristic 0
   whose constants are `k`, elements independent over `k` have `W ≠ 0`.
7. **M2-S3c `taylorDetR_ne_zero`:** 3–6 in a realization of the function field (`k` algebraically
   closed), so `taylorDetR ≢ 0`; then **M2-S3 `exists_nonWeierA`**: `T·num(taylorDetR)` has finitely
   many integer roots, and 2.

- **M2-S2 `detQ_taylorM_scale`** (row scaling over ℚ) as v1, and over `K` (§3.5).
- `x0A` (M2-D3b) is `zOrder (Nat.find …)`: the run's abscissa, total by M2-S3.
- **Re-estimate (M-2):** a1 = 2,100–5,500 lines (v1: 1,000–3,000): M2-S5′ 500–1,500 (v1's
  criterion, now over a differential field: Gaussian elimination to distinct valuations is replaced
  by the classical induction on `g` through `(h_g/h_1)′`), M2-S5a 200–500, M2-D11/M2-S3a 400–1,000,
  M2-S3b 600–1,500 (the binomial series of `(T(x₀ + t)/T(x₀))^{−j/n}` against the Taylor series in a
  differential field), M2-S5b 200–500, M2-S3c/M2-S3 200–500. Unverified guesses; R3.

### 3.4 Base change and descent (step a4)

- **M2-D10 `divBC`** (new definition): a ℚ-divisor of `C` pulled back to `C.baseChange K`
  (`Risch/GC/K/BaseChange.lean`, K0-B1): `e·D(P)` at a place `Q` over `P` with index `e`. **Its
  defining property is stated now** (lead, 2026-11-28, §9e): with `ι : FF C → FF (C.baseChange K)`
  the map `x ↦ x`, `y ↦ y` (unique, a ring map out of a field of characteristic 0 fixing ℚ), `Q` lies
  over `P` with index `e` iff `v_Q ∘ ι = v_P^e`; **M2-S7a `exists_place_over`**: for `K` algebraic over
  ℚ (confirmation M-A2: for `K = ℚ(t)` a place over `x − t` is trivial on `ℚ(C)`), every `Q` lies over
  some `P` with some `e ≥ 1`; **M2-S7b `divBC_spec`**: there, `divBC D Q = e·D(P)`. Together they
  determine `divBC D`, so M2-S7 has content before the body, which is S3's (signed off with S3).
- **M2-S7 `principal_of_baseChange`:** for `K = NF P`, `divBC D` principal over `K` ⇒ `D` principal
  over ℚ (M1-S25's rank argument).
- The review's M-5 for `divBC` is resolved here (M2-S7a, M2-S7b); `resDivNF`'s half is part B's.

### 3.5 M2-S2 over `K` and modulo a degree-1 prime (review M-3)

v1 stated row scaling over ℚ only, while step a3 needs the `K`-side hypothesis `leftInvPK R L
(taylorMK n T x₀ α d) d` at `A = (x₀, α)`, from the run's ℚ hypothesis `hL` at `(x₀, 1)`. v2 states
the bridge (A.4):
- **M2-S2K `taylorRowK_scale`, M2-S2K′ `detK_taylorMK_scale`:** row `(i, j)` over `K` is `y_A⁻ʲ`
  times its value at `1`; the determinant scales by `y_A^{−e}`.
- **M2-S2b `taylorMK_baseChange`:** at a rational `x₀`, `y_A = 1`, the Taylor matrix over `K` of `T`'s
  base change is the ℚ matrix mapped into `K`.
- **M2-S2c `leftInvPK_of_leftInvP`:** at a degree-1 prime `R` realized by `σ : K →+* ℚ_p`, left
  inverses mod `p` (ℚ) are left inverses mod `R`.
- **M2-S2d `leftInvPK_scale`:** for an `R`-unit `y_A`, a left inverse at `1` gives one at `y_A`:
  `scaleInvL` (computed: column `(i, j)` times `y_Aʲ`).
- **M2-S2e `leftInvPK_route_a`:** M2-S2b–d at `y_A = α`: `hL` gives the `K`-side hypothesis. It is
  the only place step a3 reads `α`.

### 3.6 Step a3's `K`-side lemma and its bridges (confirmation M-A3)

Step a3 runs M1-S12ᵇ's whole proof over `K`, so it needs every hypothesis of that proof on the
`K` side, not only `leftInvPK` (A.6):

| statement | what it gives a3 | stage | cost (lines) |
|---|---|---|---|
| **M1-S12ᵇK `torsion_iff_red_bK`** | TD-S over `K` at `R`, at the point `(x_A, y_A)`, on a checked `K`-support (`checkSuppK`, `degWK`) | S3 (on S2's subset: M1-S12ᵇ's G5/GC roots) | 450–1,200 (`TorB.lean` 145 lines, P2's support facts over `K`) |
| **B1 `goodRed5K_of_goodRed5`** | `goodRed5K R` for the mapped `T`, `gw` | S3 | 50–150 |
| **B2 `exists_checkedK_divBC`** | a checked degree-0 `K`-support of `divBC D` (`hs`, `hm`, `hdeg`, `hD` over `K`) | S3; needs S1's service, F2's `FactorSystem` over `NF P` and the checked-support completeness over `K` (ADR 0057's deferred K0-H1–H3, H6: the same modules as part B's M-4) | 1,500–4,000 (unverified) |
| **B3 `redEq_baseChange`** | the reduction equation for `N·divBC D` at `R` | S3 | 400–1,200 (unverified) |

S0-i's closure walk (D6) started at M1-S12ᵇ's own hypotheses, so it did not reach B2's support
construction; B2 is priced here and not in S2's 4,122 lines.

## 4. The dependency on ADR 0057's scope (b) (D6, decided: the 42-module subset)

Route (a)'s step a3 runs M1-S12ᵇ's proof over `K`. Its roots (`nontorsion_red`, `exists_checkK5_of`,
`witnessExt_holds_of`, `exists_placeW_of`, `exists_placeW_disc_of`) are in scope (b) modules. **D6:**
S2 ports only what the `K`-side closure walk (spike S0-i, §9b) reaches: **188 declarations in 42
G5/GC modules** (4,122 ℚ lines), reaching ADR 0057's signed texts K0-H5, H13, H14 (`PlaceWit`) and
H8, H9, **H9′**, H15 (`PlaceWitDisc`). **H9′ has an unrefuted gap: the likely T7 stop of S2** (R4).
The subset serves route (a)'s TD-S; whether part B's completeness over `Kᵢ` needs more (review M-4)
is part B's.

## 5. Stages and estimate (part A)

Each stage is gated on its own after trust-base sign-off of its statement checks.

| stage | content | estimate (lines) | basis |
|---|---|---|---|
| **S0** | this document (statements, checklist); the spikes (done, §9b) | docs | — |
| **S1** | number-field service + Schur: K0-R8–R10, P1–P4 (ADR 0057 Appendix D, signed) | 1,400–3,000 | ADR 0057 D-6 row (`0057:4154`); unmeasured |
| **S2** | scope (b) subset over `K` (D6): 188 declarations, 42 modules; H9′ the likely T7 stop | 2,500–4,700 | S0-i: 4,122 ℚ lines × 0.61–1.15 (K0-3's measured ratios) |
| **S3** | route (a): a1 (§3.3: M2-D3, M2-D11, M2-S3a–c, M2-S5′, M2-S5a–b, M2-S3), M2-S2 over ℚ and `K` (§3.5), `primeOKA`/`primeOfA` + M1-S23ᵃ, M2-S4, M2-S14, `divBC` + M2-S7a/b + M2-S7, step a3's `K`-side lemma and bridges (§3.6), M1-S12ᵃ, `integrateA` (computable), M2A-S1, M2A-S2 | 7,300–19,300 | a1 2,100–5,500 (§3.3); §3.5's bridges 300–800; §3.6 2,400–6,550; M2-S14 200–500 (Mathlib's `hensels_lemma`); glue and the run 700–1,700 (spike); base change 1,000–3,000, descent 300–800 (unverified guesses); checks 300–400 |
| **total (part A)** | | **≈ 11,200–27,000** | v1's route (a): 7,200–16,600; A-v2: 8,800–20,400 (before §3.6) |

**Calibration caveat.** Measured builds came in low: M1g at 0.34–0.5 of its estimate
(`0054:1643-1655`), K0-3 at ≈ 0.5.

## 6. Stop triggers (each stops for the lead)

- **T1 (test headroom):** at every stage, `scripts/t1_interleave.sh` on the hand list and
  `t1_watch.py`'s data list; stop if a projected gate time exceeds 80% of its limit, or a kernel peak
  exceeds its cap less 2,000 MB.
- **T6 (size):** a stage's lines exceed 1.5× its upper estimate.
- **T7 (a statement false):** any signed text (this document's or ADR 0057's deferred texts) found
  false, or needing a hypothesis beyond its text. **H9′ in S2 is the likeliest** (§4).
- **T8 (binder classes):** a new map binder outside ADR 0057 D-4's classes, by the pinned scans
  `Test/Adr57K03Binders.lean`/`HiddenMaps.lean` extended to the new modules.
- **T10 (the service needs more):** `degOnePrimeNF`'s `realizes`/`cofinite`/`least` need more than
  the signed texts.

(T11, T12 are R-B's: part B.)

## 7. Risks (part A)

- **R2 Performance over `NF P`.** 9–10× slower arithmetic, inverses ~1000× (`0052:252-258`). Route
  (a)'s run computes over ℚ and `𝔽_p` only (§3.1), so R2 bears on the proofs' kernel checks, not on
  the run.
- **R3 `Ŵ ≢ 0`.** Step a1's chain (§3.3) is new to the repo; M2-S3b (the normalization) is the
  largest piece.
- **R4 Class-A lemmas needing hypotheses.** K0-H9′'s unrefuted gap: the likely T7 stop in S2.
- **R5 M1-S12's amendment** (review L-4). The signed text M1-S12 (`0054:3575`) is retired for
  M1-S12ᵃ. Nothing built uses it (`torsion_iff_red`: no use in `Risch/`, `Test/`, `scripts/`). It is
  cited by ADR 0054's texts: the headline **M1-S20 `completeOn_M1 : CompleteOn S1 integrateM1`**
  (`0054:3633`), superseded by the `S1b` amendment and now restated for `integrateA` by M2A-S1; and the
  failure-site rows at `0054:2754` (M1e's bookkeeping lemma: "`notElementary` on `S₁` by M1-S9,
  M1-S10s, M1-S12") and `0054:2772` ("residues, not principal | M1-S9, M1-S10s, M1-S12"), which
  M1-S12ᵃ (route (a)) and M1-S12ᵇ (a base point) now cover. ADR 0054's record says so at S3's merge.
- **R6 Debt 21 interaction.** S2 adds copied chains unless it lands after debt 21's G5 stages.
- **R8 Memory headroom.** `import Risch` peaks near 5.75 GB in the gate's container; re-run
  `scripts/check_memory_headroom.py` at each stage.
- (v1's R1, the compositum's factorization, is gone: §3.1, L-6.)

## 8. Pre-sign-off checklist (CLAUDE.md)

Run on part A's draft (`~/scratch/adr58/partA/AppA.lean`, `Tests.lean`; §10 has the commands and
outputs). **Practice (lead, 2026-11-28):** the degenerate-settings rows, including call-site generality
(a statement more general than its uses) and transcendental constant fields, are run on **every new
statement** before review, not from memory. A-v2 missed M-A1 (M2-S3b off its call site) and M-A2
(M2-S7a at a transcendental `K`); both are rows below.

### 8.1 Rule 9c table

| input of | input | kind |
|---|---|---|
| `integrateA` | `inp` | problem data |
| route (a) | `x₀` | computed: `x0A` (the first `zOrder k` with `nonWeierA`) |
| route (a) | `F`, `α`, `K = ℚ[Y]/(F)`, `R`, `σ` | proof only (the run never builds them; M2-S14) |
| route (a) | `p` | computed: `primeOfA`'s least prime past `B` (`B` as M1's: `witBound`, `sepBound` of the computed support) |
| route (a) | `gw` | computed (`gwOf`, `normXgcd`); any Bézout pair is accepted (`hgw`) |
| route (a) | `s`, `m` | computed (`resDivOf`) |
| route (a) | `N` | computed (`ordRed`, over `𝔽_p`) |
| M2-S2d | `scaleInvL`'s left inverse | computed from `L`, `y_A`, `holoIdx` (proof-side) |

No input is supplied by a producer: `integrateA` takes none (as `integrateM1`).

### 8.2 Degenerate settings (machine-checked where computable: Tests.lean)

| setting | expected | check |
|---|---|---|
| `Ŵ(x₀) = 0` at the first integer (`y³ = x⁴ + 1`: `Ŵ(0) = 0`, `Ŵ(1) = 5/9`) | `nonWeierA` false at 0, true at 1; `x0A` moves on | `#guard`s |
| `T(x₀) = 0` (`y² = x³ − x`: `x₀ ∈ {0, 1, −1}`) | `nonWeierA` false there | `#guard`s |
| `y_A ∈ {2, −3, 1/2, 0}` in M2-S2 | the identity holds (at `0` both sides `0`) | `#guard`s |
| `a` a perfect `n`-th power (`y² = x³ + 1`, `x₀ = 0`, `a = 1`) | every good prime is a route (a) prime (`K = ℚ`) | `#guard` at `p = 7` |
| **`Yⁿ − a` reducible, `a` not an `n`-th power** (review L-3): `y⁴ = x³ + x − 4`, `x0A = 0`, `a = −4`, `Y⁴ + 4 = (Y² + 2Y + 2)(Y² − 2Y + 2)`; `Y⁶ − 8` | route (a) proceeds with `K = ℚ[Y]/(F)`, `deg F = 2` (M2-S14); `p = 5` passes `primeOKA`, `y = 1` a root of `Y² + 2Y + 2` mod 5 | `#guard`s (factor degrees, no base point, `x0A`, `primeOKA` at 5) |
| `a = −1`, `n = 2` | route (a) primes are `≡ 1 (mod 4)`; `goodRed5` alone accepts `p = 7`, `primeOKA` rejects it | `#guard`s |
| `a` non-integral (`3/2`) in `powResMod` | reads `num`, `den` | `#guard` |
| `y_A` not an `R`-unit in M2-S2d | excluded by `hu` (`pUnitK`) | statement |
| `y_A = 0` / `T(x₀) = 0` in M1-S12ᵃ | excluded by `ha` (`pUnit`) | statement |
| `x` algebraic in M2-S3b (a constant abscissa: the specialization, not the generic point) | excluded by `hxt` (`Transcendental ℚ x`) | statement |
| M2-S3b off its call site: `gcd(n, deg T) ≠ 1` (`n = 3`, `T = x³ + 1`: `holoIdx` 1 row, `supGenus` 2) | excluded by `hgcd` (M-A1) | `#guard`s (the counterexample; the counts agree for `gcd = 1`, `n < 7`, `d < 9`) |
| M2-S7a at a transcendental `K` (`ℚ(t)`: a place over `x − t` is trivial on `ℚ(C)`) | excluded by `hK` (`Algebra.IsAlgebraic ℚ K`, M-A2) | statement |
| every new statement of A.6 at a transcendental `K` | `torsion_iff_red_bK`: excluded by `hK` (`Algebra.IsAlgebraic ℚ K`; amendment A1, §9g: its proof reaches K0-E2 `exists_reducedK`, signed with `hK`); B2, B3 are at `K = NF P` | statement |

### 8.3 Honest-input controls

On `y² = x³ − 1` (no base point, `basePt = none` by `#guard`), `primeOfA` finds a prime (`#guard …
isSome`), so route (a) is not refused; on `y³ = x⁴ + 1` (genus 3), `x₀ = 1`, `p = 31` passes all four
of `primeOKA`'s conjuncts. Each conjunct is shown rejecting alone with the other three checked true
(`goodRed5` at `p = 3, 9`; `pUnit a` at `x₀ = 2, p = 7`; the left inverses at the Weierstrass point
`x₀ = 0` and at `x₀ = 7` mod 7), and the search's lower end (`primeOfA … 0 7 40 = some 11`, though
`7` passes). On the reducible case, `p = 5` passes (§8.2).

### 8.4 No unstated signatures

Every stage's lemmas are in Appendix A, **except** (owed, each with its stage's sign-off): the bodies
of `integrateA` (M2A-D1, computable) and `divBC` (M2-D10), both S3's (definitions with statements
depending on them); the run's branch lemmas with `integrateA`'s body. **R2 (confirmation L-A1):**
S3's statement check `#guard`s the computable `integrateA` on `y² = ±x³ − 1` (a non-refused answer,
an `integral`, a `notElementary`), so a choice run cannot satisfy M2A-S1.

### 8.5 Path coverage

End-to-end test owed (S3): a corpus entry on `y² = ±x³ − 1` through route (a), and
`y⁴ = x³ + x − 4` (the reducible `Yⁿ − a`). The draft's `#guard`s cover route (a)'s run pieces up to
the prime on both.

### 8.6 Stand-ins

None.

### 8.7 Failure-site table

| failure site | excluded by |
|---|---|
| route (a) picks a Weierstrass point or `T(x₀) = 0` | `nonWeierA`, `exists_nonWeierA`, `x0A` |
| the route (a) prime has no degree-1 prime above it (no `n`-th root of `a` mod `p`) | `primeOKA`, `powResMod`, `primeOfA_spec` |
| TD-S claimed at a prime route (a) does not prove (M1-S12 as signed) | `torsion_iff_red_a` |
| the route (a) prime search does not terminate | `exists_goodRed5_a`, `primeOfA_spec` |
| `Ŵ` read at `y_A = 1` where the point has `y_A ≠ 1` | `detQ_taylorM_scale`, `detK_taylorMK_scale` |
| `Ŵ ≡ 0` on some curve (no non-Weierstrass integer) | `taylorDetR_ne_zero`, `wronskianD_ne_zero`, `exists_nonWeierA` |
| a nonzero Wronskian series whose constant term vanishes (v1's gap, review M-2) | `det_taylorPS`, `taylorDetR_normal`, `taylorDetR_eval` |
| the holomorphic functions dependent over the constants | `holoFn_linIndep` |
| ℚ's left inverses at `(x₀, 1)` mod `p` taken for `K`'s at `(x₀, α)` mod `R` (review M-3) | `leftInvPK_route_a`, `leftInvPK_of_leftInvP`, `leftInvPK_scale`, `taylorMK_baseChange`, `taylorRowK_scale` |
| `K = ℚ(α)` not a field (`Yⁿ − a` reducible, review L-3) | `exists_hensel_factor` |
| principality over `K` taken for principality over ℚ | `principal_of_baseChange`, `divBC` |
| a `divBC` that is `0` or lands off the base change (review M-5: M2-S7 vacuous or false) | `divBC_spec`, `exists_place_over` |
| milestone 1's answers changed where a base point exists | `integrateA_eq` |
| a vacuous headline (scope through the run) | `completeOn_A`, `S1` |
| M2-S3b applied where `holoIdx`'s rows and `supGenus`'s columns differ (M-A1) | `taylorDetR_normal` |
| M2-S7a at a transcendental `K` (M-A2) | `exists_place_over` |
| step a3 run on `K`-side hypotheses the run does not supply (M-A3) | `torsion_iff_red_bK`, `goodRed5K_of_goodRed5`, `exists_checkedK_divBC`, `redEq_baseChange`, `leftInvPK_route_a` |

### 8.8 Mutation table

`python3 scripts/mutate_common.py ~/scratch/adr58/partA/mutants.json --strict-listings` (16 mutants:
v1's 14, and M15–M16 on `scaleInvL`; M14 argued equivalent by M2-S2); output in §10.

## 9. Decisions

### 9a. The lead's decisions on draft v0 (2026-11-26), verbatim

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

### 9b. The spikes' results and the lead's decisions on them (2026-11-27)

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

### 9c. The lead's decision on the review (2026-11-28), verbatim

> ADR 0058 review: copy ~/scratch/review-adr58/REPORT.md into
> notes/reviews/ with the provenance check. Split ADR 0058: part A
> (route (a)) and part B (R-B number-field residues). Part A: fix M-2
> (state the generic-x₀ Taylor-shift lemma, the y_A = 1 normalization,
> linear independence over ℚ(x₀); re-estimate), M-3 (M2-S2 over K and
> mod a degree-1 prime, the leftInvPK bridge), L-3 (reducible Yⁿ − a:
> K = ℚ[Y]/(F) for the Hensel factor; a degenerate row), L-6 (no
> compositum in the run if confirmed), L-4 (name ADR 0054's cited
> texts in R5); push and stop for a short confirmation of part A.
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

**Part A's resolutions:**

| finding | resolution in part A |
|---|---|
| M-2 | §3.3: the chain M2-D11, M2-S3a (specialization), M2-S3b (`y_A = 1` normalization), M2-S5a (Taylor shift), M2-S5b (Kummer independence), M2-S5′ (criterion over a differential field), M2-S3c; v1's power-series `wronskianN`/M2-S5 replaced; a1 re-estimated 2,100–5,500 |
| M-3 | §3.5: M2-S2K, M2-S2K′, M2-S2b, M2-S2c, M2-S2d (`scaleInvL`, computed; `#guard`, mutants M15–M16), M2-S2e |
| L-3 | §3.1: `K = ℚ[Y]/(F)`, M2-S14 `exists_hensel_factor`; degenerate row and `#guard`s on `y⁴ = x³ + x − 4` |
| L-4 | R5 names M1-S20 (`0054:3633`) and the rows at `0054:2754`, `0054:2772` |
| L-6 | confirmed (§3.1): the run builds neither `K` nor a compositum; part B's v2 drops R1 and the rule-9c row |
| M-5 (`divBC`'s half; lead's Q1 answer) | §3.4: M2-S7a `exists_place_over`, M2-S7b `divBC_spec`; failure-site row |
| M-6 (part A's half) | the mutation command now has `--strict-listings` (§10) |

### 9d. Questions for the lead (part A), answered

- **Q1** (M-5 for part A's `divBC`): state the defining property now (§9e). Done: M2-S7a, M2-S7b.
- **Q2** (part A's headline `CompleteOn S1 integrateA`): yes (§9e).

### 9e. The lead's answers (2026-11-28), verbatim

> Q1: state divBC's defining property now in part A (at each place Q
> over P with index e, divBC D Q = e·D P, as an ext/iff lemma), so
> M2-S7 has content; the body at S3. Q2: yes: part A's headline is
> completeOn_A : CompleteOn S1 integrateA (rational residues on every
> superelliptic curve, with or without a rational base point); part B
> extends to number-field residues with A-D2′ and S2. Push; the short
> confirmation of part A is starting. Debt 21: refine the standing text
> scan to match whole identifiers and ignore comments (signed off);
> re-scan, delete the theorems whose only hits were comments or
> substring matches, and continue S5.

### 9i. Amendment A3 (S3's third T7 stop, 2026-11-29): `superM1 C` in B3

**The stop.** B3 `redEq_baseChange` had no hypothesis making `f` squarefree (`superF C = some f` only fixes
the curve's shape; the two irreducibility facts do not give it), and it is false without one. The
counterexample (found by S3's B3 build, checked by hand, machine-checked in `Test/Adr58AS3B3Counter.lean`):
`C : y² = x²(x + 2)` (singular at `(0, 0)`), `K = ℚ(√2)`, `p = 7`, `σ(√2) = 3`. Over `x = 0` there is one
ℚ-place `P0` of degree 2 (`(y/x)² = x + 2 ≡ 2`) whose only point (`OverPl` reads `ℚ[x][y]`) is `(0, 0)`; the
smooth point `(7, 21)` (`21² = 7²·9`) gives a rational place `P1`; both points reduce to `(0̄, 0̄)`. For
`D = P0 − P1`, `redDiv D = 0`, so the hypothesis holds for every `N`; over `K`, `P0` splits into two places of
index 1, each with the point `(0, 0)`, so `redDivσ (divBC D) = single (0̄, 0̄) 1`, of degree 1, never linearly
equivalent to `0`.

**The lead's decision (2026-11-29), verbatim:**

> Amendment A3, signed off: add (h : superM1 C = true) to
> redEq_baseChange (B3); its only caller, torsion_iff_red_a, has it.
> Machine-check the y² = x²(x + 2), K = ℚ(√2), p = 7 counterexample as a
> permanent guard. Then, before continuing: sweep every remaining
> unbuilt signed text of part A (and part B's draft) for call-site
> generality: compare each statement's hypotheses with what its callers
> supply, and list any that drop superM1, IsAlgebraic, SuppFacts or a
> similar fact; report them all together for one amendment rather than
> one T7 at a time. Then B3, the statement check, the mutation table,
> the build note; stop for trust-base sign-off before the gate.

**The amendment.** B3 gains `(h : superM1 C = true)` after `C`'s irreducibility (A.6). No other text changes.

### 9h. Amendment A2 (S3's second T7 stop, 2026-11-29): `SuppFacts` for the `K`-support

**The stop.** B2 `exists_checkedK_divBC` concluded `checkSuppK … = true`, which includes `checkMax`'s
Round-2 conditions (c2)–(c5) (trace matrix, discriminant, Smith witnesses, the `p`-radical) over
`K = NF P`, and `checkMaxAt C.atInf` likewise. No completeness theorem for `checkMax` exists, over ℚ or
`K`: milestone 1 avoided it by design (ADR 0054 review H-1 option (a): `checkSuppP`, the closed-form
bases with (c0)–(c1) and the span equality M1-S4). §3.6 priced B2 on place-witness completeness only.
`torsion_iff_red_bK` reads its `hs` only through `checkSupp_facts`, i.e. as `SuppFacts`.

**The lead's decision (2026-11-29), verbatim:**

> Decision (A), signed off: amend torsion_iff_red_bK's hypothesis hs
> and B2's (exists_checkedK_divBC) first conjunct from checkSuppK … =
> true to SuppFacts S C B mc Bi mci s (record as an ADR 0058 part A
> amendment; torsion_iff_red_bK's proof changes by one line). Port to K
> M1's powB_span and checkC01_mcPow / checkC01_mcInf for B2's closed-form
> bases. Also: fix check_k_hyps to read every signed K text's label (M2
> amendments included, not only K0-), with a control showing it catches
> a dropped hypothesis in an M2 text; re-run it on part A's amended
> texts. Continue B2, B3, M2-S7, then torsion_iff_red_a, integrateA,
> integrateA_eq, completeOn_A; stop for trust-base sign-off before the
> gate.

**The amendment.** In A.6, `torsion_iff_red_bK`'s `hs` is `Risch.GC.K.SuppFacts S C B mc Bi mci s`
(was `checkSuppK … = true`; the old form implies the new by `checkSupp_facts`, so the lemma is more
general), and B2's first conjunct is `Risch.GC.K.SuppFacts S (C.baseChange (NF P)) B mc Bi mci sK`.
B2 is built with the closed-form bases over `K` (`powBK`, and `K` ports of M1's `powB_span`,
`checkC01_mcPow`, `checkC01_mcInf`). No other text changes.

**`check_k_hyps` widened and re-run** (the same decision). The script now reads every signed label
(`K0-…`, `M2-…`, `M1-S12ᵇK`, `Bridge B1`; whitespace in a label as `-`), and excludes `Risch/AlgC/M2/` from
the ℚ sources (a new text was otherwise compared with its own built copy; on ADR 0057 the old script
matched K0-N1 `exists_realization` against M2's helper of that name). Two new controls in
`scripts/test_check_k_hyps.py` (an `M2-`-labelled text dropping a hypothesis; a label naming no ℚ
declaration, the original found by the `K` name) fail on the old script and pass on the new. On this
document (`python3 scripts/check_k_hyps.py notes/decisions/0058-partA-route-a.md --allow
scripts/check_k_hyps_0058.allow`): exit 0, "0 K text(s) with ℚ binders absent from the K text; 32
unchecked" (the 32 are new texts with no ℚ original); without the allow file it reports exactly
`torsion_iff_red_bK`'s four replaced binders (`h`, `x₀`, `y₀`, `p`; §9g's table), now recorded in
`scripts/check_k_hyps_0058.allow`. On ADR 0057 the wider read surfaces five more texts (`G1-E1`, `G5-D2`,
`G5-D3`, `F-D2`, `C5-D1`), each a rename or a false original match, recorded with reasons in
`scripts/check_k_hyps_0057.allow`; with it, exit 0.

### 9g. Amendment A1 (S3's T7 stop, 2026-11-29): `hK` in `torsion_iff_red_bK`

**The stop.** S3 builds M1-S12ᵇK `torsion_iff_red_bK` by M1-S12ᵇ's proof over `K` through S2's ports.
Its first step, `nontorsion_redσ`, calls ADR 0057's K0-E2 `exists_reducedK`, signed with
`hK : Algebra.IsAlgebraic ℚ K`: its proof embeds `K` into `PadicAlgCl 2` by `IsAlgClosed.lift`, which
needs `K` algebraic. A-v3's text had no such hypothesis (§8.2's row argued it held over any `K` with a
realized degree-1 prime), so the text needed a hypothesis beyond itself (T7).

**The lead's decision (2026-11-29), verbatim:**

> T7 decision (A): add hK : Algebra.IsAlgebraic ℚ K to
> torsion_iff_red_bK (signed off; record as an ADR 0058 part A
> amendment; discharged at route (a)'s call sites, K = ℚ[Y]/(F)). Run
> check_k_hyps on the amended text. Continue: divBC's body with
> M2-S7a/S7b/S7 and bridges B2, B3; then torsion_iff_red_bK,
> torsion_iff_red_a, integrateA and completeOn_A; stop for trust-base
> sign-off before the gate.

**The amendment.** `torsion_iff_red_bK` gains `(hK : Algebra.IsAlgebraic ℚ K)` as its first binder
(Appendix A, A.6); §8.2's transcendental-`K` row now reads "excluded by `hK`". Its only caller is
M1-S12ᵃ's proof at `K = NF P` (`P` from the Hensel factor `F`, M2-S14), a number field, so `hK` is
discharged there and no other signed text changes. (S3 also notes, without a text change: S2's
certificate lemmas `kprime5_ofK`/`checkK5_sound_ofK` take a `DegOnePrimeSystem K` only to recover the
realized prime; S3 restates them at a given `R`, `σ`, as proof-internal helpers.)

**`check_k_hyps` on the amended text** (checklist item 15). The script reads only docstrings labelled
`**K0-…`, so on this document it checks nothing (`python3 scripts/check_k_hyps.py
notes/decisions/0058-partA-route-a.md`: "0 K text(s) with ℚ binders absent from the K text; 0
unchecked", exit 0). Run instead on an extract of the amended `torsion_iff_red_bK` relabelled
`**K0-M1S12bK (\`torsion_iff_red_b\`)**` (`~/scratch/adr58s3/khyps_extract.md`), against `main`'s
`torsion_iff_red_b` (`Risch/AlgC/M1/TorB.lean`), exit 1, reporting four ℚ binders absent from the K
text, each replaced as the signed docstring says:

| ℚ binder | in the K text |
|---|---|
| `h : superM1 C = true` | its shape conditions `hgcd`, `hg` ("`superM1`'s shape conditions are `hgcd`, `hg`"); squarefreeness from `hgw` (Bézout, in both texts) |
| `x₀ y₀ : ℚ` (with `hA : basePt C = some (x₀, y₀)`) | the point `xA yA : K` with `hA : yA ^ C.n = f.eval xA` (route (a): `(x₀, α)`, no rational point) |
| `p : ℕ` (with `[Fact p.Prime]`) | the degree-1 prime `R` (`[Fact R.p.Prime]`) realized by `σ` (`hR`) |

No hypothesis of the ℚ original is lost: `hp5`, `hx`, `hy`, `hL`, `hs`, `hm`, `hdeg`, `hD`, `hN`, `hred`
appear in their generic forms (`goodRed5K`, `pIntK`, `pUnitK`, `leftInvPK`, `checkSuppK`, `degWK`,
`redPolyσ`/`redDivσ`).

### 9f. The lead's sign-off (2026-11-28), verbatim

> ADR 0058 part A confirmation: copy ~/scratch/review-adr58/REPORT.md
> (the part-A confirmation; REPORT-v1.md already recorded) into
> notes/reviews/ with the provenance check. Part A signed off, with:
> M-A1 Nat.gcd n f.natDegree = 1 added to M2-S3b (the n = 3, x³ + 1
> counterexample as a guard); M-A2 Algebra.IsAlgebraic ℚ K added to
> M2-S7a. Add to the checklist practice: the degenerate-settings rows
> (call-site generality; transcendental constant fields) are run on
> every new statement before review, not from memory. M-A3 before S3
> starts: state the K-side TD-S lemma a3 applies with all its
> hypotheses and each ℚ → K bridge (goodRed5K; the checked K-support
> for divBC D with hD_K/hdeg_K; the reduction equation), stated or
> placed in a stage with its cost. L-A1: integrateA computable at S3,
> R2 guards on y² = ±x³ − 1. L-A2 the two wording fixes. Merge part A
> docs-only under the lock. Then build S1 (the number-field service and
> Schur, signed texts), stopping for trust-base sign-off before its
> gate; part B v2 afterwards.

**The confirmation's resolutions** (`notes/reviews/2026-11-28-adr58-partA.md`):

| finding | resolution |
|---|---|
| M-A1 | `hgcd : Nat.gcd n f.natDegree = 1` in M2-S3b; the `n = 3`, `x³ + 1` counterexample and the `gcd = 1` count control as `#guard`s; degenerate row |
| M-A2 | `hK : Algebra.IsAlgebraic ℚ K` in M2-S7a; degenerate row |
| M-A3 | §3.6, A.6: M1-S12ᵇK `torsion_iff_red_bK` with all its hypotheses; B1 `goodRed5K_of_goodRed5`, B2 `exists_checkedK_divBC` (with `hD`/`hdeg` over `K`), B3 `redEq_baseChange`; placed in S3 and priced (S3 now 7,300–19,300) |
| L-A1 | `integrateA` is a `def` (computable body at S3); R2 guards on `y² = ±x³ − 1` owed by S3's statement check (§8.4) |
| L-A2 | §3.1: "only ⇐ is used" and the compositum meant; `F` depends on the root `y` (`Y³ − 1`) |
| practice | §8's preamble; CLAUDE.md checklist item 2 |

## 10. Compile record and Appendix A

**Compile** (2026-11-28, against `main` `67c4ead1`, built in `~/scratch/wt-adr58main`):
`cat AppA.lean Tests.lean > All.lean; lake env lean All.lean` under `MemoryMax=16G`: exit 0, no
error; 29 warnings, each `declaration uses 'sorry'`: 27 theorems and the 2 `sorry`-bodied definitions
`integrateA` (a computable `def`), `divBC` (owed, §8.4); none in Appendix B. Every `#guard` passes. One test's expected
value was wrong as first written (`holoIdx 3 4` is `[(0, 1), (0, 2), (1, 2)]`) and was corrected
before this run.

**Failure-site table** (`python3 scripts/check_failure_sites.py <this file> --section "8.7
Failure-site table" --draft ~/scratch/adr58/partA/AppA.lean`): 14 rows ok, "failure-site check
passed", exit 0.

**Mutation table** (`nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr58/partA/mutants.json
--strict-listings --memory-max 16000`), printed output:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.8 s, peak 5370 MB)
M1 zOrder: positive branch off by one: 1 #guard failures, 0 other errors -> caught
M2 zOrder: negative branch sign: 1 #guard failures, 0 other errors -> caught
M3 nonWeierA: T(x0) clause dropped: 3 #guard failures, 0 other errors -> caught
M4 nonWeierA: Taylor determinant at y = 0: 5 #guard failures, 0 other errors -> caught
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
M15 scaleInvL: scales by y_A^i, not y_A^j: 1 #guard failures, 0 other errors -> caught
M16 scaleInvL: unscaled: 1 #guard failures, 0 other errors -> caught
summary: 15 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

### Appendix A (the draft, `~/scratch/adr58/partA/AppA.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0058 part A (route (a)), Appendix A (draft): every new statement

Type-checked against `main` (proofs `sorry`: a draft, not for `Risch/`). Namespace `Risch.AlgC.M2`.

* A.1 part A's headline: milestone 1's original scope `S1` (rational residues, with or without a
  rational base point), through route (a);
* A.2 route (a): the point, the prime, TD-S at a route (a) prime, base change and descent (v1's A.3);
* A.3 (review M-2) step a1's proof chain: the Wronskian over a differential field, the Taylor shift,
  the generic Taylor determinant and its specialization, the `y_A = 1` normalization, Kummer
  independence;
* A.4 (review M-3) M2-S2 over `K` and modulo a degree-1 prime: the `leftInvPK` bridge;
* A.5 (review L-3) the Hensel factor of a reducible `Yⁿ − a`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open scoped Differential

/-! ## A.1 Part A's headline -/

/-- **M2A-D1 (new). Part A's run:** `integrateM1` with `resBranch`'s `basePt J.C = none` refusal
replaced by route (a) (A.2). Its body is S3's, **computable** (R2: `x0A` through `Nat.find`,
`primeOfA`; S3's statement check `#guard`s it on `y² = ±x³ − 1`), signed off with S3 (a provenance
body: it fixes the cited prime and point, rule 9c). -/
def integrateA (inp : AlgInput) : AlgResult inp := sorry

/-- **M2A-S1 (new; part A's headline).** Milestone 1's original scope `S1` (ADR 0054's M1-S20 text,
`0054:3633`): rational residues, with or without a rational base point. -/
theorem completeOn_A : CompleteOn S1 integrateA := by
  sorry

/-- **M2A-S2 (new; conservativity).** Where a rational base point exists, part A's run is
milestone 1's. -/
theorem integrateA_eq (inp : AlgInput) (h : (basePt inp.C).isSome = true) :
    integrateA inp = integrateM1 inp := by
  sorry

/-! ## A.2 Route (a): TD-S without a rational base point -/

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
at a place `Q` over `P` with ramification index `e`, `e·D(P)` (M2-S7a, M2-S7b state this now; lead,
2026-11-28). Its body is S3's, signed off with S3. -/
noncomputable def divBC (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (D : Divisor C) : Risch.GC.K.Divisor (C.baseChange K) :=
  sorry

/-- **M2-S7a (new; every place of the base change lies over a place of `C`, review M-5).** `ι` is
the map `FF C → FF (C.baseChange K)` with `x ↦ x`, `y ↦ y` (unique: a ring map out of a field of
characteristic 0 fixes ℚ). `Q` lies over `P` with index `e` iff `v_Q ∘ ι = v_P^e`. `K` algebraic over ℚ (confirmation M-A2: for
`K = ℚ(t)` a place over `x − t` is trivial on `ℚ(C)`). -/
theorem exists_place_over (K : Type) [Field K] [DecidableEq K] [CharZero K]
    (hK : Algebra.IsAlgebraic ℚ K) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K))
    (hy : ι (yF C) = yF (C.baseChange K)) (Q : Risch.GC.K.Place (C.baseChange K)) :
    ∃ (P : Place C) (e : ℕ), 1 ≤ e ∧
      ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (ι z) = Place.val C P z ^ e := by
  sorry

/-- **M2-S7b (new; `divBC`'s defining property, review M-5).** At a place `Q` over `P` with index
`e`, `divBC D Q = e·D(P)`. With M2-S7a (`K` algebraic) it determines `divBC D` at every place (so M2-S7 has content
before `divBC`'s body, S3). -/
theorem divBC_spec (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K))
    (hy : ι (yF C) = yF (C.baseChange K)) (D : Divisor C) (Q : Risch.GC.K.Place (C.baseChange K))
    (P : Place C) (e : ℕ) (he : 1 ≤ e)
    (hQ : ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (ι z) = Place.val C P z ^ e) :
    divBC K C D Q = (e : ℤ) * D P := by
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

/-! ## A.3 Step a1's proof chain (review M-2) -/

section Wronskian

variable {L : Type} [Field L] [CharZero L] [Differential L]

/-- **M2-D6′ (new; replaces v1's power-series `wronskianN`).** The Wronskian
`det (h_i^{(j)})_{i, j < g}` over a differential field. -/
def wronskianD {g : ℕ} (h : Fin g → L) : L :=
  (Matrix.of fun i j : Fin g => (fun z : L => z′)^[(j : ℕ)] (h i)).det

/-- **M2-S5′ (new; replaces v1's M2-S5; the Wronskian criterion).** Elements linearly independent
over the constants `k` have a nonzero Wronskian. -/
theorem wronskianD_ne_zero {k : Type} [Field k] [Algebra k L]
    (hk : ∀ c : L, c′ = 0 → c ∈ Set.range (algebraMap k L)) (hkc : ∀ c : k, (algebraMap k L c)′ = 0)
    {g : ℕ} (h : Fin g → L) (hl : LinearIndependent k h) : wronskianD h ≠ 0 := by
  sorry

/-- The Taylor series of `a` along `′`: `Σ_k a^{(k)}/k! · tᵏ` (the expansion at a generic point,
`d/dx₀` the derivation). -/
noncomputable def taylorPS (a : L) : PowerSeries L :=
  PowerSeries.mk fun k => ((k.factorial : L))⁻¹ * (fun z : L => z′)^[k] a

/-- **M2-S5a (new; the Taylor shift, M-2).** The determinant of the first `g` Taylor coefficients
is `Π_{k<g} 1/k!` times the Wronskian: at a generic `x₀` the expansion's `t`-coefficients are the
`x₀`-derivatives of its constant term, so the determinant is not a Weierstrass condition. -/
theorem det_taylorPS {g : ℕ} (h : Fin g → L) :
    (Matrix.of fun i k : Fin g => PowerSeries.coeff (k : ℕ) (taylorPS (h i))).det =
      (∏ k : Fin g, (((k : ℕ).factorial : L))⁻¹) * wronskianD h := by
  sorry

/-- The holomorphic coefficient functions `xⁱ·y⁻ʲ`, `(i, j) ∈ holoIdx n (deg f)`. -/
def holoFn (n : ℕ) (f : PQ) (x y : L) : Fin (holoIdx n f.natDegree).length → L :=
  fun r => x ^ ((holoIdx n f.natDegree)[r]).1 * (y ^ ((holoIdx n f.natDegree)[r]).2)⁻¹

/-- **M2-S5b (new; Kummer independence, M-2).** If `1, y, …, y^{n−1}` are independent over
`k[x]` (`Yⁿ − T` irreducible over `k(x)`: so over the constants, by `gcd(n, deg T) = 1`), the
`xⁱ·y⁻ʲ` are independent over `k`. -/
theorem holoFn_linIndep {k : Type} [Field k] [Algebra k L] (n : ℕ) (f : PQ) (x y : L) (hy0 : y ≠ 0)
    (hirr : ∀ c : Fin n → Polynomial k, (∑ j, Polynomial.aeval x (c j) * y ^ (j : ℕ)) = 0 → c = 0) :
    LinearIndependent k (holoFn n f x y) := by
  sorry

end Wronskian

open Classical in
/-- **M2-D11 (new; the generic Taylor determinant).** G5's Taylor determinant at `y_A = 1` over
`ℚ(X)`, at the generic abscissa `X` (`taylorMK` over `K = ℚ(X)`). -/
noncomputable def taylorDetR (n : ℕ) (f : PQ) : RatFunc ℚ :=
  Risch.GC.K.detK (Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) f)
    RatFunc.X 1 (supGenus n f.natDegree))

/-- **M2-S3a (new; specialization, M-2).** At `x₀` with `T(x₀) ≠ 0` (the entries' denominators
are powers of `T(x₀)` and factorials) the generic determinant specializes to `Ŵ(x₀)`. -/
theorem taylorDetR_eval (n : ℕ) (f : PQ) (x₀ : ℚ) (h : f.eval x₀ ≠ 0) :
    (taylorDetR n f).denom.eval x₀ ≠ 0 ∧
      RatFunc.eval (RingHom.id ℚ) x₀ (taylorDetR n f) = detQ (taylorM n f x₀ 1 (supGenus n f.natDegree)) := by
  sorry

/-- **M2-S3b (new; the `y_A = 1` normalization, M-2).** In a differential field with `x′ = 1`,
`x` transcendental and `yⁿ = T(x)`: row `(i, j)` of the generic matrix at `y_A = 1` is `yʲ` times the
Taylor coefficients of `xⁱ·y⁻ʲ` (`taylorRow` expands `(T(x₀ + t)/T(x₀))^{−j/n}`, i.e.
`y(x₀)ʲ·(xⁱ y⁻ʲ)(x₀ + t)`), so the generic determinant is `y^e` times that of the Taylor
coefficients. Needs `gcd(n, deg T) = 1` (confirmation M-A1): otherwise `holoIdx` has fewer than
`supGenus` rows (`n = 3`, `T = x³ + 1`: 1 row, 2 columns; Tests). -/
theorem taylorDetR_normal {L : Type} [Field L] [CharZero L] [Differential L] [Algebra ℚ L]
    (n : ℕ) (f : PQ) (hgcd : Nat.gcd n f.natDegree = 1) (x y : L) (hx : x′ = 1)
    (hxt : Transcendental ℚ x)
    (hy : y ^ n = Polynomial.aeval x (CPolynomial.toPoly f)) (hy0 : y ≠ 0) :
    RatFunc.eval (algebraMap ℚ L) x (taylorDetR n f) =
      y ^ taylorExp n f.natDegree *
        (Matrix.of fun r k : Fin (holoIdx n f.natDegree).length =>
          PowerSeries.coeff (k : ℕ) (taylorPS (holoFn n f x y r))).det := by
  sorry

/-- **M2-S3c (new; `Ŵ ≢ 0`, M-2).** On G5's curves the generic determinant is nonzero: M2-S3b in a
realization of the function field (constants `k` algebraically closed, `x′ = 1`), M2-S5a, M2-S5′,
M2-S5b. Then M2-S3 (`exists_nonWeierA`) follows: `T·num(taylorDetR)` has finitely many roots, and
M2-S3a. -/
theorem taylorDetR_ne_zero (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) :
    taylorDetR C.n f ≠ 0 := by
  sorry

/-! ## A.4 M2-S2 over `K` and modulo a degree-1 prime (review M-3) -/

section OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M2-S2K (new).** Row `(i, j)` of the Taylor matrix over `K` is `y_A⁻ʲ` times its value at `1`. -/
theorem taylorRowK_scale (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) (ij : ℕ × ℕ) :
    Risch.GC.K.taylorRowK n f xA yA N ij =
      (Risch.GC.K.taylorRowK n f xA 1 N ij).map (yA⁻¹ ^ ij.2 * ·) := by
  sorry

/-- **M2-S2K′ (new).** So the determinant over `K` scales by `y_A^{−e}` (M2-S2 over `K`). -/
theorem detK_taylorMK_scale (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) :
    Risch.GC.K.detK (Risch.GC.K.taylorMK n f xA yA N) =
      yA⁻¹ ^ taylorExp n f.natDegree * Risch.GC.K.detK (Risch.GC.K.taylorMK n f xA 1 N) := by
  sorry

/-- **M2-S2b (new).** At a rational abscissa, `y_A = 1`, the Taylor matrix over `K` of the base
change of `f` is the ℚ matrix mapped into `K`. -/
theorem taylorMK_baseChange (n : ℕ) (f : PQ) (x₀ : ℚ) (N : ℕ) :
    Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (Rat.castHom K) f) (x₀ : K) 1 N =
      (taylorM n f x₀ 1 N).map (·.map (Rat.castHom K)) := by
  sorry

/-- **M2-S2c (new; the mod-`p` bridge).** At a degree-1 prime `R` of `K` above `p` (realized by
`σ : K →+* ℚ_p`), ℚ's left inverses mod `p` are left inverses mod `R`. -/
theorem leftInvPK_of_leftInvP (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (L M : List (List ℚ)) (N : ℕ) (h : leftInvP R.p L M N = true) :
    Risch.GC.K.leftInvPK R (L.map (·.map (Rat.castHom K))) (M.map (·.map (Rat.castHom K))) N = true := by
  sorry

/-- The left inverse at `y_A` from one at `1`: column `r` (row `(i, j)` of the Taylor matrix)
scaled by `y_Aʲ` (computed from `L`, `y_A` and `holoIdx`). -/
def scaleInvL (n d : ℕ) (yA : K) (L : List (List K)) : List (List K) :=
  L.map fun row => List.zipWith (fun c ij => c * yA ^ ij.2) row (holoIdx n d)

/-- **M2-S2d (new; unit row scaling mod `R`).** For an `R`-unit `y_A`, a left inverse at `1` gives
one at `y_A` (`scaleInvL`). -/
theorem leftInvPK_scale (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) (L : List (List K))
    (hu : Risch.GC.K.pUnitK R yA = true)
    (h : Risch.GC.K.leftInvPK R L (Risch.GC.K.taylorMK n f xA 1 N) N = true) :
    Risch.GC.K.leftInvPK R (scaleInvL n f.natDegree yA L) (Risch.GC.K.taylorMK n f xA yA N) N = true := by
  sorry

/-- **M2-S2e (new; step a3's hypothesis).** M1-S12ᵃ's ℚ hypothesis `hL` gives the `K`-side one at
`A = (x₀, α)`, `α` an `R`-unit with `αⁿ = T(x₀)` (M2-S2b, M2-S2c, M2-S2d). -/
theorem leftInvPK_route_a (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (n : ℕ) (f : PQ) (x₀ : ℤ) (α : K) (hu : Risch.GC.K.pUnitK R α = true)
    (d : ℕ) (hL : ∃ L, leftInvP R.p L (taylorM n f x₀ 1 d) d = true) :
    ∃ L, Risch.GC.K.leftInvPK R L
      (Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (Rat.castHom K) f) ((x₀ : ℚ) : K) α d) d = true := by
  sorry

end OverK

/-! ## A.5 The Hensel factor of `Yⁿ − a` (review L-3) -/

/-- **M2-S14 (new; L-3).** At a route (a) prime, `Yⁿ − a` has an irreducible monic factor `F` over ℚ
with a root `β ∈ ℤ_p` lifting the `n`-th root `y` of `a` mod `p` (Hensel: `p ∤ n·a`, so `y` is a simple
root mod `p`). Route (a)'s `K` is `ℚ[Y]/(F)` (degree `deg F ≤ n`; `Yⁿ − a` need not be irreducible
when `a` is not an `n`-th power: `Y⁴ + 4`, `Y⁶ − 8`), and `β` is its degree-1 prime above `p`. -/
theorem exists_hensel_factor (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (hpn : ¬ p ∣ n) (a : ℚ)
    (ha : pUnit p a = true) (y : ZMod p) (hy : y ^ n * (a.den : ZMod p) = (a.num : ZMod p)) :
    ∃ F : Polynomial ℚ, F.Monic ∧ Irreducible F ∧ F ∣ (Polynomial.X ^ n - Polynomial.C a) ∧
      ∃ β : ℤ_[p], PadicInt.toZMod β = y ∧ Polynomial.aeval (β : ℚ_[p]) F = 0 := by
  sorry

/-! ## A.6 Step a3's `K`-side TD-S lemma and its ℚ → `K` bridges (confirmation M-A3) -/

section TDSK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- `degW` over `K` (`Risch.G5.degW`'s text over `WSuppK`). -/
def degWK (s : Risch.GC.K.WSuppK K W) (D : Mults) : ℤ :=
  Risch.GC.K.degEK s D + ((s.inf.places.zip D.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum

/-- **M1-S12ᵇK (new; the lemma step a3 applies).** M1-S12ᵇ `torsion_iff_red_b` over `K`, at a
degree-1 prime `R` realized by `σ`, with a `K`-rational point `A = (x_A, y_A)` (route (a):
`(x₀, α)`): its text with ℚ's checks replaced by the generic ones (`goodRed5K`, `pIntK`/`pUnitK`,
`leftInvPK`, `checkSuppK`, `redPolyσ`/`redDivσ`). `superM1`'s shape conditions are `hgcd`, `hg`. -/
theorem torsion_iff_red_bK (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (hg : 1 ≤ supGenus C.n f.natDegree) (gw : Risch.GC.K.GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (xA yA : K) (hA : yA ^ C.n = f.eval xA)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hx : Risch.GC.K.pIntK R xA = true)
    (hy : Risch.GC.K.pUnitK R yA = true)
    (hL : ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
      ∃ L, Risch.GC.K.leftInvPK R L (Risch.GC.K.taylorMK C.n f xA yA d) d = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqK C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
      (N • Risch.G5.K.redDivσ σ C f D) 0) :
    (∃ a, Risch.GC.K.PrincipalRel C (N • D) 0 a) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel C (k • D) 0 a := by
  sorry

/-- **Bridge B1 (new).** ℚ's `goodRed5` at `p = R.p` gives `goodRed5K` at `R` for the mapped `T`
and Bézout pair. -/
theorem goodRed5K_of_goodRed5 (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (n : ℕ) (f : PQ) (gw : GoodW) (h : goodRed5 R.p n f gw = true) :
    Risch.GC.K.goodRed5K R n (CPolynomial.mapRingHom (Rat.castHom K) f)
      ⟨CPolynomial.mapRingHom (Rat.castHom K) gw.s, CPolynomial.mapRingHom (Rat.castHom K) gw.t⟩ = true := by
  sorry

end TDSK

/-- **Bridge B2 (new; a checked support over `K` for `divBC D`).** From ℚ's checked degree-0 support
of `D`, a checked support over `K = NF P` of `divBC D`, of degree 0 (the ℚ places factored over `K`
through `Fs`, certified by `S`). An existence statement: S3 builds it. -/
theorem exists_checkedK_divBC {W : Type} [Inhabited W] (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S : IrrCertSystem (Risch.NumField.NF P) W)
    (Fs : FactorSystem (Risch.NumField.NF P)) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)]
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    ∃ (B : Risch.GC.OrderBasis (Risch.NumField.NF P)) (mc : Risch.GC.MaxCert (Risch.NumField.NF P))
      (Bi : Risch.GC.OrderBasis (Risch.NumField.NF P)) (mci : Risch.GC.MaxCert (Risch.NumField.NF P))
      (sK : Risch.GC.K.WSuppK (Risch.NumField.NF P) W) (mK : Mults),
      Risch.GC.K.SuppFacts S (C.baseChange (Risch.NumField.NF P)) B mc Bi mci sK ∧
      Risch.GC.K.checkMults sK mK = true ∧ degWK sK mK = 0 ∧
      ⇑(divBC (Risch.NumField.NF P) C D) = Risch.GC.K.wdivFun (C.baseChange (Risch.NumField.NF P)) sK mK := by
  sorry

/-- **Bridge B3 (new; the reduction equation over `K`).** At a degree-1 prime of `K = NF P` above
`p` (realized by `σ`), ℚ's reduction equation for `N·D` gives the one for `N·divBC D` (both reduce
to the same `𝓀[𝕂]`-points: `𝕂 ⊇ σ(K)`). -/
theorem redEq_baseChange (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (f : PQ)
    (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : Risch.NumField.NF P →+* ℚ_[p])
    (D : Divisor C) (N : ℕ)
    (hred : LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0) :
    LinEqK (C.baseChange (Risch.NumField.NF P)).n
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ (C.baseChange (Risch.NumField.NF P))
        (CPolynomial.mapRingHom (Rat.castHom _) f) (divBC (Risch.NumField.NF P) C D)) 0 := by
  sorry

end Risch.AlgC.M2
```

### Appendix B (the tests, `~/scratch/adr58/partA/Tests.lean`, verbatim; appended to Appendix A)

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

/-! ## Review L-3: `Yⁿ − a` reducible though `a` is not an `n`-th power (`K = ℚ[Y]/(F)`, M2-S14) -/
-- `Y⁴ + 4 = (Y² + 2Y + 2)(Y² − 2Y + 2)`, `Y⁶ − 8 = (Y² − 2)(Y⁴ + 2Y² + 4)`
#guard (factorQ (q [4, 0, 0, 0, 1])).map (·.1.natDegree) == [2, 2]
#guard (factorQ (q [-8, 0, 0, 0, 0, 0, 1])).map (·.1.natDegree) == [2, 4]
-- and the run reaches it: `y⁴ = x³ + x − 4` has no rational base point, `x0A = 0`, `a = −4`
abbrev T4 : PQ := q [-4, 1, 0, 1]
#guard superM1 (sup 4 T4)
#guard (basePt (sup 4 T4)).isNone
#guard nonWeierA 4 T4 0 == true
#guard T4.eval 0 == -4
-- route (a) primes exist (`p = 5`: `y = 1`, a root of `Y² + 2Y + 2` mod 5: `K` has degree 2, not 4)
#guard primeOKA 4 T4 (gwOf T4) 0 5 == true
#guard powResMod 5 4 (-4) == true
#guard (1 + 2 + 2 : ZMod 5) == 0

/-! ## M2-S2d's computed left inverse (`scaleInvL`): column `(i, j)` scaled by `y_Aʲ` -/
-- `holoIdx 3 4 = [(0, 1), (0, 2), (1, 2)]` (`3i + 4 ≤ 4j`): columns scaled by `2, 4, 4`
#guard holoIdx 3 4 == [(0, 1), (0, 2), (1, 2)]
#guard scaleInvL 3 4 (2 : ℚ) [[1, 1, 1], [1, 0, 3]] == [[2, 4, 4], [2, 0, 12]]

/-! ## Confirmation M-A1: M2-S3b needs `gcd(n, deg T) = 1` -/
-- `n = 3`, `T = x³ + 1` (`gcd = 3`): `holoIdx` has 1 row, `supGenus` 2 columns; the 1 × 2 "determinant"
-- is not the normalized one
#guard holoIdx 3 3 == [(0, 2)]
#guard supGenus 3 3 == 2
#guard detQ (taylorM 3 (q [1, 0, 0, 1]) 1 1 2) == 2
-- control: the counts agree whenever `gcd = 1` (`n < 7`, `d < 9`)
#guard (List.range 7).all fun n => (List.range 9).all fun d =>
  Nat.gcd n d != 1 || (holoIdx n d).length == supGenus n d

end Risch.AlgC.M2.T58
```

## 11. Names

**Mathlib (pinned v4.35.0), checked by Appendix A's compile on `main`:** `Matrix.det`, `Matrix.of`,
`LinearIndependent`, `PowerSeries.mk`, `PowerSeries.coeff`, `Nat.factorial`, `RatFunc`, `RatFunc.X`,
`RatFunc.eval`, `RatFunc.denom`, `Transcendental`, `Polynomial.aeval`, `Polynomial.X`,
`Polynomial.C`, `Polynomial.Monic`, `RingHom`, `Algebra.IsAlgebraic`, `Irreducible`, `PadicInt.toZMod`, `ZMod`, `Nat.find`; v0's
(2026-11-26, `~/scratch/adr58/names.lean`): `Nat.exists_prime_gt_modEq_one`, `hensels_lemma`.

**Repository (checked by the same compile):** `superM1`, `superF`, `basePt`, `integrateM1`, `S1`,
`CompleteOn`, `AlgResult`, `AlgInput`, `goodRed5`, `GoodW`, `gwOf`, `pUnit`, `leftInvP`, `taylorM`,
`taylorInv`, `holoIdx`, `detQ`, `supGenus`, `checkSuppP`, `WSupp`, `Mults`, `checkMults`, `degW`,
`wdivFun`, `Divisor`, `PrincipalRel`, `LinEqK`, `redPoly`, `redDiv`, `Curve.baseChange`,
`Risch.GC.K.Divisor`, `Risch.GC.K.PrincipalRel`, `Risch.GC.K.taylorMK`, `Risch.GC.K.taylorRowK`,
`Risch.GC.K.detK`, `Risch.GC.K.leftInvPK`, `Risch.GC.K.pUnitK`, `Risch.GC.K.DegOnePrime`,
`DegOnePrime.Realizes`, `CPolynomial.mapRingHom`, `FF`, `xF`, `yF`, `Place.val`,
`Risch.GC.K.Place`, `Risch.GC.K.Place.val`, `IrrCertSystem`, `FactorSystem`, `Risch.GC.K.checkSuppK`,
`Risch.GC.K.checkMults`, `Risch.GC.K.degEK`, `Risch.GC.K.GoodWK`, `Risch.GC.K.goodRed5K`, `Risch.GC.K.pIntK`,
`Risch.GC.K.wdivFun`, `Risch.GC.OrderBasis`, `Risch.GC.MaxCert`, `Risch.G5.K.redPolyσ`, `Risch.G5.K.redDivσ`,
`degW`, `checkSuppP`, `ExtensionParams`, `NF`, `factorQ`.

## Note (2026-12-19): section hypotheses the proved statements leave out (`Risch.Lint.DroppedHyp`)

- `Risch.G5.K.exists_kmu_equivK` leaves out the section's `hf` and `hgw` (K0-H14, S2): none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.G5.K.exists_checked_of_resMapK` leaves out the section's `hB` (K0-H6, S2): none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.G5.K.exists_checked_of_resMapK`: the flagged `hf`, `hgw` are the section's copies; the theorem binds its own, with the same names and the same types over its own variables, so the proved statement is its text exactly and the dropped copies only repeat them.
- `Risch.G5.K.ringHom_ext_OCK`: the flagged `hf`, `hgw` (K0-H5) are the section's copies; the theorem binds its own, with the same names and the same types over its own variables, so the proved statement is its text exactly and the dropped copies only repeat them.
- `Risch.G5.K.exists_resFieldK`: the flagged `hf`, `hgw` are the section's copies; the theorem binds its own, with the same names and the same types over its own variables, so the proved statement is its text exactly and the dropped copies only repeat them.

Lean leaves a section `variable` out of a theorem whose statement does not mention it. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only, and each statement's elaborated binders were listed (a `run_cmd` over `forallTelescope`). Recorded at the lead's request (2026-12-19); the fix (`include … in` or `omit … in`) is deferred, and the entries are in the proposed linter's baseline (`Risch/Lint/DroppedHypBaseline.lean`, branch `lint-dropped-hyp`).

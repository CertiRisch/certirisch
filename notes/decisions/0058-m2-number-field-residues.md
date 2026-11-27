# ADR 0058: Milestone 2: number-field residues and route (a) on superelliptic curves

- **Status:** draft v0 (S0, documentation only), 2026-11-26, with the lead's decisions D1–D7 (§9a)
  and on the spikes' results, D5 R-B and D6 the 42-module subset (§9b, 2026-11-27). Not signed off.
- **Lean texts not yet type-checked.** Every Lean text below (Appendix) is a sketch written while a
  local CI gate was running (no compiles). Every Mathlib name is listed in §11 as **unverified**
  (CLAUDE.md rule 1): each must be `#check`ed on the pinned Mathlib before sign-off.
- **Decided by the lead (2026-11-26):** draft this ADR in parallel with debt 21's S0 (docs only);
  **constant fields (inputs over a number field `K`) are out of milestone 2**; include the M1-S12
  amendment (route (a) proves TD-S only at primes where `K` has a degree-1 prime) and the
  residue-span design. ADR 0057's number-field service, Schur's lemmas and GCInt over `K` are
  **deferred to milestone 2** by the lead's decision of the same day (recorded in ADR 0057).
- **Builds on:** ADR 0052 (the algebraic-case plan: the order of work, item 4), ADR 0054
  (milestone 1: `completeOn_M1 : CompleteOn S1b integrateM1`), ADR 0056 (F2: factorization over
  `ℚ(α)`), ADR 0057 (K0: the generic stack; K0-3 scope (a) merged `2f28b73c`), ADR 0043 (GI5b:
  root sums over ℚ).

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
- `S1 inp := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp` (`Scope.lean:37`),
- `S1b inp := S1 inp ∧ (basePt inp.C).isSome = true` (`BasePt.lean:49`).

**Milestone 2's scope `S2`** (M2-D1, Appendix): `superM1 inp.C = true ∧ inp.den ≠ 0`. That is,
`S1` without `RationalResidues`, and without `basePt`. Residues are algebraic over ℚ automatically
(the input is over ℚ), so no residue predicate remains.

**Headline (M2-S1):** `completeOn_M2 : CompleteOn S2 integrateM2`.
- `integrateM2` extends `integrateM1`: the `resRational = false` refusal becomes the number-field
  residue branch (§4), and `resBranch`'s `basePt = none` refusal becomes route (a) (§3).
- **Removed `outOfScope` refusals:** `resRational inp = false`; `basePt J.C = none` in `resBranch`.
- **Still refused on `S2`:** nothing (`total`). Outside `S2`, `superM1 = false` stays `outOfScope`
  (general curves are milestone 3+), and `inp.den = 0` stays `zeroDenominator`.
- **Out of scope, stated:** constant fields (inputs over `K`); curves outside `superM1` (several
  places at infinity, non-cyclic covers).
- **Decision D1 (for the lead):** whether `S2` includes the **combination** "irrational residues
  and no rational base point". It needs the compositum `ℚ(α, β)` of the base point's field and a
  residue field (§4, risk R1). Recommended: include it in `S2` but build it last (stage S5c); if it
  proves costly, the fallback is `S2' := S2 ∧ ¬ (residues irrational ∧ basePt = none)`, refused
  with a new cited reason.

## 3. Route (a): TD-S without a rational base point

### 3.1 The paper proof (TD-S spike, `~/scratch/spike-tds/REPORT.md` steps a1–a4; ADR 0057 §3)

- **a1, the point.** `x₀ ∈ ℤ` the first integer in the fixed order `0, 1, −1, 2, …` with `T(x₀) ≠ 0`
  and `Ŵ(x₀) ≠ 0`, where `Ŵ(x₀) = detQ (taylorM n T x₀ 1 g)` is G5's Taylor determinant at `y_A = 1`
  (`Risch/G5/Defs.lean:111,123,131`). `a = T(x₀)`, `g` an irreducible factor of `Yⁿ − a` over ℚ
  (F1), `K = ℚ(α) = NF ⟨g⟩`, `A = (x₀, α) ∈ C(K)`.
- **a2, the prime.** The least odd prime `p` past the bound `B` with `goodRed5`,
  `p ∤ a·num(Ŵ(x₀))·den(Ŵ(x₀))` and `a` an `n`-th power residue mod `p` (`p ≡ 1 (mod n)` from
  `goodRed5`): K0-P3's predicate. The run checks it directly (no certificate). Hensel gives
  `α ↦ y_A ∈ ℤ_pˣ`: a degree-1 prime of `K`. Existence: K0-P1 → P2 → P3 (Schur, ADR 0057 §3).
- **a3, over `K`.** Hess reduction (`exists_reducedK`, built), `red E = d·Ā` (RiemDAp's
  `eq_dA_of_linEq`, scope (b)), K′ (`kprime5K`, built), reducedness forces `d = 0`.
- **a4, descent.** `L_K(X) = L_ℚ(X) ⊗_ℚ K`, so principal over `K` ⇒ principal over ℚ. M1-S25
  `principal_descent` (`Risch/AlgC/M1/Descent.lean:158`) may cover it through a bridge from
  `Risch.GC.K` principality to a realization (**unverified**; S0 spike item).

### 3.2 The M1-S12 amendment (lead: "route (a) proves TD-S only at primes where `K` has a degree-1 prime")

**As signed off** (ADR 0054 Appendix A, `0054:3575`), M1-S12 `torsion_iff_red` claims TD-S at
**any** good odd prime `p` (`hp5 : goodRed5 p …`, `hp2 : p ≠ 2`), with no base point. Route (a)
proves it only at a prime where the base point's field `K = ℚ(α)` has a degree-1 prime over `p`
through which `A` reduces to a non-Weierstrass point of `C̄`. At other good primes the statement may
still be true (it is the research statement), but nothing in the plan proves it.

**Options:**
- **(A) A hypothesis (recommended).** M1-S12ᵃ `torsion_iff_red_a` (Appendix A.2): M1-S12's text plus
  the run's own predicate at `p`: `x₀`, `a = T(x₀) ≠ 0`, `Ŵ(x₀) ≠ 0`, `p ∤ a·num Ŵ·den Ŵ`, and
  `∃ y : ZMod p, y ^ n · a.den = a.num` (K0-P3's predicate). Everything in the hypothesis is
  computed from the input and `p` (rule 9c): no chosen sub-problem.
- **(B) A run change only.** Keep M1-S12 unbuilt; state TD-S for `primeRunA`'s output only
  (`p := primeRunA C T B …`). Narrower than (A), and it couples the theorem to the run's search.
- **(C) Prove M1-S12 as signed.** Research (TD-S at every good prime without a base point);
  no proof plan.

**Recommendation: (A).** It states exactly what route (a) proves, at every prime with the property
(not only the run's), so the run's correctness is a separate, simpler lemma (`primeRunA_spec`). M1-S12
as signed is retired (not built), recorded as superseded by M1-S12ᵃ. **Decision D2.**

**M1-S23** (`exists_goodRed5`, `0054:3541`: good primes exist past any bound, no base point) is
**not enough** for route (a): the run needs primes with K0-P3's predicate too. It is replaced by
M1-S23ᵃ `exists_goodRed5_a` (Appendix A.3): for every `B` there is `p > B` with `goodRed5` and the
route (a) predicate, from K0-P3 plus the cofiniteness of `goodRed5`'s other conditions (ADR 0057 §3
step 4). M1-S23 as signed stays true and may still be built (it is a corollary); **Decision D3**
(retire it, or keep it).

### 3.3 Step a1: a non-Weierstrass integer `x₀` always exists

**Statement (M2-S3, Appendix A.4):** on `superM1`, there is `x₀ ∈ ℤ` with `T(x₀) ≠ 0` and
`Ŵ(x₀) ≠ 0`; and `Ŵ(x₀) ≠ 0` decides "`A` is non-Weierstrass" for every `y_A` with
`y_Aⁿ = T(x₀)` (the row-scaling lemma M2-S2: `detQ (taylorM n T x₀ y_A g) = y_A^{−e}·Ŵ(x₀)`, with
`e = Σ_j j` over the rows; machine-checked on `y³ = x⁴ + 1` in the spike's `Scale.lean`, not proved).

**Proof sketch (for review):**
1. `Ŵ` is a rational function of `x₀`: its entries are Taylor coefficients of `x^i y^{-j}` (G5's
   basis of holomorphic differentials `x^i dx / y^j`) at `x₀`, polynomial in `x₀` and `T(x₀)^{-1}`.
   So `Ŵ(x₀) = N(x₀) / T(x₀)^m` for a polynomial `N ∈ ℚ[x]`.
2. `N ≢ 0`: at a generic point the `g` holomorphic differentials are linearly independent, and the
   Taylor determinant is (up to a unit) their **Wronskian** in the local parameter `x − x₀`. In
   characteristic 0 the Wronskian of linearly independent functions is not identically 0. So the
   Weierstrass points are finite.
3. A nonzero polynomial has finitely many roots, so some integer in the fixed order has
   `T(x₀)·N(x₀) ≠ 0`.

Step 2 needs the Wronskian criterion for `g` functions; Mathlib has `Polynomial.wronskian` for pairs
only (spike; **unverified**). Two routes:
- **(i)** prove the `g`-function Wronskian criterion for formal power series over a field of
  characteristic 0 (`HasSum`-free: coefficients only), 500–1,500 raw (spike);
- **(ii)** avoid it: show `N ≢ 0` by exhibiting one `x₀` (any field element) with `N(x₀) ≠ 0`
  **per curve**. Not uniform: the run's totality needs it for all `superM1` curves, so (ii) gives
  only a checked run, not `total`.

**Question for the lead (Decision D4):** (i) is the only route to `total`; is a proof of the
Wronskian criterion (generalized, `g ≤ supGenus`) acceptable at 500–1,500 raw, or should `S2`'s
route (a) part be stated with a non-Weierstrass hypothesis decided by the run (refusing, with a new
cited reason, the curves where the first `M` integers are all Weierstrass)? Recommended: (i); the
refusal would be uncitable in practice (no corpus curve needs it) but weakens `total`.

## 4. Number-field residues: the residue-span design

**What is needed.** The Rothstein–Trager resultant `R(z) ∈ ℚ[z]` of the integrand's log part (M1's
`resPoly`) has irrational roots. Over ℚ, `integrateM1` refuses. The log part must be built over the
residues' field, and `notElementary` must be proved when no log part exists over any constant field
(`IsNotElementary` with new constants allowed, `HasElementaryIntegralAnyConstants`).

**Option R-A: one `μ`, the residues' splitting field** (Trager; ADR 0052's reading of A-D2,
`Risch/AlgC/Spec.lean:40-46`: `AlgAntider` has a single `μ` "from the residues' splitting field").
- `μ` = minimal polynomial of a primitive element of the splitting field of `R` (F1/F2 factorization
  over towers, or norm-based primitive elements).
- Pros: A-D2 unchanged; every log coefficient lives in one field `ℚ[z]/(μ)`.
- Cons: degree up to `(deg R)!`; every fibre and divisor computation is over `NF μ`, 9–10× slower
  than ℚ (ADR 0052:252-258), inverses ~1000×. The corpus' worst `deg R` decides feasibility.

**Option R-B: per-factor root sums, the remainder over ℚ** (GI5b, `Risch/GCInt5b/Defs.lean:9-23`).
- Factor `R = Π Rᵢ` over ℚ (F1). For each irreducible `Rᵢ` of degree > 1, work over
  `Kᵢ = ℚ[z]/(Rᵢ)`: the residue divisor `Σ_{Rᵢ(β)=0} β·Dβ` is defined over `Kᵢ` (one conjugate class),
  its order by TD-S over `Kᵢ`, the log term as an implicit root sum `Σ_{Rᵢ(β)=0} β log uᵢ(β)`, whose
  trace over ℚ is computed in `Kᵢ` (`ldTrace`); the remainder stays over ℚ and M1's rational path
  decides it.
- Pros: degree `deg Rᵢ`, not `(deg R)!`; no splitting field; F2 covers `ℚ(β)` (a simple extension)
  as built; the `notElementary` proof splits by factor (a ℚ-basis of the residues, per factor).
- Cons: the answer type. A-D2's single `μ` cannot hold several fields. Needs either **A-D2′**
  (a list of `(μᵢ, logsᵢ)` blocks; a signed-off definition change, ADR 0052) or **implicit root sums**
  in the answer (GI5b's `RootTerm`), with A-D5's meaning extended.

**Recommendation: R-B with A-D2′** (Decision D5; **decided R-B by the lead, 2026-11-27, on spike
S0-ii's data, §9b**), with R-A's compositum kept for the combination case of D1 only. Reason: R-A's degrees make the corpus infeasible in the worst case and multiply
every fibre cost; R-B reuses GI5b's proved meaning and F2 as built.

**Measurement plan (spike S0-ii):** on the corpus' in-`superM1` entries with irrational residues
(counted by `resRational = false`), record `deg R`, the factor degrees `deg Rᵢ`, and (via a
primitive-element computation in Python, untrusted) the splitting-field degree; plus the time of one
F2 factorization of a fibre polynomial over the largest `Kᵢ`. Decides D5 with data.

**Factorization over `K(β)`.** Fibres of the curve over a place of `Kᵢ(x)` need factoring polynomials
over `Kᵢ`: F2 does this for `Kᵢ = ℚ(β)` (simple). Relative factorization over `ℚ(α)(β)` arises only in
the combination case (D1): via a primitive element of the compositum (F2 again, larger degree) or a
relative F2. Not needed for R-B on curves with a rational base point.

## 5. The dependency on ADR 0057's scope (b), and the deferred K0 items

**Route (a) needs scope (b) modules.** ADR 0057 D-1 labelled scope (a) "torsion over `K` and TD-S
route (a)". But the TD-S proof milestone 1 built, M1-S12ᵇ `torsion_iff_red_b`, has roots
`nontorsion_red`, `exists_checkK5_of`, `witnessExt_holds_of`, `exists_placeW_of`,
`exists_placeW_disc_of` (`0054:1033`), whose modules (CompMath, CompCertK, WAssembly, PlaceWit,
PlaceWitDisc, RiemDAp, RedDeg, RiemTorsRed) are among the 41 modules only scope (b) reaches
(`~/scratch/scope-m2/bonly.txt`). None has a `K` version on `main`.

**Spike S0-i (the `K`-side closure walk):** run ADR 0057's `Walk.lean` with M1-S12ᵇ's roots (and
`eq_dA_of_linEq`) and `K0-3`'s port map, to list exactly the (b) declarations TD-S over `K` reaches.
This fixes stage S2's content; the alternative is all of scope (b) (K0-G8, K0-G10 and the class-A
lemmas), which costs little more once those modules are ported and closes D-1's open option
(Decision D6).

**Deferred to milestone 2 (lead, 2026-11-26):** ADR 0057's number-field service (K0-R8, R9 `henselRoot`,
R10 `nfAt_realizes`, P4 `exists_degOnePrimeNF`, `degOnePrimeNF`), Schur's lemmas (K0-P1–P3), and
GCInt over `K` (D.7: GI-D1–D5, H10a–d, P-a…P-g), with their signed texts unchanged. They become this
ADR's stages S1 and S4.

**Known gaps in the deferred class-A texts:** K0-H6 takes `hspan` (the generic M1-S4), which must be
proved; K0-H9′ has not been refuted (`0057:4092,4095`). Both are T7/T9 stop candidates in S2.

## 6. Stages

Each stage is gated on its own (local CI, `gate_merge.sh`), after trust-base sign-off.

| stage | content | estimate (lines) | basis |
|---|---|---|---|
| **S0** | this ADR, statements first; spikes: (i) `K`-side closure walk (§5), (ii) residue-span measurement (§4), (iii) a4's bridge to M1-S25 | spikes only | — |
| **S1** | number-field service + Schur: K0-R8–R10, P1–P4 (signed texts, ADR 0057 Appendix D) | 1,400–3,000 | ADR 0057 D-6 row (`0057:4154`); unmeasured |
| **S2** | scope (b) over `K`: the subset S0-i lists (D6, §9b): 188 declarations in 42 G5/GC modules; reaches K0-H5, H8, H9, H9′, H13–H15 (**H9′'s unrefuted gap: the likely T7 stop**) | 2,500–4,700 | S0-i: 4,122 reached ℚ lines × 0.61–1.15 (K0-3's measured ratios); was 5,700–10,900 for all of (b) |
| **S3** | route (a) end to end: a1 (M2-S2 scaling, M2-S3 existence, D4), `primeRunA` + M1-S23ᵃ, base change of supports and divisors ℚ → `K`, TD-S over `K` (M1-S12ᵃ), the descent bridge, `integrateM1` on `S1` (headline `CompleteOn S1 integrateM1a`) | 3,300–8,900 | a1 1,000–3,000 (spike ×2); glue 700–1,700 (spike); support base change 1,000–3,000 and descent bridge 300–800 (unverified guesses); checks 300–400 |
| **S4** | GCInt executable over `K` (D.7) and a `RatPart` instance for `NF P`, only if D5's design reads residues over `K` | 0 or 1,400–2,600 | ADR 0057 D-6 row (`0057:4155`) |
| **S5** | number-field residues: (a) per-factor residue divisors over `Kᵢ`; (b) `ordRed`/`prinOf`/the log term over `Kᵢ`, `notElementary` with a ℚ-basis of residues; (c) the combination case (D1); the run `integrateM2` and the headline M2-S1 | 12,600–25,700 | M1's residue-branch modules ≈ 15,300 ℚ lines × 0.65–1.15 = 9,900–17,600, plus new theory 2,700–8,100 (unverified) |
| **total** | | **≈ 19,800–44,800** | route (a) alone (S1–S3): 7,200–16,600 (S2 reduced, §9b; was 23,000–51,000 and 10,400–22,800) |

**Calibration caveat.** Measured builds came in low: M1g at 0.34–0.5 of its estimate (`0054:1643-1655`),
K0-3 at ≈ 0.5 (`Risch/G5/K`: 9,302 lines for D-6's 16,000–19,700). The low ends are plausible. S5's
port shrinks if R-B keeps the remainder over ℚ (M1⁰'s path not ported).

**Ordering against debt 21** (lead, 2026-11-26: debt 21 first). S2 and S5 port further ℚ chains;
they land after debt 21's GC stages (S1–S3) so new `K` code is written against the deduplicated
layout, or debt 21's G5 stages absorb them. S0 and S1 are independent of debt 21.

**Stop triggers** (each stops for the lead):
- **T1** (test headroom): at every stage, `scripts/t1_interleave.sh` (main then branch, file by file)
  on the hand list and `t1_watch.py`'s data list; stop if a projected gate time exceeds 80% of its
  limit or a kernel peak exceeds its cap less 2,000 MB.
- **T6** (size): a stage's lines exceed 1.5× its upper estimate.
- **T7** (a statement false): any signed text (this ADR's or ADR 0057's deferred texts) found false,
  or needing a hypothesis beyond its text.
- **T8** (binder classes): a new map binder outside ADR 0057 D-4's classes (incl. σ (kind 1) as
  widened), by the pinned scans `Test/Adr57K03Binders.lean`/`HiddenMaps.lean` extended to the new
  modules.
- **T10** (the service needs more): `degOnePrimeNF`'s `realizes`/`cofinite`/`least` need more than
  the signed texts (Newton mod `p^{k+1}` vs `hensels_lemma`; the cofiniteness of units).
- **M2-specific:** S0-ii shows a corpus residue factor of degree > 8 (fibre factorization cost),
  or S5's per-factor order search exceeds known debt 15's 493 s on a corpus entry.

## 7. Risks

- **R1 Relative factorization.** The combination case (D1) needs factoring over `ℚ(α, β)`; F2 covers
  simple extensions of ℚ only (`Risch/AlgC/F2/Defs.lean:91`). Mitigation: a primitive element of the
  compositum, or D1's fallback scope.
- **R2 Performance over `NF P`.** 9–10× slower arithmetic, inverses ~1000× (`0052:252-258`). Route
  (a)'s prime must clear more bounds, so `p` grows; `ordRed`'s worst case was 493 s at `p = 101`
  (known debt 15). Mitigation: measure in S0-ii; `ordRed`'s fast guard (debt 15) before S5.
- **R3 `Ŵ ≢ 0`.** A mathematical proof not yet in the repo (§3.3, D4).
- **R4 Class-A lemmas needing hypotheses.** K0-H9′'s unrefuted gap: the likely T7 stop in S2 (S0-i
  reaches H9′ in `PlaceWitDisc`). K0-H6's `hspan`: not reached by the subset (S0-i), so not an S2
  risk under D6.
- **R5 M1-S12's amendment.** The signed text is replaced (D2); its consumers (none built) are
  unaffected, but ADR 0054's record must say so.
- **R6 Debt 21 interaction.** S2/S5 add copied chains unless they land after debt 21 (§6).
- **R7 Answer-type change.** R-B needs A-D2′, a signed-off definition change (ADR 0052); every
  `Holds`-reading statement (A-D5, `CompleteOn.sound`) is re-stated.
- **R8 Memory headroom.** `import Risch` already peaks at about 5.75 GB in the gate's container
  (`scripts/check_memory_headroom.py`, 2026-11-26); M2's modules add to it. Re-run the check at each
  stage.
- **R9 F2 on degree-6 residue fields (S5).** One F2 factorization of a fibre polynomial over a
  degree-6 `Kᵢ` takes 88.7 s at the median (11 corpus entries; max 221.6 s; S0-ii, §9b), and a run
  factors several fibres. This is S5's main performance risk under either option, larger than the
  choice between them (known debt 26). Mitigation: measure whole runs early in S5; a faster F2 over
  sextic fields, or a run-level budget with a cited `unknown`, decided then.

## 8. Pre-sign-off checklist (CLAUDE.md): status

Pending; each item is run on the Lean draft once it is type-checked (after the gate):
1. **Rule 9c table.** Inputs of `integrateM2`, `primeRunA`, the residue branch: the input `inp`
   (problem data); `x₀`, `g`, `α`, `p` computed by fixed rules from `inp` (no witness chosen by a
   producer); F2's factor certificates (witnesses, checked); GI5b-style root terms if a producer
   supplies them (witnesses: the run must recompute `R` and its factors from `inp`). To be tabulated.
2. **Degenerate settings.** `deg R = 1` per factor (rational residues: must reduce to M1's path);
   `Ŵ(x₀) = 0` at the first integers (`y³ = x⁴ + 1`: `Ŵ(0) = 0`, `Ŵ(1) = 5/9`); `T(x₀) = 0`; `a` a
   perfect `n`-th power (then `K = ℚ`, `g` linear: route (a) must coincide with `basePt`'s path);
   `p` dividing `num Ŵ`; residues `β` and `−β` in one factor; a zero residue divisor. Machine-checked
   tests to be written in `Test/Adr58*.lean`.
3. **Honest-input controls.** For each `notElementary` exit: an elementary integrand with irrational
   residues (e.g. a `log` with coefficient `√2` on `y² = x³ + 1`) must not reach it.
4. **No unstated signatures.** Every stage's lemma is in the Appendix (to be completed in v1).
5. **Path coverage.** End-to-end tests: (a) one of the 2 corpus entries on `y² = ±x³ − 1` through
   route (a); (b) one corpus entry with residues in `ℚ(√d)` through R-B; (c) the combination, if D1
   includes it.
6. **Stand-ins.** None yet; any stand-in in a path test is recorded here.
7. **Failure-site table.** `scripts/check_failure_sites.py` on v1's draft file.
8. **Mutation table.** `scripts/mutate_common.py` on `~/scratch/adr58/mutants.json` (to be written
   with the draft file).

## 9. Decisions for the lead

1. **D1:** include the combination "irrational residues and no rational base point" in `S2`
   (recommended, built last), or exclude it with a cited refusal.
2. **D2:** the M1-S12 amendment: (A) the route (a) predicate as a hypothesis (recommended), (B) a
   run-only statement, or (C) M1-S12 as signed.
3. **D3:** M1-S23: retire it for M1-S23ᵃ, or keep it as a corollary.
4. **D4:** step a1's `Ŵ ≢ 0`: prove the Wronskian criterion (recommended, 500–1,500 raw) or state
   route (a) with a run-decided refusal.
5. **D5:** residue span: R-B with A-D2′ (recommended), or R-A (single `μ`, splitting field). Decided
   with S0-ii's data.
6. **D6:** S2 = the closure walk's subset of scope (b), or all of (b) (incl. K0-G8, K0-G10).
7. **D7:** the spikes S0-i–iii before v1 of this ADR (recommended), and their order relative to
   debt 21's S0.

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

## 10. Appendix A: statements (Lean sketches; **not type-checked**)

Namespaces follow M1 (`Risch.AlgC.M1`) and K0 (`Risch.GC.K`, `Risch.G5.K`). Names marked `-- new`
do not exist yet.

```lean
/-! A.1 Scope and headline -/

/-- **M2-D1. Milestone 2's scope `S₂`.** G5's curves, any residues (algebraic over ℚ since the
input is over ℚ), with or without a rational base point. -/
def S2 (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0          -- new

/-- **M2-S1 (the headline).** -/
theorem completeOn_M2 : CompleteOn S2 integrateM2 := by sorry                  -- new

/-! A.2 The M1-S12 amendment (option (A)) -/

/-- The route (a) predicate at `p` (K0-P3's, with the non-Weierstrass and `p ∤ a` clauses). -/
def routeAPrime (n : ℕ) (a W : ℚ) (p : ℕ) : Prop :=                           -- new
  p.Prime ∧ p % n = 1 % n ∧ ¬ p ∣ n ∧ ¬ (p : ℤ) ∣ a.num ∧ ¬ p ∣ a.den ∧
    ¬ (p : ℤ) ∣ W.num ∧ ¬ p ∣ W.den ∧
    ∃ y : ZMod p, y ^ n * (a.den : ZMod p) = (a.num : ZMod p)

/-- **M1-S12ᵃ (TD-S at a route (a) prime; supersedes M1-S12).** -/
theorem torsion_iff_red_a (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)   -- new
    (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp5 : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (x₀ : ℤ) (hT : (CPolynomial.toPoly f).eval (x₀ : ℚ) ≠ 0)
    (hW : detQ (taylorM C.n f x₀ 1 (supGenus C.n f.natDegree)) ≠ 0)
    (hpa : routeAPrime C.n ((CPolynomial.toPoly f).eval (x₀ : ℚ))
      (detQ (taylorM C.n f x₀ 1 (supGenus C.n f.natDegree))) p)
    (D : Divisor C) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
      (N • redDiv (p := p) C f D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  sorry

/-! A.3 M1-S23ᵃ: route (a) primes exist past every bound -/

theorem exists_goodRed5_a (C : Curve) (f : PQ) (hf : superF C = some f) (gw : GoodW)  -- new
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hT : (CPolynomial.toPoly f).eval (x₀ : ℚ) ≠ 0)
    (hW : detQ (taylorM C.n f x₀ 1 (supGenus C.n f.natDegree)) ≠ 0) (B : ℕ) :
    ∃ p, B < p ∧ goodRed5 p C.n f gw = true ∧
      routeAPrime C.n ((CPolynomial.toPoly f).eval (x₀ : ℚ))
        (detQ (taylorM C.n f x₀ 1 (supGenus C.n f.natDegree))) p := by
  sorry

/-! A.4 Step a1 -/

/-- **M2-S2 (row scaling).** The Taylor determinant at `y_A` is `y_A^{-e}` times its value at 1. -/
theorem detQ_taylorM_scale (n : ℕ) (f : PQ) (x₀ yA : ℚ) (hy : yA ≠ 0) (g : ℕ) :   -- new
    detQ (taylorM n f x₀ yA g) = yA ^ (-(taylorExp n g : ℤ)) * detQ (taylorM n f x₀ 1 g) := by
  sorry

/-- **M2-S3 (a non-Weierstrass integer exists; D4 (i)).** -/
theorem exists_nonWeier_int (C : Curve) (f : PQ) (hf : superF C = some f)       -- new
    (hs : superM1 C = true) :
    ∃ x₀ : ℤ, (CPolynomial.toPoly f).eval (x₀ : ℚ) ≠ 0 ∧
      detQ (taylorM C.n f x₀ 1 (supGenus C.n f.natDegree)) ≠ 0 := by
  sorry

/-! A.5 Residue span (option R-B): the answer type A-D2′ (a signed-off definition change, D5) -/

/-- **A-D2′.** Log blocks, each over its own residue field `ℚ[z]/(μᵢ)`. -/
structure AlgAntider2 where                                                     -- new
  v : AElt
  blocks : List (PQ × List (PQ × AElt))    -- (μᵢ, logs over ℚ[z]/(μᵢ))
```

`taylorExp n g` (the scaling exponent `Σ j` over the rows) is a new definition to be read off
`taylorRow` (`Risch/G5/Defs.lean`); its exact form is fixed in v1.

## 11. Unverified names

**Mathlib: all 17 `#check`ed on the pinned Mathlib (2026-11-26, `~/scratch/adr58/names.lean`, `import
Mathlib`: no errors).** `Polynomial.wronskian` is the **two-polynomial** Wronskian only
(`{R} [CommRing R] → R[X] → R[X] → R[X]`): the n-row Wronskian a1's criterion (D4) needs is not in
Mathlib and would be built here. The Lean texts themselves are still not type-checked. The names:
`Nat.exists_prime_gt_modEq_one`, `hensels_lemma`, `Field.primitive_element_inf_aux`,
`Field.exists_primitive_element`, `IntermediateField.mem_adjoin_simple_iff`, `minpoly.dvd`,
`Polynomial.isRoot_cyclotomic_iff`, `Polynomial.cyclotomic`, `orderOf`, `Polynomial.wronskian`,
`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`,
`KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map`, `AlgebraicClosure`,
`IsAlgClosed`, `Polynomial.SplittingField`, `ZMod`, `Polynomial.eval`.

**Repository (exist on `main` per the scoping, not re-`#check`ed here):** `superM1`, `S1`, `S1b`,
`basePt`, `resRational`, `integrateM1`, `resBranch`, `primeRun`, `CompleteOn`, `AlgAntider`, `AElt`,
`goodRed5`, `taylorM`, `detQ`, `nonWeier5`, `supGenus`, `redPoly`, `redDiv`, `LinEqK`, `PrincipalRel`,
`Divisor`, `superF`, `GoodW`, `principal_descent`, `exists_reducedK`, `kprime5K`, `NF`.

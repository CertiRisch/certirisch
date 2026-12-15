# ADR 0065, amendment D: C2's place producer speed (known-debt 45), with fast CompPoly division (known-debt 44's F4)

- **Status:** **approved in principle by the lead (2026-12-15)**, draft v1: D1 (G1 with G1b, G2, G3, G5; stop rule
  1,800); D2: G5 imported from `Risch/Rational/Poly.lean`; D3: verify and fall back. Build order G5 → G1 → G2 → G3 (confirmed after
  the measurements, option (a), no G2′; §6.4), after amendment C's gate and the pending measurements (§6), returning to the lead first only if those measurements
  change the picture. The lead, verbatim: "Amendment D: D1 approved in principle (G1 with G1b, G2, G3, G5; stop rule
  1,800). D2: G5 imported from Risch/Rational/Poly.lean. D3: verify and fall back. After amendment C's gate lands, run
  your pending measurements, then build in the order G5 → G1 → G2 → G3. Only come back before building if the
  measurements change the picture (e.g. G1+G2 not enough, or the degree-10 fibre still impractical)."
- **The lead's instruction (2026-12-15):** "write amendment D (a separate file, like amendment C): G1 (precision from
  e_max), G2 (Horner coefF with the monic-guarded @[csimp]), G3 (α from a first subresultant), and G5 (fast CompPoly
  division, debt 44's F4, since it now serves both), with sizes, and the effect on any pinned statements and tests,
  for my sign-off before building. G2′ only if G1+G2 aren't enough; G4 not now. Include the combined G1+G2
  measurement and the degree-10 fibre timing once you have them. Coordinate with the general-curves session (it's on
  C5c's design). And per rule 12: no profiling during your own gate."
- **Background:** `notes/2026-12-15-debt45-c2-place-producer-profile.md` (the profile and the measured fixes; its
  docs-only merge is queued behind the gate lock) and known-debt 44's scoping note (F4).
- **Branch:** `adr65-amendD` (`~/scratch/wt-adr65amD`, from `main` `69efcd3f`).

## 1. Prior decisions (rule 22)

Searched `0065-class-c.md`, the amendment C file, `0054*`, `0058*`, `0062*`, `CLAUDE.md` and `known-debt.md` for
`fibreC2`, `fibreP`, `placeP`, `ysP`, `liftYs`, `coefF`, `resNF`, `resAB`, `alphaIn`, `csimp`, "body pin" and
"precision".

- **ADR 0065 §8, decision 5:** `@[csimp]` speed-ups after measurement. The debt-45 note has the measurements for
  G1 and G2.
- **D-C2-3:** the witness format (`PlaceWK`, one `μ` over `K`) and the checker are unchanged. **Nothing here changes
  them.**
- **Amendment C, decision C2:** F4 deferred "to be bundled with F6 later". The lead now asks for F4 here as G5 ("it
  now serves both"); F6 stays deferred.
- **§18.17 (body pinning, scoped, not built):** names `fibreC2` and `supportC2` among the C2 definitions in pinned
  statements. G1 changes `fibreC2`'s body (§3.1); `supportC2`'s does not change. If the pins land first, this
  amendment updates `fibreC2`'s copy in the same merge.
- **ADR 0054 (M1) and ADR 0062 (M4):** `alphaIn`/`resNF` (M1) and `ysP`/`liftYs`/`coefF`/`placeP` (M4) are untrusted
  producer helpers. No statement check pins them, and no sign-off names them (searched). G2 and G5 are proved equal,
  and G3 keeps `alphaIn`'s output wherever its correctness lemma applies (§3.3).

## 2. What changes

| fix | where | kind | outputs |
|---|---|---|---|
| **G1** precision from the fibre's largest `e` | `Risch/GC/C2/FibreProd.lean` (`fibreC2`, `checkFibre_fibreC2`'s proof); a lemma on `fibreP`'s places' `e` (M4's `SupportP.lean` or C2) | producer (C2) | the places keep their residue data, `e` and `μ`; the expansions are shorter (`#ys` from `n·(…) + 3` down to `e_max·(…) + 3`) |
| **G2** Horner `coefF`, cached `lowᵢ(x(t))` | `Risch/AlgC/M4/P6/PlaceProdP.lean`: `ysPH`, `@[csimp] ysP_eq_ysPF` with `ysPF := if μ monic then ysPH else ysP` | proved equal | none |
| **G3** `α` from a first subresultant | `Risch/AlgC/M1/FibreDefs.lean`/`AlphaIn.lean` (`alphaIn`): an untrusted candidate from the subresultant PRS over `ℚ[z]`, checked, with the gcd route as the fallback | producer (M1), verify-and-fall-back | unchanged wherever `alphaIn`'s correctness lemma applies (the only case any run reaches, §3.3) |
| **G5** fast CompPoly division | a new module imported by `Risch/Rational/Poly.lean`: `@[csimp]` on `CompPoly.CPolynomial.div` and `CPolynomial.mod` | proved equal | none |

No checker, certificate format, `instance` of `Differential`, or signed statement text changes. **Nothing under
`Risch/GC/C5*`.** G2 and G3 touch M4's and M1's files (ADRs 0062 and 0054). G5 changes compiled code everywhere in the
library after the new module, always to a proved-equal function.

## 3. The changes in detail

### 3.1 G1: precision from `e_max`

Today: `NC := C.n·(deg normFyE + deg denExcept) + 3` and `fibreP … (NC + 1)`. `checkFibreK_fibreTr` needs, per place,
`w.e·(deg normFyE + deg denExcept) + 3 ≤ NC` (`hNC`) and `NC + 1 ≤ #w.ys` (`hNθ`); `fibreC2` meets `hNC` through
`e ≤ n` (`e_le_of_checkFibreK`).

New: `NC := emaxOf D π · (deg normFyE + deg denExcept) + 3`, where `emaxOf D π` is the largest multiplicity among the
factors of `F_D(α, Y)` that `fibreP` itself uses:
- `factorQ (fibAtQ D a)` when `deg π ≤ 1`;
- `(F P).factor (fibAtNF D)` otherwise;
- at least 1.

**Proof change:**
- `hNC` follows from a new lemma `fibreP_e_mem`: every place `fibreP` returns has the `e` of one of those factors
  (both branches build places with `e := ge.2`: `placeQP`, `placeNFP`, `placeP`), so `w.e ≤ emaxOf D π`.
- `hNθ` is `fibreP_ys` at `N = NC + 1`, unchanged.
- `checkFibre_fibreC2`'s statement is unchanged.

**Factoring once (G1b).** `emaxOf` repeats `fibreP`'s factorization. That is negligible over linear `π`, but 8.6 s on
the degree-10 field. G1b adds `fibrePF` (M4's `fibreP` with the factor list as an argument), `fibreP = fibrePF … (its
factors)` by `rfl`, and `fibreC2` factors once.

### 3.2 G2: Horner `coefF` with cached `lowᵢ(x(t))`, a guarded `@[csimp]`

`ysPH` (as measured, `~/scratch/debt45/H.lean`):
- `coefFH` evaluates the `Z⁰` part of `F(x(t), Y)` by Horner, `(…(Y + a_{n−1}(x))·Y + …) + a₀(x)`, with
  `smul'`/`sadd` truncated at `j + 1`, then `nred μ`;
- the `aᵢ(x(t))` (`sevalQ`) are computed once at the largest truncation and read as prefixes;
- `liftYsH`/`ysPH` are `liftYs`/`ysP` with it.

The guard is needed because equality with `ysP` holds when `μ` is monic: there `nred μ` is the canonical remainder
(`%ₘ μ`), and `coefF` and `coefFH` are canonical remainders of congruent polynomials. For non-monic `μ`, CompPoly's `%`
returns `lc(μ)⁻¹` times the remainder, so intermediate reductions do not commute with the ring operations and the two
need not agree.

So: `ysPF C μ α η e N := if μ.monic then ysPH … else ysP …`, and `@[csimp] theorem ysP_eq_ysPF : @ysP = @ysPF`. Every
run uses a monic `μ`: `π` (monic) over linear factors and in C2's θ-fibres; `normQ`'s monic norms on the number-field
path. So the fast branch is always the one taken. Proof plan, all at the ring level (`Polynomial.modByMonic`, no field
needed):
1. the `Z⁰` part of `zmul`/`zadd` is `smul'`/`sadd` of the `Z⁰` parts;
2. `G`'s `Z⁰` part is `Σᵢ aᵢ(x)·Yⁱ`, truncated and reduced;
3. Horner's sum equals that power sum modulo `t^{j+1}` and modulo `μ`;
4. canonical remainders are unique.

**G2′** (an incremental lift, `O(n·N²)` in total) only if G1 + G2 are not enough (lead).

### 3.3 G3: `α` from a first subresultant, verify and fall back

`alphaIn Pμ π s cs` returns `α = A(θ)` as minus the constant term of `normXgcd(π(X), g^X(θ − sX))` over `ℚ(θ)`
(degree 20 on the nodal quartic). That gcd took about 100 s of `resNF`'s 108 s, with inversions in the degree-20 field
at every step and cofactors that are never used.

New `alphaIn`:
1. compute `G(X) = g^X(θ − sX)` and `π(X)` with coefficients in `ℚ[z]`;
2. compute their subresultant PRS over `ℚ[z]` (the existing unverified `subresPRS`, moved from `Risch/Run/Run.lean`
   to a module M1 can import);
3. from the first subresultant `S₁ = S₁,₁·X + S₁,₀`, compute the candidate `A′ = −S₁,₀·S₁,₁⁻¹ mod μ` (one inversion
   modulo `μ`);
4. **check** `π(A′) ≡ 0` and `G(A′) ≡ 0` modulo `μ`, and return `A′` if both hold;
5. otherwise fall back to today's gcd route.

**Why the output is unchanged.** `AlphaIn.lean` proves, under `alphaIn`'s hypotheses (`μ = Norm(g(z − sα))`
squarefree, as `resNF` arranges), that the gcd has **exactly one** root, `α` ("unique because `μ` is squarefree",
`gcd_linear`). A checked common root is therefore `α`. Elements of `ℚ(θ)` have a canonical representation (`NF`), so
`A′`'s data equals today's. Outside those hypotheses the candidate may differ from the gcd's constant term, but no
statement concerns that case, and runs never reach it: `resNF` takes this branch only with a squarefree norm.

**Proof change:** `AlphaIn.lean`'s main lemma gains a branch, "a checked common root equals the unique root", from
the uniqueness it already proves. The rule 9c status is unchanged: the candidate is untrusted, and the check
(evaluation modulo `μ`) is decisive.

**Why not a `@[csimp]`:** unconditional equality would need the gcd's linearity decided inside the guard (subresultant
theory, which Mathlib lacks; mathlib-feedback §2.10).

The speed of the subresultant route is **pending** (§6).

### 3.4 G5: fast CompPoly division, a global `@[csimp]`

CompPoly's `div` runs `divModByMonicAux.go`, which subtracts `C lc * (q * X.pow k)` by general multiplication at every
step (`X.pow k` itself by repeated multiplication): 43× slower than array long division at degree 33/11 (scoping note
44, §3). `mod` has the same loop.

New module (`Risch/Rational/DivFast.lean`, imported by `Risch/Rational/Poly.lean`, so before every Risch module that
divides):
- `divArr` is array long division with the quotient accumulated in place;
- `CPolynomial.divF p q := ofArray (divArr (lc(q)⁻¹ • p) (lc(q)⁻¹ • q))`;
- `CPolynomial.modF p q := C (lc q)⁻¹ * (p − divF p q * q)`, with CompPoly's scaling reproduced exactly (CompPoly's
  `%` is `lc⁻¹` times Mathlib's remainder: `mod_toPoly_eq_smul_mod`);
- `@[csimp] theorem div_eq_divF : @CPolynomial.div = @CPolynomial.divF` and `@[csimp] mod_eq_modF`, proved through
  `toPoly` with CompPoly's `div_toPoly_eq_div`/`mod_toPoly_eq_smul_mod` and the long-division loop's invariant.

Effects:
- Compiled and interpreted code of every module compiled after it runs `divF`/`modF`.
- Proofs, kernel reduction (`decide +kernel`) and every statement are unaffected.
- Modules compiled before the new module, if any divide (checked at the build), keep CompPoly's version.
- Interaction with existing fast paths: `divR_eq_divRFast` (ADR 0051 (A′)) is about `divR`, a different function;
  `gcdU` uses `modU`. Both are unchanged.
- Mathlib-feedback §1.6 gets the entry (CompPoly).

## 4. Effect on pinned statements and tests

**Pinned statements: none changes.**
- `Test/Adr65Statements.lean` pins `checkFibre_fibreC2` and `supportC2_total`. G1 keeps both texts; their proofs
  change (G1) or not (G2, G3, G5).
- No statement check pins `fibreP`, `placeP`, `ysP`, `liftYs`, `coefF`, `resNF`, `resAB` or `alphaIn` (searched
  `Test/*Statements*.lean`).
- G2 and G5 change no definition.
- Body pins (§18.17): `fibreC2`'s copy, if built first, is updated (G1).

**Tests:**

| test | effect |
|---|---|
| `Test/Adr65C2.lean` | `tacFib == some (true, [(1,1),(1,1),(1,2)], false)` reads `e` and `deg μ`, unchanged; the `ys`-perturbation control (`ys.modify 3`) stays valid while `#ys ≥ 4` (G1's smallest `NC + 1` is `1·(…) + 4`); `placesOf Ccusp` unchanged. Re-run at the build. |
| M4's tests (`Test/Adr62*.lean`) | G2, G5: proved equal, no change. G1 does not touch M4's own runs (`supportP` passes its own `N`). |
| M1/M2 tests (`Test/Adr54*`, `Test/Adr58*`, which reach `resNF`) | G3: `alphaIn`'s output unchanged wherever its lemma applies. Every test is re-run at the build, and any change is recorded here (rule 14). |
| everything else | G5: proved equal; timings only fall. |
| timing guards (`run_tests.py` BUDGET/TIMED, `m3timeguard`) | faster only. |

**New tests:**
- C2 fibres with G1's precision passing `checkFibreK` (tacnode, triple point, two-level, and a degree-2 factor);
- `ysP` on a non-monic `μ` (the slow branch) against a pinned value;
- `alphaIn` on the nodal quartic's degree-2 factor against today's value, pinned before the change;
- `/` and `%` on non-monic divisors against values pinned before G5.

## 5. Sizes

| item | lines (proofs included) |
|---|---|
| G1: `emaxOf`, `fibreC2`, `fibreP_e_mem`, `checkFibre_fibreC2`'s proof | 80–180 |
| G1b: factor once (`fibrePF`) | 60–120 |
| G2: `coefFH`, `liftYsH`, `ysPH`, `ysPF`, the `@[csimp]` and its ring-level proof | 200–400 |
| G3: `subresPRS` moved (about 50), candidate, check, fallback; `AlphaIn.lean`'s new branch | 200–350 |
| G5: `divArr`, `divF`, `modF`, two `@[csimp]` with the loop invariant | 150–300 |
| tests | 100–200 |
| **total** | **790–1,550** |

Stop rule proposed: 1,800. Build order G5 → G1 → G2 → G3, one commit per fix (rule 4): G5 first, because it speeds
up every later measurement and test run.

## 6. Measurements

Interpreted, light jobs, after amendment C's gate, on `~/scratch/wt-adr65amC`'s build (`main` + amendment C, which
is now on `main`). Drivers: `~/scratch/debt45/runM.lean`, `runG5.lean`, `runG5c.lean`; output `live.log`.

**6.1 G1 + G2 together, fibres over `x` (linear `π`), through the real `checkFibreK`:**

| fibre over `x` | library (debt-45 note) | G1 alone | **G1 + G2** | `checkFibreK` |
|---|---|---|---|---|
| tacnode | 29.3 s | 2.8 s | **0.95 s** | true |
| triple point | 70.5 s | 3.2 s | **1.30 s** | true |
| two-level `(y² − x³)² − x⁷` | 167 s | 33.7 s | **3.21 s** | true |

The places now take 35–592 ms each. What remains is the C1 basis and setup (0.3–0.7 s), the transport (0.2–0.4 s)
and the checker (0.16–1.4 s). **G1 + G2 are enough for linear fibres** (G2′ not needed there).

**6.2 The nodal quartic's degree-10 fibre (number-field path), G1 + G2:**

| stage | time |
|---|---|
| factor `F(α, Y)` over `ℚ(α)` | 4.8 s (factors (2, e 1) and (1, e 2); G1: `NC = 29`, was 55) |
| **G3's candidate** (subresultant PRS over `ℚ[z]`, `A′`, check modulo `μ`) | **0.38 s, found, equal to the library's `α`** |
| library `resNF` (its `alphaIn`) | 64 s (108 s in the debt-45 note's run) |
| `placeP` with G2 over the degree-20 `μ`, `N = 30` | **141–151 s** (coefficients of 4,070 bits) |
| `placeP` with G2, linear factor (`μ` of degree 10, `e = 2`), `N = 30` | 12.4 s |
| transport (`placeTr`, `toB`), both places | 186 s (37 s for the degree-20 place alone in an earlier run) |
| `checkFibreK` (unchanged checker), both places | **266 s, true** |

The last run (`runG5c.lean`: both places with the correct uniformizers, transport, `checkFibreK`) shared the host with
another session's gate (ADR 0069 R2). Its stage times (degree-20 place 219 s, linear place 15 s) are about 1.5× those
of the quieter runs above. **The fibre passes the real `checkFibreK`, so G1 holds on the number-field path too.**

**6.3 G5 on that fibre: no effect.** `ysPH` with G5's array remainder in place of CompPoly's `%`: 140.3 s against
140.7 s, identical output. The time is in multiplying 4,070-bit rational coefficients of degree-19 polynomials, not in
the reductions. G5's measured effects stay those of known-debt 44 (43× on division, 2.1× inside C1's D1); it does
not help the number-field fibre.

**So the picture changed on the number-field path.** With G1 + G2 + G3 the degree-10 fibre goes from not finishing
in 20 minutes to about 7–11 minutes:
- places: 2.5–4 min;
- transport: 0.6–3 min;
- **the unchanged checker: 4.4 min** (on the busy host).

The checker's share alone exceeds what the producer fixes can save. The cost is the size
of the residue field's coefficients (`μ` of degree 20; expansions of 4,070 bits), which G1, G2, G3 and G5 do not
reduce. Options (for the lead, §9):
- **G2′** (incremental lift): fewer operations, the same coefficient sizes. Estimated ≤ 3× on the places at
  `N = 30`. It does nothing for the transport or the checker (together about 3–7 min here).
- **G4** (a smaller residue generator, `polredbest`-style): attacks the coefficient size in every stage, the checker
  included. It needs lattice reduction (1,000+ lines).
- **Accept** about 7–11 minutes for such fibres (most of it the checker and the transport), and build G1, G2, G3
  (and G5 for C1) as planned. The fibres over linear factors (§6.1) are fixed by G1 + G2 either way.

**6.4 The lead's decision on the measurements (2026-12-15), verbatim:** "Build (a): G5 → G1 → G2 → G3 as approved; no
G2′. Record in amendment D and known-debt 45 that number-field fibres like the nodal quartic's degree-10 one remain at
~7–11 min, dominated by coefficient size (4,070 bits), and that G4 is the route. Note there that G4 might be done
verify-and-fall-back like G3 (unproved lattice reduction proposes a smaller generator, checked to define the same
field, current generator as fallback), which could make it much smaller than 1,000+ lines; scope that later, not now."
And: "For the G4 note in known-debt 45 / amendment D: when G4 is scoped, plan a naive unverified exact-arithmetic LLL
in Lean (dimension ~20 is small) inside the verify-and-fall-back pattern, rather than a new dependency; note
leanprover/hex's hex-lll as a possible later swap-in if its toolchain matches. This should bring G4's estimate well
below 1,000+ lines."

**Recorded:**
- **Number-field fibres stay slow.** Fibres like the nodal quartic's degree-10 one remain at about 7–11 minutes after
  this amendment, dominated by coefficient size: a residue field of degree 20, with expansions of 4,070 bits in the
  places, the transport and the checker alike.
- **G4 is the route**: a smaller residue generator, `polredbest`-style. Not now; to be scoped later.
- **Its planned shape is verify and fall back, like G3:**
  - an **unproved** lattice reduction proposes a smaller generator;
  - the producer checks that it defines the same field: a `ℚ`-isomorphism witnessed by the images of the old and new
    generators, each a root of the other's minimal polynomial modulo it, checked by evaluation;
  - otherwise it falls back to the current generator.
- **The lattice reduction:** a naive, unverified, exact-arithmetic LLL written in Lean (dimension about 20 here is
  small), inside that pattern, rather than a new dependency. leanprover/hex's `hex-lll` is a possible later swap-in
  if its toolchain matches ours (mathlib-feedback §4 surveys hex).
- **Size:** this should bring G4 well below the 1,000+ lines estimated for a verified reduction. A rough guess before
  scoping is 300–600 lines: the LLL about 150–250, the isomorphism check and fallback 100–200, tests 50–150.
- **Not built now.**

## 7. Pre-sign-off checklist (to be completed with §6's results)

1. **Rule 9c:** no input changes. G3's candidate is untrusted and checked (evaluation modulo `μ`), with a verified
   fallback. Every witness is still checked by `checkFibreK`/`checkPlaceK`.
2. **Degenerate settings:**
   - G1: `e_max = n` gives today's `NC`; a fibre with no places (`thetaAt` = `none`) is unchanged.
   - G2: non-monic `μ` takes the slow branch (test); `μ` of degree 1; `N` below `e + 1` (`precP`'s floor).
   - G3: failed check → fallback (test with a forged candidate); `s = 0`.
   - G5: zero divisor (`p / 0 = 0` and `p % 0 = p·…`, as CompPoly; test); `deg p < deg q`; constant `q`.
   - Characteristic `p`: G5 and G2 are proved for any field; C2 runs over ℚ.
3. **Honest-input controls:** every fibre of the debt-45 note passes `checkFibreK` under G1.
4. **No unstated signatures:** `fibreP_e_mem`, `ysP_eq_ysPF`, `div_eq_divF`, `mod_eq_modF`, and `AlphaIn`'s restated
   lemma.
5. **Path coverage:** linear and number-field fibres, at infinity, ramified and unramified places.
6. **Stand-ins:** none.
7. **Failure-site table:** n/a (no new exit).
8. **Mutation table:** at the build, a library-draft spec (`notes/decisions/0065D-mutants.json`), with
   `--strict-listings`.
9. **Timing claims:** re-measured through the library at the build.
10–15. n/a (no answer meaning, routing, `Impl*`, statement or generalization changes).

## 8. Coordination

- **The general-curves session** is designing C5c. This amendment touches `Risch/GC/C2/FibreProd.lean` (G1), plus
  M4's and M1's files and a new `Risch/Rational` module. It does not touch `Risch/GC/C5*`.
- No general-curves session is among this session's message peers, so §2's table and §4 are the facts for the lead to
  pass on, as for amendment C.

## 9. Decisions for the lead

- **D1.** Sign off G1 (with G1b), G2 (guarded `@[csimp]`), G3 (verify and fall back, not `@[csimp]`) and G5 (global
  `@[csimp]` in a new `Risch/Rational` module). Stop rule 1,800.
- **D2.** G5's placement: imported by `Risch/Rational/Poly.lean` (recommended: before every module that divides), or
  somewhere narrower.
- **D3.** G3's form: verify and fall back (recommended), or a bare producer change of `alphaIn` (smaller, but its
  outputs would not be guaranteed equal).

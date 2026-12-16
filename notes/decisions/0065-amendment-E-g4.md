# ADR 0065, amendment E: G4, a smaller residue-field generator (known-debt 45), verify and fall back

- **Status:** **filed design, not built.** The lead chose E-(b) (2026-12-15), verbatim: "Agree with (b): don't build
  G4 now. Merge amendment E docs-only as a filed design (status: not built). Next, the cheap experiment: rerun the
  transport and checkFibreK on the degree-10 fibre at lower precision to see how loose the current bound is, a few
  light runs, no code, and report whether a tighter, provably sufficient bound could be worth an amendment." The
  experiment's result is reported separately. Draft v1 (2026-12-15) had asked for this decision rather than a straight
  sign-off, because the prototype (§3) changed the picture in two ways:
  - the LLL alone does not find a smaller generator; it needs an order that is maximal at a few primes (a Round 2 over
    `ℤ`), which the plan did not include (§3.2–§3.3);
  - a smaller generator makes the degree-10 fibre about **2× faster** (242 s → 117 s for places, transport and check;
    §3.5), not the order of magnitude the plan hoped for. Most of the coefficient size comes from the expansion depth,
    not from the generator.
- **The lead's instruction (2026-12-15), verbatim:** "Next, please write the G4 design as amendment E, as asked
  earlier: verify-and-fall-back, with Cohen's integral LLL (§2.6.3, Algorithm 2.6.7) in Lean proposing a smaller
  residue-field generator, checked to define the same field, current generator as fallback. Include sizes, exactly
  what is checked, and a prototype measurement on the nodal quartic's degree-10 fibre. For sign-off before building."
- **Background:** amendment D §6.2–§6.4 (the fibre's measurements; the lead's decision (a) and G4's planned shape) and
  §10.5 (library timings after D: `fibreC2` 169 s, `checkFibreK` 71 s); known-debt 45.
- **Branch:** `adr65-amendE` (`~/scratch/wt-adr65amE`, from `main` `a0856ada`), documentation only. The prototype
  scripts are in `~/scratch/adr65E/` (§3 names each).

## 1. Prior decisions (rule 22)

Searched the ADR 0065 files (class C, amendments C and D), `0054*`, `0062*`, `CLAUDE.md`, `known-debt.md` and the
`Test/*Statements*.lean` files for `G4`, `polred`, `LLL`, `resNF`, `resAB`, `placeNFP`, `fibreNFP` and
`resNF_facts`.

- **Amendment D §6.4 (the lead, 2026-12-15):** G4 is the route for number-field fibres. Its shape is verify and fall
  back: an unproved lattice reduction proposes a smaller generator, which is checked to define the same field, with
  the current generator as the fallback. The LLL is a naive, unverified, exact-arithmetic one written in Lean, not a
  new dependency; `hex-lll` is a possible later swap-in. The plan expected this to be "well below 1,000+ lines"
  (rough guess 300–600).
- **The lead, 2026-12-15:** work from Pohst–Zassenhaus or Cohen, citing pages. Amendment D's G4 note now cites
  Cohen's Algorithm 2.6.7.
- **D-C2-3:** the witness format (`PlaceWK`, one `μ` over `K`) and the checker are unchanged. Nothing here changes
  them (§4).
- **ADR 0054 (M1), ADR 0062 (M4):** `resNF`, `resAB`, `placeNFP` and `fibreNFP` are untrusted producer helpers. No
  statement check or lemma-map row pins them (searched `Test/*Statements*.lean` and `notes/lemma-map.md`).
  `resNF_facts` (`Risch/AlgC/M4/P6/ResNFP.lean`) is the lemma the proofs use, and it is unpinned too.

## 2. Where the size is (the degree-10 fibre's data)

Dumped from the library by `~/scratch/adr65E/Dump.lean` (output `dump.py`). These are the nodal quartic `Cnq`'s θ-curve,
the first factor `π` of its discriminant (degree 10, coefficients up to 25 bits, denominator 2021 = 43·47), and the
factors of `F(α, Y)` over `ℚ(α)`:

| factor `g` over `ℚ(α)` | `e` | `μ` | `A` (`α` as a polynomial in `θ`) | `B` (`η = y(0)`) | `rg` |
|---|---|---|---|---|---|
| degree 2 (`s = 0`, so `θ = η`) | 1 | degree 20, **118 bits** | degree 19, **1,371 bits** | `z` | `y` |
| degree 1 | 2 | `π` (25 bits) | `z` | degree 9, 64 bits | `x` |

So the residue field's own polynomial is moderate (118 bits). The size is in **`α` written in `θ`**: 1,371-bit
coefficients, which the places' expansions inherit (4,070 bits at `N = 30`; amendment D §6.2).

**Why:** `θ = η` comes from a norm construction, and `ℤ[θ]` has a 198-digit prime in its index. `α = A(θ)` carries
that prime in its denominators. This was found by PARI's `nfbasis`, as a factor of the denominators of the basis
in `θ`-coordinates (`~/scratch/adr65E/p4.gp`).

## 3. The prototype

PARI/GP 2.15 (`/usr/bin/gp`) is used as a reference and as a scratch tool only. Nothing in the design depends on it.
The scripts are in `~/scratch/adr65E/`. **Cohen's POLRED** (§4.4.2 "The Polynomial Reduction Algorithm", from p. 166;
Definition 4.4.10, p. 166; **Algorithm 4.4.11, p. 168**, checked against the page image) is the method: LLL on the
`T2` form `Σₖ |σₖ(x)|²` (here a totally complex field, so the trace form will not do; p. 168). **Its step 1 is "compute
the maximal order using the round 2 Algorithm 6.1.8"** (p. 168).

### 3.1 The reference: `polredabs` / `polredbest` on `μ` (`p.gp`)

| generator | `μ′` bits | `α′` bits | `η′` bits | time |
|---|---|---|---|---|
| library (`θ = η`) | 118 | 1,371 | 2 | |
| `polredbest` | 35 | 258 | 306 | 0.16 s |
| `polredabs` | 34 | 248 | 291 | 0.13 s |

With `polredabs`'s generator `z′`, `z′` written in the tower basis `αⁱηʲ` gives `resgen` coordinates `rg′ = [r₀(x),
r₁(x), 0, 0]` with 81- and 85-bit coefficients (`exp.gp`). Its value at the place checks: `r₀(α′) + r₁(α′)·η′ = z′`
modulo `ν`.

### 3.2 The LLL on orders we can build cheaply does not help (`p.gp`, `p3.gp`, `p5.gp`, `p6.gp`, `ps.gp`)

Each row is LLL on the `T2` Gram matrix (at 400 to 6,000 digits, so precision is not the cause), keeping the
reduced vectors that generate the field, sorted by `μ′` bits:

| starting lattice | best `μ′` bits | its `α′` bits |
|---|---|---|
| `ℤ[θ]` power basis | 112 | 1,380 |
| `(2021α)ⁱ ηʲ` (`i < 10`, `j < 2`) | 112 | 1,380 |
| `ωᵢ ηʲ`, with `ωᵢ` the order of the non-monic `2021·π` (its discriminant is `disc(2021π)`, 227 bits) | 112 | 1,380 |
| the same with `η` scaled by `d` (`d` = the lcm of `g`'s coefficient denominators) or by `2021²` | 429–723 | 7,328–12,339 |
| `(1/d)·L` for the lattices above (`d` = 5344423740, `2021·d`, `d²`) | 936–1,362 | 2,123–2,528 |
| other shifts `θ = η + sα`, `α + sη` (`s ≤ 4`) | 118–154 | 1,600–2,109 |

In every case the best candidate is `θ` itself, or worse. **The small elements are not in any of these orders.**

### 3.3 An order maximal at the denominator primes is needed, and enough (`p8.gp`)

Take `L̂ = ⟨ωᵢ η̂ʲ⟩` with `η̂ = 5344423740·2021⁹·η` (integral), and `O_S = L̂ + d_{S′}·O_K`. This is the order that
equals the maximal order at the primes in `S` and `L̂` elsewhere. Every prime in the index `[O_K : L̂]` is in
`{2, 3, 5, 19, 43, 47, 401, 433}`: the primes of `π`'s denominators (43, 47) and of `g`'s coefficient denominators
(`2²·3⁴·5·19·401·433`).

| order | best `μ′` bits |
|---|---|
| `L̂` | 2,612 |
| maximal at `{2, 3}` | 2,445 |
| maximal at `{43, 47}` | 1,670 |
| maximal at `{2, 3, 5, 19, 401, 433}` | 1,942 |
| **maximal at all 8** | **34** (`polredabs`'s) |
| `O_K` | 34 |

So **G4 needs a p-maximal order at those primes: Pohst–Zassenhaus enlargement, a Round 2 over `ℤ`.**
- Cohen states the theorem as Theorem 6.1.3, p. 298.
- The radical is computed by Lemma 6.1.6, p. 303: for `pʲ ≥ n`, the radical of `O/pO` is the kernel of `x ↦ x^{pʲ}`.
- The new order comes from Lemma 6.1.7, p. 304: `O′ = (1/p)·ker(O → End(I_p/pI_p))`.
- The whole loop is Algorithm 6.1.8, from p. 305.

All four pages were checked against the page images. Two simplifications are available here:
- **`S` is known without factoring a discriminant:** it is the primes of denominators the run already has.
- **Choosing `S` badly costs speed, never correctness:** a missed prime only leaves the order less reduced, and the
  candidate is checked anyway (§4.2).

### 3.4 A naive integral LLL is enough (`illl.py`, `pa.gp`, `pb2.gp`)

Cohen's Algorithm 2.6.7 (Integral LLL, p. 93; REDI and SWAPI, p. 93; Proposition 2.6.5, p. 91) was written directly
in Python. It runs on the Gram matrix of `O_S`'s basis under `T2`, scaled so the smallest diagonal entry is about
`2⁴⁰` and rounded to integers (diagonal entries of 40–113 bits):
- **0.01 s**, transformation entries of at most 33 bits;
- 14 of the 20 reduced vectors generate the field; **the best `μ′` has 34 bits**, the same as `polredabs`.

The LLL is the cheap part.

### 3.5 The payoff through the library's own stages (Lean)

`~/scratch/adr65E/Time.lean` and `Locked.lean` build the fibre with `polredabs`'s data in place of the degree-20
place's `(μ, A, B, rg)`, through the library's `placeP`. They then run `fibreTr` (the transport) and the unchanged
`checkFibreK`. The degree-1 place is the library's. Both runs are interpreted (`lake env lean --run`) on `main` +
amendment D's build.

**Result 1, correctness:** the reduced fibre passes the real `checkFibreK` (`true`). So the checker accepts the new
generator as it is, with no change to the trust base.

**Result 2, sizes:** the reduced degree-20 place's expansions have **2,981 bits** (library 4,070). The degree-1 place,
whose `μ = π` has 25-bit coefficients, has **2,510 bits**. Most of the growth comes from the expansion depth
(`N = 30` over a degree-10 or degree-20 field), not from the generator: the reduction removes about a quarter of the
bits. The time still halves (Result 3), because the arithmetic modulo a 34-bit `ν` is cheaper than modulo the
118-bit `μ` with 1,371-bit `α`.

**Result 3, times:** under the gate lock, one process, both modes in turn (`locked.log`):

| stage | library | reduced (`polredabs` data) |
|---|---|---|
| factor over `ℚ(α)` (about 16 s) and both places | 136.6 s | **66.3 s** |
| transport (`fibreTr`) | 33.6 s | **15.3 s** |
| `checkFibreK` | 71.2 s, `true` | **35.9 s, `true`** |
| **total** | **241.4 s** | **117.5 s (2.05×)** |

The library row matches amendment D §10.5's library timing (`fibreC2` 169 s, `checkFibreK` 71 s).
- **The reduced row leaves out G4's own cost** (E1–E5). The prototype's equivalents take 0.13 s (PARI `polredabs`)
  and 0.01 s (the Python LLL); a Lean E2 and E3 are not measured.
- **The reduced row also skips `resNF`** (G3's candidate, 0.38 s in amendment D §6.2).
- **An earlier light-slice run is not used.** It shared its two CPUs with a second run and with other sessions, so its
  times are not comparable (reduced: places 285 s, transport 169 s, check 400 s; `time.log`, `place.log`). It did
  show the same sizes and `checkFibreK = true`.

## 4. The design, if built

### 4.1 Where it goes

**A new branch inside `resNF`'s caller, not in the checker:**
- `placeNFP` (`Risch/AlgC/M4/P6/SupportP.lean`) takes its residue data from `resNFR`, a wrapper. `resNFR` returns
  G4's candidate when it passes the checks of §4.2, and otherwise `resNF`'s data, unchanged.
- **The degree-1 branch of `resNF`** (`θ = α`, `μ = π`) is left alone, since `π` is already the problem's own
  polynomial.

The candidate is computed **from `π` and `g` alone**, never from `resNF`'s output, so the old 1,371-bit
representation is never built when the candidate passes:

| step | what | from | source |
|---|---|---|---|
| E1 | the starting order `L̂`: `ωᵢ` of the non-monic `d_π·π`, `η̂ = λ·η` integral (`λ = d_g·d_π^m`, `m` = the largest degree of `g`'s coefficients in `α`); the multiplication table of the tower algebra `ℚ(α)[Y]/g` (dimension `deg π · deg g`) in the basis `αⁱηʲ` | `π`, `g` | |
| E2 | p-maximal at each `p ∈ S`, with `S` = the primes of the denominators of `π`'s and `g`'s coefficients (and of `λ`): radical by Frobenius kernel mod `p`, multiplier ring by kernel mod `p`, HNF over `ℤ`, repeat until stable (fuel) | E1 | Cohen Thm 6.1.3 p. 298, Lemmas 6.1.6 p. 303 and 6.1.7 p. 304, Alg. 6.1.8 p. 305 |
| E3 | the complex embeddings: the roots `αₖ` of `π` (fixed-point Durand–Kerner), then the roots `ηₖₗ` of `g^{σₖ}`; the `T2` Gram matrix of E2's basis, scaled and rounded to `ℤ` | E2, `π`, `g` | Cohen Def. 4.4.10 p. 166, Alg. 4.4.11 p. 168 |
| E4 | the integral LLL | E3 | Cohen Alg. 2.6.7 p. 93 (Prop. 2.6.5 p. 91) |
| E5 | the candidates: for each reduced vector, `z′` in tower coordinates and `μ′` its characteristic polynomial (the multiplication matrix's). Keep the squarefree ones of full degree and take the one with the fewest bits. Then `A′`, `B′` with `α = A′(z′)`, `η = B′(z′)` (a linear solve against the powers of `z′`), and `rg′ = [Σᵢ qᵢ₀xⁱ, Σᵢ qᵢ₁xⁱ, …]` from `z′ = Σ qᵢⱼ αⁱηʲ` | E4, E1 | |
| E6 | the checks (§4.2), and the fallback to `resNF` | E5, `π`, `g` | |

E1–E5 are untrusted producer code (rule 9c: they produce a witness). Nothing is proved about them, and none of them
can make a run wrong.

### 4.2 Exactly what is checked (E6)

The candidate `(μ′, A′, B′, rg′)` is used only if all of these hold, each computed by the library's own CompPoly
arithmetic:

1. **`μ′` is monic and `natDegree μ′ = natDegree π · natDegree g`**.
2. **`μ′` is irreducible:** `checkIrrZ μ′ (zcertOf μ′) = true`. This is the same certificate system `resNF` already
   uses for its `μ`, and the certificate is produced and checked.
3. **`A′` is a root of `π`:** `nred μ′ (π(A′)) = 0`.
4. **`B′` is a root of `g` at `α ↦ A′`:** each coefficient of `g` (a polynomial in `α`) is evaluated at `A′` modulo
   `μ′`, and then `nred μ′ (g^{A′}(B′)) = 0`.
5. **`rg′` takes the value `z`:** `nred μ′ (Σᵢ rg′ᵢ(A′)·B′ⁱ − z) = 0`, and `rg′` has length `n`.

**Why these say "the same field, the same place":**
- By 2 and 3, `ℚ[z]/(μ′)` is a field containing a root `A′` of `π`, so it contains a copy of `ℚ(α)`.
- By 4, it contains a root `B′` of the irreducible `g` over that copy, so it contains a copy of `ℚ(α)[Y]/(g)`. That
  field has degree `deg π · deg g`, which is `deg μ′` by 1, so the two are equal.
- By 5, `z` is the value of the element with coordinates `rg′`.

These are exactly `resNF_facts`'s conclusions:
- `μ` monic and irreducible of degree `deg π · deg g`;
- `A` a root of `π`;
- `B` a root of `g` at `α ↦ A`;
- the residue generator's value is `z`.

So the existing proof of `checkPlace_placeNFP` (and through it `checkFibre_fibreC2`) goes through unchanged, using a
lemma `resNFR_facts` with the same statement. Its candidate branch is proved from checks 1–5 through the `ev`
lemmas; its fallback branch is `resNF_facts`.

**What is not checked, and why that is fine:**
- **That the candidate is smaller.** Size matters only for speed. If the candidate were larger, the run would be
  slower, not wrong.
- **That E2's order is maximal, and that E4's basis is reduced.** No proof uses either.
- **The checks never read the old `μ`.** They are stated against `π` and `g`, the problem's data computed from `f`
  (rule 9c), so no "same as before" comparison is needed.

**The checker still checks everything independently:** `checkPlaceK` verifies `μ′`'s certificate, `π(α′) ≡ 0`, the
expansion, the uniformizer and the residue generator again. Soundness never rested on the producer, and the
prototype's reduced fibre passed it (§3.5).

### 4.3 Effect on statements, tests and outputs

- **No signed statement, checker or certificate format changes.** `resNF_facts` is unpinned. The new lemma has the
  same shape, and `checkFibre_fibreC2`'s statement is unchanged.
- **Outputs change wherever the candidate passes:** number-field places get a new `μ`, `α`, `y(0)` and `resgen`.
  Later stages read them:
  - the values and roots in C3/C4;
  - the good-prime choices that take `polyInt p w.μ`, `polyInt p w.α` and `polyInt p (lget w.ys 0)` as hypotheses
    (ADR 0054 amendment E's `ordRed_sound`/`ordRed_complete`, ADR 0060's `redDiv_frob_of3`, ADR 0058 B3's `HintK`).

  A smaller representation should have fewer bad primes, but the prime a run picks can change. **Risk:** an
  `#guard` that pins a number-field place's `μ`, or a run's chosen prime, would change. Rule 14 applies:
  - any changed expectation is recorded in this amendment;
  - a flip between `integral` and `notElementary` stops the build and is reported.

  No such pin was found by searching `Test/` for `placeNFP`, `fibreNFP`, `resNF` and `.μ ==`; the build re-runs every
  `Test/` file that imports these modules.

## 5. Sizes (if built)

| item | lines (proofs included) |
|---|---|
| E1: the tower algebra (multiplication table), `ωᵢ`, `η̂` | 80–150 |
| E2: Round 2 over `ℤ` at `S`: Frobenius radical mod `p`, multiplier ring mod `p`, HNF over `ℤ` (`Risch.Diag`'s Euclidean `diag` instantiated at `ℤ`, or a small HNF), the loop | 300–500 |
| E3: fixed-point complex roots, `T2` Gram matrix, rounding | 120–200 |
| E4: integral LLL (Alg. 2.6.7 with REDI, SWAPI) | 100–160 |
| E5: characteristic polynomial over `ℚ`, candidate choice, the linear solve for `A′`, `B′`, `rg′` | 120–200 |
| E6: `resNFR`, the five checks, `resNFR_facts`, `placeNFP` switched, `checkPlace_placeNFP`'s proof re-pointed | 120–250 |
| tests: each untrusted piece on small cases (`ℚ(√−3)` with `ℤ[√−3]` at 2, a dimension-3 LLL against its reducedness conditions); the fibre; forged candidates for each check (wrong `μ′` degree, reducible `μ′`, `A′` not a root, `B′` a root of the other factor, `rg′` with the wrong value), each falling back | 150–250 |
| **total** | **990–1,710** |

This is well above the plan's 300–600. The difference is E2, the Round 2 over `ℤ`, which §3.3 shows cannot be left
out. The stop rule, if built, would be 2,000.

## 6. Measurement summary

| | library | with G4's generator |
|---|---|---|
| `μ` / `α` / `η` bits | 118 / 1,371 / 2 | 34 / 248 / 291 |
| expansions (degree-20 place) | 4,070 bits | 2,981 bits |
| expansions (degree-1 place, unchanged) | 2,510 bits | 2,510 bits |
| places + transport + check (locked, §3.5) | 241 s | 117 s |

## 7. Pre-sign-off checklist

1. **Rule 9c:** the candidate is a witness checked against `π` and `g` (problem data computed from `f`), and `resNF`
   is the fallback. The checker is unchanged.
2. **Degenerate settings:**
   - `deg g = 1`: no change (`resNF`'s linear branch).
   - `S = ∅` (no denominators): E2 does nothing, and LLL runs on `L̂`.
   - No reduced vector generates the field: fallback.
   - A failed check: fallback.
   - The complex roots fail to converge: fallback.
   - The rounded Gram matrix is not positive definite: Algorithm 2.6.7's step 2 stops when `dₖ = 0` ("the bᵢ did not
     form a basis", p. 93). Our version also stops on `dₖ < 0`, which rounding can produce, and falls back.
   - Characteristic `p`: C2 runs over `ℚ`.
   Each gets a test.
3. **Honest-input controls:** the degree-10 fibre (the candidate passes) and the `ℚ(i)` fibre of amendment D's G3 test.
4. **No unstated signatures:** `resNFR_facts` (the same statement as `resNF_facts`).
5. **Path coverage:** number-field fibres only. Linear fibres and the fibre at infinity do not reach `resNF`'s degree-2
   branch.
6. **Stand-ins:** §3.5 uses `polredabs`'s data as a stand-in for E1–E5's output. The prototype's own LLL (§3.4)
   reaches the same `μ′` from the same order, but E2's order came from PARI.
7. **Failure-site table:** n/a (no new exit).
8. **Mutation table:** at the build, a library-draft spec with `--strict-listings`. Its mutants: drop each of checks
   1–5; take the fallback always.
9. **Timing claims:** re-measured through the library at the build.
10–15. n/a.

## 8. Coordination

Nothing under `Risch/GC/K` or `Risch/GC/C5*`. The files touched would be `Risch/AlgC/M1/FibreDefs.lean` (or a new M1
module), `Risch/AlgC/M4/P6/SupportP.lean`, `ResNFP.lean` and `FibNFPlaceP.lean`, plus new untrusted modules for
E1–E5.

## 9. Decisions for the lead

The prototype says G4 would cost about 1,000–1,700 lines (§5), more than the plan's 300–600, because of E2. On this
fibre it gains about 2× (241 s → 117 s, §3.5): every stage halves, the checker included. Options:

- **E-(a) build G4 as designed** (§4), with stop rule 2,000. It is sound by construction (checks 1–5, fallback, the
  unchanged checker). It gives about 2× on number-field fibres like this one (about 4 min → 2 min with the
  checker). The smaller representations may also help the later stages' arithmetic and good-prime choices; that is
  not measured.
- **E-(b) do not build G4 now; record the finding in known-debt 45.** The fibre's remaining cost is the expansion
  depth (`N = 30` over a degree-10 or degree-20 field: 2,500–3,000-bit coefficients even with a 34-bit `μ`), not
  the generator. Two candidates to scope instead, neither designed here:
  - a tighter precision bound for the transport. `NC = e_max·(deg normFyE + deg denExcept) + 3` is a bound, and the
    precision actually needed may be lower;
  - reducing the checker's and the transport's work on the full expansions.
- **E-(c) build only E3–E6 on the cheap lattice `L̂`.** Not recommended: §3.2–§3.3 show it finds nothing on this fibre,
  so it would almost always fall back.

**Recommendation: E-(b) now, keeping this design on file.**
- **The cost-benefit is poor:** 2× for about 1,000–1,700 lines, most of them a Round 2 over `ℤ` that nothing else
  needs yet. After G4 the fibre would still take about 2 minutes, dominated by the expansion depth.
- **A precision probe is cheap and comes first:** run the transport and the check at lower `N` to see how far below
  `NC` the fibre still passes. It costs a few light runs and no code. If the precision is as loose as the
  2,500–3,000-bit expansions suggest, it may gain more than G4, for less.
- **G4 can follow later:** it stays available and composes with a precision fix. The two attack different factors
  (generator size, expansion depth).

This is a judgment on cost against benefit. **If number-field fibres matter for the release, E-(a) is sound and the
2× is real.**

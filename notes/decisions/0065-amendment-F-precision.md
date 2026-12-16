# ADR 0065, amendment F: C2's transport precision from valuations (known-debt 45)

- **Status:** **signed off by the lead (2026-12-16); built on this branch (§11).** The lead's decision, verbatim:
  "Amendment F approved: build F1–F4; (2) option (ii), restate prec_fibreC2 with vpi; (3) (α′), keep today's NC where
  π = x. Include the tacnode-at-NC-3 negative control. Debts 50 and 45 recorded as noted; not now. Merge the
  amendment text with the build. ApproxF.lean waits for debt 49 (I've asked the general-curves session to gate it)."
  Draft v1 (design and audit only) is the text below §11, unchanged except where §11 says so.
- **The lead's instruction (2026-12-16), verbatim:** "Yes: scope amendment F (valuation-based precision bound:
  computed v_π, order_aeval_le with root multiplicity, the new NC in fibreC2 and its transport proof). Include the
  consumer audit (C3 Val, C4b InfVal, C4's residue modules, prec_fibreC2): whether any rely on today's precision, and
  whether to take the max with e_max·deg denExcept + 1 or restate C4's lemma. Design and audit only, no code, for
  sign-off. Also measure the linear fibres and the n = 5 curve at the new bound."
- **Background:** known-debt 45's update of 2026-12-16, the precision experiment: on the nodal quartic's degree-10
  fibre, every `NC` from 2 to 15 passes `checkFibreK`, and `NC = 5` against today's `29` takes 21.5 s against
  265.3 s, both true, under the gate lock (`~/scratch/adr65E/Prec.lean`, `prec-locked.log`).
- **Branch:** `adr65-amendF` (`~/scratch/wt-adr65amF`, from `main` `4e17a7ac`), documentation only. The prototype
  programs are in `~/scratch/adr65F/` (`Prec2.lean`, log `prec2.log`; `Inf.lean`), run against the build of
  `adr65-amendD` (`~/scratch/wt-adr65amD`), whose C2 and C4 code is `main`'s.

## 1. Prior decisions (rule 22)

Searched the ADR 0065 files (class C, amendments C, D, E), `CLAUDE.md`, `notes/known-debt.md`,
`notes/2026-12-15-debt45-c2-place-producer-profile.md`, `Test/Adr65Statements.lean`, `scripts/test_adr65_statements.py`
and `notes/lemma-map.md` for `precision`, `NC`, `hNC`, `order_aeval_le`, `v_π`, `valuation`, `prec_fibreC2`,
`emaxOf` and `denExcept`.

- **ADR 0065 §12.8 (the C2 build's transport plan, 2026-12-14, recorded in the build log), item 5, already planned
  this bound:**
  "`s = ord ε_C(F_y(y)) ≤ e·v_π(N(F_y(y)))` … `ord denT = e·v_π(Dall)`. `M4`'s producer is called with `N` above
  both", and "The precision is set from `e·(v_π(disc) + v_π(Dall))`". The build (Progress 4, `4374744b`) proved the
  transport with degrees instead (`order_aeval_le`: `ord ≤ e·deg`), and stated `hNC` with `deg normFyE + deg
  denExcept`. No decision chose degrees over valuations; nothing rejected valuations. Amendment F returns to that
  planned bound.
- **Amendment D, G1 (signed 2026-12-15):** `n` replaced by `e_max` in `NC`; `ys_length_fibreC2` became
  `prec_fibreC2` (`w.e * deg denExcept < #ys`), all that C4's two `hprec` steps need (amendment D §10, item (d)). F
  changes the same two places.
- **Amendment E (filed, not built):** a smaller residue generator, about 2× on the degree-10 fibre. F is independent of
  E and larger in effect on that fibre (§3).
- **Pinned statements:** `Test/Adr65Statements.lean` pins `checkFibre_fibreC2`, C4's `readFin_root`, `root_readFin`,
  `readFin_eq_res`, `readInf_eq_res`, `resZeroC_iff`, `resRatC_iff` (and their `hermC` forms) and `resDivC`'s
  shape. None mentions `NC`, `#ys` or a precision; all mention `fibreC2` by name. `placeTr_check`,
  `checkFibreK_fibreTr`, `prec_fibreC2`, `readFin_value_W` and `readFin_root_W` are not pinned
  (`placeTr_check` and `checkFibreK_fibreTr` are named in lemma-map row RISCH-0065-10, whose text states no
  precision). `fibreC2`'s body is not body-pinned (amendment D's note on §18.17).

## 2. What the transport needs, and why today's bound is loose

`checkFibreK_fibreTr` (C2, `PlaceTrCheck.lean`) needs, per transported place `w` at precision `NC`:

- `s + 3 ≤ NC`, where `s = ord_t F_y(x(t), y(t))`;
- `od + 1 < NC`, where `od = ord_t D(x(t))`, `D = denExcept B n n` (`denT`).

`placeTr_check` bounds both through `order_aeval_le` (`Bound.lean`): for `x(t) = α + c·tᵉ`, `ord P(x(t)) ≤ e·deg P`,
used with `P = normFyE` (via `order_le_norm`: `F_y ∣ N(F_y)` in `O`) and `P = D`. Hence today's
`NC = e_max·(deg normFyE + deg D) + 3`.

The true order is exact and smaller: **`ord_t P(α + c·tᵉ) = e·m`**, where `m` is `α`'s root multiplicity in `P`
(over the residue field `L = K[z]/(μ)`): the Taylor expansion `P(α + u) = Σ_k P⁽ᵏ⁾(α)/k!·uᵏ` has its first nonzero
term at `k = m`, and `u = c·tᵉ` with `c ≠ 0`. Since `π` is irreducible over `K` (characteristic 0, so separable) and
`α` is a root of `π`, **`m = v_π(P)`**, the number of times `π` divides `P` in `K[x]`: write `P = π^v·R` with
`π ∤ R`; then `R(α) ≠ 0` (Bézout with `π`) and `α` is a simple root of `π`. The degree bound counts the roots of `P`
at every fibre; the valuation counts only those at this one.

Measured on the degree-10 fibre (known-debt 45): `deg normFyE = 12`, `deg D = 1`, but `v_π(normFyE) = 1`,
`v_π(D) = 0`, so `NC` falls from `2·13 + 3 = 29` to `2·1 + 3 = 5`.

## 3. Measurements at the new bound (no library change)

`Prec2.lean` produces each fibre as `fibreC2` does (θ search, `fibreP` at `NC + 1`, `fibreTr` at `NC`) at three
precisions, and runs the real `checkFibreK`:

- **lib**: today's `e_max·(deg normFyE + deg D) + 3`;
- **val**: F's `e_max·(v_π(normFyE) + v_π(D)) + 3`;
- **max**: `max(val, e_max·deg D + 1)`, the alternative that keeps C4's `prec_fibreC2` as it is (§5.2).

Every fibre of every curve below, finite and at infinity, passes `checkFibreK` at all three precisions. Times are
from light runs (`heavy_run.sh --light`, CPU shared with other sessions' jobs) unless marked locked; they show the
scale, not a measurement.

**Locked** (one process, `flock ~/scratch/ci-local/lock timeout 2400`, log `~/scratch/adr65F/prec2-locked.log`;
2026-12-16). `NC` today → F; time for the whole fibre (θ-fibre's places by `fibreP`, `fibreTr`, `checkFibreK`), today
→ F. The "transport" stage in these runs also evaluated the prototype's diagnostic (the orders of the uniformizer's
and residue generator's expansions, an untimed log line in later runs), at both precisions alike; `fibreP` and
`checkFibreK` are unaffected.

| curve | fibre (`π`) | `e_max` | `deg normFyE`, `deg D` | `v_π(normFyE)`, `v_π(D)` | `NC` today → F | time today → F | ratio |
|---|---|---|---|---|---|---|---|
| tacnode `y⁴ + y² − x⁴` | `x² − x + 1/2` | 2 | 12, 2 | 2, 0 | 31 → 7 | 0.72 s → 0.19 s | 3.7× |
| | `x² + x + 1/2` | 2 | 12, 2 | 2, 0 | 31 → 7 | 0.70 s → 0.19 s | 3.8× |
| | `x` | 1 | 12, 2 | 4, 2 | 17 → 9 | 0.69 s → 0.51 s | 1.4× |
| | ∞ | 1 | 8, 0 | 0, 0 | 11 → 3 | 0.32 s → 0.22 s | 1.4× |
| triple point `y⁴ + y³ − x³ + x⁴` | degree 4 | 2 | 12, 3 | 1, 0 | 33 → 5 | 8.74 s → 0.64 s | 13.6× |
| | `x − 1` | 3 | 12, 3 | 2, 0 | 48 → 9 | 2.31 s → 0.52 s | 4.5× |
| | `x` | 1 | 12, 3 | 6, 3 | 18 → 12 | 0.68 s → 0.47 s | 1.4× |
| | ∞ | 1 | 6, 0 | 0, 0 | 9 → 3 | 0.16 s → 0.10 s | 1.6× |
| two-level `(y² − x³)² − x⁷` | `x − 1` | 2 | 21, 9 | 1, 0 | 63 → 5 | 3.63 s → 0.21 s | 17× |
| | `x` (the singular point) | 2 | 21, 9 | 20, 9 | 63 → 61 | 3.45 s → 3.18 s | 1.1× |
| | ∞ | 4 | 4, 0 | 3, 0 | 19 → 15 | 0.18 s → 0.15 s | 1.2× |
| cusp `y² = x³` | `x` | 2 | 3, 1 | 3, 1 | 11 → 11 | 0.03 s → 0.03 s | 1× |
| | ∞ | 2 | 1, 0 | 1, 0 | 5 → 5 | 0.01 s → 0.02 s | 1× |
| cuspidal quartic | degree 9 | 2 | 12, 1 | 1, 0 | 29 → 5 | 140.4 s → 8.9 s | 15.9× |
| | `x` | 2 | 12, 1 | 3, 1 | 29 → 11 | 1.08 s → 0.52 s | 2.1× |
| | ∞ | 1 | 9, 0 | 0, 0 | 12 → 3 | 0.24 s → 0.10 s | 2.5× |
| nodal quartic | degree 10 | 2 | 12, 1 | 1, 0 | 29 → 5 | 267.3 s → 21.7 s | 12.3× |
| | `x` | 1 | 12, 1 | 2, 1 | 16 → 6 | 1.01 s → 0.69 s | 1.5× |
| | ∞ | 1 | 10, 0 | 0, 0 | 13 → 3 | 0.29 s → 0.11 s | 2.8× |

On the degree-10 fibre the stages are: `fibreP` 136.3 s → 13.7 s, transport 59.6 s → 3.6 s, `checkFibreK` 71.5 s →
4.4 s.

**Whole curves** (every finite fibre plus infinity; sums of the rows above): tacnode 2.42 s → 1.11 s; triple point
11.9 s → 1.73 s; two-level 7.27 s → 3.54 s; cuspidal quartic 141.8 s → 9.5 s; nodal quartic 268.6 s → 22.5 s. With
option (α′) of §5.3 (today's `NC` wherever `π = x`): 1.39 s, 1.99 s, 3.84 s, 10.2 s, 23.0 s.

**Where F gains:** fibres whose `π` does not carry most of the singularity, above all the number-field fibres
(12–16×), and linear fibres at simple points of the discriminant (4–17×). **Where it does not:** a fibre over the
singular point itself, where `v_π(normFyE)` is nearly `deg normFyE` (the two-level curve over `x`: 63 → 61; the
cusp). §9 notes a sharper bound for those.

**The n = 5 curve** `Y⁵ + x⁴Y + 2x⁵ + (Y² − x²)(3 + Y) − 4x³` (the node's fibre and infinity locked,
`prec2-n5-locked.log`, Round 2 194 s; the degree-18 fibre in light runs, `prec2-n5.log`, the CPU heavily shared:
Round 2 took 247 s in one and 881 s in the other):

| fibre | `e_max` | `deg normFyE`, `deg D` | `v_π(normFyE)`, `v_π(D)` | `NC` today → F | result |
|---|---|---|---|---|---|
| `x` (the node) | 1 | 20, 1 | 2, 1 | 24 → 6 | both pass `checkFibreK`; **locked** 81.5 s → 51.3 s (`fibreP` 15.9 → 4.1 s, transport 65.0 → 47.1 s, `checkFibreK` 0.64 → 0.09 s; this run times the transport without the diagnostic). Under (α′) this fibre keeps 24 |
| ∞ | 1 | 18, 0 | 0, 0 | 21 → 3 | both pass; **locked** 1.36 s → 0.55 s. Under (α′) it keeps 21 |
| degree 18 | 2 (PARI's places `(e, f) = (2, 1), (1, 3)`, known-debt 45) | 20, 1 | 1, 0 | 45 → 5 | **not reached:** in two light runs (limits 60 min each) the producer never got past `emaxOf`, which factors `F(α, Y)` over the degree-18 field `ℚ(α)` before any precision is used (θ search 0.3 s, θ-curve 11 s, `normFyE` 0.3 s; the factorization unfinished after about 40 and 55 minutes) |

So F would cut the degree-18 fibre's precision by the same factor as the degree-10 fibre's (45 → 5 against 29 → 5),
but on this curve the bottleneck comes first: factoring over a degree-18 number field. That is a separate cost, outside
F's scope (recorded in known-debt 45 with this amendment). On the node's fibre the transport's cost is mostly
independent of `NC` (47 s even at `NC = 6`).


## 4. The design

### 4.1 F1: the computed valuation `vpi`

`vpi π P : ℕ`, in C2 (a new file `Risch/GC/C2/Vpi.lean`, or in `Bound.lean`): divide `P` by `π` while the remainder is
zero, with fuel `deg P + 1` (the prototype's function, `~/scratch/adr65F/Prec2.lean`). Its lemma:

- **`vpi_spec`**: for `π` of positive degree and `P ≠ 0`, `tp P = tp π ^ vpi π P * R` for some `R` with
  `¬ tp π ∣ R`. (The fuel never runs out: `π^(v)` dividing `P ≠ 0` forces `v·deg π ≤ deg P`.) It uses CompPoly's
  division and remainder lemmas (`toPoly_mod_eq`, `div_toPoly_eq_div`, as amendment D's G5 did).

### 4.2 F2: `order_aeval_le` with root multiplicity

In `Bound.lean`, beside `order_aeval_le` (kept; C4 and others may use it):

- **`order_aeval_le_mult`**: for `x(t) = a + c·tᵉ` (`c ≠ 0`, `e ≥ 1`) and `p ≠ 0`,
  `ord p(x(t)) ≤ e·rootMultiplicity a (p.map (algebraMap K L))`. Proof as `order_aeval_le`'s, at the coefficient
  `e·m` instead of `e·deg p`: `p(a + u) = (p.comp (X + C a)).comp u`, whose lowest coefficient is at `m`
  (`Polynomial.rootMultiplicity_eq_natTrailingDegree`), then substitute `u = c·tᵉ`.
- **`rootMultiplicity_le_vpi`**: for `π` irreducible over `K`, `a ∈ L` a root of `π`, and `P ≠ 0`,
  `rootMultiplicity a (P.map …) ≤ vpi π P`. From `vpi_spec`: `P = π^v·R`, `rootMultiplicity_mul`, `α` simple in `π`
  (`Irreducible.separable`, `rootMultiplicity_le_one_of_separable`, after `Separable.map`), and `R(a) ≠ 0`
  (`rootMultiplicity_eq_zero`; `R(a) ≠ 0` from a Bézout identity `π·u + R·v = 1` over `K`, since `π` is irreducible
  and `π ∤ R`).

Equality holds (`m = v`), but only `≤` is needed. All Mathlib names above were `#check`ed on the pinned Mathlib
(`~/scratch/adr65F/Names.lean`): `rootMultiplicity_eq_natTrailingDegree`, `rootMultiplicity_mul`,
`rootMultiplicity_eq_zero`, `rootMultiplicity_pos`, `Irreducible.separable`,
`rootMultiplicity_le_one_of_separable`, `Separable.aeval_derivative_ne_zero`, `taylor_coeff`,
`PowerSeries.order_le`.

### 4.3 F3: the transport's hypothesis

`placeTr_check`, `placeTr_data` and `checkFibreK_fibreTr` (`PlaceTrCheck.lean`, `FibreC2.lean`) take

- `hNC : wθ.e * (vpi π (normFyE C B mc) + vpi π (denExcept B C.n C.n)) + 3 ≤ NC`

instead of the degree form. The proof changes in three steps (`hst`, `hod`, and their sums): `order_aeval_le` becomes
`order_aeval_le_mult` followed by `rootMultiplicity_le_vpi`, with `a = ev μ α` (a root of `π`: the θ-witness's
check gives it, as `hαr` already does) and `c = ev μ c`. `order_le_norm` is unchanged. The weaker degree form follows
from the new one (`vpi π P ≤ deg P`), so a caller that still has the degree bound loses nothing.

### 4.4 F4: the new `NC` in `fibreC2` and `fibreC2F`

`NC := emaxOf … · (vpi π (normFyE C B mc) + vpi π (denExcept B C.n C.n)) + 3` in `fibreC2`, and the same in
`fibreC2F`'s two branches (G1b's `@[csimp]` equality `fibreC2_eq_F` is re-proved as today). `checkFibre_fibreC2`'s
statement is unchanged; its proof passes the new `hNC`.

### 4.5 F5: C4 (decided in §5.2)

Recommended: restate C4's precision lemma with `vpi`, not take the max.

## 5. Consumer audit

Every module that reads `fibreC2`'s places, and what it needs from their precision:

| consumer | what it uses | relies on today's precision? |
|---|---|---|
| C2 `supportC2`, `checkSupport_supportC2` (`SupportC2.lean`) | `checkFibre_fibreC2` | no: only that the fibre passes `checkFibreK`, which F keeps |
| C3 `Val.lean` (`exists_place`) | `checkFibre_fibreC2`, `fibreC2_π`, then `fibre_complete` | no |
| C4b `InfVal.lean` (`inf_place_series`) | the same, at infinity | no |
| C4 `ResDiv.lean`, `ResFin.lean`, `HermLink.lean`, `ReadRes.lean` (`readFin_eq_res`, `readInf_eq_res`) | `checkFibre_fibreC2`, `placeCheck_ofK`; the readers' values when they return `some` | no: these hold for any checked place and any reading returned |
| C4 `Root.lean`, `Root2.lean` (`readFin_root`, `root_readFin`, via `readFin_value_W`, `readFin_root_W`) | **`prec_fibreC2`**: `w.e·deg D < #ys` | **yes** (§5.1) |
| C4 `ResInf.lean`, `Defs.lean` (`readInfC`, `resInfC`, `resZeroC`, `resRatC`) | the readers' **success** at infinity | **behaviour, not proofs** (§5.3) |

Nothing outside C2 and C4 reads `fibreC2` (searched `Risch/` for `fibreC2`, `fibreTr`, `placeTr`, `checkFibre_fibreC2`;
C5's files do not).

### 5.1 C4's finite readings (`prec_fibreC2`)

`readFinC` (and GCInt5's `resFinAt`) reads coefficient `K = o − e` of the quotient series, where
`o = ord(V(x(t))·D(x(t))) = e + ord D(x(t))` (`V = R.d` squarefree, `α` a simple root), and returns `none` unless
`K < N = #ys`. So a finite reading needs **`ord D(x(t)) < #ys`**. `readFin_value_W` gets this from `hprec : e·deg D <
#ys` (its step `hD2o`, by `coeff_rhoW_high`), and `prec_fibreC2` supplies `hprec` from today's `NC`.

At F's `NC`, `e·deg D < #ys` can fail: the two-level curve's fibre over `x − 1` has `e = 2`, `deg D = 9`, and F's
`NC = 5` (§3). But the need is `ord D(x(t)) < #ys`, and `ord D(x(t)) = e·v_π(D) < NC` holds at F's `NC` by F2. Two
options:

- **(i) Take the max:** `NC := max(e_max·(vpi π normFyE + vpi π D) + 3, e_max·deg D + 1)`. C4 is untouched;
  `prec_fibreC2`'s proof adds one `le_max_right`. Cost: the max restores the degree of `D` wherever `D` is large. On
  the two-level curve's fibre over `x − 1` it is `19` against `5` (`max` column of §3); on a curve whose integral basis
  has a large denominator every fibre pays it.
- **(ii) Restate C4 (recommended):** `prec_fibreC2` becomes `w.e * vpi π (denExcept B C.n C.n) < w.ys.length`, and
  `readFin_value_W`/`readFin_root_W` take `hprec : wq.e * vpi π (denExcept B C.n C.n) < wq.ys.length` (they already
  have `π`, `α` a root of `π`, and `hdvd : π ∣ R.d`). Their `hD2o` steps use `order_aeval_le_mult` and
  `rootMultiplicity_le_vpi` (§4.2) instead of `coeff_rhoW_high`. Neither lemma is pinned or in the lemma map; the
  pinned `readFin_root` and `root_readFin` keep their text. About 30–60 lines in `Root.lean` and `Root2.lean`.

(ii) costs little more than (i), is exactly what the reader needs, and keeps F's gain on every fibre. (i) is the
fallback if the lead prefers C4 untouched.

### 5.2 Recommendation for C4's finite readings

Recommendation: **(ii)**, restate `prec_fibreC2` and the two `hprec` hypotheses with `vpi`.

### 5.3 C4's readings at infinity: a behaviour change, and a gap that predates F

`readInfC` (GCInt5's `resInfAt`) reads coefficient `K = e·(1 + S)` and returns `none` unless `K < #ys`, where `S` comes
from the **integrand** (`infCoords`: the largest pole order of the remainder's coordinates at infinity). The ∞ fibre's
precision is chosen by `fibreC2` without reference to the integrand, today and under F. No lemma says a reading at
infinity exists; C4's statements at infinity are iff statements (`resZeroC_iff`: `resZeroC` holds iff every reading,
finite and at infinity, is `some 0`) and stay true whatever the precision. But a reading that returns `none` makes
`resZeroC`/`resRatC` false where the residues are in fact zero or rational.

Measured on Test/Adr65C4.lean's integrands and three more (`~/scratch/adr65F/Inf.lean`), readings at
today's (`lib`) and F's (`val`) precision:

| curve, integrand | `S` | finite: `NC`, readings (lib → val) | ∞: `NC` lib → val | ∞ readings, lib | ∞ readings, val |
|---|---|---|---|---|---|
| `y² = x`, `y/x` | 0 | 5 → 5; `2` | 5 → 5 | `−2` | `−2` |
| cusp `y² = x³`, `(y/x)` on `b₁` | 0 | 11 → 11; `2` | 5 → 5 | `−2` | `−2` |
| `y³ = x`, `y/x` | 1 | 9 → 9; `3` | 18 → 18 | `−3` | `−3` |
| node `y² = x²(x+1)`, `(1 + b₁)/x` | 0 | 7 → 6; `2`, `0` | 7 → 5 | `−2` | `−2` |
| conic `y² = x² + 1`, `x + b₁` | 1 | (no finite fibre) | 5 → 3 | `−1/2`, `1/2` | `−1/2`, `1/2` |
| conic, `1` | 1 | (none) | 5 → 3 | `0`, `0` | `0`, `0` |
| `y² = x`, `x³/x` | 2 | 5 → 5; `0` | 5 → 5 | **`none`** | **`none`** |
| `y² = x`, `x⁶·y/x` | 6 | 5 → 5; `0` | 5 → 5 | **`none`** | **`none`** |
| tacnode, `x⁵·y/x` | 4 | 17 → 9; `0`, `0`, `0` | 11 → 3 | `0`, `0`, `0` | **`none`** ×3 |

The first six rows are `Test/Adr65C4.lean`'s integrands (the readings agree with its guards); the last three are
added to probe `S`. Every finite reading is the same at both precisions.

So:

- **The gap predates F:** at today's precision, `y² = x` with `x³/x` (`S = 2`) and `x⁶·y/x` (`S = 6`) already read
  `none` at infinity.
- **F widens it:** the tacnode with `x⁵·y/x` (`S = 4`) reads `some 0` at today's `NC = 11` and `none` at F's `NC = 3`.
  That changes `resZeroC` on that integrand from `true` to `false`. No test today covers it (every
  `Test/Adr65C4.lean` case reads the same at both precisions).

Nothing outside C4 calls `resZeroC`, `resRatC`, `resInfC` or `resDivC` yet (searched `Risch/`), so no answer of the
integrator changes. But C5 will rely on them. Options, for the lead:

- **(α) F applies at finite fibres only; the fibre at infinity keeps today's `NC`.** `fibreC2` cannot tell the two
  apart by `π` (`π = x` is also a finite fibre), so this needs an argument (a floor on `NC`) passed by the two callers
  at infinity (`supportC2`, `resInfC`), and the pinned statements that name `fibreC2 F S C.atInf Bi mci pX`
  (`readInf_eq_res`, `resZeroC_iff`, `resRatC_iff`, their `hermC` forms, `resDivC`'s shape) change text. It keeps
  today's behaviour exactly, gap included.
- **(β) F everywhere, and C4's reader at infinity sets its own precision** from the integrand:
  `resInfC` produces the ∞ fibre at `NC_∞ = max(F's NC, e_max·(1 + S) + 1)`. This closes the gap (every reading at
  infinity then has `K < #ys`) and would allow a later existence lemma at infinity, as `readFin_root` has at finite
  places. The same pinned statements change text (they name the ∞ fibre); the fibre in `supportC2` (checked only by
  `checkFibreK`) keeps F's `NC`. Larger: perhaps 100–200 lines in C4, with a new lemma that the reading's index is in
  range. Not designed here.
- **(γ) F everywhere, accept the change, record the gap** as known debt for C5's scoping.
- **(α′) F everywhere except where `π = x`, which keeps today's `NC`.** The fibre at infinity is always `π = x` on
  `C.atInf`, so its precision, and every reading at infinity, stay exactly as today, with no new argument and no
  pinned text changed. The cost: finite fibres over `x = 0` keep today's `NC` too (the tacnode's fibre over `x`:
  17 instead of 9; the two-level curve's singular fibre: 63 instead of 61). About 5–10 lines in `fibreC2`/`fibreC2F`
  (an `if π = X` on `NC`), and `prec_fibreC2` covers both branches.

**Recommendation: (α′) now, and (β) recorded as known debt** for C5's scoping. (α′) keeps C4's behaviour at infinity
exactly, changes no pinned statement, and gives up F's gain only on fibres over `x = 0`; the gap at infinity predates F
and is fixed properly only by (β). The gain given up is small: every fibre at infinity in §3 takes at most 0.32 s at
today's precision in the locked runs (2.4 s on the n = 5 curve, light), and the fibres over `x` at most 3.5 s.

## 6. Sizes

| piece | file | estimate (lines) |
|---|---|---|
| F1 `vpi`, `vpi_spec` | `Risch/GC/C2/Vpi.lean` (new) | 50–100 |
| F2 `order_aeval_le_mult`, `rootMultiplicity_le_vpi` | `Risch/GC/C2/Bound.lean` | 60–120 |
| F3 `hNC` in `placeTr_check`, `placeTr_data`, `checkFibreK_fibreTr` | `PlaceTrCheck.lean`, `FibreC2.lean` | 20–40 changed |
| F4 `NC` in `fibreC2`, `fibreC2F`, `checkFibre_fibreC2`, `fibreC2_eq_F` | `FibreProd.lean` | 10–30 changed |
| F5 (ii) `prec_fibreC2`, `readFin_value_W`, `readFin_root_W` | `Root.lean`, `Root2.lean` | 30–60 changed |
| (α′) today's `NC` where `π = x` (recommended) | `FibreProd.lean` | 5–15 |
| (α) a floor at infinity, if chosen instead | `FibreProd.lean`, `SupportC2.lean`, C4 `Defs.lean` and the proofs that unfold them; `Test/Adr65Statements.lean` | 40–100 changed |
| tests (§7) | `Test/Adr65AmendF.lean` (new), `Test/Adr65AmendDG1.lean` | 60–120 |

Total about **180–370** lines with (α′), **210–450** with (α) instead. Stop rule: 600. Nothing in `Risch/GC/K` or
`Risch/GC/C5*` changes.

## 7. Tests and changed expectations

- **Changed expectations** (recorded as rule 14 asks; no answer flips): `Test/Adr65AmendDG1.lean`'s `#ys` guards: with (α′) the tacnode's fibre over `x` keeps 17 and the
  cusp's 11; `rq` 7 and `sqx` 4 (`π = x² + 1`) are recomputed at the build and recorded in the build log.
- **New guards (`Test/Adr65AmendF.lean`):** `vpi` on known cases (`π ∤ P`; `π² ∣ P`; `P = π^k` exactly; `π` linear and
  of degree 2; `P` constant); the degree-4 fibre of the triple point and the tacnode's fibres at F's `NC`, passing
  `checkFibreK`; `#ys` equal to F's `NC`.
- **Negative controls (rule 9):** the existing ones in `Test/Adr65C2.lean` and `Test/Adr65AmendDG1.lean` (separators
  dropped, `ys` perturbed at index 3) still reject; with F's smallest `NC = 3` the `ys.modify 3` control must move to
  an index below `#ys` (the build picks index 1 or 2 and records it). Below the need (9b): the
  tacnode's fibre over `x` (`s = 2`, denominator orders 2; `NC = 9` by valuations, 17 under (α′)) produced at
  `NC = 3` fails `checkFibreK`,
  and at `NC = 4` passes (measured, `~/scratch/adr65F/prec2-low.log`: `NC` 1, 2, 3 false, 4 true; the fibres over
  `x² + …` fail only at `NC = 1`). So the checker does reject too little precision, and F's `NC` sits above the
  measured threshold on every fibre of §3. The guard keeps both: `NC = 3` false, the producer's `NC` true. (The degree-4 fibre of the triple point serves the
  same purpose off `π = x`; its threshold is measured at the build.)
- **C4:** `Test/Adr65C4.lean` re-run (all its cases read the same at both precisions, §5.3); plus the tacnode
  `x⁵·y/x` case at infinity as a guard for whichever of (α)/(γ) is chosen.
- **Mutation table (checklist 8):** `notes/decisions/0065F-mutants.json`, targeting `vpi` (off by one, fuel 0,
  `≠` for `==`), `fibreC2`'s `NC` (degree for valuation in one branch; `e_max` dropped) and `fibreC2F`'s branches,
  run with `--strict-listings` at the build.

## 8. Pre-sign-off checklist

1. **Rule 9c:** no input changes. `NC` is computed from `f` (the curve, C1's basis, `π`); the places stay witnesses,
   checked by `checkFibreK`. `vpi` is computed, not supplied.
2. **Degenerate settings:** `P` constant (`vpi = 0`); `π ∤ P` (`vpi = 0`, `NC = 3` for the `normFyE` part); `π` of
   degree 0 (excluded: `π` monic irreducible); `normFyE = 0` (excluded: `hN0`, `F_y ≠ 0`); `D` = 1 (`vpi = 0`). Zero
   multipliers row: `e = 0` (excluded by the checked place, `e ≥ 1`); `c = 0` (excluded, `hc0`). Off the call site:
   `order_aeval_le_mult` holds for any `a` (when `a` is not a root, `m = 0` and the bound is `ord ≤ 0`, true since the
   constant term `p(a) ≠ 0`). `rootMultiplicity_le_vpi` needs `a` a root of `π`, and the hypothesis cannot be
   dropped (corrected at the build; v1 said it could): when `a` is not a root of `π`, `a` can be a root of the
   cofactor `R` of `P = π^v·R`, and then `m > v` is possible (`π = x`, `P = x − 1`, `a = 1`: `m = 1`, `v = 0`).
3. **Honest-input controls:** every fibre of §3 at F's `NC` passes `checkFibreK`.
4. **No unstated signatures:** F1–F5 each have a stated lemma (§4).
5. **Path coverage:** `fibreC2`'s three branches (linear `π`, number-field `π`, the refused branch) all take the new
   `NC`; §3 runs the first two on finite fibres and at infinity.
6. **Stand-ins:** none.
7. **Failure sites:** none new; `checkFibre_fibreC2` is unchanged.
8. **Mutation table:** at the build (§7).
9. **Corpus reach:** unchanged (a producer speed change; the checker decides as before).
10. **Non-vacuity:** not affected.
11. **Routing:** not affected.
12. **Negative controls non-vacuous:** §7's control at `NC = 3` is measured to fail, and `NC = 4` to pass, on the same
    fibre: it fails for lack of precision, not for an unrelated reason.
13. **ImplSound:** not affected.
14. **Statement check:** `checkFibre_fibreC2` unchanged. If (α) is chosen, `Test/Adr65Statements.lean` changes for the
    statements at infinity, with the lead's sign-off.
15. **Signed generalizations:** none.

## 9. Further tightening, not designed

The bound `s ≤ e·v_π(N(F_y))` is still loose where `π` carries the singularity: on the two-level curve's singular
fibre (`e = 2`), F gives `NC = 61` while the check needs about `20` (`s = 10`, `od = 18`). The sharper bound is
`s = ord_P(F_y) ≤ v_π(N(F_y))/f_P` (the norm's valuation is `Σ_P f_P·ord_P`), without the factor `e`, which needs the
norm–valuation formula over a Dedekind domain, not divisibility; with it, `NC = max(v_π(N(F_y)) + 3, e·v_π(D) + 2)`
would be 23 there (`od = e·v_π(D) = 18` is already exact). Not scoped; recorded in known-debt 45.

## 10. Decisions for the lead

1. **Build F** (F1–F5 with (α′), about 180–370 lines), yes or no.
2. **C4's finite precision:** (ii) restate `prec_fibreC2` and the `hprec` hypotheses with `vpi` (recommended), or (i)
   take the max with `e_max·deg denExcept + 1`.
3. **Infinity:** (α′) keep today's `NC` wherever `π = x`, so the fibre at infinity and C4's readings there are
   unchanged (recommended; no pinned text changes); or (α) a floor argument for the two callers at infinity (pinned
   text at infinity changes); or (γ) F at infinity too, accepting that readings there can now fail where they did
   not (the tacnode `x⁵·y/x` case). In every case, record the reading gap at infinity, which predates F, as known
   debt, with (β) (C4's reader at infinity setting its own precision from the integrand) as the suggested fix.

## 11. Build log (2026-12-16)

Built on `adr65-amendF` after the lead's sign-off (Status). Decisions applied: F1–F4; (2) option (ii); (3) (α′).

### 11.1 What was built, against the design

| piece | where (as built) | design (§4–§6) | lines (+/−) |
|---|---|---|---|
| F1 `vpiAux`, `vpi`, `toPoly_mod_eq_zero_iff`, `vpiAux_spec`, `vpi_spec`, `vpi_le_natDegree` | `Risch/GC/C2/Bound.lean` | a new `Vpi.lean` was planned; `Bound.lean` already holds the order bounds and is upstream of every user, so F1 sits there | 161 / 0 with F2 |
| F2 `order_aeval_eq_mult` (an equality: `ord_t p(a + c·tᵉ) = e·m`), `rootMultiplicity_le_vpi`, `order_aeval_le_vpi` | `Bound.lean` | `order_aeval_le_mult` was planned as a bound; the equality costs nothing more and gives it | (above) |
| F3 `placeTr_check`, `placeTr_data`, `checkFibreK_fibreTr`: `hNC` is `e·(v_π(N F_y) + v_π(D)) + 3 ≤ NC` | `PlaceTrCheck.lean`, `FibreC2.lean` | as designed | 21 / 17 |
| F4 `precK` (by degrees when `π = x`, decision (α′)), `vpi_le_precK_N`; `fibreC2`, `fibreC2F`, `checkFibre_fibreC2` | `FibreProd.lean` | as designed; `fibreC2_eq_F` needed no change | 29 / 9 |
| F5 (ii) `prec_fibreC2` now concludes `e·v_π(D) < #ys`; `readFin_value_W`, `readFin_root_W` take that `hprec` and bound `ord D(x(t))` by `order_aeval_le_vpi` | `Risch/GC/C4/Root.lean`, `Root2.lean` | as designed | 33 / 26 |
| tests | `Test/Adr65AmendF.lean` (new), `Test/Adr65AmendDG1.lean`, `Test/Adr65C4.lean` | §7 | 125 / 7 |

Library total +244 / −52, tests about +125: inside §6's 180–370. No pinned statement changed (`Test/Adr65Statements.lean`
passes unchanged); nothing in `Risch/GC/K` or `Risch/GC/C5*` changed; `ApproxF.lean` untouched (it waits for debt 49).
One fix while building: `vpi_le_precK_N`'s `rw [natDegree_toPoly]` found no match (the hypotheses already had the
`toPoly` form); it is a `simp only` on the goal.

**Checklist item 2, corrected at the build:** `rootMultiplicity_le_vpi` keeps the hypothesis "`a` is a root of `π`" (§8,
row 2, says why, with the counterexample `π = x`, `P = x − 1`, `a = 1`).

### 11.2 Changed expectations (rule 14; no answer flips)

| guard | before | after | why |
|---|---|---|---|
| `Adr65AmendDG1`, `rq` (`y² = x² + 1`, `π = x² + 1`, ramified) | `some (some 2, 2, true, [(2, 2, 7)])` | `some (some 2, 1, true, [(2, 2, 5)])` | `k = v_π(N F_y) + v_π(D) = 1` (was `deg = 2`); `NC = 2·1 + 3 = 5` |
| `Adr65AmendDG1`, `sqx` (`y² = x`, `π = x² + 1`, unramified) | `some (some 1, 1, true, [(1, 4, 4)])` | `some (some 1, 0, true, [(1, 4, 3)])` | `π ∤ N F_y`, `π ∤ D`: `k = 0`, `NC = 3` |
| `Adr65AmendDG1`, `cusp`, `tacFib` (over `x`) | unchanged (11; 17) | unchanged | (α′) |

`info`'s second component is now `precK` (it was the degree sum). Both fibres still pass `checkFibreK`. The `ys.modify 3`
controls of §7 did not need to move: they sit on fibres over `x` (17 coefficients), which (α′) leaves alone.

### 11.3 New guards (`Test/Adr65AmendF.lean`)

- `vpi`: `(x−1)²(x+2)` at `x − 1` is 2; `x + 2` at `x − 1` is 0; `(x−1)³` is 3; the constant 5 is 0; `0` is 0;
  `(x²+1)²·x` at `x² + 1` is 2; `x` at `x² + 1` is 0; and `vpi ≤ deg`.
- Fibres at F's `NC`, all passing `checkFibreK`: the tacnode over `x² ∓ x + 1/2`: `NC = 7` (was 31); over `x` (α′): 17,
  unchanged; the tacnode moved to `x = 1` (`Ctac1`: `y⁴ + y² − (x − 1)⁴`): `v_π(N F_y) = 4`, `v_π(D) = 2`, so
  `NC = 1·6 + 3 = 9` (by degrees `1·(12 + 2) + 3 = 17`). This is the guard with `v_π(D) > 0`. The triple point's
  degree-4 fibre: `NC = 5` (was 33).
- At infinity (`Test/Adr65C4.lean`): the tacnode's `x⁵·y/x` reading stays `some 0` at today's precision (α′).
- **Negative controls (rule 9; the lead's "tacnode-at-NC-3"):** the tacnode over `x` produced at `NC = 3` fails
  `checkFibreK` and at `NC = 4` passes; the same on the valuation branch, `Ctac1` over `x − 1`: `NC = 3` fails, `4`
  passes (F's `NC` is 9). Measured thresholds (`~/scratch/adr65F/Thresh.lean`): `Ctac1` over `x − 1`: `NC` 1–3 false,
  4–9 true; the triple point's degree-4 fibre: `NC` 1 false, 2–6 true (F gives 5). Each control fails for lack of
  precision alone: the same fibre passes one coefficient later (checklist 12).

### 11.4 Checks run (branch head before the gate)

- `scripts/heavy_run.sh scripts/capped.sh 16384 -- lake build`: passed (9584 jobs) after the fix above.
- Single-file compiles (`-DautoImplicit=false`), all without errors: `Test/Adr65AmendF.lean`, `Adr65AmendDG1`,
  `Adr65C2`, `Adr65C3`, `Adr65C4`, `Adr65C4b`, `Adr65Statements`.
- `scripts/check_axioms.sh`: "axiom audit passed (46525 declarations, 25 CompPoly bridge declarations)".
- `python3 scripts/check_imports.py`: passed (2234 files). `python3 scripts/check_lemma_map.py`: passed (460 proved
  rows, 0 warnings).
- The lemma map: RISCH-164's source cell updated to cite Cohen's Theorem 6.1.3, p. 298 (ADR 0025, "Source check:
  Cohen"; pending since then for the next gated merge). No new rows: F's lemmas are not paper lemmas, and RISCH-0065-10
  states no precision.

### 11.5 Mutation table (checklist 8)

Spec `notes/decisions/0065F-mutants.json`, re-targeted at the library (harness rule 10): its draft is the chain from
`Bound` to `FibreProd` (`Bound`, `Assemble`, `TransportDefs`, `NormFy`, `PlaceTrCheck`, `FibreC2`, `FibreProd`: listing
only `Bound` and `FibreProd` is a spec error, since the modules between import `Bound`); its tests are
`Test/Adr65AmendF.lean` and `Test/Adr65AmendDG1.lean`. Command:
`scripts/heavy_run.sh --light python3 scripts/mutate_common.py notes/decisions/0065F-mutants.json --root . --strict-listings`,
exit code 0:

```
proofs sorried (rule 12): 35; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (11.2 s, peak 5503 MB)
M1 vpi never counts (the + 1 dropped): 9 #guard failures, 0 other errors -> caught
M2 vpi with fuel 1: 7 #guard failures, 0 other errors -> caught
M3 vpi's test negated: 9 #guard failures, 0 other errors -> caught
M4 precK by degrees off π = x (amendment F undone): 6 #guard failures, 0 other errors -> caught
M5 precK drops v_π(D): 1 #guard failures, 0 other errors -> caught
M6 (α′) negated: 9 #guard failures, 0 other errors -> caught
M7 (α′) dropped (valuations over x too): 3 #guard failures, 0 other errors -> caught
M8 fibreC2F (number-field π) one coefficient short: 5 #guard failures, 0 other errors -> caught
summary: 8 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
BASE (proofs on): 0 #guard failures, 0 other errors (16.6 s, peak 5638 MB)
P1 fibreC2 (proofs only) precision by degrees: 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 1 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
```

M5 (`v_π(D)` dropped) is caught by one guard only, `Ctac1`'s (`NC` 9 → 7): the only fibre in the tests with
`v_π(D) > 0` off `π = x`. P1 (`fibreC2`'s `NC` by degrees, which the compiled `fibreC2F` never runs) is caught with
proofs on (3 errors, in the proofs that unfold `fibreC2`'s `NC`).

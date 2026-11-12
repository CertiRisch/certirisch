# ADR 0022: trig descent (one radical over `sin`/`cos`/`tan` of `q·x`)

**Status:** **draft v2, for the independent review (after Friday night; lead); not signed off.**
Branch `adr22-trig-descent`. v1 → v2 follows the lead's answers (2026-11-11; "Lead's answers" below):
`integral` means the certificate identity in `L` (T7, S5, S5′; R1 updated); non-vacuity is
deferred explicitly; the inverse rule is accepted.
Draft `~/scratch/adr22/Draft.lean` (Appendix A), tests `~/scratch/adr22/Tests.lean`
(Appendix B), mutants `~/scratch/adr22/mutants.json` (Appendix C).
- Follows the mixed-case spike (`~/scratch/spike-mixed/REPORT.md`, 2026-11-11). Its first target,
  T1, was approved in principle by the lead the same day.
- The number: 0021 is taken on `origin/adr21-biquadratic`, and 0022 is free on `main` and every
  open branch (`git ls-tree`, `git grep "ADR 0022"`, 2026-11-11).
- Cites:
  - ADR 0008: `Expr`, `ExpLog`, definedness;
  - ADR 0009: the scaling lemma G2, `hasElementaryIntegral_scale_iff`;
  - ADR 0010: the substitution route this extends;
  - ADR 0012 M1: `LvlK`, `QF`, `substK`;
  - ADR 0014/0017: `routeExpr2`, its meaning, and decision 7's `L`-level claim;
  - ADR 0018: trig as exp over ℚ(i), `ExprK`.

## Summary

- **The class.** An exp/log expression `e` over ℚ(i), in ADR 0018's form for trig
  (`sin(qx) = (e^{iqx} − e^{−iqx})/(2i)`), with these properties:
  - every exponential is `exp(i·r·x)`, `r ∈ ℚ`;
  - there is at most one radicand `A`, with radical nodes `exp(c·log A)`, `c ∈ ℚ \ ℤ`;
  - **`x` appears nowhere else** (`x`-free after substitution);
  - inverses are of one-term normal forms only.
- **The descent.**
  - Choose `q`, an exponent dividing all the others, and put `u = e^{iqx}`.
  - Normalize `e = Σ c_j(u)·A^{γ_j}`, with `c_j ∈ ℚ(i)(u)` and `γ_j` integer combinations of
    the radical exponents.
  - Change generator: `t = −i(u − 1)/(u + 1) = tan(qx/2)`, `u = (1 + it)/(1 − it)`
    (a Möbius map over ℚ(i)), and `t′ = (q/2)(1 + t²)`.
  - Fold in `1/t′` and check that the radicand and every coefficient are real, i.e. in ℚ(t).
  - The result is an ordinary ℚ expression `e_t = Σ c_j^t(t)·exp(γ_j·log a_t)` with
    `e = t′·e_t(t)`. It is routed by `routeExpr2` (ADR 0017) to G0, Hyp, HypB, HypK or Sq.
- **What is new:**
  - the front end `toTrig`, computed from `e` (rule 9c);
  - the transfer lemma S2, `e = t′·e_t(t)` in every structure where `e` is defined;
  - the transfer of `routeExpr2`'s answers back to `e` (S4, S5).
  - No Bronstein 1990 and no new structure theorem.
- **Reach** (spike, untrusted): about **108** Rubi trig entries are in the class, of which today's
  Python producers reach **86** (78 `integral`, 8 `notElementary`). The 8 match Rubi's 8
  special-function entries.
- **Estimate:** 4 stages, caps 2 + 4 + 3 + 3 = 12 days; 1,500–3,000 Lean lines plus 300–600
  Python.

## Context

- **ADR 0010** handles one radical over one first step `θ₀ = e^{qx}` (`q ∈ ℚ`) or `log x`, with
  `x` allowed in the integrand (`x` is stored as a v1 step). Here `q` is imaginary, and the
  integrand is `x`-free, so `x` need not be stored. The problem becomes purely algebraic in `t`,
  which is exactly what ADR 0014/0017's router already hands to the algebraic entry points.
- **ADR 0018** gives trig `integral` answers by certificate over K-towers. It has no radicals and
  no `notElementary`.
- **Why the Möbius map:** the radicand and coefficients in `u` have ℚ(i) coefficients (`sin` is
  `(u − u⁻¹)/(2i)`). In `t` they are over ℚ whenever the integrand is real. The spike found all
  108 in-class radicands over ℚ, so the ℚ entry points apply unchanged.

## Definitions for sign-off (Lean text: Appendix A)

| | name | what |
|---|---|---|
| T1 | `linK`, `trigNode?`, `radNodeK?` | linear forms `a·x + b`; trig nodes `exp(i·r·x)`; radical nodes `exp(c·log A)` with `c ∈ ℚ \ ℤ` |
| T2 | `trigRs`, `chooseQ` | the trig exponents; `q` = one that divides every exponent (all such candidates have the same `|q|`) |
| T3 | `Term`, `addTerm`, `addSum`, `mulSum`, `nf`, `radicandK` | the normal form `Σ c(u)·A^γ`; refuses `x` outside trig nodes, other `exp`/`log`, a second radicand, the inverse of a multi-term sum, an exponent that is not a multiple of `q` |
| T4 | `mobU`, `toT`, `invTp`, `realPoly`, `realQ` | `u = (1 + it)/(1 − it)`; `c ↦ c(u(t))` (ADR 0012's `substK`); `1/t′`; realness on the reduced form (monic coprime denominator: canonical) |
| T5 | `polyExpr`, `lvlExpr`, `TrigProblem`, `etOf`, `toTrig` | the problem `(q, a_t, terms, e_t)`, all computed from `e` |
| T6 | `TrigRouted`, `routeTrig`, `verdict` | the run: no route, or `routeExpr2` on `e_t` |
| T7 | `tOf`, `LiouvilleId`, `TrigRouted.Holds` | `t = −i(u − 1)/(u + 1)`; the meaning, `L`-level as ADR 0017's decision 7: `true` ⇒ the **certificate identity** `e = Σ cᵢ·uᵢ′/uᵢ + v′` (constants `cᵢ`) holds **in `L`** (as Amendment F3; the shape of `hasElementaryIntegral_of_liouville`); `false` ⇒ no elementary integral over `L`, any constants |

## Statements for sign-off (Appendix A)

| | name | statement |
|---|---|---|
| S1 | `routeTrig_eq` | provenance: the verdict is `routeExpr2`'s on the computed `e_t` |
| S2 | `toTrig_sound` | **the transfer.** In any structure where `e` is defined (`X′ = 1`, constants exactly `C`, `σ` into the constants): `i·q·X ∈ S.A`, and with `u = S.E(σ(iq)X)`, `t = tOf σ u`, we have `u ≠ 0`, `u + 1 ≠ 0`, `t′ = (q/2)(1 + t²) ≠ 0`, `e_t` defined at `t`, and `e = t′·e_t(t)` |
| S3 | `routeTrig_sound` | every answer holds, under ADR 0008's hypotheses for `e` (`L` generated by `x` and `e`'s subterm values) |
| S4 | `routeTrig_notElementary` | `routeExpr2`'s `notElementary` on `e_t` ⇒ `e` has no elementary integral over `L` |
| S5 | `routeTrig_integral` | `routeExpr2`'s `integral` on `e_t` ⇒ the certificate identity for `e` holds in `L` (`LiouvilleId`) |
| S5′ | `routeTrig_hasElementaryIntegral` | the corollary: `HasElementaryIntegral L` (same constants), by `hasElementaryIntegral_of_liouville` |
| S6 | `routeTrig_no_flip` | two runs never answer `true` and `false` on one `e` when a model exists |

**Proof plan.**
- **S2.** The front end's evaluation: `nf`'s sum evaluates to `e`, and each trig node is
  `u^{r/q}`, by `E_add` on the subgroup `S.A`. The radical nodes give `A^γ` (`E_add` again, since
  `γ·Lg A` is an integer combination of the nodes' arguments). The Möbius identity
  `u = (1 + it)/(1 − it)` holds with `t = tOf σ u`, and `u + 1 ≠ 0` because `u′ = iq·u ≠ 0` while
  `(−1)′ = 0`. `t′` is computed from `u′`. `e_t` is defined: its radical arguments are integer
  combinations of `e`'s, and its denominators are nonzero at `t` because `t` is transcendental
  over `C` (`t′ ≠ 0`, `C` algebraically closed). Realness: `realQ c = some g` gives
  `ofQ g = c` (T4).
- **S4.**
  - The `x`-free part `F = C(u, A-values)` of `L` is `D`-stable.
  - Under the scaled derivation `D/t′`, `F` is a model of `e_t` with `t′ = 1`: ADR 0017's
    `routeExpr2_sound` hypotheses, with `hgen` from `F`'s definition.
  - `notElementary` over `F` (scaled) gives none over `F` under `D`, by G2.
  - `L = F(x)` with `x′ = 1 ∈ F` is an elementary extension of `F`, so an elementary integral
    over `L` would be one over `F` (transitivity of `ElementaryTower`).
- **S5.** Each route's soundness proof already builds a Liouville identity before concluding
  `HasElementaryIntegral`: `hlf` in `Route/Sound.lean:176`, `Run2Sound.lean:158/168`,
  `BridgeG0K.lean:375`, `BridgeSq.lean:246`. In the scaled `x`-free part `F` (derivation
  `D̃ = D/t′`) it reads `e_t = Σ cᵢ·D̃uᵢ/uᵢ + D̃v`.
  - Multiplying by `t′` gives `e = Σ cᵢ·Duᵢ/uᵢ + Dv` in `F` under `D`. `D̃`- and `D`-constants
    coincide, since `t′ ≠ 0`.
  - The inclusion `F ⊆ L` commutes with `D`, so the identity holds in `L` (R1).
  - S5′ is `hasElementaryIntegral_of_liouville` in `L`.
- **S6** follows from S3 in a model, as ADR 0017's N8 (`verdict2_false_holds`).

## Rule 9c table (checklist item 1)

| input | kind | where from |
|---|---|---|
| `e` | problem | the user |
| `q`, the radicand `A`, the normal form, `a_t`, `terms`, `e_t` | problem data | **computed from `e`** by `toTrig` (T2–T5) |
| `pr`, `pr2` | witnesses (untrusted producers) | as ADR 0014/0017; they see only `e_t`'s problems, which `routeExpr2` computes from `e_t` |

Nothing is supplied except the producers' witnesses.

## Pre-sign-off checklist (CLAUDE.md), run on draft v2 (v1's, re-run)

1. **Rule 9c:** the table above. No problem data is supplied.
2. **Degenerate settings**, each with a machine-checked test (Appendix B) where one is feasible:
   - no trig node: `none` (`√2`);
   - `q = 0` cannot occur (`trigNode?` needs `im ≠ 0`);
   - radicand `0`: `none` (`√0·sin x`);
   - no radical: `a_t = 1`, `e_t` rational (`sin 2x·cos x`);
   - a zero coefficient is dropped (`addTerm`; M19 equivalent);
   - the inverse of a multi-`γ` sum: `none` (`1/(1 + √(sin x))`);
   - exponents with no common divisor among them: `none` (`sin 2x·cos 3x`);
   - characteristic `p` and the zero derivation are excluded by S2's hypotheses (`CharZero C`,
     `X′ = 1`);
   - `u = −1` and `t′ = 0` are excluded in S2's conclusion.
3. **Honest-input controls:** `cos³x·√(sin x)` (radicand `2t/(1 + t²)`, coefficient
   `((1 − t²)/(1 + t²))³·2/(1 + t²)`), `1/√(1 + sin² 2x)` (q chosen up to sign),
   `tan x·√(cos x)`, `1/√(cos x)`, `(√(sin x))⁻³` all pass.
4. **No unstated signatures:** every definition is covered by S1–S6 and S5′.
5. **Path coverage:** `routeTrig` is `toTrig` and then `routeExpr2`, whose routes are ADR
   0017's, all stated.
   - **Not yet:** an end-to-end path test on a real Rubi entry through a producer (e.g.
     `cos³x·√(sin x)` to Hyp stage 2a). That is a stand-in to be run in S4 with the computed
     certificate (item 6). The draft's tests check `toTrig`'s computed problem exactly.
6. **Stand-ins:** none in the draft. The S4 path test is recorded above.
7. **Failure-site table:** below. `check_failure_sites.py` output is in Appendix C.

### Failure-site table

| failure site | effect | excluded by |
|---|---|---|
| `x` outside a trig node read as `u` | a wrong problem in `t` | `toTrig_sound` (`e = t′·e_t(t)`); `nf` refuses `x` |
| a trig exponent that is not a multiple of `q` | a non-integer power of `u` | `toTrig_sound`; `chooseQ`, `nf` |
| a second radicand, or a `log` outside a radical | a wrong normal form | `toTrig_sound`; `nf` |
| a non-real radicand or coefficient in `t` | a ℚ expression that is not `e`'s | `toTrig_sound`; `realQ` |
| `u = −1` or `t′ = 0` (the Möbius map's pole) | division by zero | `toTrig_sound` |
| `e_t` undefined where `e` is defined | a routed answer about nothing | `toTrig_sound` |
| `notElementary` true only on the `x`-free part | an `L`-level overclaim | `routeTrig_notElementary` |
| `integral` true only on the `x`-free part | an `L`-level overclaim | `routeTrig_integral` (R1) |
| a producer-chosen sub-problem (rule 9c) | a cited question not from `e` | `routeTrig_eq` |
| two runs disagree | a flip | `routeTrig_no_flip` |

### Mutants (Appendix C)

20 mutants of the definitions (`scripts/mutate_common.py`, fresh copy per mutant, only `#guard`
failures count): **16 caught, 4 equivalent with reasons, 0 unexplained survivors**. The first run
had 7 survivors:
- 4 were equivalent: M4 and M7 are redundant pairs (`chooseQ`'s filter and `nf`'s multiple
  check); M5 only flips `q`'s sign; M19 is a zero term.
- 3 were test gaps (M3b, M6, M18), each closed by a new guard: a complex radical exponent, `x`
  read as `u` where that is real, and `exp(i·(x·x + x))`.

## Corpus impact

- **From the spike (SymPy and the repo's untrusted Python producers; not yet through Lean):**
  - 108 Rubi trig entries are in the class (one genuine radical, `x`-free); `hyp_reach.json`
    holds 107 of them.
  - With `t = tan(qx/2)`, every radicand is over ℚ: 36 cubic, 64 quartic, 5 genus 0, 3 other.
  - Reached by today's producers, 86:
    - stage 2a: 30 `integral`, 8 `notElementary`;
    - 2b-1: 6;
    - 2b-2: 37, over ℚ(√−1), ℚ(√2), ℚ(√−2), ℚ(√10);
    - G0: 5.
  - Unreached: residue field larger than quadratic (10), two quadratic fields (6), 2b-2 no
    certificate (1), script errors (3), timeout (1).
  - **Control:** the 8 `notElementary` are exactly Rubi's 8 special-function entries.
- **To be measured in stage S4** with the Lean `toTrig` and `routeExpr2`. The Lean class can
  differ from the spike's SymPy classification, e.g. how `sec`/`csc` are written, and inverses of
  multi-term sums. Stop trigger 4 applies.
- **Not covered:** `x` beside or inside the radicand (30 genuinely mixed entries, Bronstein
  1990); a bottom radical with trig above (27); several radicals (11); collapsing radicals and
  perfect powers (50).

## Stages, caps, stop triggers

| stage | content | size | cap |
|---|---|---|---|
| S1 | T1–T7 verbatim in `Risch/Trig/Defs.lean`; Appendix B as `Test/TrigChecks.lean`; S1 (`routeTrig_eq`); the statement check `Test/Adr22Statements.lean` with its negative control | 300–600 | 2 days |
| S2 | S2 (`toTrig_sound`): `nf`'s evaluation, the Möbius identity, `t′`, realness (`realQ` ⇒ `ofQ`), definedness | 600–1,200 | 4 days |
| S3 | S4, S5, S3, S6: the scaled `x`-free part as a model of `e_t`; G2; the lift to `L` | 400–900 | 3 days |
| S4 | the corpus: ADR 0018's trig generator, producers on `e_t` (the route producers), the run, `Test/` files under the caps, README, build log | 300–600 Lean + 300–600 Python | 3 days |

**Stop and report:**
1. S2's transfer needs more than the normal form, the Möbius identity and the chain rule (for
   example, a constants issue: `x = 2·atan t` is a log only over ℚ(i)(t)).
2. Some route's `integral` meaning does not yield a Liouville identity in its field (R1). The
   fallback is S5 restricted to the routes that do, which needs sign-off.
3. Any routed answer differs from the entry point's own (a flip), or from Rubi's answer kind.
4. Reach through the Lean entry points falls below 60.
5. `x`-freeness or realness cannot be stated from `e` alone.
6. A stage exceeds its cap.
7. Any signed-off statement or definition has to change.

## Risks

- **R1 (S5, the `integral` lift; updated for v2).** With `integral` read as the certificate
  identity (lead, 2026-11-11), there is no compositum. The identity holds in `F` once it is
  rescaled by `t′`, and `F ⊆ L` as differential fields carries it to `L` (checked above: the
  constants are the same under `D/t′` and `D`; `logDeriv` scales by `1/t′`).
  - **What remains:** exposing each route's Liouville identity, which today is internal to the
    proofs (`hlf` before `hasElementaryIntegral_of_liouville`), as a statement S3 can use. Either
    small lemmas beside each bridge, or a uniform "verdict `true` ⇒ `LiouvilleId`" for
    `routeExpr2` (ADR 0017's N5′ in identity form). Those are new lemmas on signed-off routes,
    not changed statements.
  - Stop trigger 2 now reads: if any route's `integral` meaning does not yield a Liouville
    identity.
- **R2 (S4, a model on a subfield).** The `x`-free part needs a `Differential` structure (scaled)
  on an intermediate field. ADR 0017's "reads" used `D`-stable subfields, and the same route is
  planned here. A new `Differential` instance would need sign-off: CLAUDE.md, instances.
- **R3 (reach).** The spike's 86 are from Python producers and the SymPy class, so the Lean
  numbers may be lower (stop trigger 4).

## Non-vacuity: deferred (lead's answer 2)

- **Tried:** ADR 0018's formal model (K14 `towerModelK`, K20 `integrateK_nonvacuous`). It gives,
  for an expression whose tower ADR 0018's builder certifies, an `ExpLog` structure on
  `LvlK ℚ(i) n` (`σ = LvlK.cst`, `X = LvlK.x n`) in which the expression is defined.
- **Why it is not enough here:** S3's hypotheses are those of `routeExpr2_sound` (ADR 0017),
  which need algebraically closed constants `C` with `Const(L) = C`. The formal model's constants
  are ℚ(i).
- **Deferred:** a model over `AlgebraicClosure ℚ` is the work ADR 0017's N7 did for G0K and Sq,
  and is not cheap, so it is deferred explicitly, as ADR 0017 did for HypB/HypK.
- **Recorded:** K14 already shows the class's *definedness* hypothesis is satisfiable for any
  `e` the builder certifies.

## Lead's answers (2026-11-11)

1. **S5 at the `L` level, with `integral` meaning the certificate identity** (as F3). The
   identity in the `x`-free field `F` holds in `L`, since `F ⊆ L` as differential fields.
   Checked, and R1 updated (T7 `LiouvilleId`, S5, S5′).
2. **Non-vacuity:** try ADR 0018's K20 formal model; if not cheap, defer explicitly. Deferred,
   see above.
3. **The inverse rule** (inverses of multi-`γ` sums refused): accepted.

## Appendix A: the Lean draft v2 (`~/scratch/adr22/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0022 draft v2: trig descent (one radical over `sin`/`cos`/`tan` of `q·x`)

Definitions T1–T7 and statements S1–S6 (with S5′) for sign-off. Statements are `sorry` (the draft compiles);
nothing here is in `Risch/`.

The class: an exp/log expression `e` over `ℚ(i)` (ADR 0018's form for trigonometric integrands:
`sin(qx) = (e^{iqx} − e^{−iqx})/(2i)`) whose exponentials are all `exp(i·r·x)` (`r ∈ ℚ`), with
one radicand `A` (radical nodes `exp(c·log A)`, `c ∈ ℚ`), and **no `x` outside the exponents**.
With `u = e^{iqx}` and `t = −i(u − 1)/(u + 1)` (so `t = tan(qx/2)`, `u = (1 + it)/(1 − it)`),
`t′ = (q/2)(1 + t²)` and `e = t′ · e_t(t)` for an expression `e_t` over `ℚ` in `t`: the routed
problem of ADR 0014/0017 (`routeExpr2`), whose answers transfer back (S3–S5).
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

/-- `ℚ(i)`. -/
abbrev QI := QF (-1)
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
/-- `i`. -/
def ι : QI := QF.ω (-1)

/-! ## T1: linear forms and trig nodes -/

/-- **T1.** `a·x + b` for an `ExprK ℚ(i)` built from `x`, constants, `+`, `−`, `·` by a constant,
and the inverse of a constant; `none` otherwise. -/
def linK : ExprK QI → Option (QI × QI)
  | .x => some (1, 0)
  | .cst c => some (0, c)
  | .add a b => do let (a₁, b₁) ← linK a; let (a₂, b₂) ← linK b; pure (a₁ + a₂, b₁ + b₂)
  | .neg a => do let (a₁, b₁) ← linK a; pure (-a₁, -b₁)
  | .mul a b => do
      let (a₁, b₁) ← linK a; let (a₂, b₂) ← linK b
      if a₁ = 0 then pure (b₁ * a₂, b₁ * b₂)
      else if a₂ = 0 then pure (a₁ * b₂, b₁ * b₂) else none
  | .inv a => do let (a₁, b₁) ← linK a; if a₁ = 0 ∧ b₁ ≠ 0 then pure (0, b₁⁻¹) else none
  | _ => none

/-- **T1.** A trig node `exp(i·r·x)`, `r ∈ ℚ`, `r ≠ 0`: its `r`. -/
def trigNode? : ExprK QI → Option ℚ
  | .exp a => do
      let (c, b) ← linK a
      if b = 0 ∧ c.re = 0 ∧ c.im ≠ 0 then pure c.im else none
  | _ => none

/-- **T1.** A radical node `exp(c·log A)`, `c ∈ ℚ \ ℤ`: `(c, A)`. -/
def radNodeK? : ExprK QI → Option (ℚ × ExprK QI)
  | .exp (.mul (.cst c) (.log a)) | .exp (.mul (.log a) (.cst c)) =>
      if c.im = 0 ∧ c.re.den ≠ 1 then some (c.re, a) else none
  | _ => none

/-! ## T2: the generator `u = e^{iqx}` -/

/-- **T2.** The trig exponents `r` of `e` (subterms order, with repetitions). -/
def trigRs (e : ExprK QI) : List ℚ := e.subterms.filterMap trigNode?

/-- **T2.** `q`: the first `r` (in `trigRs` order) of least `|r|` that divides every `r`
(`r/q ∈ ℤ`); `none` if there is none. `u = e^{iqx}` is then a node's value or its inverse. -/
def chooseQ (rs : List ℚ) : Option ℚ :=
  let cands := rs.filter fun q => rs.all fun r => (r / q).den = 1
  cands.foldl (fun acc q => match acc with
    | none => some q
    | some p => if |q| < |p| then some q else some p) none

/-! ## T3: the normal form `Σ c(u)·A^γ` -/

/-- **T3.** A term `c(u)·A^γ` (`c ∈ ℚ(i)(u)`, `u` read as `LvlK.x 0`, `γ ∈ ℚ`). -/
abbrev Term := ℚ × LvlK QI 0

/-- Add a term to a sum (merging equal `γ`; zero coefficients dropped). -/
def addTerm (s : List Term) (t : Term) : List Term :=
  match s.find? (·.1 = t.1) with
  | some p => (s.filter (·.1 ≠ t.1) ++ [(t.1, p.2 + t.2)]).filter (·.2 ≠ 0)
  | none => if t.2 = 0 then s else s ++ [t]

def addSum (s t : List Term) : List Term := t.foldl addTerm s

def mulSum (s t : List Term) : List Term :=
  s.foldl (fun acc a => t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc) []

/-- **T3.** The normal form of `e` given `q` and the radicand `A` (`none` if `e` leaves the class:
`x` outside a trig node, another `exp`/`log`, a second radicand, a non-monomial inverse, or a
trig exponent not a multiple of `q`). -/
def nf (q : ℚ) (A : ExprK QI) : ExprK QI → Option (List Term)
  | e@(.exp _) =>
      match trigNode? e, radNodeK? e with
      | some r, _ => if (r / q).den = 1 then some [(0, LvlK.x 0 ^ (r / q).num)] else none
      | none, some (c, a) => if a = A then some [(c, 1)] else none
      | none, none => none
  | .x => none
  | .log _ => none
  | .cst c => some (if c = 0 then [] else [(0, LvlK.const c)])
  | .add a b => do pure (addSum (← nf q A a) (← nf q A b))
  | .mul a b => do pure (mulSum (← nf q A a) (← nf q A b))
  | .neg a => do pure ((← nf q A a).map fun t => (t.1, -t.2))
  | .inv a => do
      match ← nf q A a with
      | [(γ, c)] => if c = 0 then none else pure [(-γ, c⁻¹)]
      | _ => none
  | .zpow a k => do
      let s ← nf q A a
      if 0 ≤ k then pure ((List.range k.toNat).foldl (fun acc _ => mulSum acc s) [(0, 1)])
      else match s with
        | [(γ, c)] => if c = 0 then none else pure [(γ * k, c ^ k)]
        | _ => none

/-- **T3.** The radicand of `e`: the `A` of its first radical node (all must share it). -/
def radicandK (e : ExprK QI) : Option (ExprK QI) :=
  (e.subterms.filterMap radNodeK?).head?.map (·.2)

/-! ## T4: the Möbius change of generator and the realness check -/

/-- **T4.** `u = (1 + i·t)/(1 − i·t)` in `ℚ(i)(t)` (`t` read as `LvlK.x 0`). -/
def mobU : LvlK QI 0 := (1 + LvlK.const ι * LvlK.x 0) / (1 - LvlK.const ι * LvlK.x 0)

/-- **T4.** `c(u) ↦ c(u(t))`. -/
def toT (c : LvlK QI 0) : LvlK QI 0 := substK mobU c

/-- **T4.** `1/t′ = 2/(q·(1 + t²))`. -/
def invTp (q : ℚ) : LvlK QI 0 := LvlK.const ((2 / q : ℚ) : QI) / (1 + LvlK.x 0 ^ 2)

/-- A polynomial over `ℚ(i)` with all coefficients real, as one over `ℚ`. -/
def realPoly (p : Poly QI) : Option (Poly ℚ) :=
  let cs := (List.range (p.natDegree + 1)).map p.coeff
  if cs.all (·.im = 0) then some (CompPoly.CPolynomial.ofArray (cs.map (·.re)).toArray) else none

/-- **T4. Realness:** `c ∈ ℚ(i)(t)` with real coefficients in its reduced form (monic coprime
denominator: canonical, so `c ∈ ℚ(t)` iff this succeeds), as an element of `ℚ(t)`. -/
def realQ (c : LvlK QI 0) : Option (Lvl 0) := do
  let n ← realPoly (show Frac QI from c).1.num
  let d ← realPoly (show Frac QI from c).1.den
  pure (n.eval₂ (Frac.C : ℚ →+* Frac ℚ) (Lvl.x 0) / d.eval₂ (Frac.C : ℚ →+* Frac ℚ) (Lvl.x 0))

/-! ## T5: the problem in `t` -/

/-- A polynomial over `ℚ` as an `Expr` in `x` (Horner). -/
def polyExpr (p : Poly ℚ) : Expr :=
  (List.range (p.natDegree + 1)).reverse.foldl
    (fun acc i => .add (.mul acc .x) (.rat (p.coeff i))) (.rat 0)

/-- An element of `ℚ(t)` as an `Expr` (`num/den`). -/
def lvlExpr (g : Lvl 0) : Expr :=
  .mul (polyExpr (show Frac ℚ from g).1.num) (.inv (polyExpr (show Frac ℚ from g).1.den))

/-- **T5.** The problem `toTrig` computes from `e`. Problem data only (rule 9c). -/
structure TrigProblem where
  q : ℚ
  /-- the radicand in `t`, over `ℚ` -/
  aT : Lvl 0
  /-- the terms `(γ, c_t)`: `c_t = c(u(t))/t′ ∈ ℚ(t)` -/
  terms : List (ℚ × Lvl 0)
  /-- the routed expression `e_t = Σ c_t·exp(γ·log aT)` (`γ = 0`: `c_t` alone) -/
  et : Expr

/-- **T5.** `e_t` from the terms. -/
def etOf (aT : Lvl 0) (terms : List (ℚ × Lvl 0)) : Expr :=
  terms.foldl (fun acc p => .add acc
    (if p.1 = 0 then lvlExpr p.2
     else .mul (lvlExpr p.2) (.exp (.mul (.rat p.1) (.log (lvlExpr aT)))))) (.rat 0)

/-- **T5. `toTrig`:** the problem of `e`, or `none`. Computed from `e` (rule 9c): `q` (T2), the
radicand `A` (T3; `1` if there is none), the normal form, the Möbius change and the scaling
`1/t′` (T4), and realness of the radicand and of every coefficient. -/
def toTrig (e : ExprK QI) : Option TrigProblem := do
  let q ← chooseQ (trigRs e)
  let A := (radicandK e).getD (.cst 1)
  let s ← nf q A e
  let aK ← match radicandK e with
    | some a => match ← nf q A a with
        | [(0, c)] => pure c
        | _ => none
    | none => pure 1
  let aT ← realQ (toT aK)
  let terms ← s.mapM fun p => do pure (p.1, ← realQ (toT p.2 * invTp q))
  pure ⟨q, aT, terms, etOf aT terms⟩

/-! ## T6: the run -/

/-- **T6.** The trig route's answer: no problem, or `routeExpr2`'s answer on `e_t`. -/
inductive TrigRouted (e : ExprK QI) where
  | noRoute
  | routed (p : TrigProblem) (hp : toTrig e = some p) (r : Routed2 p.et)

/-- **T6. The run.** -/
def routeTrig (pr : Producers) (pr2 : Producers2) (e : ExprK QI) : TrigRouted e :=
  match h : toTrig e with
  | none => .noRoute
  | some p => .routed p h (routeExpr2 pr pr2 p.et)

/-- **T6.** The verdict: `routeExpr2`'s on `e_t`. -/
def TrigRouted.verdict {e : ExprK QI} : TrigRouted e → Option Bool
  | .noRoute => none
  | .routed _ _ r => r.verdict

/-! ## T7: meaning -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **T7.** The point `t = −i(u − 1)/(u + 1)` of `u` (`i` read by `σ`). -/
def tOf (σ : QI →+* L) (u : L) : L := -(σ ι) * (u - 1) / (u + 1)

/-- **T7.** A Liouville identity for `f` in `L`: `f = Σ cᵢ·uᵢ′/uᵢ + v′` with constants `cᵢ`
(the certificate identity, as Amendment F3; the shape of `hasElementaryIntegral_of_liouville`). -/
def LiouvilleId (f : L) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (_ : ∀ i, (c i)′ = 0) (u : ι → L) (v : L),
    f = ∑ i, c i * Differential.logDeriv (u i) + v′

/-- **T7. What an answer means** in `S` at `X`, constants through `σ`, at the `L` level (decision 7
of ADR 0017; lead, 2026-11-11): `true` ⇒ the certificate identity for `e`'s value holds **in `L`**
(it holds in the `x`-free part `F`, and `F ⊆ L` as differential fields); `false` ⇒ no elementary
integral over `L`, any constants. -/
def TrigRouted.Holds {e : ExprK QI} (σ : QI →+* L) (S : ExpLog L) (X : L) (r : TrigRouted e) :
    Prop :=
  (r.verdict = some true → LiouvilleId (e.eval σ S X)) ∧
  (r.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))

/-! ## Statements -/

/-- **S1 (provenance).** `routeTrig`'s answer is `routeExpr2`'s on the computed `e_t`. -/
theorem routeTrig_eq (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) : (routeTrig pr pr2 e).verdict = (routeExpr2 pr pr2 p.et).verdict := by
  sorry

/-- **S2 (the transfer: the front end's meaning).** In any structure where `e` is defined
(`X′ = 1`, constants of `L` exactly `C`, `σ` landing in the constants): with `u = e^{iqx}` (the
value `S.E(σ(i·q)·X)`, defined), `t = tOf σ u`, we have `u ∉ {0, −1}`, `t′ = (q/2)(1 + t²) ≠ 0`,
`e_t` is defined at `t`, and `e = t′·e_t(t)`. -/
theorem toTrig_sound (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : ExprK QI)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p) :
    σ (ι * (p.q : QI)) * X ∈ S.A ∧
    let u := S.E (σ (ι * (p.q : QI)) * X)
    let t := tOf σ u
    u ≠ 0 ∧ u + 1 ≠ 0 ∧ t′ = ((p.q / 2 : ℚ) : L) * (1 + t ^ 2) ∧ t′ ≠ 0 ∧
    p.et.Defined S t ∧ e.eval σ S X = t′ * p.et.eval S t := by
  sorry

/-- **S3 (soundness).** Every answer of the trig route holds, under ADR 0008's hypotheses for
`e` over `ℚ(i)` (`L` generated by `x` and the values of `e`'s subterms). -/
theorem routeTrig_sound (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) : (routeTrig pr pr2 e).Holds σ S X := by
  sorry

/-- **S4 (`notElementary` transfers).** If `routeExpr2` answers `notElementary` on `e_t`, `e` has
no elementary integral over `L` (the `x`-free part `C(u, y)` is a model of `e_t` under the scaled
derivation; `L` is elementary over it, `x′ = 1`). The `false` half of S3. -/
theorem routeTrig_notElementary (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some false) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  sorry

/-- **S5 (`integral` transfers).** If `routeExpr2` answers `integral` on `e_t`, the certificate
identity for `e` holds in `L`: the routes' Liouville identity for `e_t` in the scaled `x`-free part
`F` (derivation `D/t′`), multiplied by `t′`, is one for `e` in `F` under `D`, hence in `L` (`F ⊆ L`
as differential fields). The `true` half of S3 (risk R1). -/
theorem routeTrig_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some true) :
    LiouvilleId (e.eval σ S X) := by
  sorry

/-- **S5′.** The corollary: an elementary integral over `L` with the same constants
(`hasElementaryIntegral_of_liouville`). -/
theorem routeTrig_hasElementaryIntegral [CharZero L] (pr : Producers) (pr2 : Producers2)
    (e : ExprK QI) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some true) :
    HasElementaryIntegral L (e.eval σ S X) := by
  sorry

/-- **S6 (no flip).** Two runs with possibly different producers never answer `true` and `false`
on the same `e`, when a structure satisfying S3's hypotheses exists. -/
theorem routeTrig_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) (e : ExprK QI)
    (hmod : ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (σ : QI →+* L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤ ∧
      e.Defined σ S X) :
    ¬ ((routeTrig pr pr2 e).verdict = some true ∧ (routeTrig pr' pr2' e).verdict = some false) := by
  sorry

end Risch.Trig
```

## Appendix B: the tests v2 (`~/scratch/adr22/Tests.lean`, verbatim)

```lean
/-! # ADR 0022 draft v2: tests (Appendix B; appended to the draft) -/

namespace Risch.Trig.Tests
open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route Risch.Trig

abbrev E := ExprK QI
def X : E := .x
def I : E := .cst ι
def q (r : ℚ) : E := .cst (r : QI)
def dv (a b : E) : E := .mul a (.inv b)
def sub (a b : E) : E := .add a (.neg b)
/-- `e^{irx}` as ADR 0018's corpus writes it. -/
def ex (r : ℚ) : E := if r = 1 then .exp (.mul I X) else .exp (.mul I (.mul (q r) X))
def exn (r : ℚ) : E := .exp (.neg (.mul I (.mul (q r) X)))
def sinE (r : ℚ) : E := dv (sub (ex r) (exn r)) (.mul (q 2) I)
def cosE (r : ℚ) : E := dv (.add (ex r) (exn r)) (q 2)
/-- `√a` and `a^c` as ADR 0008's sugar: `exp(c·log a)`. -/
def rpow (a : E) (c : ℚ) : E := .exp (.mul (q c) (.log a))
def sqrtE (a : E) : E := rpow a (1/2)

def tt : Lvl 0 := Lvl.x 0
def kind (o : Option TrigProblem) : String :=
  match o with | none => "none" | some p => s!"q={p.q} terms={p.terms.length}"

/-! ## Positive: the class -/

-- 4.1.0:398-style: `cos³x·√(sin x)`: q = 1, radicand sin x = 2t/(1+t²), one term with γ = 1/2
def eA : E := .mul (.zpow (cosE 1) 3) (sqrtE (sinE 1))
#guard (toTrig eA).map (·.q) == some 1
#guard (toTrig eA).map (·.aT) == some (2 * tt / (1 + tt ^ 2))
#guard (toTrig eA).map (·.terms.map (·.1)) == some [1/2]
-- the coefficient is cos³·(1/t′) = ((1−t²)/(1+t²))³ · 2/(1+t²)
#guard (toTrig eA).map (·.terms.map (·.2)) ==
  some [((1 - tt ^ 2) / (1 + tt ^ 2)) ^ 3 * (2 / (1 + tt ^ 2))]

-- `1/√(1 + sin²(2x))`-style with only `e^{−2ix}`'s inverse present: q is chosen up to sign
def eB : E := .inv (sqrtE (.add (q 1) (.zpow (sinE 2) 2)))
#guard (toTrig eB).isSome
#guard (toTrig eB).map (·.terms.map (·.1)) == some [-1/2]

-- `sin(2x)·cos(x)` (no radical): q = 1 divides 2
def eC : E := .mul (sinE 2) (cosE 1)
#guard (toTrig eC).map (·.q) == some 1
#guard (toTrig eC).map (·.terms.map (·.1)) == some [0]

-- `tan x · √(cos x)`: `cos x = (u + 1/u)/2` is one term (γ = 0), so its inverse is in the class
def eD : E := .mul (dv (sinE 1) (cosE 1)) (sqrtE (cosE 1))
#guard (toTrig eD).map (·.terms.map (·.1)) == some [1/2]
-- `1/√(cos x)` (an inverse of one term) is in the class
def eD' : E := .inv (sqrtE (cosE 1))
#guard (toTrig eD').isSome
-- `1/(1 + √(sin x))`: the inverse of a sum with two different `γ` is refused
#guard (toTrig (.inv (.add (q 1) (sqrtE (sinE 1))))).isNone

/-! ## Negative: leaving the class -/

-- `x` outside a trig node (also where reading `x` as `u` would be real: `(x + 1/x)·cos x`)
#guard (toTrig (.mul X (sinE 1))).isNone
#guard (toTrig (.mul (.add X (.inv X)) (cosE 1))).isNone
-- exponents with no common divisor among them (2 and 3)
#guard (toTrig (.mul (sinE 2) (cosE 3))).isNone
-- a real exponential
#guard (toTrig (.mul (sinE 1) (.exp X))).isNone
-- two radicands
#guard (toTrig (.mul (sqrtE (sinE 1)) (sqrtE (cosE 1)))).isNone
-- a non-real radicand in `t`: `√(e^{ix})` (u = (1+it)/(1−it) is not over ℚ)
#guard (toTrig (sqrtE (ex 1))).isNone
-- a non-real coefficient: `i·sin x`
#guard (toTrig (.mul I (sinE 1))).isNone
-- a zero radicand: `√0 · sin x` (its normal form is the empty sum, not one term)
#guard (toTrig (.mul (sqrtE (q 0)) (sinE 1))).isNone
-- no trig node at all
#guard (toTrig (sqrtE (q 2))).isNone
-- a `log` outside a radical node
#guard (toTrig (.mul (sinE 1) (.log (cosE 1)))).isNone

/-! ## Node recognition -/

-- `exp(i·x + 1)` is not a trig node (an offset); `exp((1 + i)·x)` is not (a real part)
#guard trigNode? (.exp (.add (.mul I X) (q 1))) == none
#guard trigNode? (.exp (.mul (.add (q 1) I) X)) == none
#guard trigNode? (ex 3) == some 3
#guard trigNode? (exn 2) == some (-2)
-- a radical node needs a rational, non-integer exponent
#guard (radNodeK? (rpow (sinE 1) 2)).isNone
#guard (radNodeK? (.exp (.mul (.cst (((1/2 : ℚ) : QI) + ι * ((1/2 : ℚ) : QI))) (.log (sinE 1))))).isNone
-- `exp(i·x·x)` is not a trig node (the exponent is not linear in `x`)
#guard trigNode? (.exp (.mul I (.mul X X))) == none
#guard trigNode? (.exp (.mul I (.add (.mul X X) X))) == none
#guard (radNodeK? (sqrtE (sinE 1))).map (·.1) == some (1/2)
-- `(√(sin x))⁻³ = sin^{−3/2}`: γ = −3/2
#guard (toTrig (.zpow (sqrtE (sinE 1)) (-3))).map (·.terms.map (·.1)) == some [-3/2]
-- `e_t` keeps one radical node for `cos³x·√(sin x)`
#guard (toTrig eA).map (fun p => (p.et.subterms.filter fun s => s matches .exp _).length) == some 1

/-! ## The Möbius change and the scaling -/

-- `u(t) = (1 + it)/(1 − it)`; `u(0) = 1`
#guard toT (LvlK.x 0) == mobU
-- `1/t′ · t′ = 1`: `invTp q · (q/2)(1 + t²) = 1`
#guard invTp 3 * (LvlK.const ((3/2 : ℚ) : QI) * (1 + LvlK.x 0 ^ 2)) == 1
-- realness: `sin x` in `t` is real, `u` is not
#guard (realQ (toT ((LvlK.x 0 - (LvlK.x 0)⁻¹) / (LvlK.const (2 * ι))))).isSome
#guard (realQ (toT (LvlK.x 0))).isNone
-- realness is on the reduced form: `(it)/(i)` is `t`
#guard realQ (LvlK.const ι * LvlK.x 0 / LvlK.const ι) == some tt

/-! ## The route -/

def none₂ : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
-- no problem: no route, no verdict
#guard (routeTrig none₃ none₂ (.mul X (sinE 1))).verdict == none
-- with no producers the routed `e_t` gives ADR 0008's own answer on it, or the report
#guard (toTrig eC).isSome

end Risch.Trig.Tests
```

## Appendix C: commands and outputs (draft v2)

Draft and tests compiled together (`cat Draft.lean Tests.lean > All.lean; lake env lean All.lean`): exit 0. The only warnings are the seven `sorry` statements (S1–S6, S5′), and every `#guard` passes.

`python3 scripts/mutate_common.py ~/scratch/adr22/mutants.json` on v2 (exit 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 trigNode?: offset allowed: 1 #guard failures, 0 other errors -> caught
M2 trigNode?: real part allowed: 1 #guard failures, 0 other errors -> caught
M3 radNodeK?: integer exponent allowed: 1 #guard failures, 0 other errors -> caught
M3b radNodeK?: complex exponent allowed: 1 #guard failures, 0 other errors -> caught
M4 chooseQ: no divisibility filter: 0 #guard failures, 0 other errors -> survives (equivalent: nf refuses a trig exponent that is not a multiple of q, so a q that does not divide every r gives none either way)
M5 chooseQ: largest |r|: 0 #guard failures, 0 other errors -> survives (equivalent: any two candidates divide each other, so all candidates have the same |q|; the mutant only flips q's sign, i.e. u = e^{-iqx} and t = tan(-qx/2), equally valid)
M6 nf: x allowed: 1 #guard failures, 0 other errors -> caught
M7 nf: no multiple-of-q check: 0 #guard failures, 0 other errors -> survives (equivalent: chooseQ only returns a q dividing every exponent, so the check in nf never fails)
M8 nf: second radicand allowed: 1 #guard failures, 0 other errors -> caught
M9 nf: log allowed: 1 #guard failures, 0 other errors -> caught
M10 nf: negative power keeps γ: 1 #guard failures, 0 other errors -> caught
M11 nf: inverse keeps γ: 1 #guard failures, 0 other errors -> caught
M12 realPoly: no realness check: 3 #guard failures, 0 other errors -> caught
M13 mobU: conjugate: 1 #guard failures, 0 other errors -> caught
M14 invTp: 1/q: 2 #guard failures, 0 other errors -> caught
M15 toTrig: radicand without the Möbius change: 7 #guard failures, 0 other errors -> caught
M16 toTrig: coefficients unscaled: 1 #guard failures, 0 other errors -> caught
M17 etOf: radical factor dropped: 1 #guard failures, 0 other errors -> caught
M18 linK: mul of two non-constants accepted: 1 #guard failures, 0 other errors -> caught
M19 cst 0 kept as a term: 1 #guard failures, 0 other errors -> caught
summary: 16 caught, 4 equivalent, 0 unexplained survivors []
```

`python3 scripts/check_failure_sites.py notes/decisions/0022-trig-descent.md --section "Failure-site table" --draft ~/scratch/adr22/Draft.lean` on v2:

```
ok   row `x` outside a trig node read as `u`: toTrig_sound, nf, x
ok   row a trig exponent that is not a multiple of `q`: toTrig_sound, chooseQ, nf
ok   row a second radicand, or a `log` outside a radical: toTrig_sound, nf
ok   row a non-real radicand or coefficient in `t`: toTrig_sound, realQ
ok   row `u = −1` or `t′ = 0` (the Möbius map's pole): toTrig_sound
ok   row `e_t` undefined where `e` is defined: toTrig_sound
ok   row `notElementary` true only on the `x`-free part: routeTrig_notElementary
ok   row `integral` true only on the `x`-free part: routeTrig_integral
ok   row a producer-chosen sub-problem (rule 9c): routeTrig_eq
ok   row two runs disagree: routeTrig_no_flip
failure-site check passed (10 rows, draft /home/claude/scratch/adr22/Draft.lean)
exit 0
```

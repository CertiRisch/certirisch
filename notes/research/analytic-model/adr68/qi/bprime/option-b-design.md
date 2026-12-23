# Design (for sign-off): option (b), removing `AdmQ` from QI-NV and QI-NE (2026-12-23)

Status: design only. No code. Names marked "to check" are not yet `#check`ed.

## 1. What (b) restores

Option (a) (signed 2026-12-22) added `hadm : AdmQ e = true` to `runQ_khyps_exist`, `runQ_notElementary_on` and
`runQ_real_nonvacuous`, because A3b's domain `Ac s` (anchored at 0, rational imaginary part there) holds the germs
only for admissible inputs. Losses today: the 6 S1 integral entries and 2 extras (cos(log(3x + 6)), sin(log x),
sin(x·log x)…), and since §13 arctan(x + 1) and e^{3x}·arctan(eˣ), which get the germ wording and "checked
numerically". (b) proves the §1 statements without `hadm`.

## 2. The obstacle, restated (ADR 0076 §7)

`KHypsκ` needs one `ExpDomain` `D` holding every exp argument's germ and every log's germ: an additive group on which
`exp` is injective, i.e. the ℤ-span of those germs contains no `2πin`, `n ≠ 0`. The natural proof reads the germs in
a realization of the run's regular tower (whose constants are `K`, so a constant in the span is in `ℚ(i)`, never
`2πin`). But the only realization available, `repOfK_sound`'s, takes `KHypsκ … D` as a hypothesis: circular.

## 3. The proposal: the run's own span, by induction along the tower

- **The domain** `D_k := ` the ℤ-span of the run's own germs (exp arguments and principal logs of `k`, at `s`): a
  finitely generated subgroup of `M s`. `ExpDomain` asks an additive subgroup of analytic germs with `exp` injective on
  it (to check: `ExpDomain`'s exact fields, `an`, `inj`).
- **Injectivity, by induction on the tower's levels** (the builder's visit order, `buildK`'s `TowerK`):
  - level `j` carries a realization `φⱼ : LvlK K j →+* M s` that is differential and agrees with the germs, and the
    span `Sⱼ` of the germs up to level `j` has `exp` injective;
  - **step, a new exp generator** `t = exp a`: suppose `n·a + g = 2πim` (germs) with `g ∈ Sⱼ`. Then `φⱼ(n·a + g̃)` is a
    constant germ for the tower element `g̃` that `g` reads; `φⱼ` is an injective differential field map, so `n·a + g̃`
    is a constant of `LvlK K j`, hence in `K` (constants of a regular tower: ADR 0006's Cor. 9.3.1 over `K`; to check
    whether the library has it for `K`, not only `ℚ`). So `2πim ∈ κ(K) ⊆ ℚ + ℚi`, and `m = 0`.
  - **step, a new log generator** `t = log u`: the same with `n·Log(u) + g`, using the log's derivative `u′/u`.
  - **the extension `φⱼ₊₁`:** `t ↦ exp(germ of a)` (or `Log u`) must be **transcendental over `φⱼ(LvlK K j)`** for
    `φⱼ₊₁` to be a field map on `LvlK K (j + 1) = Frac(LvlK K j [t])`. This is the germ-level Rosenlicht step: if
    `exp(a)` were algebraic over `φⱼ(Fⱼ)`, then (Rosenlicht / the structure theorem) `N·a ≡ const + Σ` of earlier
    arguments, which the builder's `spanQK` check excluded when it made `t` a new generator. The algebraic version is
    in the library (ADR 0006's tower descent, `Risch/Structure`); the germ version needs it for the differential
    field `φⱼ(Fⱼ)·ℂ ⊆ M s`, whose constants are ℂ, not `K`. **The work is here:** a structure theorem over a constant
    field extension (`K → ℂ`), or a transfer through `K`-linear disjointness.
    **Pointers found (2026-12-23, to read before the draft):** `Risch/Structure/Statements.lean`'s headline section
    has variables `C` algebraically closed, `[Algebra C L]` for a differential field `L` (realization-level
    statements over an algebraically closed constant field, e.g. ℂ: possibly the germ-level step exactly);
    `Risch/StructureK/` has the K-generic tower statements (`TowerK.rad_spec`, `stepFromK_relation_iff`,
    `TowerRelationK.not_isRegularTowerK`, ADR 0018's K1). **Read (2026-12-23):** the `C`-variables serve only
    `rischV_sound` (a `Realization T C L`, `Risch/Tower/Realization.lean`, which takes the ring map `ρ` as given:
    `deriv`, `const`, `constants`, `gen`), and S1–S3 are formal, constants `ℚ` (`Risch/StructureK/`: `K`). Nothing
    constructs a realization in germs, so the germ-level Rosenlicht step (existence of `φⱼ₊₁`) stays as estimated.
- **Then** `D := D_k` gives `KHypsκ` at every real defined point (the principal branches near `s`, as in option (a)),
  and QI-NV, QI-NE and `runQ_real_nonvacuous` follow by the existing proofs with `D_k` for `acDom s`. The
  "domain moves with the point" lemma (`khyps_eventually`) is unchanged (it is about any `D`).

## 4. Size, and a cheaper intermediate

- **(b) in full:** 1,200–1,800 lines (the estimate in §7 was "over 1,000"): the induction (300–400), the germ-level
  Rosenlicht step over `ℂ` (600–1,000, the risk), the plumbing into QI-NV/NE (200), tests and statement checks (200).
- **(b′), an intermediate worth considering first:** move A3b's anchor from 0 to a point chosen per input, and accept
  arguments whose imaginary part continues analytically from that anchor with a rational value there. This covers
  cos(log(3x + 6)) (anchor `−5/3`, where `log(3x + 6) = 0`) and arctan(x + 1) (anchor `−1`), but not sin(log x)
  (`log x` irrational at every rational point but 1, and sin(log x)·cos(log(x + 1)) has no common anchor). About
  300–500 lines (a parametric `Cset`/`acDom` and a syntactic anchor finder), and one signed-statement change
  (`AdmQ` replaced by `AdmQAt s₀`). It removes the val0 losses of §13 for linear arguments.

## 4b. (b′)'s reach, rechecked (the lead's anchors; sympy on each argument at the anchor)

Rule (with the lead's corrections, 2026-12-23): one rational anchor `c` per input; every trigonometric argument
rational at `c`, every arctan argument `0` at `c` (arctan of a nonzero rational is irrational, as with `val0`); logs
and denominators anywhere in the arguments defined along the whole segment `[c, s]`, so `c` lies on the same side of
every singularity as `s` (sin(log x): only `s > 0`, with `c = 1`). Of the 10 recorded losses (S1's 6 integral entries, S0's 2 extras,
§13's 2):

| Input | Anchor | Argument values at the anchor | (b′) |
|---|---|---|---|
| 4.7.5:209 cos(log(3x + 6)) | −5/3 | 0 | in |
| 4.7.7:69, 4.7.7:1668, 3.5:282, x:sinlog, x:xi (arguments log x) | 1 | 0 | in |
| 4.7.7:1767 (x⁵·log x) | 1 | 0 | in |
| 3.5:531 (x·log x) | 1 | 0 | in |
| arctan(x + 1) | −1 | 0 | in |
| e^{3x}·arctan(eˣ) | none | arctan(eᶜ) ≠ 0; a rational value needs eᶜ = tan q, not decidable by syntax | **out** |
| (4.7.6:159, refused `expConst`) | 1/3 | 2, 1 | in (moot: refused) |

In every covered case the segment from `c` to every point where the input is defined stays in the arguments' domain
(x > −2; x > 0; ℝ). **(b′) covers 9 of the 10; out: e^{3x}·arctan(eˣ)** (no common rational anchor with a syntactic
certificate), and in general inputs whose arguments need different anchors (sin(log x)·arctan(x + 1)).

## 5. Questions for the lead

1. (b) in full now, or (b′) first (recommended: smaller, removes the arctan(x + 1)-type losses, and leaves (b)'s
   risk, the germ-level structure theorem over ℂ, to its own stage)?
2. For (b): is a structure theorem over a constant-field extension acceptable as a new library result (it is also
   the natural Mathlib-upstream form), or should the proof go through linear disjointness over `K`?

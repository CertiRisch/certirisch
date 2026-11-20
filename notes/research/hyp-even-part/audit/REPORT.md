# Audit: `integral` answers whose certificate leaves part of the integrand unintegrated (all route families except Hyp/HypB/HypK)

- **Mode:** read-only. No repo file was changed.
- **Read at:** `origin/main` `e41e9424`, from `~/scratch/wt-hyp-even` (branch `hyp-even-part`, whose own commits are docs only). Probes are in `~/scratch/audit-even/`.
- **Date:** 2026-11-19.
- **Asked by:** the lead's answer (5) on ADR 0011 amendment A.

**Method.**
- I listed every `Holds` definition with an `integral`-kind case: `grep 'def …Holds'` over `Risch/`, plus every `inductive …Result`/`…Routed`/`…Out`.
- For each, I read the `integral` case. The question was whether it states `source = (certificate's antiderivative)′` with nothing left over, or leaves a term that is not differentiated.
- Each gap found was checked for reachability with a Lean probe (an input that reaches it, and a control that does not), and counted on the family's corpus.

## Findings

| family (entry point; router) | `integral` meaning | complete? |
|---|---|---|
| **G0X** (`runG0X`, ADR 0028; routed by `routeExpr4`, and `routeExpr5`'s `.base`) | `HasElementaryIntegral L e ∧ ∃ ρ, … ∧ e = (ρ v)′ + c₀·logDeriv(ρ t) + ρ(↑w)`, where `w ∈ ℚ(x)` is the rational remainder (`chain`'s identity `F = Dη v + c₀·Dη t/t + w`, `NLM/Defs.lean:324-329, 378-385`) | **no: `w` is left as an integrand** |
| **Super** (`rischSup`, ADR 0019; not routed) | `srcVal = R.ev (inp.a.getD 0 0) + (R.antideriv c)′` (`Super/Defs.lean:242-245`); `antideriv` sums the components `k ∈ ks inp` (`k ≥ 1`) | **no: the `y⁰` component `a[0] ∈ ℚ(x)` is left as an integrand** (the Hyp gap, for `yⁿ = T`) |
| Jac (ADR 0023), JacK (ADR 0027), Tor (ADR 0020); not routed | `integral` only through `.base r => r.Holds R` (`TorResult.base : HypKResult`; `JacResult.base : TorResult`; `KResult.jac : JacResult`) | inherits the Hyp family's gap. **The amendment fixes it automatically**: their `Holds` cite `HypKResult.Holds`, whose body the amendment replaces |
| G0 (ADR 0009), Sub (ADR 0010) | `srcVal = certVal C R.ρ ic`, v1's full certificate on the transformed tower | yes |
| G0K (ADR 0012) | `srcVal = (ρ v)′ + Σ ρ(c)·logDeriv(ρ u)` | yes |
| G0F (ADR 0031) | `CertHolds`: `srcVal = certVal C ρ ic` for an answered factor | yes |
| Sq (ADR 0016; routed by ADR 0017) | `srcVal = Σ compVal`; the rational component has its own `.rat v logs roots` certificate (`certVal` on `Tower.base`), `.zero` is `0` | yes. **This is the shape the amendment adopts** |
| GCInt (ADR 0032) | `gVal = (antider c)′` | yes |
| GCInt5 (ADR 0035) | `gVal = (antider c)′ + logPart c ts` (`logPart = Σ a·u′/u`) | yes |
| M2I (ADR 0018), Const (ADR 0026) | `e = G′` | yes |
| B1 `integrateWith` (ADR 0007; `IntOut.int`) | a `TowerIntegralCert` (no `Holds`; checked as `risch'`) | yes |
| v1 `RischResult`, ADR 0008's `ExprResult`, `RischResultK` (ADR 0039) | `HasElementaryIntegral L f` (existential; the certificate's identity is the separate lemma `checkTowerIntegral_sound_gen`) | the certificate is complete; the meaning names no antiderivative (as A5a found; not this audit's kind of gap) |
| G5 (`G5Result`) | torsion answers, no `integral` | n/a |

## The two gaps: reachable, and in which corpora

**G0X** (probes `Probe.lean`, `G0XCorpus.lean`, `G0X1295.lean`):
- **It occurs in G0X's own corpus.** Entry `R_exp_1295` (`Test/NLMChecks.lean`) answers `integral` with `c₀ = 0` and `w = 3/x`, both from `runG0X` and through `routeExpr4` (empty producers: `routeExpr4: g0x integral, w=0? false`). Its certificate never integrates `3/x`.
  - The entry is `(5x² + 3·u^{1/3} + (2x² + 3x)eˣ)/(x·u^{1/3})` with `u = x + eˣ`, whose `3/x` term is `y`-free.
- The other 9 corpus `integral` entries have `w = 0`; 6 entries are `notElementary`.
- **Constructed.** `R_exp_1226 = (eˣ+1)/√(x+eˣ)` gives `w = 0`, and `x + R_exp_1226` gives `w = x`. Both are `integral`, through `routeExpr4` too.
- The meaning's first conjunct, `HasElementaryIntegral L e`, keeps it true. But the certificate is not a complete antiderivative, so a pointwise (A7) reading of G0X would need `∫w`.

**Super** (probes `Probe.lean`, `SupCorpus.lean`):
- Not in the corpus. All 17 `integral` entries in `Test/SupPath.lean` and `Test/SupCorpus{1,2,3}.lean` have `a[0] = 0`.
- **Constructed.** Rubi 1.3.2:1691 `(3 + x)/(x² + 6x)^{1/3}`, with the corpus's certificate verbatim, answers `integral` with `a[0] = 0`. `x + ` it, with the **same certificate**, answers `integral` with `a[0] = x`.
  - The certificate reads only the components `k ≥ 1`, so `rischSup` accepts it.

## Recommendations (for the lead)

1. **Fix G0X and Super the same way as the Hyp family, in one amendment each or folded into ADR 0011 amendment A.**
   - The remainder (`w` for G0X, `a[0]` for Super) gets `baseInt` (`risch Tower.base`) as its certificate.
   - Each answer gets a complete certificate as a function of the answer (decision 1's form).
   - The meaning's leftover term is replaced by `certVal C ev (baseInt ·)`.
   - G0X's `ρ(↑w)` becomes `certVal C (ρ ∘ up) (baseInt w)`. The same S-E2 lemma applies: `ρ ∘ up` is a ring hom out of `ℚ(x)` with `x ↦ X`, `X′ = 1`.
   - **G0X is routed, and one corpus entry (1295) changes certificate** (gains `3·log x`). It is the only measured certificate change. Verdicts are unchanged, as for amendment A.
2. **Amendment A's touched list should also name Jac's J12 (ADR 0023), Tor's T7 (ADR 0020) and JacK's K11 (ADR 0027).** Their text is unchanged, but their meaning changes through `HypKResult.Holds`, as for the routed readings. They need the same `↔` (one line each from S-E3) and are listed for sign-off.
   - Draft v1 missed them: its grep covered `Risch/Hyp`, `Risch/HypK`, `Risch/Route` and `Risch/Trig`.
3. The existential meanings (v1, `ExprResult`, `RischResultK`) are A5a's subject, not this gap.

## Commands run

All from `~/scratch/wt-hyp-even` (`lake env lean`, using that worktree's build: `main` `e41e9424` plus a copied `.lake/build`). Every exit status was 0.
- `grep -rn 'def [A-Za-z0-9_.]*Holds' Risch`; `grep -rn '^inductive [A-Za-z0-9]*Result\|…Routed\|…Out' Risch`; reads of each `integral` case, as cited in the table.
- `Probe.lean`:
  ```
  "integral c0=0 w=0? true w=x? false"     -- runG0X R_exp_1226
  "integral c0=0 w=0? false w=x? true"     -- runG0X (x + R_exp_1226)
  "g0x integral, w=0? true"                -- routeExpr4, R_exp_1226
  "g0x integral, w=0? false"               -- routeExpr4, x + R_exp_1226
  "integral, a0=0? true a0=x? false"       -- rischSup, Rubi 1691
  "integral, a0=0? false a0=x? true"       -- rischSup, x + Rubi 1691, same certificate
  ```
- `G0XCorpus.lean` (generated from `Test/NLMChecks.lean`'s 16 corpus definitions): 9 × `integral w=0`, 1 × `integral WNONZERO` (`R_exp_1295`), 6 × `notElementary`.
- `G0X1295.lean`: `"c0=0 w=3/x? true"`, `"routeExpr4: g0x integral, w=0? false"`.
- `SupCorpus.lean`, generated from every `#guard srun … == "integral"` in `Test/SupPath.lean` and `Test/SupCorpus{1,2,3}.lean`: 17 × `integral a0=0`. This is all of them: `grep '"integral"'` finds 21 lines, and the other 4 are the files' own tag functions.
- **Negative controls:** the probes' `0` tests come out both ways. `R_exp_1295` and `x + R_exp_1226` give `w ≠ 0`, the other entries `w = 0`; `x + Rubi 1691` gives `a0 ≠ 0`, the rest `a0 = 0`.

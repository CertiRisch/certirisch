# Reserved ADR numbers

**Rule (lead, 2026-11-13):** before drafting an ADR, reserve its number here on `main`. Add a row in
a documentation-only merge (under the gate lock, CLAUDE.md rule 12), and take the next free number.
A number is free if it appears neither in `notes/decisions/` on `main` nor in this table. Why: two
sessions drafted at once, and ADR 0025 found 0024 taken by another session's unpushed draft
(2026-11-13).

When the ADR lands on `main`, its file becomes the record. The row may stay, with its status updated.

| number | topic | session / branch | reserved | status |
|---|---|---|---|---|
| 0001–0023 | (on `main`) | | | landed |
| 0024 | radicand normalization | the ADR 0022 session; branch `adr24-radnorm` (draft v1 `8b889fa`, pushed 2026-11-13) | 2026-11-13 (recorded from observation, by the ADR 0025 session) | signed off as draft v2 (lead, 2026-11-14); landed as `0024-radicand-normalization.md`; built: N1–N3 merged `4b6b391` (record `4cbb028`), N4 merged `be4c7c8` (record `a3031d4`), fullsuite entry merged `a52ffc1` (record `974fff0`) |
| 0025 | orders and places on general curves (roadmap G1+G2) | branch `adr25-orders-places` | 2026-11-13 | accepted (lead, 2026-11-13); landed as `0025-orders-places.md` |
| 0026 | transcendental constants for `integral` answers: interval layer (÷, exp, log, √, π) and constants as indeterminates with side conditions | branch `adr26-constants` (`~/scratch/wt-spike-interval-arithmetic`) | 2026-11-14 | drafting |
| 0027 | complete torsion test, genus 2–3 | the torsion-complete session; branch `adr27-torsion-complete` (reservation commit `9342798`, pushed 2026-11-14) | 2026-11-14 (recorded from observation, by the ADR 0028 session) | drafting |
| 0028 | integration over nonlinear monomials with classified specials; first instance `yⁿ = a·e^{qx} + b` (G0X, the genus-0 mixed class) | branch `adr28-nonlinear-monomial` (`~/scratch/wt-adr28`) | 2026-11-14 | signed off (lead, 2026-11-14) as draft v3; landed as `0028-nonlinear-monomials.md`; built (`d46507b`). **Amendment R** (routing G0X: `routeExpr4`, branch `adr28-routing`): signed off (lead, 2026-11-15) as draft v2; landed as `0028-amendment-R-routing.md` |
| 0029 | divisors and `Pic⁰` on general curves (roadmap G3+G4: Riemann–Roch spaces by certified bases, reduced representatives along a degree-1 place) | branch `adr29-divisors-pic` (`~/scratch/wt-adr29`) | 2026-11-14 | signed off as draft v2 (lead, 2026-11-14); landed as `0029-divisors-pic.md`; build G3a–G4b on branch `gc-g3` |
| 0030 | non-vacuity, generic ℚ checker: `modelCheck` (a regular ℚ-tower, radicals on top as a splitting field) and "checker accepts → the E2E hypotheses (`hmod`)"; discharges K7-hyp, N7 HypB/HypK, ADR 0024 W8d, ADR 0028 R3 | branch `adr30-model-check` (`~/scratch/wt-adr30`); from spike `spike/non-vacuity` | 2026-11-14 | signed off as draft v2 (lead, 2026-11-14); landed as `0030-model-check.md`; build M1–M4 on branch `adr30-model-check` |
| 0031 | genus-0 general curves (G0-F): a rational-parametrization certificate `checkParamF` (`F(X, W) = 0`, `deg X = n`) reducing nested-radical integrands to rational integration, with a source check that pins the branch | branch `adr31-g0f` (`~/scratch/wt-adr31`); from spike `spike/gc-integrate` (G0CHECK.md) | 2026-11-14 | signed off (lead, 2026-11-15) as draft v3; landed as `0031-g0f-genus0-general-curves.md`; build F1–F5 on branch `adr31-build` |
| 0032 | residue-free integration on general curves (roadmap GI1–GI4): the Hermite certificate on G1's integral basis (derivative matrix, remainder), residues by the nilpotency witness, the `L(D∞)` decision on ADR 0029's certified basis, residue-free Liouville on a general curve | the ADR 0029 session; branch `adr32-gc-integrate` (`~/scratch/wt-adr32`); from spike `spike/gc-integrate` | 2026-11-15 | signed off as draft v2 (lead, 2026-11-15); landed as `0032-gc-residue-free.md`; build GI1 on branch `gc-gi1` |
| 0033 | general number fields `ℚ[z]/(m)` as constant fields, N1–N3: `checkIrrZ` (multi-prime degree patterns plus Zassenhaus recombination under Mignotte's bound) and its soundness; the field type with checked inverses and embeddings into `ℂ`; general-curve places via `checkIrrZ` beside `checkIrrQ` (closing the `x⁴ + y⁴ = 1` gap) | branch `numfield-adr` (`~/scratch/wt-numfield-adr`); from spike `spike/numfield` | 2026-11-15 | drafting |

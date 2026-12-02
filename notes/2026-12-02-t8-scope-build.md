# T8 binder scan over B4/B5's modules: build note (2026-12-02)

Branch `t8-scope-b45`. The lead signed off (2026-12-02): the 41 imports, the 115 G and 8 σ rows, and the proof-only
change in `RatTail.lean` (`tail_arith`). The 25 X rows were signed off on one condition: "before the gate, list each
with the specific hypothesis stating its map's agreement (RelMapK, bcMap, ffHom_extK, …) in the build note; any
without one stops for me." Background and the full classification: `notes/2026-12-02-t8-pregate-proposal.md`.

## The 25 X rows and their agreement hypotheses

I read the binders of every row from the environment (scratch `~/scratch/adr58b5/scan/XDump.lean`, output
`xdump.out`): `forallTelescope` over each type, printing each binder that mentions a map. All 25 have such a
hypothesis, so **none stops**. Each hypothesis has the same form as the one in its part-A twin, which is already an
X row signed off with part A S3.

**(a) `RelMapK ι C C' ιF`**: `ιF` agrees with `ι` on x, y and the constants (`RB/DivBCK.lean`:
`ιF (xF C) = xF C' ∧ ιF (yF C) = yF C' ∧ ∀ c, ιF (algebraMap K _ c) = algebraMap K' _ (ι c)`).

| row | hypothesis |
|---|---|
| `divBCK_nsmul` | `hF : RelMapK ι C C' ιF` (section variable) |
| `principal_divBCK` | `hF : RelMapK ι C C' ιF` (section variable) |
| `lk_cover` | `hF : RelMapK ι (C.baseChange (NF (resField inp i))) (C.baseChange (NF P')) ιF` |
| `relMapK_unique` | `h : RelMapK ι C C' ιF`, `h' : RelMapK ι C C' ιF'` |
| `rk_hcomp` | `hF : RelMapK ι (C.baseChange K) (C.baseChange K') ιF` (section variable) |
| `rk_not_inl_inr` | `hF` (the same) |
| `rk_not_inr_inl` | `hF` (the same) |
| `rk_polyMap` | `hF` (the same) |
| `rk_trans` | `hF` (the same) |

**(b) `RelMapK`'s three components, stated separately** (`hx`, `hy`, `hc`):

| row | hypothesis | part-A twin |
|---|---|---|
| `bcMapK_unique` | `hx : ιF (xF C) = xF (curveMap ι C)`, `hy` (the same for y), `hc : ∀ c, ιF (algebraMap K _ c) = algebraMap K' _ (ι c)` | `bcMap_unique` |
| `divBCK_spec` | `hx`, `hy`, `hc` (into `C'`) | `divBC_spec` |
| `exists_place_overK` | `hx`, `hy`, `hc` (into `C'`) | `exists_place_over` |
| `ffHom_extK` | `hx : ψ₁ (xF C) = ψ₂ (xF C)`, `hy` (the same for y), `hc` (the same on the constants): agreement of two maps with each other (extensionality) | `ffHom_ext_Q` |

**(c) Agreement on `K(x)` through `ratBCK`**:
`hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) = algebraMap (RatFunc K') (FF D') (ratBCK _ r)`, with
`hy : ψ (yF C) = yF D'` where the row needs y.

| row | hypotheses | part-A twin |
|---|---|---|
| `dk_comp_bound` | `hψ`, `hy`, `hc : ∀ q, ψ (algebraMap K _ q) = algebraMap K' _ (algebraMap K K' q)` | `ds_comp_bound` |
| `dk_exists_over` | `hψ` | `ds_exists_over` (`hψ` only, the same) |
| `dk_ff_indep` | `hψ`, `hy` | `ds_ff_indep` |
| `dk_ff_span` | `hψ`, `hy` | `ds_ff_span` |
| `dk_hli` | `hψ`, `hy` | `ds_hli` |
| `dk_hsp` | `hψ`, `hy` | `ds_hsp` |
| `dk_psi_mk` | `hψ`, `hy` | `ds_psi_mk` |
| `dk_trace_int` | `hψ`, `hy` | `ds_trace_int` |
| `dk_trace_le` | `hψ`, `hy` | `ds_trace_le` |
| `exists_underK` | `hψ` (through `ratBCK ι`) | `exists_under` (`hψ` only, the same) |
| `un_comp_eqK` | `hψ` (through `ratBCK ι`) | `un_comp_eq` (`hψ` only, the same) |

**(d) Agreement on `K[X]`**, as a composition:

| row | hypothesis | part-A twin |
|---|---|---|
| `un_memK` | `hcomp : (algebraMap K'[X] (FF D)).comp (mapRingHom ι) = ψ.comp (algebraMap K[X] (FF C))` | `un_mem` (`hcomp`, the same form) |

Three rows state agreement on less than x and y: `dk_exists_over`, `exists_underK` and `un_comp_eqK` on `K(x)` only,
and `un_memK` on `K[X]` only. Each is exactly what its part-A twin states.

## Checks (branch `t8-scope-b45`, f2ca3de0)

- `lake build`: green (5,432 jobs).
- `lake env lean Test/Adr57K03Binders.lean`: `binder scan: 857 theorems with a map binder, 669 listed, all classified`.
- `python3 scripts/test_adr57k03_scans.py`: `passed (4 positive, 16 negative controls)`.

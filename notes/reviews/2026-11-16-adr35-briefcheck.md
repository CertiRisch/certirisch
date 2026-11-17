# Review note: ADR 0035 draft v3, brief check of GI5-S7 and GI5-S7b (2026-11-16)

The brief check of ADR 0035 draft v3 (`b8a83626`), run as a top-level session briefed by the lead,
covered GI5-S7 (option (a)), GI5-S7b and the FC1 control only. For a top-level review, REPORT.md is
the canonical copy (CLAUDE.md rule 10). It is copied below verbatim between the two `---`
separators. The provenance check and the resolutions (draft v4) follow the copy.

---

# Brief check: ADR 0035 draft v3, GI5-S7 (option (a)) and GI5-S7b

2026-11-16. **Commit checked: `b8a83626`** (`origin/adr35-gi5a`). Read-only (rule 10): no repo
files changed. Worktree `~/scratch/wt-review-adr35v3` (detached at `b8a83626`, removed at the end);
scratch `~/scratch/review-adr35v3/` (the ADR's Lean blocks in `src/`, the experiment
`src/Rev4.lean`, logs `run3.out`, `run3.time`).

Scope, as briefed: GI5-S7 restated by option (a) ((i), (ii′), (ii″), (iii)), the new GI5-S7b, the
author's flagged risk on (ii″)'s valuation step, and the FC1 control. Nothing else in v3 was
re-reviewed.

## Verdict

**GI5-S7 and GI5-S7b are true, free of the reparametrization problem, and enough for G5's
obligation.** Recommend signing them off with one change: **weaken (ii″) to an embedding form**
(M-1). The valuation step is provable, but only by one of two routes that cost 450–1,000 lines.
The embedding form costs 100–250 lines, reuses ADR 0032's proved machinery, and is what G5 needs.
FC1 is adequate; this review adds an adversarial twin (L-1).

## The six points

1. **(ii′) is order-based; true.**
   - It quantifies over `p` with `NN (p.φ R.x)` and `(p.φ (R.vx π)).order = 0` for every listed
     finite `π`.
   - These are orders, not literal embeddings.
   - Its hypothesis is the exact complement of (ii″)'s: when `x` has no pole, `π(x)` has none, so
     the order of `p.φ(π(x))` is `≥ 0`.
   - The sketch's argument is sound:
     - `supported` makes `p.φ(r.d(x))` a unit;
     - the basis elements are integral over `ℚ[x]`, so `NN`;
     - `p.w = ld(p.φ x)` is `NN`;
     - `res_p(h′) = 0` at any `DPlace`.
2. **(ii″) is stated at the valuation level; true.**
   - `∃ A ∈ s.idx, ∃ q, R.Through s A q ∧ ∃ k > 0, ∀ z, (p.φ z).order = k·(q.φ z).order`.
   - Only `q` is literal, and `q` is existential.
   - Why it is true. Take `z₀ ∈ FF C` of order 1 at the witness: G2's `IsPlaceValuation`, preserved
     by `lmap θ`. Then `k = (p.φ z₀).order` is a positive integer. The right `θ` is the one whose
     place of `L` is `p`'s, so the existential over `θ` inside `Through` is needed and present.
3. **(iii) is restricted to `Through`; true by (i).**
4. **The reparametrization test passes.** Let `p' = σ ∘ p` with `σ : F(t) ↦ F(t²)`, `w' = 2t·σ(w)`.
   - **(i), (iii), S7b (b):** `p'` is not `Through`, so these clauses claim nothing about it.
   - **(ii′):** at `p'` over an unlisted fibre, the residue doubles, `0 ↦ 0`. Over a listed fibre the
     hypothesis fails (order `2·m > 0`).
   - **(ii″):** `k` doubles.
   - The clauses also hold for every order-`k` substitution, not only `t ↦ t²`.
5. **S7b: true, with a correct proof sketch.**
   - `charLog = true` on this exit gives `checkPrin` with `(u) = m`, so `ord_q(uₜ) = mₜ(A)` at a
     literal `q` (normalized by `IsPlaceValuation`), and `ρ_A = Σ aₜ·mₜ(A)`.
   - With GI5-S1 and Hermite, `res_q(g) = Σ aₜ·ord_q(uₜ)`; then `DPlace.res_logDeriv` gives
     `res_q(g₁) = 0`.
   - Its residue identity is stated only at `Through` places; (c) is (ii′).
   - It names `prin_sound` and `DPlace.res_logDeriv`.
   - Its estimate (+100–200) is credible.
6. **G5's obligation: enough.**
   - Suppose `g` is elementary. Liouville with rational residues gives `W = Π uᵢ^{N aᵢ} ∈ L` with
     `W′/W = N(g − v′)`, so `ord_p W = N·res_p(g)` at every `DPlace` (`res_logDeriv`, `res_deriv`).
   - Then:
     - over unlisted fibres, `ord_p W = 0` by (ii′);
     - at literal `q`, `ord_q W = D(A)` by (i);
     - at any other `p` over a listed fibre or `∞`, `ord_p W = k·D(A)` by (ii″).
   - So `W`'s order is fixed by `D` at every `DPlace`. No residue at a non-literal place is needed:
     that is F-1, and it is avoided.
   - What remains is G5's, as the ADR says:
     - a `DPlace` exists for every place of `L`;
     - descent from `Ck` to `ℚ`;
     - the link to `wdivFun` and `PlaceIs`.
   - The same reasoning gives S7b's purpose: `D` is the divisor of `Π uₜ^{N aₜ}`, so G5's question
     would be answered "torsion". `remainder r` correctly cites none.

## Findings, by severity

### M-1 (medium). (ii″)'s proof is 450–1,000 lines by either route; weaken it to the embedding form ADR 0032 already builds

- **The author's valuation route** proves "a valuation of `L` trivial on `Ck` is `k·v_P`" and then
  counts places. Mathlib does not have this in one lemma. It would need:
  - `order ∘ p.φ` as a valuation;
  - its valuation subring contains the integral closure `O_L` of `Ck[x]` (Dedekind: `L/Ck(x)` is
    finite separable);
  - the DVR `O_{L,P}` is maximal among proper valuation subrings (`ValuationSubring` overrings of a
    rank-one ring);
  - matching each `P` over the fibre to a witnessed `q`, using `Ideal.sum_ramification_inertia` and
    G2's `IsPlaceValuation` transported to `L`;
  - the same again over `∞` (`atInf`).
  - Estimate: 600–1,000 lines.
- **An embedding route** proves (ii″) as stated, with ADR 0032's tools.
  - Reparametrize `p` so that `p.φ(x) = α + tᵐ`. This needs an `m`-th root of a unit power series and
    an order-1 substitution automorphism of `Ck⸨t⸩`. `PowerSeries.subst` and `PowerSeries/Binomial`
    exist; extending them to Laurent series is work.
  - Then `p` lies over `τfin α (m·E)`. ADR 0032's `embOver_fibre` gives `n` distinct embeddings over
    it, each `lsub ∘ lpow ∘ q.φ` for a literal `q`.
  - `card_algHom_le_finrank` (Mathlib, `LinearAlgebra/FreeModule/Finite/Matrix.lean:92`) shows `p` is
    one of them. `order_lsub` gives `k`.
  - Estimate: 450–700 lines.
- **Recommended: weaken (ii″) to the embedding form (ii″e):**
  - **Statement:** for every listed finite fibre `fw` and every root `α ∈ rootsπ Ck fw`, and for
    `∞`, there exist `K > 0` and an injective `σ : Fin n → (L →+* Ck⸨s⸩)`, each `σ i` over
    `τfin α K` (resp. `τinf K`), each `σ i = lsub lᵢ (K/eᵢ) ∘ qᵢ.φ` with `qᵢ` through a listed
    witness.
  - **Where it already exists:** this is the construction inside `GReal.embOver_badfin` and
    `embOver_inf` (`Risch/GCInt/GIS4.lean:114, 179`) without their `NN w` conjunct. So it is a
    refactor, about 100–250 lines.
  - **Why it is enough for G5:**
    - the `n` embeddings over `τ` are all of them (`card_algHom_le_finrank`), and each place over
      `α` appears among them `e` times;
    - `ord_{σ i}(W) = (K/eᵢ)·D(A)` follows from (i);
    - G5's closing step is ADR 0032's `mem_range_of_embeddings` pattern.
  - **Why it costs GI5a nothing:** no GI5a proof uses (ii″); it exists for G5.
- **Also:** (ii″) and (ii″e) are facts about the checked support, not about the exit. Consider
  stating them once, as a lemma under `checkCurveG`, so that GI5-S7 and S7b (and G5) cite the same
  lemma. S7b has no (ii″) clause today. That is harmless, since the fact is exit-independent, but
  an S3/G5 reader would look for it there.
- If the lead prefers to keep (ii″) as stated, add the 450–1,000 lines to GI5-S7's estimate, which
  is now 200–400, and name the risk under T5 rather than T1.

### L-1 (low). FC1 is right; add an adversarial twin (rule 9b)

- **What FC1 shows.** `checkFibre` refuses the Picard fibre `x` with `p0w` dropped: `Σ e·f = 1 ≠ 3`.
  That is a perturbation, not a forgery: the count alone catches it.
- **What it does not show.** That (ii″) fails without the hypothesis. It cannot: `checkCurveG`
  refuses first. That limit is acceptable, and the ADR's row says so in prose.
- **This review's forgery FC1b** (`src/Rev4.lean`, guarded, `run3.out`) keeps the count right.
  - It claims `p01` with `e = 3`, through the imprimitive expansion `x = t³`,
    `y = (1 + t¹²)^{1/3}` (which satisfies `f` identically), and drops `p0w`. Then
    `Σ e·f = 3·1 = n`.
  - It is refused: `checkPlace … = false`, and `checkFibre … = false`.
  - The refusing conjunct was not isolated. It is presumably the uniformizer witness `unif`:
    every element has order divisible by 3 under `x = t³`.
- **Add FC1b to `Ctl35.lean`.** It is the forgery (ii″)'s proof actually depends on: a witness
  whose expansion is not in a uniformizer would break both fibre completeness and `k ∈ ℤ`.

## Re-measurement (this check only)

| check | result |
|---|---|
| the ADR's three `lean` blocks vs `~/scratch/adr35/{Draft,Tests,Ctl35}.lean` | identical |
| `assemble.sh Ctl35.lean` vs `~/scratch/adr35/All.lean` | identical |
| draft + tests + controls + `Rev4.lean` under `lake env lean` (from `~/scratch/wt-adr35`, at `b8a83626`), nice 19 | exit 0; 13 `sorry` warnings, no errors; 133 + 2 `#guard`s pass; FC1b prints `(false, false)`; 1:42 wall; max RSS 4,416,852 kB = 4,313 MB |
| mutation harness, `pcert.py`, failure-site check | not re-run (outside this brief) |

Two earlier runs (`run1`, `run2`) failed on my own syntax in `Rev4.lean` (a `fun` inside a
structure update); they are not results.
---

## Provenance check (2026-11-16)

- **The reviewer was a top-level session,** `10b3ac0b-8ae5-414e-b341-5d639f58e756` (project
  `-home-claude-risch`; the session of the first two reviews, continued). It is not a sub-agent:
  all 836 transcript records have `isSidechain` absent or `false`.
- **Checked by script** (`~/scratch/adr35/prov35v3.py`: `prov35v2.py` with the paths changed to
  `review-adr35v3`, and extended to replay `cat > REPORT.md <<'EOF'` writes):
  - **Two tool calls write `~/scratch/review-adr35v3/REPORT.md`,** both `Bash` heredocs: at
    2026-11-17T00:21:09.187Z (UTC), a 1,757-character placeholder saying the check was not
    performed, and at 2026-11-17T03:32:09.549Z the report, which overwrites it.
  - Replaying the writes in order gives the file exactly (`replayed == file: True`).
  - The session's final message (2026-11-17T03:32:40.734Z, 9,874 characters) contains the file
    (whitespace-normalized: `True`).
- **The copy above is the file:** the text between the first two `---` separators is identical to
  REPORT.md (sha256 `65bc756e2cd1376c…`; checked by script when this note was written).
- **No repo changes by the reviewer:** the report says so; its worktree `~/scratch/wt-review-adr35v3`
  is no longer in `git worktree list`.

## Resolutions (draft v4, 2026-11-16; the lead's brief)

The lead's brief for v4 is quoted in the ADR (§"The lead's brief for v4"). It signs ADR 0035 off if
the only statement change is (ii″) → (ii″e). That is so (below), and the ADR records the sign-off.

| finding | resolution |
|---|---|
| **M-1** | (ii″) replaced by the embedding form (ii″e), stated once. New GI5-D4 definitions `GReal.EmbThrough s τ` (`n` injective embeddings over `τ`, each `lsub l k ∘ q.φ` with `q` `Through` a listed `A`) and `GReal.ListedEmb s` (`EmbThrough` over `τ_fin α K` for every root `α` of every listed finite fibre, and over `τ_inf K`, each for some `K > 0`). New lemma **GI5-S7c** `GReal.listedEmb` under `checkCurveG inp c = true`. GI5-S7's (ii″) is now `R.ListedEmb s`; GI5-S7b gains the same clause (the review's "also" point); both cite GI5-S7c. Proof sketch: ADR 0032's `embOver_badfin`/`embOver_inf` without `NN w`, plus each `exists_witnessedPlace` place shown `Through` its index. Estimate +100–250 lines; total 2,550–4,550. The valuation route is not taken. The failure-site row "a cited divisor that is not `g`'s residue divisor" cites `GReal.listedEmb` |
| **L-1** | FC1b (`Rev4.lean`) is a permanent control in `Ctl35.lean`, with three guards: `PW_p01e3`'s shape, `!checkPlace`, `!checkFibre`. It is listed in the statement-level control row for (ii″e) and in checklist 12 |

**Statements changed in v4:** GI5-S7 (clause (ii″) → (ii″e)), GI5-S7b (clause (ii″e) added), new
GI5-S7c (the lemma stating (ii″e) once). **Definitions changed:** GI5-D4 (`EmbThrough`, `ListedEmb`,
new: the form of (ii″e)). The run and every other statement and definition are unchanged; no test
expectation changed.

**Checklist re-run (v4):** 14 `sorry`s in the draft (statements only; v4 adds GI5-S7c); 136 guards pass (57 tests, 79 controls; 107 s, max RSS 4,321 MB); `pcert.py` self-test passed, exit 0; failure-site check 20 rows, exit 0; the shared mutation harness on the v4 spec (63 mutants): 62 caught, 1 argued equivalent (K2), 0 required by a statement, 0 unexplained survivors, exit 0 (ADR §8; log `~/scratch/adr35/mutate6.log`).

**Sign-off.** The only statement change in v4 is (ii″) → (ii″e) (above), so by the lead's brief ADR 0035 is recorded as signed off by the lead, as draft v4 (2026-11-16).

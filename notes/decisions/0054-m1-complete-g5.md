# ADR 0054: milestone 1, `CompleteOn` on G5's scope with rational residues, end to end in Lean

- **Status: signed off by the lead, 2026-11-22, as v3** (v2 with the re-review's changes, below).
  Nothing is built. The Lean text compiles (Appendix A). M1-S1 is proved; the other build statements
  are `sorry` until their stages. v1 (`365b23c1`) reached `main` through the reservation merge before
  its review; this version replaces it in place.
- **Genus bound lifted** (ADR 0038 amendment H, draft, 2026-11-23): G5-D1's `inScope5` no longer
  bounds the genus by 4, so M1-D1's `superM1`, and with it `S₁⁰`, `S₁` and `S1b`, admit every genus
  `≥ 1`. M1-D1's text below ("genus `1 … 4`") is the signed-off text of 2026-11-22. No statement
  changed, and no proof used the bound; 17 proof sites changed for the conjunction's shape alone
  (amendment H, §The proofs).
- **TD-S spike done; the lead's decisions recorded** (§Decisions after the TD-S spike): milestone 1
  uses `S1b`; route (a) after K0, by the unramified extension `ℚ_q`.
- **Amendment A** (lead, 2026-11-22): M1-S4b out of M1⁰; M1-S14 for M1⁰ restated as `s = ⟨[], fibreInfOf C⟩`
  (the first narrowing, `s.fins = []`, was false: stop trigger 7, item 3); `fibreInfOf`'s precision
  raised by `n²·E` (M1-S6 unchanged); the residue clauses and `integrateM10` work on the reduced
  input `red inp` (item 4: M1-S13⁰ as signed off was false). Its targeted review found it true
  (item 5); Appendix A's general M1-S14 is marked superseded and false as stated (item 5, M-1).
- **M1⁰ built (branch `m1-s10`):** `completeOn_M10 : CompleteOn S10 integrateM10` (M1-S20⁰) is
  proved, the first algebraic class proved complete. Its statement check `Test/Adr54Statements.lean`
  (with `scripts/test_adr54_statements.py`, the `ci.yml` and `fullsuite.sh` lines, and lemma-map row
  `RISCH-0054-1`) is signed off by the lead (item 5). About 7,400 lines in `Risch/AlgC/M1/` (27
  modules) and about 550 more in the GC/GCInt/G5 refactor, against the calibrated 9,530–24,600.
- **Amendment B** (lead, 2026-11-22): M1-S5 is completed by `fibreOf_π` (the fibre is over the
  given `π`; `checkFibre` checks a fibre against its own `fw.π`, so M1-S5 alone held for a fibre over
  another polynomial), with the corollary `fibreOf_places` (all places over `π`, with their `e` and
  `f`); M1c's estimate from the places spike, 1,870–4,040.
- **M1c built (branch `m1c`; trust base signed off by the lead 2026-11-22; through the gate):** M1-S5
  `checkFibre_fibreOf`, amendment B's `fibreOf_π` and M1-S5c `fibreOf_places` are proved (axioms
  `propext`, `Classical.choice`, `Quot.sound`). 1,945 lines in 10 modules of `Risch/AlgC/M1/`,
  against the calibrated 1,870–4,040 (§M1c build record).
- **Amendment C** (signed off by the lead 2026-11-23; reviewed, `notes/reviews/2026-11-23-adr54C.md`): M1-S9, M1-S19, M1-S22 gain `num.length ≤ n` (two
  counterexamples, `Test/Adr54Cex.lean`); M1-S19 gains nondegeneracy conjuncts; M1-S18 gains a
  hypothesis that the place sees `FF C` (false over a constant field with transcendentals).
- **Amendment D** (signed off by the lead 2026-11-23, after its targeted review): M1-S11 with
  `Mults.zeroOn s` and the precision hypothesis `precP` (independent of `D` at infinity);
  `fibreOfN` with M1-S5ᴺ; the transfer lemma `wdivFun_fibreOfN`; `Mults.smul`.
- **Next:** M1e's stages in order (M1-S13 built on branch `m1e`), then M1f, M1g. M1⁰ is merged (`1f025581`, record `3db26468`); F2 is
  built (ADR 0056).
- **Reviews:** `notes/reviews/2026-11-22-adr54.md` (v1),
  `notes/reviews/2026-11-22-adr54-rereview.md` (v2) and `notes/reviews/2026-11-22-adr54A.md`
  (amendment A and the built M1⁰ run), each with REPORT.md verbatim, the resolutions and the
  provenance check.
- **Depends on:**
  - ADR 0052, signed off (`548dbef1`): `CompleteOn`, R1–R2, decision 5. F1 is merged (`06cfa606`,
    record `dee04a2`).
  - ADR 0029: divisors, `checkSupp`, `checkL`, `checkPrin`. **Unchanged here** (review H-1 (a)).
  - ADR 0032 (GI): `checkHerm`, `checkLinG`, amendment B's `checkEis`.
  - ADR 0031/G5: `inScope5`, `superF`, `goodRed5`, `nonWeier5`, `rischG5_total_enum`.
  - ADR 0027: `trager_core`.

## The lead's direction (2026-11-22), verbatim

> Signed off: Test/Adr52Statements.lean, scripts/test_adr52_statements.py, and their ci.yml and
> fullsuite.sh lines (f2965b17). Run gate_merge.sh f1-factor. Then, by the agreed order, draft
> milestone 1's ADR: CompleteOn on G5's scope with rational residues (a scope stated on the input
> alone, R1; a computable run, R2), end to end in Lean with no producer argument. For each piece the
> run needs on that scope (irreducibility of yⁿ = T via Capelli, integral bases, places, Hermite
> reduction, log parts, the torsion decision), say what exists in Lean, what replaces today's Python
> producer, its interface (decision 5) and its completeness statement. Read the sources each piece
> needs first. Calibrated estimate and stop triggers; full checklist; stop for my review brief.

## The lead's direction on the review (2026-11-22), verbatim

> ADR 0054 review: copy ~/scratch/review-adr54/REPORT.md into
> notes/reviews/ with the provenance check. Note: the reviewer reports
> the file was reformatted on disk by another process after its writes;
> if it doesn't match the replay of the reviewer's writes, use the
> replayed version as canonical and record the discrepancy. v2: H-1
> option (a): leave the signed-off checkers unchanged; new entry points
> (checkPrinP, checkLP, checkSuppP) taking B = powB with soundness via
> the span equality, and a computed mcPow checked by (c0)/(c1); restate
> M1-S5, M1-S11, M1-S14 against them; the vacuous-unit forgery as a
> permanent control. H-2 ordRed_sound (with checkSupp/checkMults/degree-0
> hypotheses), M1-S10 restated likewise, the two bridge lemmas as
> signatures, the ordRed := some 1 mutant. M-1 the closed-form local
> basis at infinity with its M1-S4-kind lemma, decided now. M-2 split
> g = Σ gᵢ yⁱ, g₀ by the rational integrator, P5/P6 on i ≥ 1; the
> dx/(x+1) example as an end-to-end test. M-3 a timeboxed TD-S
> feasibility spike (routes (a)–(c), exact Lean dependencies) before
> M1a; the fallback is a fixed-rule base point computed from the input;
> and the first milestone is S₁⁰ (superM1, den ≠ 0, R(Z) a monomial: all
> residues zero), needing no F2 and no TD-S, with both answers
> exhibited. L-1 curveService computable, with its guards; L-2 the
> base-point-free prime lemma via Nat.exists_prime_gt_modEq_one; L-3
> record --strict-listings; L-4 the estimate with the omitted items,
> the Stichtenoth root-of-unity note, a kernel proof for zeroInp_den,
> the P2 row. Re-run the checklist; push; stop for a short re-review.

## The lead's sign-off (2026-11-22), verbatim

> ADR 0054 re-review: copy ~/scratch/review-adr54v2/REPORT.md verbatim
> into notes/reviews/ with the provenance check (as before, the
> "reformatting" is likely the reviewer's own second write: confirm by
> replay). Signed off, with: M-1 add M1-S24s lin_sol_derivP (the run's
> concrete antiderivative, antiderOf (gcertOf inp) cs plus g₀'s
> rational integral, differentiates to R.gVal, through checkHerm,
> checkLP, checkLinG, lin = .sol cs), plus a failure-site row ("the
> run's antiderivative is wrong though the system is solvable"); add to
> the checklist that every answer branch has a lemma about the run's
> actual output. L-1 the C_bad (y³ = x⁴ + x³) guard as a permanent
> forgery; drop M12's required listing. L-2 under S1b the prime search
> adds pInt/pUnit/leftInvP for basePt, with exists_good_prime5 then
> replacing M1-S23. L-3 step 4's wording (r dx regular, not r); both
> totals (fallback 25,290–67,100; route (a) 29,290–76,100). Note the
> reviewer's automorphism proof route for M1-S22. Record the sign-off,
> merge the ADR docs-only (it's already on main as v1: update in
> place), then run the TD-S feasibility spike (routes (a)–(c), 1.5
> days, exact Lean dependencies) before any library work; report and
> stop.

## Amendment A (lead, 2026-11-22): M1-S14 narrowed for M1⁰, M1-S4b deferred

The lead's decision, verbatim:

> Decisions: (1) M1-S14 amended to require s.fins = [] for M1⁰
> (signed off); show the run's call sites use only ⟨[], fibreInfOf C⟩,
> so the narrowed statement covers everything M1⁰ does; record the
> general statement as moving to M1e/f where finite fibres appear.
> (2) M1-S4b moves out of M1⁰ to the first stage that consumes it; if
> none in milestone 1 does, drop it then with the reason; correct ADR
> 0054's text now (M1-S16/S17 don't need it). Record both as an
> amendment note in ADR 0054. Then continue: M1-S14, M1-S24/S24s,
> M1-S13⁰, integrateM10 with M1-S20⁰, and the tests and statement check;
> stop for trust-base sign-off before the gate.

1. **M1-S14 for M1⁰** (signed off) adds the hypothesis `hs0 : s.fins = []`:
   ```lean
   theorem checkLP_lcOf (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp)
       (hs : checkSuppP C s = true) (hs0 : s.fins = []) (mD : Mults) (hm : checkMults s mD = true) :
       checkLP C s mD (lcOf C s mD) = true
   ```
   - **Why it covers M1⁰.** In Appendix A, `lcOf`/`checkLP` are called only by M1-D24 (`gcertOf`,
     `lc = lcOf` with `s = ⟨[], fibreInfOf⟩` on `S₁⁰`) and M1-S24s (`checkLP inp.C (gcertOf inp).s`).
     M1-S11's use is in stage M1e. The build adds a lemma `gcertOf_s : (gcertOf inp).s = ⟨[],
     fibreInfOf inp.C⟩` (by `rfl`), so the narrowed statement applies at every M1⁰ call site.
   - **Why it is cheap.** With no finite fibre, `L(D)` is the set of `Σ pᵢ(x) yⁱ` (M1-S4) whose order
     at the one place at infinity is at least `−D(∞)`. The orders `ord∞(xʲyⁱ) = −(n j + d i)` are
     distinct mod `n` (`gcd(n, d) = 1`), so the power basis is already reduced and the certificate has
     a closed form (no Popov/Hess reduction).
   - **The general statement** (any `s`, finite fibres included; false as stated, item 5 M-1) moves to M1e/M1f, where finite fibres
     first appear. It needs a reduced-basis producer with completeness, the 2,000–5,000 item of
     §Stages.
2. **M1-S4b (`biInf_max`) leaves M1⁰.** M1-S16 and M1-S17 are proved without it: the signed-off
   soundness chain reads only (c0)–(c1)'s facts at infinity (`BasisFacts`), and maximality only
   through the span equality at the finite places (M1-S4). So §Definitions' "soundness … through the
   span equality (M1-S4) and local maximality (M1-S4b)" is corrected to "through the span equality
   (M1-S4) and (c0)–(c1)". M1-S4b moves to the first milestone-1 stage that consumes it; if none
   does, it is dropped then, with the reason. Its integrality half is proved in scratch
   (`biInf_integral`).

3. **M1-S14 restated (stop trigger 7; lead, 2026-11-22).** The lead's decision, verbatim:

   > Signed off: M1-S14 for M1⁰ requires s = ⟨[], fibreInfOf C⟩ (option
   > 1), carried by gcertOf_s; and the fibreInfOf precision increase by
   > n²·E (M1-S6 unchanged). Record both in ADR 0054's amendment A with
   > the counterexample and why the earlier s.fins = [] wording was false.
   > Add the counterexample as a permanent negative control (the
   > precision-3 witness on y² = x³ + 1, mD = ⟨[], [0]⟩: no certificate
   > passes checkLP). Then continue: M1-S14, M1-S24/S24s, M1-S13⁰,
   > integrateM10 with M1-S20⁰, the tests and statement check; stop for
   > trust-base sign-off before the gate.

   - **Why item 1's wording was false.** `checkSuppP C s` accepts any witness at infinity that
     passes `checkFibre`, whatever its precision `N` (the length of its expansion `ys`).
     `checkLP`'s test at infinity (`memInf`) reads the expansion of each basis element up to its
     order bound and needs `lo + e ≤ N`, where `lo = e·S − m`, `m = D(∞)`, and `S` is the
     certificate's denominator exponent. A witness with small `N` passes `checkSuppP`, and then no
     certificate passes `checkLP`.
   - **The counterexample.** `C : y² = x³ + 1`, `s = ⟨[], w₃⟩` with `w₃` the witness `fibreInfOf`
     produced before the change below (precision `N = n·Σaᵢ + r + 2 = 3`), `mD = ⟨[], [0]⟩`:
     - `checkSuppP C s = true` (M1-S6 holds for `w₃`) and `checkMults s mD = true`;
     - every certificate `lc` with `checkLP C s mD lc = true` has some `d_j ≥ 0`: by M1-S17
       (`LP_basis`) its basis spans `L(0)`, which contains 1;
     - `infCoords` gives `S ≥ K_j + d_j ≥ E·(n − 1) = 2` (`K_j ≥ E·(n − 1)` always, `E = infExp
       = 2`), so `lo = e·S − m ≥ 4` and `memInf` needs `6 ≤ 3`.
     So no certificate passes, and `checkLP_lcOf` with `hs0 : s.fins = []` is false at this `s`.
     It is a permanent negative control in `Test/Adr54.lean`.
   - **Why precision suffices now.** `lo ≤ n·E·(n − 1)` for the closed-form certificate,
     independently of `D(∞)`, so `fibreInfOf`'s precision becomes `N = n·Σaᵢ + r + 2 + n²·E`
     (`InfData.E = C.infExp`). M1-S6's statement is unchanged and still proved.
   - **M1-S14 for M1⁰ (signed off)** takes the run's own support:
     ```lean
     theorem checkLP_lcOf (C : Curve) [Fact (Irreducible C.toPolyK)]
         (hs : checkSuppP C ⟨[], fibreInfOf C⟩ = true) (mD : Mults)
         (hm : checkMults ⟨[], fibreInfOf C⟩ mD = true) :
         checkLP C ⟨[], fibreInfOf C⟩ mD (lcOf C ⟨[], fibreInfOf C⟩ mD) = true
     ```
     `gcertOf_s : (gcertOf inp).s = ⟨[], fibreInfOf inp.C⟩` (by `rfl`) carries it to M1-D24 and
     M1-S24s, the only M1⁰ call sites (item 1). The general statement is false as stated (the same
     counterexample; item 5 M-1): M1e/M1f restate it with a precision hypothesis.

4. **The residue clauses on the reduced input (stop trigger 7; lead, 2026-11-22).** The lead's
   decision, verbatim:

   > Signed off: option 1. Define red inp (num reduced by yreduce; same
   > gVal in every realization); resZero and resRational computed on
   > red inp; integrateM10 runs on red inp; M1-S13⁰'s statement unchanged;
   > M1-D15 and M1-D20⁰ updated; M1-S24/S24s reused at red inp via
   > S10 (red inp) ↔ S10 inp (prove that equivalence). Apply the same fix
   > to M1-S13 (resRational, M1e) now. Record as an ADR 0054 amendment
   > with the counterexample (y² = x³ + 1, num = [−(x³+1), 0, 1], den = x;
   > and the nonzero variant num = [−(x³+1), x, 1]) added to
   > Test/Adr54.lean. Continue with M1-S13⁰, M1-S24s, integrateM10 with
   > M1-S20⁰, the tests and statement check. Before the gate, amendment A
   > (all its changes: M1-S14 restated, the precision increase, the
   > reduction step, the changed definitions) gets a short targeted
   > review; stop for that and for trust-base sign-off.

   - **Why M1-S13⁰ as signed off was false.** `upper` (M1-D19) and `g₀ = num₀/den` split the
     numerator as given. When `num` has length `> n`, `yreduce` sends the `yⁿ` terms into the `y⁰`
     coordinate of `upper`, so the residues of `g₀` and of `upper inp` can cancel.
   - **The counterexample.** `C : y² = x³ + 1`, `num = [−(x³+1), 0, 1]`, `den = x`. In every
     realization `gVal = (−(x³+1) + y²)/x = 0`, so `ResidueFree inp` holds (and `S10 inp`). But
     `g₀ = −x² − 1/x` has residue `−1` at `0`, so `resPolyQ inp` is a nonzero multiple of `Z + 1`,
     not a monomial, and `resZero inp = false`. The nonzero variant `num = [−(x³+1), x, 1]` has
     `gVal = y` (residue-free) with the same failure. `integrateM10` (steps 2–3) would refuse both
     in-scope inputs, so M1-S20⁰ failed too; M1-S13 (`resRational`) has the same flaw (irrational
     parts can cancel to a rational sum).
   - **The fix.** `red inp := { inp with num := yreduce inp.C.n inp.C.low inp.num }` (length `n`, the
     same `gVal` in every realization, since `yⁿ = T`). Then
     ```lean
     def resRational (inp : AlgInput) : Bool :=
       (factorQ (resPolyQ (red inp))).all (fun fe => fe.1.natDegree == 1) &&
       (factorQ (resPoly (upper (red inp)))).all fun fe => fe.1.natDegree == 1
     def resZero (inp : AlgInput) : Bool :=
       isMonoZ (resPolyQ (red inp)) && isMonoZ (resPoly (upper (red inp)))
     ```
     (M1-D15), and `integrateM10` (M1-D20⁰, likewise `integrateM1`) computes everything on `red inp`.
     On `red inp`, `upper` has exactly the `y^{1..n−1}` coordinates and `g₀` is the reduced `y⁰`
     coordinate. M1-S13⁰'s and M1-S13's statements are unchanged. M1-S24/S24s (about `gcertOf`) are
     used at `red inp` through a proved `S10 (red inp) ↔ S10 inp`.
   - Both counterexamples are permanent tests in `Test/Adr54.lean`.

5. **The targeted review of amendment A and the built M1⁰ run (lead, 2026-11-22).** The review
   (`notes/reviews/2026-11-22-adr54A.md`, of `m1-s10` at `a7434709`) found amendment A's changes
   true and the built run an implementation of the runs section, with one medium and three low
   findings. The lead's decisions, verbatim:

   > Congratulations: completeOn_M10 is the first algebraic class proved
   > complete. The trust-base items (Test/Adr54Statements.lean,
   > scripts/test_adr54_statements.py, the ci.yml and fullsuite.sh lines,
   > lemma-map row RISCH-0054-1) are signed off, conditional on the
   > targeted review of amendment A, which is starting now (it also covers
   > the newly pinned integrateM10 body). Wait for its report before
   > gate_merge.sh m1-s10.

   > ADR 0054 amendment A review: copy ~/scratch/review-adr54A/REPORT.md
   > into notes/reviews/ with the provenance check (replay the reviewer's
   > writes, as before). Trust-base items confirmed signed off. In this
   > merge's docs: M-1 mark Appendix A's general M1-S14 superseded by item
   > 3 and false as stated (citing checkLP_prec); record that M1e/M1f must
   > restate it with a precision hypothesis on every listed place (or on
   > the run's own producers' supports), with a failure-site row. L-1 the
   > runs section on red inp (step 5) and ratAnti (step 3); add def red to
   > Appendix A; fix infN's docstring at the next code change. L-2 record
   > the measurements (genus 2: >300 s, hermOf ~115 s, computed twice) as
   > a known cost; before M1e, compute hermOf once per run and profile it,
   > then add a second-curve guard once under the limit. L-3 noted. Then
   > gate_merge.sh m1-s10.

   - **M-1. The general M1-S14 is false as stated.** Appendix A's `checkLP_lcOf` for every `s`
     with `checkSuppP C s` is superseded by item 3 (marked in Appendix A). It is false: `s = ⟨[],
     w₃⟩` passes `checkSuppP` and no certificate passes `checkLP` (`fib3_no_cert`, from
     `checkLP_prec` in `Risch/AlgC/M1/LP.lean`: with no finite fibre and `D(∞) = m ≥ 0`, any passing
     certificate forces `e·E·(n−1) − m + e ≤ |ys|`). **M1e/M1f must restate it** with a precision
     hypothesis on every listed place (what `checkLP_prec` measures, at the finite places too), or
     on the supports of the run's own producers only, as item 3 does at infinity. Failure-site row:
     §7, "a listed place's expansion too short for `checkLP`".
   - **L-1. The runs section on `red inp`.** Steps 3 and 5 now say `ratAnti (red inp)` and
     `antiderOf (gcertOf (red inp)) cs` (on `inpA` the unreduced pieces carry residues `∓1` over
     `x = 0`, which cancel only in their sum); Appendix A has item 4's `def red`. `infN`'s docstring
     (`P3.lean`, still `N = n·Σ aᵢ + r + 2`; the code adds `n·n·E`) is fixed at the next code change.
   - **L-2. A known cost: the run is slow beyond genus 1.** The run is `#guard`ed only on `y² = x³ + 1`.
     The review measured, interpreted, with a 300 s limit:
     - on `y² = x⁵ + 1` (genus 2), `y′`: the full run did not finish in 300 s; `hermOf` alone took
       about 115 s, and it is computed twice (by `resZero` through `resPoly`, and by `gcertOf`, on
       the same `upper (red inp)` data); `resPolyQ`, `checkSuppP` on the run's support and
       `fibreInfOf` took about 3 s each;
     - on `y⁷ = x² + x + 1`, `y′`: the full run did not finish in 300 s.

     So no test of the run beyond `n = 2`, `deg T = 3` fits `run_tests.py`'s 300 s default limit.
     **Before M1e:** compute `hermOf` once per run, profile it, and add a second-curve `integrateM10`
     guard once it is under the limit. Not a correctness issue.

     **Done (branch `hermof-once`, lead 2026-11-22: "the hermOf fix … through the gate").** Profiling
     found two causes, neither the double `hermOf`:
     - `Risch.Linear.solve` builds each eliminated matrix as a closure over the previous one (work
       exponential in the columns; the reason P10a.1 added `solveArr`). `hermOf`, `lcOf`'s left
       inverse and `linOf` now call `solveF` (`solveArr` behind `solve`'s interface, `solveF_eq`).
       `hermOf` on genus 2: 106 s → 6–17 ms;
     - `fibreInfOf` recomputed its root series `infS` for each of the `N` expansion coefficients
       (`N = 140` on `y⁷ = x² + x + 1`, 1.5 s each): 213 s → 1.5 s, with `infS` computed once.

     The run now takes about 0.1–0.15 s on `y² = x⁵ + 1` (`integral` and `notElementary`) and 15 s
     on `y⁷ = x² + x + 1` (`integral`); both are `#guard`ed in `Test/Adr54.lean` (19 s for the
     file). **`hermOf` once per run was not done:** at 7–14 ms the second call costs about 10 ms,
     and sharing it would change the signed-off `integrateM10` body (or need a `@[csimp]` copy of
     the run). `infN`'s docstring now states the `n²·E` term (L-1). No statement or pinned body
     changed.
   - **L-3.** Three of `test_adr54_statements.py`'s perturbations (item 1's false M1-S14,
     `prinP_sound` on `biInf`, the unreduced M1-D15) fail by a deterministic heartbeat timeout, not
     a type mismatch. Noted; no change.

## Amendment B (lead, 2026-11-22): the fibre producer pins its `π`; M1c's estimate

The lead's decision, verbatim:

> Then an ADR 0054 amendment (signed off):
> M1-S5 gains fibreOf_π (fibreOf F C π).π = π as an rfl lemma pinned in
> the statement check; a permanent negative control (a checked fibre
> over a different π); the spike's corollary that all places over π are
> listed with the right e and f; the same conjunct noted for the
> general-curve statement. Update M1c's estimate from the spike
> (1,870–4,040). Then continue milestone 1 with M1c (places), stopping
> for trust-base sign-off before each gate.

- **The finding** (the places spike, `~/scratch/spike-places/REPORT.md`, 2026-11-22; confirmed in
  `Risch/GC/Places/Defs.lean`). `checkFibre C B fw` checks each place of `fw` against the fibre's own
  polynomial `fw.π`, never against an argument. So M1-S5,
  `checkFibre C (powB C.n) (fibreOf F C π) = true`, also holds for a producer that returns a correct
  fibre over some other polynomial. It is a completeness statement too weak in a stage not yet built,
  not a soundness gap: no `integral` or `notElementary` answer depends on it, and the entry points'
  soundness (M1-S16, M1-S17) holds for whatever support passed the checks. A wrong fibre would make
  the run refuse or miss places. The fibre at infinity is already pinned (`checkSuppP` requires
  `s.inf.π == pX`).
- **The fix (signed off).**
  1. **`fibreOf_π`** (`(fibreOf F C π).π = π`), proved by `rfl` from the built body and pinned in
     the statement check (as `gcertOf_s` carries amendment A item 3).
  2. **A permanent negative control** in `Test/Adr54.lean`: a fibre over a different `π` that passes
     `checkFibre`, and is therefore excluded only by `fibreOf_π`.
  3. **The corollary `fibreOf_places`** (M1-S5c): every prime of `OC C` over `π` is one of the listed
     places, each with its expansion and valuation, ramification index `e` and inertia degree
     `deg μ / deg π`. It follows from `fibreOf_π`, M1-S5 and `fibre_complete_of_basis`
     (`Risch/GC/Places/Fibre.lean`) with the basis facts of M1-S4c.
  4. **The general-curve statement** (milestone 1 beyond `yⁿ = T`, or ADR 0052's later stages) gets
     the same conjunct `(fibreOfGen C B π).π = π` when it is drafted.
- **M1c's estimate** becomes 1,870–4,040 calibrated (the spike: raw 2,200–4,750; anchored on P3,
  841 lines for the closed form at infinity against 430–1,000), replacing 700–1,700 (§Stages; the
  totals are updated).

## Amendment C (signed off by the lead, 2026-11-23): `hlen` on S9, S19, S22; S19's nondegeneracy; S18's hypothesis

**The lead's sign-off (2026-11-23), verbatim:**

> Amendment C signed off, all three items: (1) hlen on S9; (2) S19's
> nondegeneracy conjuncts checkSuppP, checkMults, degW = 0 (accept the
> residue theorem's cost); (3) S18's hypothesis ∃ a ≠ 0,
> (p.φ (embR R a)).order ≠ 0. Machine-check S18's counterexample if
> cheap. Merge the amendment docs-only under the lock; a short targeted
> review of it follows before any stage builds on S9, S18, S19 or S22.
> Meanwhile scope M1-S11 (prinOf for general supports: the general L(D)
> computation, with the precision hypothesis amendment A's review
> required for the general M1-S14); report the plan; stop.

**S18's counterexample is not machine-checked:** it is not cheap. It needs `embR` (M1-D21, a
`sorry` body in Appendix A, built at M1e) and a realization over a constant field with a
transcendental (`exists_algReal` gives only `ℚ̄`), plus the injectivity of evaluation at a generic
point. It will become a permanent test when `embR` is built (stage M1e, before S18). The
counterexample tests `Test/Adr54Cex.lean` are on branch `m1e` and merge with that stage's code.

**Next:** a short targeted review of this amendment, before any stage builds on S9, S18, S19 or
S22.


**The lead's decisions (2026-11-22), verbatim:**

> Decisions: S22 and S19 gain (hlen : inp.num.length ≤ inp.C.n) (red
> inp satisfies it by length_red); S22 proved by your short route. S19
> gains the conjunct 1 ≤ (resDivOf F inp).1, pinned in the statement
> check. Machine-check the counterexample (y² = x³ + 1, num = [0, 0, 1],
> den = (x+1)²: residue 6 at the ramified place over −1) and keep it as
> a permanent test. Before building further: sweep every remaining
> signed-off milestone-1 statement for the two flaws found so far
> (stated on the unreduced input where the run uses red inp; a
> producer's output vacuously satisfiable, needing a nondegeneracy
> conjunct), and fold everything found into one ADR 0054 amendment for
> my sign-off. Meanwhile continue on M1e stages these findings don't
> touch.

### The two flaws

- **Flaw 1: the unreduced input.** The run works on `red inp` (amendment A item 4), but some
  statements are on `inp` with no bound on `num.length`. Then `g − g₀` contains the `yⁿ`-terms, which
  are rational functions, and the unreduced `g₀ = num₀/den` differs from the reduced one.
- **Flaw 2: a degenerate producer output.** A statement about a producer's output holds vacuously
  for a degenerate output (as amendment B found for `fibreOf`).

### The sweep: every signed-off milestone-1 statement not yet built (Appendix A)

| statement | flaw 1 | flaw 2 | finding |
|---|---|---|---|
| M1-S4b `biInf_max` | — (no input) | — | clean |
| M1-S9 `trager_super` | **false** | — | counterexample 2 below. It was argued unaffected in the first report (Liouville needs no reduction); that was wrong, because the unreduced `g₀`'s residues need not be rational |
| M1-S11 `prinOf_spec` | — (no input) | — (both directions pin `prinOf`: a wrong `some` fails the first conjunct, a missing one the second) | ~~clean~~ **false, corrected by amendment D**: its zero divisor `⟨[], []⟩` fails `checkMults` on every checked support (amendment C's review, H-1), and it has no precision hypothesis (M-1) |
| M1-S10s `ordRed_sound` | — | — (`1 ≤ N` already a conjunct) | clean |
| M1-S10 `ordRed_complete` | — | — (with S10s) | clean |
| M1-S12 `torsion_iff_red` | — | — (no producer) | clean |
| M1-S18 `dplace_over` | — (no `gVal`) | — (`DOver` constrains every order; `1 ≤ k` a conjunct) | **false, a third flaw** (an over-general constant field): counterexample 3 below; item 4 |
| M1-S19 `resDiv_spec` | **false** if `resDivOf` follows the run's `red inp` (counterexample 1: the reduced upper part is `0`, the unreduced one has residue `6`) | **vacuous**: `resDivOf F inp = (0, s, mD)` with `wdivFun = 0` satisfies it (`0·res = k·0`); and no statement says the output passes `checkSuppP`, `checkMults` or `degW = 0`, which M1-S11, M1-S10s and M1-S10 need as hypotheses (an unstated signature, checklist item 4) | items 2–3 below |
| M1-S22 `res_upper_branch` | **false** (counterexample 1, machine-checked) | — | item 1 below |
| M1-S23 `exists_goodRed5` | — | — | clean |
| M1-S20 `completeOn_M1` | — (the headline: `CompleteOn S1`, the run handles `red`) | — | clean |
| built statements on `inp` (M1-S8, S13⁰, S13, S14, S15, S21, S24, S24s) | proved, so true | — | M1-S21 holds on `inp` because `g₀` is always elementary; M1-S13⁰ and M1-S13 go through `red` inside their proofs |

### Counterexamples (`Test/Adr54Cex.lean`, permanent)

1. **M1-S22 and M1-S19.** `y² = x³ + 1`, `num = [0, 0, 1]`, `den = (x + 1)²`: `g₀ = 0` and
   `g − g₀ = y²/(x + 1)² = (x² − x + 1)/(x + 1)`. At the place through `(−1, 0)` (totally ramified,
   `y` of positive order) the residue is `e·3`. `res_upper_branch_unreduced_false` proves, in a
   realization over `ℚ̄`, a place with `(p.φ R.y).order ≠ 0` and `p.res (R.gVal − g0Val R) ≠ 0`
   (it proves `= 3e` with `e ≥ 1`; `e = 2` here, so the residue is `6`, but `exists_dplace` does not
   expose `e`, so the value `6` is not machine-checked). 3.3 s, 4.4 GB.
2. **M1-S9.** Same curve, `num = [1, 0, (1 − 2x)/7]`, `den = x² − 2`. Since
   `1 + (1 − 2x)(x³ + 1)/7 ≡ 0 mod (x² − 2)`, `g` is a polynomial: residue-free, in `S₁⁰ ⊆ S₁`.
   The unreduced `g₀ = 1/(x² − 2)` has residues `±1/(2√2)`. So `g − g₀` is elementary
   (`g` and `g₀` are) with irrational residues, and no `u` has integer orders `m·res`. Guarded
   (`#guard`): the congruence, `resZero CE2`, and a nonlinear irreducible factor of `resPolyQ CE2`
   (the unreduced `g₀`'s residue polynomial). **Machine-checked** (amendment C's review, L-2): the
   reviewer's `trager_super_unreduced_false` is in `Test/Adr54Cex.lean`, with axioms
   `[propext, Classical.choice, Quot.sound]`. In a realization over `ℚ̄` it proves `CE2 ∈ S₁`, that
   `g − g₀` is elementary (through M1-S21), and that no `(m, u)` meets M1-S9's conclusion, because
   the residue at a place over `x = √2` is `−e/(2√2)`.

3. **M1-S18 (a third flaw, found by the sweep: the constant field is too general).** The statement
   quantifies over every algebraically closed `Ck` of characteristic `0`, including ones with elements
   transcendental over `ℚ` (`ℂ`, `AlgebraicClosure (RatFunc ℚ)`). Take a place `p` of a realization
   through a point `(α, β)` with `α` transcendental over `ℚ` (`exists_dplace`). Evaluation at
   `(α, β)` embeds `FF C = ℚ(x)[y]/(f)` into `Ck` (`f` is irreducible over `ℚ(x)`, and `x ↦ α` is
   injective on `ℚ(x)`). So every nonzero `a ∈ FF C` has `a(α, β) ≠ 0` and order `0` at `p`. Then
   `DOver R p P k` (`1 ≤ k`) forces `val_P` trivial on `FF C`, which no `Place C` is: a height-one
   prime or an infinite place has a uniformizer of order `1`. Argued, not machine-checked. The run
   is unaffected: such places carry no residue (the integrand's poles lie over algebraic points).

### The amendment (statement changes; definitions unchanged)

1. **M1-S22** gains `(hlen : inp.num.length ≤ inp.C.n)` (after `hd`). Proof route (the lead's
   decision): at a finite branch place `y(0) = 0`, so the remainder's value there is `c₀(α)`, which
   vanishes because `c₀/D` is a derivative (`up_decomp`); at `∞`, `res_inf_y` for `k ≥ 1` and the
   derivative for `k = 0`. No automorphism needed.
2. **M1-S19** gains `(hlen : inp.num.length ≤ inp.C.n)` (after `hS`) and, for nondegeneracy, the
   conjuncts on `resDivOf F inp = (m, s, mD)`:
   `1 ≤ m` (the lead's decision) **and, from the sweep (for sign-off)**, `checkSuppP inp.C s = true`,
   `checkMults s mD = true` and `degW s mD = 0` (the hypotheses M1-S11, M1-S10s and M1-S10 take; `degW = 0`
   is the residue theorem on the curve).
3. **M1-S9** gains `(hlen : inp.num.length ≤ inp.C.n)` (after `hS`).
4. **M1-S18** gains the hypothesis that `p` sees `FF C`:
   `(hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (embR R a)).order ≠ 0)`. Then the restriction of `p`'s order
   to `FF C` is a nontrivial discrete valuation, trivial on `ℚ`, so it is a `Place C`. **Discharging
   `hp`** (corrected by L-3, amendment C's review): `hp` holds at every place over an algebraic point.
   - At a place through `(α, β)` with `α` algebraic over `ℚ`, the minimal polynomial of `α`, as an
     element of `FF C`, has positive order.
   - At a place over `∞`, `x` has negative order.

   The places over transcendental points carry no residue, because the integrand's poles lie over
   algebraic points. They are covered by M1-S9's conclusion, which is stated at every `DPlace`, not
   through M1-S18. (Alternative: keep the statement and add the disjunct
   `∀ a ≠ 0, (p.φ (embR R a)).order = 0` to the conclusion; I recommend the hypothesis.)

The new texts:

```lean
theorem res_upper_branch {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hy : (p.φ R.y).order ≠ 0) : p.res (R.gVal - g0Val R) = 0

theorem trager_super {inp : AlgInput} (hS : S1 inp) (hlen : inp.num.length ≤ inp.C.n)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res (R.gVal - g0Val R)

theorem dplace_over {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (embR R a)).order ≠ 0) :
    ∃ (P : Place inp.C) (k : ℕ), DOver R p P k

theorem resDiv_spec (F : FactorDeliverable) {inp : AlgInput} (hS : S1 inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] :
    1 ≤ (resDivOf F inp).1 ∧ checkSuppP inp.C (resDivOf F inp).2.1 = true ∧
    checkMults (resDivOf F inp).2.1 (resDivOf F inp).2.2 = true ∧
    Risch.G5.degW (resDivOf F inp).2.1 (resDivOf F inp).2.2 = 0 ∧
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : Place inp.C)
      (k : ℕ), DOver R p P k →
      ((resDivOf F inp).1 : Ck) * p.res (R.gVal - g0Val R) =
        (k : Ck) * (wdivFun inp.C (resDivOf F inp).2.1 (resDivOf F inp).2.2 P : Ck)
```

These texts compile in Appendix A's draft (`~/scratch/adr54/amendC/AppADraftNs.lean`: amendment B's
namespaced draft with the three statements replaced; `lake env lean` reports no error). `resDiv_spec`
is restructured, with the realization binders under the `∀`, so that the conjuncts that do not depend on a
realization come first.

**Effect on the run.** None: the run calls all three on `red inp`, which satisfies `hlen`
(`length_red`). The failure-site table's rows for `res_upper_branch`, `trager_super` and
`resDiv_spec` stand; a row is added: "a degenerate residue divisor (`m = 0`, or a support failing
`checkSuppP`) | the run refuses | `resDiv_spec`". Completeness only, as for amendment B: no
`integral` or `notElementary` answer depends on these statements' flaws.

**Estimate.** M1e's figure is unchanged except the residue theorem behind `degW = 0` (if signed
off): about 300–800 raw lines in the bridges row (the residue theorem on `FF C` through the `DPlace`s).

### Amendment C's review: the lows, decided (lead, 2026-11-23)

**Verbatim:**

> Approved: fibreInfOfN with M1-S6 generalized. Amendment C's review
> lows, decided: L-1 when embR is built (before S18), add embR_x and
> embR_y, proved and pinned; L-2 move ProbeS9's theorems into
> Test/Adr54Cex.lean, counterexample 2 now machine-checked; L-3 S18's hp
> justification (general discharge at places over algebraic points;
> transcendental places covered by M1-S9), res_upper_branch's docstring
> at the build. Copy amendment C's review into notes/reviews/ with the
> provenance check. Amendment D's targeted review is starting; wait for
> its report.

**Done:**
- **L-2:** moved. Counterexample 2 is machine-checked.
- **L-3:** `hp`'s justification corrected (above).

**At the build:**
- **L-1:** `embR_x : embR R (x) = R.x` and `embR_y : embR R (y) = R.y`, proved and pinned in the
  statement check when `embR` is built, before M1-S18.
- **L-3:** `res_upper_branch`'s docstring.

The review note: `notes/reviews/2026-11-23-adr54C.md`.

## Amendment D (signed off by the lead, 2026-11-23, after its targeted review): M1-S11's zero divisor and precision; `fibreOfN`

**The lead's decision (2026-11-23), verbatim:**

> Amendment D for M1-S11, signed off in substance: (1) the zero divisor
> as Mults.zeroOn s (the review's H-1, ~/scratch/review-adr54C/REPORT.md:
> ⟨[], []⟩ fails checkMults on every checked support, so M1-S11 was
> false for every prinOf), with checkPrinP_nil_false as a permanent
> control; (2) the computable precision hypothesis precP C s mD, the run
> raising precision with fibreOfN (M1-S5 generalized, with fibreOfN_π),
> superseding my "prinOf re-witnesses" wording; fib3_no_pcert as a
> permanent control; a failure-site row. Correct amendment C's sweep
> row for S11. Estimate accepted (2,220–5,230), no split. Draft the
> amendment text; stop for its short targeted review, then build.

**The lead's follow-up (2026-11-23), verbatim** (the reviewer's preliminary notes,
`~/scratch/review-adr54D/REPORT.md`, folded in below):

> Before drafting amendment D, read the reviewer's preliminary notes on
> your PLAN.md (~/scratch/review-adr54D/REPORT.md) and fold them in:
> N-1 precP's finite clause must be N ≥ max(d_w + e_w·A_π + oD_w + 1,
> oD_w + e_w·A_π + e_w) (finBand's ok test is stronger when d_w < 0;
> example: e = 1, d_w = −3, A_π = 3 needs N ≥ 4, not 1), with an honest
> and a negative guard via a checkPrinP_prec lemma; the clause at
> infinity needs ordInf's k < N with infCoords' S. N-2 the first
> conjunct uses Mults.zeroOn s. N-3 adopt checkPrinP_nil_false,
> prinOf_spec_false and fib3_no_pcert (~/scratch/review-adr54C/
> ProbeS11.lean) as permanent controls. N-4 the run calls prinOf on N·D,
> so precP is needed at (s, N•mD), and the support's precision is
> chosen after ordRed returns N. Commit amendment D's Lean text (the
> restated M1-S11, precP, fibreOfN, fibreOfN_π, prinOf's plan) on m1e,
> push, and stop: I'll re-start the targeted review then.

**The lead's sign-off after the targeted review (2026-11-23), verbatim** (the review:
`notes/reviews/2026-11-23-adr54D.md`):

> ADR 0054 amendment D review: copy ~/scratch/review-adr54D/REPORT.md
> into notes/reviews/ with the provenance check (the preliminary notes
> are REPORT.prelim.md beside it). Signed off, with: M-1 precPInf as
> e·E·(n−1) < |ys| (independent of D; fibreInfOf meets it); drop
> fibreInfOfN, M1-S6ᴺ, fibreInfOf_eq, fibreInfOfN_prec and the run's N∞
> from M1-S11's path, deferred to M1-S14's general restatement; replace
> the D(∞) = 100 guard with ProbeD's (B) and (D). M-2 state the transfer
> lemma (wdivFun_fibreOfN, per the reviewer's sketch with hfib) and
> define Mults.smul with wdivFun_smul. M-3 replace the N-1 guard with
> ProbeD's (B) and (C) (checkPrinP and precPFin, below and at the
> bound). L-1 add the failure-site row to §7's table (citing prinOf_spec,
> checkPrinP_prec, fibreOfN_prec, the transfer lemma) and re-run
> check_failure_sites.py. L-2 (a) exact degree bounds at infinity; (b)
> L(0) = ℚ via powB_span and the order at ∞; (c) u′ solved over ℚ with
> the exact degree bound applied to −D. L-3 rename the precision N′; fix
> the guard-table row and precPInf's docstring; name checkPrinP_prec's
> semantic lemma and the transfer lemma in the estimate. Then merge the
> docs (amendments C and D, both review notes) to main docs-only under
> the lock, and build M1e's stages in the ADR's order, stopping for
> trust-base sign-off before the gate.

The text below is the amendment as signed off, with these changes made.

### Findings

1. **H-1 (amendment C's review).** M1-S11's first conjunct uses `⟨[], []⟩` as the zero divisor.
   `checkPrinP` requires `checkMults s mE`, which fails for `⟨[], []⟩` on every support passing
   `checkSuppP`, because every such support has a place at infinity. So the first conjunct forces
   `prinOf = none`, and the second fails at `mD = Mults.zeroOn s`, since `D = 0` is principal. The
   reviewer machine-checked this: `checkPrinP_nil_false` and `prinOf_spec_false`, in
   `~/scratch/review-adr54C/ProbeS11.lean`, with axioms `[propext, Classical.choice, Quot.sound]`.
2. **M-1 (the review) and the S11 scoping (`~/scratch/m1e-s11/PLAN.md` §1).** `ordFin`/`ordInf`
   read an order only below the place's precision `|ys|`, and `checkSuppP` reads no precision.
   Two cases:
   - the review's `fib3_no_pcert`: on the precision-3 witness at infinity no certificate passes for
     `D = 0`;
   - the scoping's case: on the run's own `fibreOf` (precision 2) over `x − 2` on `y² = x³ + 1`,
     `D = 3P₊ − 3P₋` is principal (`(2, 3)` has order 6), but a certificate needs order `≥ 6` at
     `P₊`.
3. **At infinity the precision needed does not depend on `D`** (review M-1, below). So
   `fibreInfOf`, whose precision already includes `n²·E` (amendment A item 3), meets it. The
   draft's `fibreInfOfN`, M1-S6ᴺ, `fibreInfOf_eq` and `fibreInfOfN_prec` are dropped from M1-S11's
   path, deferred to M1-S14's general restatement (where `infBand`'s `lo = e·S − m` does grow as
   `D(∞)` becomes more negative).

### The precision bound (why `precP` reads what it reads)

- **At a listed finite place `w`** (index `e`, multiplicity `d`, its fibre's clearing exponent
  `A = max(0, max_{w'} ⌈−d_{w'}/e_{w'}⌉)`):
  - `prinOf`'s `u = a·δ`, with `δ = Π π^A`, has order `d + A·e` at `w`;
  - `powB`'s denominators are `1`, so `finBand`'s `oD = 0` and `lo = A·e`;
  - `ordFin` needs `k = d + A·e + oD < |ys|`, and `finBand`'s `ok` needs `oD + A·e + e ≤ |ys|`.
    So `|ys| ≥ max(d + A·e + oD + 1, oD + A·e + e)` (review N-1), which is `precPFin` with
    `oD = 0`. When `d < 0` the second test is the stronger one: `e = 1`, `d = −3`, `A = 3` needs
    `|ys| ≥ 4`, not `1`.
  - **The clause is necessary** (`checkPrinP_prec`). A passing certificate's `ordFin` value forces
    `aexp·e ≥ −d`, so `aexp ≥ A`, and `ok` and `k < N` give the two bounds.
- **At infinity** (review M-1; `e = n`, `ord_∞ x = −n`, `ord_∞ y = −m` with `m = deg T`,
  `E = C.infExp`):
  - **The order of `u`.** For nonzero polynomial coordinates `u`, the orders `n·deg uᵢ + m·i` are
    distinct (`gcd(n, m) = 1`), so `ord_∞ u = −M` with `M = maxᵢ (n·deg uᵢ + m·i)`.
  - **What `ordInf` reads.** `ordInf` returns `k − e·S`, with `S = K − deg δ` and
    `K = max(E·(n − 1), maxᵢ (deg uᵢ + E·i))`; a zero coordinate counts `E·i`. So `k = n·K − M`,
    in which neither `D` nor `δ` appears.
  - **The bound.** If `K = E·(n − 1)`, then `k ≤ n·E·(n − 1)`. Otherwise `k ≤ (n·E − m)·i ≤ n·E·(n − 1)`,
    using `m ≤ n·E`. So `k ≤ e·E·(n − 1)` for every certificate with `u ≠ 0`.
  - **So `ordInf` needs `e·E·(n − 1) < |ys|`**, independent of `D`. `fib3` (precision 3, needing
    `> 4`) fails it, and `fibreInfOf` (precision `infN ≥ n²·E`) meets it.

The derivation is to be proved at the build (the readings' bound lemmas). If it turns out short,
that is stop trigger 7.

### The amendment (texts compiled in Appendix A's namespaced draft,
`~/scratch/adr54/amendD/AppADraftNs.lean`: amendment C's draft with these added; `lake env lean`, no
error)

```lean
/-- The clearing exponent at a fibre with multiplicities `ds`: `max(0, max_w ⌈−d_w/e_w⌉)`. -/
def clearExp (fw : FibreW) (ds : List ℤ) : ℕ :=
  ((fw.places.zip ds).map fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0

/-- **M1-D13p (finite places):** `N ≥ max(d + e·A + 1, e·A + e)` (`oD = 0` for `powB`; N-1). -/
def precPFin (s : WSupp) (mD : Mults) : Bool :=
  (s.fins.zip mD.fin).all fun fd =>
    (fd.1.places.zip fd.2).all fun wd =>
      decide (((clearExp fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        clearExp fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)

/-- **At infinity:** `e·E·(n − 1) < N′`, independent of `D`: `ordInf` reads `k = n·K − M ≤ e·E·(n − 1)`
for every nonzero `u` (review M-1). -/
def precPInf (C : Curve) (s : WSupp) : Bool :=
  s.inf.places.all fun w => decide (w.e * C.infExp * (C.n - 1) < w.ys.length)

/-- **M1-D13p. The precision hypothesis for `checkPrinP`.** -/
def precP (C : Curve) (s : WSupp) (mD : Mults) : Bool := precPFin s mD && precPInf C s

/-- **The finite clause is necessary (N-1).** -/
theorem checkPrinP_prec (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (mD : Mults) (pc : PCert)
    (h : checkPrinP C s mD (Mults.zeroOn s) pc = true) : precPFin s mD = true

/-- **M1-S11 (amended).** -/
theorem prinOf_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults) (hm : checkMults s mD = true)
    (hp : precP C s mD = true) :
    (∀ pc, prinOf C s mD = some pc → checkPrinP C s mD (Mults.zeroOn s) pc = true) ∧
    ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s mD ∧ PrincipalRel C E 0 a) →
      (prinOf C s mD).isSome)

/-- **M1-D8ᴺ.** The fibre over `π` at precision `N` (`finN := N`). -/
def fibreOfN (F : FactorDeliverable) (C : Curve) (π : PQ) (N : ℕ) : FibreW
theorem fibreOf_eq (F : FactorDeliverable) (C : Curve) (π : PQ) : fibreOf F C π = fibreOfN F C π 2
/-- **M1-S5ᴺ.** -/
theorem checkFibre_fibreOfN (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) (N : ℕ) (hN : 2 ≤ N) :
    checkFibre C (powB C.n) (fibreOfN F C π N) = true
theorem fibreOfN_π (F : FactorDeliverable) (C : Curve) (π : PQ) (N : ℕ) : (fibreOfN F C π N).π = π
theorem fibreOfN_prec (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (π : PQ) (N : ℕ)
    (hN : 2 ≤ N) : ∀ w ∈ (fibreOfN F C π N).places, w.ys.length = N ∧ w.e ≤ C.n

/-- **Scaled multiplicities** (`N•mD`; G5's `scaleM`). -/
def Mults.smul (k : ℤ) (m : Mults) : Mults := Risch.G5.scaleM k m
theorem wdivFun_smul (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (k : ℤ) (m : Mults) :
    wdivFun C s (Mults.smul k m) = k • wdivFun C s m

/-- **The precision transfer (review M-2).** Rebuilding a support of `fibreOf` fibres at precision
`N′` keeps the support check, the multiplicities' shape and the divisor. -/
theorem wdivFun_fibreOfN (F : FactorDeliverable) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true)
    (hfib : ∀ fw ∈ s.fins, fw = fibreOf F C fw.π) (N' : ℕ) (hN : 2 ≤ N') (m : Mults) :
    checkSuppP C ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ = true ∧
    checkMults ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ m = checkMults s m ∧
    wdivFun C ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ m = wdivFun C s m
```

These texts compile in `~/scratch/adr54/amendD/AppADraftNs.lean`, amendment C's namespaced draft with
amendment D's texts as signed off (`lake env lean`: no error). (`fibreInfOfN`, M1-S6ᴺ, `fibreInfOf_eq` and `fibreInfOfN_prec`, in the draft reviewed, are dropped:
review M-1. They are deferred to M1-S14's general restatement.)

**How the run uses them (N-4, M-2).** The run calls `prinOf` on `N·D`, where `N` is the order
from `ordRed` (M1-S10). So `precP` is needed at `(s′, Mults.smul N mD)`, and the support's precision
`N′` is chosen after `ordRed` returns `N`. M1-S10 and M1-S10s read no precision (`ordRed` is a
producer, and `wdivFun` and `PlaceIs` are precision-independent), so they are unchanged.
- **The precision.** With `mD′ = Mults.smul N mD`, the run picks
  `N′ := 1 + max_w (A_w·n + max(d_w, 0) + n)` over the finite places. Here `d_w` is `mD′`'s
  multiplicity and `A_w` is `clearExp` on `mD′`.
- **The support.** It rebuilds `s′ := ⟨s.fins.map (fibreOfN F C ·.π N′), s.inf⟩`; the fibre at
  infinity is unchanged (review M-1).
- **The hypotheses at `s′`.**
  - `precPFin` holds by `fibreOfN_prec`, `e ≤ n` and `clearExp ≤ max |d|`.
  - `precPInf` holds for `fibreInfOf` (its precision `infN ≥ n²·E > n·E·(n − 1)`).
  - `checkSuppP C s′`, `checkMults s′ mD′` and `wdivFun C s′ mD′ = N • wdivFun C s mD` hold by
    `wdivFun_fibreOfN` (with `hfib`, met by `resDivOf`'s `fibreOf` support), `wdivFun_smul` and G5's
    `checkMults_scaleM`.
- **The transfer lemma's proof.** The places' order and their `(μ, α, e, c)` are unchanged by `N′`,
  and the shorter `ys` is a prefix of the longer. So the two witnesses name the same place, through
  uniqueness of the Hensel-lifted expansion (`PlaceIs`).

**`prinOf`'s plan** (M1-D13; body unpinned, as for every producer):
1. `δ := Π_π π^{A_π}` over the listed finite fibres, with `A_π = clearExp`.
2. Unknowns: `u ∈ ℚ[x]ⁿ`, coordinates in `powB`, with the **exact degree bounds at infinity**
   (review L-2 (a)): `deg uᵢ ≤ ⌊(n·deg δ − D(∞) − m·i)/n⌋` (`m = deg T`). They are exact by the
   distinct orders of `xʲyⁱ` at `∞` (M-1), the only lemma at infinity, shared with `precPInf`'s
   bound. A negative bound means `uᵢ = 0`.
3. Linear conditions: at each listed finite place, the first `d_w + e_w·A_π` coefficients of `u`'s
   numerator series (`elemSeries` mod `μ`, `resCoords`) vanish.
4. The kernel by exact elimination over `ℚ` (a new `nullspaceQ` with its spec; only `ZMod p`'s
   `nullspace` exists).
5. Kernel `0`: answer `none`. Otherwise take a nonzero `u` from the kernel and set
   `δ' := Π π^{A'_π}` (the clearing exponents of `−D`). **Solve `u ⊗ u' = δδ'·one` for `u'` over
   `ℚ`** (review L-2 (c)): the unknowns are the coefficients of `u'ᵢ`, within the same exact degree
   bound applied to `−D`; `mcPow`'s multiplication is linear in them; `solveF` solves. Answer
   `some pc` only if `checkPrinP C s mD (Mults.zeroOn s) pc` passes (a self-check).

**Proof plan for M1-S11.**
- **The first conjunct:** the self-check.
- **The second conjunct**, given `precP`:
  1. `a·δ` is integral (G5's `exists_clear`, `val_piPow_le`, `listed_of_wdivFun_ne`). Its
     coordinates are polynomial (`powB_span`, M1-S4) and within the degree bound. With `precPFin`,
     its expansion coefficients read its orders (`ordFin_some_of_bound`, `sord_eq_of_order`). So
     the kernel is nonzero.
  2. Any nonzero kernel element gives `z = u/δ` with `div z ≥ D`. Then `z/a ∈ L(0) = ℚ`. This is
     a **new lemma**, proved without absolute irreducibility (review L-2 (b)): a function with no
     poles is integral, so it has polynomial coordinates in `powB` (`powB_span`); then `ord_∞ ≥ 0`
     forces `n·deg uᵢ + m·i ≤ 0`, so only a constant `u₀` remains. So `z = c·a`.
  3. With `precP` the readings are exact (`ordFin_value`, `ordInf_some_of_bound`, carried over from
     G5 to `powB`, `mcPow C` through `BasisFacts`). `a⁻¹δ'` has polynomial coordinates within the
     degree bound for `−D`, so the linear system over `ℚ` for `u'` has a solution and `solveF`
     finds one. So `checkPrinP` passes.
- **G5's `checkPrin_complete`** (`Risch/G5/PrinComplete.lean:556`) is the classical template, with
  an unspecified `N₀`. `precP` replaces `N₀` by an explicit bound.

**`precP` sanity guards** (`~/scratch/adr54/amendD/PrecGuards.lean` and the reviewer's
`~/scratch/review-adr54D/ProbeD.lean` with `precPInf` as signed off, in
`~/scratch/adr54/amendD/ProbeD2.lean`; against the repository; all pass). The witnesses are
extended by hand (`rootCoeffs`, `M = N′`, `z0 = y_{N′}`), equal to `fibreOf`'s at `N′ = 2`:

| case | expected | why |
|---|---|---|
| `y² = x³ + 1`, `⟨[], fib3⟩`, `D = 0` | `false` | review M-1's witness: precision 3, while the clause needs precision `> 4` |
| `⟨[], fibreInfOf C3⟩`, `D = 0` | `true` | precision 11 |
| `⟨[fibreOf (x−2)], fibreInfOf⟩`, `3P₊ − 3P₋` | `false` | precision 2 against the bound 7 |
| the same support, `D = 0` | `true` | |
| `clearExp` on `[3, −3]` and `[1, 0]` | `3` and `0` | |
| ProbeD (B): `a = (x−2)⁻³`, `mD = [[−3, −3]], [6]` (`A = 3`), at `N′ = 2, 3, 4, 5` | `checkPrinP` and `precPFin` both `false, false, true, true` | the `ok` subclause (`A·e + e = 4`), below and at the bound (review M-3) |
| ProbeD (C): `a = (x−2)³`, `mD = [[3, 3]], [−6]` (`A = 0`), at `N′ = 2, 3, 4, 5` | `checkPrinP` and `precPFin` both `false, false, true, true` | the `k < N′` subclause (`d + 1 = 4`), below and at the bound (M-3) |
| ProbeD (B) at infinity, precisions 3, 5, 7, 11 | `checkPrinP` `false, true, true, true`; `precPInf` the same | `D(∞) = 6` does not enter the bound (M-1) |
| ProbeD (D): `a = (x−2)⁻⁵`, `D(∞) = 10` | `checkPrinP` passes at precision 5 at infinity (`N′ = 6`), and not at 3 | the draft's `D`-dependent clause would have asked precision `≥ 15` (M-1) |

**Permanent controls** (`Test/Adr54Cex.lean`, at the build):
- `checkPrinP_nil_false` (the review's probe): `⟨[], []⟩` fails on every checked support;
- `fib3_no_pcert` (the review's probe): no certificate on the precision-3 witness at infinity for
  `D = 0`;
- `prinOf_spec_false` (the review's probe): the unamended M1-S11 is false for every `prinOf`;
- `checkPrinP_prec`'s negative and honest guards: ProbeD's (B) and (C), with `checkPrinP` and
  `precPFin` below and at the bound. These use hand-extended witnesses now and are restated with
  `fibreOfN` at the build;
- `precP` false on §1's support at precision 2, and `prinOf` answering `some`, passing
  `checkPrinP`, at the precision the run picks (the honest control).

**Failure-site row:** added to §7's table (review L-1). The re-run
`python3 scripts/check_failure_sites.py notes/decisions/0054-m1-complete-g5.md --section "7. Failure-site table" --draft ~/scratch/adr54/amendD/AppADraftNs.lean --root .`
prints ``ok   row a listed place's expansion too short for `checkPrinP` (amendment D): prinOf_spec,
precP, checkPrinP_prec, fibreOfN_prec, wdivFun_fibreOfN`` and `failure-site check passed (30 rows, …)`.

**Estimate** (accepted by the lead, no split): 2,220–5,230 calibrated for M1-S11. It covers:
- `prinOf` and its completeness, with `L(0) = ℚ` and `nullspaceQ`;
- `fibreOfN` (M1-S5ᴺ, `fibreOfN_π`, `fibreOfN_prec`);
- `precP` and the readings' bound lemmas, including **`checkPrinP_prec`'s semantic lemma**: the
  order of `π^a` at a checked place over `π` is `e·a` (`x = α + c·tᵉ`, `π′(α) ≠ 0`);
- **the transfer lemma `wdivFun_fibreOfN`** (M-2), with `Mults.smul` and `wdivFun_smul`.

`fibreInfOfN` is no longer in the estimate (M-1).

**Amendment C's review** is resolved: `notes/reviews/2026-11-23-adr54C.md`.

## Amendment E (signed off 2026-11-23, after a targeted review): TD-S on `S1b`

**Sign-off (lead, 2026-11-23), verbatim:**

> ADR 0054 amendment E review: copy ~/scratch/review-adr54E/REPORT.md
> into notes/reviews/ with the provenance check. Amendment E's
> statements are signed off (M1-S12ᵇ, M1-D24ᵇ, M1-S23ᵇ, hint on
> M1-S10/S10s). Fold in: M-1 adopt TestsE7.lean's four guards, drop E7's
> required listing (re-record the table: 6 caught, 1 equivalent), and
> record why E7 needs n ≥ 3 (impossible for n = 2). M-2 correct item
> 5's stated reason (checkPrin_complete reads the Round-2 data via
> span_eq_integralClosure); before building M1-S12ᵇ, compute the real
> _of closure by following exists_checkK5_of's and W's dependencies:
> a checkK5 variant without checkSupp (checkK5Rest), checkK5_sound_of,
> checkRepOld; checkPrin_complete_of via SuppFacts.span and powB_span;
> W's witnessExt_holds_of, exists_placeW_of, exists_placeW_disc_of on
> SuppFacts with powB witnesses, WitnessExt restated with checkSuppP.
> Re-estimate M1-S12ᵇ from that closure; if it exceeds the 1,500–4,000
> range materially, stop and report before building it. Do the same
> closure check for ordRed's _of lemmas. L-1 state basePt's soundness
> lemma in the amendment; L-2 name primeOfB_spec's helpers (reused vs
> new); L-3 adopt ProbeE's non-vacuity block as a guard. Merge the
> amendment docs-only under the lock, then continue ordRed.

The review and its resolutions: `notes/reviews/2026-11-23-adr54E.md`. The resolutions are folded in
below (item 5, the mutation table, "Review resolutions").

The original request (draft):

> Decisions: (1) draft the S1b statements (M1-S12ᵇ torsion_iff_red_b,
> M1-D24ᵇ primeOfB, M1-S23ᵇ primeOfB_spec) as ADR 0054 amendment E,
> with Lean texts compiling in the namespaced Appendix A draft and
> guards; stop for a short targeted review before building them.
> (2) Proof route (a): construct G5's bases for these curves and carry
> each place across, applying G5's lemmas unchanged. (3) Start ordRed
> now (its statements are signed off): reduction mod p, L(N·D̄) over
> 𝔽_p, the reduced-principality checker via G5's reduction lemmas;
> discharge the M20 debt (prove ordRed_sound on the real body, confirm
> the proof breaks under the some 1 mutant, #guard the real ordRed).
> Stop for trust-base sign-off before any gate.

### Why

D5's fallback (`S1b`) was recorded in prose: "G5's `exists_good_prime5`, with the computed point,
replaces M1-S23". Appendix A's M1-S12 (`torsion_iff_red`) is the base-point-free statement (route (a),
after K0). This amendment states the `S1b` versions. M1-S12 and M1-S23 stay as they are, for route (a).

### The texts (compiled in `~/scratch/adr54/amendE/AppADraftNs.lean`: amendment D's namespaced draft
with these appended; `lake env lean`: no error, the guards below pass)

```lean
/-! ### Amendment E (draft, 2026-11-23): TD-S on `S1b` (D5's fallback with the fixed-rule base point) -/

/-- The inverse of the `g × g` Taylor matrix at the base point, as rows (`Risch/Linear`'s `solveF`;
row `a` solves `xᵀ·W = e_a`; an empty row if `W` is singular, which `nonWeier5` excludes). -/
def taylorInv (n : ℕ) (f : PQ) (x₀ y₀ : ℚ) : List (List ℚ) :=
  let g := supGenus n f.natDegree
  let W := taylorM n f x₀ y₀ g
  let A : Matrix (Fin g) (Fin g) ℚ := fun i j => sget (W.getD j []) i
  (List.range g).map fun a =>
    match Risch.Linear.solveF g g A (fun i => if (i : ℕ) = a then 1 else 0) with
    | .inl x => (List.range g).map fun j => if h : j < g then x ⟨j, h⟩ else 0
    | .inr _ => []

/-- `p` passes D5's prime conditions at `(x₀, y₀)`: `goodRed5`, `pInt p x₀`, `pUnit p y₀`, and for
each `d ≤ g` the first `d` rows of `taylorInv` are a left inverse mod `p` of the Taylor matrix's
first `d` columns (`leftInvP`). -/
def primeOKB (n : ℕ) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  goodRed5 p n f gw && pInt p x₀ && pUnit p y₀ &&
  (List.range (supGenus n f.natDegree)).all fun d' =>
    leftInvP p ((taylorInv n f x₀ y₀).take (d' + 1)) (taylorM n f x₀ y₀ (d' + 1)) (d' + 1)

/-- **M1-D24ᵇ. The prime search** (computed; rule 9c): the least `p ∈ (B, B + fuel]` passing
`primeOKB` at `(x₀, y₀)`. -/
def primeOfB (C : Curve) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? (primeOKB C.n f gw x₀ y₀)

/-- The run's bound for the prime search: past every denominator (and numerator) of the listed
witnesses' `μ`, `α`, `y(0)` coefficients (G5's `ratBound`), so the chosen prime meets `hint`. -/
def witBound (s : WSupp) : ℕ :=
  ratBound ((s.fins.flatMap fun fw => fw.places.flatMap fun w =>
    [w.μ, w.α, lget w.ys 0]).flatMap fun a => (List.range (a.natDegree + 1)).map a.coeff)

/-- **Amendment E (`hint` met by the run):** past `witBound s`, every prime makes the witnesses
`p`-integral. -/
theorem polyInt_of_witBound (s : WSupp) (p : ℕ) (hp : witBound s < p) :
    ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true := by
  sorry

/-- **M1-S23ᵇ (the prime search answers, and its answer is a D5 prime).** -/
theorem primeOfB_spec (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : basePt C = some (x₀, y₀)) (B : ℕ) :
    (∃ fuel p, primeOfB C f gw x₀ y₀ B fuel = some p) ∧
    ∀ fuel p, primeOfB C f gw x₀ y₀ B fuel = some p →
      B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p x₀ = true ∧ pUnit p y₀ = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f x₀ y₀ d) d = true := by
  sorry

/-- **M1-S12ᵇ (TD-S on `S1b`).** At a D5 prime for the fixed-rule base point, for a checked
degree-0 support and `N ≥ 1` with `N·D̄` principal on the reduced curve: `N·D` is principal over
`ℚ` iff `D` is torsion. -/
theorem torsion_iff_red_b (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (x₀ y₀ : ℚ) (hA : basePt C = some (x₀, y₀)) (p : ℕ) [Fact p.Prime]
    (hp5 : goodRed5 p C.n f gw = true) (hx : pInt p x₀ = true) (hy : pUnit p y₀ = true)
    (hL : ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM C.n f x₀ y₀ d) d = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  sorry
```

- **`primeOfB`'s left inverses are computed:** `Lᵈ` is the first `d` rows of `W⁻¹`, with `W` the `g × g`
  Taylor matrix (nonsingular by `nonWeier5`). So `Lᵈ·Wᵈ = I` exactly, and `leftInvP` reduces to
  `p`-integrality. Completeness (`primeOfB_spec`'s first part) follows: past the fixed denominators of
  `W`, `W⁻¹`, `s`, `t`, `f`, `x₀`, `y₀`, every prime `p ≡ 1 (mod n)` passes
  (`Nat.exists_prime_gt_modEq_one`), as in G5's `exists_good_prime5`.
- **`torsion_iff_red_b`'s proof (route (b); item 5).**
  - The forward direction takes `k = N`.
  - Backward: if `D` is torsion and `N·D` is not principal, then `nontorsion_red` (semantic) gives the
    disc data. `exists_checkK5_of` then gives a passing `checkK5` certificate, and `checkK5_sound` makes
    `D` non-torsion: a contradiction. Both are used in their `_of` versions, on M1's support.
- **Rule 9c:**

  | input | kind |
  |---|---|
  | `(x₀, y₀)` | computed by `basePt C` (`hA`) |
  | `p` | computed by `primeOfB` (its spec gives the hypotheses) |
  | `gw` | computed by the run (`normXgcd`); any Bézout pair is accepted (`hgw`) |
  | `s`, `m` | computed by `resDivOf` (M1-S19) |
  | `N` | computed by `ordRed` (M1-S10s gives `hred`) |
  | `B` | the run's bound, `≥ witBound s` (computed from the support, item 4); the spec holds for every value |
  | `fuel` | the run's bound; the spec holds for every value |

  No problem data is supplied.
- **Degenerate settings:**
  - Genus `0` is outside G5's scope (`inScope5` requires `g ≥ 1`), so `taylorInv` is never empty.
  - `T(x₀) = 0` is skipped by `basePt`.
  - A singular `W` is excluded by `nonWeier5`. On `y³ = x⁴ + 1` the point `(0, 1)` is a Weierstrass
    point, so `basePt` rejects it (checked: `nonWeier5` false there).
  - `B` and `fuel` are arbitrary: `fuel = 2` from `B = 0` gives `none` (guarded).
- **Honest-input controls:** `primeOfB` answers on `y² = x³ + 1` (`5`, `11`, and `7` past `5`) and on
  `y² = x⁵ + 1`.
- **Negative controls:** a non-unit `y₀`, a non-integral `x₀`, a wrong left inverse, and `p = 13` on
  `y² = x⁵ + 7` at `(2, 3)` (good except for `leftInvP`: `13` divides the Taylor inverse's
  denominators) are refused; the search goes past `13`.
- **Failure-site rows** (§7): two added, citing `torsion_iff_red_b` and `primeOfB_spec`.
  `check_failure_sites.py … --draft ~/scratch/adr54/amendE/AppADraftNs.lean`: `failure-site check
  passed (32 rows, …)`.

### Item 4 (the lead's decision, 2026-11-23): `p`-integral witnesses for M1-S10 and M1-S10s

> Decision: (b): fold into amendment E a p-integrality hypothesis on the
> support's witnesses (μ, α, y(0)) for M1-S10 ordRed_complete and
> M1-S10s ordRed_sound, met by the run through primeOfB's B; record
> that the general case (points reducing to infinity) is out of scope
> because the run never exercises it. Then start building ordRed per
> PLAN.md (R1–R6), under the amended statements, stopping for
> trust-base sign-off before any gate. The targeted review of amendment
> E (including this change) is starting.

M1-S10s and M1-S10 gain, after `hdeg`, the hypothesis that G5's `redDiv_torsion` takes (`hint`):

```lean
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
```

- **How the run meets it:** the run calls `primeOfB` with `B ≥ witBound s` (the texts above). By
  `polyInt_of_witBound`, every prime past `witBound s` makes the witnesses `p`-integral.
- **Out of scope:** the general case, where witnesses have `p` in their denominators and points reduce
  to infinity or have to be re-witnessed at `p`. The run never exercises it.
- **Guard:** on `y² = x³ + 1`'s support over `x² + 1`, every prime among the 20 past `witBound`
  passes `hint`.
- **The amended texts** are in the namespaced draft (M1-S10s and M1-S10 in place, `witBound` and
  `polyInt_of_witBound` appended). `lake env lean`: no error.
- **Mutation table:** unchanged (5 caught, 1 equivalent, 1 required, exit 0).
- **Failure sites:** `check_failure_sites.py` passed (32 rows).

### Item 5 (the lead's decision, 2026-11-23): route (b), replacing route (a)

> Decision: switch to route (b) for both ordRed and M1-S12ᵇ: add _of
> versions of the needed G5 lemmas (overPl_iff_root, overPl_card,
> redDiv_deg, redDiv_frob, redDiv_alg; exists_checkK5_of, checkK5_sound,
> kprime5, discRank5) taking BasisFacts-style support facts instead of
> checkSupp, with every signed-off G5 statement unchanged as a thin
> wrapper (the M1⁰ refactor's pattern); M1's supports supply the facts
> via checkSuppP_facts. Record it in amendment E, replacing route (a),
> with the reason (G5's 43 uses of checkMax all go through
> checkMaxAt_basis only for BasisFacts), so the review sees it. Then
> start ordRed on that basis, stopping for trust-base sign-off before
> any gate.

- **Why not route (a):** G5's lemmas take `checkSupp`, which requires `checkMax C B mc`, a full
  Round-2 certificate: (c2) the trace matrix and discriminant, (c3) Smith witnesses, (c4) the `nᵏ`
  products in `pO`, (c5). "G5's bases for these curves" would need a producer of such certificates
  for `powB`/`biInf` on every `superM1` curve, and a proof that they always pass (completeness): the
  deferred M1-S4b, and more.
- **Why route (b) suffices (corrected after review M-2):** the draft said "G5 never reads the Round-2
  data". That was inaccurate. On M1-S12ᵇ's path exactly one lemma reads it: `exists_coords`
  (`Risch/G5/PrinComplete.lean`, used by `checkPrin_complete`) calls `span_eq_integralClosure`
  (`Risch/GC/Maximal.lean`), which uses `checkMaxAt_cert`. Its conclusion, `B.span C =
  integralClosure`, is `SuppFacts.span`, which M1 supplies through `powB_span` (in `checkSuppP_facts`).
  Every other use goes through `checkMaxAt_basis` for `BasisFacts`. The mechanical closure below found no
  other reader.
- **What route (b) adds:** `_of` versions on support facts (`SuppFacts`, `BasisFacts`). Every signed-off
  G5 statement stays unchanged, as a thin wrapper over its `_of` version (the M1⁰ refactor's pattern).
  M1's supports supply the facts through `checkSuppP_facts`.
- **The computed closure (review M-2).**
  - **Method.** A Lean meta command (`~/scratch/m1f/closure/Closure.lean`) walks proof-term
    dependencies from the roots. It descends only into `Risch.*` declarations whose *type* mentions a
    "bad" definition. A definition is bad if it is `checkMax`, `checkMaxAt`, `checkSupp`, `checkK5`,
    `checkPrin`, `checkRepOld` or `WitnessExt`, or if its body mentions a bad definition (fixpoint:
    this catches `checkTor5`, `discRank5`, `enumProd`, `rischG5`). Semantic lemmas are reusable
    unchanged and are not entered. The command stops at the conversions that `SuppFacts` replaces:
    `checkSupp_spec`, `checkMaxAt_basis`, `checkMaxAt_of_checkMax`, `checkSupp_facts`,
    `span_eq_integralClosure`. It reports every direct use of `checkMaxAt_cert` or
    `span_eq_integralClosure`, and the line count of each declaration.
  - **ordRed** (roots `redDiv_torsion`, `torsion_of_frob`, `riemann_core`, `linEqK_redDiv` and the
    reduction lemmas). 11 declarations. The reduction lemmas are done: their `_of` versions are
    committed on `m1f` (`4732b4e2`; all 36 earlier statements in the five files unchanged, `lake build`
    green). `torsion_of_frob`, `riemann_core` and `linEqK_redDiv` are semantic. The only one left is
    `redDiv_torsion` (50 lines), a wrapper over `redDiv_{deg,frob,alg}_of`. No direct Round-2 reader.
  - **M1-S12ᵇ** (roots `nontorsion_red`, `exists_checkK5_of`, `checkK5_sound`, `witnessExt_holds_of`,
    `exists_placeW_of`, `exists_placeW_disc_of`). 70 declarations, 3,872 lines.
    - 10 already have `_of` versions (79 lines).
    - `nontorsion_red` is semantic.
    - 54 need one: 3,672 lines of existing proof in 26 G5 and GC modules. These include
      `div_on_sheet0` (363), `exists_placeW_disc_of` (232), `witnessExt_holds_of` (231),
      `exists_checked_of_resMap` (222), `exists_checkK5_of` (217), `lemmaS5` (184), `kprime5` (182),
      `checkPrin_complete` (140), `sheet0_vanish` (139), `sheet0_div` (123), `exists_fibreW` (110),
      `disc_place_base` (106) and `disc_place_unique` (93).
    - The one direct Round-2 reader is `exists_coords` (via `SuppFacts.span`, above).
  - **Beyond hypotheses (the review's M-2.1 and M-2.3).** About 10 of the 54 have a check as their
    *conclusion*:
    - `exists_checkK5_of`, `checkPrin_complete`, `checkRepOld_of_checkSupp`, `checkSupp_of_repOld`,
      `checkSupp_of_extS`, `checkSupp_iff`, `checkTor5_complete`, `checkK5_discRank`;
    - `witnessExt_holds_of` and `WitnessExt`, through the extended support.
    These cannot hold on `powB`, so they are restated, not wrapped:
    - a `checkK5Rest` (`checkK5` without `checkSupp`, on `checkPrinRest`'s pattern), with
      `checkK5 = checkSupp ∧ checkK5Rest`;
    - `checkK5_sound_of` on `SuppFacts` of `s′`;
    - a `checkRepOld` variant;
    - `checkPrin_complete_of` (via `SuppFacts.span` / `powB_span`);
    - `WitnessExt` restated with `checkSuppP` (`WitnessExtP`), with the witnesses checked against
      `powB`.
- **Re-estimate of M1-S12ᵇ from the closure.** About 2,300–3,300 new lines, in the upper half of
  1,500–4,000 but not materially over it. So no stop.
  - Wrappers for the 54 (statement plus two lines each): about 650.
  - The restatements above, with their new definitions: 500–1,000.
  - `WitnessExtP` and its proof on M1's support: 300–500.
  - `torsion_iff_red_b`'s assembly: 200–300.
  - `primeOfB_spec` with its helpers (L-2), `basePt_sound`, `polyInt_of_witBound`: 450–700.
  - **Labor.** The refactor also edits about 3,700 existing lines in place (moving each proof under its
    `_of` name and redirecting calls). This morning's refactor did 12 lemmas (about 180 net lines).
  - **Risk.** It is in the restated conclusions, not in the wrappers. If they run past 1,000 lines, I
    stop and report before finishing M1-S12ᵇ.

### Item 6 (the lead's decision, 2026-11-23): separated reduction (`hsep`) for M1-S10 and M1-S10s

> Option A signed off: add hsep to M1-S10 and M1-S10s (reduced fibre
> polynomials squarefree, each a factor of f̄ or coprime to it), as
> amendment E item 6; the run computes a discriminant bound and
> discharges hsep by a proved lemma (past the bound, every prime
> satisfies it), as polyInt_of_witBound does for hint; a guard on
> μ = x² + x + 5 (p = 19 passes witBound but collides: refused) with an
> honest prime accepted. Merge the item docs-only. Continue ordRed's
> engine and M1-S12ᵇ's closure. Before M1f's gate, stop for one
> targeted review covering hsep and the restated certificate-level
> statements (checkK5Rest, checkK5_sound_of, checkPrin_complete_of,
> WitnessExtP, and any others in the closure that are restated rather
> than wrapped), then trust-base sign-off.

- **Why.** With only `hint`, distinct places can reduce to the same point mod `p`, and a `μ̄` can be
  non-squarefree. Then `ordRed` has to group its linear conditions by reduced point: factor every `μ̄`
  and compare points across extension fields `𝔽_p[θ]/(h̄)`. Under `hsep`, the reduced points over `π̄`
  are the `n·deg π` distinct points `(ᾱ, β̄)` with `π̄(ᾱ) = 0` and `β̄ⁿ = f̄(ᾱ)`:
  - `π̄` is separable;
  - the `π̄`s are pairwise coprime;
  - `p ∤ n`;
  - `f̄(ᾱ) ≠ 0` off the branch fibres.
  By `pt_root_injective`'s count, each `μ̄` is squarefree. So each place's conditions are the reduction
  of the ℚ-side ones in `𝔽_p[θ]/(μ̄)`, a product of fields, with no factoring and no grouping.
- **The texts** (in the namespaced draft; `lake env lean`: exit 0, no error, every guard passes).
  M1-S10s and M1-S10 gain `(hsep : SepRed p s f)` after `hint`.

  ```lean
  /-- The product of the support's finite fibre polynomials. -/
  def piProd (s : WSupp) : PQ := (s.fins.map (·.π)).prod

  /-- **Amendment E item 6 (`hsep`). Separated reduction at `p`:** the fibre polynomials are
  `p`-integral, their product reduces to a separable polynomial, and each `π` divides `f` over `ℚ` or
  reduces to a polynomial coprime to `f̄` (strengthened 2026-11-23 from "`π̄` divides `f̄` or is coprime
  to it", which let a fibre with `π ∤ f` collide with the branch locus). With `goodRed5` (`f̄`
  separable, `p ∤ n`) the reduced points of distinct places are distinct and every `μ̄` is squarefree. -/
  def SepRed (p : ℕ) [Fact p.Prime] (s : WSupp) (f : PQ) : Prop :=
    (∀ fw ∈ s.fins, polyInt p fw.π = true) ∧
    (redPoly (p := p) (CPolynomial.toPoly (piProd s))).Separable ∧
    ∀ fw ∈ s.fins, CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f ∨
      IsCoprime (redPoly (p := p) (CPolynomial.toPoly fw.π)) (redPoly (p := p) (CPolynomial.toPoly f))

  /-- The run's bound for `hsep` (amendment E item 6): past the coefficients of the support's fibre
  polynomials, of a Bézout pair for `P = Π π` and `P′`, and of a Bézout pair for each `π` and `f`.
  These coefficients' denominators divide the discriminant of `P` and the resultants `Res(π, f)`. -/
  def sepBound (s : WSupp) (f : PQ) : ℕ :=
    let P := piProd s
    let bz := CPolynomial.normXgcd P (CPolynomial.derivative P) 0
    let polys : List PQ := [P, bz.2.1, bz.2.2] ++ s.fins.flatMap fun fw =>
      let bz' := CPolynomial.normXgcd fw.π f 0
      [fw.π, bz'.2.1, bz'.2.2]
    ratBound (polys.flatMap fun a => (List.range (a.natDegree + 1)).map a.coeff)

  /-- **Amendment E item 6 (`hsep` met by the run):** on a checked support (monic, irreducible,
  pairwise coprime `π`s), past `sepBound s f`, every prime with `goodRed5` meets `SepRed`. -/
  theorem sepRed_of_sepBound (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
      (hf : superF C = some f) (gw : GoodW) (s : WSupp) (hs : checkSuppP C s = true) (p : ℕ)
      [Fact p.Prime] (hp5 : goodRed5 p C.n f gw = true) (hp : sepBound s f < p) : SepRed p s f := by
    sorry
  ```

- **How the run meets it.** It calls `primeOfB` with `B ≥ max (witBound s) (sepBound s f)`. By
  `polyInt_of_witBound` and `sepRed_of_sepBound`, every prime past `B` with `goodRed5` meets both
  `hint` and `hsep`, and `primeOfB_spec` gives `goodRed5`. `primeOfB_spec` holds for every `B`, so it is
  unchanged.
- **Why `sepRed_of_sepBound` is true (proof plan).**
  - `checkSuppP` makes the `π`s monic, irreducible and pairwise coprime (`pi_coprime_of_checkSuppP`).
    So `P` is squarefree over `ℚ`, and `normXgcd` gives `a·P + b·P′ = 1`.
  - Each `π` either divides `f`, or is coprime to it with `u·π + v·f = 1`.
  - Past the bound every coefficient involved is `p`-integral, and `f` is (`goodRed5`). Reducing the
    identities gives:
    - `P̄` separable;
    - `IsCoprime π̄ f̄`;
    - or `π̄ ∣ f̄`, because a quotient by a monic `p`-integral polynomial is `p`-integral.
- **Rule 9c.** `hsep` reads `p`, `s` and `f`, all computed by the run. `sepBound` is computed from `s`
  and `f`. No problem data is supplied.
- **Degenerate settings.**
  - An empty support: `P = 1`, so `SepRed` holds trivially; `sepBound` is the `ratBound` of `[1, …]`.
  - Branch fibres (`π ∣ f`): a collision there makes `f̄` inseparable, which `goodRed5` already
    excludes. So `hsep` binds only on unramified fibres.
- **The guard example differs from the decision's, and why.** On a real support over `x² + x + 5`
  (`y² = x³ + 1`), `witBound` is `176`: `ratBound` sums `den + |num|` over every witness coefficient,
  and the place's `μ` there is `x⁴ − 16x² + 140`. So `p = 19` is already refused by `hint`. My earlier
  claim looked only at `μ`'s coefficients. A collision past `witBound` needs a discriminant larger than
  a sum of coefficients.
  - **The example used:** `π = x² + 13x − 1`, with prime discriminant `173`, on
    `y² = x(x² + 14x − 1)`. There `T ≡ X²` mod `π`, so the fibre has two places with `μ = π`,
    `α = X`, `y(0) = ±X`.
  - **At `p = 173`** (`witBound = 48`): `goodRed5` and `hint` hold, but `π̄ = (x + 93)²`, so both
    points of each place coincide.
  - **`sepBound = 959`** refuses 173, and the honest prime `967` (with `goodRed5`) is accepted.
  - **The `x² + x + 5` case** is kept as a guard: `19 ≤ witBound` and `19 ≤ sepBound`.
  - All are machine-checked `#guard`s in `Tests.lean`.
- **Failure sites.** One row added, citing `sepRed_of_sepBound`. `check_failure_sites.py … --draft
  ~/scratch/adr54/amendE/AppADraftNs.lean --root .`: `failure-site check passed (33 rows, …)`, exit 0.
- **Mutants.** E8–E10 drop `sepBound`'s parts; all are caught (table below).

### Item 6 corrected (the lead's decision, 2026-11-23): `SepRed`'s third clause strengthened

> Signed off: SepRed's third clause becomes "π ∣ f over ℚ, or
> IsCoprime π̄ f̄" (strictly stronger; what red_inj and the engine use;
> the run is unaffected: sepRed_of_sepBound's first case becomes
> Or.inl). Amend item 6's text in the draft, the ADR and PrimeB.lean;
> re-run the draft guards and the harness; merge the corrected item
> docs-only under the lock. Add the collision case as a guard if cheap
> (a π coprime to f over ℚ whose reduction divides f̄, refused). Then
> finish the engine and the M20 debt, and stop for the targeted review
> (which now also covers SepRed's strengthened clause).

- **Why.** The signed-off clause, "`π̄` divides `f̄` or is coprime to it", allowed `π̄ ∣ f̄` for a fibre
  with `π ∤ f` over `ℚ`. That fibre's `n` points over `𝕂` (all with `η ≠ 0`) then reduce to the one
  branch point `(ξ̄, 0)`: a collision. The engine's reduction-injectivity lemma (`red_inj`) needs the
  stronger clause.
- **The new clause** (item 6's text above, the draft, `PrimeB.lean`):
  `∀ fw ∈ s.fins, CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f ∨ IsCoprime (redPoly π) (redPoly f)`.
  It is strictly stronger, since `π ∣ f` over `ℚ` gives `π̄ ∣ f̄`.
- **The run is unaffected.** `sepRed_of_sepBound`'s proof already splits on `π ∣ f` over `ℚ`. Its first
  case is now `exact Or.inl hd`, and the second is unchanged. `sepBound` and the earlier guards are
  unchanged.
- **The collision guard.** On `y² = x³ + 1`, the fibre `π = x − 3` is coprime to `f` over `ℚ`
  (`f(3) = 28`), but `π̄ ∣ f̄` mod 7, where `goodRed5` holds. `sepBound = 141` refuses 7. (Here
  `witBound = 39` refuses it too.)
- **Checks.**
  - The draft compiles with every guard passing (`lake env lean`: exit 0, no error).
  - The harness on the committed spec gives 9 caught, 1 equivalent, exit 0 (the table below).
  - `check_failure_sites.py` passes with 34 rows.

### Item 7 (the lead's decision, 2026-11-23): the order bound as a named lemma; known debt

> Good: M1-S12ᵇ under estimate. Record the ~450 duplicated proof lines
> (exists_checkK5_of / witnessExt_holds_of and their restated copies)
> as known debt to dedupe later. State the ordFuel bound as a named
> lemma (a multiple of every degree-0 reduced class is principal within
> ordFuel steps), replacing the docstring's "unproved reading", so the
> targeted review checks it explicitly; if its counting argument runs
> materially past your estimate, stop and report. Then primeOfB_spec,
> polyInt_of_witBound, sepRed_of_sepBound, ordRed's engine and the M20
> debt, as planned; stop for the targeted review before the gate.

- **Why.** `ordFuel`'s docstring called it "an unproved reading" and "harmless given M1-S10s". That
  holds for soundness only. M1-S10 (`ordRed_complete`) takes `hfuel : ordFuel … ≤ fuel`, so its truth
  depends on `ordFuel` bounding the order of every degree-0 reduced class.
- **The text** (in the namespaced draft after `ordFuel`, whose docstring now points to it; `lake env
  lean`: exit 0, no error). The hypotheses are `torsion_of_frob`'s, verbatim, so its non-vacuity
  carries over (`redDiv_torsion` meets them for `redDiv D` under `hint`).

  ```lean
  theorem ordFuel_bound {K : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
      [Algebra (ZMod p) K] [ExpChar K p] (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0)
      (F : Polynomial (ZMod p)) (hF : (F.map (algebraMap (ZMod p) K)).Separable)
      (hgcd : Nat.gcd n F.natDegree = 1)
      (D : PtK K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap (ZMod p) K)) P)
      (hdeg : degK D = 0) (hfrob : ∀ P, D (frobPt p P) = D P)
      (halg : ∀ ξ η, D (some (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η) :
      ∃ N : ℕ, 1 ≤ N ∧ N ≤ ordFuel p n F.natDegree ∧
        LinEqK n (F.map (algebraMap (ZMod p) K)) (N • D) 0 := by
    sorry
  ```

- **Proof plan (the counting argument).**
  - **An effective representative.** Every degree-0 reduced class contains `E − g·∞`, with `E`
    effective, Frobenius-stable and of degree `g`. This is `riemann_core` for `D + g·∞`: `L` has
    dimension at least `1`, with a basis over `𝔽_p`.
  - **Counting the representatives.** There are at most `Σ_{j ≤ g} (n·p)^{g−j}` such `E`:
    - write `E = E_aff + j·∞`;
    - the `x`-norm `Π (x − x(P))` of `E_aff` is monic of degree `g − j` and fixed by Frobenius, so it
      has coefficients in `𝔽_p`: at most `p^{g−j}` choices;
    - over each root of multiplicity `r` there are at most `C(r + n − 1, n − 1) ≤ nʳ` ways to spread
      `r` over the at most `n` points.
  - **Comparison with `ordFuel`.**
    - For `g = 1`: `n·p + 1 ≤ n·(p + 2) = ordFuel`.
    - For `g ≥ 2`: `(g + 1)·(n·p)^g ≤ (n·p^g)^g ≤ ordFuel`, since `g + 1 ≤ p^{g(g−1)}`.
  - **Pigeonhole.** Among `k·D`, `0 ≤ k ≤ count`, two have the same representative. Their
    difference is a principal multiple with `1 ≤ N ≤ count ≤ ordFuel`.
- **Estimate:** 800–1,500 lines (part C(ii) of `ordRed`'s plan). I stop and report if it runs
  materially past that.
- **Known debt (route (b) duplication).** `exists_checkK5Rest` and `witnessExt_holds_F` are restated
  copies of `exists_checkK5_of` (217 lines) and `witnessExt_holds_of` (231 lines), not wrappers:
  their conclusions (`checkK5`, `checkSupp`) cannot be recovered from `SuppFacts`. That is about 450
  duplicated proof lines. To dedupe later, re-derive each original from its copy plus a separate
  `checkSupp` argument for the extended support (`checkSupp_iff`), or route G5's run through the
  restated forms.
- **M1-S12ᵇ's size:** 1,698 lines added and 244 deleted in 32 files (from `a3633943`), under the
  2,300–3,300 re-estimate.
- **Known debt (ordRed's column identity; lead, 2026-11-23).** `unram_rows_of_coeff`
  (`Risch/AlgC/M1/OrdRedConv.lean`, completeness) repeats about 25 lines of `unram_coeff`'s column
  identity (`OrdRedRows.lean`, soundness): the evaluation at a root `θ` of `μ̄` of a column of
  `rowsUnram` is the matching coefficient of `(ξ + t)ˡ·Yᵏ`. The copy is for `v` over an extension
  field, the original for `v` over `ZMod p`. To dedupe later, state the identity once for `v` over
  any `L` and derive both directions from it.

### Mutation table

Spec `notes/decisions/0054-mutants-amendE.json`; the draft is `~/scratch/adr54/amendE/Draft.lean`, the
tests are `Tests.lean` beside it. Command: `python3 scripts/mutate_common.py … --strict-listings`.

Re-recorded after review M-1, with `TestsE7.lean`'s four guards adopted into `Tests.lean` and E7's
`required` listing dropped (spec diff: `"required": {}`): 6 caught, 1 equivalent, exit 0. Re-recorded
again for item 6, with mutants E8–E10 and item 6's guards, and for item 6's correction (the collision
guard). Exit 0:

```
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.2 s, peak 5367 MB)
E1 primeOKB: pUnit y₀ dropped: 0 #guard failures, 0 other errors -> survives (equivalent: pUnit y₀ follows from the other conditions: leftInvP at d = 1 requires the Taylor matrix p-integral, and its entry for x⁰dx/y at t⁰ is y₀⁻¹, so p ∤ num y₀; y₀ⁿ = f(x₀) with x₀ and f p-integral (pInt, goodRed5) makes y₀ p-integral (g ≥ 1 on G5's scope); kept explicit in primeOKB)
E2 primeOKB: pInt x₀ dropped: 1 #guard failures, 0 other errors -> caught
E3 primeOKB: goodRed5 dropped: 4 #guard failures, 0 other errors -> caught
E4 primeOKB: left inverses not checked: 4 #guard failures, 0 other errors -> caught
E5 primeOfB: the search starts at B: 1 #guard failures, 0 other errors -> caught
E6 taylorInv: the transpose: 4 #guard failures, 0 other errors -> caught
E7 primeOKB: d = g not checked: 2 #guard failures, 0 other errors -> caught
E8 sepBound: the Bézout pair for P, P′ dropped: 2 #guard failures, 0 other errors -> caught
E9 sepBound: the Bézout pairs for π, f dropped: 2 #guard failures, 0 other errors -> caught
E10 sepBound: the fibre polynomials dropped: 2 #guard failures, 0 other errors -> caught
summary: 9 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

- **E1 (`pUnit y₀` dropped) is equivalent:** `leftInvP` at `d = 1` requires the Taylor matrix to be
  `p`-integral, and its `x⁰dx/y` entry at `t⁰` is `y₀⁻¹`.
- **E7 (`d = g` not checked) is caught** by the review's guards on `y⁵ = x² + 11x + 1` at `(0, 1)`,
  `p = 11`. There `d = 1` passes, `d = 2 = g` fails, and from `B = 10` the search returns `31` (the
  mutant's returns `11`).
- **Why E7 needs `n ≥ 3`** (the draft's search was over `n = 2`, where the case is impossible):
  - For `n = 2` the holomorphic differentials are `xⁱ·dx/y` (`i < g`). Their Taylor expansions at
    `(x₀, y₀)` span `{deg < g}·φ`, with `φ = 1/y(x₀+t)` and `φ(0) = y₀⁻¹`.
  - So `W` is lower triangular, up to a unimodular change of the `(x₀ + t)ⁱ` basis, with diagonal
    `y₀⁻¹`. It is `p`-adically unimodular as soon as `y₀` is a `p`-unit, which is the `d = 1` check.
  - For `n ≥ 3` the differentials `xⁱ·dx/yʲ` have several `j`, and `W̄` can drop rank only in its last
    column. In general, rows `< g − 1` of `W⁻¹` are integral and row `g − 1` is not exactly when `W̄`
    has rank `g − 1` with its last column `0` mod `p` (review M-1).

### Review resolutions (L-1 to L-3; M-1 and M-2 are above)

- **L-1: `basePt`'s soundness lemma**, stated in the draft (`AppADraftNs.lean`, after `S1b`; `lake env
  lean`: exit 0, no error):

  ```lean
  /-- **Amendment E (review L-1): `basePt` is sound.** Its answer lies on the curve, off the branch
  locus, and is not a Weierstrass point (`iroot`/`ratRoot` check their roots exactly). -/
  theorem basePt_sound (C : Curve) (f : PQ) (hf : superF C = some f) (x₀ y₀ : ℚ)
      (hA : basePt C = some (x₀, y₀)) :
      y₀ ^ C.n = f.eval x₀ ∧ y₀ ≠ 0 ∧ nonWeier5 C.n f x₀ y₀ = true := by
    sorry
  ```

  It is used by `primeOfB_spec` (for `exists_good_prime5`'s argument) and by `torsion_iff_red_b`
  (`hon`, `y₀ ≠ 0`).
- **L-2: `primeOfB_spec`'s helpers.**
  - **Reused (on `main`):**
    - `length_holoIdx` (`G5/HoloCount`);
    - `detQ_eq_det` (`G5/Det`);
    - `tayMat`, `invEnt`, `invL`, `invL_mul` (the exact left inverse `M⁻¹·M = I`, prefix property
      included through `sget_taylorRow_mono`), `getD_taylorM`;
    - `ratBound`, `le_ratBound`, `pInt_of_lt`, `pUnit_of_lt` (`G5/GoodPrime`);
    - `solveF_cases` (`AlgC/M1/PrinInvOf`);
    - `Nat.exists_prime_gt_modEq_one`.
  - **New:**
    - `basePt_sound` (L-1);
    - `tayMat_det_ne_zero`: `nonWeier5` gives `det ≠ 0`. It is inline in `exists_good_prime5`'s
      proof and will be extracted.
    - `taylorInv_eq_invL`: with `det ≠ 0`, `solveF` on `Wᵀ` answers `.inl` with row `a` of `W⁻¹`.
      `.inr y` is excluded because `y ᵥ* Wᵀ = 0` with `det ≠ 0` forces `y = 0`, against
      `y ⬝ᵥ e_a ≠ 0`.
    - `primeOKB_of_lt`: every prime `p ≡ 1 (mod n)` past `ratBound` of `exists_good_prime5`'s list
      passes `primeOKB` (that proof's argument, with `taylorInv` in place of `∃ L`);
    - `primeOfB_sound`: `find?`'s answer passes `primeOKB` and is `> B`;
    - `primeOfB_some_of`: a passing `p ∈ (B, B + fuel]` makes `primeOfB` answer.
- **L-3: non-vacuity.** `ProbeE.lean`'s last block is adopted as guards in `Tests.lean`. On
  `y² = x³ + 1`, `superM1` holds, `basePt = (0, 1)`, `primeOKB … 5` holds, and `checkSuppP`,
  `checkMults` and `degW = 0` hold on the run's support `⟨[], fibreInfOf⟩` with `D = 0`. Every guard
  passes (the mutation run's BASE: 0 failures).

**Estimate.**
- `primeOfB` with its spec: 300–700 lines.
- `torsion_iff_red_b` by route (b): 2,300–3,300 (item 5's re-estimate from the computed closure).
- Both lie inside the fallback row's 2,000–6,000.

## Amendment F (signed off as v3, 2026-11-23, after its confirmation review): M1-S25, and M1g split

**The lead's decisions (2026-11-23), verbatim:**

> Decisions: (1) M1-S25 principal_descent approved in principle; draft
> its Lean text in the namespaced Appendix A draft with guards and stop
> for a short targeted review before building on it. (2) Split M1g:
> M1g-a, the integral branch (independent of M1-S25), then M1g-b, the
> notElementary branch with M1-S25; re-baseline each, and record in
> ADR 0054 why the estimate grew from 850–2,100 (which pieces the
> original row didn't foresee) as calibration evidence. (3) Build the
> pieces independent of M1-S25 now: the rational part's log terms, the
> prime/order/precision facts, the log term and its remainder; then
> M1g-a, stopping for trust-base sign-off before its gate.

### Why (the gap found while scoping M1g)

The `notElementary` answer when `prinOf` finds no certificate rests on this chain:

1. `trager_super` (M1-S9): if the integral is elementary, some `u ≠ 0` in the realization `L` has
   orders `m′·res` at every place of `L`. That is a multiple of the residue divisor, principal in `L`.
2. `torsion_iff_red_b` (M1-S12ᵇ): `N·D` is principal over `ℚ` iff some `k·D` is principal over `ℚ`.
3. `prinOf_spec` (M1-S11): `prinOf` answers when `N·D` is principal over `ℚ`.

Step 1 is over `L` and steps 2–3 are over `ℚ`. Nothing stated or proved links them. The
failure-site row "no multiple of `D` principal yet elementary → `trager_super`" cited only step 1.
M1-S25 is the missing link (pre-sign-off checklist item 4: no unstated signatures).

### The text, v1 (superseded by v2 below: false, review H-1; compiled in `~/scratch/adr54/amendF/AppADraftNs.v1.lean`)

```lean
open Risch.GCInt in
/-- **M1-S25 (descent of principality; the link M1-S9 → M1-S12ᵇ, M1-S11).** On G5's curves, a
divisor `D` of `FF C` that is the divisor of some `u ≠ 0` in a realization `L` (at every place of
`L` over `P`, with index `e`, `u` has order `e·D(P)`) is the divisor of a function over `ℚ`. … -/
theorem principal_descent {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (D : Divisor inp.C) (u : L) (hu : u ≠ 0)
    (hord : ∀ (p : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R p P e →
      (p.φ u).order = (e : ℤ) * D P) :
    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a
```

**How the chain uses it.** `resDiv_spec` gives `m·res_p = k·mult_P` at every place `p` over `P`
with index `k`. So `u^m` (from `trager_super`'s `u`) has orders `m′·k·mult_P`, and M1-S25 applies to
`D′ = m′•D`. That gives `k·D` principal over `ℚ` with `k = m′`, the input of
`torsion_iff_red_b`'s right side.

**Proof route.** `ℓ(D)` is invariant under the constant extension `ℚ → Ck`:
- `L` is generated over `Ck` by `x` and `y`;
- `yⁿ − T` is absolutely irreducible (M1-S1, M1-S2);
- the conditions on `u`'s power-basis coordinates are a `ℚ`-linear system, solvable over `Ck` and so
  over `ℚ` (rank invariance, as `exists_ne_zero_of_map` for `ordRed`).

The ℚ-to-`L` passage reuses M1⁰'s route (`linOf_iff`: `R.toG`, `LP_basis`).

**Guards** (in the draft's test block, proved, not `sorry`):
- the hypothesis is satisfiable: with `D = 0` and `u = 1` every order is `0`;
- the conclusion then holds with `a = 1` (`PrincipalRel C 0 0 1`).

`hord` constrains `u` at every place of `L`: every place of `L` with a non-unit lies over a place of
`FF C` (M1-S18 `dplace_over`, proved).

**Checklist (short form).**
- Rule 9c: no witnesses or problem data are supplied. `D` and `u` are universally quantified.
- Degenerate settings: `D = 0` (the guard); `u` constant (orders `0`, so `D = 0`).
- New definitions: none, so the mutation harness has no mutant (Prop statements only).
- Failure-site table: the row "no multiple of `D` principal yet elementary" now cites
  `trager_super` and `principal_descent`.

**Estimate:** raw 600–1,500, a bridge (2×): 1,200–3,000.

### v2 (after the targeted review, 2026-11-23)

The review (`notes/reviews/2026-11-23-adr54F-s25.md`) found v1 false.
- **The counterexample (H-1, machine-checked):** take `Ck = (ℚ(s))‾`, `τ = s`, `u = x − τ` and `D`
  the polar part of `div x`. Places of `L` through `(τ, β)` see no nonzero element of `FF C`, so
  they lie over no `P`, and `hord` says nothing there.
- **Missing steps in the proof route (M-1):** integrality over `Ck[x]`, surjectivity onto
  `Place C`, and passing from "≥ D" to "= D".
- **The guards tested nothing (M-2).**

**The lead's direction:** see the review note. The texts compile in
`~/scratch/adr54/amendF/AppADraftNs.lean` (exit 0, no errors):

```lean
theorem principal_descent {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (D : Divisor inp.C)
    (f : PQ) (hf : superF inp.C = some f) (p : ℕ) [Fact p.Prime]
    (hdeg : degK (liftDiv (p := p) inp.C f D) = 0)
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e →
      (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ u).order = 0) :
    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a

/-- M1-S25a (discharges `hunseen` from M1-S9). -/
theorem res_unseen {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) … (R : AlgReal inp Ck L) (q : DPlace Ck L)
    (hq : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) :
    q.res (R.gVal - g0Val R) = 0

/-- M1-S25b (surjectivity; M-1 item 2). -/
theorem dplace_surj {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) … (R : AlgReal inp Ck L) (P : Place inp.C) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOver R q P e

/-- M1-S25c (`powB` is integral over `Ck[x]`; M-1 item 1). -/
theorem powB_integral_Ck {inp : AlgInput} (hS : superM1 inp.C = true)
    (Ck L : Type) … (R : AlgReal inp Ck L) (z : L)
    (hz : IsIntegral (Algebra.adjoin Ck {R.x}) z) :
    ∃ b : Fin inp.C.n → Polynomial Ck, z = ∑ k : Fin inp.C.n, Polynomial.aeval R.x (b k) * R.y ^ (k : ℕ)
```

(`…` stands for the same instance binders as `principal_descent`'s.)

**The changes from v1:**
- **`hunseen` (H-1).** `u` has order `0` at every place of `L` that sees no nonzero element of
  `FF C`. With `dplace_over` (M1-S18), `hord` and `hunseen` fix `u`'s order at every place of `L`.
  The cheaper alternative, restricting `Ck` to algebraic constants, cannot be discharged:
  `notElementary` quantifies over every realization.
- **`hdeg` (M-1 item 3).** It takes "≥ D" to "= D": a solution `a` gives `div a − D ≥ 0` of degree
  `0`, so `div a = D` (`eq_zero_of_degK_redDiv`). The library has no intrinsic degree on
  `Divisor C`, so this is G5's lifted degree at any prime `p`. It is discharged at the call site
  from `resDiv_spec`'s `degW = 0` (through `redDiv_deg_of` and `degK_liftDiv_eq_redDiv`, at the run's
  prime). For a principal `D` it comes from `degK_liftDiv_eq_of_principal`.
- **M1-S25a, S25b, S25c** are the steps the proof route left out:
  - S25a turns `trager_super`'s output into `hunseen`: `ord u = m·res = 0`, in characteristic `0`;
  - S25b turns `hord` into `ℚ`-linear conditions at every `P`;
  - S25c bounds `u·δ(x)`'s coordinates over `Ck[x]`.

**The chain at the call site.**
1. `trager_super` gives `(m, u)`.
2. `resDiv_spec` gives `m_r·res = k·wdivFun(P)`, so `u^{m_r}` meets `hord` for `m•D`, with
   `⇑D = wdivFun s mD`.
3. `res_unseen` gives `hunseen`, and `resDiv_spec` gives `hdeg`.
4. M1-S25 then gives `∃ a, PrincipalRel C (m • D) 0 a`, which is `torsion_iff_red_b`'s right side.

**The guards** (`~/scratch/adr54/amendF/Guards.lean`; `lake env lean`: exit 0, all four with
`propext`, `Classical.choice`, `Quot.sound`):
- the review's `principal_descent_false` (refutes v1) and `unseen_place` (the place of `L` that
  `hunseen` controls), verbatim;
- `hunseen_excludes_cex`: v2's `hunseen` fails for `u = x − τ` (`unseen_place`, with
  `dplace_over`'s contrapositive);
- `honest_instance`: `u = x` and `D = div x` meet `hu`, `hord`, `hunseen` and `hdeg` (at `p = 5`) in
  every realization over every `Ck`, and the conclusion holds with `a = x`.

**Re-estimate** (raw):
- S25a: 150–400;
- S25b: 400–1,200 (a point of `Ck` over `P` through `P`'s residue field, then `exists_dplace`, then
  `DOver`);
- S25c: 300–900;
- the descent itself (coordinates, `ℚ`-linear conditions, rank invariance, the degree step):
  800–2,000.

M1-S25: raw 1,650–4,500, a bridge (2×): **3,300–9,000** (v1: 1,200–3,000).
**M1g-b becomes 4,700–12,100** (was 2,600–6,100):
- M1-S25: 3,300–9,000;
- the `prinOf = none` chain: 300–700;
- the remainder's residue-freeness: 800–1,800;
- the headline: 300–600.

### v3 (signed off by the lead, 2026-11-23, after the confirmation review)

The confirmation review (`notes/reviews/2026-11-23-adr54F-s25-confirm.md`) found the v2 statement
true, `hdeg` right and dischargeable, and M1-S25a/b/c true, with no high findings. The lead signed it
off with these additions.

**M-1: M1-S25d** (compiles in the draft):

```lean
theorem integral_of_orders {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) … (R : AlgReal inp Ck L) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    IsIntegral (Algebra.adjoin Ck {R.x}) z
```

- This is completeness of the `DPlace` family for the finite places of `L/Ck(x)`. With M1-S25c it
  turns `hunseen` and `hord` into power-basis coordinates in `Ck[x]` for `u·δ(x)`.
- Reused core: the "no finite poles ⇒ polynomial coordinates" step of ADR 0019's `const_of_noPole`
  (`n ≥ 3`) and ADR 0011's `const_of_orders` (`n = 2`), through `SPlace.toD`/`HPlace.toD`
  (`Risch/AlgC/M1/ResFree.lean`).
- **The listed-place bounds** (`hord` as `ℚ`-linear conditions) reuse `checkLP` (M1-D18) and
  `LP_basis` (M1-S17) over `ℚ`, carried to `Ck` through `R.toG` as `linOf_iff` (M1-S24) does.

**M-2: the case that needs `hunseen`, argued (not a guard).** On `y² = x³ + 1`:
- `P₁ = (0, 1)` has order 3, so `P₁ − O` has degree 0 and is not principal over `ℚ` (genus 1,
  `P₁ ≠ O`).
- Take `Q = (τ, β)` with `τ` transcendental, `λ = (−β − 1)/τ`, and `u = (y − 1 − λx)/(x − τ)`. Then
  `div u = P₁ + B − Q − O`, with `B = Q ⊖ P₁` and `Q` at unseen places.
- So `hord` holds with `D = P₁ − O`, and so does `hdeg`, but `D` is not principal over `ℚ`. v2
  without `hunseen` is therefore false.
- As a Lean guard this needs `u`'s orders at every seen place (a norm argument extending the
  review's `ord_fin` to `y − 1 − λx`), explicit orders at `(0, ±1)` and `∞`, and the
  non-principality of `P₁ − O`. Estimate 500–800 lines, past the lead's few-hour timebox.
- **The dropped-`hunseen` mutant is a known survivor:** no guard catches it. The argument above is
  why it is not equivalent. `hunseen_excludes_cex` alone does not show `hunseen` is needed, because
  `hdeg_fails_Dinf` shows the review's first witness already fails `hdeg`.

**Guards** (`~/scratch/adr54/amendF/Guards.lean`; `lake env lean`: exit 0; all seven with
`propext`, `Classical.choice`, `Quot.sound`):
- `principal_descent_false`, `unseen_place` (first review);
- `hunseen_excludes_cex`, `honest_instance` (v2);
- `hdeg_fails_Dinf` (confirmation review, verbatim);
- `cx_instance`: `u = τ·x`, `τ` transcendental, `u ∉ embR (FF C)`; every hypothesis holds, and the
  conclusion holds with `a = x`;
- `xzeta_no_D`, the negative guard for `hord`'s rationality content: for `ζ` a root of `x² − x + 1`,
  `u = x − ζ` meets `hord` for no `D`. The places of `L` at `(ζ, 0)` and `(ζ′, 0)` lie over the
  fibre's one ramified place (`fibre_complete_of_basis`), and `u` has orders `≥ 1` and `0` there.
  - The review suggested `u = x − √2`. The fibre over `x² − 2` goes through F2's factor system, and
    its single place would need `2√2 + 1` non-square in `ℚ(√2)`, which the kernel cannot evaluate
    through F2. The ramified fibre over a factor of `T` has one place by construction.

**Re-estimate (raw):**
- S25a: 150–400;
- S25b: 400–1,200;
- S25c: 300–900;
- S25d: 300–800 (reusing `const_of_noPole` and `const_of_orders`);
- the descent itself: 800–2,000.

M1-S25: raw 1,950–5,300, as a bridge (2×): **3,900–10,600**.
**M1g-b: 5,300–13,700**:
- M1-S25: 3,900–10,600;
- the `prinOf = none` chain: 300–700;
- the remainder's residue-freeness: 800–1,800;
- the headline, pins and guards: 300–600.

### The split, re-baselined

- **M1g-a, the integral branch** (independent of M1-S25). The full run `integrateM1` (M1-D20, all
  branches), and its integral answers proved to hold. Its statements, for the trust-base sign-off at
  its gate:
  - every `integral` answer holds;
  - the run never refuses a valid input in `S1b` (totality);
  - it refuses every invalid input, and every refusal's reason is true.

  Pieces (raw):
  - G1, the rational part's log terms: 400–900;
  - G2, the prime, order and precision facts: 300–700;
  - G3, the log term `u′/u`: 600–1,500;
  - G4a, the remainder through M1⁰'s path, soundness direction: 400–1,000;
  - G6a, assembly, the statements above, pins and guards: 400–900.

  **M1g-a: raw 2,100–5,000** (mostly 2× bridges and 0.85 ports; calibrated 2,100–6,000).
- **M1g-b, the `notElementary` branch with M1-S25:**
  - M1-S25: 1,200–3,000;
  - the `prinOf = none` chain: 300–700;
  - the remainder's residue-freeness (for the remainder's `incons` answer): 800–1,800;
  - the headline `completeOn_M1 : CompleteOn S1b integrateM1`, its pin and guards: 300–600.

  **M1g-b: 2,600–6,100.**
- **M1g total: 4,700–12,100**, against the original row's 850–2,100.

### Why the estimate grew (calibration evidence)

The original row ("`integrateM1`, headline, statement check", raw 1,000–2,500 at 0.85) treated M1g as
assembly of built pieces. Per-piece table P5 listed `LogTerm`, `checkInv` and the remainder as
existing. What it did not foresee:
1. **The rational part's log terms.** M1⁰ needed only `ratAnti` (`H₀ + ∫P₀`). With rational residues,
   `g₀` has logs. They need `integrateRational`'s rational certificate, and a lemma that under
   `resRational` it never asks for an algebraic extension (G1).
2. **GI5's log-term and remainder lemmas are not reusable as stated.** `ldElt_eval`, `eVal_remG` and
   the answer lemmas go through `checkCurveG` (Round-2's `checkMax`) and ADR 0032's
   `GInput`/`GReal`. Only `ldElt_val` takes `BasisFacts`. They need `_of` versions and the `AlgReal`
   bridge, as M1⁰ needed for its pieces (G3, G4a).
3. **The remainder's residue-freeness** is a new proof: residues of `u′/u` at places of `L` are
   orders, combined with `resDiv_spec`. It is needed for the remainder to be in `S10` (G4).
4. **The `L → ℚ` link M1-S25** was missing from the statements (above).
5. Smaller items: a concrete fuel for `primeOfB`, whose spec gives one only existentially (a
   `Nat.find` over the fuel); and the support at `fibreOfN` precision for `N·mD`, foreseen by
   amendment D but not counted in M1g.

Items 2–4 are bridges or new completeness arguments: the 2× class, costed at 0.85. Items 1–4 come
from reading the row's existing pieces at the per-piece table's level, without checking each
lemma's hypotheses against M1's entry points. Lesson for later rows: an "assembly" row is costed
only after checking each consumed lemma's hypotheses.

## M1g-b build record (2026-11-23; branch `m1g`; trust base signed off)

**The lead's sign-off (2026-11-23), verbatim:**

> Signed off: resBranch's changed body (resBranch_C), the Adr54Statements
> pins (completeOn_M1, the five S25 statements, the case (c) R2 guard),
> the 8 new perturbations, Test/Adr54F.lean, the M1g mutation spec
> (G6 and G9 required, caught by breaking integrateM1_integral's
> proof), lemma-map row RISCH-0054-7, the known-debt entries. Record the
> estimate (2,110 vs 5,300–13,700) as calibration evidence. Run
> gate_merge.sh m1g. Optionally, put case (b)'s 493 s example in a
> slow-test tier run only by the nightly full run, as a real guard for
> G6. After the gate: write a short milestone-1 status note (what's
> complete, its exact scope, what remains: number-field residues via
> F2/K0, route (a) for curves without a base point, general curves), and
> propose the next stage in the ADR order; stop for my decision.

**Calibration evidence (the lead's request).** M1g-b came to about 2,110 lines against the
re-baselined 5,300–13,700, 0.40× the lower bound:
- M1-S25 with S25b–d: about 1,330 against 3,900–10,600 (0.34× the lower bound). The estimate
  assumed the v3 sketch's `ℚ`-linear conditions at the listed places, carried to `Ck` through
  `checkLP`/`LP_basis` (2× bridge factor). The built route (a `ℚ`-basis decomposition and a trace
  over the residue field's embeddings) needed no bridge to the certificate machinery.
- The `notElementary` cases, dispatcher and headline: about 540 against 1,400–3,100 (0.39×).
  Cases (a) and (c) reused M1⁰'s `resZero_iff`, `linOf_iff` and `elementary_iff_upper` almost
  unchanged, once the run change made the remainder residue-free.
- With M1g-a (1,060 against 2,100–6,000, 0.50×), M1g came to about 3,170 against 7,400–19,700.
  For later stages: when a piece's estimate is dominated by a bridge factor for reusing a
  certificate checker, look first for a direct argument in `L` that avoids the checker.


Built under amendment F v3 (signed off 2026-11-23): M1-S25 and the `notElementary` branches, then
the headline. **`completeOn_M1 : CompleteOn S1b integrateM1` is proved** (axioms `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`).

**A change to the run, for re-sign-off.** The lead's decision (2026-11-23, answering the question
"how is the remainder's inconsistent system shown sound?"): "Change resBranch (Recommended)". The
residue branch's remainder now also subtracts the rational part's logs:
`g − a·u′/u − Σ cᵢ·vᵢ′/vᵢ` (`remB2`), and the answer lists `ratLogs rc ++ [(a, u)]`. Why: with
M1g-a's body the remainder kept `g₀`'s residues, so it was not residue-free, and M1⁰'s path
(`linOf_iff`) could not show its `incons` answer sound. Now the remainder is residue-free
(`resFree_rem`). Commit `c730b114`; the body is pinned in `Test/Adr54Statements.lean`
(`resBranch_C`).

**Pieces** (commits on `m1g`):
- `c730b114`: the run change; `res_unseen` (M1-S25a).
- `8142ac59`, case (a), M1⁰'s residue-free branch: `res_up_zero` (the `hU` half of
  `res_zero_of_roots`) and `notElem_upper`. Also `linOf_iff₀`: `linOf_iff` never used
  `ResidueFree`, so it is restated with `superM1` and `den ≠ 0` only. `linOf_iff`'s statement is
  unchanged.
- `c2ef3f87`, case (c), the remainder:
  - `resFree_rem`: `res(g₀)` is cancelled by the rational logs; `res(g − g₀) = a·ord u`, by M1-S19
    with M1-S16 and `DOver` at places that see `FF C`, and M1-S25a elsewhere;
  - `notElem_rem`: then `resZero_iff` and `notElem_upper`.
- `ea6313ee`: `dplace_of_emb` (M1-S25-2: a place of `L` over `P` for every embedding of `P`'s
  residue field) and `cl_fin` (M1-S25-3).
- `0bb21141`: `coord_poly` (M1-S25-1), M1-S25c `powB_integral_Ck`, M1-S25d `integral_of_orders`.
- `6122ce2a`: a place of `L` at infinity, M1-S25b `dplace_surj`, `cl_inf` (M1-S25-4).
- `48294091`: `exists_delta`, `exists_decomp`, M1-S25 `principal_descent`; case (b)
  `notElem_prinNone`; `integrateM1_notElem`; `completeOn_M1`.
- `a6f4650f`: `res_unseen` with the signed-off binders, over `res_unseen₀`.

**M1-S25's proof route differs from the text's sketch** (the statements are unchanged). The v3
sketch was: `ℚ`-linear conditions on `u·δ(x)`'s coordinates, rank invariance, and `checkLP` and
`LP_basis` for the listed-place bounds. The build uses none of these:
1. `δ(x) ∈ ℚ[x]` clears `D`'s finite poles (`exists_delta`).
2. `z = δ·u` has order `≥ 0` wherever `x` has: `hord` at places over finite `P`, `hunseen`
   elsewhere. So M1-S25d and M1-S25c give `z = Σ bₖ(x)·yᵏ` with `bₖ ∈ Ck[x]`.
3. Decompose `u = Σⱼ βⱼ·aⱼ`, with the `βⱼ` a finite piece of a basis of `Ck` over `ℚ` and
   `aⱼ ∈ FF C` (`exists_decomp`).
4. CL: every `aⱼ` has `ord_P aⱼ ≥ D(P)` at every `P`.
   - At a finite `P` (`cl_fin`), divide by the `aⱼ` of least order. The residues at the places
     `dplace_of_emb` gives, one per embedding `σ` of `κ(P)`, then sum to `Σⱼ βⱼ·Tr(γⱼ)`
     (Mathlib's `trace_eq_sum_embeddings`), and `Tr(1) = [κ(P) : ℚ] ≠ 0`.
   - At the infinite place (`cl_inf`), the terms `bₖ(x)·yᵏ` have orders `−n·deg bₖ − d·k`,
     distinct mod `n`, and by linear independence the top coefficients do not cancel.
5. A nonzero `aⱼ` has `div aⱼ ≥ D`. If `div aⱼ > D` at some `P₀`, then `aⱼ ∈ L(−D − P₀)`, whose
   lifted degree is `−deg P₀ < 0` (`hdeg`), against `degK_liftDiv_nonneg`.

M1-S25d is proved generically for `n ≥ 2` (`coord_poly`), not through ADR 0019's
`const_of_noPole` and ADR 0011's `const_of_orders` as v3 suggested:
- at an unramified point, the `n` places through `(α, ζʲη)` isolate each coordinate (a rotation
  sum);
- at a ramified point, the orders `n·o + k` are distinct mod `n`.

**Size: about 2,110 lines** (since `42e32968`; `Risch`, `Test`, `scripts`), against
5,300–13,700:
- M1-S25 with S25b–d: about 1,330 (`DescentFin` 332, `DescentCoord` 456, `DescentInf` 277,
  `Descent` 269), against 3,900–10,600;
- cases (a)–(c), the dispatcher and the headline: about 540 (`RunNE`, `RunNERem`, `RunNEMain`),
  against 1,400–3,100.

Calibration: the trace argument replaced the estimate's largest piece (the `ℚ`-linear conditions
at the listed places, carried to `Ck`).

**On real inputs:**
- case (a): `∫ dx/y` answers `notElementary` (M1g-a's guard);
- case (c): `(y − 1)′/(y − 1) + 1/y` on `y² = x³ + 1` answers `notElementary` in 2.8 s. The
  residue branch finds the log term, and the remainder `1/y` has an inconsistent system (new
  guard in `Test/M1Run.lean` and `Test/Adr54Statements.lean`);
- case (b): `(y + 1)/(2y(x + 1))` on the rank-1 curve `y² = x³ + 2` (residue divisor
  `(−1, 1) − ∞`, non-torsion) answers `notElementary` after **493 s** (`#eval`, interpreted), the
  worst case of known-debt 15. So case (b) has no guard.

**Mutation table** (`python3 scripts/mutate_common.py notes/decisions/0054-mutants-M1g.json --root .
--strict-listings`; draft `RunM1.lean`, `RunM1Sound.lean`; tests `Test/M1Run.lean`, with the case-(c)
guard; G2's pattern follows the new body; G8–G10 new):

```
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (4.7 s, peak 5158 MB)
G1 integrateM1: the residue refusal dropped: 1 #guard failures, 0 other errors -> caught
G2 resBranch: the log coefficient 1/m: 1 #guard failures, 0 other errors -> caught
G3 solveRest: the rational logs dropped: 1 #guard failures, 0 other errors -> caught
G4 integrateM1: the residue-free test dropped (always the residue branch): 2 #guard failures, 0 other errors -> caught
G5 resBranch: no base point answers notElementary: 1 #guard failures, 0 other errors -> caught
G6 resBranch: prinOf's none answers integral with no log: 0 #guard failures, 0 other errors -> survives (required by integrateM1_integral: prinOf's none answers notElementary: an integral from solveRest on an input whose y^{≥1} part has residues has no Holds proof (residue_integral_holds needs prinOf's certificate); no guard reaches prinOf = none within the suite's limit (y/(x + 1) on y² = x³ + 2: 492 s))
G7 solveRest: the extra log terms dropped: 3 #guard failures, 0 other errors -> caught
G8 resBranch: the remainder keeps the rational logs, which the answer still lists: 1 #guard failures, 0 other errors -> caught
G9 resBranch: M1g-a's body (the remainder keeps the rational logs, the answer does not list them): 0 #guard failures, 0 other errors -> survives (required by integrateM1_integral: the residue branch's remainder subtracts the rational part's logs too (the lead's decision, 2026-11-23): residue_integral_holds is stated for that remainder (applied to M1g-a's body, integrateM1_integral's proof breaks at RunM1Sound.lean:183), and the remainder is residue-free only then (resFree_rem), which the notElementary answer of case (c) needs (integrateM1_notElem, RunNEMain.lean); on the suite's inputs both bodies give the same answers (the remainder's own rational certificate lists the same logs))
G10 solveRest: an inconsistent system refuses: 2 #guard failures, 0 other errors -> caught
summary: 8 caught, 0 equivalent, 2 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit=0
```

G6 and G9 are required by `integrateM1_integral` (harness rule 7). At the build stage each was
applied to the library and the build failed:
- G6 at `RunM1Sound.lean:177` ("Dependent elimination failed");
- G9 (M1g-a's body) at `RunM1Sound.lean:183` (an application type mismatch: `residue_integral_holds`
  is stated for the remainder that subtracts the rational logs).

G9's other dependant, case (c)'s `notElementary` (`integrateM1_notElem` in `RunNEMain.lean`), is
past that point, and `RunNEMain.lean` cannot join the draft list: it imports `RunM1` through
`Descent`. The file was restored, and the build is green.

**Trust-base items prepared** (on `m1g`, not on `main`):
- `Test/Adr54Statements.lean`:
  - pins M1-S20 `completeOn_M1` and amendment F v3's `principal_descent`, `res_unseen`,
    `dplace_surj`, `powB_integral_Ck` and `integral_of_orders` (`type_of%` `rfl`, `#same_binders`);
  - the changed `resBranch` body (`rfl`; re-sign-off);
  - an R2 guard for case (c).
- `scripts/test_adr54_statements.py`: 8 new perturbations:
  - `completeOn_M1` on `S1`;
  - `principal_descent` without `hunseen` (the known survivor's statement) and without `hdeg`;
  - `res_unseen`'s binder kind;
  - `dplace_surj` at index 1;
  - `powB_integral_Ck` without integrality;
  - `integral_of_orders` with `hz` at every place;
  - the case-(c) guard flipped.

  Result: `Adr54Statements negative control passed (2 positive, 78 negative controls; 80 compiles,
  3 at a time)`, exit 0.
- `Test/Adr54F.lean`: amendment F's seven guards, moved from `~/scratch/adr54/amendF/Guards.lean`
  (7.4 s, peak 4.7 GB).
- `notes/decisions/0054-mutants-M1g.json`: G8–G10, and G9's listing.
- Lemma-map row RISCH-0054-7 (`check_lemma_map.py`: passed, 328 proved rows).
- `notes/known-debt.md`: entries 16–18 (`res_up_zero`'s copy, `ratFunc_poly`'s copy, places built
  twice). Entry 14 now counts six setups, and entry 15 notes case (b)'s missing guard.

**Not done:** the gate (signed off; `gate_merge.sh m1g`).

## M1g-a build record (2026-11-23; branch `m1g`; trust base awaiting sign-off)

Built under amendment F's decision (3): the pieces independent of M1-S25, then M1g-a, the
integral branch. M1-S25 itself awaits its targeted review; nothing below uses it.

**The run `integrateM1` (M1-D20; `Risch/AlgC/M1/RunM1.lean`).**
- Refusals: as `integrateM10`, with `resRational` (M1-S13) as the residue clause.
- An `y^{≥1}` part with no residues goes through `solveRest` on `red inp`: the rational part's
  certificate (with its logs) plus M1⁰'s linear system.
- Otherwise `resBranch`, on `S1b`:
  1. the residue divisor (`resDivOf`, M1-S19);
  2. a D5 prime past `witBound` and `sepBound` (`primeRun`: `primeOfB` at the least fuel that
     answers, by `Nat.find`, which exists by M1-S23ᵇ);
  3. `N = ordRed … (ordFuel …)` (M1-S10s, M1-S10);
  4. `prinOf` on `N·mD` over the support at `precN` (M1-S11). A certificate gives the log term
     `(1/(m·N))·log u`, and the remainder `g − a·u′/u` goes through `solveRest`. No certificate
     gives `notElementary`.

**Pieces** (commits on `m1g`):
- G1 (`bb672033`, `4d56dedd`): `ratCert`, `g0Val_ratCert` (`integrateRational_sound` carried to `L`
  by `R.toG`'s `Φ₀`), and `ratCert_isSome` (`resRational` makes the resultant split, so
  `integrateRational_complete` applies).
- G2 (`87082b38`): `gwOf`, `primeRun`/`primeRun_spec`, `precN`/`supportN`/`precP_supportN`.
- G3 (`40c067d5`): `ldElt_val_of` (GI5-S2 without Round-2's `checkSupp`), `eval_bAElt`, `logTerm_eval`.
- G4a (`e1222153`): `upper_sol_deriv` (M1-S24s's `y^{≥1}` half without `ResidueFree`), `remB`,
  `remIn`, `gVal_rem`.
- The run and the soundness of its `integral` answers (`bce3b723`): `solveRest_holds`,
  `residue_integral_holds`, `integrateM1_integral`.
- Totality and refusals (`f6995d02`): `ratRes_rem` (the remainder's residues are rational),
  `red_remIn`, `integrateM1_ne_refused`, `integrateM1_refused`, and `completeOn_M1_of`.

**M1g-a's statements** (for the trust-base sign-off):
- `integrateM1_integral`: every `integral` answer holds in every realization;
- `integrateM1_ne_refused`: on `S1b` the run never refuses;
- `completeOn_M1_of`: `CompleteOn S1b integrateM1`, given that every `notElementary` answer holds.

M1g-b discharges `completeOn_M1_of`'s hypothesis (M1-S9, M1-S25, M1-S12ᵇ, M1-S11 and the
remainder's residue-freeness) and so proves the headline. Axioms: `propext`, `Classical.choice`,
`Quot.sound`.

**Size: 1,060 lines** (7 files), against the re-baselined 2,100–6,000. GI5's log-term and remainder
pieces and M1⁰'s path were reusable once restated, which the re-baseline did not assume.
Calibration note: of amendment F's five unforeseen items, items 1–3 cost 159 + 131 + 142 lines,
which is near the lower end of their raw figures.

**On real inputs** (`Test/M1Run.lean`, 3.9 s, 4.4 GB):
- `1/x` gives the log coefficient `[1]`;
- the residue branch at `N = 1` (`3y/(2x⁴ + 2x)`) gives `[1/2]`, and at `N = 3`
  (`y/(x⁴ + x) = (1/3)·(log((y − 1)/(y + 1)))′`) gives `[1/3]`;
- `(y − 1)′/(y − 1)` gives two logs;
- M1⁰'s residue-free inputs give no logs, and `notElementary` for `∫ dx/y`;
- refusals: irrational residues (`y/(x² − 2)`), and rational residues with no base point
  (`3x²y/(2(x³ − 1)(x³ − 2))` on `y² = x³ − 1`).

**A measured worst case** (not a guard): `y/(x + 1)` on the rank-1 curve `y² = x³ + 2` answers
`notElementary` (`prinOf = none`, the residue divisor `~ 2(−1,1) − 2∞` being non-torsion) after
**492 s**. `sepBound = 99` forces `p = 101`, and the order of `D̄` is near `#E(𝔽₁₀₁)`: about 100
linear systems of growing size, then `prinOf` at a precision that grows with `N`. This is the
worst-case order cost noted in the M1f review's resolution (M-1). It is reached as soon as
`sepBound` is large and the class is non-torsion.

**Mutation table** (`python3 scripts/mutate_common.py notes/decisions/0054-mutants-M1g.json --root .
--strict-listings`; draft `RunM1.lean` and `RunM1Sound.lean`, tests `Test/M1Run.lean`):

```
proofs sorried (rule 12): 4; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (4.3 s, peak 5150 MB)
G1 integrateM1: the residue refusal dropped: 1 #guard failures, 0 other errors -> caught
G2 resBranch: the log coefficient 1/m: 1 #guard failures, 0 other errors -> caught
G3 solveRest: the rational logs dropped: 2 #guard failures, 0 other errors -> caught
G4 integrateM1: the residue-free test dropped (always the residue branch): 2 #guard failures, 0 other errors -> caught
G5 resBranch: no base point answers notElementary: 1 #guard failures, 0 other errors -> caught
G6 resBranch: prinOf's none answers integral with no log: 0 #guard failures, 0 other errors -> survives (required by integrateM1_integral: prinOf's none answers notElementary: an integral from solveRest on an input whose y^{≥1} part has residues has no Holds proof (residue_integral_holds needs prinOf's certificate); no guard reaches prinOf = none within the suite's limit (y/(x + 1) on y² = x³ + 2: 492 s))
G7 solveRest: the extra log terms dropped: 3 #guard failures, 0 other errors -> caught
summary: 6 caught, 0 equivalent, 1 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

G6 is required by `integrateM1_integral` (harness rule 7). Applying it to the library breaks that
proof (`RunM1Sound.lean:163`), and the file was restored. No guard reaches `prinOf = none` within
the suite's limit.

**Trust-base items prepared** (on `m1g`, not on `main`):
- `Test/Adr54Statements.lean`:
  - pins `integrateM1_integral`, `integrateM1_ne_refused` and `completeOn_M1_of` (`type_of%` `rfl`,
    `#same_binders`);
  - pins the run's bodies `solveRest`, `resBranch` and `integrateM1` (`rfl`);
  - R2 guards on `integrateM1`: two integrals with logs, the residue branch, M1⁰'s pair.
- `scripts/test_adr54_statements.py`: 8 new perturbations. Result: `Adr54Statements negative control passed (2 positive, 70
  negative controls; 72 compiles, 2 at a time)`, exit 0.
- Lemma-map row RISCH-0054-6.
- `notes/known-debt.md` entries 12–14 (the copies of GI5's and M1⁰'s proofs, and the repeated
  support setup).

**Not done:** M1g-b (built since: see its record above), and the gate.

## M1c build record (2026-11-22; branch `m1c`; trust base signed off)

**The lead's sign-off (2026-11-22), verbatim:**

> Signed off: Test/Adr54Statements.lean (the three statements and the R2
> guards), scripts/test_adr54_statements.py (the 6 new perturbations),
> lemma-map row RISCH-0054-2. No body pin for fibreOf (the ADR's rule
> for producer bodies holds: the pinned statements fix what the run
> relies on). Run gate_merge.sh m1c. Then continue milestone 1 with the
> next stage in the ADR's order, stopping for trust-base sign-off
> before each gate.


**What is proved.** M1-S5 `checkFibre_fibreOf`, amendment B's `fibreOf_π` and M1-S5c
`fibreOf_places`, as signed off (Appendix A, amendment B), with no `sorry`. Axioms: `propext`,
`Classical.choice`, `Quot.sound` (`#print axioms` on all three; `scripts/check_axioms.sh` passed,
26,172 declarations). The producer `fibreOf` (M1-D8) is computable and takes any
`FactorDeliverable`; the proofs use only its `FactorSystem` spec, never F2's internals.

| module | lines | content |
|---|---|---|
| `FibreDefs` | 157 | the producer: `unramW`, `ramW` (abbrevs, so `Kμ w.μ` reduces in types), `fibreQ`, `fibreNF`, `resNF`, `alphaIn`, `sepsOf`, `fibreOf`, `fibreOf_π` |
| `RootSer`, `Place` | 161, 103 | root series over `ℚ[z]/(μ)` (P3's `rootC_pow` over `Kμ μ`); `fPS` on `yⁿ = T` and the generic Hensel factorization (`r = 0` unramified, `r = 1` ramified) |
| `Unram`, `Ram` | 247, 200 | `checkPlace_unramW`, `checkPlace_ramW` (`T(z + c tⁿ) = tⁿ·G` by `binomExpansion`) |
| `FibreProof` | 150 | `checkFibre_of_parts`, `checkFibre_ram`, the unramified readings and separators (`sepOK_unram`) |
| `FibreQ` | 245 | `deg π = 1`: `placeQ_spec`, `checkFibre_fibreQ` (squarefree `Yⁿ − T(a)`, coprime factors) |
| `AlphaIn` | 266 | Trager's primitive element: `alphaIn_spec` (below) |
| `FibreNF` | 351 | `deg π ≥ 2`: `placeNF_spec`, `checkFibre_NF_core`, `checkFibre_fibreNF` |
| `FibreOf` | 65 | M1-S5 and M1-S5c |

**The primitive element (`alphaIn_spec`).** For a factor `g` of degree `≥ 2` with
`μ = Norm(g(z − sα))` squarefree, `gcd(π(X), g^X(θ − sX))` over `ℚ(θ) = ℚ[z]/(μ)` is `X − A` with
`π(A) = 0` and `g^A(θ − sA) = 0`. Proof: map `ℚ(θ)` into F2's algebraically closed `EF P` at a root
`z₀` of `μ`. F2's product formula (`map_normQ_shift`) gives a root `σα` of `π` with
`g^σ(z₀ − sσα) = 0`. It is unique, because two would make `(X − z₀)²` divide `μ`. A gcd with exactly
one common root in an algebraically closed field, dividing the separable `π`, is linear
(`gcd_linear`, by Bézout and the roots' count). No paper citation is used for this step: it is
proved in Lean from F2's statements (GCL Theorems 8.16–8.18, through ADR 0056).

**`fibreOf_π`'s proof.** Amendment B asked for an `rfl` lemma. A bare `rfl` cannot work, because
`fibreOf` matches on `superF C`, which does not reduce for a variable `C`. The proof unfolds
`fibreOf`, `fibreQ` and `fibreNF`, splits the match and the `if`s, and closes every branch by `rfl`.
The statement is pinned as signed off.

**Calibration.** 1,945 lines, at the low end of the calibrated 1,870–4,040 (the spike's raw
2,200–4,750). F2's interface carried the hardest part: `map_normQ_shift`, `findShift_spec` and
`irreducible_normQ` were reused unchanged.

**Tests** (`Test/Adr54Fibre.lean`, imports only the producer: 2.7 s, peak 4.36 GB):
- nine fibres on `y² = x³ + 1` and `y³ = x² + 1`: rational and degree-2 `π`, unramified and totally
  ramified, each `checkFibre`-checked with its `(e, deg μ)`;
- amendment B's permanent negative control: a producer answering every `π` with the fibre over
  `x − 2` passes `checkFibre` at `π = x − 3`, and `fibreOf_π` fails for it (`decide +kernel`);
- four forgeries `checkFibre` rejects: a place dropped, a place repeated, the ramified place with
  `e := 1`, and the places over `x − 1` moved over `x − 2`.

**Mutation table** (`scripts/mutate_common.py notes/decisions/0054-mutants-m1c.json --root .
--strict-listings --timeout 600`, under `systemd-run … MemoryMax=20G`). BASE: 0 `#guard` failures,
0 other errors (2.9 s, peak 5065 MB). **19 caught, 0 equivalent, 0 survivors, exit 0.** The first
run had two survivors, both fixed before this run:
- M12's replacement `let s := 0` did not elaborate. It became `let s : ℕ := 0`, which is caught by
  the fibre over `x² + 2` on `y³ = x² + 1`, where the unshifted norm is a square.
- M17 (the top coordinate of `coordsNF` dropped) was a test gap: no separator came from a factor of
  degree `n − 1`. The fibre over `x² − 4x − 4` on `y² = x³ + 1`, where `T(α) = (2α + 1)²`, gives two
  degree-2 places and catches it.

**Trust base for sign-off:**
- `Test/Adr54Statements.lean` pins `checkFibre_fibreOf`, `fibreOf_π` and `fibreOf_places`
  verbatim, with R2 guards on two fibres.
- `scripts/test_adr54_statements.py` gains 6 perturbations: a hypothesis dropped; `fibreOf_π` made
  vacuous; M1-S5c over `(fibreOf F C π).π`; the inertia degree unscaled; the exhaustion dropped; a
  flipped fibre guard. The run passed: 2 positive and 27 negative controls.
- Lemma-map row `RISCH-0054-2`.

`fibreOf`'s body is not pinned, following this ADR's rule for producer bodies; the three pinned
statements fix what the run relies on.

**Commands run** (2026-11-22, in `~/scratch/wt-m1c`, each Lean compile under `systemd-run …
MemoryMax=16G`):

| command | result |
|---|---|
| `lake build` | `Build completed successfully (4952 jobs)` |
| `scripts/check_axioms.sh` | `axiom audit passed (26172 declarations, 25 CompPoly bridge declarations)` |
| `python3 scripts/check_lemma_map.py` | passed (323 proved rows, 887 signed-off statements checked, 0 warnings) |
| `python3 scripts/check_imports.py` | passed (956 files) |
| `scripts/ci_local/preflight.sh` | `preflight: passed` |
| `python3 scripts/test_adr54_statements.py --jobs 3` | passed (2 positive, 27 negative controls) |
| `lake env lean Test/Adr54Fibre.lean`, `Test/Adr54.lean`, `Test/Adr54Statements.lean` | rc 0; 2.7 s / 4.36 GB, 19.3 s / 4.32 GB, 3.0 s / 4.37 GB |
| `mutate_common.py … 0054-mutants-m1c.json` | 19 caught, exit 0 |

## M1e build record (in progress, 2026-11-23; branch `m1e`; trust base awaiting sign-off)

**Built and proved**, in the ADR's order (every statement's axioms: `propext`, `Classical.choice`,
`Quot.sound`; `scripts/check_axioms.sh` passed on 26,350 declarations):

| stage | statement (text) | files | lines | estimate (calibrated) |
|---|---|---|---|---|
| M1-S13 | `resRational_iff` (Appendix A) | `ResRational.lean` | 535 | 430–1,300 |
| M1-S22 | `res_upper_branch` (amendment C, `hlen`; amendment C item 1's route) | `ResUpper.lean` | 76 | 260–770 |
| M1-S9 | `trager_super` (amendment C, `hlen`) | `TragerSuper.lean` | 143 | 1,300–4,300 |
| M1-S11 | `prinOf_spec` (amendment D) with `checkPrinP_prec`, M1-S5ᴺ, `fibreOfN_π`, `fibreOfN_prec`, `fibreOf_eq`, `wdivFun_smul`, `wdivFun_fibreOfN` | `Prin*.lean` (22 files), `Transfer.lean`, `Risch/Linear/SolveF.lean`'s `kernelF`; `fibreOfN` through `FibreDefs`, `Unram`, `Ram`, `FibreProof`, `FibreQ`, `FibreNF`, `FibreOf` (+216/−144) | 2,584 + 216 | 2,220–5,230 (amendment D) |
| M1-D21, M1-S18 | `embR` with `embR_x`, `embR_y` (review L-1); `dplace_over` (amendment C, `hp`); `DOver` (Appendix A) | `PlaceOfVal.lean`, `EmbR.lean`, `DPlaceOver.lean` | 362 | bridges S18+S19: 1,600–5,000, plus the residue theorem's 300–800 raw |

- **M1-S11's proof** (amendment D's plan): `prinOf_kernel_ne` (a principal `D` gives a nonzero kernel
  vector: `δ·a` is integral, within the exact degree bounds, and meets the conditions), `prinOf_gen`
  (any nonzero kernel vector is `δ·q·a`, `q ∈ ℚ*`, through `L(0) = ℚ`), `exists_cleared` and
  `invOf_some` for the inverse (the system is linear in `u′` through `tp_prodCoords_combU`, solvable,
  and every coefficient is a row), and the exact readings `ordFin_exact`, `ordInf_powB_gen`.
- **M1-S18's proof:** the order of `p` through `embR` is a valuation of `FF C` (`ordVal`), trivial on
  `ℚ`. `exists_place_of_val` classifies such valuations: `O_D` lies in the valuation ring, hence so
  does the localization at `P = {V < 1}`, a valuation ring of Krull dimension one, so the two rings
  agree (Mathlib's `valuationSubringAtPrime_eq_valuationSubring`, `ValuationSubring.eq_of_le_of_ne_top`)
  and a uniformizer gives `k`. `ord x ≥ 0` gives a finite place; otherwise the transport through
  `phiInf` gives an infinite one.
- **`embR`'s universe:** over `Type`, as M1-D21's signed-off signature (`{Ck L : Type}`).
- **Exceptions:** `set_option maxHeartbeats 800000 in` on `ordInf_powB_gen`
  (`PrinReadInf.lean`, the reading at infinity's case analysis), the only one; `ordVal` is defined
  under `open Classical` (decidability of `ψ a = 0`).
- **Amendment C's review L-3:** the repository's `res_upper_branch` docstring describes amendment C
  item 1's route; Appendix A stays verbatim.
- **Not machine-checked:** S18's counterexample (the unamended text is false). It needs a realization
  over a field with transcendental elements and a `DPlace` through a transcendental point; not cheap.

**Tests and controls.**
- `Test/Adr54Dex.lean`: amendment D's permanent controls, amendment C's review's theorems verbatim
  (`checkPrinP_nil_false`, `prinOf_spec_false`, `fib3_no_pcert`); rc 0, 2.6 s, 4.43 GB.
- `Test/Adr54Prin.lean`: `prinOf`'s guards on the run's `fibreOfN` supports, cases (B)–(C) at
  precisions 2–5 (`none, none, some, some`, every answer passing the self-check), `3P₊ − 3P₋`
  (principal) and `P₊ − P₋` (an honest `none` with `precP` true), `D = 0`, the kernel's dimension
  (exact bounds, L-2 (a)), and a ramified place with an odd multiplicity (`a = 1/y`); rc 0, 3.0 s,
  4.32 GB. A flipped guard is refused (checked).
- **Mutation tables** (`scripts/mutate_common.py`):
  - `notes/decisions/0054-mutants-m1e.json` (14 mutants of `prinOf`, tests `Test/Adr54Prin.lean`,
    `--strict-listings`): 12 caught by `#guard`, 2 argued equivalent (M11: `negM`'s `inf` is never
    read; M14: `kernelF`'s vectors each have a `1` at their free column, so the nonzero filter is
    never decisive), exit 0. The first run left M2 (one degree too many) and M5 (the ramification
    index dropped) unexplained; the kernel-dimension guard and the `1/y` case catch them.
  - `notes/decisions/0054-mutants-m1c.json`: M5, M6 re-targeted to `fibreOfN`'s text; 19 caught, exit 0.

**Trust base, for the lead's sign-off** (changed on `m1e`, not merged):
- `Test/Adr54Statements.lean`: pins M1-S13, S22, S9, S11, `checkPrinP_prec`, `fibreOf_eq`, M1-S5ᴺ,
  `fibreOfN_π`, `fibreOfN_prec`, `wdivFun_smul`, `wdivFun_fibreOfN`, `embR_x`, `embR_y`, S18 (texts
  verbatim, `type_of%` and `#same_binders`), and the bodies of `clearExp`, `precPFin`, `precPInf`,
  `precP`, `Mults.smul`, `DOver`, with `fibreOfN`'s signature; rc 0, 3.1 s, 4.44 GB.
- `scripts/test_adr54_statements.py`: 17 new perturbations (amendments C–D's false texts: no `hlen`
  on S9/S22, no `precP` and the zero divisor `⟨[], []⟩` on S11, S18 without `hp`; dropped hypotheses;
  each new definition pin changed); `negative control passed (2 positive, 44 negative controls)`.
- `notes/lemma-map.md`: row RISCH-0054-3 (`check_lemma_map.py` passed; with one name misspelled in a
  scratch copy it reports the row and the statement file's pin).

**The lead's sign-off (2026-11-23), verbatim:**

> Signed off: Test/Adr54Statements.lean (the five stages' texts,
> embR_x/embR_y, amendment D's lemmas, the pinned bodies and fibreOfN's
> signature), scripts/test_adr54_statements.py (the 17 new
> perturbations), lemma-map row RISCH-0054-3; the maxHeartbeats
> exception on ordInf_powB_gen, as recorded. Yes, an intermediate gate
> now: gate_merge.sh m1e for S9, S11, S13, S18, S22 (and amendments C
> and D's docs and review notes, if not yet on main). Then build M1-S19
> on a fresh branch from the new main, per the build record's plan,
> stopping for trust-base sign-off before its gate.

**The gate:** `scripts/ci_local/gate_merge.sh m1e` passed in 0h27m43s on the merge `4ba09c2f`, record
`notes/ci-runs/4ba09c2f3a7d8c809ce9c389b5f469ff91bcf0c7.md` (pushed as `5dd6d11a`). Amendments C and
D's docs and review notes were already on main (`e3c15f40`). M1-S19 is built on `m1e-s19`, started
from `m1e` at the lead's direction ("start M1-S19 now on a branch off m1e"), with main merged in
after the gate.

**Remaining in M1e: M1-S19** (`resDivOf`, `resDiv_spec`). The plan:
- `resDivOf` reads `e_w·gAt(α_w, β_w)/D′(α_w)` at each witnessed place over the factors of `D`
  (`hermOf`'s remainder), in `ℚ[θ]/μ_w`, as a rational (`isRat`), with `m` their common denominator.
- The realization conjunct: a `DPlace` over a listed place has residue `e_p·gAt/D′` at its centre
  (`DPlace.res_fin`); `e_p = k·e_w` (`DOver` at `π`); its centre is the witness's `(α_w, β_w)` under a
  root `θ` of `μ_w` (the residue generator `resgen` and `DOver`); unlisted places carry residue `0`
  (fibre completeness), and so do the places at infinity.
- `degW = 0`, fibre by fibre: over `π ∤ T` the pairs `(θ, w)` give each root `β` of `Yⁿ − T(α)` once,
  and `Σ_β gAt(α, β) = n·c₀(α) = 0` (power sums; `c₀(α) = 0` at roots of `D`); over `π ∣ T` every
  residue is `0`.
- My estimate: 2,000–3,000 lines, within the bridges row with S18's 362.

## M1e build record, part 2: M1-S19 (2026-11-23; branch `m1e-s19`; trust base awaiting sign-off)

**Built and proved:** M1-S19 `resDiv_spec`, amendment C's text verbatim (axioms `propext`,
`Classical.choice`, `Quot.sound`), with M1-D22's `resDivOf`. 14 files `Risch/AlgC/M1/ResDiv*.lean`,
1,568 lines. With S18's 362, the bridges row comes to about 1,930 lines, inside its calibrated 1,600–5,000
(plus the residue theorem's 300–800 raw lines, signed off with amendment C).

- **`resDivOf`** (a producer; body unpinned, signature pinned): the support is `fibreOf F C π` over
  `factorQ` of `D` (`hermOf`'s remainder denominator), with the fibre at infinity. At a place `w` it
  reads `e_w·gAt(α_w, β_w)·t(α_w)` in `ℚ[θ]/μ_w` (`t` the Hermite Bézout coefficient, so
  `t(α) = 1/D′(α)` at a root of `D`), as its constant coefficient. `m` is the common denominator, and
  `mD` is `m·q_w`, with `0` at infinity.
- **The realization conjunct** (`resDiv_forall`), by cases on `P`:
  - **Over a listed place:** `res_listed`. The centre of `p` is the witness's point under a root `θ`
    of `μ_w` (`exists_theta`, through the residue generator and `DOver`). Then `e_p = k·e_w` (`π(x)`
    is a simple root), `res_p = e_p·gAt/D′(α)` (`DPlace.res_fin`), and the reading is exact on `S₁`
    (`roots_of_res_rat`, `rat_val`).
  - **Over an unlisted finite place:** residue `0`. A root of `D` would put a factor `π` in the prime,
    and `fibreOf F C π` lists it (`fibre_complete_of_basis`).
  - **Over an infinite place:** residue `0` (`res_upper_inf`), and the multiplicity there is `0`.
- **`degW = 0`** (`degW_resDivOf`, in a realization over `ℚ̄`, `exists_algReal`), fibre by fibre
  (`fibre_res_sum`):
  - **Over `π ∣ T`:** every point has `β = 0`, and `c₀(α) = 0` (`c0_root`: `c₀/D` is a derivative).
  - **Over `π ∤ T`:** the pairs `(w, θ)` map onto the `n·deg π` points (`exists_witness_of_point`:
    a place at each point, M1-S18, fibre completeness, `exists_theta`). `fibre_sum` bounds their
    number by `n·deg π`, so every `e_w = 1` and the map is a bijection. Then the sum is
    `Σ_α t(α)·Σ_β gAt(α, β) = 0`: the power sums vanish (`sum_nthRoots_pow`) and `c₀(α) = 0`.
- **No exceptions** (no `maxHeartbeats`, no `sorry`).

**Tests and controls.** `Test/Adr54ResDiv.lean` (rc 0, 3.2 s, 4.38 GB) runs `resDivOf` on `S₁`
inputs on `y² = x³ + 1` and `y³ = x⁴ + 1`. Its guards check the four checkable conjuncts (`m ≥ 1`,
`checkSuppP`, `checkMults`, `degW = 0`) and the multiplicities place by place, with their signs:
- `y/(x − 2)`: `±3`;
- `y/(3x(x − 2))`: `m = 6`, `∓1`, `±3`;
- a double pole `y/(x − 2)²`: `±2`;
- a branch fibre: all `0`;
- a degree-2 place with residue `−1` on the trigonal curve;
- an irrational `x` over `x² − 4x − 4` with residues `±1` (the input built for it).

A flipped guard is refused (checked).

**Mutation table** (`notes/decisions/0054-mutants-m1e-s19.json`, `--strict-listings`): 12 mutants of
`resDivOf`; 10 caught by `#guard`, 2 argued equivalent, exit 0.
- **M3** (the ramification index dropped) is equivalent on `S₁`: every unramified `e_w = 1`, and
  branch places read `0`.
- **M5** (the `y⁰` term dropped) is equivalent: `c₀(α) = 0` at every listed root (`c0_root`).
- The first runs left M4, M10 and M12 unexplained. The sign-pinned, scaled, degree-2 and irrational-`x`
  guards above catch them.

**Trust base, for the lead's sign-off** (changed on `m1e-s19`, not merged):
- `Test/Adr54Statements.lean` pins `resDiv_spec` (amendment C's text) and `resDivOf`'s signature.
- `scripts/test_adr54_statements.py` has 5 new perturbations: no `hlen`, no `1 ≤ m`, no `degW = 0`,
  no index `k`, `resDivOf` without `F`. Result: `negative control passed (2 positive, 49 negative
  controls)`.
- `notes/lemma-map.md` gets row RISCH-0054-4.

**Commands run:**
- `lake build`: exit 0 (4,994 jobs).
- `check_imports.py`: passed (998 files).
- `check_axioms.sh`: passed (26,409 declarations).
- `check_lemma_map.py`: passed.
- `preflight.sh`: passed.
- `test_adr54_statements.py`: passed (49 negative controls).
- `mutate_common.py` on the S19 spec: exit 0.

**The lead's sign-off of part 2 (2026-11-23), verbatim:**

> Signed off: Test/Adr54Statements.lean (resDiv_spec and resDivOf's
> signature), scripts/test_adr54_statements.py (the 5 new
> perturbations), lemma-map row RISCH-0054-4. Run gate_merge.sh
> m1e-s19. Then start M1f on a branch off m1e-s19 (don't wait for the
> gate): the torsion decision on S1b per ADR 0054 (the fixed-rule
> basePt; the prime search with pInt/pUnit/leftInvP; ordRed and
> ordRed_sound; the disc argument), discharging the M20 debt (remove the
> stub, confirm the proof breaks under the mutant, then #guard the real
> ordRed). Stop for trust-base sign-off before its gate.

**The gate:** `scripts/ci_local/gate_merge.sh m1e-s19` passed in 0h38m11s on the merge `69a616e4`,
record `notes/ci-runs/69a616e46fd1ad976d78c91dd2e4ca0d212d235f.md` (pushed as `e0ec78d6`). M1e is
complete on main.

## M1f build record (2026-11-23; branch `m1f`; trust base awaiting sign-off)

**The lead's direction (2026-11-23), verbatim:**

> The targeted review of M1f is starting (covering hsep and SepRed, the
> restated closure, ordFuel_bound, and ordRed_sound/complete's
> statements). Record unram_rows_of_coeff's ~25 duplicated lines with
> the known debt. Prepare, but don't commit to main, the trust-base
> items (the statement-check pins for ordRed_sound, ordRed_complete,
> ordFuel_bound; the lemma-map row; M20 moved from required to caught,
> with the harness re-run) and the ADR's status text, so they're ready
> for my sign-off once the review is in.

**Built (all proved, no `sorry`; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`):**

- M1-D23 `iroot`, `ratRoot`, `basePt` and M1-D3ᵇ `S1b`, `ordFuel` (Appendix A texts; `2ffadd17`);
  `basePt_sound` (review L-1; `1d984458`).
- M1-S12ᵇ `torsion_iff_red_b` by route (b) (item 5): 54 G5 lemmas get `_of` versions on
  `SuppFacts`/`BasisFacts` (`0304bff0`, `76363726`, `fd5248ec`), the signed-off G5 statements kept as
  wrappers. Certificate-level statements restated rather than wrapped: `checkK5Rest`,
  `discRank5Rest`, `exists_checkK5Rest`, `checkK5_sound_of`, `kprime5_of`, `checkPrin_complete_of`,
  `WitnessExtF`, `WitnessExtP` (in the targeted review). Size: 1,698 lines added, 244 deleted.
- M1-S23ᵇ `primeOfB_spec`, `polyInt_of_witBound` (item 4) and `sepRed_of_sepBound` (item 6)
  (`e30b07b7`); item 6 as corrected (`SepRed`'s third clause, `f256b79d`).
- Item 7 `ordFuel_bound` (`f3689cc0`; `torsion_of_frob_count` in G5 and a count of codes).
- M1-D10 `ordRed`'s engine, the fixed-denominator linear system over `ZMod p`
  (`OrdRedComp.lean`; `c2049cf0`, with the build fix `32ed21f3`), and both of its statements on the
  real body, each identical to amendment E's text (checked by script against
  `~/scratch/adr54/amendE/AppADraftNs.lean`):
  - M1-S10s `ordRed_sound` (`89cea686`): the rows give the local orders of `b/q̄` at every point
    (branch and non-branch points, `∞` by the weights); degree 0 gives equality (`prinK_of_ge`).
    It needs the geometry of reduction under `hint` and `hsep` (`OrdRedGeo*.lean`, `OrdRedVal.lean`).
  - M1-S10 `ordRed_complete` (`a6185bf6`, `6253269a`): `ordFuel_bound` gives `N ≤ ordFuel` with
    `N·D̄` principal over `𝓀[𝕂]`. `solvable_of_linEq` turns that into a nonzero solution over
    `ZMod p`:
    - `q̄` clears `N·D̄` at every affine point (`dom_aff`), so `q′ ∣ q̄·b′` (G5's C4a′,
      `dvd_of_ordK_ge`);
    - `b := q̄·b′/q′` lies on the unknowns (`weight_le_of_ordK_inf`);
    - `b` satisfies every row over `𝓀[𝕂]`: unramified rows at the roots of `μ̄`, which is separable
      (`musep_red`, from `red_inj` and `pt_root_injective_of`); ramified rows by
      `dvd_of_ordK_branch` at the roots of `π̄` (`ram_pt`, `pow_dvd_of_roots`);
    - rank invariance (`exists_ne_zero_of_map`: a left inverse over `ZMod p` maps) and
      `kernel_spec`'s spanning half finish.
  - Engine size: about 3,560 lines plus `ordFuel_bound`'s 331, inside the plan's
    2,400–4,200 + bound. No stop trigger fired.
- **The M20 debt, discharged.** `ordRed_sound` is proved on the real body. With `ordRed`'s body
  replaced by `some 1` (a temporary edit, restored), the build up to `OrdRedFib` fails only in
  `ordRed_sound`'s proof (`OrdRedFib.lean:266`, a failed rewrite). `Test/M1OrdRed.lean` (`c75826cb`)
  `#guard`s the real `ordRed` on `y² = x³ + 1`:
  - `(−1, 0) − ∞` has order 2 at `p = 5, 7, 11`;
  - `(0, ±1) − ∞` and `(0, 1) − (0, −1)` have order 3;
  - `div x` and `div (x + 1)` have order 1;
  - negative controls: fuel below the order, and a divisor of nonzero degree, answer `none`; a
    deliberately wrong guard (order 4) is rejected.

  It runs in 3.9 s with a 4.4 GB peak.

**Trust-base items prepared for sign-off (on `m1f`, not on `main`):**

- `Test/Adr54Statements.lean` pins M1-S10s `ordRed_sound`, M1-S10 `ordRed_complete` and item 7's
  `ordFuel_bound` verbatim, each with `type_of%` `rfl` and `#same_binders`. `ordFuel_bound`'s
  `rfl` is taken at a shared universe variable, since both constants are universe-polymorphic in
  `K`.
- Also proposed, beyond the three named: the bodies of `SepRed` (item 6 as corrected) and
  `ordFuel` are pinned, since the pinned statements depend on them. `ordRed`'s body is a producer
  and is not pinned, but three R2 guards check it: order 2, order 3, and `none` on too little fuel.
- The file compiles in 3.3 s with a 4.5 GB peak.
- `scripts/test_adr54_statements.py`: 13 new perturbations, listed below. Result: `Adr54Statements negative control passed (2 positive, 62 negative
  controls; 64 compiles, 2 at a time)`, exit 0.
  - `ordRed_sound` without `hsep`, without degree 0, and with `N • redDiv` read as `redDiv`;
  - `ordRed_complete` without the fuel bound, and without `hint`;
  - `ordFuel_bound` without `N ≤ ordFuel`, without Frobenius stability, and with `K` explicit (a
    binder kind);
  - `SepRed` with the pre-correction clause (`π̄ ∣ f̄`), and without separability;
  - `ordFuel` without its `+ 1`;
  - two flipped `ordRed` guards, one of them M20's value.
- `notes/lemma-map.md`, row RISCH-0054-5 (`check_lemma_map.py`, full, passed: 326 proved rows, 905 signed-off
  statements, 0 warnings).
- **M20 moved from required to caught.** Per the harness's rule 10, a built stage's mutant is
  re-targeted at the library file:
  - The new spec is `notes/decisions/0054-mutants-M1f.json`. Its draft is
    `Risch/AlgC/M1/OrdRedComp.lean` and its tests are `Test/M1OrdRed.lean`.
  - M20 is removed from `notes/decisions/0054-mutants.json` (its `required` listing and its
    mutant). That v3 single-file spec no longer runs against the built repository: re-run now,
    its BASE stops with 79 errors (exit 2), the redeclaration rule 10 describes. It stays as the
    record of the v3 table.
  - `python3 scripts/mutate_common.py notes/decisions/0054-mutants-M1f.json --root .
    --strict-listings`:

    ```
    BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.8 s, peak 5146 MB)
    M20 ordRed := some 1 (review H-2; was required by ordRed_sound until M1f): 11 #guard failures, 0 other errors -> caught
    summary: 1 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [] ...
    exit 0
    ```

**Builds:** each code commit ran after a green full `lake build` (the last: 5016 jobs, exit 0, no
`error` lines). The exception is `c2049cf0`, whose build failed (the name `evθ` clashed); it was
fixed by `32ed21f3`.

### The M1f review and its resolutions (2026-11-23)

The targeted review (`notes/reviews/2026-11-23-adr54-m1f.md`, REPORT.md verbatim, with its
provenance check) found every statement under review true, proved with the standard axioms and
non-vacuous, and no G5 or GC statement or definition changed. It changed no statement, so the
conditional trust-base sign-off of `0d4df81e` stands (the lead, 2026-11-23).

**The lead's direction (2026-11-23), verbatim:**

> M1f review: copy ~/scratch/review-m1f/REPORT.md into notes/reviews/
> with the provenance check. No statement changed, so the conditional
> trust-base sign-off stands. Before the gate: M-1 make ordRed's search
> lazy (first-hit recursion on N ≤ fuel, stopping at the first solvable
> N), updating ordRed_sound/complete's proofs locally; add a #guard
> running ordRed at fuel = ordFuel on a genus-2 curve at a prime past
> both bounds; note the worst-case order cost in the ADR; grep the repo
> for other strict List.range searches over large bounds and report
> them. M-2 move amendment E's guards (Tests.lean) and ProbeM1f's
> library-side guards into a narrow-import Test/Adr54E.lean; re-target
> 0054-mutants-amendE.json at Risch/AlgC/M1/PrimeB.lean; re-run it with
> --strict-listings and record the table. L-1 add the p = 17,
> fuel = ordFuel guard to Test/M1OrdRed.lean. L-2 record the
> Adr38Statements result and the signature diff against main in the
> ADR. Then gate_merge.sh m1f.

**M-1, the lazy search.**
- `ordRed`'s body is now `ordSearch p C f s m 1 fuel`. `ordSearch N k` tries `N, N + 1, …` for at
  most `k` steps and stops at the first `N` whose system is solvable (`OrdRedComp.lean`).
- Two lemmas specify it: `ordSearch_some` (an answer is solvable and lies in `[N, N + k)`) and
  `ordSearch_isSome` (a solvable `M` in range makes it answer).
- The proofs changed only locally: three lines of `ordRed_sound` (`OrdRedFib.lean`) and the last
  step of `ordRed_complete`. Both statements are unchanged and still pinned.
- `ordRed` is a producer body, so this is not a definition sign-off item (review M-1).
- The M20 check, re-run on the new body: with `ordSearch …` replaced by `some 1`, the build fails in
  `ordRed_sound`'s proof (`OrdRedFib.lean:267`), and the file was restored.
- **Guards at the run's fuel** (`Test/M1OrdRed.lean`), each with the facts that put the prime past
  both bounds (`witBound`, `sepBound`, `goodRed5`):
  - on the genus-2 curve `y² = x⁵ + 1`:
    - `(−1, 0) − ∞` has order 2 at `p = 17` (`ordFuel = 338,724`) and at `p = 101`
      (`ordFuel = 416,404,836`);
    - `(0, ±1) − ∞` has order 5 at `p = 101`;
    - control: fuel 4 answers `none`;
  - L-1: on `y² = x³ + 1` at `p = 17`, `fuel = ordFuel = 38`, with every computable hypothesis.

  At `p = 101` the strict search needed about 10 GB (the review's measurement: 24 bytes per unit of
  fuel). The file now runs in 2.8 s with a 4.4 GB peak. Two deliberately wrong guards are rejected.
- **Worst-case cost.**
  - The lazy search costs one linear system per `N` up to the order of `D̄`. That order divides
    `#J(𝔽_p) ≤ (√p + 1)^{2g}` (Weil), and the system for `N` grows with `N`: the denominator
    exponents and the unknowns grow linearly in `N`.
  - So the worst case, a class of order near `#J(𝔽_p)`, still costs about `p^g` systems of growing
    size. That is inherent to computing the order by testing multiples, and it is no longer
    multiplied by `ordFuel`'s `(n·p^g)^g` materialization.
  - The run's typical case is small orders (torsion of small order on curves over `ℚ`). There the
    cost is a handful of systems.
- **Other strict `List.range` searches** (searched in `Risch/`; reported, not changed):
  - `primeOfB` (`Risch/AlgC/M1/PrimeB.lean:54`) has the same pattern: `(List.range fuel).map …`
    is built before `find?`. Its first hit is usually near `B`, but the list is O(fuel).
  - `searchG5` (`Risch/G5/Defs.lean:294`, G5-D7, signed off) takes `filterMap (stepG5 …)` over
    `List.range (maxP + 1)`, then `.head?`. `filterMap` is strict, so every prime up to `maxP` is
    stepped before the first answer is taken.
  - `searchJac` (`Risch/Jac/Defs.lean:251`) and `searchK` (`Risch/JacK/Defs.lean:308`) run
    `(List.range (maxP + 1)).filter Nat.Prime` first, which builds the list and tests primality up to
    `maxP` before `findSome?`. Then `(List.range (maxK + 1)).map …).find?` (`Jac/Defs.lean:262`)
    and `(List.range bK.maxK).findSome?` (`JacK/Defs.lean:297`) build lists of size `maxK`.
  - `enumProd` (`Risch/G5/CompleteDefs.lean:30`, C5-D1) runs `(List.range K).findSome?`, building a
    list of size `K` (a completeness producer).
  - `isRootOfUnityB` (`Risch/BuildK/Expr.lean:119`) runs `(List.range B).any`, of size `B`.
  - Not searches (full scans by nature, over degree-sized bounds): `Exp/PolyStages.lean:212`
    (`cauchyBoundX`), `Hyp/Defs.lean:168`, `Super/Defs.lean:141`, and the root scans over `p`
    (`Jac/Defs.lean:88`, `Rational/FastRoots.lean:82`, `JacK/Defs.lean:263`).
  - Lazy already: `ordMod` (`Jac/Defs.lean:203`, a `firstZero` recursion with a cap), used by JacK's
    step.

**M-2, amendment E's guards as a committed test.**
- `Test/Adr54E.lean` imports only `Risch.AlgC.M1.PrimeB` and F2's factor system. It holds every
  guard of `~/scratch/adr54/amendE/Tests.lean`, now against the library's names, and the review's
  `ProbeM1f.lean` library-side guards: the collision's honest control `149`, and the non-vacuity
  block's computable hypotheses at `p = 17`. Its `ordRed` line is in `Test/M1OrdRed.lean`, since
  importing the order search would bring in a module downstream of `PrimeB`.
- It compiles in 2.9 s with a 4.4 GB peak.
- `notes/decisions/0054-mutants-amendE.json` now targets `Risch/AlgC/M1/PrimeB.lean`, with tests
  `Test/Adr54E.lean` (harness rule 10). `python3 scripts/mutate_common.py
  notes/decisions/0054-mutants-amendE.json --root . --strict-listings`:

  ```
  proofs sorried (rule 12): 8; kept: []
  BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.9 s, peak 5142 MB)
  E1 primeOKB: pUnit y₀ dropped: 0 #guard failures, 0 other errors -> survives (equivalent: …)
  E2 primeOKB: pInt x₀ dropped: 1 #guard failures, 0 other errors -> caught
  E3 primeOKB: goodRed5 dropped: 4 #guard failures, 0 other errors -> caught
  E4 primeOKB: left inverses not checked: 4 #guard failures, 0 other errors -> caught
  E5 primeOfB: the search starts at B: 1 #guard failures, 0 other errors -> caught
  E6 taylorInv: the transpose: 4 #guard failures, 0 other errors -> caught
  E7 primeOKB: d = g not checked: 2 #guard failures, 0 other errors -> caught
  E8 sepBound: the Bézout pair for P, P′ dropped: 2 #guard failures, 0 other errors -> caught
  E9 sepBound: the Bézout pairs for π, f dropped: 2 #guard failures, 0 other errors -> caught
  E10 sepBound: the fibre polynomials dropped: 2 #guard failures, 0 other errors -> caught
  summary: 9 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [] …
  exit 0
  ```

  This is the same verdict as the scratch-draft table (9 caught, 1 equivalent).
- M20's spec (`0054-mutants-M1f.json`) is updated to the lazy body's pattern: 17 `#guard` failures,
  caught, exit 0.

**L-2, the wrappers unchanged.**
- `lake env lean Test/Adr38Statements.lean` on `m1f`: exit 0, no errors. `python3
  scripts/test_adr38_statements.py`: `Adr38Statements negative control passed (2 positive, 56 negative controls)`, exit 0.
- The signature diff against `main`, with the review's textual scripts (`~/scratch/review-m1f/`),
  is unchanged by M-1 and M-2, which touch neither directory.
  - `sigdiff.py origin/main HEAD` (`785454f5..df847b17`, `theorem`/`lemma` in `Risch/G5`,
    `Risch/GC`): 1,330 → 1,398 declarations, 0 changed, 0 removed.
  - `defdiff.py`: 368 → 371 definitions, 0 changed, 0 removed.
  - Control on `3a0ffb57..7e93f320`: 54 changed signatures, 4 changed definitions (detected).

**Not done:** the gate (`gate_merge.sh m1f`) and its CI record.

## Decisions after the TD-S spike (lead, 2026-11-22), verbatim

The spike's report: `notes/research/2026-11-22-adr54-tds-spike.md` (a copy of
`~/scratch/spike-tds/REPORT.md`). Stop trigger 1 fired ("only route (a)").

> Decisions: (1) milestone 1 uses S1b (the base-point fallback);
> record the 12/14 rational-residue coverage and the two y² = ±x³ − 1
> entries as awaiting route (a). (2) Route (a) scheduled after K0, its
> prime choice via the unramified extension of ℚ_q (Hensel in an
> unramified extension), not Chebotarev; re-check against Mathlib's
> unramified-extension support when K0 lands; record the corrected
> estimate (6,000–17,000 after K0; 12,000–32,100 standalone). Then
> start milestone 1's build with the stages for S₁⁰ (no F2, no TD-S),
> in the ADR's order, under its stop triggers; stop for trust-base
> sign-off before each gate.

**Recorded:**

1. **Milestone 1's scope is `S1b`** (M1-D3ᵇ: `S₁` plus the fixed-rule base point `basePt`), and M1f
   builds TD-S by the fallback (d) (2,000–6,000). The headline M1-S20 becomes `CompleteOn S1b integrateM1`.
   - **Coverage** (evaluated in Lean on the 194 distinct corpus curves, `~/scratch/spike-tds/Reach.lean`):
     of the 14 in-scope rational-residue entries, 12 are on curves with a `basePt` (`y² = x³ ± 1`).
   - **Awaiting route (a):** the 2 entries on `y² = x³ − 1` and `y² = −x³ − 1`. Their only affine
     rational points are branch points, so no rational base-point rule reaches them.
   - `S₁⁰` (84 residue-free entries in scope) needs no TD-S and is unaffected.
2. **Route (a) is scheduled after ADR 0052's K0** (the `K`-generic divisor stack). Its prime choice
   (step a2) goes through the unramified extension `ℚ_q`, `q = pⁿ`, with Hensel's lemma there, not
   through Chebotarev or Schur for Kummer fields.
   - **Corrected estimate:** 6,000–17,000 after K0; 12,000–32,100 standalone. The §Stages row
     "route (a) 6,000–15,000" counted only T5 and is superseded. The route (a) total becomes
     29,290–78,100 after K0 (35,290–93,200 standalone); the fallback total 25,290–67,100 is
     unchanged.
   - **How the `ℚ_q` choice moves the figures** (spike table, steps a2 and a3′): it removes Schur's
     theorem from a2 (1,000–3,000 raw at 2×), and moves a3′'s retyping from `ℤ_p` (1,500–4,000 raw)
     to the integers of `ℚ_q` (3,000–8,000 raw, which adds the `ℚ_[p]`-specific power-series lemmas,
     39 files). Net, the recorded figures are not exceeded; they will be re-estimated at K0.
   - **Re-check when K0 lands:** Mathlib's support for unramified extensions of `ℚ_p`. Seen today
     on the pinned Mathlib (a file listing only, not checked further): `RingTheory/WittVector/`
     (`DiscreteValuationRing.lean`, `Complete.lean`, `Frobenius.lean`, so `W(𝔽_q)` as a candidate
     ring of integers), `RingTheory/Unramified/` and `NumberTheory/RamificationInertia/Unramified.lean`.
     No named unramified extension `ℚ_q` of `ℚ_[p]` and no Hensel lemma for it were confirmed.
3. **Next:** milestone 1's build, stages for `S₁⁰` only (no F2, no TD-S), in §Stages' order (P1, P2,
   P3, P4, P5, then `integrateM10` with M1-S20⁰), under the stop triggers. Stop for trust-base
   sign-off before each gate.

## Changes in v3 (the re-review)

| finding | v3 |
|---|---|
| M-1 | M1-S24s `lin_sol_derivP`: the run's concrete antiderivative (`antiderOf (gcertOf inp) cs`, plus `g₀`'s rational integral `ratAnti inp`, M1-D25) differentiates to `R.gVal`, through `checkHerm`, `checkLP` on the run's `D∞`, `checkLinG` and `lin = .sol cs`. A failure-site row; checklist item 4 now requires a lemma about the run's actual output on every answer branch |
| L-1 | The `C_bad` guard (`y³ = x⁴ + x³`: a support passing every other check on a curve outside the scope; the re-review's probe, verbatim) is a permanent forgery. M12 is now caught; its `required` listing is dropped |
| L-2 | Under `S1b`, the prime search also requires `pInt p x₀`, `pUnit p y₀` and the `leftInvP` Taylor conditions at `basePt inp.C` (all decidable from the input), and G5's `exists_good_prime5` (with the computed point) replaces M1-S23 (D5) |
| L-3 | Run step 4: `r dx`, not `r`, is regular at every finite place (`r = y/(x+1)` on `y² = x³ + 1` is a residue-free remainder with a simple pole of `r`), so `gcertOf` does not assume an integral `r`. Both totals: fallback 25,290–67,100, route (a) 29,290–76,100 |
| note | M1-S22's proof route is the re-review's automorphism argument (`σ : y ↦ ζy` fixes a totally ramified `P`; `(1 − ζⁱ)·res_P = 0`) |

## Changes in draft v2

Every finding is resolved. The resolutions table, finding by finding, is in the review note.
In brief:

| finding | v2 |
|---|---|
| H-1 | Signed-off checkers unchanged. New entry points `checkSuppP`, `checkLP`, `checkPrinP` on the closed-form bases, with computed constants checked by (c0)–(c1) (`checkC01`). Soundness M1-S16, M1-S17 through M1-S4/S4b. M1-S5, S11, S14 restated. Non-vacuity guarded (`checkSuppP C_pic …`). The vacuous-unit forgery and the `(x) = −3∞` forgery are permanent controls (mutant M14 caught) |
| H-2 | M1-S10s `ordRed_sound` (with `checkSuppP`, `checkMults`, `degW = 0`); M1-S10 restated likewise; bridges M1-S18 `dplace_over`, M1-S19 `resDiv_spec`; mutant M20 `ordRed := some 1` (`required` by `ordRed_sound` until M1f) |
| M-1 | `biInf` (`wⁱ/t^⌊i·r/n⌋`), `mcInf`, M1-S4b `biInf_max`, decided now; (c0)–(c1) pass up to `n = 9` |
| M-2 | The `y⁰` split (`upper`, `g0Val`), M1-S21, M1-S22; `R(Z)` on `upper inp`; `resPolyQ` for `g₀`; `dx/(x+1)` an end-to-end test |
| M-3 | TD-S spike before M1a; fallback `basePt` / `S1b`; first milestone `S₁⁰` (`ResidueFree`, `resZero`, `integrateM10`, M1-S20⁰), plus M1-S24 (the residue-free branch through the entry points) |
| L-1–L-4 | `curveService` computable and guarded; M1-S23 `exists_goodRed5`; `--strict-listings`; estimate with the omitted items, calibrated; Stichtenoth over `ℚ̄`; `zeroInp_den` by the kernel; P2 row |

## Summary

- **Two scopes, two milestones (rule R1).** Both are predicates on the input alone.
  - **`S₁⁰` (M1-D3⁰), the first milestone:** G5's curves `yⁿ = T` with `T` squarefree
    (`superM1`), `den ≠ 0`, and `ResidueFree` (every residue of `g dx` is `0`, in every
    realization). It needs no F2, no TD-S and no finite places (review M-3).
  - **`S₁` (M1-D3), the milestone:** `superM1`, `den ≠ 0`, `RationalResidues`.
  - **The fallback `S1b` (M1-D3ᵇ):** used only if the TD-S spike fails. It is `S₁` plus a
    fixed-rule base point computed from the input (`basePt`).
- **The runs (rule R2):** `integrateM10` and `integrateM1`, computable `def`s with no producer
  argument. They are assembled from services (decision 5); each has a Lean producer, a checker,
  soundness and completeness on the scope.
- **The headlines:** M1-S20⁰ `CompleteOn S10 integrateM10` and M1-S20 `CompleteOn S1 integrateM1`.
- **The signed-off checkers are unchanged (review H-1 (a)).** M1 uses new entry points on the
  closed-form integral bases, at the finite places (`powB`) and at infinity (`biInf`). This
  removes Round-2's `n^n` (c4) loop on both sides (M-1). It is a trust-base addition for
  sign-off; nothing signed off accepts more than today.
- **Estimate:** first milestone `S₁⁰` 9,530–24,600 calibrated lines; the rest of `S₁` 11,160–29,700;
  plus F2 (2,600–6,800, its own ADR); plus TD-S. Totals: 25,290–67,100 with the fallback (d),
  29,290–76,100 with route (a). §Stages has the details.

## What exists, what replaces the Python, interface, completeness: the per-piece table

File:line references are on `main` `3cdda071` (2026-11-21).

| piece | exists in Lean (sound, checked) | today's producer (replaced) | interface (decision 5) | completeness statement (new) |
|---|---|---|---|---|
| **P1 irreducibility of `yⁿ − T`** | `checkEis`/`EisW` `GCInt/Defs:149,161`; `irreducible_of_checkEis` `GCInt/Eis:32` (AB-S1); `isEisensteinAt_X_pow_sub` `G5/IntBasis:82` | `prodP.py:815–827`; `prodP.py curve_irr :597`, `emit.py irr_cert` | `curveService : Service Curve EisW (superM1 ·) (abs. irreducible)`, a computable `def` (M1-D6, L-1) | **M1-S1 `checkEis_eisOf`: proved.** M1-S2 (over `ℚ(x)`), M1-S3 (validity decided) |
| **P2 integral bases, both sides** | `checkMaxAt`/`checkMax` `GC/Defs:225,272` (Round-2, (c4) costs `n^k`); `span_eq_integralClosure` `Maximal:962`; `mem_span_of_checkMaxAt` `:946`; `inR_of_regular` `G5/IntBasis:186`; `powB` `GC/Div/Defs:121`. Infinity is M-1's problem, not D2's | `maxcert.py integral_basis` (stops at `k > 8`); `prod.py local_basis` | closed forms `powB`/`mcPow` (finite), `biInf`/`mcInf` (infinity), checked by `checkC01`; entry points `checkSuppP`, `checkLP`, `checkPrinP` | M1-S4 `powB_span`, M1-S4b `biInf_max`, M1-S4c `checkC01_mcPow`/`checkC01_mcInf`; soundness M1-S16 `prinP_sound`, M1-S17 `LP_basis` |
| **P3 places** | `checkPlace`, `FibreW`, `checkFibre` `GC/Places/Defs:107,134,143`; `WSupp`, `checkSupp` `GC/Div/Defs:85,135`; soundness `Places/Fibre:136,235,255`; existence noncomputable, unramified only: `exists_placeW` `WFinal:28`, `exists_fibreW` `WFibre2:95` | `prodP.py places_over :276`, `fibreW_lean :647`, `series_root :264` | `fibreOf F C π` (finite; F2), `fibreInfOf C`; check `checkFibre` on `powB` / `biInf` | M1-S5 `checkFibre_fibreOf`, M1-S6 `checkFibre_fibreInfOf` |
| **P4 the split, Hermite, the rational part** | `checkDeriv`, `HermW`, `checkHerm` `GCInt/Defs:61,86,101`; `checkLinG` `:279`; `lin_sol_deriv` `GIS7:33`, `checkLinG_incons_sound` `Lin:140` (both through `checkCurveG`, so `checkMax`); `Risch/Linear` `solve`/`solve_spec` `Solve:55,76`; `integrateRational` `Rational/Integrate:99`, `integrateRational_sound` `IntegrateSound:190`. No existence for `HermW`, `LCert`, `LinW` | `prodP.py hermite :449`, `wmatrix :436`; `PHelpers.lean solveLin5 :54`, `mkRW :92`; `rr.py` | `upper`; `derivOf`, `hermOf`, `lcOf`, `linOf`, `gcertOf`; check `checkDeriv`, `checkHerm`, `checkLP`, `checkLinG` | M1-S21 `elementary_iff_upper`; M1-S7 `checkHerm_hermOf`; M1-S14 `checkLP_lcOf`; M1-S15 `checkLinG_linOf`; M1-S8 `elementary_iff_of_residueFree`; M1-S24 `linOf_iff`; M1-S24s `lin_sol_derivP` (the `integral` answer) |
| **P5 residues and log parts** | `resFinAt`, `resInfAt`, `readRes`, `isRat` `GCInt5/Defs:51,74,120,132`; `LogTerm`, `checkInv` `:155,173`; `checkPrin_complete` `G5/PrinComplete:556` (classical); `Risch.Poly.resultant` `Rational/Resultant:36`. Trager's step only for `y² = P`: `trager_core` `Jac/Trager:314`. No curve `R(Z)` | `prod5b.py`, `hyp_log_producer.py`, `rr.py` | `resPoly` (on `upper inp`), `resPolyQ` (on `g₀`), then F1's `factorQ`; `prinOf`, `resDivOf`; check `resRational`, `resZero`, `checkPrinP` | M1-S13, M1-S13⁰ (the scopes decided); M1-S22 `res_upper_branch`; M1-S9 `trager_super`; M1-S11 `prinOf_spec`; bridges M1-S18 `dplace_over`, M1-S19 `resDiv_spec` |
| **P6 the torsion decision** | `checkK5`, `checkTor5`, `rischG5` `G5/Defs:237,256,297`; `rischG5_total_enum` `WFinal:81` (classical decoder; **a rational non-Weierstrass base point**); `exists_good_prime5` `GoodPrime:125` (**base point**); `redDiv_torsion` `RiemTorsRed:151`; `nontorsion_red` `CompMath:30`. No `Pic⁰(𝔽_p)` arithmetic, no `L(D)` over `𝔽_p` | `prod5b.py` / `jac_producer.py` | `ordRed p C s m fuel` (search over `𝔽_q`), then `prinOf` on `N·D` | M1-S23 `exists_goodRed5`; M1-S10s `ordRed_sound`; M1-S10 `ordRed_complete`; M1-S12 `torsion_iff_red` (TD-S, research: the spike) |
| **runs** | `CompleteOn`, `AlgResult`, `Holds` `Risch/AlgC/Spec.lean`; F1 `factorQ`, `zcertOf` | the producer arguments of `rischGC`, `rischGC5`, `rischG5` | `integrateM10`, `integrateM1`: computable, no producer argument | M1-S20⁰ `completeOn_M10`, M1-S20 `completeOn_M1` |

Notes on the table:

- **"Capelli" on this scope is Eisenstein.** `T` is squarefree of degree at least 2, so `yⁿ − T` is
  Eisenstein at `π = T` (M1-S1, proved). Full Capelli (Trager p. 38, via Lang p. 221) is needed only
  once squarefreeness is dropped. Stichtenoth Prop. 3.7.3 and Cor. 3.7.4 assume a primitive
  `n`-th root of unity in `K`, which `ℚ` lacks for `n ≥ 3` (review L-4). The ADR uses them over
  `ℚ̄` (as M1-S2 does) and descends: irreducibility over `ℚ̄(x)` implies it over `ℚ(x)`, and
  ramification indices do not change under constant extension.
- **P2 (H-1, M-1).** At finite places, Trager p. 30's basis `yⁱ/dᵢ` has `dᵢ = 1` for squarefree
  `T` (M1-S4, from `inR_of_regular`). At infinity, `x = 1/t`, `y = w/t^E` (`E = ⌈d/n⌉`) gives
  `wⁿ = t^r·T̃(t)` with `r = nE − d ≥ 1` and `T̃(0) ≠ 0`. The local basis at `t = 0` is
  `wⁱ/t^⌊i·r/n⌋` (Trager §2.3 with p. 30's `dᵢ`; M1-S4b). Both structure-constant tables are
  closed forms (`mcDiag`). (c1) checks them, and they are what `checkPrin`'s unit check reads. The
  (c2)–(c5) part of Round-2 (the discriminant, Smith form, `Iᵏ ⊆ pO`) is replaced by the two
  lemmas.
- **P4 (M-2).** Trager p. 74: the operators `Tᵢ` split `g = Σ gᵢ yⁱ`, and `g` is integrable iff each
  summand is. `g₀` is a rational function: the existing rational integrator handles it, and it is
  always elementary (M1-S21). The `y^{≥1}` part goes through diagonal Hermite (App. A, Cases 1–3,
  pp. 75–77), keeping `checkHerm`'s contract.
- **P5 (M-2).** The `y^{≥1}` part has no residues where `ord y ≠ 0`, that is over the roots of `T`
  and at infinity (Trager pp. 62–63; M1-S22). The proof route is the re-review's: such a `P` is
  totally ramified, so `σ : y ↦ ζy` fixes it, and `σ(Gᵢyⁱdx) = ζⁱGᵢyⁱdx` gives
  `(1 − ζⁱ)·res_P = 0` for `1 ≤ i < n`. That needs no Hermite reduction and is not limited to
  simple poles. So `R(Z)` of `upper inp` reads its residues exactly.
  `g₀`'s residues come from `resPolyQ` (Rothstein–Trager). At a place over `x₀` with index `e`,
  `g₀`'s residue is `e·res_{x₀}(g₀ dx)`: zero or rational together with `res_{x₀}`. **The review's
  counterexample** is `g = 1/(x+1)` on `y² = x³ + 1`, where `R(Z)` of the whole `g` reads `1`
  where the residue is `2`. It is now handled entirely by the rational integrator (`log(x+1)`),
  and is an end-to-end test (§5).
- **P6.** Trager p. 67, with prime-to-`p` injectivity (Risch; Dwork and Baldassarri, cited there).
  The run computes `N = ord(D̄)` at an odd good prime (M1-S23 gives one without a base point), then
  tests `N·D` for principality over `ℚ`. Its soundness rests on TD-S (M1-S12), which is research.
  The spike comes first (D5).

## The runs (every sub-problem computed from `inp`)

**`integrateM10` on `S₁⁰` (stage M1⁰):**
1. If `superM1 inp.C` fails or `den = 0`, refuse: `.outOfScope` (true: `¬ S₁⁰`) or
   `.zeroDenominator`. On `superM1`, `Valid` holds by M1-S3.
2. If `resZero inp` fails (both residue polynomials must be monomials in `Z`), refuse
   `.outOfScope`. That is true by M1-S13⁰.
3. Everything below is computed on `red inp` (amendment A item 4). Integrate its `g₀` by `ratAnti
   (red inp)`: the rational part `H₀ + ∫P₀` of its Hermite decomposition (`decompose`; the rational
   part of `integrateRational`). Its log part vanishes on `resPolyQ`'s monomial condition, so the
   integral is rational.
4. For the `y^{≥1}` part: Hermite (`derivOf`, `hermOf`) gives `h′ + r`. With all residues `0`,
   `r dx` (not `r`) is regular at every finite place, and an antiderivative is regular there, so
   the support of `D∞` is `⟨[], fibreInfOf C⟩`. (On `y² = x³ + 1`, `r = y/(x+1)` is residue-free
   with `ord_P r = −1` at the branch place over `−1`; `gcertOf` does not assume `r` integral.)
   Then `D∞` (`dInf`, existing), `L(D∞)` (`lcOf`, checked by `checkLP`) and the linear system
   (`linOf`).
5. A solution `cs` gives `integral` with `v = ratAnti (red inp) + antiderOf (gcertOf (red inp)) cs`
   (`μ = X`, `ρ = 0`, no logs), which differentiates to `g` by M1-S24s at `red inp` (with
   `S10 (red inp) ↔ S10 inp` and `gVal_red`). An inconsistency gives `notElementary` (M1-S24, M1-S8,
   M1-S21).

**`integrateM1` on `S₁` (stage M1g):** steps 1 and 3–5 as above, except:
- step 2 refuses only if `resRational` fails (M1-S13);
- for nonzero residues of the `y^{≥1}` part:
  1. form the residue divisor (`resDivOf`; places by P3 with F2; correct by M1-S18 and M1-S19);
  2. take an odd good prime (M1-S23);
  3. compute `N = ordRed …` (M1-S10s, M1-S10);
  4. run `prinOf` on `N·D` (M1-S11). Its answer `some pc` gives the log term `(1/(mN))·log u`,
     and the rest goes through steps 4–5. Its answer `none` gives `notElementary` (M1-S9,
     M1-S12).

## Decisions proposed

- **D1. The scopes `S₁⁰`, `S₁` (and `S1b` only as the fallback), as stated.**
  - The residue clauses are semantic, and the runs decide them (M1-S13⁰, M1-S13), as
    `.outOfScope`'s meaning `¬ S` requires.
  - The lead's wording for `S₁⁰` is "R(Z) a monomial: all residues zero". The draft states the
    semantic clause `ResidueFree` and proves it decided by `resZero` (both residue polynomials
    monomials). That way the scope does not rest on the correctness of a computed `R(Z)`.
- **D2. Closed-form bases through new entry points; the signed-off checkers unchanged** (review
  H-1 (a), M-1). `checkSuppP`, `checkLP` and `checkPrinP` (M1-D18) copy `checkSupp`'s, `checkL`'s
  and `checkPrin`'s bodies verbatim, with two changes:
  - `B = powB C.n`, `Bi = biInf C`;
  - `checkMax`/`checkMaxAt` replaced by `superM1 C` and (c0)–(c1) on the computed `mcPow`/`mcInf`.

  Soundness: M1-S16 and M1-S17, through the span equality (M1-S4) and (c0)–(c1) (corrected by
  amendment A: M1-S4b is not needed).
  Their proofs refactor the existing soundness proofs to take `hspan` in place of
  `checkMax … = true`. That is a proof refactor, not a change to any signed-off statement or
  checker. This is a trust-base addition: sign-off.
- **D3. Places over `π` coprime to `T`:** wait for F2 (recommended). `S₁⁰` does not need them.
- **D4. Services, one per piece**, each a `Service` (M1-D4), computable and `#guard`ed (R2).
  `curveService` is the template.
- **D5. TD-S: a spike first, then a route** (review M-3).
  - **Spike (stage M1-TD, before M1a, 1.5 days):** a paper proof with its exact Lean dependencies
    for each route, reported to the lead.
    - (a) G5's argument with a base point over `ℚ_p` or a number field. This needs `Divisor`,
      `PrincipalRel` and `exists_reduced` over that field: the scoping report's T5, 6,000–15,000.
    - (b) Torsion-freeness of the kernel of reduction (the formal-group fact behind Coleman's
      Lemma 3.2, p. 131, which is a statement about `λ`; the review corrected v1's description).
      This needs the Jacobian's formal group, which Mathlib lacks.
    - (c) Trager's own method (p. 67): prime-to-`p` injectivity at two primes.
  - **Fallback:** `S1b = S₁ ∧ basePt` (M1-D23). Under it, the run's prime search also requires,
    at `(x₀, y₀) = basePt inp.C`, `pInt p x₀`, `pUnit p y₀` and the `leftInvP` Taylor conditions
    (all decidable from the input), and G5's `exists_good_prime5`, with the computed point,
    replaces M1-S23 (the re-review's L-2). The point is computed by a fixed rule from the
    input (rule 9c), so it is not a supplied witness, and G5's argument applies. Guards:
    `y² = x³ + 1` gives `(0, 1)`; `y² = x³ + 7` gives none; genus 0 skips `T(x₀) = 0`.

## Definitions for sign-off (Lean text in Appendix A)

| id | name | what |
|---|---|---|
| M1-D1 | `sqfreeQ`, `superM1` | G5's curves with `T` squarefree |
| M1-D2, D3 | `RationalResidues`, `S1` | `S₁` |
| M1-D2⁰, D3⁰ | `ResidueFree`, `S10` | `S₁⁰` (review M-3) |
| M1-D3ᵇ | `S1b` | the fallback scope (D5) |
| M1-D4 | `Service` | decision 5's interface |
| M1-D5, D6 | `eisOf`, `curveService` | P1's producer and computable instance |
| M1-D7a | `checkC01` | Round-2's (c0)–(c1), verbatim |
| M1-D7b–d | `pshift`, `uvec`, `mcDiag`, `infA`, `biInf`, `mcPow`, `mcInf` | the closed-form bases and constants |
| M1-D18a–c | `checkSuppP`, `checkLP`, `checkPrinP` | the entry points (H-1 (a)) |
| M1-D8, D9 | `fibreOf`, `fibreInfOf` | fibre producers (stubs) |
| M1-D19 | `upper`, `g0Val` | the `y⁰` split (M-2) |
| M1-D11, D12 | `derivOf`, `hermOf` | derivative matrix, diagonal Hermite (stubs) |
| M1-D16, D17, D24 | `lcOf`, `linOf`, `gcertOf` | `L(D)`, the linear system, the run's GI certificate (stubs) |
| M1-D25 | `antiderOf`, `ratAnti` | the run's concrete antiderivatives (stubs) |
| M1-D14, D14b, D15 | `resPoly`, `resPolyQ`, `resRational`, `isMonoZ`, `resZero` | residue polynomials (stubs) and the residue clauses decided |
| M1-D13 | `prinOf` | principality over `ℚ` (stub) |
| M1-D21, D22 | `embR`, `DOver`, `resDivOf` | the bridges' objects (stubs except `DOver`) |
| M1-D10 | `ordRed` | order of `D̄` at `p` (stub) |
| M1-D23 | `iroot`, `ratRoot`, `basePt` | the fixed-rule base point |
| M1-D20⁰, D20 | `integrateM10`, `integrateM1` | the runs (placeholders, refuted as complete in Appendix B) |

Plus `ordFuel`, an untrusted bound (an overestimate is harmless given M1-S10s).

## Statements for sign-off (Appendix A)

| id | name | stage | status |
|---|---|---|---|
| M1-S1 | `checkEis_eisOf` | M1⁰ | **proved** |
| M1-S2, S3 | `irreducible_of_checkEis'`, `valid_of_superM1` | M1⁰ | `sorry` |
| M1-S4, S4b, S4c | `powB_span`, `biInf_max`, `checkC01_mcPow`, `checkC01_mcInf` | M1⁰ | `sorry` |
| M1-S16, S17 | `prinP_sound`, `LP_basis` | M1⁰ | `sorry` |
| M1-S6 | `checkFibre_fibreInfOf` | M1⁰ | `sorry` |
| M1-S21 | `elementary_iff_upper` | M1⁰ | `sorry` |
| M1-S7, S8, S14, S15, S24, S24s | `checkHerm_hermOf`, `elementary_iff_of_residueFree`, `checkLP_lcOf`, `checkLinG_linOf`, `linOf_iff`, `lin_sol_derivP` | M1⁰ | `sorry` |
| M1-S13⁰ | `resZero_iff` | M1⁰ | `sorry` |
| M1-S20⁰ | `completeOn_M10` | M1⁰ | `sorry` |
| M1-S5, S5c, amendment B | `checkFibre_fibreOf`, `fibreOf_places`, `fibreOf_π` | M1c | **proved** (branch `m1c`) |
| M1-S13, S22, S9, S11 | `resRational_iff`, `res_upper_branch`, `trager_super`, `prinOf_spec` | M1e | `sorry` |
| M1-S18, S19 | `dplace_over`, `resDiv_spec` | M1e | `sorry` |
| M1-S23, S10s, S10 | `exists_goodRed5`, `ordRed_sound`, `ordRed_complete` | M1f | `sorry` |
| M1-S12 | `torsion_iff_red` (TD-S) | M1-TD, M1f | `sorry` (research, D5) |
| M1-S20 | `completeOn_M1` | M1g | `sorry` |

## Sources read (printed page numbers)

- **Stichtenoth**, *Algebraic Function Fields and Codes*, 2nd ed., Prop. 3.7.3 and Cor. 3.7.4
  (pp. 122–123). Used over `ℚ̄` (their root-of-unity hypothesis) and descended.
- **Trager**, thesis (1984):
  - p. 29 (§2.3, infinity); pp. 30–31 (radical integral basis, `Tᵢ`);
  - pp. 38–39 (binomials, Capelli via Lang p. 221);
  - pp. 51–58 (log part, residues, `R(Z)`); pp. 59–63 (divisors as ideals; no residues at branch
    places for the summands `G·Yʲ`, `j ≥ 1`);
  - pp. 64–66 (principal-divisor test, good reduction); p. 67 (torsion under reduction, two
    primes); pp. 68–70 (reduction algorithms);
  - App. A, pp. 73–77 (diagonal Hermite, Cases 1–3).
- **Hess**, Thm 5.1 (p. 431).
- **Coleman**, Annals 1985, Lemma 3.2 (p. 131): a statement about `λ` on residue classes. Its proof
  reduces to the kernel of reduction, "a well-known result on the logarithm of a formal group". v1
  misdescribed it (review M-3 (a)).
- **Not re-read:** Silverman AEC IV.6.1, VII.3.1, VII.3.5 (via ADR 0027); Lang's *Algebra* p. 221,
  via Trager p. 38: **unverified** here.

## Stages, timeboxes, stop triggers

Calibration follows ADR 0052's table: raw author figures, then a factor. 0.85 is used for a port or
a direct paper algorithm with an existing checker. 2× is used for a bridge, a new completeness
proof with no template, or a refactor across signed-off proofs. F1 came in at 4,070 lines against
3,500–8,000 calibrated.

| stage | content | statements | raw | factor | calibrated |
|---|---|---|---|---|---|
| **M1-TD** | TD-S feasibility spike (routes (a)–(c), exact Lean dependencies); no library code | — | ≤ 500 (prototype) | — | 1.5 days |
| **M1⁰** P1 | irreducibility, validity | S1 (done), S2, S3 | 150–400 | 0.85 | 130–340 |
| M1⁰ P2 | `powB_span`, `biInf_max` | S4, S4b | 500–1,300 | 0.85 | 430–1,100 |
| M1⁰ P2 | (c0)–(c1) on the closed forms | S4c | 200–500 | 0.85 | 170–430 |
| M1⁰ P2 | entry-point soundness through the span (refactor of `prin_sound`, `L_basis`, their `checkSupp_spec` consumers) | S16, S17 | 600–1,500 | 2× | 1,200–3,000 |
| M1⁰ P3 | fibre at infinity | S6 | 500–1,200 | 0.85 | 430–1,000 |
| M1⁰ P4 | Hermite (Trager App. A) | S7 | 1,500–4,000 | 0.85 | 1,300–3,400 |
| M1⁰ P4 | `L(D)` completeness (none exists for `checkL`) | S14 | 1,000–2,500 | 2× | 2,000–5,000 |
| M1⁰ P4 | linear system | S15 | 200–500 | 0.85 | 170–430 |
| M1⁰ P4 | split, residue-free decision, the branch through the entry points | S21, S8, S24, S24s | 600–1,800 | 2× | 1,200–3,600 |
| M1⁰ P5 | `resPolyQ`, `resPoly`, `resZero` decided (incl. `R(Z) ≠ 0` and `DPlace`s at ramified places) | S13⁰ | 1,000–2,500 | 2× | 2,000–5,000 |
| M1⁰ | `integrateM10`, headline, statement check | S20⁰ | 600–1,500 | 0.85 | 500–1,300 |
| **M1⁰ total** | | | | | **9,530–24,600** |
| F2 | factorization over `ℚ(α)` with completeness (ADR 0052's F2; its own ADR) | — | 3,000–8,000 | 0.85 | 2,600–6,800 (superseded: 5,820–14,380, ADR 0056 v2) |
| M1c | finite fibres (ramified closed form; unramified by F2) | S5, S5c | 800–2,000 (amendment B: 2,200–4,750) | 0.85 | 700–1,700 (amendment B: 1,870–4,040) |
| M1e | `resRational` decided | S13 | 500–1,500 | 0.85 | 430–1,300 |
| M1e | no residues at branch places | S22 | 300–900 | 0.85 | 260–770 |
| M1e | Trager's step (generalizing `trager_core`) | S9 | 1,500–5,000 | 0.85 | 1,300–4,300 |
| M1e | principality decision | S11 | 1,000–2,500 | 0.85 | 850–2,100 |
| M1e | bridges | S18, S19 | 800–2,500 | 2× | 1,600–5,000 |
| M1f | good primes | S23 | 200–500 | 0.85 | 170–430 |
| M1f | `ordRed` over `𝔽_q` (`L(D)` over `𝔽_p`), sound and complete | S10s, S10 | 2,500–6,000 | 2× | 5,000–12,000 |
| M1f | TD-S by the spike's route: fallback (d) / route (a) | S12 | 1,000–3,000 / 6,000–15,000 | 2× / T5 | 2,000–6,000 / 6,000–15,000 (superseded: 6,000–17,000 after K0, 12,000–32,100 standalone; §Decisions after the TD-S spike) |
| M1g | `integrateM1`, headline, statement check | S20 | 1,000–2,500 | 0.85 | 850–2,100 |
| **M1 after M1⁰** (excl. F2, TD-S) | | | | | **11,160–29,700** (amendment B: 12,330–32,040) |
| **total, TD-S fallback (d)** (M1⁰ + rest + F2 + fallback) | | | | | **25,290–67,100** (with ADR 0056's F2: 28,510–74,680; with amendment B's M1c: 29,680–77,020) |
| **total, TD-S route (a)** (M1⁰ + rest + F2 + route (a)) | | | | | **29,290–76,100** (superseded: 29,290–78,100 after K0; with ADR 0056's F2: 32,510–83,680, after K0 32,510–85,680; with amendment B's M1c: 33,680–86,020, after K0 33,680–88,020) |

The total is above v1's 15,050–42,000. That is the omitted items (L-4): F2, the closed form at
infinity, the split, the bridges, TD-S. It is also above the scoping report's 15,000–35,000 for the
milestone, which excluded F2 and TD-S's base change.

**Order:** M1-TD (spike; report) → M1⁰ (land `S₁⁰`: gate merge, statement check) → F2 (own ADR) → M1c
→ M1e → M1f → M1g.

**Stop triggers** (stop and report to the lead):
1. **The TD-S spike** finds no route within its timebox, or only route (a). Then report with the
   fallback (d) and route (a)'s base-change dependency (T5, 6,000–15,000) named.
2. Trager's step (M1-S9) needs a hypothesis that is not on the input, or overruns 2× its
   calibrated figure.
3. D2 (the entry points) is rejected.
4. F2 is not available when M1c is next.
5. Any stage exceeds 2× its calibrated upper figure. Any change to a signed-off checker or
   definition (`checkSupp`, `checkL`, `checkPrin`, `checkHerm`, `Holds`, `CompleteOn`, `AlgInput`).
6. A compile or test needs more than the 16 GB per-job cap, or a statement-check input exceeds the
   300 s default.
7. A completeness statement turns out false on its scope: a scope error. Report the
   counterexample.
8. The refactor behind M1-S16/S17 needs a signed-off statement changed. It should not: the
   refactor adds `hspan` variants beside the existing lemmas.

## Pre-sign-off checklist

### 1. Rule 9c table

| stage or checker | input | kind |
|---|---|---|
| all | `inp : AlgInput` | problem data (the only problem data) |
| P1 `checkEis` | `eisOf inp.C` | witness, produced in Lean |
| P2 `checkC01` | `powB`, `mcPow`, `biInf`, `mcInf` of `inp.C` | **computed** from `inp.C` (closed forms) |
| P3 `checkFibre` | `π` | sub-problem **computed**: factors of `T` and of the remainder's denominator, by F1 |
| P3 | `fibreOf`, `fibreInfOf` | witnesses, produced |
| P4 | `upper inp`, `g₀` | **computed** from `inp` |
| P4 `checkHerm`, `checkDeriv` | `derivOf`, `hermOf` | witnesses, produced |
| P4 `checkLP` | `D∞` | **computed** by the existing `dInf` |
| P4 `checkLinG` | `linCols`, `linRhs` | computed; `LinW` a witness |
| P5 | `R(Z)`, `R_Q(Z)` | **computed** by `resPoly (upper inp)`, `resPolyQ inp` |
| P5 `checkPrinP` | `N·D` | **computed**: residues from `R(Z)`, `N` from `ordRed`, places from P3 |
| P6 | `p`, `fuel` | **computed**: the least odd prime with `goodRed5` (M1-S23), `ordFuel` |
| D5 fallback | `basePt inp.C` | **computed** by a fixed rule (review M-3 (d)) |

No stage takes a supplied sub-problem. The runs have no producer argument.

### 2. Degenerate settings (machine-checked where feasible: Appendix B)

| setting | outcome | check |
|---|---|---|
| zero integrand on `y² = x³ + 1` | in `S₁` and `S₁⁰` | `S1 zeroInp`, `S10 zeroInp` proved |
| refuse-everything runs | not complete | `¬ CompleteOn S1 integrateM1`, `¬ CompleteOn S10 integrateM10` |
| genus 0, repeated factors, `gcd(n, deg T) ≠ 1`, genus 5, not `yⁿ = T` | out of scope | `#guard`s |
| `mc = default` in the unit check (H-1) | the vacuous-unit forgery passes `leqN`; `mcPow` rejects it | guards; mutant M14 |
| `checkC01` with `default`, with `mcPow` at infinity, with a raised exponent | rejected | guards |
| `checkSuppP`: emptied fibre, the fibre over `t` as a finite fibre, a curve outside the scope | rejected | guards |
| `n = 9` | (c0)–(c1) pass both sides (no `9⁹` loop) | guards |
| `(x) = −3∞` on `C_pic` (orders right at the listed place, zeros elsewhere unlisted) | rejected by `checkPrinP`'s unit check only | guards; M14 |
| `ordRed` constant (H-2) | M20 `required` by `ordRed_sound` | §8 |
| `R(Z) = 0` | `isMonoZ 0 = false` (so `resZero` cannot pass on a zero polynomial) | guard; M18 |
| genus 0 with `T(0) = 0` in `basePt` | `x₀ = 0` skipped | guard; M19 |
| characteristic `p`, zero derivation | not applicable: `ℚ`, `x′ = 1` | — |
| a constant field `Ck` with an element transcendental over `ℚ` (rule added by the lead, 2026-11-23, after amendment F's review: **every statement quantifying over a constant field `Ck` is tried with `Ck` containing a transcendental**) | M1-S25 v1 false (`principal_descent_false`, `Ck = (ℚ(s))‾`); v2 adds `hunseen` | `~/scratch/adr54/amendF/Guards.lean` |

### 3. Honest-input controls

- In scope: `y² = x³ + 1`, `y³ = x² + 1`, `y² = x⁵ + 1`, `y³ = x⁴ + 1`, `y⁷ = x² + x + 1`,
  `y⁹ = x² + 1`.
- `eisOf` and `curveService` pass on them; `checkC01` passes on both sides.
- `checkSuppP C_pic ⟨[], FWi_pic⟩` passes; `checkPrinP` passes the trivial certificate; a genuine
  unit pair passes the unit check.
- Every `.outOfScope` exit has an in-scope input that is not refused (`zeroInp`).
- The statement checks at M1⁰ and M1g `#guard` the runs on an `integral` and a `notElementary`
  input (R2).

### 4. No unstated signatures

**Every answer branch has a lemma about the run's actual output** (the re-review's M-1): `integral`
on `S₁⁰` by M1-S24s (the concrete `v`); `notElementary` on `S₁⁰` by M1-S24 (`←`), M1-S8, M1-S21; the
log-part `integral` on `S₁` by M1-S11 and M1-S16 (the certificate `pc` the run outputs) with the
M1e bookkeeping lemma; `notElementary` on `S₁` by M1-S9, M1-S10s, M1-S12; refusals by M1-S3,
M1-S13, M1-S13⁰. Every service has a stated producer, checker and completeness lemma. Every branch of both runs has
a stated lemma (§5). Review H-2's two bridges are now stated (M1-S18, M1-S19). The residue-free
branch's soundness through the entry points is now stated (M1-S24), since GI's lemmas assume
`checkCurveG`. Two bookkeeping lemmas are deferred to M1e: the log-part subtraction (about the
existing `charLog`/`remG`, `GCInt5/Defs:187,207`), and `hermOf`'s `r` against the residues.

### 5. Path coverage

| branch | stated by |
|---|---|
| invalid / zero denominator | M1-S3; ADR 0052 `refused_of_invalid` |
| out of scope (curve) | `superM1` decided |
| out of scope (residues) | M1-S13⁰ (`S₁⁰`), M1-S13 (`S₁`) |
| `g₀` | `integrateRational_sound` (existing) + M1-S21 |
| residue-free, solution (the run's `v`) | M1-S24s, M1-S14, M1-S15, M1-S17 |
| residue-free, inconsistency | M1-S24, M1-S8, M1-S21 |
| residues, principal | M1-S11, M1-S16, M1-S18, M1-S19 |
| residues, not principal | M1-S9, M1-S10s, M1-S12 |

**End-to-end tests** (stage obligations, item 6). The runs are placeholders now; each stage's
statement check runs them:
- **M1⁰ (`S₁⁰`):** `∫ dx/y` on `y² = x³ + 1` (`notElementary`); `∫ (x³+1)′/(2y) dx = y`
  (`integral`); `zeroInp` (`integral`, `v = 0`).
- **M1g (`S₁`):** `∫ dx/(x+1)` on `y² = x³ + 1` (review M-2: `log(x+1)`, through the split); a
  log-part input with rational residues on a curve where `D` is torsion.

### 6. Stand-ins

None in the draft's tests. The end-to-end tests above run on the computed runs at M1⁰ and M1g,
never on hand-supplied stage outputs. **R1 exhibits:** `S1 zeroInp` and `S10 zeroInp` are proved.
The `notElementary` exhibit for `S₁⁰` (`∫ dx/y`: `ResidueFree`) and a nonzero-residue exhibit for
`S₁` are proofs owed at M1⁰ and M1e respectively.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the Eisenstein witness fails on an in-scope curve | the run refuses a valid input | `checkEis_eisOf` |
| irreducibility only over `ℚ̄(x)` | `Valid` undecided | `irreducible_of_checkEis'` |
| validity needs a search | a refusal or a non-computable step | `valid_of_superM1` |
| the power basis is not maximal | `L(D)`, principality wrong | `powB_span` |
| the basis at infinity is not maximal | orders at infinity wrong | `biInf_max` |
| the computed constants fail (c0)–(c1) | the run refuses | `checkC01_mcPow`, `checkC01_mcInf` |
| an entry point accepts a false principal divisor (H-1) | a false `integral` | `prinP_sound` |
| an entry point accepts a wrong `L(D)` basis | a false answer in the linear system | `LP_basis` |
| a fibre producer fails | the run refuses | `checkFibre_fibreOf`, `checkFibre_fibreInfOf` |
| a checked fibre over another polynomial (amendment B) | the run refuses or misses places | `fibreOf_π`, `fibreOf_places` |
| `g₀` dropped wrongly (M-2) | a false answer | `elementary_iff_upper` |
| residues of the upper part at branch places misread (M-2) | wrong divisor | `res_upper_branch` |
| Hermite fails | the run refuses | `checkHerm_hermOf` |
| no `L(D∞)` certificate | the run refuses | `checkLP_lcOf` |
| a listed place's expansion too short for `checkLP` (amendment A item 5, M-1; M1e/M1f restate M1-S14 with a precision hypothesis) | the run refuses, or a false completeness statement | `checkLP_prec` (at M1⁰ the run's own support: `checkLP_lcOf`) |
| no linear-system witness | the run refuses | `checkLinG_linOf` |
| the residue-free branch answers wrongly through the entry points | a false answer | `linOf_iff` |
| the run's antiderivative is wrong though the system is solvable | a false `integral` | `lin_sol_derivP` |
| residue-free but a log term needed | a false `notElementary` | `elementary_iff_of_residueFree` |
| `.outOfScope` inside `S₁` / `S₁⁰` | a false reason | `resRational_iff`, `resZero_iff` |
| no multiple of `D` principal yet elementary | a false `notElementary` | `trager_super` |
| `DPlace` orders and `Place C` multiplicities disagree (H-2) | wrong divisor | `dplace_over` |
| the computed divisor is not the residue divisor (H-2) | wrong divisor | `resDiv_spec` |
| the principality decision misses a principal divisor | a false `notElementary` | `prinOf_spec` |
| a listed place's expansion too short for `checkPrinP` (amendment D) | the run refuses, or a false completeness statement | `prinOf_spec` (with `precP`), `checkPrinP_prec`, `fibreOfN_prec`, `wdivFun_fibreOfN` |
| no good prime without a base point (L-2) | no answer | `exists_goodRed5` |
| `ordRed` returns a wrong order (H-2) | a false `notElementary` | `ordRed_sound` |
| the order search does not terminate | no answer | `ordRed_complete` |
| the fuel is smaller than the order of a reduced class (amendment E item 7) | no answer | `ordFuel_bound` |
| `N·D` not principal but `D` torsion | a false `notElementary` | `torsion_iff_red` |
| on `S1b`: `N·D` not principal but `D` torsion (amendment E) | a false `notElementary` | `torsion_iff_red_b` |
| a prime where the base point degenerates (`x₀` not `p`-integral, `y₀ ≡ 0`, the Taylor matrix singular mod `p`; amendment E) | `torsion_iff_red_b` inapplicable, a false answer | `primeOfB_spec` |
| a prime where distinct places reduce to the same point, or a `μ̄` is not squarefree (amendment E item 6) | `ordRed_sound`/`ordRed_complete` inapplicable | `sepRed_of_sepBound` |
| the assembled runs refuse in scope | incompleteness | `completeOn_M10`, `completeOn_M1` |

`check_failure_sites.py`'s output is in §Commands run.

### 8. Mutation table (`scripts/mutate_common.py --strict-listings`; spec `notes/decisions/0054-mutants.json`)

| mutant | result |
|---|---|
| M1 sqfreeQ: gcd tested against 0 | caught |
| M2 superM1: squarefreeness dropped | caught |
| M3 superM1: G5's scope dropped | caught |
| M4 eisOf: U = 1 | caught |
| M5 eisOf: the Bezout pair swapped | caught |
| M6 eisOf: nonzero quotients | caught |
| M7 eisOf: v = 1 | caught |
| M8 checkC01: closure under multiplication (c1) dropped | caught |
| M9 mcDiag: the exponent below n raised by one | caught |
| M10 mcDiag: the wrap-around without the division by t^e | caught |
| M11 infA: r off by one | caught |
| M12 checkSuppP: superM1 dropped | caught |
| M13 checkSuppP: the infinity fibre unchecked | caught |
| M14 checkPrinP: mc = default (review H-1's forgery) | caught |
| M15 iroot: no perfect-power test | caught |
| M16 ratRoot: even roots of negatives | caught |
| M17 upper: y⁰ kept | caught |
| M18 isMonoZ: the zero polynomial accepted | caught |
| M19 basePt: the nonzero test dropped | caught |
| M20 ordRed := some 1 (review H-2) | survives (required by ordRed_sound) |
| P1 S1: rational residues dropped | caught (proofs on) |
| P2 RationalResidues: residues in Ck (vacuous) | caught (proofs on) |
| P3 curveService: another producer | caught (proofs on) |
| P4 resRational: quadratic factors of the upper R(Z) accepted | caught (proofs on) |
| P5 S10: residue-freeness dropped | caught (proofs on) |
| P6 ResidueFree: rational instead of zero | caught (proofs on) |
| P7 resZero: R(Z) of the whole input (M-2) | caught (proofs on) |
| P8 S1b: the base point not required | caught (proofs on) |

Totals: 19 executable mutants caught. M12 is caught by the `C_bad` forgery (the re-review's L-1).
1 survives and is listed `required` by a statement: M20 `ordRed := some 1` (by `ordRed_sound`;
`ordRed` is a stub until M1f). The listing is a debt: at M1f, replace the stub, confirm that
`ordRed_sound`'s proof fails on the constant, and `#guard` the real `ordRed` (harness rule 7).
0 unexplained survivors, 0 stale or orphan listings. Proofs on, 8 of 8 caught. Exit 0.

### 9–14.

- **9 (corpus reach):** no corpus claim. Reach is measured at M1⁰ (residue-free G5 entries) and M1g.
- **10 (non-vacuity):**
  - `S1 zeroInp` and `S10 zeroInp`;
  - `checkSuppP C_pic ⟨[], FWi_pic⟩` (H-1);
  - `checkPrinP` on the trivial certificate.
- **11 (routing):** no routing change.
- **12 (non-vacuous negative controls):**
  - the forgery `(x) = −3∞` passes every order check, which is shown (`ordInf … = some (−3)`),
    and fails only on the unit check;
  - `y³ = x²` passes `inScope5` and fails only squarefreeness;
  - `C_bad` (`y³ = x⁴ + x³`) has a support passing every other check of `checkSuppP`, and fails
    only `superM1`;
  - the `x² + 2x + 1` control uses the producer that passes on squarefree `T`.
- **13 (`ImplSound`/`ImplDecides`):** not applicable.
- **14 (statement check):** `Test/Adr54Statements.lean` with its negative-control script, created at
  M1⁰ (trust base: sign-off then). It pins M1-D1–D7, D15, D18, D19 and D23. Under R2 it
  `#guard`s `curveService`, `checkC01` on the closed forms, the entry points, and from M1⁰ the run
  `integrateM10`, on valid in-scope inputs. `native_decide` is used only for `zeroInp_super`
  (CompPoly's arithmetic is well-founded recursion, which the kernel does not reduce);
  `zeroInp_den` is proved by the kernel (review L-4).

## Commands run (2026-11-22)

All Lean compiles ran under
`nice -n 19 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0`, in `~/scratch/wt-f1`
(F1's branch; F1 is merged into `main`).

```
cat Draft.lean TestsBody.lean > Compiled.lean && lake env lean ~/scratch/adr54/v3/Compiled.lean
rc=0; 0 lines containing "error"
```

```
python3 scripts/mutate_common.py ~/scratch/adr54/v3/mutants.json --root ~/scratch/wt-f1 --strict-listings
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.7 s, peak 5257 MB)
M1 sqfreeQ: gcd tested against 0: 4 #guard failures, 0 other errors -> caught
M2 superM1: squarefreeness dropped: 3 #guard failures, 1 other errors -> caught
M3 superM1: G5's scope dropped: 3 #guard failures, 1 other errors -> caught
M4 eisOf: U = 1: 4 #guard failures, 0 other errors -> caught
M5 eisOf: the Bezout pair swapped: 4 #guard failures, 0 other errors -> caught
M6 eisOf: nonzero quotients: 4 #guard failures, 0 other errors -> caught
M7 eisOf: v = 1: 4 #guard failures, 0 other errors -> caught
M8 checkC01: closure under multiplication (c1) dropped: 2 #guard failures, 0 other errors -> caught
M9 mcDiag: the exponent below n raised by one: 12 #guard failures, 0 other errors -> caught
M10 mcDiag: the wrap-around without the division by t^e: 6 #guard failures, 0 other errors -> caught
M11 infA: r off by one: 11 #guard failures, 0 other errors -> caught
M12 checkSuppP: superM1 dropped: 1 #guard failures, 0 other errors -> caught
M13 checkSuppP: the infinity fibre unchecked: 1 #guard failures, 0 other errors -> caught
M14 checkPrinP: mc = default (review H-1's forgery): 1 #guard failures, 0 other errors -> caught
M15 iroot: no perfect-power test: 2 #guard failures, 0 other errors -> caught
M16 ratRoot: even roots of negatives: 2 #guard failures, 0 other errors -> caught
M17 upper: y⁰ kept: 1 #guard failures, 0 other errors -> caught
M18 isMonoZ: the zero polynomial accepted: 1 #guard failures, 0 other errors -> caught
M19 basePt: the nonzero test dropped: 1 #guard failures, 0 other errors -> caught
M20 ordRed := some 1 (review H-2): 0 #guard failures, 0 other errors -> survives (required by ordRed_sound: LinEqK … (N • redDiv D) 0: a constant ordRed makes the conclusion false for a divisor of order 2 (review H-2's 2P − 2∞ read as P − ∞); ordRed is a stub until M1f, where the statement check #guards it)
summary: 19 caught, 0 equivalent, 1 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
BASE (proofs on): 0 #guard failures, 0 other errors (3.7 s, peak 5264 MB)
P1 S1: rational residues dropped: 0 #guard failures, 3 other errors -> caught (proofs on)
P2 RationalResidues: residues in Ck (vacuous): 0 #guard failures, 3 other errors -> caught (proofs on)
P3 curveService: another producer: 1 #guard failures, 2 other errors -> caught (proofs on)
P4 resRational: quadratic factors of the upper R(Z) accepted: 0 #guard failures, 1 other errors -> caught (proofs on)
P5 S10: residue-freeness dropped: 0 #guard failures, 3 other errors -> caught (proofs on)
P6 ResidueFree: rational instead of zero: 0 #guard failures, 1 other errors -> caught (proofs on)
P7 resZero: R(Z) of the whole input (M-2): 0 #guard failures, 1 other errors -> caught (proofs on)
P8 S1b: the base point not required: 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 8 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []

real	1m49.882s
user	1m46.691s
sys	0m35.437s
exit 0
```

```
python3 scripts/check_failure_sites.py notes/decisions/0054-m1-complete-g5.md --section "7. Failure-site table" --draft ~/scratch/adr54/v3/Draft.lean --root ~/scratch/wt-f1
ok   row the Eisenstein witness fails on an in-scope curve: checkEis_eisOf
ok   row irreducibility only over `ℚ̄(x)`: irreducible_of_checkEis'
ok   row validity needs a search: valid_of_superM1
ok   row the power basis is not maximal: powB_span
ok   row the basis at infinity is not maximal: biInf_max
ok   row the computed constants fail (c0)–(c1): checkC01_mcPow, checkC01_mcInf
ok   row an entry point accepts a false principal divisor (H-1): prinP_sound
ok   row an entry point accepts a wrong `L(D)` basis: LP_basis
ok   row a fibre producer fails: checkFibre_fibreOf, checkFibre_fibreInfOf
ok   row `g₀` dropped wrongly (M-2): elementary_iff_upper
ok   row residues of the upper part at branch places misread (M-2): res_upper_branch
ok   row Hermite fails: checkHerm_hermOf
ok   row no `L(D∞)` certificate: checkLP_lcOf
ok   row no linear-system witness: checkLinG_linOf
ok   row the residue-free branch answers wrongly through the entry points: linOf_iff
ok   row the run's antiderivative is wrong though the system is solvable: lin_sol_derivP
ok   row residue-free but a log term needed: elementary_iff_of_residueFree
ok   row `.outOfScope` inside `S₁` / `S₁⁰`: resRational_iff, resZero_iff
ok   row no multiple of `D` principal yet elementary: trager_super
ok   row `DPlace` orders and `Place C` multiplicities disagree (H-2): dplace_over
ok   row the computed divisor is not the residue divisor (H-2): resDiv_spec
ok   row the principality decision misses a principal divisor: prinOf_spec
ok   row no good prime without a base point (L-2): exists_goodRed5
ok   row `ordRed` returns a wrong order (H-2): ordRed_sound
ok   row the order search does not terminate: ordRed_complete
ok   row `N·D` not principal but `D` torsion: torsion_iff_red
ok   row the assembled runs refuse in scope: completeOn_M10, completeOn_M1
failure-site check passed (27 rows, draft /home/claude/scratch/adr54/v3/Draft.lean)
exit 0
# negative control: `lin_sol_derivP` renamed `lin_sol_derivP_typo` in its row (Neg1.md)
FAIL row the run's antiderivative is wrong though the system is solvable: names no theorem/lemma of the draft; undeclared: lin_sol_derivP_typo
exit 1
```

## Appendix A: the Lean draft (`~/scratch/adr54/v3/Draft.lean`, verbatim)

As amended by amendment A: M1-D15 on `red inp` and item 4's `def red`; M1-S14 marked superseded
and false as stated (item 5). It compiles against `Risch` without the M1 build (checked at the merge
of `m1-s10` with the namespace renamed, since the built declarations now share its names).

```lean
import Risch

/-!
# ADR 0054 v3 (signed off): milestone 1, `CompleteOn` on G5's scope with rational residues

**Signed off by the lead (2026-11-22) as v3; the build stages' statements are `sorry` until
built.** v2 folded in the review (`notes/reviews/2026-11-22-adr54.md`); v3 the re-review
(`notes/reviews/2026-11-22-adr54-rereview.md`): M-1 `lin_sol_derivP`, L-1 the `C_bad` forgery,
M1-S22's automorphism route.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain
open scoped Differential

/-! ## The scopes (rule R1: predicates on the input alone) -/

/-- **M1-D1.** `T` squarefree over `ℚ`: `gcd(T, T′) = 1` (CompPoly's normalized gcd). -/
def sqfreeQ (T : PQ) : Bool := (CPolynomial.normXgcd T (CPolynomial.derivative T)).1 == 1

/-- **M1-D1. G5's curves:** `yⁿ = T`, `gcd(n, deg T) = 1`, genus `1 … 4` (`inScope5`), `T`
squarefree. -/
def superM1 (C : Curve) : Bool :=
  inScope5 C && match superF C with
    | some T => sqfreeQ T
    | none => false

/-- **M1-D2. Rational residues** (semantic, on the input): in every realization, the residue of
`g dx` at every place (GI2's `DPlace`) is rational. -/
def RationalResidues (inp : AlgInput) : Prop :=
  ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
    p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)

/-- **M1-D3. Milestone 1's scope `S₁`.** -/
def S1 (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp

/-- **M1-D2⁰. Residue-free** (semantic, on the input; review M-3): in every realization, every
residue of `g dx` is `0`. -/
def ResidueFree (inp : AlgInput) : Prop :=
  ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L), p.res R.gVal = 0

/-- **M1-D3⁰. The first milestone's scope `S₁⁰`** (review M-3: no F2, no TD-S, no finite places;
decided by `resZero`, M1-S13⁰). -/
def S10 (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ ResidueFree inp

/-! ## Services (decision 5): contract, soundness, completeness, a computable producer -/

/-- **M1-D4. A certified service:** a computable producer of witnesses, a checker, soundness for
every witness, and completeness on the service's scope. -/
structure Service (α W : Type) (Scope Claim : α → Prop) where
  produce : α → W
  check : α → W → Bool
  sound : ∀ a w, check a w = true → Claim a
  complete : ∀ a, Scope a → check a (produce a) = true

/-! ### P1. Irreducibility of `yⁿ − T` (Eisenstein at `π = T`; Stichtenoth Cor. 3.7.4 over `ℚ̄`) -/

/-- **M1-D5. The Eisenstein witness at `π = T`** for `yⁿ = T` (ADR 0032 amendment B's `EisW`):
`a₀ = −T = T·(−1)`, `aᵢ = 0`, the Bézout pair of `T, T′` from `normXgcd`, and `0·T + (−1)(−1) = 1`. -/
def eisOf (C : Curve) : EisW :=
  match superF C with
  | some T =>
    let g := CPolynomial.normXgcd T (CPolynomial.derivative T)
    ⟨T, -1, List.replicate C.n 0, g.2.1, g.2.2, 0, -1⟩
  | none => default

/-- **M1-S1 (P1 complete).** On G5's curves the Eisenstein witness passes. -/
theorem checkEis_eisOf (C : Curve) (h : superM1 C = true) : checkEis C (eisOf C) = true := by
  unfold superM1 at h
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true] at h
    obtain ⟨hsc, hsq⟩ := h
    unfold inScope5 at hsc
    simp only [hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
    obtain ⟨⟨_, hg1⟩, _⟩ := hsc
    have hd : 2 ≤ T.natDegree := by
      unfold supGenus at hg1
      by_contra hlt
      have : T.natDegree - 1 ≤ 1 := by omega
      have : (C.n - 1) * (T.natDegree - 1) / 2 ≤ (C.n - 1) * 1 / 2 := by
        apply Nat.div_le_div_right; exact Nat.mul_le_mul_left _ this
      interval_cases h2 : T.natDegree <;> simp_all
    unfold superF at hT
    split_ifs at hT with hV
    obtain ⟨hValid, hdrop⟩ := Bool.and_eq_true_iff.1 hV
    cases hT
    have hb := CPolynomial.normXgcd_bezout (-(C.low.getD 0 0))
      (CPolynomial.derivative (-(C.low.getD 0 0))) 0
    simp only [CPolynomial.Bezout] at hb
    unfold sqfreeQ at hsq
    rw [beq_iff_eq] at hsq
    unfold eisOf
    rw [superF, if_pos hV]
    simp only [checkEis, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨by omega, hValid⟩, ?_⟩, ?_⟩, ?_⟩, by ring⟩
    · show C.low.getD 0 0 = _; ring
    · intro i hi
      by_cases h0 : i = 0
      · exact Or.inl h0
      · right
        have hz : C.low.getD i 0 = 0 := by
          rw [List.all_eq_true] at hdrop
          rcases Nat.lt_or_ge i C.low.length with hl | hl
          · have hm : C.low.getD i 0 ∈ C.low.drop 1 := by
              rw [List.getD_eq_getElem _ _ hl, List.mem_iff_getElem]
              exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
            simpa using hdrop _ hm
          · exact List.getD_eq_default _ _ hl
        show C.low.getD i 0 = _
        rw [hz]; simp [lget]
    · rw [← hb, hsq]


/-- **M1-S2 (P1 sound over `ℚ(x)`).** `checkEis` gives irreducibility over `ℚ(x)` (from AB-S1 over
`AlgebraicClosure ℚ`, since a factorization over `ℚ(x)` stays one over `Ck(x)`). -/
theorem irreducible_of_checkEis' (C : Curve) (w : EisW) (h : checkEis C w = true) :
    Irreducible C.toPolyK := by
  sorry

/-- **M1-D6. P1 as a service** (the instance; its fields are AB-S1, M1-S1). Computable (rule R2,
review L-1): `#guard`ed in Appendix B. -/
def curveService : Service Curve EisW (fun C => superM1 C = true)
    (fun C => ∀ (Ck : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck],
      Irreducible (C.toPoly.map ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp
        (Polynomial.mapRingHom (algebraMap ℚ Ck))))) where
  produce := eisOf
  check := checkEis
  sound C w h Ck _ _ _ := irreducible_of_checkEis C w h Ck
  complete := checkEis_eisOf

/-- **M1-S3 (validity is decided on the scope).** On `superM1` curves every input with `den ≠ 0`
is valid: `Valid` needs no search (W4 is not needed on this scope). -/
theorem valid_of_superM1 (inp : AlgInput) (h : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    inp.Valid := by
  sorry

/-! ### P2. Integral bases, both sides, in closed form (review H-1 option (a), M-1)

The signed-off checkers (`checkSupp`, `checkL`, `checkPrin`) are **unchanged**. Milestone 1 calls
new entry points that take the closed-form bases, `powB` at the finite places and `biInf` at
infinity, with computed structure constants `mcPow`, `mcInf` checked by Round-2's cheap parts
(c0) and (c1). Their soundness goes through the span equality (M1-S4) and the local maximality at
infinity (M1-S4b) in place of `checkMax` / `checkMaxAt`'s (c2)–(c5). -/

/-- **M1-D7a. Round-2's (c0) and (c1)** (verbatim from `checkMaxAt`, `GC/Defs`): shape, nonzero
denominators, `det ≠ 0`, `1` in the span with coordinates `c.one`, and closure under
multiplication with structure constants `c.m`. These are what `checkPrin` reads (`prodCoords`,
`mc.one`; review H-1). -/
def checkC01 (C : Curve) (B : OrderBasis) (c : MaxCert) : Bool :=
  let n := C.n
  let num (j : ℕ) : List PQ := B.num.getD j []
  let dall := denExcept B n n
  -- (c0) shape, nonzero denominators, det ≠ 0, 1 in the span
  C.Valid && B.num.length == n && B.den.length == n &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  mdet ((List.range n).map fun i => (List.range n).map fun j => lget (num j) i) n != 0 &&
  leqN n ((List.range n).foldl (fun acc j =>
      ladd acc (lscale (lget c.one j * denExcept B n j) (num j))) []) [dall] &&
  -- (c1) closure under multiplication
  (List.range n).all (fun i => (List.range n).all fun j =>
    leqN n (lscale dall (yreduce n C.low (lmul (num i) (num j))))
      (lscale (lget B.den i * lget B.den j) ((List.range n).foldl (fun acc k =>
        ladd acc (lscale (m3 c i j k * denExcept B n k) (num k))) [])))

/-- `U / tᵉ` for `tᵉ ∣ U` (drop the `e` lowest coefficients). -/
def pshift (U : PQ) (e : ℕ) : PQ :=
  ((List.range (U.natDegree + 1 - e)).map fun i => pC (U.coeff (i + e)) * pX ^ i).sum

/-- The coordinate vector `c·e_k` of length `n`. -/
def uvec (n k : ℕ) (c : PQ) : List PQ := (List.range n).map fun i => if i = k then c else 0

/-- **M1-D7b. Structure constants of a diagonal basis** `bᵢ = wⁱ/t^{aᵢ}` on `wⁿ = U`
(`a₀ = 0`): `bᵢbⱼ = t^{a_{i+j} − aᵢ − aⱼ} b_{i+j}` for `i + j < n`, else
`(U/t^{aᵢ + aⱼ − a_k}) b_k` with `k = i + j − n`. -/
def mcDiag (n : ℕ) (U : PQ) (a : List ℕ) : MaxCert :=
  { (default : MaxCert) with
    one := [1]
    m := (List.range n).map fun i => (List.range n).map fun j =>
      if i + j < n then uvec n (i + j) (pX ^ (a.getD (i + j) 0 - a.getD i 0 - a.getD j 0))
      else uvec n (i + j - n) (pshift U (a.getD i 0 + a.getD j 0 - a.getD (i + j - n) 0)) }

/-- **M1-D7c. The exponents at infinity** `aᵢ = ⌊i·r/n⌋`, `r = n·⌈d/n⌉ − d` (Trager §2.3, p. 29,
with p. 30's `dᵢ`; review M-1). -/
def infA (C : Curve) : List ℕ :=
  match superF C with
  | some T => (List.range C.n).map fun i => i * (C.n * C.infExp - T.natDegree) / C.n
  | none => []

/-- **M1-D7d. The closed-form bases and their structure constants:** `powB` with `mcPow` at the
finite places; `biInf = {wⁱ/t^{aᵢ}}` with `mcInf` on `C.atInf` (`wⁿ = −low₀(C.atInf)`). -/
def biInf (C : Curve) : OrderBasis := ⟨(powB C.n).num, (infA C).map fun a => pX ^ a⟩

def mcPow (C : Curve) : MaxCert :=
  match superF C with
  | some T => mcDiag C.n T (List.replicate C.n 0)
  | none => default

def mcInf (C : Curve) : MaxCert := mcDiag C.n (-(C.atInf.low.getD 0 0)) (infA C)

/-- **M1-S4 (P2, finite places).** On G5's curves the power basis spans the integral closure of
`ℚ[x]` (Trager's Proposition, p. 30, with squarefree `T`: `dᵢ = 1`; from G5's `inR_of_regular`). -/
theorem powB_span (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) :
    (powB C.n).span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  sorry

/-- **M1-S4b (P2, infinity; review M-1).** On G5's curves `biInf` is integral over `ℚ[t]` and
maximal at `t` (the conclusion `checkMaxAt` gives through `mem_span_of_checkMaxAt`). -/
theorem biInf_max (C : Curve) [Fact (Irreducible C.atInf.toPolyK)] (h : superM1 C = true) :
    (∀ j, IsIntegral (Polynomial ℚ) ((biInf C).elem C.atInf j)) ∧
    ∀ z : FF C.atInf, IsIntegral (Polynomial ℚ) z →
      (∃ k : ℕ, (Polynomial.X : Polynomial ℚ) ^ k • z ∈ (biInf C).span C.atInf) →
      z ∈ (biInf C).span C.atInf := by
  sorry

/-- **M1-S4c (the structure constants pass (c0) and (c1)).** -/
theorem checkC01_mcPow (C : Curve) (h : superM1 C = true) :
    checkC01 C (powB C.n) (mcPow C) = true := by
  sorry

theorem checkC01_mcInf (C : Curve) (h : superM1 C = true) :
    checkC01 C.atInf (biInf C) (mcInf C) = true := by
  sorry

/-- **M1-D18a. The support check on the closed-form bases** (`checkSupp` with `checkMax` /
`checkMaxAt` replaced by `superM1` and (c0)–(c1) on the computed constants). -/
def checkSuppP (C : Curve) (s : WSupp) : Bool :=
  let ps := s.fins.map (·.π)
  superM1 C && checkC01 C (powB C.n) (mcPow C) && checkC01 C.atInf (biInf C) (mcInf C) &&
  s.fins.all (checkFibre C (powB C.n)) && checkFibre C.atInf (biInf C) s.inf && s.inf.π == pX &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j => i == j || lget ps i != lget ps j

/-- **M1-D18b. The `L(D)` check on the closed-form bases** (`checkL`'s body verbatim, `B = powB`,
the support by `checkSuppP`). -/
def checkLP (C : Curve) (s : WSupp) (m : Mults) (lc : LCert) : Bool :=
  let n := C.n
  let B := powB C.n
  let ps := s.fins.map (·.π)
  let r := s.fins.length
  let δ := piPow ps lc.dexp
  let h := piPow ps lc.hexp
  checkSuppP C s && checkMults s m &&
  lc.N.length == n && lc.N.all (·.length == n) && lc.S.length == n && lc.S.all (·.length == n) &&
  lc.d.length == n && lc.dexp.length == r && lc.hexp.length == r && lc.gexp.length == r &&
  lc.L.length == r &&
  -- K4
  meq (mmul lc.N lc.S n n n) ((mid n).map (·.map (h * δ * ·))) n n &&
  -- K4g
  ((s.fins.zip m.fin).zip lc.gexp).all (fun fmg => (fmg.1.1.places.zip fmg.1.2).all
    fun wm => wm.2 ≤ (fmg.2 * wm.1.e : ℕ)) &&
  -- K2, K5 at each fibre
  ((s.fins.zip m.fin).zip lc.L).all (fun fmL =>
    let fw := fmL.1.1
    let ms := fmL.1.2
    (fw.places.zip ms).all (fun wm => (List.range n).all fun j => memFin C B δ wm.1 wm.2 (colN lc.N n j)) &&
    leftInv fmL.2 (psiFin C B lc.N δ fw ms)) &&
  -- K2∞, K6
  (let (S, As) := infCoords C B lc.N δ lc.d
   (s.inf.places.zip m.inf).all (fun wm => As.all fun a => memInf C S wm.1 wm.2 a) &&
   leftInv lc.Linf (psiInf C S As s.inf m.inf))

/-- **M1-D18c. The principal-divisor check on the closed-form bases** (`checkPrin`'s body
verbatim, `B = powB`, `mc = mcPow C`: the unit check reads the computed, (c1)-checked constants). -/
def checkPrinP (C : Curve) (s : WSupp) (mD mE : Mults) (pc : PCert) : Bool :=
  let n := C.n
  let B := powB C.n
  let mc := mcPow C
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSuppP C s && checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

/-- **M1-S16 (the principal-divisor entry point is sound;** D-S6's conclusion, through M1-S4,
M1-S4b and (c0)–(c1) in place of `checkMax`). -/
theorem prinP_sound (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (mD mE : Mults)
    (pc : PCert) (h : checkPrinP C s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C (powB C.n) s pc) := by
  sorry

/-- **M1-S17 (the `L(D)` entry point is sound;** G3b's `L_basis` conclusion, likewise). -/
theorem LP_basis (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (m : Mults) (lc : LCert)
    (h : checkLP C s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span ℚ (Set.range (basisL C (powB C.n) s lc)) ∧
      LinearIndependent ℚ (basisL C (powB C.n) s lc) := by
  sorry

/-! ### P3. Places: ramified (over `π ∣ T`), at infinity, unramified (over `π` coprime to `T`) -/

/-- **M1-D8. The fibre over `π`** (a computable producer). Over `π ∣ T` one totally ramified place
(Stichtenoth Prop. 3.7.3(b) over `ℚ̄`, descended); over `π` coprime to `T` the irreducible factors
of `Yⁿ − T(α)` over `ℚ(α) = ℚ[x]/(π)`, from F2 (`F : FactorDeliverable`, ADR 0052 B-D3). -/
def fibreOf (F : FactorDeliverable) (C : Curve) (π : PQ) : FibreW := sorry

/-- **M1-S5 (P3 complete, finite; against the power basis).** -/
theorem checkFibre_fibreOf (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    checkFibre C (powB C.n) (fibreOf F C π) = true := by
  sorry

/-- **M1-S5's pin (amendment B).** The fibre is over the given `π` (`checkFibre` checks a fibre
against its own `fw.π`). `rfl` from the built body. -/
theorem fibreOf_π (F : FactorDeliverable) (C : Curve) (π : PQ) : (fibreOf F C π).π = π := by
  sorry

/-- **M1-S5c (amendment B; the spike's corollary).** All places over `π` are listed, each with its
expansion and valuation, ramification index and inertia degree. -/
theorem fibreOf_places (F : FactorDeliverable) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) (π : PQ) (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    ∃ P : Fin (fibreOf F C π).places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly ((fibreOf F C π).places.get i).μ)),
        IsExpansion C ((fibreOf F C π).places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = ((fibreOf F C π).places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = ((fibreOf F C π).places.get i).μ.natDegree / π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃ i, Q = P i := by
  sorry

/-- **M1-D9. The fibre at infinity** (one totally ramified rational place, `gcd(n, deg T) = 1`). -/
def fibreInfOf (C : Curve) : FibreW := sorry

/-- **M1-S6 (P3 complete, infinity; against `biInf`).** -/
theorem checkFibre_fibreInfOf (C : Curve) (h : superM1 C = true) :
    checkFibre C.atInf (biInf C) (fibreInfOf C) = true := by
  sorry

/-! ### P4. The `y⁰` split, Hermite reduction, the rational part (Trager App. A, pp. 74–77) -/

/-- **M1-D19. The `y⁰` split** (review M-2; Trager p. 74's `T₀`): `g₀ = num₀/den` goes to the
rational integrator; `upper inp` keeps `Σ_{i ≥ 1} numᵢ yⁱ / den`. -/
def upper (inp : AlgInput) : AlgInput := { inp with num := 0 :: inp.num.drop 1 }

/-- The `y⁰` part's value in a realization. -/
noncomputable def g0Val {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : L :=
  R.vx (inp.num.getD 0 0) / R.vx inp.den

/-- **M1-S21 (the split; Trager p. 74).** The rational part always has an elementary integral, so
`g` has one iff its `y^{≥1}` part does. -/
theorem elementary_iff_upper {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔
      Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R) := by
  sorry

/-- **M1-S22 (no residues of the `y^{≥1}` part at branch places; Trager pp. 62–63).** At a place
where `y` has nonzero order (over a root of `T`, or at infinity) the residue of
`(g − g₀) dx` is `0`. So `R(Z)` of `upper inp` reads the residues exactly (review M-2: at branch
places `R(Z)` gives residue/`e`, wrong for `g₀`). Proof route (the re-review): `P` is totally
ramified, so `σ : y ↦ ζy` fixes it; `σ(Gᵢyⁱdx) = ζⁱGᵢyⁱdx` gives `(1 − ζⁱ)·res_P = 0` for
`1 ≤ i < n` (no Hermite reduction needed, and not only simple poles). -/
theorem res_upper_branch {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hy : (p.φ R.y).order ≠ 0) : p.res (R.gVal - g0Val R) = 0 := by
  sorry

/-- **M1-D11. The derivative matrix of the power basis** (`yᵢ′ = (i T′/(nT))·yⁱ`: diagonal;
ADR 0032's `DerivW` with `E = nT`), computed. -/
def derivOf (C : Curve) : DerivW := sorry

/-- **M1-D12. Diagonal Hermite reduction** (Trager App. A: each summand `Cᵢ yⁱ/V^k` reduced by the
congruences of Cases 1–3, mod `V` coprime to `T`, mod the factors of `T`, and at infinity),
computed. -/
def hermOf (C : Curve) (g : BElt) : HermW := sorry

/-- **M1-S7 (P4 complete).** On G5's curves the produced Hermite witness passes ADR 0032's check
(`g = h′ + r`, `r.d` squarefree). -/
theorem checkHerm_hermOf (C : Curve) (h : superM1 C = true) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C (powB C.n) (derivOf C) g (hermOf C g) = true := by
  sorry

/-- **M1-S8 (the residue-free decision, semantic).** If every residue of `g dx` vanishes, `g` has
an elementary integral iff it has one in `L` itself (no logarithms; Trager pp. 51–55). -/
theorem elementary_iff_of_residueFree {inp : AlgInput} (hS : superM1 inp.C = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  sorry

/-- **M1-D16. The `L(D)` certificate** (ADR 0029's `LCert`; Hess Thm 5.1, p. 431; Trager
pp. 64–65), computed by linear algebra over the power basis (`Risch/Linear`'s `solve`). -/
def lcOf (C : Curve) (s : WSupp) (mD : Mults) : LCert := sorry

/-- **M1-S14 (the `L(D)` certificate is complete; against `checkLP`, review H-1).** **Superseded by
amendment A item 3, and false as stated** (item 5, M-1): `s = ⟨[], w₃⟩` passes `checkSuppP` and no
certificate passes `checkLP` (`checkLP_prec`, `fib3_no_cert`). M1e/M1f restate it with a precision
hypothesis. -/
theorem checkLP_lcOf (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp)
    (hs : checkSuppP C s = true) (mD : Mults) (hm : checkMults s mD = true) :
    checkLP C s mD (lcOf C s mD) = true := by
  sorry

/-- **M1-D17. The rational part's linear system, decided** (ADR 0032's `LinW`), from
`Risch/Linear`'s `solve` on the run-computed `linCols`/`linRhs`. -/
def linOf (n : ℕ) (c : GCert) : LinW := sorry

/-- **M1-S15 (the linear-system witness is complete).** -/
theorem checkLinG_linOf (n : ℕ) (c : GCert) : checkLinG n { c with lin := linOf n c } = true := by
  sorry

/-- **M1-D24. The run's GI certificate on the closed-form bases** (`B = powB`, `mc = mcPow`,
`Bi = biInf`, `mci = mcInf`, `s = ⟨[], fibreInfOf⟩` on `S₁⁰`, `dw = derivOf`, `hw = hermOf`,
`lc = lcOf` for the run-computed `D∞`, `lin = linOf`), computed from `upper inp` (rule 9c). -/
def gcertOf (inp : AlgInput) : GCert := sorry

/-- **M1-S24 (the residue-free branch decides, in every realization;** review H-1: GI's
`lin_sol_deriv` and `checkLinG_incons_sound` assume `checkCurveG`, whose `checkMax` the closed-form
bases do not pass, so the branch's soundness is restated here through M1-S16/S17). On `S₁⁰` the
run's linear system has a solution iff the `y^{≥1}` part is a derivative in `L`. -/
theorem linOf_iff {inp : AlgInput} (hS : S10 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    (∃ cs, linOf inp.C.n (gcertOf inp) = .sol cs) ↔ ∃ v : L, v′ = R.gVal - g0Val R := by
  sorry

/-- **M1-D25. The run's concrete antiderivatives** (stubs): `antiderOf c cs = h + Σ c_{ji} xⁱ vⱼ` of
the `y^{≥1}` part, from the GI certificate's Hermite witness and the solution `cs`; `ratAnti inp`
is the rational part of `integrateRational` on `g₀` (on `S₁⁰` its log part is empty). -/
def antiderOf (c : GCert) (cs : List ℚ) : AElt := sorry

def ratAnti (inp : AlgInput) : AElt := sorry

/-- **M1-S24s (the `integral` answer is right; the re-review's M-1).** The restatement of GI's
`GReal.lin_sol_deriv` through the entry points: with the run's certificate passing `checkHerm`,
`checkLP` on the run-computed `D∞`, and `checkLinG` with `lin = .sol cs`, the run's concrete
antiderivative, plus `g₀`'s rational integral, differentiates to `g`. -/
theorem lin_sol_derivP {inp : AlgInput} (hS : S10 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hh : checkHerm inp.C (powB inp.C.n) (derivOf inp.C) (gcertOf inp).g (gcertOf inp).hw = true)
    (mD : Mults) (hmD : dInf inp.C (gcertOf inp) = some mD)
    (hL : checkLP inp.C (gcertOf inp).s mD (gcertOf inp).lc = true)
    (hlin : checkLinG inp.C.n (gcertOf inp) = true) (cs : List ℚ) (hcs : (gcertOf inp).lin = .sol cs)
    (ρ : Ck) :
    (R.eval ρ (antiderOf (gcertOf inp) cs) + R.eval ρ (ratAnti inp))′ = R.gVal := by
  sorry

/-! ### P5. The residues and the log part (Trager Ch. 5) -/

/-- **M1-D14. The residue polynomial** `R(Z)` of the `y^{≥1}` part (Trager pp. 56–58:
`R(Z) = res_x(res_y(Z·D′ − G, yⁿ − T), D)` for its Hermite remainder `G/D`; at infinity after
`x = 1/z`), computed; applied to `upper inp` (M1-S22). -/
def resPoly (inp : AlgInput) : PQ := sorry

/-- **M1-D14b. The rational part's residue polynomial** (Rothstein–Trager for `g₀ = num₀/den`
after Hermite: `res_x(D, N − Z·D′)`, `Risch.Poly.resultant`), computed. -/
def resPolyQ (inp : AlgInput) : PQ := sorry

/-- **Amendment A item 4. The reduced input:** the numerator reduced mod `yⁿ − T`. -/
def red (inp : AlgInput) : AlgInput := { inp with num := yreduce inp.C.n inp.C.low inp.num }

/-- **M1-D15. The residue clauses, decided:** rational iff every irreducible factor (F1's
`factorQ`) of both residue polynomials is linear; residue-free iff both are monomials in `Z`. -/
def resRational (inp : AlgInput) : Bool :=  -- amended (amendment A item 4): on `red inp`
  (factorQ (resPolyQ (red inp))).all (fun fe => fe.1.natDegree == 1) &&
  (factorQ (resPoly (upper (red inp)))).all fun fe => fe.1.natDegree == 1

def isMonoZ (P : PQ) : Bool := P != 0 && (List.range P.natDegree).all fun i => P.coeff i == 0

def resZero (inp : AlgInput) : Bool :=  -- amended (amendment A item 4): on `red inp`
  isMonoZ (resPolyQ (red inp)) && isMonoZ (resPoly (upper (red inp)))

/-- **M1-S13 (`S₁`'s residue clause is decided).** -/
theorem resRational_iff (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    resRational inp = true ↔ RationalResidues inp := by
  sorry

/-- **M1-S13⁰ (`S₁⁰`'s residue clause is decided).** -/
theorem resZero_iff (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    resZero inp = true ↔ ResidueFree inp := by
  sorry

/-- **M1-S9 (Trager's step on G5's curves, rational residues; generalizes `trager_core`),** on the
`y^{≥1}` part (M1-S21): if it has an elementary integral, a multiple of its residue divisor is
principal. -/
theorem trager_super {inp : AlgInput} (hS : S1 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res (R.gVal - g0Val R) := by
  sorry

/-- **M1-D13. The principality decision over `ℚ`** (`L(D)` by linear algebra on the power basis,
Hess Thm 5.1; the answer checked by `checkPrinP`), returning a certificate or `none`. -/
def prinOf (C : Curve) (s : WSupp) (mD : Mults) : Option PCert := sorry

/-- **M1-S11 (the principality decision is sound and complete; against `checkSuppP` and
`checkPrinP`, review H-1).** -/
theorem prinOf_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults) (hm : checkMults s mD = true) :
    (∀ pc, prinOf C s mD = some pc → checkPrinP C s mD ⟨[], []⟩ pc = true) ∧
    ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s mD ∧ PrincipalRel C E 0 a) →
      (prinOf C s mD).isSome) := by
  sorry

/-! ### The bridges (review H-2: the step-6.4 argument's two links, as signatures) -/

/-- **M1-D21. The embedding** `embR R : FF C → L` of a realization (`x ↦ R.x`, `y ↦ R.y`). -/
noncomputable def embR {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) :
    FF inp.C →+* L := sorry

/-- `p` lies over `P` with index `k`: orders scale by `k` (Place.val is `exp(−ord)`). -/
def DOver {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (P : Place inp.C) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C P a = WithZero.exp (-j) →
    (p.φ (embR R a)).order = (k : ℤ) * j

/-- **M1-S18 (bridge 2: `DPlace` orders agree with `Place C` multiplicities).** Every `DPlace` of
a realization lies over a place of `FF C`. -/
theorem dplace_over {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ∃ (P : Place inp.C) (k : ℕ), DOver R p P k := by
  sorry

/-- **M1-D22. The residue divisor's support and multiplicities**, computed by the run from the
roots of `R(Z)` (rational on `S₁`), their common denominator `m`, and the places over the factors
of the remainder's denominator (P3). -/
def resDivOf (F : FactorDeliverable) (inp : AlgInput) : ℕ × WSupp × Mults := sorry

/-- **M1-S19 (bridge 1: the computed `wdivFun` is the residue divisor).** At every `DPlace` over a
place `P` with index `k`, `m` times the residue of the `y^{≥1}` part is `k` times the computed
multiplicity at `P`. -/
theorem resDiv_spec (F : FactorDeliverable) {inp : AlgInput} (hS : S1 inp)
    [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : Place inp.C)
    (k : ℕ) (hp : DOver R p P k) :
    ((resDivOf F inp).1 : Ck) * p.res (R.gVal - g0Val R) =
      (k : Ck) * (wdivFun inp.C (resDivOf F inp).2.1 (resDivOf F inp).2.2 P : Ck) := by
  sorry

/-! ### P6. The torsion decision (Trager Ch. 6; G5's F-S2 without a base point) -/

/-- **M1-S23 (good primes exist without a base point; review L-2).** From
`Nat.exists_prime_gt_modEq_one` past the denominators of `f`, `s`, `t` and the numerator and
denominator of `lc f`. -/
theorem exists_goodRed5 (C : Curve) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : ℕ) :
    ∃ p, B < p ∧ goodRed5 p C.n f gw = true := by
  sorry

/-- The fuel for the order search: `(n·(p^g + 1) + n)^g` (an unproved reading; it only bounds the
search, so an overestimate is harmless given M1-S10s). -/
def ordFuel (p n d : ℕ) : ℕ := (n * (p ^ supGenus n d + 1) + n) ^ supGenus n d

/-- **M1-D10. The order of `D̄`** on the reduced curve: the least `N ≤ fuel` with `N·D̄` principal
over `𝔽_p` (an `L(·)` computation over `𝔽_q`, Hess Thm 5.1), or `none`. -/
def ordRed (p : ℕ) [Fact p.Prime] (C : Curve) (s : WSupp) (m : Mults) (fuel : ℕ) : Option ℕ :=
  sorry

/-- **M1-S10s (the order search is sound; review H-2).** -/
theorem ordRed_sound (p : ℕ) [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (fuel N : ℕ) (hN : ordRed p C s m fuel = some N)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    1 ≤ N ∧ LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0 := by
  sorry

/-- **M1-S10 (the order search is complete; review H-2: with the same hypotheses).** -/
theorem ordRed_complete (p : ℕ) [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)]
    (f : PQ) (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (fuel : ℕ) (hfuel : ordFuel p C.n f.natDegree ≤ fuel) :
    ∃ N, ordRed p C s m fuel = some N := by
  sorry

/-- **M1-S12 (TD-S, the research statement; the spike before M1a, review M-3).** For a good odd
prime `p`, a degree-0 divisor `D` and `N ≥ 1` with `N·D̄` principal on the reduced curve: `N·D` is
principal over `ℚ` iff `D` is torsion. No base point. -/
theorem torsion_iff_red (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp5 : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (D : Divisor C) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
      (N • redDiv (p := p) C f D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  sorry

/-! ### D5's fallback: a fixed-rule base point, computed from the input (review M-3 (d)) -/

/-- The integer `n`-th root, if `a` is a perfect `n`-th power (binary search). -/
def iroot (n a : ℕ) : Option ℕ :=
  let rec go (lo hi : ℕ) : ℕ → ℕ
    | 0 => lo
    | fuel + 1 => if hi ≤ lo + 1 then lo else
        let mid := (lo + hi) / 2
        if mid ^ n ≤ a then go mid hi fuel else go lo mid fuel
  let r := go 0 (a + 1) (Nat.log2 (a + 1) + 2)
  if r ^ n = a then some r else none

/-- A rational `n`-th root (`n ≥ 1`), if one exists. -/
def ratRoot (n : ℕ) (q : ℚ) : Option ℚ :=
  if q < 0 then
    if n % 2 = 1 then (ratRoot.pos n (-q)).map (- ·) else none
  else ratRoot.pos n q
where pos (n : ℕ) (q : ℚ) : Option ℚ :=
  match iroot n q.num.toNat, iroot n q.den with
  | some a, some b => some ((a : ℚ) / b)
  | _, _ => none

/-- **M1-D23. The fixed-rule base point:** the first `x₀ ∈ [0, 1, −1, 2, −2]` with `T(x₀)` a
nonzero `n`-th power `y₀ⁿ` in `ℚ` and `(x₀, y₀)` not a Weierstrass point (`nonWeier5`). -/
def basePt (C : Curve) : Option (ℚ × ℚ) :=
  match superF C with
  | some T => ([0, 1, -1, 2, -2] : List ℚ).firstM fun x₀ =>
      if T.eval x₀ = 0 then none else
        (ratRoot C.n (T.eval x₀)).bind fun y₀ =>
          if nonWeier5 C.n T x₀ y₀ then some (x₀, y₀) else none
  | none => none

/-- **M1-D3ᵇ. The fallback scope** (used only if TD-S fails; decidable on the input, R1). -/
def S1b (inp : AlgInput) : Prop := S1 inp ∧ (basePt inp.C).isSome = true

/-! ## The runs and the headlines (rule R2: computable `def`s) -/

/-- **M1-D20⁰. The first milestone's run** (stage M1⁰). Placeholder body in the draft. -/
def integrateM10 : (inp : AlgInput) → AlgResult inp := fun _ => .refused .outOfScope

/-- **M1-S20⁰ (the first milestone's headline).** -/
theorem completeOn_M10 : CompleteOn S10 integrateM10 := by
  sorry

/-- **M1-D20. The milestone's run** (assembled at stage M1g; no producer argument). Placeholder. -/
def integrateM1 : (inp : AlgInput) → AlgResult inp := fun _ => .refused .outOfScope

/-- **M1-S20 (the milestone headline).** -/
theorem completeOn_M1 : CompleteOn S1 integrateM1 := by
  sorry

end Risch.AlgC.M1
```

## Appendix B: the tests (`~/scratch/adr54/v3/TestsBody.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0054 v3: tests (appended to the draft by the harness) -/

namespace Risch.AlgC.M1.T54
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

-- the scope's curves (M1-D1): in scope
#guard superM1 (sup 2 (q [1, 0, 0, 1]))                 -- y² = x³ + 1 (genus 1)
#guard superM1 (sup 3 (q [1, 0, 1]))                    -- y³ = x² + 1 (genus 1)
#guard superM1 (sup 2 (q [1, 0, 0, 0, 0, 1]))           -- y² = x⁵ + 1 (genus 2)
#guard superM1 (sup 9 (q [-1, 1]))  = false             -- y⁹ = x − 1: genus 0, out of scope
#guard superM1 (sup 2 (q [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) = false  -- x⁹(x+1): not squarefree
#guard superM1 (sup 2 (q [1, 0, 0, 0, 1])) = false     -- y² = x⁴ + 1: gcd(2, 4) = 2
#guard superM1 (sup 2 (q [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) = false  -- genus 5
#guard superM1 (sup 3 (q [0, 0, 1])) = false            -- y³ = x²: not squarefree
#guard superM1 ⟨2, [q [-1, 0, 0, 1], q [1]]⟩ = false   -- y² + y = x³ + 1: not of the form yⁿ = T
#guard sqfreeQ (q [1, 0, 0, 1]) && !sqfreeQ (q [1, 2, 1])

-- P1: the Eisenstein witness passes on the scope (M1-S1) ...
#guard checkEis (sup 2 (q [1, 0, 0, 1])) (eisOf (sup 2 (q [1, 0, 0, 1])))
#guard checkEis (sup 3 (q [1, 0, 1])) (eisOf (sup 3 (q [1, 0, 1])))
#guard checkEis (sup 7 (q [1, 1, 1])) (eisOf (sup 7 (q [1, 1, 1])))   -- y⁷ = x² + x + 1 (genus 3)
-- ... and fails off it (negative controls: not squarefree; not superelliptic)
#guard !checkEis (sup 2 (q [1, 2, 1])) (eisOf (sup 2 (q [1, 2, 1])))
#guard !checkEis ⟨2, [q [-1, 0, 0, 1], q [1]]⟩ (eisOf ⟨2, [q [-1, 0, 0, 1], q [1]]⟩)
-- P1 as a computable service (R2, review L-1): through the instance
#guard curveService.check (sup 2 (q [1, 0, 0, 1])) (curveService.produce (sup 2 (q [1, 0, 0, 1])))
#guard !curveService.check (sup 2 (q [1, 2, 1])) (curveService.produce (sup 2 (q [1, 2, 1])))

-- P2 (review H-1, M-1): the computed structure constants pass (c0)–(c1), both sides, up to n = 9
-- (the Round-2 (c4) loop would need 9⁹ products here)
#guard checkC01 (sup 2 (q [1, 0, 0, 1])) (powB 2) (mcPow (sup 2 (q [1, 0, 0, 1])))
#guard checkC01 (sup 3 (q [1, 0, 1])) (powB 3) (mcPow (sup 3 (q [1, 0, 1])))
#guard checkC01 (sup 9 (q [1, 0, 1])) (powB 9) (mcPow (sup 9 (q [1, 0, 1])))      -- y⁹ = x² + 1
#guard checkC01 (sup 2 (q [1, 0, 0, 1])).atInf (biInf (sup 2 (q [1, 0, 0, 1]))) (mcInf (sup 2 (q [1, 0, 0, 1])))
#guard checkC01 (sup 3 (q [1, 0, 0, 0, 1])).atInf (biInf (sup 3 (q [1, 0, 0, 0, 1])))
  (mcInf (sup 3 (q [1, 0, 0, 0, 1])))                                               -- y³ = x⁴ + 1
#guard checkC01 (sup 9 (q [1, 0, 1])).atInf (biInf (sup 9 (q [1, 0, 1]))) (mcInf (sup 9 (q [1, 0, 1])))
#guard checkC01 (sup 7 (q [1, 1, 1])).atInf (biInf (sup 7 (q [1, 1, 1]))) (mcInf (sup 7 (q [1, 1, 1])))
#guard checkC01 (sup 2 (q [1, 0, 0, 0, 0, 1])).atInf (biInf (sup 2 (q [1, 0, 0, 0, 0, 1])))
  (mcInf (sup 2 (q [1, 0, 0, 0, 0, 1])))                                           -- y² = x⁵ + 1
-- the closed form at infinity: y⁹ = x² + 1 has r = 9 − 2 = 7, aᵢ = ⌊7i/9⌋
#guard infA (sup 9 (q [1, 0, 1])) == [0, 0, 1, 2, 3, 3, 4, 5, 6]
-- forgeries rejected (rule 9b): the default constants (H-1's mc = default), the power basis's
-- constants used at infinity, and the infinity constants with one exponent raised
#guard !checkC01 (sup 2 (q [1, 0, 0, 1])) (powB 2) default
#guard !checkC01 (sup 9 (q [1, 0, 1])).atInf (biInf (sup 9 (q [1, 0, 1]))) (mcPow (sup 9 (q [1, 0, 1])))
#guard !checkC01 (sup 9 (q [1, 0, 1])).atInf ⟨(powB 9).num, [1, 1, pX, pX ^ 2, pX ^ 3, pX ^ 4, pX ^ 4, pX ^ 5, pX ^ 6]⟩
  (mcDiag 9 (-((sup 9 (q [1, 0, 1])).atInf.low.getD 0 0)) [0, 0, 1, 2, 3, 4, 4, 5, 6])
-- the vacuous-unit forgery (review H-1, permanent): with `mc = default` the unit check of
-- `checkPrin` passes for the non-unit pair u = 5 + 7y, u' = 11 + 13x·y on y² = x³ + 1 ...
#guard leqN 2 (prodCoords 2 default [5, 7] [11, 13 * pX]) (lscale 3 (default : MaxCert).one)
-- ... and `checkPrinP`'s constants reject it, while a genuine unit pair (y · y = x³ + 1 = δδ') passes
#guard !leqN 2 (prodCoords 2 (mcPow (sup 2 (q [1, 0, 0, 1]))) [5, 7] [11, 13 * pX])
  (lscale 3 (mcPow (sup 2 (q [1, 0, 0, 1]))).one)
#guard leqN 2 (prodCoords 2 (mcPow (sup 2 (q [1, 0, 0, 1]))) [0, 1] [0, 1])
  (lscale (q [1, 0, 0, 1]) (mcPow (sup 2 (q [1, 0, 0, 1]))).one)

-- the support entry point is satisfiable (review H-1: v1's hypotheses were not): ADR 0029's own
-- fibre at infinity for y³ = x⁴ + 1 (Test/Adr29Checks.lean, verbatim), whose basis is `biInf`
def C_pic : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩
def Bi_pic : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩
def PW_pic_pinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }
def FWi_pic : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic_pinf], []⟩
#guard superM1 C_pic && C_pic.n == 3 && C_pic.low == (sup 3 (q [1, 0, 0, 0, 1])).low
#guard Bi_pic.den == (biInf C_pic).den && Bi_pic.num == (biInf C_pic).num
#guard checkSuppP C_pic ⟨[], FWi_pic⟩
-- forgeries: the fibre emptied; the fibre over t passed off as a finite fibre with the same π;
-- the support on a curve outside the scope
#guard !checkSuppP C_pic ⟨[], { FWi_pic with places := [] }⟩
#guard !checkSuppP C_pic ⟨[FWi_pic], FWi_pic⟩
#guard !checkSuppP (sup 2 (q [1, 2, 1])) ⟨[], FWi_pic⟩
-- the re-review's forgery (L-1, permanent; rule 9b): y³ = x⁴ + x³ (T = x³(x + 1), not squarefree, so
-- outside the scope) with the same r = 2 at infinity and a fibre at infinity that passes every
-- other check (w = s²(1 + s³)^{1/3}, 24 terms, in ADR 0029's format from PW_pic_pinf; the re-review's
-- a/tail.lean, verbatim): only `superM1` rejects it (mutant M12)
def C_bad : Curve := sup 3 (q [0, 0, 0, 1, 1])
def PW_bad : PlaceW := { PW_pic_pinf with ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-154/6561 : ℚ)], (0 : PQ), (0 : PQ), ofList [(374/19683 : ℚ)]] }
def FWi_bad : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_bad], []⟩
#guard superM1 C_bad = false
#guard checkC01 C_bad (powB 3) (mcPow C_bad)
#guard checkC01 C_bad.atInf (biInf C_bad) (mcInf C_bad)
#guard checkFibre C_bad.atInf (biInf C_bad) FWi_bad
-- so checkSuppP without its superM1 conjunct accepts this support: the guard below catches M12
#guard !checkSuppP C_bad ⟨[], FWi_bad⟩
-- the principal-divisor entry point on that support: the trivial certificate (a = 1, D = E = 0)
-- passes; the forgery "(x) = −3∞" (ord_∞ x = −3 is right, but x has zeros over x = 0, which
-- nothing lists) passes every order check, and is rejected only by the unit check that reads the
-- computed constants (review H-1: with `mc = default` it would pass; mutant M14)
#guard checkPrinP C_pic ⟨[], FWi_pic⟩ ⟨[], [0]⟩ ⟨[], [0]⟩ ⟨[1, 0, 0], [], [1, 0, 0], []⟩
#guard ordInf C_pic (powB 3) 1 PW_pic_pinf [pX, 0, 0] == some (-3)
#guard !checkPrinP C_pic ⟨[], FWi_pic⟩ ⟨[], [-3]⟩ ⟨[], [0]⟩ ⟨[pX, 0, 0], [], [pX, 0, 0], []⟩

-- D5's fallback base point (review M-3 (d)): computed from the input by a fixed rule
#guard iroot 3 27 == some 3 && iroot 2 2 == none && iroot 5 0 == some 0 && iroot 2 1 == some 1
#guard ratRoot 3 (-8/27) == some (-2/3) && ratRoot 2 (-4) == none && ratRoot 2 (9/4) == some (3/2)
#guard basePt (sup 2 (q [1, 0, 0, 1])) == some (0, 1)           -- y² = x³ + 1: (0, 1)
#guard basePt (sup 2 (q [7, 0, 0, 1])) == none                  -- y² = x³ + 7: no point at x₀ ∈ {0, ±1, ±2}
#guard basePt (sup 2 (q [1, 0, 1, 0, 0, 1])) == some (0, 1)    -- y² = x⁵ + x² + 1 (genus 2)
#guard basePt (sup 2 (q [0, 1])) == some (1, 1)                -- y² = x (genus 0): T(0) = 0 skipped

-- R1, L-2 of ADR 0052: the scopes have valid inputs (the zero integrand on y² = x³ + 1). The
-- curve fact is evaluated by `native_decide` (CompPoly's polynomial arithmetic is well-founded
-- recursion, which the kernel does not reduce; tests only, never in `Risch/`); the denominator by
-- the kernel (review L-4)
def zeroInp : AlgInput := ⟨sup 2 (q [1, 0, 0, 1]), [0], 1⟩
theorem zeroInp_super : superM1 zeroInp.C = true := by native_decide
theorem zeroInp_den : zeroInp.den ≠ 0 := one_ne_zero
theorem zeroInp_gVal {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal zeroInp Ck L) : R.gVal = 0 := by
  simp [AlgReal.gVal, zeroInp, AlgReal.vx, CPolynomial.toPoly_zero]
theorem zeroInp_res : RationalResidues zeroInp := by
  intro Ck L _ _ _ _ _ _ _ R p
  refine ⟨0, ?_⟩
  rw [zeroInp_gVal, map_zero]
  simp [DPlace.res, Risch.Hyp.Laurent.res]
theorem zeroInp_free : ResidueFree zeroInp := by
  intro Ck L _ _ _ _ _ _ _ R p
  rw [zeroInp_gVal]
  simp [DPlace.res, Risch.Hyp.Laurent.res]
example : S1 zeroInp := ⟨zeroInp_super, zeroInp_den, zeroInp_res⟩
example : S10 zeroInp := ⟨zeroInp_super, zeroInp_den, zeroInp_free⟩
-- so the refuse-everything placeholder runs are not complete (the runs must answer)
example : ¬ CompleteOn S1 integrateM1 := fun h =>
  h.total zeroInp (valid_of_superM1 zeroInp zeroInp_super zeroInp_den)
    ⟨zeroInp_super, zeroInp_den, zeroInp_res⟩ .outOfScope rfl
example : ¬ CompleteOn S10 integrateM10 := fun h =>
  h.total zeroInp (valid_of_superM1 zeroInp zeroInp_super zeroInp_den)
    ⟨zeroInp_super, zeroInp_den, zeroInp_free⟩ .outOfScope rfl

-- the scopes' definitions, pinned (a change to M1-D1–M1-D3⁰ stops these compiling)
example (inp : AlgInput) :
    S1 inp = (superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp) := rfl
example (inp : AlgInput) :
    S10 inp = (superM1 inp.C = true ∧ inp.den ≠ 0 ∧ ResidueFree inp) := rfl
example (inp : AlgInput) : RationalResidues inp =
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
      p.res R.gVal ∈ Set.range (algebraMap ℚ Ck) := rfl
example (inp : AlgInput) : ResidueFree inp =
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L), p.res R.gVal = 0 := rfl
example (C : Curve) : superM1 C = (inScope5 C && match superF C with
    | some T => sqfreeQ T
    | none => false) := rfl
example (inp : AlgInput) : S1b inp = (S1 inp ∧ (basePt inp.C).isSome = true) := rfl
-- the residue clauses, as decided (M1-D15); the stubs are made irreducible so that `rfl` does not
-- unfold them (a `sorry` body would make `resPoly inp` and `resPoly (upper inp)` defeq: P7)
attribute [irreducible] resPoly resPolyQ
example (inp : AlgInput) : resRational inp =
    ((factorQ (resPolyQ inp)).all (fun fe => fe.1.natDegree == 1) &&
     (factorQ (resPoly (upper inp))).all fun fe => fe.1.natDegree == 1) := rfl
example (inp : AlgInput) : resZero inp = (isMonoZ (resPolyQ inp) && isMonoZ (resPoly (upper inp))) := rfl
#guard isMonoZ (q [0, 0, 3]) && !isMonoZ (q [1, 0, 3]) && !isMonoZ 0 && isMonoZ (q [2])
-- the split keeps the curve and the denominator, and drops only y⁰
#guard (upper ⟨sup 2 (q [1, 0, 0, 1]), [q [1], q [0, 1]], q [1, 1]⟩).num == [0, q [0, 1]]
-- P1 as a service: its producer and checker
example : curveService.produce = eisOf ∧ curveService.check = checkEis := ⟨rfl, rfl⟩

end Risch.AlgC.M1.T54
```

## Note (2026-12-19): section hypotheses the proved statements leave out (`Risch.Lint.DroppedHyp`)

- `Risch.AlgC.M1.dom_aff` leaves out the section's `hint` (amendment E, RISCH-0054-5): none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.

Lean leaves a section `variable` out of a theorem whose statement does not mention it. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only, and each statement's elaborated binders were listed (a `run_cmd` over `forallTelescope`). Recorded at the lead's request (2026-12-19); the fix (`include … in` or `omit … in`) is deferred, and the entries are in the proposed linter's baseline (`Risch/Lint/DroppedHypBaseline.lean`, branch `lint-dropped-hyp`).

# ADR 0068 AC-3 on main: facts for the README's parametric passages

AC-3 merged to main at `bc0c3d43` (CI record `901fd977`, local CI passed 2026-12-15). Library:
`Risch/Analytic/Coverage3.lean`, `Coverage3b.lean`, `Coverage3c.lean`. Every theorem below depends only on
`propext`, `Classical.choice`, `Quot.sound`. ADR 0068 §12–§14.

## What is proved (three levels for `notElementary`, as the lead specified)

At a real point `r` with real parameter values (`RealK κ`), for an in-scope input (`S2bIn`, defined at `cS r`):

1. **Unconditional** for `viaP` and `ranAbs` answers: `runE_notElementary_germ_U`: after `runE` answers
   `notElementary`, no elementary germ at `r` is an antiderivative of the input's germ.
2. **Under ledger independence** (`LedgerIndep`, the Schanuel boundary) for `ranGen` answers too:
   `runE_notElementary_germ_I` (also needs `NoWitRun`).
3. **Given its hypothesis** for `ranRel` (radical) answers: `runE_notElementary_germ_N1` (the hypothesis `HypRad` at
   `cS r` is assumed, not discharged).

The general form `integrateE_notElementary_germ` holds in any exp/log structure on `M z₀`, for sound run parameters
and answers whose certificate has unit scales (`UnitScales`); in scope `runE`'s certificates always do
(`runE_unitScales`). **Not covered:** answers outside the class whose certificate rescales an exp generator.

`integral` answers (AC-3b): `runE_integral_germ_U` (`viaP`/`ranAbs`, unconditional), `runE_integral_germ_I`
(`ranGen`, under `LedgerIndep`): a realization in `M r` sends the integrand to the input's germ, and for every choice
of local logarithms the certificate's antiderivative germ differentiates to it. `ranRel`'s `integral` answers: not
covered.

Intervals (AC-3c): `realForm_cross_K` is proved for any checked certificate over a parameter field, given a coherent
family of realizations along an open interval; applying it to `runE`'s answers on an interval is **not done** (ADR
0068 §5, +400–800).

## Candidate wording (for whoever edits the README)

Lines 47–48, replacing "…except on the parametric side.":
> A `notElementary` answer rules out an antiderivative that is elementary on any interval (AC-1). On the parametric
> side the same holds as germs at a real point: unconditionally for answers through the producer or a descent,
> under the independence of the constants for generic answers, and given its hypothesis for radical answers (AC-3).

Lines 68–70 ("An analytic reading of the parametric side's answers … in progress."), replacing:
> - The parametric side's answers on intervals: AC-3 reads them as germs at a point; the interval form is proved
>   only for a given coherent family of realizations, not yet for `runE`'s answers (ADR 0068 §5).

Lines 228–232 ("What is proved at such a reading … (in progress)."), replacing:
> At such a reading, the answers' hypotheses are discharged (`hyp_real`, `hyp_real_indep`), and the answers transfer
> to germs (ADR 0068 AC-3): after a `notElementary` answer no elementary germ at `r` is an antiderivative,
> unconditionally for `viaP`/`ranAbs` (`runE_notElementary_germ_U`), under `LedgerIndep` for `ranGen`
> (`runE_notElementary_germ_I`), and given its hypothesis for `ranRel` (`runE_notElementary_germ_N1`); an `integral`
> answer's certificate is an antiderivative germ (`runE_integral_germ_U`, `_I`). The proof restricts `cS r` to the
> field the input's values generate; it needs the certificate's exp generators unscaled, which holds in scope
> (`runE_unitScales`).

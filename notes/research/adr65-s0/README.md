# ADR 0065 §28.56 S0: Rubi's parametric algebraic entries, measured (untrusted; 2026-12-23)

Records for S0 (the lead, 2026-12-23): the entries of Rubi's "1 Algebraic functions" files (`sources/rubi-algebraic/`)
as they are, parsed with `s0_parse.py` (sympy's Mathematica parser, data never run); a seeded stratified random
sample (`s0_sample.py`, seed 20261223, strata = file × number of radicals 0/1/2+, proportional allocation;
`s0_sample.json` holds the stratum sizes and the 2,005 sampled ids); each sampled entry with a radical classified
through the tool's class C input builder at two seeded specializations of its parameters (text substitution, every
value parenthesized; draw 1 |p| ≤ 9, q ≤ 7; draw 2 11 ≤ |p|, q ≤ 97; 20 s limit; `s0_run_sample.py`, compiled
harness `s0cls`), combined by the lead's rule (the more general draw: higher genus, irreducible over reducible);
the tool today on the raw text. `s0_sample_report.py` gives stratified shares with 95% margins
(`s0_report_final.txt`). `s0_constant_radicals_v2.json`: over all 17,484 entries, those whose radicals are only of
constants (strict), only of constants after removing perfect powers of x (e.g. `sqrt(c*x^2)`), or mixed.
The scripts read and write `~/scratch/adr65/params/s0/`; they are kept here as the record, not run by any check.
`s0_rename.py` (the lead, 2026-12-23; rule 14 record in ADR 0065 §28.56): Rubi's coefficient names `e` and `i`
renamed in the 639 sampled entries that use them (whole-token substitution, first unused letter of k, q, r, s, u, v,
w, z), and the tool rerun on the renamed text; `s0_renamed_e_i.json` holds each entry's old text, new text and map,
`s0_renamed_runs.json` the new verdicts.

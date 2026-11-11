# Rubi trig triage (untrusted, planning; lead, 2026-11-11)

Output of `~/venvs/risch/bin/python -I notes/research/rubi-trig-triage.py sources/rubi-trig --jobs 4 --timeout 60` (exit 0; `--selftest`: 13 cases, 0 failures). Classes and their order: the script's docstring. Not run in Lean.

```
entries: 22339; parameter-free: 712
| section | M2-I reach | elementary, no certificate | constants | full M2 | radicals | not exp/log | no result | parse error | total |
|---|---|---|---|---|---|---|---|---|---|
| 4.1 | 7 | 7 | 0 | 7 | 19 | 0 | 4 | 0 | 44 |
| 4.2 | 20 | 12 | 0 | 6 | 44 | 0 | 5 | 0 | 87 |
| 4.3 | 11 | 1 | 0 | 0 | 8 | 0 | 0 | 0 | 20 |
| 4.4 | 22 | 1 | 0 | 0 | 22 | 0 | 0 | 0 | 45 |
| 4.5 | 0 | 0 | 0 | 0 | 11 | 0 | 0 | 0 | 11 |
| 4.6 | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 21 |
| 4.7 | 303 | 82 | 4 | 12 | 83 | 0 | 0 | 0 | 484 |
| all | 363 | 103 | 4 | 25 | 208 | 0 | 9 | 0 | 712 |
elementary, no certificate, by reason:
     99  constants outside Q(i) in G
      1  exact check fails: exp of a constant I (not in Q(i))
      1  producer: non-integer power N**sec(x) (algebraic: out of scope)
      1  producer: non-integer power N**csc(N*x) (algebraic: out of scope)
      1  producer: non-integer power N**sin(x) (algebraic: out of scope)
```

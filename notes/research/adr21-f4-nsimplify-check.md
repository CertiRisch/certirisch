# ADR 0021 F4: the log-relation flag over ℚ(i), `nsimplify` against exact evaluation (2026-11-13)

Output of `~/venvs/risch/bin/python -I notes/research/adr21-f4-nsimplify-check.py` (exit 0), untrusted:

```
388 entries
flag differs or error: [('T-4.7.6-159 (exact check fails: exp of a constant I (not in Q(i)))', 'error', 'Reject', None), ('T-4.7.7-1425 (producer: non-integer power N**sec(x) (algebraic: out of scope))', 'error', 'Reject', None), ('T-4.7.7-1437 (producer: non-integer power N**csc(N*x) (algebraic: out of scope))', 'error', 'Reject', None), ('T-4.7.7-1631 (producer: non-integer power N**sin(x) (algebraic: out of scope))', 'error', 'Reject', None)]
flagged (either method): []
summary: 388 entries, 384 identical flags, 4 different or error, 0 flagged
```

Negative control: on the `B-4.7.7-1380` tower over `ℚ(i, √195)` (where `nsimplify` returned 0 for a nonzero value), `nsimplify` flags a relation and exact evaluation does not: the comparison reports a difference.

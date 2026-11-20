# ADR 0039 M5: the run over K0 = Q against risch on P10's entries (57 entries, per-entry limit 300 s, 10 jobs, no lock; times are information only)

| entries | k0 = risch (verdict and certificate) | integral | notElementary |
|---|---|---|---|
| 57 | 57 | 40 | 17 |

| path | ms (median, max) | peak RSS MB (median, max) |
|---|---|---|
| risch | (20.812, 1779.144) | (82.0, 83.1) |
| k0 | (24.462, 1713.343) | (82.2, 83.1) |
| k0pert | (0.092, 5.412) | (81.9, 82.8) |

integral certificates re-checked: 80
perturbation changed 38 verdicts: H-nested-log, H-repeated-pole-log, S-prim-log, S-ri-logxx, S-ri-logsqrt, R-log-166, R-log-269, R-log-271, R-log-274, R-log-278, R-log-280, R-log-283, R-log-284, R-log-286, R-log-290, R-log-435, R-log-449, R-log-451, R-log-452, R-log-453, R-log-476, R-log-484, R-log-486, R-log-487, R-log-488, R-log-489, R-log-511, R-log-513, R-log-514, R-log-515, R-log-518, R-log-532, R-log-534, R-log-535, R-log-537, R-log-567, R-log-570, R-log-576
problems: 0

## Timing (trigger 5; 57 entries, 5 alternated reps, one process at a time, under the gate lock)

sum of per-entry medians: risch 5616.398 ms, k0 6210.881 ms, ratio 1.1058 (trigger at 1.1)
problems: 1
- trigger 5: k0 is 10.6% slower than risch (> 10%)

## Timing (trigger 5; 57 entries, 5 alternated reps, one process at a time, under the gate lock)

sum of per-entry medians: risch 5613.18 ms, k0 6196.839 ms, ratio 1.104 (trigger at 1.1)
problems: 1
- trigger 5: k0 is 10.4% slower than risch (> 10%)

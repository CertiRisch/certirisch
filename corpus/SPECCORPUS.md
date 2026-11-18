# ADR 0036 M5: specification path vs risch (173 entries, per-entry limit 300 s, 10 jobs, no lock; times are information only)

| route | entries | spec = risch | integral | notElementary |
|---|---|---|---|---|
| ? | 1 | 0 | 0 | 0 |
| P10 | 57 | 57 | 40 | 17 |
| P11a | 109 | 109 | 80 | 29 |
| P11b | 6 | 6 | 2 | 4 |

| route | risch ms (median, max) | spec ms (median, max) | risch peak RSS MB (median, max) | spec peak RSS MB (median, max) |
|---|---|---|---|---|
| P10 | (23.713, 1906.563) | (23.494, 1781.906) | (81.4, 83.1) | (81.5, 82.9) |
| P11a | (31.244, 98754.273) | (30.266, 98638.888) | (81.5, 84.6) | (81.8, 84.6) |
| P11b | (511.943, 947.213) | (523.12, 1062.985) | (82.35, 82.9) | (82.2, 83.0) |

integral certificates re-checked: 244
perturbation changed 80 verdicts: X-expx-1x, H-exp-x-plus-logx, H-nested-exp, H-repeated-pole, S-hexp-x, S-hexp-ratexp, S-hexp-expexp, S-hexp-e9, S-hexp-x2ex, S-hexp-1pt, S-ri-float, R-exp-15, R-exp-81, R-exp-82, R-exp-195, R-exp-302, R-exp-800, R-exp-801, R-exp-802, R-exp-803, R-exp-834, R-exp-835, R-exp-844, R-exp-1048, R-exp-1049, R-exp-1050, R-exp-1052, R-exp-1055, R-exp-1062, R-exp-1064, R-exp-1066, R-exp-1067, R-exp-1068, R-exp-1075, R-exp-1076, R-exp-1079, R-exp-1085, R-exp-1094, R-exp-1095, R-exp-1104, R-exp-1105, R-exp-1108, R-exp-1109, R-exp-1116, R-exp-1117, R-exp-1125, R-exp-1126, R-exp-1128, R-exp-1129, R-exp-1138, R-exp-1139, R-exp-1153, R-exp-1154, R-exp-1161, R-exp-1162, R-exp-1163, R-exp-1183, R-exp-1184, R-exp-1188, R-exp-1189, R-exp-1190, R-exp-1194, R-exp-1196, R-exp-1197, R-exp-1198, R-exp-1201, R-exp-1202, R-exp-1203, R-exp-1206, R-exp-1207, R-exp-1210, R-exp-1211, R-exp-1220, R-exp-1221, R-exp-1222, R-exp-1227, R-exp-1229, R-exp-1237, R-exp-1261, R-log-299
problems: 3
- S-issue23948: risch timeout
- S-issue23948: spec timeout
- S-issue23948: pert timeout

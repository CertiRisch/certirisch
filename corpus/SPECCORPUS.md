# ADR 0036 M5: specification path vs risch (173 entries, per-entry limit 300 s, 8 jobs, no lock; times are information only)

| route | entries | spec = risch | integral | notElementary |
|---|---|---|---|---|
| P10 | 57 | 57 | 40 | 17 |
| P11a | 109 | 109 | 80 | 29 |
| P11b | 7 | 7 | 3 | 4 |

| route | risch ms (median, max) | spec ms (median, max) | risch peak RSS MB (median, max) | spec peak RSS MB (median, max) |
|---|---|---|---|---|
| P10 | (3.049, 30.602) | (3.347, 30.037) | (83.1, 83.8) | (83.1, 83.9) |
| P11a | (4.087, 12497.995) | (4.053, 12271.496) | (83.4, 84.3) | (83.6, 84.3) |
| P11b | (26.218, 10479.59) | (31.405, 14297.315) | (84.0, 111.8) | (83.6, 110.8) |

integral certificates re-checked: 246
perturbation changed 80 verdicts: X-expx-1x, H-exp-x-plus-logx, H-nested-exp, H-repeated-pole, S-hexp-x, S-hexp-ratexp, S-hexp-expexp, S-hexp-e9, S-hexp-x2ex, S-hexp-1pt, S-ri-float, R-exp-15, R-exp-81, R-exp-82, R-exp-195, R-exp-302, R-exp-800, R-exp-801, R-exp-802, R-exp-803, R-exp-834, R-exp-835, R-exp-844, R-exp-1048, R-exp-1049, R-exp-1050, R-exp-1052, R-exp-1055, R-exp-1062, R-exp-1064, R-exp-1066, R-exp-1067, R-exp-1068, R-exp-1075, R-exp-1076, R-exp-1079, R-exp-1085, R-exp-1094, R-exp-1095, R-exp-1104, R-exp-1105, R-exp-1108, R-exp-1109, R-exp-1116, R-exp-1117, R-exp-1125, R-exp-1126, R-exp-1128, R-exp-1129, R-exp-1138, R-exp-1139, R-exp-1153, R-exp-1154, R-exp-1161, R-exp-1162, R-exp-1163, R-exp-1183, R-exp-1184, R-exp-1188, R-exp-1189, R-exp-1190, R-exp-1194, R-exp-1196, R-exp-1197, R-exp-1198, R-exp-1201, R-exp-1202, R-exp-1203, R-exp-1206, R-exp-1207, R-exp-1210, R-exp-1211, R-exp-1220, R-exp-1221, R-exp-1222, R-exp-1227, R-exp-1229, R-exp-1237, R-exp-1261, R-log-299
problems: 0

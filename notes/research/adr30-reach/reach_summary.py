"""Summarize the reach logs: per family, accepted / no certificate / rejected, and time.
Usage: python3 -I reach_summary.py LOGDIR"""
import sys, glob, re, collections, os
rows = []
for f in sorted(glob.glob(os.path.join(sys.argv[1], 'reach[0-9]*.log'))):
    for line in open(f):
        m = re.match(r'^(Route\S+?\.lean):(\S+) (ok|nocert|rejected .*?) (\d+)ms$', line.strip())
        if m:
            rows.append((re.sub(r'\d+\.lean$', '', m.group(1)), m.group(2), m.group(3), int(m.group(4))))
fam = collections.OrderedDict()
for r in rows:
    d = fam.setdefault(r[0], collections.Counter()); d[r[2].split()[0]] += 1; d['ms'] += r[3]
    d['max'] = max(d['max'], r[3])
print('| family | entries | accepted | no certificate | rejected | total time | max |')
print('|---|---|---|---|---|---|---|')
tot = collections.Counter()
for k, d in fam.items():
    n = d['ok'] + d['nocert'] + d['rejected']
    print(f"| {k} | {n} | {d['ok']} | {d['nocert']} | {d['rejected']} | {d['ms']/1000:.0f} s | {d['max']/1000:.0f} s |")
    for x in ('ok', 'nocert', 'rejected', 'ms'): tot[x] += d[x]
n = tot['ok'] + tot['nocert'] + tot['rejected']
print(f"| **all** | {n} | {tot['ok']} | {tot['nocert']} | {tot['rejected']} | {tot['ms']/1000:.0f} s | |")
for r in rows:
    if r[2] != 'ok': print('NOT OK:', r[0], r[1], r[2])

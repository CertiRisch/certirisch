"""Extract each corpus entry's `def e : Expr := ...` (one line) from the routed corpus tests, with
its namespace (the entry id) and file. Usage: python3 -I extract_corpus.py ROOT OUT.json"""
import json, re, sys, glob, os
root, out = sys.argv[1], sys.argv[2]
rows = []
for f in sorted(glob.glob(os.path.join(root, 'Test/Route2*.lean')) + sorted(glob.glob(os.path.join(root, 'Test/RouteCorpus*.lean')))):
    ns = None
    for line in open(f):
        m = re.match(r'^namespace (\S+)', line)
        if m: ns = m.group(1)
        m = re.match(r'^def e : Expr := (.*)$', line)
        if m:
            rows.append({'file': os.path.basename(f), 'ns': ns, 'expr': m.group(1)})
json.dump(rows, open(out, 'w'), indent=0)
print(len(rows), 'entries')
import collections
print(collections.Counter(re.sub(r'\d+\.lean$', '', r['file']) for r in rows))

import json, re, subprocess, sys
from pathlib import Path
D = Path('/home/claude/scratch/a6a/lean')
spec = json.load(open(D/'mutants-a6a.json'))
draft = (D/'DraftA6a.lean').read_text()
tests = (D/'TestsA6a.lean').read_text()
decl = re.compile(r'^(?:theorem|lemma|def|example|instance)\s+(\S*)', re.M)
for m in spec['prop_mutants']:
    src = draft.replace(m['old'], m['new'], 1) + tests
    f = D/'mutsites'/'Mut.lean'; f.write_text(src)
    out = subprocess.run(['lake','env','lean',str(f)], cwd='/home/claude/scratch/wt-a6a',
                         capture_output=True, text=True, timeout=1800).stdout
    lines = src.split('\n')
    starts = [(mm.start(), mm.group(1)) for mm in decl.finditer(src)]
    offs = [0]
    for l in lines: offs.append(offs[-1]+len(l)+1)
    names = []
    for em in re.finditer(r'Mut\.lean:(\d+):\d+: error', out):
        ln = int(em.group(1)); pos = offs[ln-1]
        nm = '?'
        for s, n in starts:
            if s <= pos: nm = n
        if nm not in names: names.append(nm)
    print(m['name'].split()[0], '->', ', '.join(names), flush=True)

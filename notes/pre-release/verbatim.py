r"""Pre-publication scan for long verbatim quotations (notes/pre-release-plan.md §3, §4).

Usage:
  mkdir -p TXT && for f in ~/sources-local/*.pdf; do pdftotext -q "$f" TXT/$(basename "$f" .pdf).txt; done
  MIN=40 python3 verbatim.py TXT tree                  # text files on origin/main
  git rev-list --objects --all > OBJS && grep -E '\.(md|lean|txt|bib)$' OBJS > ITEMS
  MIN=40 python3 verbatim.py TXT hist ITEMS            # every historical version
Prints one line per run of >= MIN consecutive words shared with a source (letters only, so formulas
and OCR noise are not compared). Controls run 2026-12-03: a planted 60-word Bronstein passage is
found; a 30-word one (below MIN) and a shuffled one are not. Reads the repository at `repo`.
"""
import os
import sys, re, os, subprocess, collections
K=10; MIN=int(os.environ.get("MIN","40"))
tok=lambda s: re.findall(r"[a-z]+", s.lower())   # letters only: OCR math noise drops out
src={}
for fn in os.listdir(sys.argv[1]):
    w=tok(open(os.path.join(sys.argv[1],fn),errors='replace').read())
    for i in range(len(w)-K+1):
        src.setdefault(hash(tuple(w[i:i+K])), fn)
def scan(name, text):
    w=tok(text); hits=[]; i=0; n=len(w)
    m=[src.get(hash(tuple(w[j:j+K]))) for j in range(max(0,n-K+1))]
    j=0
    while j<len(m):
        if m[j]:
            s=j
            while j<len(m) and m[j]: j+=1
            L=j-s+K-1
            if L>=MIN: hits.append((L, m[s], ' '.join(w[s:s+14])))
        else: j+=1
    return hits
mode=sys.argv[2]; repo='/home/claude/risch'
if mode=='tree':
    files=subprocess.run(['git','-C',repo,'ls-tree','-r','--name-only','origin/main'],capture_output=True,text=True).stdout.split()
    items=[(f, 'origin/main:'+f) for f in files if f.endswith(('.md','.lean','.bib','.py','.txt'))]
else:
    items=[]
    for line in open(sys.argv[3]):
        p=line.rstrip('\n').split(' ',1)
        if len(p)==2 and p[1].endswith(('.md','.lean','.txt','.bib')): items.append((p[1], p[0]))
seen=set()
for name, ref in items:
    if ref in seen: continue
    seen.add(ref)
    t=subprocess.run(['git','-C',repo,'cat-file','-p',ref],capture_output=True,text=True,errors='replace').stdout
    for L,s,start in scan(name,t):
        print(f"{L:5d} words  {name}  <- {s}  | {start} ...")

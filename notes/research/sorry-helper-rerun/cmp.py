"""Compare two mutate_common outputs verdict by verdict (mutant key -> verdict text after '->'), and their summaries."""
import re,sys
def parse(f):
    v={};summ=[];ex=None
    for l in open(f):
        m=re.match(r"^(\S+) .*?(\d+ #guard failures, \d+ other errors|timed out after \d+ s|hit the).*?-> (.*)$",l.rstrip())
        if m: v[m.group(1)]=re.sub(r"\(timeout:.*","(timeout)",m.group(3)).strip(); continue
        if l.startswith(('summary:','proofs-on summary:')): summ.append(re.sub(r", \d+ listed memory.*","",l.strip()))
        if l.startswith('exit '): ex=l.strip()
    return v,summ,ex
a,sa,ea=parse(sys.argv[1]); b,sb,eb=parse(sys.argv[2])
ch=[(k,a.get(k),b.get(k)) for k in sorted(set(a)|set(b)) if a.get(k)!=b.get(k)]
print(f"{len(a)} vs {len(b)} verdicts; changed: {ch if ch else 'none'}")
for x,y in zip(sa,sb): print('  same summary' if x==y else f'  summary differs:\n    {x}\n    {y}')
print(f"  {ea} vs {eb}")

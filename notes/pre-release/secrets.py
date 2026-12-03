"""Pre-publication scan of every blob in history for personal data and secrets
(notes/pre-release-plan.md §4). Usage:
  git -C ~/risch rev-list --objects --all > OBJS && python3 secrets.py OBJS
Prints, per pattern (home paths, emails, the owner's name, GitHub/Anthropic/AWS tokens, private
keys, secret assignments, IPv4-like strings, transcript markers, session file names), the match
count and the commonest values with example paths. Reads the repository at `repo`.
"""
import subprocess, re, collections, sys
repo='/home/claude/risch'
objs=[l.rstrip('\n').split(' ',1) for l in open(sys.argv[1])]
paths=collections.defaultdict(set)
for o in objs:
    if len(o)==2: paths[o[0]].add(o[1])
pats={
 'home_path': re.compile(rb'/home/[a-z0-9_-]+'),
 'tilde_claude': re.compile(rb'~/\.claude|\.claude/projects'),
 'email': re.compile(rb'[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.(?:com|edu|org|net|io|ai|de|uk)\b'),
 'mctague': re.compile(rb'(?i)mctague|\bcarl\b'),
 'gh_token': re.compile(rb'gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,}'),
 'anthropic_key': re.compile(rb'sk-ant-[A-Za-z0-9_-]{20,}'),
 'aws': re.compile(rb'AKIA[0-9A-Z]{16}'),
 'privkey': re.compile(rb'-----BEGIN [A-Z ]*PRIVATE KEY'),
 'secret_assign': re.compile(rb'(?i)(api[_-]?key|secret|password|passwd|token)\s*[:=]\s*["\'][^"\'\s]{12,}'),
 'ipv4': re.compile(rb'\b(?:\d{1,3}\.){3}\d{1,3}\b'),
 'transcript': re.compile(rb'"sessionId"|"parentUuid"|"type":\s*"assistant"'),
 'ollama_etc': re.compile(rb'(?i)ollama'),
 'session_uuid_path': re.compile(rb'agent-[0-9a-f]{8,}\.jsonl|[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\.jsonl'),
}
p=subprocess.Popen(['git','-C',repo,'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
hits=collections.defaultdict(lambda: collections.Counter()); samples=collections.defaultdict(set)
for o in objs:
    if len(o)!=2: continue
    p.stdin.write(o[0].encode()+b'\n'); p.stdin.flush()
    hdr=p.stdout.readline().split(); n=int(hdr[2]); data=p.stdout.read(n); p.stdout.read(1)
    if hdr[1]!=b'blob' or b'\0' in data[:8000]: continue
    for k,r in pats.items():
        for m in r.findall(data):
            v=m.decode(errors='replace')
            hits[k][v]+=1
            if len(samples[(k,v)])<3: samples[(k,v)].add(o[1])
for k in pats:
    c=hits[k]
    print(f"== {k}: {sum(c.values())} matches, {len(c)} distinct")
    for v,nn in c.most_common(15):
        print(f"   {nn:6d}  {v[:90]!r}  e.g. {sorted(samples[(k,v)])[:2]}")

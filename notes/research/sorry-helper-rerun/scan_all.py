"""Scan every mutation spec (committed on main, or under ~/scratch) whose draft is readable: for each
helper, does main's old sorry_helper cut at the same line as the fixed one (else MISFIRE), and
does the fixed one accept it (else NEW ERROR)."""
import json,os,sys,subprocess,glob,re,importlib.util
from pathlib import Path
sys.path.insert(0,os.path.expanduser('~/scratch/wt-sorryhelper/scripts')); import mutate_common as new
spec=importlib.util.spec_from_file_location('oldmc',os.path.expanduser('~/scratch/rerun-sorryhelper/old_mutate_common.py'))
old=importlib.util.module_from_spec(spec); spec.loader.exec_module(old)
R='/home/claude/risch'
specs=set()
for f in subprocess.check_output(['git','-C',R,'ls-tree','-r','--name-only','origin/main','notes'],text=True).split():
    if re.search(r'mutants[^/]*\.json$',f): specs.add(('main',f))
for f in glob.glob(os.path.expanduser('~/scratch/**/*mutants*.json'),recursive=True):
    if '/wt-' in f or '/.lake/' in f: continue
    specs.add(('fs',f))
def first_diff(a,b):
    for i,(x,y) in enumerate(zip(a.split('\n'),b.split('\n'))):
        if x!=y: return i+1
res={}; nodraft=[]; checked=0
for kind,f in sorted(specs):
    try: s=json.loads(subprocess.check_output(['git','-C',R,'show','origin/main:'+f],text=True)) if kind=='main' else json.load(open(f))
    except Exception: continue
    dr=s.get('draft'); hs=s.get('helpers',[])
    if not hs or not isinstance(dr,str): continue
    p=Path(dr) if os.path.isabs(dr) else (Path(f).parent/dr if kind=='fs' else None)
    if p is None or not p.exists(): nodraft.append(f); continue
    raw=p.read_text(); checked+=1; bad=[]
    for h in hs:
        try: n=new.sorry_helper(raw,h)
        except SystemExit as e: bad.append(f'{h}: NEW ERROR {e}'); continue
        try: o=old.sorry_helper(raw,h)
        except SystemExit as e: bad.append(f'{h}: old error {e}'); continue
        lo,ln=first_diff(raw,o),first_diff(raw,n)
        if lo!=ln: bad.append(f'{h}: MISFIRE (old cut at line {lo}, the helper\'s proof at {ln})')
    if bad: res[f'{kind}:{f}']=bad
print('specs checked:',checked,'; draft not readable (relative path in a committed copy, or gone):',len(nodraft))
for f,b in res.items():
    print('==',f); [print('   ',x) for x in b]

import re,sys,collections
cnt=collections.Counter()
for fn in sys.argv[1:]:
    t=open(fn).read()
    parts=re.split(r'#guard \(let r := Risch\.Trig\.routeTrig3 pr pr2 eK; tagT3 r == "([^"]*)"',t)
    for i in range(1,len(parts),2):
        tag=parts[i]; pre=parts[i-1]
        # last pr / pr2 defs before the guard
        prd=pre[pre.rfind('def pr :'):]
        if 'integral' not in tag or 'g0' in tag: continue
        m=re.search(r'some \(⟨\(\((.*?) : Lvl 0\)\)?',prd)
        # find first stored A in the non-none producer
        m=re.search(r'some \(⟨(\(\((-?[0-9/]+) : Lvl 0\)\))?',prd)
        zero = bool(re.search(r'some \(⟨\(\(0 : Lvl 0\)\),',prd))
        cnt[(tag,'A=0' if zero else 'A≠0')]+=1
for k,v in sorted(cnt.items()): print(k,v)

"""Pick the smallest trig-corpus entry per A7 family; write one decide +kernel probe per family."""
import re, sys, pathlib
root = pathlib.Path.home()/"scratch/wt-a7"
files = [root/f"Test/RouteNorm0{i}.lean" for i in (1,2,3)]
TAGS = {"base base g0 integral":"G0","norm hyp integral":"Hyp","norm hypB integralLog":"HypB","norm hypK integralLogK":"HypK"}
# constructor tests on routeExpr3's answer (no strings in the kernel)
PRED = {
 "G0":   "| .base (.base (.g0 _ _ _ _ (.answer _ _ _ (.integral ..)))) => true\n  | _ => false",
 "Hyp":  "| .hyp _ _ _ _ _ (.integral ..) => true\n  | _ => false",
 "HypB": "| .hypB _ _ _ _ _ (.integralLog ..) => true\n  | _ => false",
 "HypK": "| .hypK _ _ _ _ _ _ (.integralLogK ..) => true\n  | _ => false",
}
best = {}
for f in files:
    txt = f.read_text()
    header = txt[:txt.index("namespace Risch.Trig.RouteNorm0")]
    for m in re.finditer(r"namespace (E\S+)\n(.*?)\nend \1\n", txt, re.S):
        ns, body = m.group(1), m.group(2)
        g = re.search(r'tagT3 r == "([^"]+)"', body)
        if not g or g.group(1) not in TAGS: continue
        fam = TAGS[g.group(1)]
        core = body[:body.index("/-! The forgeries")]
        size = len(core)
        if fam not in best or size < best[fam][0]:
            best[fam] = (size, f.name, ns, header, core)
for fam,(size,fn,ns,header,core) in sorted(best.items()):
    out = header + f"\nnamespace A7Kernel{fam}\n\n" + core + f"""
/-- `routeExpr3`'s answer on `e` is the {fam} family's `integral` (a constructor test). -/
def isFam : Bool :=
  match routeExpr3 pr pr2 e with
  {PRED[fam]}

#guard isFam

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel_isFam : isFam = true := by decide +kernel

end A7Kernel{fam}
"""
    p = pathlib.Path.home()/f"scratch/a7/kernel/K{fam}.lean"
    p.write_text(out)
    print(fam, fn, ns, size, p)

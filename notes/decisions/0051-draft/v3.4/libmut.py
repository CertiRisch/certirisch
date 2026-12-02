"""Library mutants for amendment S′ (M41-M43 moved from ADR 0051's draft, and the lead's 'first stage
dropped'). Each is applied to a file in ~/scratch/wt-spmut (detached at the S′ commit), the library is
rebuilt, then the v3.4 draft's Base.lean and Test/Adr55Build1.lean are compiled; a mutant is caught
iff some #guard 'did not evaluate to `true`'. The file is restored after each (git checkout -- file)."""
import subprocess, re, sys, os
W = os.path.expanduser("~/scratch/wt-spmut")
BASE = os.path.expanduser("~/scratch/adr51/v34/Base.lean")
CAP = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=16G", "-p", "MemorySwapMax=0", "nice", "-n", "19"]
M = [
 ("M41L outSpanAt: the span test dropped", "Risch/TB/Point.lean",
  "      (spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)).isNone\n", "      true\n"),
 ("M42L decEntry: relAt ignored", "Risch/TB/Point.lean",
  "  outSpanAt rep pt bs κ || (relAt rep pt bs κ).isSome\n", "  outSpanAt rep pt bs κ\n"),
 ("M43L decEntry: the whole-list indepAt", "Risch/TB/Point.lean",
  "  outSpanAt rep pt bs κ || (relAt rep pt bs κ).isSome\n", "  indepAt rep pt bs κ || (relAt rep pt bs κ).isSome\n"),
 ("S1L searchPt: the first stage dropped (S′ as first designed; V-1)", "Risch/TB/Interface.lean",
  "  ((List.range searchFuel).findSome? fun n =>\n    if indepAt rep (ptEnum n) bs κ || (relAt rep (ptEnum n) bs κ).isSome then some (ptEnum n)\n    else none).orElse fun _ =>\n",
  "  (none : Option (ℕ → ℚ)).orElse fun _ =>\n"),
]
def run(cmd, t):
    try:
        r = subprocess.run(CAP + ["timeout", str(t)] + cmd, cwd=W, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
    except Exception as e:
        return -1, str(e)
for name, f, old, new in M:
    p = os.path.join(W, f); s = open(p).read()
    assert s.count(old) == 1, name
    open(p, "w").write(s.replace(old, new))
    rc, out = run(["lake", "build", "Risch"], 3000)
    if rc != 0:
        print(f"{name}: BUILD FAILED rc={rc}: {out[-400:]}", flush=True)
    else:
        res = []
        for label, file in (("draft", BASE), ("Build1", os.path.expanduser("~/scratch/wt-adr55amSp/Test/Adr55Build1.lean")), ("Point", os.path.expanduser("~/scratch/wt-adr55amSp/Test/Adr55Point.lean"))):
            rc2, o2 = run(["lake", "env", "lean", file], 600)
            g = len(re.findall(r"did not evaluate to `true`", o2))
            other = len(re.findall(r"^\S+:\d+:\d+: error", o2, re.M)) - g
            res.append(f"{label}: {g} #guard failures, {other} other errors, rc={rc2}" + (" (TIMEOUT)" if rc2 == 124 else ""))
            open(os.path.expanduser(f"~/scratch/adr51/spprime/r3-{name.split()[0]}-{label}.out"), "w").write(o2)
        caught = any(int(x.split(": ")[1].split()[0]) > 0 for x in res)
        print(f"{name}: " + "; ".join(res) + f" -> {'caught' if caught else 'SURVIVES'}", flush=True)
    subprocess.run(["git", "checkout", "--", f], cwd=W, check=True)
subprocess.run(CAP + ["lake", "build", "Risch"], cwd=W, capture_output=True)
print("restored", subprocess.run(["git", "status", "--porcelain"], cwd=W, capture_output=True, text=True).stdout or "clean")

"""Run one Lean file; report wall time, peak RSS of the process tree; kill (own PIDs) above a cap."""
import os, sys, time, subprocess, signal
f, cap_mb, wall = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
def tree(pid):
    out=[pid]; i=0
    while i<len(out):
        ch=[]
        try:
            for t in os.listdir(f"/proc/{out[i]}/task"):
                try: ch+=open(f"/proc/{out[i]}/task/{t}/children").read().split()
                except OSError: pass
        except OSError: pass
        out+= [int(c) for c in ch]; i+=1
    return out
def rss(pids):
    t=0
    for p in pids:
        try:
            for l in open(f"/proc/{p}/status"):
                if l.startswith("VmRSS:"): t+=int(l.split()[1])
        except OSError: pass
    return t
t0=time.time()
pr=subprocess.Popen(["/usr/bin/time","-f","TIME %e s %M KB","lake","env","lean",f],cwd=os.path.expanduser("~/scratch/wt-a7"),stdout=open(f+".log","w"),stderr=subprocess.STDOUT,start_new_session=True)
peak=0; why=None
while pr.poll() is None:
    pids=tree(pr.pid); r=rss(pids); peak=max(peak,r)
    el=time.time()-t0
    if r>cap_mb*1024: why=f"killed: RSS {r//1024} MB > {cap_mb} MB at {el:.1f} s"
    elif el>wall: why=f"killed: wall {el:.1f} s > {wall} s"
    if why:
        for p in reversed(pids):
            try: os.kill(p,signal.SIGTERM)
            except OSError: pass
        pr.wait(); break
    time.sleep(0.25)
el=time.time()-t0
out=open(f+".log").read()
lines=[l for l in out.splitlines() if "depends on axioms" not in l]
print("\n".join(lines[-15:]))
print(f"{os.path.basename(f)}: {el:.2f} s, peak RSS {peak//1024} MB, exit {pr.returncode}" + (f", {why}" if why else ""))

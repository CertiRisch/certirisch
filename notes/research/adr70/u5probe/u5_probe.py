"""ADR 0070 U5 probe driver (the lead, 2026-12-17): runE on textbook-style parametric integrands.
Each entry runs in its own process under a 16 GB cap (rule 18) and a wall-clock limit."""
import json, subprocess, sys, time
from pathlib import Path

X = "x"
def c(q): return ["cst", str(q)]
def P(i): return ["par", i]
def add(*a):
    r = a[0]
    for b in a[1:]: r = ["add", r, b]
    return r
def mul(*a):
    r = a[0]
    for b in a[1:]: r = ["mul", r, b]
    return r
def neg(a): return ["neg", a]
def inv(a): return ["inv", a]
def ex(a): return ["exp", a]
def lg(a): return ["log", a]
def zp(a, n): return ["zpow", a, str(n)]
def powp(base, e): return ex(mul(e, lg(base)))   # base^e with a symbolic exponent
a, b, cc, n = P(0), P(1), P(2), P(0)

E = [
 ("x^n", 0, powp(X, n)),
 ("x^n*e^x", 0, mul(powp(X, n), ex(X))),
 ("x^n*log(x)", 0, mul(powp(X, n), lg(X))),
 ("x^n*(1+x)", 0, mul(powp(X, n), add(c(1), X))),
 ("e^(a*x)", 0, ex(mul(a, X))),
 ("x*e^(a*x)", 0, mul(X, ex(mul(a, X)))),
 ("x^2*e^(a*x)", 0, mul(zp(X, 2), ex(mul(a, X)))),
 ("x^n*e^(b*x)", 1, mul(powp(X, P(0)), ex(mul(P(1), X)))),
 ("e^(a*x)*e^(b*x)", 1, mul(ex(mul(a, X)), ex(mul(b, X)))),
 ("e^(a*x)/(1+e^(a*x))", 0, mul(ex(mul(a, X)), inv(add(c(1), ex(mul(a, X)))))),
 ("e^x/(e^x+a)", 0, mul(ex(X), inv(add(ex(X), a)))),
 ("e^(a*x^2)", 0, ex(mul(a, zp(X, 2)))),
 ("x*e^(a*x^2)", 0, mul(X, ex(mul(a, zp(X, 2))))),
 ("e^(a*x)/x", 0, mul(ex(mul(a, X)), inv(X))),
 ("1/(x^2+a^2)", 0, inv(add(zp(X, 2), zp(a, 2)))),
 ("1/(x^2+a)", 0, inv(add(zp(X, 2), a))),
 ("1/(x^2-a^2)", 0, inv(add(zp(X, 2), neg(zp(a, 2))))),
 ("x/(x^2+a)", 0, mul(X, inv(add(zp(X, 2), a)))),
 ("1/(x*(x+a))", 0, inv(mul(X, add(X, a)))),
 ("1/(x+a)^2", 0, zp(add(X, a), -2)),
 ("a/(x^2+1)", 0, mul(a, inv(add(zp(X, 2), c(1))))),
 ("1/(a*x+b)", 1, inv(add(mul(a, X), b))),
 ("(a*x+b)/(x^2+c)", 2, mul(add(mul(a, X), b), inv(add(zp(X, 2), cc)))),
 ("1/(a*x^2+b*x+c)", 2, inv(add(mul(a, zp(X, 2)), mul(b, X), cc))),
 ("(a*x+b)^n", 2, powp(add(mul(P(0), X), P(1)), P(2))),
 ("log(a*x)", 0, lg(mul(a, X))),
 ("x*log(a*x)", 0, mul(X, lg(mul(a, X)))),
 ("log(x+a)", 0, lg(add(X, a))),
 ("x^2*log(a*x+b)", 1, mul(zp(X, 2), lg(add(mul(a, X), b)))),
 ("1/(x*log(a*x))", 0, inv(mul(X, lg(mul(a, X))))),
 ("log(x)/(x+a)", 0, mul(lg(X), inv(add(X, a)))),
 ("log(a*x)/x", 0, mul(lg(mul(a, X)), inv(X))),
]

def main():
    binp, out, secs = sys.argv[1], Path(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 120
    out.mkdir(parents=True, exist_ok=True)
    entries = [{"id": f"U5-{i+1:02d}", "name": nm, "k": k, "e": e} for i, (nm, k, e) in enumerate(E)]
    (out / "entries.json").write_text(json.dumps(entries))
    res = []
    for en in entries:
        t0 = time.monotonic()
        cmd = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=16G", "-p", "MemorySwapMax=0",
               "timeout", str(secs), binp, str(out / "entries.json"), en["id"]]
        p = subprocess.run(cmd, capture_output=True, text=True)
        wall = time.monotonic() - t0
        if p.returncode == 0 and p.stdout.strip():
            j = json.loads(p.stdout.strip().splitlines()[-1]); ans, ms = j["answer"], j["ms"]
        elif p.returncode == 124:
            ans, ms = f"timeout ({secs} s)", None
        else:
            ans, ms = f"error rc={p.returncode}: {p.stderr.strip()[:200]}", None
        r = {"id": en["id"], "name": en["name"], "params": en["k"] + 1, "answer": ans, "ms": ms, "wall_s": round(wall, 2)}
        res.append(r); print(json.dumps(r), flush=True)
    (out / "results.json").write_text(json.dumps(res, indent=1))

main()

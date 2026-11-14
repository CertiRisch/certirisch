"""ADR 0021 F4 (run: ~/venvs/risch/bin/python -I notes/research/adr21-f4-nsimplify-check.py [ROOT]): does the producer's log-relation flag over Q(i) (sp.nsimplify) differ from exact
evaluation on any entry? Entries: the 363 of corpus/trig2_results.json and the 21 of ADR 0018 S4
(corpus/trig_results.json), with the triage's "elementary, no certificate" entries rejected at the
check stage. Untrusted; a completeness check."""
import json, sys, random, multiprocessing as mp
from pathlib import Path
ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]; sys.path.insert(0, str(ROOT / "scripts"))
import sympy as sp
import trig_frontend as TF
from sympy.parsing.mathematica import parse_mathematica
import importlib.util
spec = importlib.util.spec_from_file_location("tri", ROOT / "notes/research/rubi-trig-triage.py")
TRI = importlib.util.module_from_spec(spec); spec.loader.exec_module(TRI)
I = sp.I

def rels(T, exact):
    rng = random.Random(18)
    ws = [sp.cancel(w) for w in [sp.Integer(1)] + [ds / s if k == "exp" else ds for k, _a, s, ds in T.gens]]
    syms = [TF.x] + [g[2] for g in T.gens]
    rows, tries, npts = [], 0, len(ws) + 4
    while len(rows) < 2 * npts and tries < 50 * npts:
        tries += 1
        pt = {s: sp.Rational(rng.randint(-97, 97), rng.randint(1, 31)) +
              I * sp.Rational(rng.randint(-97, 97), rng.randint(1, 31)) for s in syms}
        try:
            if exact:
                vals = [sp.expand(sp.radsimp(sp.together(w.xreplace(pt)))) for w in ws]
            else:
                vals = [sp.nsimplify(sp.expand(w.xreplace(pt))) for w in ws]
        except ZeroDivisionError:
            continue
        if any(v.has(sp.zoo, sp.nan) for v in vals):
            continue
        if exact and not all(sp.re(v).is_Rational and sp.im(v).is_Rational for v in vals):
            return "non-rational value"
        rows.append([sp.re(v) for v in vals]); rows.append([sp.im(v) for v in vals])
    out = []
    for vec in sp.Matrix(rows).nullspace():
        if any(vec[j] != 0 and T.gens[j - 1][0] == "log" for j in range(1, len(ws))):
            out.append(sorted(str(vec[j]) for j in range(len(ws)) if vec[j] != 0))
    return out

def one(item):
    eid, fs, Fs = item
    try:
        f, F = parse_mathematica(fs), parse_mathematica(Fs)
        e = TF.from_sympy(TRI.acot_rw(TRI.rewrite_hyp(f))); G = TF.from_sympy(TRI.acot_rw(TRI.rewrite_hyp(F)))
        T, _ve, _vG = TF.evaluate(e, G)
        a, b = rels(T, False), rels(T, True)
        return eid, bool(a), bool(b) if not isinstance(b, str) else b, a == b
    except Exception as ex:
        return eid, "error", type(ex).__name__, None

if __name__ == "__main__":
    items = []
    for r in json.load(open(ROOT / "corpus/trig2_results.json"))["entries"]:
        items.append((r["id"], r["rubi_integrand"], r["rubi_antiderivative"]))
    lines = TF.rubi_lines(TF.DEFAULT_RUBI)
    for eid in TF.ELEMENTARY:
        fs, Fs = TF.entry_source(eid, lines)
        if eid == "R-log-354":
            Fs = "-Csc[x]"
        items.append((eid, fs, Fs))
    # the triage's entries rejected at the check stage (not constants): exact or producer failures
    for fname, line, fs, Fs in TRI.entries(ROOT / "sources/rubi-trig"):
        if not TRI.is_param_free(fs, Fs):
            continue
        k, d = TRI.classify(fs, Fs, 60)
        if k == "elementary, no certificate" and not d.get("why", "").startswith("constants"):
            items.append((f"T-{fname.split()[0]}-{line} ({d.get('why')})", fs, Fs))
    print(len(items), "entries", flush=True)
    with mp.Pool(8) as pool:
        res = pool.map(one, items, chunksize=2)
    diff = [r for r in res if r[3] is not True]
    flagged = [r for r in res if r[1] is True or r[2] is True]
    print("flag differs or error:", diff)
    print("flagged (either method):", flagged)
    print(f"summary: {len(res)} entries, {sum(r[3] is True for r in res)} identical flags, "
          f"{len(diff)} different or error, {len(flagged)} flagged")

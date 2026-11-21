"""ADR 0043 (GI5b): the untrusted root-term producer, on top of ADR 0045's stage P (prodP.py).

For a Rubi entry whose integrand is in the one-radicand class (`toXY e` = some p, route g0):
  1. rt_front.py / rt_roots.py read Rubi's answer and turn its log terms (log, atan, atanh, acot,
     acoth, asin, asinh) into root terms (1/e) sum_{R(alpha)=0} alpha log u(alpha): every log term
     gives a pair (kappa, u); averaging Rubi's identity over Gal(K0~/Q) gives R = minpoly(kappa) and
     u over Q(kappa) (or its norm from the pair's field K0, with e = [K0 : Q]).  PARI/GP does the
     arithmetic: u and u^-1 modulo R and y^n - T, the traces, and the remainder
     g1 = g - sum (1/e) Tr(z u'/u).  Root terms with trace 0 contribute nothing and are skipped.
     Terms of Rubi's answer with a special function (EllipticF, ...) are left out (the remainder
     then keeps them; the Lean run decides).
  2. Here: the front end's curve y^m = T_m is mapped onto stage P's w^n = T (y = zeta r(x) w^k,
     found from T_m = r^m T^(k m / n), zeta = +-1 fixed by the integrand: both sides must give stage
     P's integrand exactly).  u, u^-1 and g1 are expressed in stage P's integral basis: u = sum_j
     u_j(x, z) b_j / delta, delta a product of the support's fibre polynomials (extra fibres are
     listed when u's denominators need them).  Linear R (rational residue kappa) becomes a GI5a log
     term (a = kappa/e, PCert); the others are GI5b `RootTerm`s.
  3. prodP.produce gives the curve data and ADR 0032's certificate twice: for the integrand (GI5a's
     base certificate) and for g1 (the remainder's Hermite witness and L(D_inf) certificate), with
     the same support (same fibres, expansions at infinity padded alike).
  4. Lean (P5bHelpers.lean, `run6b`): GI5a's certificate as stage P builds it, the root terms, the
     remainder's witnesses finished against the remainder the run computes (`remGB`), and its
     residue witness; the answer is `routeExpr6`'s with that certificate.

Everything is a producer's guess; the Lean run is the check (CLAUDE.md checklist item 9).
Usage (repo root, built worktree; PARI/GP's `gp` on PATH):
  ~/venvs/risch/bin/python -I scripts/gc/prod5b.py --entry 1.1.3.2:889 [-o Out.lean]
  ~/venvs/risch/bin/python -I scripts/gc/prod5b.py --selftest
  ~/venvs/risch/bin/python -I scripts/gc/prod5b.py --reach IDS.json --out RESULT.json [--jobs J]
"""
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import prodP as PP  # noqa: E402
import rt_front as FR  # noqa: E402
import rt_roots as RT  # noqa: E402
import sympy as sp  # noqa: E402

MC, K, A = PP.MC, PP.K, PP.A
x = PP.x
X, Y, Z, W = sp.symbols("X Y Z W")
RUBI = os.path.join(PP.WT, "sources", "rubi-algebraic")
WORK = os.path.join(PP.SCRATCH, "gi5b")
Refuse = PP.Refuse
# toXY's problem per row, from Lean (prodP.py's pass 1; a copy of the stage P run's pass1.json)
PASS1 = os.environ.get("GC_PASS1", os.path.join(WORK, "pass1.json"))


# ------------------------------------------------------------------ the Rubi side (GP)
def parse_gp(s):
    s = s.replace("^", "**").replace("\n", "")
    return sp.sympify(s, locals={"X": X, "Y": Y, "Z": Z})


GP_TIMEOUT = 600   # gp's own limit (s); produce_row sets it to the producer's per-entry limit


def rubi_side(fname, line, tag, timeout=None):
    """(n_m, T_m (in x), g_m (in x, Y), [(R, e, U, Ui)] (in X, Y, Z), rem (in X, Y), special)"""
    os.makedirs(WORK, exist_ok=True)
    out = os.path.join(WORK, f"{tag}.gpout")
    if os.path.exists(out):
        os.remove(out)
    try:
        Fr, g, pairs, script, special = RT.produce(fname, line, RUBI, outfile=out)
    except FR.Out as ex:
        raise Refuse(f"front end: {ex}")
    if not pairs:
        raise Refuse("no log terms in Rubi's answer" + (" (special functions left out)" if special else ""))
    so, se = RT.run_gp(script, timeout=timeout or GP_TIMEOUT)
    errs = RT.gp_errors(se)
    if errs or not os.path.exists(out):
        raise Refuse(f"GP: {(chr(10).join(errs) or se).strip()[:200]}")
    rts, cur, rem = [], [], None
    for ln in open(out):
        tag_, val = ln.split(" ", 1)
        if tag_ == "REM":
            rem = parse_gp(val)
            continue
        cur.append(parse_gp(val))
        if tag_ == "UI":
            rts.append(tuple(cur))
            cur = []
    if rem is None:
        raise Refuse("GP: no remainder")
    return Fr.n, sp.sympify(Fr.T), g, rts, rem, special


# ------------------------------------------------------------------ the map y -> zeta r(x) w^k
def nth_root(q, m):
    """r in Q(x) with r^m = q, or None"""
    q = sp.cancel(sp.together(q))
    num, den = sp.fraction(q)
    r = sp.Integer(1)
    for part, sgn in ((num, 1), (den, -1)):
        c, fl = sp.factor_list(sp.expand(part), x)
        for f, e in fl:
            if e % m:
                return None
            r *= f ** (sgn * (e // m))
        c = sp.Rational(c)
        if c < 0 and m % 2 == 0:
            return None
        root = sp.Rational(abs(c)) ** sp.Rational(1, m)
        if not root.is_Rational:
            return None
        r *= (root if c > 0 else -root) ** sgn
    return r


def to_w(e, Cc, k, r, zeta, n, T):
    """an expression in X (or x), Y, Z -> [coefficient of w^i] (expressions in X, Z), i < n"""
    e = sp.sympify(e).subs(x, X)
    e = sp.together(e.subs(Y, zeta * r.subs(x, X) * W ** k))
    num, den = sp.fraction(e)
    if den.has(W):
        raise Refuse("a denominator in y (not reduced)")
    Pn = sp.Poly(sp.expand(num), W)
    out = [sp.Integer(0)] * n
    TX = T.subs(x, X)
    for (d,), c in Pn.terms():
        q, i = divmod(d, n)
        out[i] += c * TX ** q / den
    return [sp.together(c) for c in out]


def kvec_of(cs):
    """[expr in X] -> K-vector"""
    return [K.convert(A.from_sympy(sp.numer(sp.together(c)).subs(X, x))) /
            K.convert(A.from_sympy(sp.denom(sp.together(c)).subs(X, x))) for c in cs]


def find_map(n_m, T_m, g_m, n, T, gP, Cc):
    """(k, r, zeta) with y_m = zeta r w^k and g_m mapped onto stage P's integrand gP exactly"""
    if n % n_m:
        raise Refuse(f"front end's curve y^{n_m} not a subfield of stage P's w^{n}")
    s = n // n_m
    for j in range(1, n_m):
        if sp.gcd(j, n_m) != 1:
            continue
        r = nth_root(T_m / T ** j, n_m)
        if r is None:
            continue
        for zeta in ([1, -1] if n_m % 2 == 0 else [1]):
            v = kvec_of(to_w(g_m, Cc, s * j, r, zeta, n, T))
            if all(a == b for a, b in zip(v, gP)):
                return s * j, r, zeta
    raise Refuse("no map y -> zeta r w^k matching stage P's integrand")


# ------------------------------------------------------------------ coordinates in stage P's basis
def zcoords(e, R, Cc, B, Binv, k, r, zeta, n, T):
    """u = sum_j u_j b_j / delta: ([[Poly in x per z-power] per j], delta (monic Poly))"""
    dR = sp.Poly(R, Z).degree()
    ws = to_w(e, Cc, k, r, zeta, n, T)
    cols = []
    for m in range(dR):
        v = []
        for c in ws:
            num, den = sp.fraction(sp.together(c))
            num = sp.Poly(sp.expand(num), Z).rem(sp.Poly(R, Z)) if num.has(Z) else sp.Poly(num, Z)
            if den.has(Z):
                raise Refuse("a z-denominator")
            v.append(num.coeff_monomial(Z ** m) / den)
        cols.append(MC.coords(B, Binv, kvec_of(v)))
    delta = PP.P(1)
    for cs in cols:
        for c in cs:
            delta = delta.lcm(PP.kden(c))
    delta = delta.monic()
    dK = PP.toK(delta)
    u = [[PP.KtoP(cols[m][j] * dK) for m in range(dR)] for j in range(n)]
    return u, delta


def primes_of(p):
    return [f for f, _ in PP.monic_factors(p)[1]] if p.degree() > 0 else []


def exps(delta, fibs):
    a, rest = [], delta
    for pi in fibs:
        k = PP.mult(rest, pi)
        a.append(k)
        rest = rest.quo(pi ** k)
    if rest.degree() > 0:
        raise Refuse(f"delta has a factor outside the support: {rest.as_expr()}")
    return a


def zx_lean(u):
    return PP.ll([PP.ll([PP.lp(c) for c in row]) for row in u])


# ------------------------------------------------------------------ one entry
def entry(rid, fname, line, sympy_text, tag, xy=None):
    """(Lean text with `#eval run6b ...`, meta)"""
    meta = {}
    n_m, T_m, g_m, rts, rem, special = rubi_side(fname, line, tag)
    meta.update(special=special, n_m=n_m, T_m=str(T_m), n_rts=len(rts))
    tree = PP.tree_of(sympy_text)
    n, an, ad = PP.problem(tree)
    if xy is not None:
        _, ln, lnum, lden = xy
        num = PP.P(sum(PP._q(c) * x ** i for i, c in enumerate(PP.parse_qlist(lnum))))
        den = PP.P(sum(PP._q(c) * x ** i for i, c in enumerate(PP.parse_qlist(lden))))
        if int(ln) != n or num != an or den != ad:
            raise Refuse("problem mismatch with Lean's toXY")
    TP = an * ad ** (n - 1)
    T = TP.as_expr()
    Cc = MC.Curve(sp.Symbol("y") ** n - T, tag)
    gP = PP.eval_tree(tree, Cc, PP.toK(ad), PP.toK(an) / PP.toK(ad))
    k, r, zeta = find_map(n_m, T_m, g_m, n, T, gP, Cc)
    meta["map"] = f"y = {zeta}*({r})*w^{k}"
    B, _, _ = MC.integral_basis(Cc)
    Binv = MC.kmat_inv(B)
    terms = []
    need = []
    for R, e, U, Ui in rts:
        R = sp.Poly(sp.expand(R), Z)
        u, d = zcoords(U, R.as_expr(), Cc, B, Binv, k, r, zeta, n, T)
        ui, di = zcoords(Ui, R.as_expr(), Cc, B, Binv, k, r, zeta, n, T)
        terms.append((R, sp.Rational(e), u, d, ui, di))
        need += primes_of(d) + primes_of(di)
    g1 = kvec_of(to_w(rem, Cc, k, r, zeta, n, T))
    _, g1d = PP.belt(g1)
    need += primes_of(g1d)
    extra = []
    for f in need:
        if f not in extra:
            extra.append(f)
    _, m0 = PP.produce(tag, n, an, ad, tree, extra_primes=extra)
    _, m1 = PP.produce(tag + "R", n, an, ad, tree, extra_primes=extra, g_vec=g1)
    pad = max(m0["Dinf"] + m1["Dinf"] + [0])
    t0, m0 = PP.produce(tag, n, an, ad, tree, extra_primes=extra, inf_pad=pad)
    t1, m1 = PP.produce(tag + "R", n, an, ad, tree, extra_primes=extra, g_vec=g1, inf_pad=pad)
    if m0["places"] != m1["places"]:
        raise Refuse("the two supports differ")
    fibs = [PP.P(sp.sympify(p)) for p, _ in m0["places"]["fin"]]
    meta.update(n=n, T=str(T), places=m0["places"], Dinf=m0["Dinf"], Dinf_rem=m1["Dinf"],
                rem_hermite=m1["hermite"], extra_fibres=[str(f.as_expr()) for f in extra
                                                         if str(f.as_expr()) not in str(m0["places"])])
    ts, rtl, kinds = [], [], []
    for R, e, u, d, ui, di in terms:
        a, ai = exps(d, fibs), exps(di, fibs)
        if R.degree() == 1:    # a rational residue: GI5a's log term a log u, a = kappa / e
            kap = -R.nth(0) / R.nth(1)
            pc = (f"⟨{PP.ll([PP.lp(row[0]) for row in u])}, {PP.ll([str(v) for v in a])}, "
                  f"{PP.ll([PP.lp(row[0]) for row in ui])}, {PP.ll([str(v) for v in ai])}⟩")
            ts.append(f"⟨{PP.lq(kap / e)}, default, {pc}⟩")
            kinds.append("log")
        else:
            s_, t_, h = R.gcdex(R.diff(Z))
            assert h.as_expr() == 1
            rtl.append(f"⟨{PP.lp(R.as_expr().subs(Z, x))}, {PP.lp(s_.as_expr().subs(Z, x))}, "
                       f"{PP.lp(t_.as_expr().subs(Z, x))}, {PP.lq(e)}, {zx_lean(u)}, {PP.ll([str(v) for v in a])}, "
                       f"{zx_lean(ui)}, {PP.ll([str(v) for v in ai])}⟩")
            kinds.append(f"root deg {R.degree()}")
    meta["terms"] = kinds
    meta["roots_R"] = [str(t[0].as_expr()) for t in terms if t[0].degree() > 1]
    ce1 = t1.split(f"def Ce_{tag}R : GCert := ", 1)[1]
    text = (t0 + f"\ndef Ce1_{tag} : GCert := {ce1}\n"
            f"def Ts_{tag} : List LogTerm := {PP.ll(ts)}\n"
            f"def Rt_{tag} : List RootTerm := {PP.ll(rtl)}\n")
    ev = (f'#eval IO.println (run6b "{tag}" {PP.lean_sugar(tree)} St_{tag} Ce_{tag} Ce1_{tag} '
          f'Ts_{tag} Rt_{tag})\n')
    return text, ev, meta


def lean_header():
    return (PP.lean_header() + "\n" + open(os.path.join(HERE, "P5bHelpers.lean")).read()
            .split("-- BEGIN\n", 1)[1].replace("\nend StageP\n", "\n"))


# ------------------------------------------------------------------ rows, the reach run
def rows_by_id():
    out = {}
    for r in json.load(open(PP.ROWS)):
        rid = f"{r['file'].split(' ')[0]}:{r['line']}"
        out[rid] = dict(r, id=rid, tag="e" + re.sub(r"[^0-9]", "_", rid))
    return out


def produce_row(r, secs=600, mem_gb=6):
    import resource
    import signal
    resource.setrlimit(resource.RLIMIT_AS, (mem_gb * 2 ** 30, resource.getrlimit(resource.RLIMIT_AS)[1]))
    global GP_TIMEOUT
    GP_TIMEOUT = secs
    PP.IRR.clear()

    def alarm(*_):
        raise TimeoutError
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(secs)
    t0 = time.time()
    res = {"id": r["id"], "tag": r["tag"]}
    try:
        text, ev, meta = entry(r["id"], r["file"], r["line"], r["sympy"], r["tag"], r.get("xy"))
        res.update(status="produced", lean=text + "\n" + ev, meta=meta)
    except TimeoutError:
        res.update(status="timeout")
    except Refuse as ex:
        res.update(status="refused", reason=str(ex)[:300])
    except MemoryError:
        res.update(status="memory")
    except Exception as ex:   # noqa: BLE001 (a producer bug: recorded, not hidden)
        res.update(status="error", reason=f"{type(ex).__name__}: {ex}"[:300])
    finally:
        signal.alarm(0)
    res["secs"] = round(time.time() - t0, 2)
    return res


def produce_all(rows, jobs=8, secs=600, mem_gb=6):
    import multiprocessing as mp
    from concurrent.futures import ProcessPoolExecutor, as_completed
    out = []
    with ProcessPoolExecutor(max_workers=jobs, mp_context=mp.get_context("fork")) as ex:
        futs = {ex.submit(produce_row, r, secs, mem_gb): r for r in rows}
        for fu in as_completed(futs):
            try:
                res = fu.result()
            except Exception as e:   # noqa: BLE001
                r = futs[fu]
                res = {"id": r["id"], "tag": r["tag"], "status": "error", "reason": f"worker: {e}"[:200], "secs": None}
            out.append(res)
            print(f"  {res['id']}: {res['status']} {res.get('reason', '')[:100]} ({res['secs']} s)",
                  file=sys.stderr, flush=True)
    return out


def lean_batches(prods, batch=6, jobs=3, secs=900, tag="b"):
    from concurrent.futures import ThreadPoolExecutor
    os.makedirs(WORK, exist_ok=True)
    groups = [prods[k:k + batch] for k in range(0, len(prods), batch)]

    def one(k):
        f = os.path.join(WORK, f"{tag}_{k}.lean")
        with open(f, "w") as fh:
            fh.write(lean_header() + "\n" + "\n".join(p["lean"] for p in groups[k]) + "\nend StageP\n")
        return (k,) + PP.run_lean(f, secs)
    got = {}
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for k, rc, out, dt, peak in ex.map(one, range(len(groups))):
            tags = {p["tag"] for p in groups[k]}
            for line in out.splitlines():
                ps = line.split("\t")
                if ps[0] in tags:
                    got[ps[0]] = {"answer": ps[1], "diag": "\t".join(ps[2:]), "batch": f"{tag}_{k}",
                                  "batch_secs": round(dt), "batch_peak_mb": round(peak), "batch_rc": rc}
            errs = [l for l in out.splitlines() if "error" in l.lower()][:3]
            print(f"lean {tag}_{k}: rc {rc}, {dt:.0f} s, {peak:.0f} MB, {len(groups[k])} entries"
                  + (f"; {errs}" if errs else ""), file=sys.stderr, flush=True)
    return got


def reach(ids, outpath, jobs=8, ljobs=3, batch=6, secs=600, mem_gb=6):
    p1 = {r["id"]: r for r in json.load(open(PASS1))}
    byid = rows_by_id()
    rows = []
    for i in ids:
        r = byid[i]
        r["xy"] = p1.get(i, {}).get("xy")
        rows.append(r)
    t0 = time.time()
    prods = produce_all(rows, jobs=jobs, secs=secs, mem_gb=mem_gb)
    t1 = time.time()
    ok = [p for p in prods if p["status"] == "produced"]
    got = lean_batches(ok, batch=batch, jobs=ljobs, tag="reach")
    miss = [p for p in ok if p["tag"] not in got]
    if miss:
        got.update(lean_batches(miss, batch=1, jobs=ljobs, secs=1800, tag="solo"))
    t2 = time.time()
    table = []
    for p in prods:
        r = byid[p["id"]]
        g = got.get(p["tag"], {})
        ans = g.get("answer", "-" if p["status"] != "produced" else "no Lean output")
        table.append({"id": p["id"], "integrand": r["integrand"], "rubi": r["rubi"],
                      "residue_type": r["residue_type"], "producer": p["status"], "reason": p.get("reason", ""),
                      "secs": p["secs"], "meta": p.get("meta"), "routeExpr6": ans, "diag": g.get("diag", ""),
                      "agree": PP.agree(ans, r["rubi"]), "batch": g.get("batch"),
                      "batch_secs": g.get("batch_secs"), "batch_peak_mb": g.get("batch_peak_mb")})
    json.dump(table, open(outpath, "w"), indent=0)
    print(f"times: producer {t1 - t0:.0f} s; Lean {t2 - t1:.0f} s", file=sys.stderr)
    return table


# ------------------------------------------------------------------ self-test (rules 9, 9b)
# honest cases (Rubi entries, expected routeExpr6 answer): GI5b with GI5a log terms and a root term
# (889, y^3 = x^3 + 2), root terms only (1.1.3.4:900: the map y = w^2), GI5b notElementary (1.3.2:184,
# a residue-free elliptic remainder), GI5a alone with the producer's rational log term, integral
# (1.1.3.2:1331) and notElementary (1.3.2:182), mixed (1.2.2.4:336)
ST_HONEST = [("1.1.3.2:889", "gc integral/2/1"), ("1.1.3.4:900", "gc integral/0/2"),
             ("1.3.2:184", "gc notElementary/0/1"), ("1.1.3.2:1331", "gc gi5a integral/1"),
             ("1.3.2:182", "gc gi5a notElementary/1"), ("1.2.2.4:336", "gc integral/1/1")]
# negative controls: (name, entry, Lean transformation of the GCert5b, expected answer, expected diag)
_RT0 = "fun cb => { cb with rts := cb.rts.modify 0 (fun t => "
_TS0 = "fun cb => { cb with c5 := { cb.c5 with logs := cb.c5.logs.modify 0 (fun t => "
ST_NEG = [
    ("a root term dropped (residues left)", "1.1.3.2:889", "fun cb => { cb with rts := cb.rts.drop 1 }",
     "base rootOverLog", "unproved"),
    ("e doubled in the first root term", "1.1.3.2:889", _RT0 + "{ t with e := 2 * t.e }) }",
     "base rootOverLog", "unproved"),
    ("u's inverse off (2u', checkRoot)", "1.1.3.2:889",
     _RT0 + "{ t with u' := t.u'.map (fun r => r.map (pC 2 * ·)) }) }", "base rootOverLog", "roots [false"),
    ("R replaced by R(2z) with its own Bezout pair, u kept (9b: every check but the product passes)",
     "1.1.3.2:889", "R2", "base rootOverLog", "roots [false"),
    ("zero coefficient e = 0 (9b)", "1.1.3.2:889", _RT0 + "{ t with e := 0 }) }", "base rootOverLog", "roots [false"),
    ("u = u' = 0 (9b: degenerate witness)", "1.1.3.2:889",
     _RT0 + "{ t with u := t.u.map (fun _ => []), u' := t.u'.map (fun _ => []) }) }", "base rootOverLog",
     "roots [false"),
    ("the remainder's Hermite witness forged (h := x b_0; 889's h is 0, so 2h would be vacuous)", "1.1.3.2:889",
     "fun cb => { cb with rem := { cb.rem with hw := { cb.rem.hw with h := ⟨[pX], 1⟩ } } }",
     "base rootOverLog", "unproved"),
    ("GI5a's log coefficient doubled (889)", "1.1.3.2:889", _TS0 + "{ t with a := 2 * t.a }) } }",
     "base rootOverLog", "unproved"),
    ("notElementary without its root term (9b: the remainder keeps residues)", "1.3.2:184",
     "fun cb => { cb with rts := [] }", "base rootOverLog", "unproved"),
    ("notElementary with e doubled (9b: claim notElementary on a wrong log part)", "1.3.2:184",
     _RT0 + "{ t with e := 2 * t.e }) }", "base rootOverLog", "unproved"),
    ("GI5a alone: the log term's coefficient negated (1331)", "1.1.3.2:1331", _TS0 + "{ t with a := -t.a }) } }",
     "base rootOverLog", "gi5a"),
    ("mixed: the GI5a log term dropped (336)", "1.2.2.4:336", "fun cb => { cb with c5 := { cb.c5 with logs := [] } }",
     "base rootOverLog", "unproved"),
    # invariance, not a refusal: rw2 is read only on a refusal, so the answer stands
    ("the remainder's residue witness replaced by GI5a's (answer stands)", "1.1.3.2:889",
     "fun cb => { cb with rw2 := cb.c5.rw }", "gc integral/2/1", ""),
]


def selftest():
    gpbad = RT.gp_errors_selftest()   # GP warnings are not errors; GP errors are (rule 9)
    print("gp_errors negative controls: " + ("FAILED " + "; ".join(gpbad) if gpbad else
                                              "passed (warning only: none; 1/0 and warning + 1/0: refused; parisizemax "
                                              "below the worker cap; stack growth under the cap works; gp single-threaded)"))
    if gpbad:
        return 1
    byid = rows_by_id()
    p1 = {r["id"]: r for r in json.load(open(PASS1))}
    out = [lean_header()]
    sug = {}
    for rid, _ in ST_HONEST:
        r = byid[rid]
        text, ev, meta = entry(rid, r["file"], r["line"], r["sympy"], r["tag"], p1[rid]["xy"])
        out += [text, ev]
        sug[rid] = PP.lean_sugar(PP.tree_of(r["sympy"]))
        if rid == "1.1.3.2:889":
            R = sp.Poly(sp.sympify(meta["roots_R"][0]), Z)
            R2 = sp.Poly(R.as_expr().subs(Z, 2 * Z), Z)
            s2, t2, h = R2.gcdex(R2.diff(Z))
            assert h.as_expr() == 1 and R2 != R
            lit = lambda q: PP.lp(q.as_expr().subs(Z, x))  # noqa: E731
            r2 = _RT0 + f"{{ t with R := {lit(R2)}, s := {lit(s2)}, t := {lit(t2)} }}) }}"
        print(f"{rid}: {meta['map']}; terms {meta['terms']}")
    for k, (name, rid, post, _, _) in enumerate(ST_NEG):
        post = r2 if post == "R2" else post
        tg = byid[rid]["tag"]
        out.append(f'#eval IO.println (run6b "neg{k}" {sug[rid]} St_{tg} Ce_{tg} Ce1_{tg} Ts_{tg} Rt_{tg} ({post}))')
    out.append("end StageP\n")
    os.makedirs(WORK, exist_ok=True)
    f = os.path.join(WORK, "SelfTest5b.lean")
    open(f, "w").write("\n".join(out))
    rc, txt, dt, peak = PP.run_lean(f, 900)
    got = {l.split("\t")[0]: l.split("\t")[1:] for l in txt.splitlines() if "\t" in l}
    bad = []
    for rid, want in ST_HONEST:
        ans = got.get(byid[rid]["tag"], ["(no output)"])
        print(f"honest {rid}: {' | '.join(ans)}")
        if ans[0] != want:
            bad.append(f"{rid}: want {want}, got {ans}")
    for k, (name, rid, _, want, dg) in enumerate(ST_NEG):
        ans = got.get(f"neg{k}", ["(no output)", ""])
        ok = ans[0] == want and dg in "\t".join(ans[1:])
        print(f"negative control {k} ({name}): {' | '.join(ans)} -> {'as expected' if ok else 'NOT AS EXPECTED'}")
        if not ok:
            bad.append(f"neg{k} {name}: want {want} with '{dg}', got {ans}")
    errs = [l for l in txt.splitlines() if "error" in l.lower()]
    print(f"Lean: rc {rc}, {dt:.0f} s, peak {peak:.0f} MB; {len(errs)} error lines")
    if bad or rc != 0 or errs:
        print("SELFTEST FAILED:\n  " + "\n  ".join(bad + errs[:5]))
        return 1
    print(f"selftest passed: {len(ST_HONEST)} honest cases, {len(ST_NEG)} controls as expected")
    return 0


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--entry")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--reach")
    ap.add_argument("--out")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--secs", type=int, default=600, help="producer time limit per entry (s)")
    ap.add_argument("--mem-gb", type=int, default=6, help="producer address-space cap per worker (GB; gp inherits it)")
    ap.add_argument("-o")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(selftest())
    if a.reach:
        table = reach(json.load(open(a.reach)), a.out, jobs=a.jobs, secs=a.secs, mem_gb=a.mem_gb)
        from collections import Counter
        print(Counter(t["producer"] for t in table))
        print(Counter(t["routeExpr6"].split(" ")[0] + " " + t["routeExpr6"].split(" ")[1][:14]
                      if t["routeExpr6"].count(" ") else t["routeExpr6"] for t in table))
        return
    r = rows_by_id()[a.entry]
    p1 = {q["id"]: q for q in json.load(open(PASS1))}
    text, ev, meta = entry(a.entry, r["file"], r["line"], r["sympy"], r["tag"], p1.get(a.entry, {}).get("xy"))
    print(json.dumps(meta, indent=1, default=str), file=sys.stderr)
    f = a.o or os.path.join(WORK, f"{r['tag']}.lean")
    open(f, "w").write(lean_header() + "\n" + text + "\n" + ev + "\nend StageP\n")
    rc, txt, dt, peak = PP.run_lean(f, 900)
    print(txt.strip())
    print(f"Lean: rc {rc}, {dt:.0f} s, peak {peak:.0f} MB")


if __name__ == "__main__":
    main()

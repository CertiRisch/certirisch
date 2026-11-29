"""Negative controls for Test/K0Iface.lean (ADR 0057 Appendix C, v3 rules; CLAUDE.md rules 9, 9b).

Each control inserts declarations into a copy of Test/K0Iface.lean just before the
`#k0_iface_check` command; each must be refused, citing the expected rule and declaration, with no
other error. The positive controls must pass. Controls: the draft's N1-N6, the re-review's probes
X1-X11 (the six the lead named: X1, X1b, X2, X6, X4, X9), C1-C2 and P1-P2.

C1-C2 cover the check's caches (debt 22, lead 2026-11-29): each has two violating declarations that
share the denied constant (C1) or the leaking subexpression (C2), and the refusal must name both,
so the second declaration's verdict comes from a cache hit. An expectation is a string or a tuple of
strings, all of which must appear.

The copies compile in parallel, at most `--jobs N` at once (default 4), each under Lean's memory cap
(`proclimit.run_lean`), on the pattern of `scripts/test_adr39_statements.py` (lead, 2026-11-24: K0-2b's
29 generic modules put 1,893 declarations in scope; 20 compiles one after another passed the 900 s
self-test limit in the gate). Results are printed in the controls' order.

Run from the repository root: python3 scripts/test_k0_iface.py [--jobs N]
"""
import argparse
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

SRC = 'Test/K0Iface.lean'
NF = 'Risch.NumField.NF'
C = [
 # v2's controls (rules 9, 9b)
 ('N1 direct use of an implementation module (NF arithmetic)', 'I1 Risch.GC.bad1',
  f'def Risch.GC.bad1 {{P : CompPoly.Extension.ExtensionParams ℚ}} [Fact (Irreducible P.poly)] (a : {NF} P) : {NF} P := a * a\n', None),
 ('N2 NF.inv called in generic code', 'I1 Risch.GC.bad2',
  f'def Risch.GC.bad2 {{P : CompPoly.Extension.ExtensionParams ℚ}} [Fact (Irreducible P.poly)] (a : {NF} P) : {NF} P := Risch.NumField.NF.inv a\n', None),
 ('N3 re-export through a neutral name outside NS', 'which reaches',
  'def Risch.Neutral.fsys := Risch.AlgC.factorSystemQ\ndef Risch.GC.bad3 (g : Risch.Poly ℚ) := (Risch.Neutral.fsys.factor g).length\n', None),
 ('N4 re-export through a ℚ wrapper of NS (irrQZ)', 'Risch.GC.bad4 uses Risch.GC.K.irrQZ',
  'def Risch.GC.bad4 (g : Risch.Poly ℚ) : Bool := Risch.GC.K.irrQZ.check g (Risch.GC.K.irrQZ.produce g)\n', None),
 ('N5 bare Curve in generic code (the K := ℚ default)', 'I2 Risch.GC.bad5',
  'def Risch.GC.bad5 (C : Risch.GC.Curve) : ℕ := C.n\n', None),
 ('N6 bare OrderBasis in a generic statement', 'I2 Risch.GC.bad6',
  'theorem Risch.GC.bad6 (B : Risch.GC.OrderBasis) : B.num.length = B.num.length := rfl\n', None),
 # the re-review's probes (the lead's M-3: the six; then the others)
 ('X1 a private declaration with a bare Curve, used by a generic one', 'I2 _private',
  'private def Risch.GC.badp (C : Risch.GC.Curve) : ℕ := C.n\n'
  'def Risch.GC.usesp {K : Type} [Field K] (C : Risch.GC.Curve K) : ℕ := C.n + Risch.GC.badp ⟨2, []⟩\n', None),
 ('X1b Curve.mk at ℚ in a generic declaration', 'I2 Risch.GC.bad1b',
  'def Risch.GC.bad1b {K : Type} [Field K] (C : Risch.GC.Curve K) : ℕ := C.n + (Risch.GC.Curve.mk (K := ℚ) 2 []).n\n', None),
 ('X2 Curve applied to an abbreviation of ℚ', 'I2 Risch.GC.badx2',
  'abbrev Risch.Neutral.QQ := ℚ\ndef Risch.GC.badx2 (C : Risch.GC.Curve Risch.Neutral.QQ) : ℕ := C.n\n', None),
 ('X6 a bare-Curve constant outside NS, used by generic code', 'which reaches Risch.Neutral.c0',
  'def Risch.Neutral.c0 : Risch.GC.Curve := ⟨2, []⟩\ndef Risch.GC.badx6 : ℕ := Risch.Neutral.c0.n\n', None),
 ('X4 CompPoly Ext arithmetic (NF P\'s representation) in generic code', 'I1 Risch.GC.badx4 uses CompPoly.Extension',
  'def Risch.GC.badx4 {P : CompPoly.Extension.ExtensionParams ℚ} (a : CompPoly.Extension.Ext P) : CompPoly.Extension.Ext P := a * a\n', None),
 ('X9 a declaration nested under an allowlisted ℚ declaration (checkPlace.*) using NF', 'I1 Risch.GC.K.irrQZ.bad9',
  f'def Risch.GC.K.irrQZ.bad9 {{P : CompPoly.Extension.ExtensionParams ℚ}} [Fact (Irreducible P.poly)] (a : {NF} P) : {NF} P := a * a\n', None),
 ('X3 Curve applied to (id ℚ)', 'I2 Risch.GC.badx3',
  'def Risch.GC.badx3 : ℕ := @Risch.GC.Curve.n (id ℚ) (inferInstanceAs (Zero ℚ)) (@Risch.GC.Curve.mk (id ℚ) (inferInstanceAs (Zero ℚ)) 2 [])\n', None),
 ('X5 F1 internal (berlekamp) in generic code, without the Risch.GC ban', 'I1 Risch.GC.badx5 uses Risch.AlgC.berlekamp',
  'def Risch.GC.badx5 (p : ℕ) [Fact p.Prime] (f : Risch.Poly (ZMod p)) : ℕ := (Risch.AlgC.berlekamp (p := p) f).length\n', None),
 ('X7 Poly ℚ spelled out in a generic definition', 'I3 Risch.GC.badx7',
  'def Risch.GC.badx7 (g : Risch.Poly ℚ) : Risch.Poly ℚ := g * g\n', None),
 ('X8 Rat.num/den in a generic definition', 'I3 Risch.GC.badx8',
  'def Risch.GC.badx8 {K : Type} [Field K] (C : Risch.GC.Curve K) (q : ℚ) : ℤ := q.num + q.den + C.n\n', None),
 ('X10 an implementation reached through a partial def outside NS', 'Risch.Neutral.pfs',
  'partial def Risch.Neutral.pfs (g : Risch.Poly ℚ) : ℕ := (Risch.AlgC.factorSystemQ.factor g).length\n'
  'def Risch.GC.badx10 {K : Type} [Field K] (C : Risch.GC.Curve K) : ℕ := C.n + Risch.Neutral.pfs 0\n', None),
 ('X11 @[implemented_by] on a generic definition', 'I4 Risch.GC.badx11',
  'def Risch.Neutral.impl {K : Type} [Field K] (C : Risch.GC.Curve K) : ℕ := C.n + 1\n'
  '@[implemented_by Risch.Neutral.impl] def Risch.GC.badx11 {K : Type} [Field K] (C : Risch.GC.Curve K) : ℕ := C.n\n', None),
 # the caches (debt 22): the second declaration's verdict is a cache hit
 ('C1 two generic declarations using NF.inv (the per-constant verdict cache)', ('I1 Risch.GC.badc1a', 'I1 Risch.GC.badc1b'),
  f'def Risch.GC.badc1a {{P : CompPoly.Extension.ExtensionParams ℚ}} [Fact (Irreducible P.poly)] (a : {NF} P) : {NF} P := Risch.NumField.NF.inv a\n'
  f'def Risch.GC.badc1b {{P : CompPoly.Extension.ExtensionParams ℚ}} [Fact (Irreducible P.poly)] (a : {NF} P) : {NF} P := Risch.NumField.NF.inv a\n', None),
 ('C2 two generic declarations with a bare Curve (the I2 subexpression cache)', ('I2 Risch.GC.badc2a', 'I2 Risch.GC.badc2b'),
  'def Risch.GC.badc2a (C : Risch.GC.Curve) : ℕ := C.n\n'
  'def Risch.GC.badc2b (C : Risch.GC.Curve) : ℕ := C.n\n', None),
 # positive controls
 ('P1 a ℚ wrapper (allowlisted by exact name) using zcertOf passes', None,
  'def Risch.GC.QWrap (g : Risch.Poly ℚ) := Risch.AlgC.zcertOf g\n', 'QWrap'),
 ('P2 a generic definition through the interfaces only passes', None,
  'def Risch.GC.okGen {K : Type} [Field K] [DecidableEq K] {W : Type} (S : Risch.AlgC.IrrCertSystem K W) (C : Risch.GC.Curve K) (w : W) : Bool := S.check (Risch.GC.pXK ^ C.n) w\n', None),
]


def check(src, k, control):
    name, expect, decl, extra_allow = control
    body = src[:k] + '\n' + decl + src[k:]
    if extra_allow is not None:
        assert body.count('allow [PQ,') == 1
        body = body.replace('allow [PQ,', f'allow [{extra_allow}, PQ,')
    with tempfile.TemporaryDirectory(dir=os.path.expanduser('~/scratch')) as d:
        path = os.path.join(d, 'K0IfaceNeg.lean')
        open(path, 'w').write(body)
        try:
            r = proclimit.run_lean(['lake', 'env', 'lean', path], timeout=900)
            out = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            return False, f'FAIL | {name} | timeout (900 s)', ''
    failed = 'interface check failed' in out
    other = [l for l in out.split('\n') if ': error' in l and 'interface check failed' not in l]
    if expect is None:
        good = (not failed) and 'interface check passed' in out and not other
    else:
        exps = (expect,) if isinstance(expect, str) else expect
        good = failed and all(e in out for e in exps) and not other
    line = f"{'PASS' if good else 'FAIL'} | {name} | {'refused' if failed else 'accepted'} | other errors: {len(other)}"
    return good, line, '' if good else out[-1500:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=4, help='compiles at once (default 4)')
    jobs = ap.parse_args().jobs
    if jobs < 1:
        ap.error('--jobs must be at least 1')
    src = open(SRC).read()
    k = src.rindex('\n#k0_iface_check ')
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda c: check(src, k, c), C))
    ok = True
    for good, line, tail in results:
        ok &= good
        print(line)
        if tail:
            print(tail)
    print(f'all controls behave ({len(C)} controls, {jobs} at a time)' if ok else 'CONTROL FAILURE')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

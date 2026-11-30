#!/usr/bin/env python3
"""Negative controls for scripts/check_k_hyps.py (CLAUDE.md rules 9, 9b): a ℚ original and K texts that
keep, drop, rename, or allow-list a hypothesis."""
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q = """namespace Risch.G5
theorem foo (C : Curve) (f : PQ) (hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) {x : ℚ} (hx : pInt p x = true) :
    True := trivial
end Risch.G5
"""
K_OK = """```lean
/-- **K0-T1 (G5 `foo`).** -/
theorem fooK (C : Curve K) (f : Poly K) (hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) {x : K} (hx : ‖σ₀ x‖ ≤ 1) :
    True := by
  sorry
```
"""
K_DROP = K_OK.replace("(hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) ", "")
K_RENAME = K_OK.replace("(hx : ", "(hxA : ")
# M2-labelled K texts (ADR 0058's amendments; lead, 2026-11-29): the label is read, not only `K0-`
K_M2_DROP = K_DROP.replace("**K0-T1 (G5 `foo`).**", "**M2-T1 (G5 `foo`).**")
K_M2_NOTICK = K_DROP.replace("**K0-T1 (G5 `foo`).**", "**M1-S12ᵇK (new; the K text of the lemma).**")


def run(adr, allow=None):
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / 'Risch' / 'G5').mkdir(parents=True)
        (root / 'Risch' / 'G5' / 'Foo.lean').write_text(Q)
        (root / 'adr_fixture.txt').write_text(adr)
        args = [sys.executable, str(HERE / 'check_k_hyps.py'), str(root / 'adr_fixture.txt'), '--root', str(root)]
        if allow is not None:
            (root / 'a.allow').write_text(allow)
            args += ['--allow', str(root / 'a.allow')]
        r = subprocess.run(args, capture_output=True, text=True)
        return r.returncode, r.stdout


cases = [
    ('honest K text keeps every hypothesis', run(K_OK), lambda rc, out: rc == 0 and 'MISSING' not in out),
    ('a dropped hypothesis (H15\'s hpn) is reported', run(K_DROP),
     lambda rc, out: rc == 1 and 'hpn' in out and 'K0-T1' in out),
    ('a renamed hypothesis is reported for review', run(K_RENAME), lambda rc, out: rc == 1 and 'hx ' in out),
    ('an allow-listed absence passes', run(K_DROP, 'K0-T1 hpn  recorded in the ADR\n'),
     lambda rc, out: rc == 0),
    ('an allow entry for another label does not', run(K_DROP, 'K0-T2 hpn  other\n'),
     lambda rc, out: rc == 1 and 'hpn' in out),
    ('an M2-labelled K text with a dropped hypothesis is reported', run(K_M2_DROP),
     lambda rc, out: rc == 1 and 'hpn' in out and 'M2-T1' in out),
    ('a label naming no ℚ declaration: the original is found by the K name (fooK → foo)', run(K_M2_NOTICK),
     lambda rc, out: rc == 1 and 'hpn' in out and 'M1-S12ᵇK' in out),
    ('the honest M2-labelled text passes', run(K_OK.replace("**K0-T1 (G5 `foo`).**", "**M2-T1 (G5 `foo`).**")),
     lambda rc, out: rc == 0 and 'MISSING' not in out),
]
ok = True
for name, (rc, out), good in cases:
    g = good(rc, out)
    ok &= g
    print(f"{'ok  ' if g else 'FAIL'} {name} (exit {rc})")
print('test_check_k_hyps: all cases ok' if ok else 'test_check_k_hyps: FAILURE')
sys.exit(0 if ok else 1)

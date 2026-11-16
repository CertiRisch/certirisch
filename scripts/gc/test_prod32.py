"""Self-test for scripts/gc/prod32.py (untrusted producer; run by hand, the ADR 0011 rule).

Honest check: every `def` line prod32.py emits occurs verbatim in Test/Adr32Checks.lean (ADR 0032's
Appendix B data, copied from the producer's output when the ADR was drafted), and there are at least
MIN_DEFS of them. Negative controls (CLAUDE.md rules 9, 9b): the comparison must reject (a) an emitted
line with one coefficient changed, (b) an emitted line dropped from the reference, (c) an empty
producer output (vacuity), (d) a reference with every line's trailing token changed.

Run: ~/venvs/risch/bin/python -I scripts/gc/test_prod32.py
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
REF = os.path.join(ROOT, "Test", "Adr32Checks.lean")
MIN_DEFS = 25


def defs_of(text):
    return [line for line in text.splitlines() if line.startswith("def ")]


def check(gen_text, ref_lines):
    """True iff the generated data has at least MIN_DEFS `def` lines, all in the reference."""
    defs = defs_of(gen_text)
    return len(defs) >= MIN_DEFS and all(d in ref_lines for d in defs)


def main():
    out = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "gc", "prod32.py")],
                         cwd=ROOT, capture_output=True, text=True, timeout=600)
    if out.returncode != 0:
        print("prod32.py failed:", out.stderr[-500:]); return 1
    gen = out.stdout
    ref = set(open(REF, encoding="utf-8").read().splitlines())
    fails = []
    if not check(gen, ref):
        fails.append("honest: the producer's output does not reproduce Appendix B")
    defs = defs_of(gen)
    # (a) one coefficient changed in one emitted line
    victim = next(d for d in defs if re.search(r"\(\d+ : ℚ\)", d))
    bad = re.sub(r"\((\d+) : ℚ\)", lambda m: f"({int(m.group(1)) + 1} : ℚ)", victim, count=1)
    if check(gen.replace(victim, bad), ref):
        fails.append("negative (a): a changed coefficient was accepted")
    # (b) an emitted line missing from the reference
    if check(gen, ref - {defs[0]}):
        fails.append("negative (b): a missing reference line was accepted")
    # (c) empty output
    if check("", ref):
        fails.append("negative (c): an empty output was accepted")
    # (d) every reference line perturbed
    if check(gen, {r + " " for r in ref}):
        fails.append("negative (d): a perturbed reference was accepted")
    if fails:
        print("\n".join(fails)); return 1
    print(f"test_prod32 passed ({len(defs)} defs reproduced; 4 negative controls rejected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

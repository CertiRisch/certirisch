"""Harness negative controls for the per-section mode of scripts/test_s2b_statements.py (ADR 0051,
"Statement check per section"). Run from anywhere: python3 notes/decisions/0051-draft/s2bs/sec_negctl.py.
Expected: exit status of main 1, failures exactly C1 and the unit of T_rischK₀E_total (C2)."""
import importlib.util, sys
from pathlib import Path
W = Path(__file__).resolve().parents[4]  # the repo root
spec = importlib.util.spec_from_file_location("t", W / "scripts/test_s2b_statements.py")
t = importlib.util.module_from_spec(spec); spec.loader.exec_module(t)
src = t.SRC.read_text(encoding="utf-8")
# C2: section T_rischK₀E_total reads T_rischK₀E_sound's theorem (fine in the whole file, not alone)
old = "#same_binders S2bStatements.rischK₀E_total Risch.S2b.rischK₀E_total\nend T_rischK₀E_total"
assert src.count(old) == 1
mod = src.replace(old, "#check @S2bStatements.rischK₀E_sound\n" + old)
p = Path.home() / "scratch/S2bStatementsC2.lean"; p.write_text(mod, encoding="utf-8")
real = [x for x in t.PERTURB if x[0] == "B-S3 without the regular-check hypothesis"]
assert len(real) == 1
t.HONEST = [("unchanged", None, None)]
t.PERTURB = real + [
    ("C1 inert (whitespace inside a section)", "theorem rischK₀E_sound (P", "theorem  rischK₀E_sound (P", "inert"),
    ("C3 in the header", "set_option autoImplicit false\n", "set_option autoImplicit false\nexample : False := rfl\n", "header"),
]
sys.argv = ["test_s2b_statements.py", "--src", str(p), "--keep"]
rc = t.main()
print("rc", rc)

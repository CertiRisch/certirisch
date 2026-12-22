#!/usr/bin/env python3
"""Negative control for Test/Adr65GKStatements.lean, part c: the refusal meanings, CompleteOn2K, the conversions, and D-K1 amendment A's structures and classes (its check, producers and instances are part d) (run: python3
scripts/test_adr65gkc_statements.py). Split from scripts/test_adr65gk_statements.py (part a, the statement
perturbations) before the first gate (the lead, 2026-12-22), so that neither run nears the 900 s self-test limit under
a gate's load. The perturbations, the honest copies and the code are scripts/test_adr65gk_statements.py's; this
script runs its part c. ADR 0065 §28.49 (field-generic class C, stage 1, group 1)."""
import importlib.util, sys
from pathlib import Path

_spec = importlib.util.spec_from_file_location(
    "test_adr65gk_statements", Path(__file__).resolve().parent / "test_adr65gk_statements.py")
_m = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_m)

if __name__ == "__main__":
    sys.exit(_m.main("c"))

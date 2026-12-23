#!/usr/bin/env python3
"""Negative control for Test/Adr65GKStatements.lean, part e: the D-K2 package (ADR 0065 §28.54, signed off
2026-12-22): S-K1, S-K2 and the NF P headline (amendment B), the runs' binders, D-K2's and D-K3's bodies and the stage
bodies D-K2 unfolds to, including useFallbackK (run: python3 scripts/test_adr65gke_statements.py). Its own part, so
that no part nears the 900 s self-test limit under a gate's load. The perturbations, the honest copies and the code
are scripts/test_adr65gk_statements.py's; this script runs its part e."""
import importlib.util, sys
from pathlib import Path

_spec = importlib.util.spec_from_file_location(
    "test_adr65gk_statements", Path(__file__).resolve().parent / "test_adr65gk_statements.py")
_m = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_m)

if __name__ == "__main__":
    sys.exit(_m.main("e"))

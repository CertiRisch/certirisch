"""ADR 0031 (G0-F), F5: one corpus entry through the untrusted producer, in its own process.

scripts/run_g0fcorpus.py runs this under proclimit (600 s, 6 GB; ADR 0031 T7), so a runaway
sympy computation cannot exhaust the shared machine (the v1 review: entry 3982 peaked at 10.3 GB).
Usage: python -I scripts/g0f_produce_one.py [--input] NAME TEXT PHIS_JSON  ->  one JSON line on stdout.
With --input, TEXT is `toG0F e` printed by Lean as JSON (ADR 0031 amendment R, RF-2)."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sympy as sp  # noqa: E402
import g0f_producer as P  # noqa: E402

# `--input`: TEXT is `toG0F e` as Lean prints it (JSON; ADR 0031 amendment R, RF-2), not Rubi text
INPUT = "--input" in sys.argv
args = [a for a in sys.argv[1:] if a != "--input"]
name, text = args[0], args[1]
phis = [sp.sympify(p).subs(sp.Symbol("t"), P.t) for p in json.loads(args[2])]
try:
    if INPUT:
        nodes, fe = P.input_from_json(json.loads(text))
        nodes, fe, invs, facs = P.produce_input(nodes, fe, phis)
    else:
        nodes, fe, invs, facs = P.produce(text, phis)
    print(json.dumps({"status": "produced", "nodes": len(nodes), "invs": len(invs),
                      "factors": [(len(F) - 1, p) for F, _, _, _, p in facs],
                      "lean": P.lean_problem(name, nodes, fe, invs, facs)}))
except P.Refuse as ex:
    print(json.dumps({"status": f"producer refuses: {ex}"}))
except Exception as ex:  # noqa: BLE001 (recorded, never an answer)
    print(json.dumps({"status": f"producer error: {type(ex).__name__}: {str(ex)[:150]}"}))

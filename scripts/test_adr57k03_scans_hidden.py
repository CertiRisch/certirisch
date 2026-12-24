"""Negative controls for K0-3's pinned hidden-map scan (run: python3 scripts/test_adr57k03_scans_hidden.py).

Split from scripts/test_adr57k03_scans.py (the lead, 2026-12-21: it reached 77% of its 900 s limit in a gate,
rising with the scanned modules), by the file the cases compile; cases moved unchanged. Its other half is
scripts/test_adr57k03_scans_binders.py (the binder and reuse scans).

`Test/Adr57K03HiddenMaps.lean` (the hidden-map scan, T8) compares what it finds in K0-3's modules
(`Risch.G5.K.*`) with pinned lists. This script shows they have teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copies (and the copies scanning
their own file with nothing planted) must pass. Each copy sets `scanThisFile := true` where it plants
a declaration, so the planted declaration is in scope. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr57k03_scans_hidden-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
HID = ROOT / "Test" / "Adr57K03HiddenMaps.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

JOBS = int(os.environ.get("ADR57K03_SCAN_JOBS", "4"))
FLAG = "def scanThisFile : Bool := false"
FLAG_ON = "def scanThisFile : Bool := true"
H_CMD = "open Adr57K03HiddenMaps in\n#k03_hidden_map_scan"


def plant(cmd, decls):
    return [(FLAG, FLAG_ON), (cmd, decls + "\n\n" + cmd)]


# (file, name, [(old, new)], why it must fail); None for an honest copy (must pass)
CASES = [
    (HID, "hidden maps: unchanged", [], None),
    (HID, "hidden maps: scanning its own file, nothing planted", [(FLAG, FLAG_ON)], None),
    (HID, "hidden maps: a planted theorem using DegOnePrime.Realizes, not listed (T8)",
     plant(H_CMD, "theorem zzPlantH (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime]\n"
                  "    (σ : ℚ →+* ℚ_[R.p]) (h : R.Realizes σ) : R.Realizes σ := h"),
     "an unclassified hidden-map row"),
    (HID, "hidden maps: a planted map-hiding definition (a Prop binding a RingHom) and its use",
     plant(H_CMD, "def zzHide : Prop := ∀ σ : ℚ →+* ℚ, σ 1 = 1\n"
                  "theorem zzUse : zzHide := fun σ => map_one σ"),
     "a new map-hiding definition"),
    (HID, "hidden maps: a planted Set-valued map-hiding definition (L-1″)",
     plant(H_CMD, "def zzHideSet : Set ℕ := {n | ∀ σ : ℚ →+* ℚ, σ n = n}"),
     "a new map-hiding definition"),
    (HID, "hidden maps: a listed row removed (alpha_injOnσ)",
     [("  (`Risch.G5.K.alpha_injOnσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.IsExpansion], \"E, σ\"),\n", "")],
     "a hidden-map row no longer classified"),
    (HID, "hidden maps: a row's definitions changed (IsExpansion dropped from alpha_injOnσ)",
     [("  (`Risch.G5.K.alpha_injOnσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.IsExpansion], \"E, σ\"),\n",
       "  (`Risch.G5.K.alpha_injOnσ, [`Risch.GC.K.DegOnePrime.Realizes], \"σ\"),\n")],
     "the row's hidden maps differ"),
    (HID, "hidden maps: a listed definition removed (OverPlσ)",
     [("def expectedDefs : List Name := [`Risch.G5.K.OverPlσ, `Risch.GC.K.DegOnePrime.Realizes,",
       "def expectedDefs : List Name := [`Risch.GC.K.DegOnePrime.Realizes,")],
     "a map-hiding definition no longer listed"),
    (HID, "hidden maps: the generic-move scope removed (Realizes now in Risch.Algebraic.Generic.G5.K)",
     [(" ||\n      -- the generic move (lead, 2026-12-24): K0-3's ℚ-free declarations, moved with their names unchanged,\n"
       "      -- live under `Risch/Algebraic/Generic/G5/K/`; they stay in the scan's scope\n"
       "      (`Risch.Algebraic.Generic.G5.K).isPrefixOf m\n", "\n")],
     "a listed definition outside the scope"),
    (HID, "hidden maps: an S2 definition removed (QIntσ; ADR 0058 part A S2)",
     [("  `Risch.G5.K.QIntσ, `Risch.G5.K.WitnessExtFσ]", "  `Risch.G5.K.WitnessExtFσ]")],
     "a map-hiding definition no longer listed"),
]


def compile_copy(work, name, path, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / path.name
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr57k03_scans_hidden-", dir=SCRATCH))
    fails = []
    npos = nneg = 0
    jobs = []
    for path, name, subs, why in CASES:
        src = path.read_text(encoding="utf-8")
        text = src
        bad = [o for o, _ in subs if src.count(o) != 1]
        if bad:
            fails.append(f"{name}: a pattern does not occur exactly once (the file changed?): {bad[0][:60]!r}")
            continue
        for o, n in subs:
            text = text.replace(o, n)
        jobs.append((path, name, text, why))
    # 4 copies at a time (lead, 2026-11-25: about 9 minutes sequentially; ~4.4 GB each)
    with ThreadPoolExecutor(max_workers=JOBS) as ex:
        results = list(ex.map(lambda j: compile_copy(work, j[1], j[0], j[2]), jobs))
    for (path, name, text, why), (rc, out) in zip(jobs, results):
        ok = rc == 0 and "error" not in out
        if why is None:
            npos += 1
            if not ok:
                fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
        else:
            nneg += 1
            if ok:
                fails.append(f"{name}: perturbed copy compiled ({why})")
            elif "scan" not in out:
                fails.append(f"{name}: failed, but not at a scan (rc={rc}): {out[:300]}")
    if fails:
        print("Adr57K03 hidden-map scan negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr57K03 hidden-map scan negative control passed ({npos} positive, {nneg} negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

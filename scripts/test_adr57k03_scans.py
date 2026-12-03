"""Negative controls for K0-3's pinned scans (run: python3 scripts/test_adr57k03_scans.py).

`Test/Adr57K03Binders.lean` (the binder scan, T8, and the reuse scan) and
`Test/Adr57K03HiddenMaps.lean` (the hidden-map scan, T8) compare what they find in K0-3's modules
(`Risch.G5.K.*`) with pinned lists. This script shows they have teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copies (and the copies scanning
their own file with nothing planted) must pass. Each copy sets `scanThisFile := true` where it plants
a declaration, so the planted declaration is in scope. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr57k03_scans-XXXXXXXX/ (rule 8), removed when the run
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
BIND = ROOT / "Test" / "Adr57K03Binders.lean"
HID = ROOT / "Test" / "Adr57K03HiddenMaps.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

JOBS = int(os.environ.get("ADR57K03_SCAN_JOBS", "4"))
FLAG = "def scanThisFile : Bool := false"
FLAG_ON = "def scanThisFile : Bool := true"
B_CMD = "open Adr57K03Binders in\n#k03_binder_scan"
H_CMD = "open Adr57K03HiddenMaps in\n#k03_hidden_map_scan"


def plant(cmd, decls):
    return [(FLAG, FLAG_ON), (cmd, decls + "\n\n" + cmd)]


# (file, name, [(old, new)], why it must fail); None for an honest copy (must pass)
CASES = [
    (BIND, "binders: unchanged", [], None),
    (BIND, "binders: scanning its own file, nothing planted", [(FLAG, FLAG_ON)], None),
    (BIND, "binders: a planted theorem binding a RingHom, not listed (T8)",
     plant(B_CMD, "theorem zzPlant (σ : ℚ →+* ℚ) : σ 1 = 1 := map_one σ"),
     "an unclassified binder"),
    (BIND, "binders: a planted map binder under an auto-generated name of an unlisted theorem",
     plant(B_CMD, "theorem zzRoot : True := trivial\n"
                  "theorem zzRoot._proof_1 (σ : ℚ →+* ℚ) : σ 1 = 1 := map_one σ"),
     "an auto-generated name is accepted only for a definition's or a listed theorem's"),
    (BIND, "binders: a listed theorem whose only map binder is in its auto-generated proof lemma "
           "(resZero3_iff's shape; amendment 2026-12-03)",
     plant(B_CMD, "theorem zzIff : True ↔ True := by\n"
                  "  constructor\n"
                  "  · intro _; trivial\n"
                  "  · intro _\n"
                  "    obtain ⟨L, _, _, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L), Module.finrank ℚ L = 1 :=\n"
                  "      ⟨ℚ, inferInstance, inferInstance, Module.finrank_self ℚ⟩\n"
                  "    have : 0 < Module.finrank ℚ L := by omega\n"
                  "    trivial") +
     [("def expectedBinders : List (Name × String) := [\n",
       "def expectedBinders : List (Name × String) := [\n  (`zzIff, \"G\"),\n")],
     None),
    (BIND, "binders: the same theorem not listed (its omega lemma binds an Algebra instance)",
     plant(B_CMD, "theorem zzIff : True ↔ True := by\n"
                  "  constructor\n"
                  "  · intro _; trivial\n"
                  "  · intro _\n"
                  "    obtain ⟨L, _, _, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L), Module.finrank ℚ L = 1 :=\n"
                  "      ⟨ℚ, inferInstance, inferInstance, Module.finrank_self ℚ⟩\n"
                  "    have : 0 < Module.finrank ℚ L := by omega\n"
                  "    trivial"),
     "an auto-generated lemma of an unlisted theorem"),
    (BIND, "binders: a planted map binder deep in an argument (Algebra instance inside a ∀)",
     plant(B_CMD, "theorem zzDeep : ∀ n : ℕ, (∀ (_ : Algebra ℚ ℚ), n = n) := fun _ _ => rfl"),
     "an unclassified binder"),
    (BIND, "binders: a listed row removed (alpha_injOnσ)",
     [('  (`Risch.G5.K.alpha_injOnσ, "σ"),\n', "")],
     "a binder no longer classified"),
    (BIND, "binders: a listed name that is not a binder theorem",
     [('  (`Risch.G5.K.alpha_injOnσ, "σ"),\n',
       '  (`Risch.G5.K.alpha_injOnσ, "σ"),\n  (`Risch.G5.K.zzNoSuch, "σ"),\n')],
     "the list must stay exact"),
    (BIND, "reuse: two ℚ lemmas added to the reuse list",
     [('  (`Risch.G5.sum_zip_fin, "step 1, NormWdiv"),\n',
       '  (`Risch.G5.sum_zip_fin, "step 1, NormWdiv"),\n'
       '  (`Risch.G5.norm_le_one_of_pInt, "control"),\n  (`Risch.G5.bezout_toPoly, "control"),\n')],
     "they read ℚ"),
    (BIND, "reuse: the ends-in-5 exception removed (the rule still bites disc5_hyp, res5)",
     [("  (`Risch.G5.disc5_hyp, `Risch.G5.disc5),\n  (`Risch.G5.res5, `Risch.G5.disc5)]",
       "  (`Risch.G5.zzNone, `Risch.G5.disc5)]")],
     "they mention disc5"),
    (BIND, "reuse: an exception does not cover ℚ (a ℚ lemma exempted for disc5)",
     [("  (`Risch.G5.res5, `Risch.G5.disc5)]",
       "  (`Risch.G5.res5, `Risch.G5.disc5),\n  (`Risch.G5.norm_le_one_of_pInt, `Risch.G5.disc5)]"),
      ('  (`Risch.G5.sum_zip_fin, "step 1, NormWdiv"),\n',
       '  (`Risch.G5.sum_zip_fin, "step 1, NormWdiv"),\n  (`Risch.G5.norm_le_one_of_pInt, "control"),\n')],
     "the exception is per constant; it still reads ℚ"),
    (BIND, "reuse: a listed name that does not exist",
     [('  (`Risch.G5.sum_zip_fin, "step 1, NormWdiv"),\n',
       '  (`Risch.G5.sum_zip_fin, "step 1, NormWdiv"),\n  (`Risch.G5.zzNoSuch, "control"),\n')],
     "not found"),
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
    work = Path(tempfile.mkdtemp(prefix="test_adr57k03_scans-", dir=SCRATCH))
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
        print("Adr57K03 scans negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr57K03 scans negative control passed ({npos} positive, {nneg} negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

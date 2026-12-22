#!/usr/bin/env python3
"""Self-test of scripts/check_gk_imports.py: an honest tree passes; a direct and a transitive forbidden import, and a
C7a import, each fail (negative controls)."""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHECK = os.path.join(HERE, "check_gk_imports.py")


def tree(files):
    d = tempfile.mkdtemp()
    for rel, text in files.items():
        p = os.path.join(d, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as f:
            f.write(text)
    return d


def run(d):
    return subprocess.run([sys.executable, CHECK, "--root", d], capture_output=True, text=True).returncode


base = {"Risch/GC/C6c7/Run.lean": "import Risch.GC.C6c.Defs\n", "Risch/GC/C6c/Defs.lean": "\n",
        "Risch/GC/C6c7/Core.lean": "import Risch.GC.C6c7.Run\n", "Risch/C7a/Defs.lean": "import Risch.GC.C6c7.Run\n",
        "Risch/Mid.lean": "import Risch.GC.C6c7.Core\n"}
cases = [
    ("honest", {"Risch/GK/Defs.lean": "import Risch.GC.C6c.Defs\n"}, 0),
    ("direct Run", {"Risch/GK/Defs.lean": "import Risch.GC.C6c7.Run\n"}, 1),
    ("transitive Core", {"Risch/GK/Defs.lean": "import Risch.Mid\n"}, 1),
    ("C7a", {"Risch/GK/A.lean": "import Risch.GK.B\n", "Risch/GK/B.lean": "import Risch.C7a.Defs\n"}, 1),
]
fail = 0
for name, extra, want in cases:
    got = run(tree({**base, **extra}))
    ok = got == want
    fail += not ok
    print(("ok  " if ok else "FAIL"), name, "exit", got, "want", want)
print("test_check_gk_imports:", "all cases ok" if not fail else f"{fail} case(s) failed")
sys.exit(1 if fail else 0)

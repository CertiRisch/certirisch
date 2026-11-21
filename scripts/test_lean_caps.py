"""Self-test of the memory caps on the corpus runners' lean compiles (lead, 2026-11-21), with
negative controls (rule 9).

Usage: python3 scripts/test_lean_caps.py   (from the repository root; needs `lake env lean`)

1. Static: every `run_limited` call in the capped functions passes a memory cap (a third
   positional argument or `rss_mb=`, not None): `run_corpus.kernel_baseline`, `many_logs.kernel`,
   `mutate_common.compile_count`; and `run_corpus.main` and `many_logs.main` take their kernel
   baseline from `kernel_baseline` (no uncapped `lake env lean` call of their own, except the one
   KNOWN_UNCAPPED kernel-check compile in `run_corpus.main`, printed as a note and awaiting the
   lead's decision). Negative controls: the
   same check flags a synthetic uncapped call, one with `rss_mb=None`, and a `main` that compiles its
   own baseline.
2. Functional (`run_corpus.kernel_baseline` on a toy file, compiled from the repository root): under
   the default cap it returns a time; at a 64 MB cap (under the toy compile's own peak) it stops the
   run with exit 2 and names the memory status; a toy file with an error also exits 2 (a failed
   baseline compile is never a time).
"""

import ast
import io
import os
import sys
import tempfile
from contextlib import redirect_stderr
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import run_corpus  # noqa: E402

CAPPED = {"run_corpus.py": ["kernel_baseline"], "many_logs.py": ["kernel"],
          "mutate_common.py": ["compile_count"]}
BASELINE_FROM_HELPER = {"run_corpus.py": "main", "many_logs.py": "main"}
# uncapped compiles not (yet) in the signed-off scope, by file, function and command (not line
# numbers): printed on every run, listed for the lead's decision (2026-11-21); any other one fails
KNOWN_UNCAPPED = {("run_corpus.py", "main", "['lake', 'env', 'lean', str(path)]")}


def calls(fn):
    for n in ast.walk(fn):
        if isinstance(n, ast.Call):
            f = n.func
            name = f.attr if isinstance(f, ast.Attribute) else getattr(f, "id", "")
            if name in ("run_limited", "run_limited_rusage"):
                yield n


def is_capped(call):
    kw = {k.arg: k.value for k in call.keywords}
    cap = call.args[2] if len(call.args) > 2 else kw.get("rss_mb")
    return cap is not None and not (isinstance(cap, ast.Constant) and cap.value is None)


def compiles_lean(call):
    return bool(call.args) and "'lean'" in ast.unparse(call.args[0])


def functions(src):
    return {n.name: n for n in ast.walk(ast.parse(src)) if isinstance(n, ast.FunctionDef)}


def static_problems(name, src):
    """Problems of one file's source against CAPPED and BASELINE_FROM_HELPER."""
    fns, bad = functions(src), []
    for fname in CAPPED.get(name, []):
        if fname not in fns:
            bad.append(f"{name}: no function {fname}")
            continue
        cs = list(calls(fns[fname]))
        if not cs:
            bad.append(f"{name}:{fname}: no run_limited call")
        bad += [f"{name}:{c.lineno} ({fname}): uncapped" for c in cs if not is_capped(c)]
    main = BASELINE_FROM_HELPER.get(name)
    if main:
        if main not in fns:
            bad.append(f"{name}: no function {main}")
        else:
            body = fns[main]
            if "kernel_baseline" not in ast.unparse(body):
                bad.append(f"{name}:{main}: kernel baseline not from kernel_baseline")
            for c in calls(body):
                if compiles_lean(c) and not is_capped(c):
                    if (name, main, ast.unparse(c.args[0])) in KNOWN_UNCAPPED:
                        print(f"note: known uncapped, awaiting a decision: {name}:{c.lineno} ({main})")
                    else:
                        bad.append(f"{name}:{c.lineno} ({main}): compiles lean itself, uncapped")
    return bad


def main():
    bad = 0

    def chk(label, got, want):
        nonlocal bad
        ok = got == want
        print(("ok   " if ok else "FAIL ") + f"{label}: {got!r} (want {want!r})")
        bad += not ok

    # 1 static
    for name in CAPPED:
        chk(f"static: {name}", static_problems(name, (ROOT / "scripts" / name).read_text()), [])
    unc = "def kernel(p):\n    run_limited(['lake', 'env', 'lean', p], 300)\n"
    chk("static control: an uncapped call is flagged",
        static_problems("many_logs.py", unc + "def main():\n    kernel_baseline(1, 2)\n"),
        ["many_logs.py:2 (kernel): uncapped"])
    none = "def kernel(p):\n    run_limited(['lake', 'env', 'lean', p], 300, rss_mb=None)\n"
    chk("static control: rss_mb=None is flagged",
        static_problems("many_logs.py", none + "def main():\n    kernel_baseline(1, 2)\n"),
        ["many_logs.py:2 (kernel): uncapped"])
    own = ("def kernel(p):\n    run_limited(['lake', 'env', 'lean', p], 300, 16384)\n"
           "def main():\n    run_limited(['lake', 'env', 'lean', 'b'], 300)\n")
    chk("static control: a main compiling its own baseline is flagged",
        static_problems("many_logs.py", own),
        ["many_logs.py:main: kernel baseline not from kernel_baseline",
         "many_logs.py:4 (main): compiles lean itself, uncapped"])
    # 2 functional
    scratch = Path(os.path.expanduser("~/scratch"))  # rule 8: not /tmp
    scratch.mkdir(parents=True, exist_ok=True)
    d = Path(tempfile.mkdtemp(prefix="test-lean-caps-", dir=scratch))
    try:
        good, err = d / "Base.lean", d / "Err.lean"
        good.write_text("#check Nat\n")
        err.write_text("#check no_such_constant_here\n")
        t = run_corpus.kernel_baseline(good, 120)
        chk("functional: default cap: a time", isinstance(t, float) and t > 0, True)
        for label, f, cap, word in (("a 64 MB cap stops the run", good, 64, "status memory"),
                                    ("an error stops the run", err, run_corpus.LEAN_RSS_MB, "exit 1")):
            buf = io.StringIO()
            try:
                with redirect_stderr(buf):
                    run_corpus.kernel_baseline(f, 120, cap)
                got = ("returned", "")
            except SystemExit as e:
                got = (e.code, word in buf.getvalue())
            chk(f"functional: {label} (exit 2, message names it)", got, (2, True))
    finally:
        import shutil
        shutil.rmtree(d, ignore_errors=True)
    print(f"test_lean_caps: {bad} failures")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

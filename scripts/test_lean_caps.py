"""Self-test of the memory caps on every Lean run (lead, 2026-11-21: no path runs Lean uncapped),
with negative controls (rule 9).

Usage: python3 scripts/test_lean_caps.py   (from the repository root; needs `lake env lean` and,
for part 5, `systemd-run --user`)

1. Static, the corpus runners' kernel compiles: every `run_limited` call in `run_corpus.kernel_baseline`,
   `many_logs.kernel` and `mutate_common.compile_count` passes a memory cap (a third positional
   argument or `rss_mb=`, not None); `run_corpus.main` and `many_logs.main` take their kernel
   baseline from `kernel_baseline` and every compile of their own is capped. Negative controls: a
   synthetic uncapped call, one with `rss_mb=None`, and a `main` that compiles its own baseline.
2. Functional (`run_corpus.kernel_baseline` on a toy file): under the default cap it returns a time;
   at a 64 MB cap it stops the run with exit 2 and names the memory status; a toy file with an
   error also exits 2.
3. Static, the whole tree (`scripts/**/*.py`): every call that can start Lean is capped. A call
   "can start Lean" when its command (or, for a variable, what the file assigns to it) names `lake`
   or `lean` as a list element, contains `lake env`/`lake build`/`lake exe` or `.lake/build/bin`,
   or names a compiled runner (`EXE`, `BIN`). Capped means `proclimit.run_lean` (or a producer's
   own `run_lean`, which wraps proclimit's CLI) without `rss_mb=None`; `run_limited` /
   `run_limited_rusage` with a cap; `proclimit.run_lake_build`; a command that is proclimit's CLI
   with `--rss-mb`; or a command built on `lake_build_scope(...)`. A bare `subprocess` call fails,
   except the EXEMPT entries (file, function: why), each printed. Also every `run_limited` call
   anywhere (Lean or not) outside `test_proclimit.py` passes a cap. Shell (`scripts/**/*.sh`): a
   line that runs `lake env`/`lake build`/`lake exe` must go through `proclimit.py --rss-mb` or
   `systemd-run ... MemoryMax` or `capped.sh MB --` (lead, 2026-12-07), except SHELL_EXEMPT.
   `fullsuite.sh`'s build is `proclimit.LAKE_BUILD_SCOPE` (scripts/capped.sh 16384 --). Negative controls: a bare `subprocess.run(["lake", "env", "lean",
   f])`, a variable command, `run_lean(..., rss_mb=None)`, an uncapped `run_limited` on `[str(EXE)]`,
   and a bare `lake build` line in a shell script are each flagged; honest forms are not.
4. Functional, `proclimit.run_lean` on toy files: a good file gives a CompletedProcess with exit 0
   and its output; a file with an error gives exit 1 (a compile error is a result); a 64 MB cap
   raises LeanCapError (a memory stop is never a result); a 0.01 s timeout raises
   subprocess.TimeoutExpired.
5. Functional, `proclimit.run_lake_build` on a toy Lake project: it builds under the default cap;
   at a 256 MB cap the build fails (the scope kills lean; the toy file allocates about 1 GB).
"""

import ast
import io
import os
import re
import shutil
import subprocess
import time
import threading
import signal
import sys
import tempfile
from contextlib import redirect_stderr
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proclimit  # noqa: E402
import run_corpus  # noqa: E402

CAPPED = {"run_corpus.py": ["kernel_baseline"], "many_logs.py": ["kernel"],
          "mutate_common.py": ["compile_count"]}
BASELINE_FROM_HELPER = {"run_corpus.py": "main", "many_logs.py": "main"}

SUBPROCESS = {"run", "Popen", "check_output", "call", "check_call"}
# bare subprocess calls whose command matches the Lean pattern but runs no uncapped Lean, keyed
# by (script stem under scripts/, function). Stems, not file names: test_docs_only.sh's tripwire
# counts every script a CI script names as reachable, and these are data, not calls.
EXEMPT = {
    ("run_trig_corpus", "locked"): "re-runs this script with --one, whose compile is run_limited "
                                   "with RSS_MB (run_one)",
}
# shell scripts (stem under scripts/) allowed to run lake without a cap of their own
SHELL_EXEMPT = {
    "ci_local/routecheck": "runs only inside the CI gate's container, capped at CI_LOCAL_MEM "
                           "(--memory, no swap)",
    # ADR 0060 §11bf (2026-12-07, PROPOSED with the timing guard): the same reason as routecheck's
    "ci_local/m3timeguard": "runs only inside the CI gate's container, capped at CI_LOCAL_MEM "
                            "(--memory, no swap)",
}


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
                    bad.append(f"{name}:{c.lineno} ({main}): compiles lean itself, uncapped")
    return bad


# --------------------------------------------------------------------------- 3: the whole tree

LEAN_RE = re.compile(r"""['"](lake|lean)['"]|lake (env|build|exe)\b|\.lake/build/bin|\b(EXE|BIN)\b""")


def lean_ish(src):
    return bool(LEAN_RE.search(src))


def tree_problems(rel, src):
    """(problems, exempt notes) of one Python file under scripts/ (rel: its path relative to it)."""
    tree = ast.parse(src)
    assigns = {}
    for n in ast.walk(tree):
        if isinstance(n, ast.Assign):
            for t in n.targets:
                if isinstance(t, ast.Name):
                    assigns.setdefault(t.id, []).append(ast.unparse(n.value))
    owner = {}
    for fn in ast.walk(tree):
        if isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for n in ast.walk(fn):
                owner.setdefault(id(n), fn.name)  # outermost function first (ast.walk is BFS)
    bad, notes = [], []
    for n in ast.walk(tree):
        if not isinstance(n, ast.Call) or not n.args:
            continue
        f = n.func
        name = f.attr if isinstance(f, ast.Attribute) else getattr(f, "id", "")
        base = ast.unparse(f.value) if isinstance(f, ast.Attribute) else ""
        a0 = ast.unparse(n.args[0])
        cmd = a0 + " " + " ".join(assigns.get(a0, [])) if isinstance(n.args[0], ast.Name) else a0
        kw = {k.arg: k.value for k in n.keywords}
        where = f"{rel}:{n.lineno}"
        fn = owner.get(id(n), "<module>")
        if name in ("run_limited", "run_limited_rusage"):
            if not is_capped(n) and rel != "test_proclimit.py":
                bad.append(f"{where} ({fn}): {name} without a memory cap")
        elif name == "run_lean":
            cap = kw.get("rss_mb")
            if isinstance(cap, ast.Constant) and cap.value is None:
                bad.append(f"{where} ({fn}): run_lean with rss_mb=None")
        elif name in SUBPROCESS and base == "subprocess" and lean_ish(cmd):
            if "proclimit.py" in cmd and "--rss-mb" in cmd:
                continue  # proclimit's CLI with a cap
            if "lake_build_scope(" in cmd:
                continue  # proclimit.run_lake_build's own call
            why = EXEMPT.get((rel.rsplit(".", 1)[0], fn))
            if why:
                notes.append(f"exempt: {where} ({fn}): {why}")
            else:
                bad.append(f"{where} ({fn}): subprocess.{name} runs Lean uncapped: {a0[:70]}")
    return bad, notes


SH_LAKE = re.compile(r"\blake (env|build|exe)\b")


def shell_problems(rel, text):
    """Problems of one shell script: logical lines (backslash continuations joined) that run lake."""
    bad, logical, start = [], "", 0
    for i, ln in enumerate(text.splitlines(), 1):
        if not logical:
            start = i
        s = ln.rstrip()
        if s.endswith("\\"):
            logical += s[:-1] + " "
            continue
        logical += s
        code = "" if logical.lstrip().startswith("#") else logical
        if SH_LAKE.search(code) and not (("proclimit.py" in code and "--rss-mb" in code)
                                        or ("systemd-run" in code and "MemoryMax=" in code)
                                        or CAPPED_SH.search(code)):
            if rel.rsplit(".", 1)[0] not in SHELL_EXEMPT:
                bad.append(f"{rel}:{start}: runs lake without a memory cap: {code.strip()[:80]}")
        logical = ""
    return bad


# scripts/capped.sh with a numeric cap (MB), as a command word (also through a variable, "$X/capped.sh")
CAPPED_SH = re.compile(r'capped\.sh"?\s+"?(\d+|\$\w+|\$\{\w+\})"?\s+--\s')


def fullsuite_scope_problems(text):
    joined = re.sub(r"\\\n\s*", " ", text)  # backslash continuations joined
    m = re.search(r"step build 1 (\S*capped\.sh[^\n]*)", joined)
    if not m:
        return ["fullsuite.sh: no `step build 1 scripts/capped.sh ...` line"]
    words = m.group(1).split()
    want = proclimit.LAKE_BUILD_SCOPE + ["lake", "build"]
    ok = (os.path.basename(words[0]) == os.path.basename(want[0]) and words[1:] == want[1:])
    return [] if ok else [f"fullsuite.sh: build command {words} != {want}"]


def kill_under_run_lean(f, target):
    """Run `proclimit.run_lean(["lake", "env", "lean", f])` in a thread, SIGKILL its `target` process ("lean" or
    "lake") once it is running, and return what run_lean did: "LeanCapError", or "returned exit N"."""
    res = {}

    def run():
        try:
            r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=120)
            res["got"] = f"returned exit {r.returncode}"
        except proclimit.LeanCapError:
            res["got"] = "LeanCapError"
        except BaseException as e:  # noqa: BLE001
            res["got"] = type(e).__name__

    th = threading.Thread(target=run)
    th.start()
    pid = None
    for _ in range(300):
        time.sleep(0.1)
        pid = find_desc(os.getpid(), lambda c: (os.path.basename(c[0]) == "lean" and str(f) in c) if target == "lean"
                        else os.path.basename(c[0]) == "lake")
        if pid:
            break
    if pid is None:
        th.join()
        return f"{target} process not found ({res.get('got')})"
    time.sleep(1.0)
    os.kill(pid, signal.SIGKILL)  # this test's own child (rule 11: by PID, our own process)
    th.join()
    return res.get("got")


def pool_kill(d, slow):
    """Run a driver that maps run_lean over two files in a ThreadPoolExecutor; SIGKILL the `lean` of the slow one;
    return "exit N" (the driver's exit status), "hang" past the deadline, or "lean process not found"."""
    quick = d / "Quick.lean"
    quick.write_text("#eval IO.sleep 5000\n")
    drv = d / "pool_driver.py"
    drv.write_text(
        "import sys\n"
        f"sys.path.insert(0, {str(ROOT / 'scripts')!r})\n"
        "import proclimit\n"
        "from concurrent.futures import ThreadPoolExecutor\n"
        "fs = sys.argv[1:]\n"
        "with ThreadPoolExecutor(2) as ex:\n"
        f"    rs = list(ex.map(lambda f: proclimit.run_lean(['lake', 'env', 'lean', f], cwd={str(ROOT)!r}, "
        "timeout=120).returncode, fs))\n"
        "print('all returned', rs)\n")
    p = subprocess.Popen([sys.executable, str(drv), str(slow), str(quick)], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True)
    pid = None
    for _ in range(300):
        time.sleep(0.1)
        pid = find_desc(p.pid, lambda c: os.path.basename(c[0]) == "lean" and str(slow) in c)
        if pid:
            break
    if pid is None:
        p.kill()
        p.wait()
        return "lean process not found"
    time.sleep(1.0)
    os.kill(pid, signal.SIGKILL)  # this test's own grandchild (rule 11: by PID, our own process)
    try:
        p.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        p.kill()
        p.communicate()
        return "hang"
    return f"exit {p.returncode}"


def find_desc(root, pred):
    """A descendant of `root` whose command line satisfies `pred`, or None."""
    kids = {}
    for p in os.listdir("/proc"):
        if p.isdigit():
            try:
                ppid = int(open(f"/proc/{p}/stat").read().rsplit(")", 1)[1].split()[1])
                kids.setdefault(ppid, []).append(int(p))
            except (OSError, IndexError, ValueError):
                pass
    todo = list(kids.get(root, []))
    while todo:
        p = todo.pop()
        try:
            cmd = open(f"/proc/{p}/cmdline").read().split("\0")
            if cmd and cmd[0] and pred(cmd):
                return p
        except OSError:
            pass
        todo += kids.get(p, [])
    return None


WORKER_KINDS = ("threading.Thread", "multiprocessing", "ProcessPoolExecutor")


def worker_problems(name, src):
    """A script that calls run_lean must not run it in a plain thread or another process (the lead, 2026-12-21):
    LeanCapError is a SystemExit, which a threading.Thread drops silently and a multiprocessing worker can turn
    into a hang. ThreadPoolExecutor passes it on through .result() (every such script consumes its results)."""
    if name == "test_lean_caps.py" or "run_lean(" not in src:
        return []
    return [f"{name}: calls run_lean and uses {k}" for k in WORKER_KINDS if k in src]


def main():
    bad = 0

    def chk(label, got, want):
        nonlocal bad
        ok = got == want
        print(("ok   " if ok else "FAIL ") + f"{label}: {got!r} (want {want!r})")
        bad += not ok

    # 1 static, the kernel compiles
    # 1b static (the lead, 2026-12-21): no script runs run_lean in a plain thread or another process
    allp = [pr for f in sorted((ROOT / "scripts").glob("*.py")) for pr in worker_problems(f.name, f.read_text())]
    chk("static: no script calls run_lean from a plain thread or a process pool", allp, [])
    chk("static control: run_lean in a threading.Thread is flagged",
        worker_problems("x.py", "import threading\nthreading.Thread(target=lambda: proclimit.run_lean(c))\n"),
        ["x.py: calls run_lean and uses threading.Thread"])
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

    # 3 static, the whole tree
    problems, notes = [], []
    for p in sorted((ROOT / "scripts").rglob("*.py")):
        b, n = tree_problems(str(p.relative_to(ROOT / "scripts")), p.read_text(encoding="utf-8"))
        problems += b
        notes += n
    for n in notes:
        print("note: " + n)
    chk("static: every Python call that can start Lean is capped", problems, [])
    used = {(n.split(": ", 2)[1].split(":")[0].rsplit(".", 1)[0], n.split("(")[1].split(")")[0])
            for n in notes}
    chk("static: every EXEMPT entry is still used", sorted(set(EXEMPT) - used), [])
    sh = []
    for p in sorted((ROOT / "scripts").rglob("*.sh")):
        sh += shell_problems(str(p.relative_to(ROOT / "scripts")), p.read_text(encoding="utf-8"))
    chk("static: every shell line that runs lake is capped", sh, [])
    for rel in SHELL_EXEMPT:
        text = (ROOT / "scripts" / (rel + ".sh")).read_text(encoding="utf-8")
        print(f"note: shell exempt: {rel}: {SHELL_EXEMPT[rel]}")
        chk(f"static: SHELL_EXEMPT {rel} still runs lake", bool(SH_LAKE.search(text)), True)
    chk("static: fullsuite.sh's build scope is proclimit.LAKE_BUILD_SCOPE",
        fullsuite_scope_problems((ROOT / "scripts" / "fullsuite.sh").read_text(encoding="utf-8")), [])
    controls = {
        "a bare subprocess.run of lake env lean":
            ("import subprocess\ndef f(x):\n    subprocess.run(['lake', 'env', 'lean', x])\n", 1),
        "a variable command naming lake":
            ("import subprocess\ndef f(x):\n    cmd = ['nice', 'lake', 'build']\n"
             "    subprocess.run(cmd, cwd=x)\n", 1),
        "run_lean with rss_mb=None":
            ("import proclimit\ndef f(x):\n    proclimit.run_lean(['lake', 'env', 'lean', x], rss_mb=None)\n", 1),
        "an uncapped run_limited on a compiled runner":
            ("import proclimit\ndef f(x):\n    proclimit.run_limited([str(EXE), x], 60)\n", 1),
        "a bare subprocess.Popen of a .lake/build/bin runner":
            ("import subprocess\ndef f():\n    subprocess.Popen(['.lake/build/bin/corpus'])\n", 1),
        "honest: run_lean, capped run_limited, run_lake_build, proclimit's CLI with a cap":
            ("import proclimit, subprocess\ndef f(x):\n    proclimit.run_lean(['lake', 'env', 'lean', x])\n"
             "    proclimit.run_limited([str(EXE), x], 60, 4096)\n"
             "    proclimit.run_lake_build(['routecheck'])\n"
             "    subprocess.run(['python3', 'proclimit.py', '--rss-mb', '9', '--', 'lake', 'env', 'lean', x])\n"
             "    subprocess.run(['git', 'status'])\n", 0),
    }
    for label, (src, want) in controls.items():
        chk(f"static control: {label}: problems", len(tree_problems("zz_control.py", src)[0]), want)
    shell_controls = {
        "a bare lake build line": ("set -e\nlake build\n", 1),
        "a bare lake env lean in $(...)": ('out="$(lake env lean T.lean 2>&1)"\n', 1),
        "capped.sh without a cap": ("scripts/capped.sh -- lake build\n", 1),
        "honest: capped.sh with a cap, direct and through a variable":
            ('scripts/capped.sh 16384 -- lake build\n"$ROOT_SH/capped.sh" "$mem" -- lake env lean "$f"\n', 0),
        "honest: proclimit's CLI over a continuation, systemd-run, a comment":
            ("python3 scripts/proclimit.py --rss-mb 16384 -- \\\n  lake env lean T.lean\n"
             "systemd-run --user --scope -p MemoryMax=16384M lake build\n# lake build in a comment\n", 0),
    }
    for label, (text, want) in shell_controls.items():
        chk(f"shell control: {label}: problems", len(shell_problems("zz_control.sh", text)), want)
    chk("control: fullsuite.sh with a bare `step build 1 lake build` is flagged",
        len(fullsuite_scope_problems("    step build 1 lake build\n")), 1)

    # 2, 4 functional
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
        r = proclimit.run_lean(["lake", "env", "lean", str(good)], cwd=ROOT)
        chk("run_lean: a good file: exit 0 and its output", (r.returncode, "Nat : Type" in r.stdout), (0, True))
        r = proclimit.run_lean(["lake", "env", "lean", str(err)], cwd=ROOT)
        chk("run_lean: an error is a result (exit 1)", r.returncode, 1)
        for label, kw, exc in (("a 64 MB cap raises LeanCapError", {"rss_mb": 64}, proclimit.LeanCapError),
                               ("a 0.01 s timeout raises TimeoutExpired", {"timeout": 0.01},
                                subprocess.TimeoutExpired)):
            try:
                proclimit.run_lean(["lake", "env", "lean", str(good)], cwd=ROOT, **kw)
                got = "returned"
            except exc:
                got = exc.__name__
            except Exception as e:  # noqa: BLE001
                got = type(e).__name__
            chk(f"run_lean: {label}", got, exc.__name__)

        # 4b (the lead, 2026-12-21): a Lean run killed from outside (a cgroup's OOM killer) is never a compile
        # result. The real command (`lake env lean F`); the `lean` process itself is killed (lake reports 137),
        # and, separately, `lake` (-9). Each must raise LeanCapError, not return a failed compile that a negative
        # control would read as "rejected". An honest error still returns exit 1 (above).
        slow = d / "Slow.lean"
        slow.write_text("#eval IO.sleep 60000\n")
        for target in ("lean", "lake"):
            chk(f"run_lean: the {target} process killed by SIGKILL raises LeanCapError",
                kill_under_run_lean(slow, target), "LeanCapError")
        # an uncaught LeanCapError exits LEAN_CAP_EXIT (3), never 1 ("rejected" to a driver of negative controls)
        r = subprocess.run([sys.executable, "-c", "import sys; sys.path.insert(0, 'scripts'); import proclimit; "
                            "raise proclimit.LeanCapError('test')"], cwd=ROOT, capture_output=True, text=True)
        chk("an uncaught LeanCapError exits 3, with its message", (r.returncode, "LeanCapError: test" in r.stderr),
            (proclimit.LEAN_CAP_EXIT, True))
        # a kill inside a ThreadPoolExecutor worker (the lead, 2026-12-21): the script exits 3 (LEAN_CAP_EXIT),
        # neither passing (all results returned) nor hanging; the deadline (180 s) catches a hang
        chk("a run_lean worker killed inside a ThreadPoolExecutor: the script exits 3",
            pool_kill(d, slow), "exit 3")
        chk("killed_by_signal: 137 and -9 are SIGKILL; 0, 1, 2, 124 and 255 are not",
            [proclimit.killed_by_signal(x) for x in (137, -9, 0, 1, 2, 124, 255)], [9, 9, None, None, None, None, None])

        # 5 functional: run_lake_build on a toy project
        proj = d / "proj"
        proj.mkdir()
        shutil.copy(ROOT / "lean-toolchain", proj / "lean-toolchain")
        (proj / "lakefile.toml").write_text('name = "capt"\n\n[[lean_lib]]\nname = "CapT"\n')
        # about 1 GB of heap at compile time (a cgroup counts anonymous memory, not mapped oleans)
        (proj / "CapT.lean").write_text("#eval (List.replicate 20000000 (0 : Nat)).length\n")
        r = proclimit.run_lake_build(["CapT"], cwd=proj, timeout=600)
        built = (proj / ".lake" / "build" / "lib" / "lean" / "CapT.olean").exists()
        chk("run_lake_build: the toy project builds under the default cap (exit 0, CapT.olean written)",
            (r.returncode, built), (0, True))
        shutil.rmtree(proj / ".lake", ignore_errors=True)
        r = proclimit.run_lake_build(["CapT"], cwd=proj, timeout=600, mem_mb=256)
        chk("run_lake_build: at a 256 MB cap the build fails", r.returncode != 0, True)
    finally:
        shutil.rmtree(d, ignore_errors=True)
    print(f"test_lean_caps: {bad} failures")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

"""Self-test of scripts/check_memory_headroom.py, with negative controls (CLAUDE.md rule 9).

Usage: python3 scripts/test_check_memory_headroom.py   (no Lean)
"""

import io
import sys
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import check_memory_headroom as cmh  # noqa: E402

FAILS = []
HDR = "file\tphase\tstatus\trc\tsecs\tpeak_rss_mb\tcpu_secs\n"


def check(name, got, want):
    ok = got == want
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {got!r} (want {want!r})")
    if not ok:
        FAILS.append(name)


def run(args):
    o, e = io.StringIO(), io.StringIO()
    with redirect_stdout(o), redirect_stderr(e):
        rc = cmh.main(args)
    return rc, o.getvalue() + e.getvalue()


def main():
    with tempfile.TemporaryDirectory() as t:
        t = Path(t)
        src = t / "src"
        (src / "scripts").mkdir(parents=True)
        (src / "Test").mkdir()
        (src / "scripts/run_tests.py").write_text("RSS_MB = {'Test/Big.lean': 8192}\n")
        for n, imp in [("A", "Risch"), ("B", "Risch.Foo"), ("C", "Risch"), ("D", "Risch"), ("Big", "Risch")]:
            (src / f"Test/{n}.lean").write_text(f"import {imp}\n")
        runs = t / "runs"

        def rundir(name, files):
            o = runs / name / "out"
            o.mkdir(parents=True)
            for fn, rows in files.items():
                (o / fn).write_text(HDR + "".join(rows))
        row = lambda f, mb, st="ok": f"{f}\tparallel\t{st}\t0\t1.0\t{mb}\t1.0\n"
        rundir("aaaa-20261101T000000Z", {"run_tests.tsv": [row("Test/A.lean", 6000)]})      # 6th newest: not read
        rundir("bbbb-20261102T000000Z", {"run_tests.tsv": [row("Test/A.lean", 5000), row("Test/C.lean", 5400)]})
        rundir("cccc-20261103T000000Z", {"run_tests.parallel.tsv": [row("Test/A.lean", 5900, "memory")]})
        rundir("dddd-20261104T000000Z", {"run_tests.tsv": [row("Test/B.lean", 5900), row("Test/Big.lean", 7000), row("Test/D.lean", 5950)],
                                         "kernel_examples.tsv": []})
        rundir("eeee-20261105T000000Z", {"run_tests.tsv": [row("Test/C.lean", 5520), row("Test/D.lean", 5000)]})       # exactly 0.898
        rundir("ffff-20261106T000000Z", {"run_tests.tsv": [row("Test/Big.lean", 7500)]})
        (runs / "gggg-20261107T000000Z" / "out").mkdir(parents=True)                          # no logs: skipped
        base = ["--src", str(src), "--runs", str(runs)]
        rc, out = run(base)
        check("exit 1 when some file is at or above 90%", rc, 1)
        check("the largest peak across runs, a memory kill included (A: 5900 of 6144)",
              "`Test/A.lean`: peak 5900 MB of 6144 MB (default), 96.0%" in out, True)
        check("only the newest 5 runs with logs (A's 6000 in the 6th is not read)", "6000" in out, False)
        check("a per-file RSS_MB cap is the cap (Big: 7500 of 8192 = 91.6%)",
              "`Test/Big.lean`: peak 7500 MB of 8192 MB (RSS_MB), 91.6%" in out, True)
        check("the largest, not the newest: D peaked 5950 in an older run, 5000 in the newest",
              "`Test/D.lean`: peak 5950 MB" in out, True)
        check("under 90% not listed (C: 5520 of 6144 = 89.8%)", "`Test/C.lean`: peak" in out, False)
        near = out.split("within 5%")[1]
        check("near-default count: only files importing Risch exactly (A, not B)",
              ("`Test/A.lean`" in near, "`Test/B.lean`" in near, "`Test/C.lean`" in near), (True, False, False))
        check("a file with its own RSS_MB cap is not counted near the default", "`Test/Big.lean`" in near, False)
        (src / "scripts/run_tests.py").write_text("RSS_MB = {'Test/Big.lean': 8192}\nDEFAULT_RSS_MB = 7168\n")
        rc, out = run(base)
        check("the default cap is run_tests.py's DEFAULT_RSS_MB when it has one (A: 5900 of 7168)",
              ("`Test/A.lean`: peak" in out, "within 5% of the 7168 MB default" in out), (False, True))
        (src / "scripts/run_tests.py").write_text("RSS_MB = {'Test/Big.lean': 8192}\n")
        rc, out = run(base + ["--min-frac", "0.97"])
        check("--min-frac 0.97: nothing at or above: exit 0", rc, 0)
        rc, out = run(base + ["--last", "1"])
        check("--last 1 reads only the newest run with logs", "runs read (1): ffff" in out, True)
        # malformed input
        bad = t / "bad"
        (bad / "hhhh-20261108T000000Z" / "out").mkdir(parents=True)
        (bad / "hhhh-20261108T000000Z" / "out" / "run_tests.tsv").write_text("file\tsecs\nTest/A.lean\t1\n")
        check("a log without peak_rss_mb: exit 2", run(["--src", str(src), "--runs", str(bad)])[0], 2)
        (bad / "hhhh-20261108T000000Z" / "out" / "run_tests.tsv").write_text(HDR + "Test/A.lean\tp\tok\t0\t1\tNaNx\t1\n")
        check("a non-numeric peak: exit 2", run(["--src", str(src), "--runs", str(bad)])[0], 2)
        (bad / "hhhh-20261108T000000Z" / "out" / "run_tests.tsv").write_text(HDR + "Test/A.lean\tp\tok\n")
        check("a short row: exit 2", run(["--src", str(src), "--runs", str(bad)])[0], 2)
        check("no run directories: exit 2", run(["--src", str(src), "--runs", str(t / "none")])[0], 2)
    print(f"test_check_memory_headroom: {'all cases ok' if not FAILS else f'{len(FAILS)} failures'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())

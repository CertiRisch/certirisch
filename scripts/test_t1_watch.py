"""Self-test of the gate record's headroom table (scripts/ci_local/headroom.py) and T1's reader
(scripts/t1_watch.py), with negative controls (CLAUDE.md rule 9; ADR 0057 amendment D, D-7).

Usage: python3 scripts/test_t1_watch.py   (from the repository root; no Lean)
"""

import io
import sys
import tempfile
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts/ci_local"))
import headroom  # noqa: E402
import t1_watch  # noqa: E402

FAILS = []


def check(name, got, want):
    ok = got == want
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {got!r} (want {want!r})")
    if not ok:
        FAILS.append(name)


def capture(fn, *a):
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = fn(*a)
    return rc, buf.getvalue()


HDR = "file\tphase\tstatus\trc\tsecs\tpeak_rss_mb\tcpu_secs\n"


def fake_src(d):
    (d / "scripts").mkdir(parents=True)
    (d / "scripts/run_tests.py").write_text(
        "TIMED = {'Test/T.lean': 100}\nBUDGET = {'Test/B.lean': 600, 'Test/N.lean': None}\nDEFAULT_SECS = 300\n")


def section(out, src, decision="run"):
    return capture(headroom.main, [str(out), str(src), decision])[1]


def record(runs):
    """A record file with the given runs: (started, status, busy, headroom section text)."""
    s = "# Local CI runs of x\n\nWritten by the local gate.\n"
    for started, status, busy, sec in runs:
        s += f"\n## Run {started}: {status}\n\n- Busy: {busy}\n\n| # | Step |\n|---|---|\n" + sec
    return s


def main():
    with tempfile.TemporaryDirectory() as t:
        t = Path(t)
        src = t / "src"
        fake_src(src)
        out = t / "out"
        out.mkdir()
        (out / "run_tests.tsv").write_text(
            HDR + "Test/A.lean\tparallel\tok\t0\t210.3\t1\t1\n"   # 0.701 of 300: watched
            + "Test/E.lean\tparallel\tok\t0\t210.0\t1\t1\n"      # exactly 0.700: not watched
            + "Test/C.lean\tparallel\tok\t0\t150.0\t1\t1\n"      # 0.500: not even recorded
            + "Test/D.lean\tparallel\tok\t0\t160.0\t1\t1\n"      # 0.533: recorded, not watched
            + "Test/B.lean\tbudget\tok\t0\t500.0\t1\t1\n"        # 0.833 of the budget 600
            + "Test/T.lean\ttimed\tTIMEOUT\t-9\t100.0\t1\t1\n"   # not passed: always
            + "Test/N.lean\tbudget\tok\t0\t9999.0\t1\t1\n")      # no limit: no ratio
        (out / "kernel_examples.tsv").write_text(HDR + "Test/Kernel/K.lean\ttimed\tok\t0\t280.0\t1\t1\n")
        sec = section(out, src)
        check("headroom: marker ok", "<!-- headroom: ok -->" in sec, True)
        check("headroom: rows recorded (over 50%, or not passed)",
              sorted(l.split("`")[1] for l in sec.splitlines() if l.startswith("| `")),
              ["Test/A.lean", "Test/B.lean", "Test/D.lean", "Test/E.lean", "Test/Kernel/K.lean", "Test/T.lean"])
        check("headroom: the budget limit is the commit's own", "| `Test/B.lean` | ok | 500.0 | 600 | 0.833 |" in sec, True)
        check("headroom: lanes skipped", "<!-- headroom: skipped -->" in section(out, src, "skip"), True)
        (t / "out2").mkdir()
        (t / "out2/run_tests.tsv").write_text(HDR)
        check("headroom: kernel_examples.tsv missing is said", "<!-- headroom: missing -->" in section(t / "out2", src), True)

        recs = t / "recs"
        recs.mkdir()
        (recs / "a.md").write_text(record([("2026-11-24T10:00:00Z", "passed", "no", sec)]))
        rc, o = capture(t1_watch.main, [str(recs)])
        check("t1_watch: exit 0", rc, 0)
        check("t1_watch: watched files", sorted(l.split()[1] for l in o.splitlines() if l.startswith("watch ")),
              ["Test/A.lean", "Test/B.lean", "Test/Kernel/K.lean", "Test/T.lean"])
        check("t1_watch: exactly 70% is not watched", "watch Test/E.lean" in o, False)
        # a newer FAILED run is passed over; a newer passed run without a table is an error
        (recs / "b.md").write_text(record([("2026-11-24T11:00:00Z", "FAILED", "no", "")]))
        check("t1_watch: a newer FAILED run is passed over", capture(t1_watch.main, [str(recs)])[0], 0)
        (recs / "c.md").write_text(record([("2026-11-24T12:00:00Z", "passed", "no", "")]))
        check("t1_watch: newest passed run without a table: error", capture(t1_watch.main, [str(recs)])[0], 2)
        (recs / "c.md").write_text(record([("2026-11-24T12:00:00Z", "passed", "no", section(t / "out2", src))]))
        check("t1_watch: newest passed run with times missing: error", capture(t1_watch.main, [str(recs)])[0], 2)
        (recs / "c.md").write_text(record([("2026-11-24T12:00:00Z", "passed", "no", section(out, src, "skip"))]))
        rc, o = capture(t1_watch.main, [str(recs)])
        check("t1_watch: a skipped run is passed over for the older one", (rc, "a.md" in o), (0, True))
        (recs / "c.md").write_text(record([("2026-11-24T12:00:00Z", "passed", "yes", sec)]))
        rc, o = capture(t1_watch.main, [str(recs)])
        check("t1_watch: a busy run is read and named", (rc, "Busy: yes" in o), (0, True))
        rc, o = capture(t1_watch.main, [str(recs), "--frac", "0.5"])
        check("t1_watch: --frac 0.5 watches more", "watch Test/D.lean" in o, True)
        empty = t / "empty"
        empty.mkdir()
        check("t1_watch: no passed run: error", capture(t1_watch.main, [str(empty)])[0], 2)
    print(f"test_t1_watch: {'all cases ok' if not FAILS else f'{len(FAILS)} failures'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())

"""Self-test of scripts/check_budget_headroom.py, with negative controls (CLAUDE.md rule 9).

Usage: python3 scripts/test_check_budget_headroom.py   (no Lean)
"""

import io
import sys
import tempfile
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import check_budget_headroom as cbh  # noqa: E402

FAILS = []


def check(name, got, want):
    ok = got == want
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {got!r} (want {want!r})")
    if not ok:
        FAILS.append(name)


def run(args):
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = cbh.main(args)
    return rc, buf.getvalue()


NEW = "file\tmain_secs\tmain_peak_kb\tmain_rc\tbranch_secs\tbranch_peak_kb\tbranch_rc\n"
OLD = "file\tsecs\tpeak_kb\trc\n"


def main():
    with tempfile.TemporaryDirectory() as t:
        t = Path(t)
        src = t / "src"
        (src / "scripts").mkdir(parents=True)
        (src / "scripts/run_tests.py").write_text(
            "TIMED = {'Test/Tm.lean': 300}\n"
            "BUDGET = {'Test/A.lean': 340, 'Test/E.lean': 350, 'Test/M.lean': 400, 'Test/Gone.lean': 600}\n"
            "DEFAULT_SECS = 300\n")
        s = ["--src", str(src)]
        # A: 340/100 = 3.4 (listed); E: 350/100 = 3.5 exactly (not listed); D: default 300/60 = 5;
        # Tm: TIMED 300/100 = 3.0 (flagged, not sized); M: 400 over max(80 old, 120 new) = 3.33
        (t / "new.tsv").write_text(NEW + "Test/A.lean\t100.0\t1\t0\t200.0\t1\t0\n"
                                   + "Test/E.lean\t100.0\t1\t0\t1.0\t1\t0\n"
                                   + "Test/M.lean\t120.0\t1\t0\t1.0\t1\t0\n"
                                   + "Test/Tm.lean\t100.0\t1\t0\t1.0\t1\t0\ndone\n")
        (t / "old.tsv").write_text(OLD + "Test/D.lean\t60.0\t1\t0\nTest/M.lean\t80.0\t1\t0\n"
                                   + "Test/Fail.lean\t900.0\t1\t1\n")
        rc, o = run(s + [str(t / "new.tsv"), str(t / "old.tsv")])
        check("exit 1 when something is under", rc, 1)
        check("3.4x listed with a 4x proposal (rounded up to 30 s)", "`Test/A.lean`: 340 s (BUDGET), 3.40x solo 100.0 s: proposed BUDGET 420 s" in o, True)
        check("exactly 3.5x not listed", "- `Test/E.lean`" in o, False)
        check("the branch side is not read (A's 200 s branch time)", "| `Test/A.lean` | 100.0 |" in o, True)
        check("old format read (D, default limit)", "| `Test/D.lean` | 60.0 | 300 (default) | 5.00 |" in o, True)
        check("max across files (M: 120 s, not 80 s)", "`Test/M.lean`: 400 s (BUDGET), 3.33x solo 120.0 s: proposed BUDGET 480 s" in o, True)
        rc2, o2 = run(s + [str(t / "old.tsv"), str(t / "new.tsv")])
        check("max across files, whatever the order (M: 120 s after 80 s)", "3.33x solo 120.0 s" in o2, True)
        check("a TIMED file flagged, not sized", "`Test/Tm.lean`: 300 s TIMED, 3.00x solo 100.0 s: timed phase" in o and "Tm.lean`: 300 s TIMED, 3.00x solo 100.0 s: proposed" not in o, True)
        check("rc != 0 rows ignored", "Fail.lean" in o, False)
        check("a limit without solo data is unknown", "- `Test/Gone.lean`" in o.split("unknown")[1], True)
        check("--min-ratio 3 lists fewer", run(s + ["--min-ratio", "3", str(t / "new.tsv")])[0], 0)
        (t / "ok.tsv").write_text(OLD + "Test/D.lean\t60.0\t1\t0\n")
        check("exit 0 when nothing is under", run(s + [str(t / "ok.tsv")])[0], 0)
        for name, text in [("a short row", OLD + "Test/D.lean\t60.0\t1\n"),
                           ("a non-numeric time", OLD + "Test/D.lean\tNA\t1\t0\n"),
                           ("a zero time", OLD + "Test/D.lean\t0\t1\t0\n"),
                           ("not a .lean file", OLD + "foo\t1.0\t1\t0\n"),
                           ("an unknown header", "f\ts\n" + "Test/D.lean\t60.0\n"),
                           ("an empty file", "")]:
            (t / "bad.tsv").write_text(text)
            check(f"malformed input rejected (exit 2): {name}", run(s + [str(t / "bad.tsv")])[0], 2)
    print(f"test_check_budget_headroom: {'all cases ok' if not FAILS else f'{len(FAILS)} failures'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())

"""ADR 0010, stage S5: run G0-Q through the substitution on the excluded exp/log corpus.

Usage:
    ~/venvs/risch/bin/python -I scripts/run_g0qsubcorpus.py [--rubi DIR] [--write-test]

1. The substitution front end (scripts/g0q_sub_frontend.py, untrusted) runs on every entry of
   corpus/explog_excluded.json. An entry it translates (rule 1, rule 2′, the parametrization, rule
   3 extended with θ₀) gets a `SubInput` and a certificate, as Lean text; the rest are recorded
   with the front end's reason (`noCertificate`).
2. The translated entries run through `rischSubWith` (the producer is the front end's
   certificate) in one Lean file, `lake env lean`; each answer's tag is read back, with
   `checkSrcS`'s value.
3. T4 (ADR 0010, rule 14): each answer is compared with the entry's signed-off expected answer
   (`EXPECTED`, ADR 0010 "Corpus impact": all 25 `integral`, from `rubi_expected`). With
   `--rubi DIR` the expectations are recomputed from Rubi's antiderivatives (scripts/
   make_expcorpus.py's rule) and must equal the table. **Any difference, any `unknown`, any
   refusal of an expected entry, and any translated entry outside the table stops the run** (exit
   1) before anything is written.
4. Results: corpus/g0qsub_results.json and corpus/G0QSUB_RESULTS.md. With `--write-test`, also
   Test/G0SubCorpus.lean: one `#guard` per entry on its expected answer, and the Lean-level
   negative controls of S4 (a corrupted certificate is `certificateRejected`; the stored step 0
   with a constant, log(2·X(t)), is `sourceMismatch`; review R1 (b)'s wrong translation passes
   `checkSrcS` and answers `notElementary`, the documented limit rule 3 refuses; a step
   exp(x + 1) next to θ₀ = eˣ answers `invalidTower`).
"""

import argparse
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import g0q_frontend as G  # noqa: E402
import g0q_sub_frontend as S  # noqa: E402
import sympy as sp  # noqa: E402

CORPUS = ROOT / "corpus" / "explog_excluded.json"
RESULTS_JSON = ROOT / "corpus" / "g0qsub_results.json"
RESULTS_MD = ROOT / "corpus" / "G0QSUB_RESULTS.md"
TEST_FILE = ROOT / "Test" / "G0SubCorpus.lean"

# ADR 0010, "Corpus impact" (signed off 2026-11-09): the per-entry expected answers (T4).
EXPECTED = {i: "integral" for i in
            [f"R-exp-{n}" for n in (1047, 1053, 1054, 1065, 1080, 1083, 1084, 1093, 1140, 1141,
                                    1185, 1191, 1192, 1193, 1223)] +
            [f"R-log-{n}" for n in (270, 272, 275, 276, 277, 285, 287, 288, 289, 442)]}

R1B = "sqrt(1 + exp(x))*exp(x) + log(1 + exp(2*x))*2*exp(2*x)/(1 + exp(2*x))"


def lean_name(eid):
    return "E_" + eid.replace("-", "_")


def sort_key(eid):
    a, b, c = eid.split("-")
    return (b, int(c))


def front(entries):
    done, refused = {}, {}
    for e in entries:
        try:
            done[e["id"]] = S.translate_sub(e["f_sympy"])   # parsed unevaluated (G.parse)
        except G.Refuse as r:
            refused[e["id"]] = str(r)
        except Exception as ex:  # noqa: BLE001  (a front-end crash is a refusal, recorded)
            refused[e["id"]] = f"front-end error: {type(ex).__name__}: {ex}"
    return done, refused


def run_lean(done):
    ids = sorted(done, key=sort_key)
    body = [S.LEAN_HEADER]
    for i in ids:
        P = done[i]
        body.append(P.lean_input(lean_name(i)))
        body.append(f'#eval s!"RESULT {i} {{tag (rischSubWith (fun _ => some {P.lean_cert()}) '
                    f'{lean_name(i)})}} {{checkSrcS {lean_name(i)} {P.lean_cert()}}}"\n')
    scratch = Path.home() / "scratch" / "g0qsubcorpus"
    scratch.mkdir(parents=True, exist_ok=True)
    src = scratch / "G0QSubCorpusRun.lean"
    src.write_text("\n".join(body), encoding="utf-8")
    t0 = time.time()
    p = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT, capture_output=True,
                       text=True)
    secs = time.time() - t0
    res = {i: (tag, src_ok) for i, tag, src_ok in
           re.findall(r'"RESULT (\S+) (\S+(?: \d+)?) (true|false)"', p.stdout)}
    if p.returncode != 0 or set(res) != set(ids):
        print(p.stdout[-4000:], p.stderr[-4000:])
        raise SystemExit(f"Lean run failed (exit {p.returncode}; {len(res)}/{len(ids)} results)")
    return res, secs


def rubi_expectations(rubi_dir, ids):
    import make_expcorpus as M
    ents = {e["id"]: e for e in M.rubi_entries(rubi_dir) if e["id"] in ids}
    out = {}
    for i in ids:
        F = sp.sympify(ents[i]["antiderivative"], locals={"x": M.x})
        out[i] = M.rubi_expected(F)[0]
    return out


def write_test(done):
    lines = [S.LEAN_HEADER.replace(
        "import Risch\n",
        "import Risch\n\n/-! ADR 0010, S5: the substitution's corpus entries end to end, generated "
        "by\n`scripts/run_g0qsubcorpus.py --write-test` (do not edit by hand). Each `#guard` is the "
        "entry's\nsigned-off expected answer (T4). The certificate and the stored problem come from "
        "the\nuntrusted front end (`scripts/g0q_sub_frontend.py`); `rischSubWith` checks both. Last, "
        "the\nLean-level negative controls of S4. -/\n\nnamespace Risch.G0.Sub.Corpus\n", 1)]
    for i in sorted(done, key=sort_key):
        P = done[i]
        lines.append(f"-- {i}: {P.f}")
        lines.append(P.lean_input(lean_name(i)))
        lines.append(f'#guard tag (rischSubWith (fun _ => some {P.lean_cert()}) {lean_name(i)}) '
                     f'== "{EXPECTED[i]}"\n')
    lines.append("/-! ## S4's Lean-level negative controls -/")
    P = done["R-exp-1084"]
    nm = lean_name("R-exp-1084")
    lines.append("-- a corrupted certificate (Y negated): `certificateRejected`")
    bad = f"⟨{G.lean_lvl(P.X, 0, [])}, {G.lean_lvl(-P.Y, 0, [])}⟩"
    lines.append(f'#guard tag (rischSubWith (fun _ => some {bad}) {nm}) == '
                 f'"refused:certificateRejected"')
    lines.append("-- the stored step 0 with a constant, log(2·X(t)) (the same derivative): "
                 "`sourceMismatch`")
    T2 = P.lean_tower([("log", 2 * P.X)] + P.stored[1:])
    lines.append(f"def {nm}_c : SubInput := {{ {nm} with T := {T2} }}")
    lines.append(f'#guard tag (rischSubWith (fun _ => some {P.lean_cert()}) {nm}_c) == '
                 f'"refused:sourceMismatch"')
    lines.append("-- honest control for the two above: the unmodified entry is answered")
    lines.append(f'#guard tag (rischSubWith (fun _ => some {P.lean_cert()}) {nm}) == "integral"\n')
    # review R1 (b): the documented limit that rule 3 refuses
    Ph = S.translate_sub(R1B)
    Pb = S.SubProblem(**{**{k: getattr(Ph, k) for k in
                            ("f", "n", "a", "kind", "q", "coord", "X", "Y", "steps", "step_sym",
                             "src_f")},
                         "steps": [Ph.steps[0], (Ph.steps[1][0], _bump(Ph.steps[1][1]))]})
    S.store_sub(Pb)
    try:
        S.crosscheck_sub(Pb)
        raise SystemExit("review R1 (b)'s wrong translation passed rule 3")
    except G.Refuse:
        pass
    lines.append("-- review R1 (b), the documented limit: `e^{2x}` written θ₀³ in step 1's argument "
                 "only.\n-- Lean cannot see it (the stored problem is the wrong source, written in "
                 "t): both checks\n-- pass and the answer flips to `notElementary`. Rule 3 refuses "
                 "it (scripts/test_g0q_sub_frontend.py).")
    lines.append("-- " + str(Ph.f))
    lines.append(Ph.lean_input("R1b"))
    lines.append(f'#guard tag (rischSubWith (fun _ => some {Ph.lean_cert()}) R1b) == "integral"')
    lines.append("-- (its stored log step's side condition, `decide +kernel` on t⁶ − 3t⁴ + 3t², needs more\n"
                 "-- than the default heartbeats)")
    lines.append("set_option maxHeartbeats 4000000 in")
    lines.append(Pb.lean_input("R1b_bad"))
    lines.append(f'#guard checkSrcS R1b_bad {Pb.lean_cert()}')
    lines.append(f'#guard tag (rischSubWith (fun _ => some {Pb.lean_cert()}) R1b_bad) == '
                 f'"notElementary"\n')
    Pc = S.translate_sub("exp(x + 1)*sqrt(1 + exp(x))")
    lines.append("-- a step exp(x + 1) next to θ₀ = eˣ (review probe (c)): both checks pass, and v1 "
                 "answers\n-- `invalidTower` (exp(x + 1) = e·θ₀: a relation between steps)")
    lines.append(Pc.lean_input("Pexp1"))
    lines.append(f'#guard checkSrcS Pexp1 {Pc.lean_cert()}')
    lines.append(f'#guard tag (rischSubWith (fun _ => some {Pc.lean_cert()}) Pexp1) == '
                 f'"invalidTower"')
    lines.append("\nend Risch.G0.Sub.Corpus\n")
    TEST_FILE.write_text("\n".join(lines), encoding="utf-8")


def _bump(e):
    """θ₀² ↦ θ₀³ (review R1 (b)'s simulated rule-2′ slip)."""
    if e == ("pow", ("gen", 0), 2):
        return ("pow", ("gen", 0), 3)
    if e[0] in ("add", "mul"):
        return (e[0], _bump(e[1]), _bump(e[2]))
    if e[0] in ("neg", "inv"):
        return (e[0], _bump(e[1]))
    if e[0] == "pow":
        return ("pow", _bump(e[1]), e[2])
    return e


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rubi", help="Rubi test-suite directory: recompute the expectations")
    ap.add_argument("--write-test", action="store_true")
    args = ap.parse_args()
    entries = json.loads(CORPUS.read_text(encoding="utf-8"))
    done, refused = front(entries)
    print(f"front end: {len(done)} translated, {len(refused)} refused, of {len(entries)}")
    stop = []
    for i in sorted(EXPECTED, key=sort_key):
        if i in refused:
            stop.append(f"{i}: expected {EXPECTED[i]}, front end refused: {refused[i]}")
    for i in sorted(set(done) - set(EXPECTED), key=sort_key):
        stop.append(f"{i}: translated, but not in the signed-off table (T4)")
    for i, r in sorted(refused.items()):
        if r.startswith("front-end error"):
            stop.append(f"{i}: {r} (a crash; review R5)")
    if args.rubi:
        rub = rubi_expectations(args.rubi, set(EXPECTED))
        for i in sorted(EXPECTED, key=sort_key):
            if rub[i] != EXPECTED[i]:
                stop.append(f"{i}: rubi_expected now {rub[i]}, table says {EXPECTED[i]}")
    res, secs = run_lean({i: P for i, P in done.items() if i in EXPECTED})
    print(f"Lean: {len(res)} entries in {secs:.0f} s")
    for i in sorted(res, key=sort_key):
        tag, src_ok = res[i]
        mark = "ok " if tag == EXPECTED[i] and src_ok == "true" else "DIFF"
        print(f"  {mark} {i}: {tag} (expected {EXPECTED[i]}), checkSrcS {src_ok}")
        if tag != EXPECTED[i]:
            stop.append(f"{i}: answered {tag}, expected {EXPECTED[i]}")
    if stop:
        print("\nSTOP (T4, rule 14): nothing written.")
        for s in stop:
            print("  " + s)
        return 1
    rows = []
    for e in entries:
        i = e["id"]
        if i in done:
            P = done[i]
            rows.append(dict(id=i, f_sympy=e["f_sympy"], outcome=res[i][0], expected=EXPECTED[i],
                             kind=P.kind, q=str(P.q), n=P.n, a_theta0=str(P.a),
                             coord=[str(c) for c in P.coord], X=str(P.X), Y=str(P.Y),
                             steps=[k for k, _ in P.steps],
                             stored=[f"{k} {a}" for k, a in P.stored],
                             stored_f=str(P.stored_f)))
        else:
            rows.append(dict(id=i, f_sympy=e["f_sympy"], outcome="refused:noCertificate",
                             reason=refused[i]))
    RESULTS_JSON.write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    write_md(rows, secs)
    if args.write_test:
        write_test(done)
    print(f"wrote {RESULTS_JSON.relative_to(ROOT)}, {RESULTS_MD.relative_to(ROOT)}"
          + (f", {TEST_FILE.relative_to(ROOT)}" if args.write_test else ""))
    return 0


def write_md(rows, secs):
    ans = [r for r in rows if r["outcome"] != "refused:noCertificate"]
    ref = [r for r in rows if r["outcome"] == "refused:noCertificate"]
    out = ["# G0-Q through the substitution on the excluded exp/log corpus (ADR 0010, S5)", "",
           "Generated by `scripts/run_g0qsubcorpus.py`; do not edit by hand.", "",
           f"- **{len(ans)} answered** (each equal to its signed-off expected answer, T4), "
           f"**{len(ref)} refused** by the substitution front end (`noCertificate`), of "
           f"{len(rows)} entries in `corpus/explog_excluded.json`. ADR 0009's 24 entries are "
           "among the refused here (their radicand has no exp or log): `rischG0With` answers "
           "them (`corpus/G0Q_RESULTS.md`).",
           f"- Lean time for the answered entries: {secs:.0f} s (one `lake env lean` run).", "",
           "## Answered", "",
           "| id | integrand | answer | θ₀ | n | radicand in θ₀ (as x) | coordinate t = Σ cᵢ yⁱ |",
           "|---|---|---|---|---|---|---|"]
    for r in sorted(ans, key=lambda r: sort_key(r["id"])):
        th = f"exp({r['q']}·x)" if r["kind"] == "exp" else "log x"
        out.append(f"| {r['id']} | `{r['f_sympy']}` | {r['outcome']} | {th} | {r['n']} | "
                   f"`{r['a_theta0']}` | `{r['coord']}` |")
    out += ["", "## Refused by the substitution front end", "", "| id | integrand | reason |",
            "|---|---|---|"]
    for r in sorted(ref, key=lambda r: sort_key(r["id"])):
        out.append(f"| {r['id']} | `{r['f_sympy']}` | {r['reason']} |")
    RESULTS_MD.write_text("\n".join(out) + "\n", encoding="utf-8")


if __name__ == "__main__":
    sys.exit(main())

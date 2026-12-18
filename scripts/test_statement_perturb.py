#!/usr/bin/env python3
"""Self-test of scripts/statement_perturb.py (T5's first piece; the lead, 2026-12-18), with negative controls.

Text cases (no Lean): a dropped hypothesis gets its theorem's proof replaced by `sorry`, the pins after it
kept; a named argument `(p := p)` and a `:=` inside brackets or a comment are not the proof's `:=`; a change
inside the proof, in a `def`, or between commands leaves the copy as plain replacement; a change spanning
`:= by` still counts as a statement change; a multi-line proof is replaced whole and the doc comment of the
next declaration kept; `lemma` too; a pattern that does not occur exactly once is refused.

Real Lean (a core-only file, capped through proclimit.run_lean): a theorem pinned to a reference copy by
`example : @t = @t_ref := rfl`.
  1. (the old way, the wrong reason) the hypothesis dropped by plain replacement: "unknown identifier";
  2. (now caught correctly) the same through `perturb`: the copy elaborates and the pin fails (a type
     mismatch on the pin's line), with no unknown identifier;
  3. (must still fail) an unpinned theorem's statement weakened through `perturb`: the copy compiles, so a
     statement script reports it ("perturbed copy compiled"): `sorry` does not hide an uncaught change;
  4. the honest file compiles with no error and no `sorry`.
"""
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import proclimit  # noqa: E402
from statement_perturb import perturb, sorry_proof_at, sorry_for  # noqa: E402

ok = True


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    ok &= bool(cond)


SRC = """import X

/-- foo's doc -/
theorem foo (hp : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) (h2 : f (p := p) = (let y := 1; y)) :
    P = P := by
  -- a comment with := in it
  exact Risch.foo hp hμ h2
example : type_of% @foo = type_of% @Risch.foo := rfl
#same_binders foo Risch.foo

/-- bar's doc -/
def bar (n : ℕ) : ℕ := n + 1
example : @bar = @Risch.bar := rfl

lemma baz (h : a = b) : b = a := h.symm
example : @baz = @Risch.baz := rfl
"""
t = perturb(SRC, "(hp : p ≠ 2) ", "")
check("theorem foo {μ : ℕ} (hμ : 1 ≤ μ) (h2 : f (p := p) = (let y := 1; y)) :\n    P = P := sorry\nexample : type_of% @foo" in t
      and "exact Risch.foo" not in t and "#same_binders foo Risch.foo" in t,
      "a dropped hypothesis: the proof (multi-line, with a := comment) replaced by sorry, the pins kept")
check("f (p := p) = (let y := 1; y)" in t, "named argument and a bracketed := are not the proof's :=")
t = perturb(SRC, "exact Risch.foo hp hμ h2", "exact Risch.foo hp hμ h2 rfl")
check(t == SRC.replace("exact Risch.foo hp hμ h2", "exact Risch.foo hp hμ h2 rfl"), "a change inside the proof: plain replacement")
t = perturb(SRC, "n + 1", "n + 2")
check(t == SRC.replace("n + 1", "n + 2"), "a change in a def: plain replacement (its body is what is pinned)")
t = perturb(SRC, "example : @bar = @Risch.bar := rfl", "example : @bar = @Risch.bar := rfl -- x")
check(t == SRC.replace("example : @bar = @Risch.bar := rfl", "example : @bar = @Risch.bar := rfl -- x"),
      "a change in a pin (an example): plain replacement")
t = perturb(SRC, ":\n    P = P := by", ":\n    P = Q := by")
check("    P = Q := sorry\n" in t and "exact Risch.foo" not in t, "a change spanning ':= by' starts in the statement: sorry")
t = perturb(SRC, "(h : a = b) ", "")
check("lemma baz : b = a := sorry\n" in t and "example : @baz = @Risch.baz := rfl" in t, "lemma: one-line proof replaced, pin kept")
check("/-- bar's doc -/" in perturb(SRC, "(hp : p ≠ 2) ", ""), "the next declaration's doc comment kept")
for bad in ("example : ", "no such text"):
    try:
        perturb(SRC, bad, "x")
        check(False, f"ambiguous or missing pattern {bad!r} refused")
    except ValueError:
        check(True, f"ambiguous or missing pattern {bad!r} refused (ValueError)")
check(sorry_proof_at(SRC, SRC.index("n + 1")) == SRC, "sorry_proof_at in a def body: unchanged")
LET = "theorem g (h : a) :\n    letI : Differential K := inst\n    P K := by\n  exact Risch.g h\nexample : @g = @Risch.g := rfl\n"
t = perturb(LET, "(h : a) ", "")
check("    letI : Differential K := inst\n    P K := sorry\n" in t and "exact Risch.g" not in t,
      "a letI in the statement: its := is not the proof's (ADR 0017's g0k_bridge)")
# sorry_for: several pairs; a copy that holds only part of the file (a script's section mode)
olds, news = ["(hp : p ≠ 2) ", "(h : a = b) "], ["", ""]
t = SRC
for o, n in zip(olds, news):
    t = t.replace(o, n)
t = sorry_for(t, SRC, olds)
check("P = P := sorry" in t and "lemma baz : b = a := h.symm" in t,
      "sorry_for, two pairs: the earliest change's theorem gets sorry (the other is left as replaced)")
part = SRC[SRC.index("/-- foo's doc -/"):SRC.index("/-- bar's doc -/")]
t = sorry_for(part.replace("(hp : p ≠ 2) ", ""), SRC, ["(hp : p ≠ 2) "])
check("P = P := sorry" in t, "sorry_for on a section of the file: found by its context")
check(sorry_for("unrelated text", SRC, ["(hp : p ≠ 2) "]) == "unrelated text", "sorry_for, context not found: unchanged")
DUP = "theorem a1 (x : X)\n    (h : P x) : Q x := by\n  exact r h\ntheorem a2 (x : X)\n    (h : P x) : Q x := by\n  exact r h\n"
t = DUP.replace("theorem a2 (x : X)\n    (h : P x) :", "theorem a2 (x : X)\n    :")
t = sorry_for(t, DUP, ["theorem a2 (x : X)\n    (h : P x) :"])
check(t.endswith("    : Q x := sorry\n") and t.count("exact r h") == 1,
      "sorry_for, the same context twice in the file (ADR 0038's E-S5): the exact position is used")
check(sorry_proof_at(SRC, 0) == SRC, "sorry_proof_at before any declaration: unchanged")

# --- real Lean: core only, capped
LEAN = """theorem t_ref (n : Nat) (h : n = 0) : n + 0 = 0 := by simp [h]
theorem t (n : Nat) (h : n = 0) : n + 0 = 0 := by simp [h]
example : @t = @t_ref := rfl
theorem u (n : Nat) (h : n = 0) : n * 1 = 0 := by simp [h]
"""
ERR = re.compile(r":(\d+):\d+: error(?:\([^)]*\))?: (.*)")


def lean(text, work, name):
    f = Path(work) / f"{name}.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=HERE.parent, timeout=300)
    out = r.stdout + r.stderr
    return r.returncode, [(int(m.group(1)), m.group(2)) for m in ERR.finditer(out)], out


with tempfile.TemporaryDirectory(dir=Path.home() / "scratch") as w:
    rc, errs, out = lean(LEAN, w, "honest")
    check(rc == 0 and not errs and "sorry" not in out, f"honest file compiles, no error, no sorry (rc {rc})")
    rc, errs, _ = lean(LEAN.replace("theorem t (n : Nat) (h : n = 0)", "theorem t (n : Nat)"), w, "plain")
    check(rc != 0 and any("nknown identifier" in m for _, m in errs),
          f"1. plain replacement: the copy fails on the removed name, the wrong reason ({errs[:1]})")
    rc, errs, _ = lean(perturb(LEAN, "theorem t (n : Nat) (h : n = 0)", "theorem t (n : Nat)"), w, "helper")
    check(rc != 0 and errs and all(ln == 3 for ln, _ in errs) and not any("nknown" in m for _, m in errs),
          f"2. through perturb: caught by the pin (line 3) for the right reason ({errs[:1]})")
    rc, errs, out = lean(perturb(LEAN, "theorem u (n : Nat) (h : n = 0)", "theorem u (n : Nat)"), w, "unpinned")
    check(rc == 0 and not errs and "sorry" in out,
          f"3. an unpinned statement weakened: the copy compiles (rc {rc}), so the script reports it uncaught")

print("test_statement_perturb: all cases ok" if ok else "test_statement_perturb: FAILURE")
sys.exit(0 if ok else 1)

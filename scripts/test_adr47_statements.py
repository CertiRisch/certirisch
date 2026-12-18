"""Negative control for Test/Adr47Statements.lean (run: python3 scripts/test_adr47_statements.py).

`Test/Adr47Statements.lean` restates ADR 0047's signed-off statements (P-S1–P-S7, F-S0–F-S5 with the
named obligations of review L-2) verbatim, each proved by the repository theorem of the same name,
with `type_of%` `rfl` and `#same_binders` comparisons, and pins the signed-off definitions: bodies
by copies (`rfl`), the recursive ones by their defining equations, `SP`'s constructors and the
structures' constructors by their types, the instances by their values. This script shows the
check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and the
unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr47_statements.py` (its harness, unchanged); the perturbations include true
statements that differ from the signed-off text (`simp_equiv` with its arguments swapped, a
weaker `den_eq_zero_iff`), binder kinds, dropped hypotheses (false statements), and a change to
each kind of definition pin. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr47_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails. At most `--jobs N` compiles at once (default 2).
"""

import argparse
import os
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr47Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("P-S6 den_eq_zero_iff one direction",
     "theorem den_eq_zero_iff {x : SP} (hx : WF x) : den x = 0 ↔ x.isZero = true := by",
     "theorem den_eq_zero_iff {x : SP} (hx : WF x) : den x = 0 → x.isZero = true := by",
     "a weaker statement than signed off"),
    ("P-S5 wf_add without hy",
     "theorem wf_add {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx",
     "theorem wf_add {b : ℕ} {x y : SP} (hx : WF x) (bx",
     "a hypothesis dropped (false)"),
    ("P-S5 wf_mul with b explicit",
     "theorem wf_mul {b : ℕ} {x y : SP}",
     "theorem wf_mul (b : ℕ) {x y : SP}",
     "a binder kind (only #same_binders catches it)"),
    ("P-S7 bdB_sound at another bound",
     "theorem bdB_sound {b : ℕ} {x : SP} (h : bdB b x = true) : varsBelow b x := by",
     "theorem bdB_sound {b : ℕ} {x : SP} (h : bdB (b + 1) x = true) : varsBelow b x := by",
     "a different hypothesis (false)"),
    ("F-S0 setoid_iseqv as reflexivity",
     "    Equivalence (fun x y : FQpair k =>",
     "    (fun r : FQpair k → FQpair k → Prop => ∀ x, r x x) (fun x y : FQpair k =>",
     "a weaker statement than signed off"),
    ("F-S0' relB_iff one direction",
     "theorem relB_iff (x y : FQpair k) : relB x y = true ↔ (FQpair.setoid k).r x y := by",
     "theorem relB_iff (x y : FQpair k) : relB x y = true → (FQpair.setoid k).r x y := by",
     "a weaker statement than signed off"),
    ("F-S1 add_resp in one argument",
     "    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (add x y) (add x' y') := by",
     "    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (add x y) (add x' y) := by",
     "a different conclusion (false)"),
    ("F-S1a toFrac_wd without h",
     "theorem toFrac_wd (x y : FQpair k) (h : (FQpair.setoid k).r x y) : toFracR x = toFracR y := by",
     "theorem toFrac_wd (x y : FQpair k) : toFracR x = toFracR y := by",
     "a hypothesis dropped (false)"),
    ("F-S1 toFrac_inv without the inverse",
     "theorem toFrac_inv (x : FQ k) : toFrac x⁻¹ = (toFrac x)⁻¹ := by",
     "theorem toFrac_inv (x : FQ k) : toFrac x⁻¹ = toFrac x := by",
     "a different conclusion (false)"),
    ("F-S3a widthR_resp without h",
     "theorem widthR_resp (rs rs' : List (FQpair k)) (h : List.Forall₂ (FQpair.setoid k).r rs rs') :",
     "theorem widthR_resp (rs rs' : List (FQpair k)) :",
     "a hypothesis dropped (false)"),
    ("F-S3b frame_lin' without the coefficients",
     "    frameF F (∑ i, (c i : FQ k) * F.get i) = ∑ i, c i • frameF F (F.get i) := by",
     "    frameF F (∑ i, (c i : FQ k) * F.get i) = ∑ i, frameF F (F.get i) := by",
     "a different conclusion (false)"),
    ("F-S3c frame_inj' converse",
     "    frameF F (∑ i, (c i : FQ k) * F.get i) = 0 → ∑ i, (c i : FQ k) * F.get i = 0 := by",
     "    ∑ i, (c i : FQ k) * F.get i = 0 → frameF F (∑ i, (c i : FQ k) * F.get i) = 0 := by",
     "a different statement (true, but not the signed-off one)"),
    ("F-S5 evalFQ_exists without independence",
     "    (hγ : AlgebraicIndependent ℚ γ) :\n    ∃ κ : FQ k →+* C, ∀ i, κ (FQ.fvar k i) = γ i := by",
     "    :\n    ∃ κ : FQ k →+* C, ∀ i, κ (FQ.fvar k i) = γ i := by",
     "a hypothesis dropped (false: γ = 0)"),
    ("F-S2 simp_equiv with its arguments swapped",
     "theorem simp_equiv {k : ℕ} (x : FQpair k) : (FQpair.setoid k).r (FQpair.simp x) x := by",
     "theorem simp_equiv {k : ℕ} (x : FQpair k) : (FQpair.setoid k).r x (FQpair.simp x) := by",
     "a true statement that differs from the signed-off text"),
    # definitions
    ("P-D2 isZero at 1",
     "def isZero_C : SP → Bool\n  | c 0 => true",
     "def isZero_C : SP → Bool\n  | c 1 => true",
     "a changed body"),
    ("P-D2 mkP keeps a lone term of exponent 1",
     "  | [(0, a)] => a\n  | ts => p v ts\nexample : @mkP_C",
     "  | [(1, a)] => a\n  | ts => p v ts\nexample : @mkP_C",
     "a changed body"),
    ("P-D3 neg on constants",
     "example (a : ℤ) : neg (c a) = c (-a) := by rw [neg]",
     "example (a : ℤ) : neg (c a) = c a := by rw [neg]",
     "a changed equation"),
    ("P-D3 add of two polynomials in the same variable",
     "      if v = w then mkP v (addT ts us)",
     "      if v = w then mkP v (addT us ts)",
     "a changed equation"),
    ("P-D3 mulTerm adds exponents",
     "    mulTerm d a ((e, b) :: us) = (d + e, mul a b) :: mulTerm d a us := by rw [mulTerm]",
     "    mulTerm d a ((e, b) :: us) = (d * e, mul a b) :: mulTerm d a us := by rw [mulTerm]",
     "a changed equation (M7)"),
    ("P-D5 den of a term",
     "    den.denT v ((e, a) :: ts) = X v ^ e * den a + den.denT v ts := by rw [den.denT]",
     "    den.denT v ((e, a) :: ts) = X v ^ (e + 1) * den a + den.denT v ts := by rw [den.denT]",
     "a changed equation"),
    ("P-D7 WF without a positive leading exponent",
     "    WF (p v ts) = (WFT v ts ∧ ∃ e a ts', ts = (e, a) :: ts' ∧ 0 < e) := by rw [WF]",
     "    WF (p v ts) = (WFT v ts ∧ ∃ e a ts', ts = (e, a) :: ts') := by rw [WF]",
     "a changed equation"),
    ("P-D9 wfTB without the sortedness check",
     "      (!a.isZero && wfB a && bdB v a && ts.all (fun t => decide (t.1 < e)) && wfTB v ts) := by",
     "      (!a.isZero && wfB a && bdB v a && wfTB v ts) := by",
     "a changed equation (M3)"),
    ("P-D9 bdB accepts every variable",
     "  | p v _ => decide (v < b)\nexample : @bdB_C",
     "  | p v _ => true\nexample : @bdB_C",
     "a changed body (M4)"),
    ("F-D1 PolyK without well-formedness",
     "    ∀ {k : ℕ} (val : SP), WF val → varsBelow (k + 1) val → PolyK k := rfl",
     "    ∀ {k : ℕ} (val : SP), varsBelow (k + 1) val → PolyK k := rfl",
     "a changed structure"),
    ("F-D2 the relation with the sides swapped",
     "  r x y := denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val\n  iseqv",
     "  r x y := denK k x.n.val * denK k y.n.val = denK k y.d.val * denK k x.d.val\n  iseqv",
     "a changed body (M1)"),
    ("F-D4 checkCandidate accepts every candidate",
     "def checkCandidate_C (a g q : PolyK k) : Bool := (sub (mul g.val q.val) a.val).isZero",
     "def checkCandidate_C (a g q : PolyK k) : Bool := true",
     "a changed body (M2)"),
    ("F-D3 inv without the swap",
     "  if h : x.n.val.isZero = false then ⟨x.d, x.n, h⟩ else zero\nexample : @inv_C",
     "  if h : x.n.val.isZero = false then x else zero\nexample : @inv_C",
     "a changed body (M11)"),
    ("F-D5 relB on numerators",
     "  (sub (SP.mul x.n.val y.d.val) (SP.mul y.n.val x.d.val)).isZero\nexample : @relB_C",
     "  (sub (SP.mul x.n.val y.n.val) (SP.mul y.d.val x.d.val)).isZero\nexample : @relB_C",
     "a changed body (M1)"),
    ("F-D5 the sum instance multiplies",
     "    ⟨Quotient.map₂ FQpair.add (fun _ _ hx _ _ hy => FQpair.add_resp hx hy)⟩ := rfl",
     "    ⟨Quotient.map₂ FQpair.mul (fun _ _ hx _ _ hy => FQpair.mul_resp hx hy)⟩ := rfl",
     "a changed instance"),
    ("F-D7 frameR reads zeros",
     "  | some x => x.toList.take B.length\n  | none => List.replicate B.length 0\nexample : @frameR_C",
     "  | some x => List.replicate B.length 0\n  | none => List.replicate B.length 0\nexample : @frameR_C",
     "a changed body (M9)"),
    ("F-D7 basisIdx keeps every index",
     "    | some _ => B\n    | none => B ++ [i]) []\nexample : @basisIdx_C",
     "    | some _ => B ++ [i]\n    | none => B ++ [i]) []\nexample : @basisIdx_C",
     "a changed body (M8)"),
    ("F-D7 monos of a constant",
     "example (a : ℤ) : monos (c a) = if a = 0 then [] else [([], a)] := by rw [monos]",
     "example (a : ℤ) : monos (c a) = [([], a)] := by rw [monos]",
     "a changed equation"),
    ("F-D8 fvar at exponent 2",
     "  mk ⟨⟨p i [(1, c 1)],",
     "  mk ⟨⟨p i [(2, c 1)],",
     "a changed body"),
]

# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem relB_iff (x y', 'theorem  relB_iff (x y')]



def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr47Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2, help="compiles at once (default 2)")
    jobs = ap.parse_args().jobs
    if jobs < 1:
        ap.error("--jobs must be at least 1")
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr47_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    # every control as (kind, name, text, why); a pattern that does not occur once is a failure
    # found before any compile
    fails, todo = [], []
    for name, old, new in HONEST:
        if old is not None and src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times"))
            continue
        todo.append(("honest", name, src if old is None else src.replace(old, new), None))
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times (the file changed?)"))
            continue
        todo.append(("perturb", name, perturb(src, old, new), why))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda c: compile_copy(work, c[1], c[2]), todo))
    for i, ((kind, name, _, why), (rc, out)) in enumerate(zip(todo, results)):
        if kind == "honest" and (rc != 0 or "error" in out):
            fails.append((i, f"{name}: expected to compile, got rc={rc}: {out[:300]}"))
        elif kind == "perturb" and rc == 0 and "error" not in out:
            fails.append((i, f"{name}: perturbed copy compiled ({why})"))
    fails = [f for _, f in sorted(fails, key=lambda x: x[0])]
    if fails:
        print("Adr47Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr47Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; {len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

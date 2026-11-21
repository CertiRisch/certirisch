"""Write the literal-input probe for a Hyp-family entry: print P and src from normXY (toXY e), then build EL<f>.lean."""
import pathlib, re, subprocess, sys
f = sys.argv[1]
k = pathlib.Path.home()/"scratch/a7/kernel"; wt = pathlib.Path.home()/"scratch/wt-a7"
s = (k/f"EN{f}.lean").read_text()
i = s.index(f"/-- The {f} family's own entry point"); z = s.index(f"end A7Entry{f}")
pr_ = '''def cs (p : CompPoly.CPolynomial ℚ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff
#eval match toXY e with
  | some p => match normXY p with
    | some nq => IO.println s!"NUM {cs nq.q.a.1.num} DEN {cs nq.q.a.1.den}" *> IO.println (repr nq.q.src.f).pretty
    | none => IO.println "none"
  | none => IO.println "none"
'''
(k/f"Print{f}.lean").write_text(s[:i]+pr_+s[z:])
out = subprocess.run(["nice","-n","19","lake","env","lean",str(k/f"Print{f}.lean")],cwd=wt,capture_output=True,text=True).stdout
lines = out.splitlines()
m = re.match(r"NUM \[(.*)\] DEN \[(.*)\]", lines[0]); assert m, out[:500]
num = [x.strip() for x in m.group(1).split(",")]; den = [x.strip() for x in m.group(2).split(",")]
def poly(cs):
    return " + ".join(f"(({c} : ℚ) : Lvl 0) * X ^ {j}" for j,c in enumerate(cs) if c != "0") or "0"
PL = f"({poly(num)}) / ({poly(den)})"
src = "\n".join(lines[1:]).strip()
src = re.sub(r"rat (-?\d+(?:/\d+)?)", lambda m: f"rat ({m.group(1)} : ℚ)", src)
src = "\n    ".join(src.splitlines())
OFFER = {
 "Hyp": ("pr.hyp qLit", "some (s, c)", "rischHyp (fun _ => some c) (qLit.toHyp s)", ".integral .. => true"),
 "HypB": ("pr2.hypB qLit", "some (s, ca, cl)", "rischHypB (fun _ => ca) (fun _ => some cl) (qLit.toHyp s)", ".integralLog .. => true"),
 "HypK": ("pr2.hypK qLit", "some (s, o)", "rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (qLit.toHyp s)", ".integralLogK .. => true"),
}[f]
for name, kern in ((f"EL{f}", True), (f"ELN{f}", False)):
    body = f'''/-- The normalized source, written out (printed from `normXY (toXY e)` by `#eval`). -/
def srcLit : Risch.G0.XYExpr :=
    {src}

/-- The normalized radicand (printed likewise). -/
def PLit : Lvl 0 := {PL}

/-- A literal problem (only to feed the constant producer, which ignores it). -/
def qLit : XYProblem := ⟨.g0, 2, PLit, ⟨[], srcLit⟩⟩

-- The stand-in (recorded): the router's computed input agrees with the literal one.
#guard match toXY e with
  | some p => match normXY p with
    | some nq => decide (nq.q.a = PLit) && toString (repr nq.q.src.f) == toString (repr srcLit)
    | none => false
  | none => false

/-- {f}'s entry point on the stored (literal) input answers `integral`. -/
def isEntryLit : Bool :=
  match {OFFER[0]} with
  | {OFFER[1]} => match {OFFER[2]} with
    | {OFFER[3]}
    | _ => false
  | none => false

#guard isEntryLit
'''
    if kern:
        body += '''
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel_isEntryLit : isEntryLit = true := by decide +kernel
'''
    (k/f"{name}.lean").write_text(s[:i]+body+"\n"+s[z:])
print(f, "P =", PL)

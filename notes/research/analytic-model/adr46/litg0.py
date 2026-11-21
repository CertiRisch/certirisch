import pathlib, re, subprocess
f="G0"
k = pathlib.Path.home()/"scratch/a7/kernel"; wt = pathlib.Path.home()/"scratch/wt-a7"
s = (k/"ENG0.lean").read_text()
i = s.index("/-- The G0 family's own entry point"); z = s.index("end A7EntryG0")
pr_ = '''def cs (p : CompPoly.CPolynomial ℚ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff
#eval match toXY e with
  | some p => IO.println s!"N {p.n} NUM {cs p.a.1.num} DEN {cs p.a.1.den} STEPS {p.src.steps.length}" *>
      p.src.steps.forM (fun st => IO.println s!"STEP {repr st.kind}" *> IO.println (repr st.arg).pretty *> IO.println "ENDSTEP") *>
      IO.println "F" *> IO.println (repr p.src.f).pretty
  | none => IO.println "none"
'''
(k/"PrintG0.lean").write_text(s[:i]+pr_+s[z:])
out = subprocess.run(["nice","-n","19","lake","env","lean",str(k/"PrintG0.lean")],cwd=wt,capture_output=True,text=True).stdout
print(out[:3000])
def fixq(t):
    t = re.sub(r"rat \((-?\d+) : Rat\)/(\d+)", r"rat ((\1 : ℚ)/\2)", t)
    t = re.sub(r"rat (-?\d+)(?=[)\s]|$)", r"rat (\1 : ℚ)", t)
    return t
L = out.splitlines()
m = re.match(r"N (\d+) NUM \[(.*)\] DEN \[(.*)\] STEPS (\d+)", L[0])
n = m.group(1); num=[x.strip() for x in m.group(2).split(",")]; den=[x.strip() for x in m.group(3).split(",")]
def poly(cs): return " + ".join(f"(({c} : ℚ) : Lvl 0) * X ^ {j}" for j,c in enumerate(cs) if c != "0") or "0"
aL = f"({poly(num)}) / ({poly(den)})"
steps=[]; j=1
while L[j].startswith("STEP "):
    kind=L[j][5:]; j+=1; arg=[]
    while L[j]!="ENDSTEP": arg.append(L[j]); j+=1
    j+=1; steps.append((kind, fixq("\n".join(arg))))
assert L[j]=="F"; fsrc=fixq("\n".join(L[j+1:]))
ind=lambda t: "\n      ".join(t.splitlines())
stepsL = ",\n    ".join(f"⟨{kd}, {ind(a)}⟩" for kd,a in steps)
for name, kern in (("ELG0",True),("ELNG0",False)):
    body=f'''/-- The routed problem, written out (printed from `toXY e` by `#eval`). -/
def pLit : XYProblem := ⟨.g0, {n}, {aL},
  ⟨[{stepsL}],
   {ind(fsrc)}⟩⟩

-- The stand-in (recorded): the router's computed problem agrees with the literal one.
#guard match toXY e with
  | some p => decide (p.n = pLit.n) && decide (p.a = pLit.a) && toString (repr p.src.f) == toString (repr pLit.src.f)
      && toString (repr (p.src.steps.map (·.arg))) == toString (repr (pLit.src.steps.map (·.arg)))
      && toString (repr (p.src.steps.map (·.kind))) == toString (repr (pLit.src.steps.map (·.kind)))
      && decide (p.kind = pLit.kind)
  | none => false

/-- G0's entry point on the stored (literal) input answers `integral`. -/
def isEntryLit : Bool :=
  match pr.g0 pLit with
  | some (s, c) => match rischG0With (fun _ => some c) (pLit.toG0 s) with
    | .answer _ _ _ (.integral ..) => true
    | _ => false
  | none => false

#guard isEntryLit
'''
    if kern: body+='''
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel_isEntryLit : isEntryLit = true := by decide +kernel
'''
    (k/f"{name}.lean").write_text(s[:i]+body+"\n"+s[z:])
print("written")

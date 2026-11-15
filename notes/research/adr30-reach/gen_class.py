"""Random inputs in routes hyp/hypB/hypK's class (route g0, n = 2, one radicand a in Q[x],
radical nodes exp(c*log a), c in (1/2)Z), as Lean `Expr` terms. Usage: gen_class.py N SEED OUT"""
import random, sys
N, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rnd = random.Random(seed)
RADS = ['(.add (.zpow .x 3) (.rat 1))', '(.add (.zpow .x 4) (.rat 5))',
        '(.add (.add (.zpow .x 3) (.neg .x)) (.rat 1))', '(.add (.zpow .x 5) (.rat (-2)))']
CS = ['1/2', '-1/2', '3/2', '-3/2', '5/2', '1', '-1', '2']
def leaf(a):
    r = rnd.random()
    if r < 0.3: return '.x'
    if r < 0.5: return f'(.rat ({rnd.choice([-3,-2,-1,1,2,3,0])} : ℚ))'
    return f'(.exp (.mul (.rat ({rnd.choice(CS)} : ℚ)) (.log {a})))'
def gen(a, d):
    if d == 0 or rnd.random() < 0.25: return leaf(a)
    op = rnd.choice(['add', 'add', 'mul', 'mul', 'neg', 'inv', 'zpow'])
    if op in ('add', 'mul'): return f'(.{op} {gen(a, d-1)} {gen(a, d-1)})'
    if op in ('neg', 'inv'): return f'(.{op} {gen(a, d-1)})'
    return f'(.zpow {gen(a, d-1)} ({rnd.choice([-2,-1,2,3])} : ℤ))'
rows = []
while len(rows) < N:
    a = rnd.choice(RADS)
    e = gen(a, 3)
    if '.exp' not in e or ('1/2' not in e and '3/2' not in e and '5/2' not in e): continue
    rows.append(e)
d = open('/home/claude/scratch/adr30f7/DraftF7.lean').read()
body = d[d.index('namespace Risch.NonVacF7'):d.rindex('end Risch.NonVacF7')]
with open(out, 'w') as f:
    f.write('import Risch\n\n' + body + '''
/-- Why the producer stops (the first failing visit's message), or "ok". -/
def whyF7 (e : Expr) : String :=
  let sub := e.subterms
  let rec go : List ℕ → MSt → String
    | [], s => match modelCheckE e ⟨[]⟩ with | _ => if s.val.length = sub.length then (if regularB s.T then "ok" else "irregular") else "incomplete"
    | p :: ps, s => match mdecide sub s p with
      | none => s!"no witness at {p}"
      | some a => match mvisit sub s p a with
        | .ok s' => go ps s'
        | .error m => m
  go (visitOrder e) MSt.init
def classTag (e : Expr) : String :=
  let xy := match Risch.Route.toXY e with
    | some p => if p.n = 2 then (match p.kind with | .g0 => "g0n2" | _ => "other") else s!"n{p.n}"
    | none => "noXY"
  s!"{xy} v1={Risch.NonVac.modelReach e} f7={modelReach e} {whyF7 e}"
def entries : List Expr := [
''' + ',\n'.join('  ' + e for e in rows) + ''']
def runAll : IO Unit := do
  for (e, i) in entries.zipIdx do
    let t ← (pure (classTag e) : IO String)
    IO.println s!"{i} {t}"
#eval runAll
end Risch.NonVacF7
''')
print(len(rows))

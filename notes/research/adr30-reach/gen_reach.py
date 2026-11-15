"""Generate a Lean file that runs `modelReach` on corpus entries and prints one line per entry.
Usage: python3 -I gen_reach.py CORPUS.json DRAFT.lean OUT.lean [--sample K] [--only PREFIX]"""
import json, sys, re
corpus, draft, out = sys.argv[1:4]
args = sys.argv[4:]
sample = int(args[args.index('--sample') + 1]) if '--sample' in args else None
only = args[args.index('--only') + 1] if '--only' in args else None
chunk = tuple(map(int, args[args.index('--chunk') + 1].split('/'))) if '--chunk' in args else None
rows = json.load(open(corpus))
if only: rows = [r for r in rows if r['file'].startswith(only)]
if sample:
    by = {}
    for r in rows: by.setdefault(re.sub(r'\d+\.lean$', '', r['file']), []).append(r)
    rows = [r for v in by.values() for r in v[:sample]]
if chunk:
    i, k = chunk
    rows = rows[i::k]
src = open(draft).read()
body = src[src.index('namespace Risch.NonVac'):src.rindex('end Risch.NonVac')]
with open(out, 'w') as f:
    f.write('import Risch\n\n' + body + '\n')
    f.write('def reachTag (e : Expr) : String :=\n  match modelBuild e with\n  | none => "nocert"\n'
            '  | some c => match modelCheckE e c with\n    | .ok _ => "ok"\n    | .error m => "rejected " ++ m\n\n')
    f.write('def entries : List (String × Expr) := [\n')
    f.write(',\n'.join(f'  ("{r["file"]}:{r["ns"]}", {r["expr"]})' for r in rows))
    f.write(']\n\ndef runAll : IO Unit := do\n  for (i, e) in entries do\n    let t0 ← IO.monoMsNow\n    let r ← (pure (reachTag e) : IO String)\n    IO.print s!"{i} {r}"\n    let t1 ← IO.monoMsNow\n    IO.println s!" {t1 - t0}ms"\n\n#eval runAll\n\nend Risch.NonVac\n')
print(len(rows), 'entries ->', out)

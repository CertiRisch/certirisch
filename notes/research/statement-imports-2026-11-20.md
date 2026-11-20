# The statement checks' Lean files: `import Risch` narrowed (2026-11-20)

The lead's sign-off of 2026-11-20 (shorter gates, item 2, second step): each Lean file a statement
script names (`scripts/run_selftests.py`'s `inputs_of`) imports only what it needs, so the path
rule runs a statement script only when its own ADR's code changes. Before, every such file imported
all of `Risch`, so any library change ran every script.

**Method.** `~/scratch/p3/narrow_iter.py` starts from the `Risch/<Area>/` modules of the areas each
file names, keeping the topmost ones. It then adds the modules declaring any unknown name the
narrowed compile reports, for at most 5 rounds, until the equivalence check passes.

**The equivalence check** (`~/scratch/p3/equiv.py`) compiles the file as on `main` and the narrowed
copy, each with a trailer that hashes every constant the file adds (type, and value for
definitions, with proofs erased). It requires:
- both compiles exit 0;
- the same messages. Messages identical up to order are accepted (only the linter's warnings moved,
  in `Adr28Statements`, `Adr28RStatements` and `Adr31RStatements`). Control: one extra message
  (`#check (0 : Nat)`) is reported not equivalent;
- the same constants with the same hashes. A hash that differs must be definitionally equal under
  `import Risch` (stage 2).

**The statement scripts** all pass on the narrowed files: 30 of 30, through `run_selftests.py
--jobs 4`. That took 590 s; the gate's step took about 1,070 s with `import Risch`.

**Effect** (the path rule replayed on the changed files of the 20 gates to 87f0b3a): 72 script
runs of 600 needed, against 254 with `import Risch`.

**Left with `import Risch` at first** (the tool found no narrower equivalent set), and narrowed by
hand afterwards (below):
- `Test/Adr21Statements.lean` and `Test/Adr36Statements.lean`: their namespaces (`Risch.BQ`,
  `Risch.S1`) name no directory, so the tool found no candidate module;
- `Test/Kernel/QLogSemantic.lean`: the declaration search chased `semantic_ctl`, which the file
  itself declares.

**`Test/Adr21Statements.lean` and `Test/Adr36Statements.lean`** (branch `stmt-narrow-21-36`,
lead's follow-up of 2026-11-20). The modules declaring the names they use:
- **ADR 21** (`Risch.BQ.lift_spec` and the rest are in `Risch/Const/Biquadratic.lean`; it opens
  `Risch.Tor`): `Risch.Const.Biquadratic`, `Risch.Tor.Run`.
- **ADR 36** (the `Risch.S1` headlines are in `Risch/Spec/Tower/`): `Risch.Spec.Tower.Headlines`,
  `Descent`, `RdeExpObl`, `P11bFields`.
- **Equivalence checks:** the same messages and the same constants (20 and 15) with the same
  hashes. Peak memory went from 4,441 to 3,300 MB and from 4,445 to 3,211 MB.
- **Their statement scripts** pass: ADR 21 with 2 positive and 12 negative controls, ADR 36 with
  2 positive and 8.
- Since these three, no statement check's Lean file imports all of `Risch`.

**`Test/Kernel/QLogSemantic.lean`** (branch `qlog-narrow`, after the first 25). Its `open` line
names `Risch.QLog`, `Exp`, `Run`, `Rde` and `P11b`. It now imports `Risch.QLog.Headline`,
`Risch.Exp.Driver`, `Risch.P11b.Switch` and `Risch.Rational.LogDeriv`.
- **Equivalence check:** the same messages and the same 17 constants with the same hashes. Peak
  memory went from 13,839 MB to 12,661 MB.
- **ADR 7's statement script** (which names this file) passes: 3 positive and 52 negative
  controls, each failing at its intended lines, in 241 s.
- **The file itself**, through `run_tests.py`'s kernel limits: 0 failures, in 290 s.
- ADR 7's script no longer depends on all of `Risch`.

| file | imports now |
|---|---|
| `Test/Adr21Statements.lean` | `Risch.Const.Biquadratic`, `Risch.Tor.Run` |
| `Test/Adr36Statements.lean` | `Risch.Spec.Tower.Headlines`, `Risch.Spec.Tower.Descent`, `Risch.Spec.Tower.RdeExpObl`, `Risch.Spec.Tower.P11bFields` |
| `Test/Kernel/QLogSemantic.lean` | `Risch.QLog.Headline`, `Risch.Exp.Driver`, `Risch.P11b.Switch`, `Risch.Rational.LogDeriv` |
| `Test/Adr14Statements.lean` | `Risch.G0.NeUnknown`, `Risch.Route.Run4` |
| `Test/Adr17Statements.lean` | `Risch.Route.Run4` |
| `Test/Adr20Statements.lean` | `Risch.Tor.Run` |
| `Test/Adr22Statements.lean` | `Risch.Route.Run4`, `Risch.Trig.Run3` |
| `Test/Adr23Statements.lean` | `Risch.Jac.Bounds`, `Risch.Jac.RunSpec` |
| `Test/Adr24Statements.lean` | `Risch.Route.Run4`, `Risch.Trig.Run3` |
| `Test/Adr25Statements.lean` | `Risch.GC.Div.G4c`, `Risch.GC.Places.PlaceInv` |
| `Test/Adr26Statements.lean` | `Risch.Const.Biquadratic`, `Risch.Const.F5K`, `Risch.Const.Model`, `Risch.Const.StageNoK` |
| `Test/Adr27Statements.lean` | `Risch.Jac.Bounds`, `Risch.JacK.EligibleK`, `Risch.JacK.NonVacuous`, `Risch.JacK.NonVacuousK` |
| `Test/Adr28RStatements.lean` | `Risch.Route.Run4` |
| `Test/Adr28Statements.lean` | `Risch.NLM.SoundNE` |
| `Test/Adr29Statements.lean` | `Risch.GC.Div.G4c`, `Risch.GC.Places.PlaceInv` |
| `Test/Adr30Statements.lean` | `Risch.NonVac.Conserv`, `Risch.NonVac.RouteLevel3`, `Risch.NonVac.Sound`, `Risch.Route.Run4` |
| `Test/Adr31RStatements.lean` | `Risch.Build.Parse`, `Risch.G0F.Exists`, `Risch.G0F.Print`, `Risch.G0F.Route` |
| `Test/Adr31Statements.lean` | `Risch.G0F.Exists`, `Risch.G0F.Print`, `Risch.G0F.Route` |
| `Test/Adr32Statements.lean` | `Risch.GCInt.GIS7` |
| `Test/Adr33Statements.lean` | `Risch.GC.Div.G4c`, `Risch.GC.Places.PlaceInv`, `Risch.NumField.Complete`, `Risch.NumField.Embed`, `Risch.NumField.Field`, `Risch.NumField.PlaceCheck` |
| `Test/Adr35Statements.lean` | `Risch.Analytic.Branch`, `Risch.GCInt5.Char`, `Risch.JacK.UnramLift` |
| `Test/Adr39Statements.lean` | `Risch.BuildK.Check`, `Risch.Const.CheckSpanK`, `Risch.Const.F5K`, `Risch.G0.Sub.Defs`, `Risch.NumField.Complete`, `Risch.NumField.Embed`, `Risch.NumField.PlaceCheck` |
| `Test/Adr6Statements.lean` | `Risch.StructureK.Statements` |
| `Test/Adr7Statements.lean` | `Risch.QLog.Headline`, `Risch.Structure.CC.Tower` |
| `Test/Adr8Statements.lean` | `Risch.Build.EndToEnd`, `Risch.Build.Parse` |
| `Test/G0KSignedOff.lean` | `Risch.G0K.Exists` |
| `Test/RouteNorm02.lean` | `Risch.Build.Parse`, `Risch.G0.NeUnknown`, `Risch.M2I.Sound`, `Risch.Route.Run4`, `Risch.Trig.Run3` |
| `Test/RouteNorm03.lean` | `Risch.Build.Parse`, `Risch.G0.NeUnknown`, `Risch.M2I.Sound`, `Risch.Route.Run4`, `Risch.Trig.Run3` |

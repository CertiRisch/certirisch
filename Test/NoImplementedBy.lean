import Lean
import Risch

/-!
# No `@[implemented_by]` or `@[extern]` in `Risch.*` (ADR 0052 rule R2)

Either attribute makes the compiler run other code than the logical definition, so a `#guard` on a
run would test other code than the theorems are about, and the axiom audit sees nothing (ADR 0052
re-review M-1). Speed-ups go through `@[csimp]`, which needs a proof.

This file reads the attributes' effect in the environment after `import Risch`, so no spelling, no
attribute macro and no meta code can hide one (the text scan `scripts/check_no_implemented_by.py`
is only the fast pre-flight tier; the ADR 0052 targeted check found three evasions of it). It
fails (`logError`) if any constant declared in a `Risch.*` module has

* `Lean.Compiler.getImplementedBy? env c = some _`, or
* `Lean.isExtern env c`,

and, as a second reading of the same data, if any `Risch.*` module carries an entry of either
attribute's environment extension at any OLean level. Every constant is checked, internal names
included. It ends with `checked N declarations in M Risch modules`.

Run by `scripts/check_no_implemented_by_lean.py` (ci.yml's step "Trust-base self-tests", after the
build; trust-base change signed off by the lead, 2026-11-21). Self-test, with the targeted check's
cases D, E, F (rejected) and G (passes): `scripts/test_no_implemented_by_lean.py`.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut mods := 0
  let mut decls := 0
  let mut bad : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Risch).isPrefixOf m then
      mods := mods + 1
      for n in env.header.moduleData[i]!.constNames do
        decls := decls + 1
        if let some t := Compiler.getImplementedBy? env n then
          bad := bad.push s!"{m}: '{n}' has @[implemented_by {t}]"
        if isExtern env n then
          bad := bad.push s!"{m}: '{n}' has @[extern]"
      for lvl in [OLeanLevel.exported, .server, .private] do
        for (n, t) in Compiler.implementedByAttr.ext.getModuleEntries env i lvl do
          bad := bad.push s!"{m}: entry of implemented_by: '{n}' -> '{t}'"
        for (n, _) in externAttr.ext.getModuleEntries env i lvl do
          bad := bad.push s!"{m}: entry of extern: '{n}'"
  -- the levels of a non-`module` importer's view repeat each entry: report each line once
  let mut last := ""
  for l in bad.qsort (· < ·) do
    if l != last then logError l
    last := l
  logInfo s!"checked {decls} declarations in {mods} Risch modules"

import Risch

/-!
# Axiom audit

Prints the axioms of **every** declaration defined in a `Risch.*` module, one
line per declaration, followed by a count.  New declarations are picked up
automatically; there is no list to maintain.

`scripts/check_axioms.sh` runs this file and fails if any declaration depends
on an axiom other than `propext`, `Classical.choice`, and `Quot.sound`.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut lines : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Risch).isPrefixOf m then
      for n in env.header.moduleData[i]!.constNames do
        if !n.isInternal then
          let axs ← liftCoreM <| collectAxioms n
          let axStrs := axs.toList.map toString
          lines := lines.push s!"'{n}' depends on axioms: [{", ".intercalate axStrs}]"
  for l in lines.qsort (· < ·) do
    logInfo l
  logInfo s!"audited {lines.size} declarations"

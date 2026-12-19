import Entries
import Risch.Analytic.SepWitProd
open Risch Risch.GC Risch.AlgC Risch.Analytic.AC4
-- scratch (ADR 0068 AC-4): the separability-witness producer on every C7a corpus input.
-- prints "<id>\t<status>\t<deg D>\t<#gaps>\t<ms>"; status: ok | noWitness | refused (checkSep) | zeroE
def main (args : List String) : IO UInt32 := do
  let lo := (args.getD 0 "0").toNat!
  let hi := (args.getD 1 "100000").toNat!
  for k in [lo:min hi entries.size] do
    let e := entries[k]!
    let t0 ← IO.monoMsNow
    let st := match sepWitOf e.2.C with
      | none => ("noWitness", "", "")
      | some w => match checkSep e.2.C w with
        | none => ("refused", "", "")
        | some D => match ac4Gaps e.2 w with
          | none => ("zeroE", toString D.natDegree, "")
          | some (_, gs) => ("ok", toString D.natDegree, toString gs.length)
    IO.println s!"{e.1}\t{st.1}\t{st.2.1}\t{st.2.2}\t{(← IO.monoMsNow) - t0}"
  return 0

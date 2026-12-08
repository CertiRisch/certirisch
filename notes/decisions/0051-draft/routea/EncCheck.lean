import Risch.FF.Canon
open Risch.FF Risch.FF.SP Risch.FF.Enum
partial def showSP : SP → String
  | c a => s!"c {a}"
  | p v ts => s!"p {v} [" ++ ", ".intercalate (ts.map fun (e, a) => s!"({e}, {showSP a})") ++ "]"
#eval showSP (decSP 188499)
#eval showSP (decSP 4)
#eval match decCert 3 with | .unit i => s!"unit {i}" | _ => "other"
#eval (Nat.pair 188499 (Nat.pair 4 3), Nat.unpair (Nat.pair 188499 (Nat.pair 4 3)))
#eval let i := Nat.pair 188499 (Nat.pair 4 3); (showSP (cand i).1, showSP (cand i).2.1)

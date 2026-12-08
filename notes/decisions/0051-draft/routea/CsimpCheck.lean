import Risch.FF.Canon
open Risch.FF Risch.FF.SP
def x : FQpair 1 := ⟨⟨p 0 [(1, c 1)], wfB_sound rfl, bdB_sound rfl⟩, ⟨c 1, trivial, trivial⟩, rfl⟩
#eval! (canonWith (fun _ => none) x).n.val.isZero

import Risch.FF.Canon
open Risch.FF Risch.FF.SP Risch.FF.Enum
def x : FQpair 1 := ⟨⟨p 0 [(1, c 1)], wfB_sound rfl, bdB_sound rfl⟩, ⟨c 1, trivial, trivial⟩, rfl⟩
/-- `fallback` as in the first draft: `Nat.find` directly (no `findFirst`, so no `@[csimp]`). -/
def fallbackNF {k : ℕ} (x : FQpair k) : FQpair k :=
  have h := Nat.find_spec (exists_okCanon x)
  ofOk x _ _ _ h
#eval! (fallbackNF x).n.val.isZero

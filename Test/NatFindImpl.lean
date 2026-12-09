import Risch.TB.Interface

/-!
# `Nat.find`'s compiled code is a constant-stack loop (`Risch/TB/NatFindImpl.lean`)

Known debt 27 step 0 (2026-12-08): amendment S′'s `searchPt` aborted with a stack overflow
(`Nat.findX`'s closure recursion) on 9 of 20 sampled Rubi inputs. With `natFind_eq_impl`
(`@[csimp]`) a search through a closure predicate reaches 20,000,000. The control without the
lemma (the same file importing only `Mathlib.Data.Nat.Find`) aborts the process at about 871,000
frames, so it cannot be a `#guard`. It is recorded in ADR 0051 (known debt 27, step 0).
-/

namespace Risch.TB.TestNatFind

/-- A search through a predicate passed as a closure, as `searchPt` passes `decEntry`. -/
def search (f : ℕ → Bool) (h : ∃ n, f n = true) : ℕ := Nat.find h
def go (N : ℕ) : ℕ := search (fun n => decide (N ≤ n)) ⟨N, by simp⟩

#guard go 0 == 0
#guard go 2000000 == 2000000
#guard go 20000000 == 20000000

end Risch.TB.TestNatFind

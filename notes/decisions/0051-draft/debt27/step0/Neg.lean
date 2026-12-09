import Mathlib.Data.Nat.Find
-- a search through a predicate passed as a closure (as searchPt passes decEntry); answer N
def search (f : ℕ → Bool) (h : ∃ n, f n = true) : ℕ := Nat.find h
def go (N : ℕ) : ℕ := search (fun n => decide (N ≤ n)) ⟨N, by simp⟩
#eval go 2000000
#eval go 20000000

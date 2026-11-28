import Risch.G5.Base.DiscKernel

/-! Moved verbatim from `Risch.G5.ResStep` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

/-- `n ∣ m + (n − 1)·j` for `m, j < n` iff `m = j`. -/
lemma dvd_char_iff {n m j : ℕ} (hm : m < n) (hj : j < n) : n ∣ m + (n - 1) * j ↔ m = j := by
  have hn : 0 < n := by omega
  have e : m + (n - 1) * j + j = m + n * j := by
    rw [Nat.sub_one_mul]; have := Nat.le_mul_of_pos_left j hn; omega
  constructor
  · intro hd
    have h4 : (m + (n - 1) * j + j) % n = j % n := by
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.1 hd, zero_add, Nat.mod_mod]
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hj] at h4
    exact h4
  · rintro rfl
    refine ⟨m, ?_⟩
    rw [Nat.sub_one_mul]; have := Nat.le_mul_of_pos_left m hn; omega

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

end Risch.G5

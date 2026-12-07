import Risch.TB.Point

/-!
# ADR 0051 S2b-P1, part P2: `ptEnum` reaches every finitely supported integer point

`ptEnum n i = zz (ptComp n i)`, with `zz : ℕ → ℚ` onto `ℤ` (`0, −1, 1, −2, 2, …`) and `ptComp`
reading the `i`-th component of `n` under iterated `Nat.unpair`. A list `l` of naturals is coded
as `Nat.pair l₀ (Nat.pair l₁ (… 0))`; since `Nat.unpair 0 = (0, 0)`, components past the list read
`0`, and `zz 0 = 0`.
-/

namespace Risch.TB.FQOps

/-- An inverse of `zz` on `ℤ`. -/
def zzInv (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem zz_zzInv (z : ℤ) : zz (zzInv z) = z := by
  unfold zz zzInv
  split_ifs with hz h2 h2
  · have : (2 * z.toNat) / 2 = z.toNat := by omega
    rw [this]
    have h3 : ((z.toNat : ℤ)) = z := Int.toNat_of_nonneg hz
    exact_mod_cast h3
  · exfalso; omega
  · exfalso
    have hpos : 0 < (-z).toNat := by omega
    omega
  · have hpos : 0 < (-z).toNat := by omega
    have : (2 * (-z).toNat - 1 + 1) / 2 = (-z).toNat := by omega
    rw [this]
    have h3 : (((-z).toNat : ℤ)) = -z := Int.toNat_of_nonneg (by omega)
    have h4 : (((-z).toNat : ℚ)) = ((-z : ℤ) : ℚ) := by exact_mod_cast h3
    rw [h4]; push_cast; ring

theorem zz_zero : zz 0 = 0 := by simp [zz]

/-- The code of a list of naturals. -/
def ptCode : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (ptCode l)

theorem ptComp_ptCode : ∀ (l : List ℕ) (i : ℕ), ptComp (ptCode l) i = l.getD i 0
  | [], 0 => by simp [ptComp, ptCode]
  | [], i + 1 => by
    show ptComp (Nat.unpair 0).2 i = _
    simpa [ptCode] using ptComp_ptCode [] i
  | a :: l, 0 => by simp [ptComp, ptCode]
  | a :: l, i + 1 => by
    show ptComp (Nat.unpair (Nat.pair a (ptCode l))).2 i = _
    rw [Nat.unpair_pair]
    simpa using ptComp_ptCode l i

/-- **(P2) `ptEnum` is onto the finitely supported integer points.** -/
theorem exists_ptEnum (v : ℕ → ℤ) (N : ℕ) (hv : ∀ i, N ≤ i → v i = 0) :
    ∃ n, ∀ i, ptEnum n i = v i := by
  refine ⟨ptCode ((List.range N).map fun i => zzInv (v i)), fun i => ?_⟩
  unfold ptEnum
  rw [ptComp_ptCode]
  by_cases hi : i < N
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [zz_zzInv]
  · rw [List.getD_eq_default _ _ (by simpa using hi), zz_zero, hv i (by omega)]
    simp

end Risch.TB.FQOps

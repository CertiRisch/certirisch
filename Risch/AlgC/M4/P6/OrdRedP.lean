import Risch.AlgC.M4.P6.OrdRows
import Risch.AlgC.M4.P6.OrdInfRows
import Risch.AlgC.M4.P6.UnkBound
import Risch.AlgC.M2.RB.OrdK

/-!
# ADR 0062 P6-D8: `ordRedP`, the order of `D̄` on `C̄`

The least `N ≤ fuel` such that `N·D̄` is principal on `C̄`, decided by a `ZMod p` kernel on the power basis mod `p`
(milestone 3's `ordSearch3` shape, P6-D8 as signed):

- **unknowns** `unkP n M`: the coefficients of `xˡyᵏ`, `k < n`, `k + l ≤ M`, with
  `M = max(n − 1, dq − N·min(0, min m_∞))` (`boundP`), `dq = deg q̄` the denominator's degree (`dqP`);
- **finite rows** `rowsFinP`: at each witnessed place, `ord(b) ≥ e·a + N·m` (`condP`), read on the reduced witness
  (`rowsPlaceP`);
- **rows at infinity** `rowsInfP`: at each witnessed place at infinity (`e = 1` on P), the finite rows on
  `F̄* = Fst n F̄` with the unknowns remapped, `(k, l) ↦ (k, M − k − l)` (`remapInf`), for
  `ord_∞(b) ≥ −dq + N·m_w`, i.e. `ord_{F̄*}(b*) ≥ M − dq + N·m_w`.

The run's reduced equations are the curve's and its curve at infinity's coefficient lists mod `p` (`redListP`), so
every input is computed from `f` (rule 9c).
-/

namespace Risch.AlgC.M4.P6

open CompPoly Risch.GC Risch.AlgC.M1

section Search

variable (p : ℕ) [Fact p.Prime]

/-- The coefficient list of `F̄ = yⁿ + Σ_{k<n} f̄_k(x) yᵏ`. -/
def redListP (low : List (PF p)) : List (PF p) := low ++ [1]

/-- `deg q̄`, `q̄ = Π π̄ᵢ^{aᵢ}`. -/
def dqP (s : WSupp) (m : Mults) (N : ℕ) : ℕ :=
  ((List.range s.fins.length).map fun i => (denExp s m N).getD i 0 * (s.fins.getD i default).π.natDegree).sum

/-- `min(0, min m_∞)`. -/
def minInfP (m : Mults) : ℤ := m.inf.foldl min 0

/-- The unknowns' degree bound `M`. -/
def boundP (n : ℕ) (s : WSupp) (m : Mults) (N : ℕ) : ℕ :=
  max (n - 1) (((dqP s m N : ℕ) : ℤ) - N * minInfP m).toNat

/-- The rows at infinity: `ord_{F̄*}(b*) ≥ M − dq + N·m_w` at each witnessed place at infinity. -/
def rowsInfP (Fs : List (PF p)) (s : WSupp) (m : Mults) (N M dq : ℕ) (U : List (ℕ × ℕ)) :
    List (List (ZMod p)) :=
  (s.inf.places.zip m.inf).flatMap fun wm =>
    rowsPlaceP p Fs wm.1 (((M : ℤ) - dq + N * wm.2).toNat) (remapInf M U)

/-- All rows for `N·D̄`. -/
def rowsAllP (n : ℕ) (F Fs : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) : List (List (ZMod p)) :=
  rowsFinP p F s m N (unkP n (boundP n s m N)) ++
    rowsInfP p Fs s m N (boundP n s m N) (dqP s m N) (unkP n (boundP n s m N))

/-- `N·D̄` is principal on `C̄`: the rows have a nonzero kernel vector. -/
def solvableNP (n : ℕ) (F Fs : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) : Bool :=
  (Risch.Linear.kernelF (rowsAllP p n F Fs s m N).length (unkP n (boundP n s m N)).length
    (fun i j => ((rowsAllP p n F Fs s m N).getD i []).getD j 0)).any fun v => decide (v ≠ 0)

/-- The lazy search: the least `N ∈ [N₀, N₀ + k)` with `solvableNP`. -/
def ordSearchP (n : ℕ) (F Fs : List (PF p)) (s : WSupp) (m : Mults) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | N, k + 1 => if solvableNP p n F Fs s m N then some N else ordSearchP n F Fs s m (N + 1) k

lemma ordSearchP_some (n : ℕ) (F Fs : List (PF p)) (s : WSupp) (m : Mults) :
    ∀ (k N M : ℕ), ordSearchP p n F Fs s m N k = some M →
      N ≤ M ∧ M < N + k ∧ solvableNP p n F Fs s m M = true := by
  intro k
  induction k with
  | zero => intro N M h; simp [ordSearchP] at h
  | succ k ih =>
    intro N M h
    unfold ordSearchP at h
    split_ifs at h with hs
    · cases h; exact ⟨le_rfl, by omega, hs⟩
    · obtain ⟨h1, h2, h3⟩ := ih (N + 1) M h
      exact ⟨by omega, by omega, h3⟩

lemma ordSearchP_isSome (n : ℕ) (F Fs : List (PF p)) (s : WSupp) (m : Mults) :
    ∀ (k N M : ℕ), N ≤ M → M < N + k → solvableNP p n F Fs s m M = true →
      ∃ M', ordSearchP p n F Fs s m N k = some M' := by
  intro k
  induction k with
  | zero => intro N M h1 h2; omega
  | succ k ih =>
    intro N M h1 h2 hM
    unfold ordSearchP
    split_ifs with hs
    · exact ⟨N, rfl⟩
    · have hNM : N ≠ M := fun h => hs (h ▸ hM)
      exact ih (N + 1) M (by omega) (by omega) hM

end Search

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **P6-D8 `ordRedP`.** The order of `D̄ = red(wdiv s m)` on `C̄`, searched up to `fuel`. -/
def ordRedP (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (fuel : ℕ) : Option ℕ :=
  if h : R.p.Prime then
    haveI : Fact R.p.Prime := ⟨h⟩
    ordSearchP R.p C.n (redListP R.p (C.low.map fun q => oRedP R.p (Risch.AlgC.M2.liftP R q)))
      (redListP R.p (C.atInf.low.map fun q => oRedP R.p (Risch.AlgC.M2.liftP R q)))
      (Risch.AlgC.M2.liftS R s) m 1 fuel
  else none

end Risch.AlgC.M4.P6

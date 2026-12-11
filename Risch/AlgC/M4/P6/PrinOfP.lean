import Risch.AlgC.M4.P6.OrdRedP
import Risch.AlgC.M4.P6.Basis
import Risch.AlgC.M2.RB.PrinKDefs

/-!
# ADR 0062 P6-D10: `prinOfP`, the principal certificate on P

`prinOfP C s m` looks for `a` with `div a = wdiv s m` as `a = u/δ` on the power basis (P6-D10 as signed):
- `δ = Π πₖ^{Aₖ}` (`clearExpK`), so that `δ·a` is integral at the finite places;
- **unknowns** `unkP n M`: the coefficients of `xˡyᵏ`, `k < n`, `k + l ≤ M`, with `M = max(n − 1, deg δ − min(0, min m_∞))`
  (on P, `ord_w(xˡyᵏ) ≥ −(k + l)` at every place at infinity, `e = 1`);
- **finite conditions** `condAllK` (milestone 2's, curve-generic);
- **conditions at infinity** `condInfP`: at each witnessed place at infinity, `ord_w(u*) ≥ M − deg δ + m_w` on
  `C.atInf`, where `u* = t^M·u` has the reflected coordinates `uStarP M u` (`k ↦ t^{M−k}·uₖ(1/t)`);
- a nonzero `kernelF` vector gives `u`; the inverse `u′` (of `δ′·a⁻¹`) is solved over `K` within the bound for `−D`
  (`invOfP`, on `mcPowP`);
- it answers `some pc` only if `checkPrinRest` passes against the zero divisor on `powBK`/`mcPowP` (the self-check).

Every input of the system is computed from the curve, the support and the multiplicities (rule 9c).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open CompPoly Risch Risch.GC Risch.Linear

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- `max(0, max m_∞)`. -/
def maxInfP (m : Mults) : ℤ := m.inf.foldl max 0

/-- The unknowns' bound for `a` with `div a ≥ D`: `max(n − 1, deg δ − min(0, min m_∞))`. -/
def boundPrinP (n dδ : ℕ) (m : Mults) : ℕ := max (n - 1) (((dδ : ℕ) : ℤ) - minInfP m).toNat

/-- The reflected coordinates on `C.atInf`: `k ↦ t^{M−k}·uₖ(1/t)`, so that `u = t^{−M}·u*` (`x = 1/t`, `y = w/t`). -/
def uStarP (n M : ℕ) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun k => recip (lget u k) (M - k)

/-- The conditions at infinity: `ord_w(u*) ≥ M − deg δ + m_w` at every witnessed place at infinity. -/
def condInfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) (u : List (Poly K)) : List K :=
  (s.inf.places.zip m.inf).flatMap fun wm =>
    M2.condVecK C.atInf wm.1 (((M : ℤ) - dδ + wm.2).toNat) (uStarP C.n M u)

/-- **The inverse's coordinates** `u′` (of `δ′·a⁻¹`), solved over `K` on `mcPowP` within `unkP n M′`. -/
def invOfP (C : Curve K) (u : List (Poly K)) (δ δ' : Poly K) (M' : ℕ) : Option (List (Poly K)) :=
  let n := C.n
  let us' := unkP n M'
  let Ps : List (List (Poly K)) := us'.map fun c => prodCoords n (mcPowP C) u (M2.monoUK n c.1 c.2)
  let rhs := lscale (δ * δ') (mcPowP C).one
  let D2 := max (Ps.foldl (fun a P => max a (M2.maxDegK P)) 0) (M2.maxDegK rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) K := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → K := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (M2.combUK n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)

/-- **P6-D10 `prinOfP`.** A principal certificate for `wdiv s m` on P, self-checked. -/
def prinOfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundPrinP n δ.natDegree m
  let us := unkP n M
  let col : ℕ × ℕ → List K := fun c =>
    M2.condAllK C s m (M2.monoUK n c.1 c.2) ++ condInfP C s m M δ.natDegree (M2.monoUK n c.1 c.2)
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfP C u δ δ' (boundPrinP n δ'.natDegree (M1.negM m)) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK n) (mcPowP C) s m (M2.zeroOnK s) pc then some pc else none

/-- **P6-S6, soundness half (raw).** An answer passes the self-check. -/
theorem prinOfP_check (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (pc : PCert K)
    (h : prinOfP C s m = some pc) :
    Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowP C) s m (M2.zeroOnK s) pc = true := by
  unfold prinOfP at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split_ifs at h with hc
      cases h
      exact hc

end Risch.AlgC.M4.P6

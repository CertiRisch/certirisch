import Risch.AlgC.M3.InfCond3
import Risch.AlgC.M2.RB.OrdK

/-!
# ADR 0060 stage S5a: M3-D36 `ordRedK3` and M3-D36b `HintInfK`

Signed off 2026-12-05 (§11q, §11r; §11l option (a), as corrected). `ordRedK`'s search with the loose bound
`n·dq − g·N·min_w m_w` (`ordRed` looks for `f = b/q` with `ord_w f ≥ N·m_w`, the same reading as `prinOf`)
and rows at every place at infinity with `m_w > min m`: milestone 1's `rowsUnram` on the auxiliary curve
`Wᵍ = rev f̄` at `(0, θ̄_w)`, each unknown read as an auxiliary monomial and masked to its piece.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

section Ord

variable (p : ℕ) [Fact p.Prime]

/-- The reversal `t^d·F(1/t)` over `𝔽_p`. -/
def revPF (F : PF p) : PF p :=
  Risch.JacK.ofList ((List.range (F.natDegree + 1)).map fun i => F.coeff (F.natDegree - i))

/-- An integer-valued rational lift of a polynomial over `𝔽_p` (`oRedP p (liftPF a) = a`). -/
def liftPF (a : PF p) : PQ :=
  Risch.JacK.ofList ((List.range (a.natDegree + 1)).map fun i => (((a.coeff i).val : ℕ) : ℚ))

/-- **The loose top weight** `n·dq − g·N·min_w m_w`. -/
def topW3 (n g : ℕ) (s : WSupp) (m : Mults) (N : ℕ) : ℤ :=
  n * (((List.range s.fins.length).map fun i =>
    ((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ)).sum : ℤ) -
    g * N * minInf m.inf

/-- The unknowns under the loose bound. -/
def ordUnknowns3 (n d : ℕ) (s : WSupp) (m : Mults) (N : ℕ) : List (ℕ × ℕ) :=
  let top := topW3 n (Nat.gcd n d) s m N
  (List.range n).flatMap fun (k : ℕ) =>
    if top - (k : ℤ) * d < 0 then [] else
      (List.range ((top - (k : ℤ) * d) / n).toNat.succ).map fun (l : ℕ) => ((k, l) : ℕ × ℕ)

/-- **The rows at the places at infinity** over `𝔽_p`: for each place with `m_w > min m` and each
piece `r < e`, milestone 1's `rowsUnram` on the auxiliary curve `Wᵍ = rev f̄` at `(0, θ̄_w)`, with the
unknown `(k, l)` read as the auxiliary monomial `(k / e, A_r − β·(k / e) − l)` and masked to `k ≡ r`. -/
def rowsInf3 (n : ℕ) (F : PF p) (s : WSupp) (m : Mults) (N dq : ℕ) (U : List (ℕ × ℕ)) :
    List (List (ZMod p)) :=
  let (g, e, β, r') := infArith n F.natDegree
  let mn := minInf m.inf
  let M := ((e * dq : ℕ) - N * mn).toNat
  let Fa := revPF p F
  (s.inf.places.zip m.inf).flatMap fun wm =>
    let w := wm.1
    let c := (N * (wm.2 - mn)).toNat
    let μ := oRedP p w.μ
    let θ := thetaW e r' μ (oRedP p w.cinv) (w.ys.map (oRedP p))
    let wa : PlaceW := { (default : PlaceW) with μ := w.μ, α := 0, e := 1, ys := [liftPF p θ] }
    (List.range e).flatMap fun r =>
      let Ur := U.map fun kl => (kl.1 / e, (M - β * r) / e - β * (kl.1 / e) - kl.2)
      (rowsUnram p g Fa wa (costK e β M c r) Ur).map fun row =>
        (row.zip U).map fun xk => if xk.2.1 % e = r then xk.1 else 0

/-- The system for `N·D` (finite rows as milestone 1's, plus `rowsInf3`). -/
def solvableN3 (C : Curve) (f : PQ) (s : WSupp) (m : Mults) (N : ℕ) : Bool :=
  let U := ordUnknowns3 C.n f.natDegree s m N
  let dq := ((List.range s.fins.length).map fun i =>
    ((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ)).sum
  let R := rowsAll p C.n (oRedP p f) s m N U ++ rowsInf3 p C.n (oRedP p f) s m N dq U
  let A : Matrix (Fin R.length) (Fin U.length) (ZMod p) := fun i j => (R.getD i []).getD j 0
  (Risch.Linear.kernelF R.length U.length A).any fun v => decide (v ≠ 0)

/-- Milestone 1's lazy search on `solvableN3`. -/
def ordSearch3 (C : Curve) (f : PQ) (s : WSupp) (m : Mults) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | N, k + 1 => if solvableN3 p C f s m N then some N else ordSearch3 C f s m (N + 1) k

end Ord

section OrdK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- The lifted place at infinity (also `cinv`, read by `θ_w`). -/
def liftWI (R : Risch.GC.K.DegOnePrime K) (w : Risch.GC.K.PlaceWK K W) : PlaceW :=
  { M2.liftW R w with cinv := M2.liftP R w.cinv }

/-- The lifted support, with the places at infinity's `cinv`. -/
def liftS3 (R : Risch.GC.K.DegOnePrime K) (s : Risch.GC.K.WSuppK K W) : WSupp :=
  ⟨s.fins.map (M2.liftF R), ⟨M2.liftP R s.inf.π, s.inf.places.map (liftWI R), []⟩⟩

/-- **M3-D36 (S5). `ordRedK3`**: `ordRedK`'s body on `ordSearch3` (the loose bound with rows at
infinity). -/
def ordRedK3 (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (fuel : ℕ) : Option ℕ :=
  if h : R.p.Prime then
    haveI : Fact R.p.Prime := ⟨h⟩
    match Risch.GC.K.superF C with
    | none => none
    | some f => ordSearch3 R.p ⟨C.n, []⟩ (M2.liftP R f) (liftS3 R s) m 1 fuel
  else none

/-- **M3-D36b (S5; §11s (b), signed off 2026-12-05).** The hints at infinity read by `θ_w` (`HintK`'s infinity
form): `μ`, `cinv`, `ys[r']` integral at `R`, and `ys[r']` present (`r' < #ys`). -/
def HintInfK (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) : Prop :=
  ∀ w ∈ s.inf.places, Risch.GC.K.polyIntK R w.μ = true ∧ Risch.GC.K.polyIntK R w.cinv = true ∧
    Risch.GC.K.polyIntK R
      (lget w.ys (infArith C.n ((Risch.GC.K.superF C).getD 0).natDegree).2.2.2) = true ∧
    (infArith C.n ((Risch.GC.K.superF C).getD 0).natDegree).2.2.2 < w.ys.length

end OrdK


end Risch.AlgC.M3

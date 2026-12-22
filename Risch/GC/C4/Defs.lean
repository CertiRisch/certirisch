import Risch.GC.C3.HermC
import Risch.GCInt5.Defs
import Risch.AlgC.M4.P4.ResPoly
import Risch.AlgC.M1.ResPolyComp
import Risch.GC.C2.SupportC2
import Risch.GC.C4.Lift
import Risch.GC.C4.LiftFast  -- integrateMCc speed-up D1: @[csimp] liftWN_eq_F (compiled code only)
import Risch.K0.CompatPl

/-!
# ADR 0065 C4a: the residue definitions (D-C4-1, D-C4-2, signed off 2026-12-14)

* **C4-D0 `ofK`**: `PlaceW.toK`'s inverse.
* **C4-D1 `resFinC`**: `R_fin = Res_x(V, det(Z·V′·I − M_A))` (roots `res_P/e_P`, Trager p. 57).
* **C4-D2 `readFinC`, `readInfC`**: GCInt5's readers with the run's quotient series.
* **C4-D3 `resInfC`**: `R_∞ = Πw N(Z − ρ_w/e_w)` over C2's places at `∞`.
* **C4-D4 `resZeroC`, `resRatC`**.

Verbatim from the signed-off draft (`~/scratch/adr65/c4/draft-v1-frozen/Draft.lean`, sha256 `306f041a…`), namespace changed.
Except `readInfC`, changed by the lead's decision (a1) of ADR 0065 §28.21 (2026-12-18): it first lifts its place
witness by C6c-2's Newton steps (`Risch.GC.C4.Lift`), by an amount computed from `R` (a recorded trust-base change).
-/

open CompPoly Risch.GC Risch.GCInt Risch.GC.C2 Risch.GC.C3

namespace Risch.GC.C4


abbrev S := Risch.GC.K.irrQZ
abbrev F := Risch.AlgC.F2.factorSystemNF

/-- `PlaceW.toK`'s inverse (C4-D0). -/
def ofK (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)) : PlaceW :=
  { πIrr := w.πIrr.1, πZ := w.πIrr.2, μ := w.μ, μIrr := w.μIrr.1, μZ := w.μIrr.2, α := w.α, e := w.e, c := w.c,
    cinv := w.cinv, ys := w.ys, M := w.M, z0 := w.z0, dinv := w.dinv, unif := w.unif, resgen := w.resgen }

/-- **C4-D1.** Multiplication by `A = Σ Aₖ bₖ` on `B`: `A·bᵢ = Σⱼ Mᵢⱼ bⱼ` (C1's table). -/
def multMat (c : MaxCert) (n : ℕ) (A : List PQ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    ((List.range n).map fun k => lget A k * m3 c k i j).sum

/-- **C4-D1.** `Res_x(V, det(z·V′·I − M_A))` at a rational `z`. -/
def rFinC (n : ℕ) (c : MaxCert) (r : BElt) (z : ℚ) : ℚ :=
  let M := multMat c n r.c
  let Vp := CPolynomial.derivative r.d
  let N := mdet ((List.range n).map fun i => (List.range n).map fun j =>
    (if i = j then pC z * Vp else 0) - mget M i j) n
  Risch.GC.resGE r.d.coeff N.coeff r.d.natDegree N.natDegree

/-- **C4-D1. The finite residue polynomial** `R_fin`, interpolated at `0..D` (`D = n·deg V`), made monic. -/
def resFinC (n : ℕ) (c : MaxCert) (r : BElt) : PQ :=
  let D := n * r.d.natDegree
  let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
    (fun i => rFinC n c r (i : ℚ))
  pC (p.leadingCoeff)⁻¹ * p

/-- **C4-D2.** The reading at a finite place: GCInt5's `resFinAt` with the run's quotient series `q = num/D̃`. -/
def readFinC (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : Option PQ :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let q := smul' w.μ T num (sinvT w.μ T (den.drop o))
  resFinAt C B R w q

/-- **C4-D2.** The reading at a place over `∞`: GCInt5's `resInfAt` with `q = num/den`, on the witness first lifted
(C6c-2's Newton steps `liftWN`) by `k = (e + e·S + 1 − |ys|)⁺` steps, so that `resInfAt`'s coefficient index
`K = e + e·S` (`S` from `R`'s coordinates at infinity: the pole order of `R·dx` there) lies below `|ys|`
(ADR 0065 §28.21, fix (a1)). The lift keeps `μ, α, e, c` and names the same place. -/
def readInfC (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : Option PQ :=
  let ic := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let wl := Risch.GC.C6c.liftWN C.atInf (Risch.GC.K.PlaceW.toK w)
    (((w.e : ℤ) + w.e * ic.1 + 1 - w.ys.length).toNat)
  let w : PlaceW := { w with ys := wl.ys, M := wl.M, z0 := wl.z0 }
  let As := ic.2
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  resInfAt C B R w (smul' w.μ T num (sinvT w.μ T den))

/-- `N_{ℚ(θ)/ℚ}(z − v)` for `v ∈ ℚ[θ]/(μ)`, at a rational `z`. -/
def normAt (μ v : PQ) (z : ℚ) : ℚ :=
  Risch.GC.resGE μ.coeff (pC z - v).coeff μ.natDegree (pC z - v).natDegree

/-- **C4-D3. The residue polynomial at infinity** `R_∞ = Πw N(Z − ρ_w/e_w)` over C2's places at `∞` (C1's global basis
`Bi` on `C.atInf`), interpolated; `none` if a reading fails or there is no basis. -/
def resInfC (C : Curve) (B : OrderBasis) (R : BElt) : Option PQ :=
  match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bi, mci) => do
    let ws := (fibreC2 F S C.atInf Bi mci pX).places.map ofK
    let zs ← ws.mapM fun w => (readInfC C B R w).map fun v => (w.μ, nred w.μ (pC (1 / (w.e : ℚ)) * v))
    let D := (zs.map fun p => p.1.natDegree).sum
    let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
      (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod)
    pure (pC (p.leadingCoeff)⁻¹ * p)

/-- **C4-D4.** Residue-free: both polynomials are monomials. -/
def resZeroC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) : Bool :=
  Risch.AlgC.M1.isMonoZ (resFinC C.n mc R) && match resInfC C B R with
    | some p => Risch.AlgC.M1.isMonoZ p | none => false

/-- **C4-D4.** Rational residues: every irreducible factor of both polynomials is linear. -/
def resRatC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) : Bool :=
  (Risch.AlgC.factorQ (resFinC C.n mc R)).all (fun fe => fe.1.natDegree == 1) && match resInfC C B R with
    | some p => (Risch.AlgC.factorQ p).all fun fe => fe.1.natDegree == 1 | none => false

/-- `p(z) mod μ`. -/
def evalMod (μ p z : PQ) : PQ :=
  ((List.range (p.natDegree + 1)).reverse.foldl (fun acc k => (acc * z + pC (p.coeff k)) % μ) 0) % μ

end Risch.GC.C4

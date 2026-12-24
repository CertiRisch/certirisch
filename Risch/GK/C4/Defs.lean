import Risch.GK.C3.HermC
import Risch.GK.GCInt5.Defs
import Risch.GC.C4.LiftFast  -- class C speed-up D1: @[csimp] liftWN_eq_F (compiled code only)
import Risch.GC.C6c.PrinFast  -- class C speed-up: @[csimp] prinOfC_eq_F (compiled code only)

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4a: the residue definitions (D-C4-1, D-C4-2, signed off 2026-12-14)

Ported from `Risch/GC/C4/Defs.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

**Group 3:** `ofK` is not needed (the generic readers take `PlaceWK K W` directly); `resInfC`, `resZeroC`,
`resRatC` are not ported here: `resInfC` calls C2's `fibreC2` (group 4's generic `fibreP`).

* **C4-D0 `ofK`**: `PlaceWK.toK`'s inverse.
* **C4-D1 `resFinC`**: `R_fin = Res_x(V, det(Z·V′·I − M_A))` (roots `res_P/e_P`, Trager p. 57).
* **C4-D2 `readFinC`, `readInfC`**: GCInt5's readers with the run's quotient series.
* **C4-D3 `resInfC`**: `R_∞ = Πw N(Z − ρ_w/e_w)` over C2's places at `∞`.
* **C4-D4 `resZeroC`, `resRatC`**.

Verbatim from the signed-off draft (`~/scratch/adr65/c4/draft-v1-frozen/Draft.lean`, sha256 `306f041a…`), namespace changed.
Except `readInfC`, changed by the lead's decision (a1) of ADR 0065 §28.21 (2026-12-18): it first lifts its place
witness by C6c-2's Newton steps (`Risch.GC.C4.Lift`), by an amount computed from `R` (a recorded trust-base change).
-/

open CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2 Risch.GK.C3
open Risch.GC hiding infCoords
open Risch.GC.C3 hiding bE_mem_OC checkDeriv_derivC checkHerm_of_valB coord coord_facts cramer_sum dXL_map den0_ne derivC derivC_E_facts derivC_matId deriv_biv deriv_vvalB detN_ne dvd_of_div_mem eps_deriv eps_deriv_cleared eps_yprime eval₂_eq_aeval_map exists_biv exists_under fold2_facts fold_facts gcd_split hermC hermVw intValuation_eq intValuation_of_mem lcmP lcmP_facts loop_valB mapCoeffs_map_alg mem_iff_dvd mget_derivC mget_nmT monicP nmT order_eps_deriv order_eps_deriv_ge phiB phiB_mem_OC place_facts red_facts shape_of_checkMax tp_monicP trager_identity val_le_one_of_mem val_mul_dB val_ιA_le_one val_ιA_one val_ιA_pi valuation_eq vvalB vvalB_eq vvalB_ladd vvalB_nil vvalB_split wnum yval_wnum ιA_eq

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding evalMod multMat normAt rFinC readFinC readInfC resFinC

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

/-- **C4-D1.** Multiplication by `A = Σ Aₖ bₖ` on `B`: `A·bᵢ = Σⱼ Mᵢⱼ bⱼ` (C1's table). -/
def multMat (c : MaxCert K) (n : ℕ) (A : List (Poly K)) : Mat K :=
  (List.range n).map fun i => (List.range n).map fun j =>
    ((List.range n).map fun k => lget A k * m3 c k i j).sum

/-- **C4-D1.** `Res_x(V, det(z·V′·I − M_A))` at a rational `z`. -/
def rFinC (n : ℕ) (c : MaxCert K) (r : BElt K) (z : K) : K :=
  let M := multMat c n r.c
  let Vp := CPolynomial.derivative r.d
  let N := mdet ((List.range n).map fun i => (List.range n).map fun j =>
    (if i = j then pCK z * Vp else 0) - mget M i j) n
  Risch.GC.resGE r.d.coeff N.coeff r.d.natDegree N.natDegree

/-- **C4-D1. The finite residue polynomial** `R_fin`, interpolated at `0..D` (`D = n·deg V`), made monic. -/
def resFinC (n : ℕ) (c : MaxCert K) (r : BElt K) : (Poly K) :=
  let D := n * r.d.natDegree
  let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : K))
    (fun i => rFinC n c r (i : K))
  pCK (p.leadingCoeff)⁻¹ * p

/-- **C4-D2.** The reading at a finite place: GCInt5's `resFinAt` with the run's quotient series `q = num/D̃`. -/
def readFinC (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) : Option (Poly K) :=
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
def readInfC (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) : Option (Poly K) :=
  let ic := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let wl := Risch.GC.C6c.liftWN C.atInf w
    (((w.e : ℤ) + w.e * ic.1 + 1 - w.ys.length).toNat)
  let w : (PlaceWK K W) := { w with ys := wl.ys, M := wl.M, z0 := wl.z0 }
  let As := ic.2
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powBK (K := K) C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  resInfAt C B R w (smul' w.μ T num (sinvT w.μ T den))

/-- `N_{K(θ)/K}(z − v)` for `v ∈ K[θ]/(μ)`, at a rational `z`. -/
def normAt (μ v : (Poly K)) (z : K) : K :=
  Risch.GC.resGE μ.coeff (pCK z - v).coeff μ.natDegree (pCK z - v).natDegree

/-- `p(z) mod μ`. -/
def evalMod (μ p z : (Poly K)) : (Poly K) :=
  ((List.range (p.natDegree + 1)).reverse.foldl (fun acc k => (acc * z + pCK (p.coeff k)) % μ) 0) % μ

end Risch.GK.C4

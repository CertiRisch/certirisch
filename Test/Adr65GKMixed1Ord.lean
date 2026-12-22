import Risch.GK.C6c5.RBK1Total
import Risch.GC.R2Decide

/-!
# ADR 0065 GK group 4: the mixed branch at genus ≥ 1 — the `√2` coordinate decides (cheap guard, part 2: the order)

On (M1) `(5√2/(x − 3) + 6/(x − 2))·dx/y` over `K = ℚ(√2)` on `y² = x³ − 2` (`Test/Adr65GKMixed1Sqrt2.lean`), the
order step of `rbFactorC1K` at the factor `z² − 6`, computed exactly as the run computes it (the base point of
`C_{Kᵢ}` by `baseSearchK` over `Kᵢ`, `ordAtC` carrying `checkAccept_runK` and `suppFacts_runK`): the `(0, √2)`
coordinate's order at the searched good prime is `9` (the `θ` coordinate's is `3`, the control's `N`), so the run's `N`
is `9`; part 1 guards that `9·D` is not principal. About 125 s interpreted (the base search over `Kᵢ` and the prime
search); the full-run guards are kept in `~/scratch/adr65/s1/grp4/run1/Adr65GKMixed1Slow.lean`, to be promoted once the
run is tuned.
-/

set_option autoImplicit false

namespace Adr65GKMixed1Ord

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField
open Risch.GC.C6c (liftSuppC precNC prinOfC)

def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by decide +kernel
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (Risch.AlgC.zcertOf m2) (by decide +kernel)
abbrev K2 := NF P2
def pK (l : List K2) : Poly K2 := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
/-- `√2`. -/
def r2 : K2 := NF.gen

/-- `y² = x³ − 2` over `K2`. -/
def Cm : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
/-- (M1) `(5√2/(x − 3) + 6/(x − 2))·dx/y`. -/
def M1 : AlgInputK K2 := ⟨Cm, [0, pK [-10 * r2 - 18, 5 * r2 + 6]], pK [6, -5, 1] * pK [-2, 0, 0, 1]⟩
/-- (M2) `6·dx/((x − 2)·y)`. -/
def M2 : AlgInputK K2 := ⟨Cm, [0, pK [6]], pK [-2, 1] * pK [-2, 0, 0, 1]⟩

/-- `rbFactorC1K`'s steps at factor `i` (`resOkC`), on the run's accepted data, verbatim up to the step `k`. -/
def atFactor {α : Type} (dflt : α) (inp : AlgInputK K2) (i : ℕ)
    (k : (B : OrderBasis K2) → (mc : MaxCert K2) → (Bi : OrderBasis K2) → (mci : MaxCert K2) → (δ : List ℤ) →
      (hA : AC.checkAccept inp.C B mc Bi mci δ = true) → 2 ≤ inp.C.n → inp.C.low.length = inp.C.n → inp.den ≠ 0 →
      (w : PresW) → (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (Risch.GK.C6c.remC inp B mc)).getD i 0) w
        = true) → α) : α :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then if hd : inp.den ≠ 0 then
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      if hc : Risch.GK.C6a.resOkC inp.C B mc (Risch.GK.C6c.remC inp B mc) i then
        k B mc Bi mci δ hA hn hl hd _ hc.2
      else dflt
    else dflt
  | _ => dflt
  else dflt else dflt else dflt

/-- Coordinate `c`'s divisor, divided by its scale (`rbFactorC1K`'s `ds`). -/
def dOf (mDs : List Mults) (c : ℕ) : Mults :=
  (fun Δ => Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf Δ) Δ) (mDs.getD c default)

/-- `ordAtC` of coordinate `c` at the run's base point and prime. -/
def ordAt (inp : AlgInputK K2) (i c : ℕ) : Option (Option ℕ) :=
  atFactor none inp i fun B mc Bi mci δ hA hn hl hd w h =>
    haveI := Risch.GK.M2.fact_presField _ w h
    haveI : Fact (Irreducible inp.C.toPolyK) := ⟨Risch.GK.C6c.irr_of_accept hA⟩
    let ι := Risch.GK.M2.presHom _ w h
    haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨Risch.GK.C6c.irr_mapC_of_acceptK ι hA⟩
    let CK := CM.mapC ι inp.C
    match hr : Risch.GK.C6a.resDivCK inp.C B mc (Risch.GK.C6c.remC inp B mc) i w h with
    | none => none
    | some (_, s, mDs) =>
      match hf : R2.finite inp.C.atInf with
      | none => none
      | some _ =>
        let hAK := Risch.GK.C6c.checkAccept_runK ι hA
        let bp := Risch.GK.C6c.baseSearchK CK (Risch.GK.C6c.mapC_shape ι hn hl).1 (Risch.GK.C6c.mapC_shape ι hn hl).2 hAK
        haveI := bp.hw
        haveI : Fact (Irreducible (CM.mapC bp.ι CK).toPolyK) := ⟨Risch.GK.C6c.irr_mapC_of_acceptK bp.ι hAK⟩
        some (Risch.GC.C6c.D5.ordAtC (Risch.GC.K.degOnePrimeNF (presField bp.w)) bp.ι
          (Risch.GK.C4.FDk (presField w)).toIrrCert CK hAK s (Risch.GK.C6c.suppFacts_runK hA hn hl hd i w h hr hf)
          bp.xA bp.yA (Risch.GC.C6c.Srch.aOfY (CM.mapC bp.ι CK) (CM.mapB bp.ι (CM.mapB ι B)) bp.xA bp.yA)
          (Risch.GK.C6c.baseSearchK_spec CK (Risch.GK.C6c.mapC_shape ι hn hl).1 (Risch.GK.C6c.mapC_shape ι hn hl).2
            hAK).1 (dOf mDs c))

-- (M1) factor `z² − 6`: the `(0, √2)` coordinate's order is `9`
#guard ordAt M1 2 1 == some (some 9)

end Adr65GKMixed1Ord

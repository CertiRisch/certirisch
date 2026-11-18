import Risch.GCInt5.Defs

/-!
# ADR 0038 amendment C, C0-D1 and C4-D1: place replacement and precision

The definitions of `notes/decisions/0038-amendment-C-precision.md` (milestone 1, signed off by the
lead, 2026-11-18), verbatim from its Appendix A: a certificate may replace the place witnesses of
fibres of the support (`SRep`, `repFibre`, `repS`); `π` and `sep` stay the support's. The amended
checks (`Risch.G5.Defs`) read the replaced support and check the replaced old fibres
(`checkRepOld`). `precAtLeast` is the precision the completeness statements (C4-S1) speak of.
-/

namespace Risch.G5

open Risch.GC CompPoly

/-- **C0-D1.** A replacement of place witnesses: for each finite fibre of a support (by index)
and for the fibre at infinity, `none` (unchanged) or the new witnesses, in the fibre's order.
`π` and `sep` are not part of it: they stay the support's. -/
structure SRep where
  fin : List (Option (List PlaceW))
  inf : Option (List PlaceW)
deriving Inhabited

/-- **C0-D1.** A fibre with its place witnesses replaced; `π` and `sep` kept. -/
def repFibre (fw : FibreW) : Option (List PlaceW) → FibreW
  | none => fw
  | some ps => ⟨fw.π, ps, fw.sep⟩

/-- **C0-D1.** A support with the replacement applied fibre by fibre (the `i`-th finite fibre
takes `r.fin`'s `i`-th entry; missing entries are `none`). -/
def repS (s : WSupp) (r : SRep) : WSupp :=
  ⟨s.fins.mapIdx fun i fw => repFibre fw (r.fin.getD i none), repFibre s.inf r.inf⟩

/-- **G5-D6 (amended, review L-3).** The old fibres the replacement touches pass `checkFibre`
(finite ones over `B`, the one at infinity over `Bi`). -/
def checkRepOld (C : Curve) (B Bi : OrderBasis) (s : WSupp) (r : SRep) : Bool :=
  ((List.range s.fins.length).all fun i =>
    (r.fin.getD i none).isNone || checkFibre C B (s.fins.getD i default)) &&
  (r.inf.isNone || checkFibre C.atInf Bi s.inf)

/-- **C4-D1.** Every place witness of `s`, finite and at infinity, has at least `N₀` coefficients
of `y`. -/
def precAtLeast (s : WSupp) (N₀ : ℕ) : Bool :=
  s.fins.all (fun fw => fw.places.all fun w => N₀ ≤ w.ys.length) &&
  s.inf.places.all fun w => N₀ ≤ w.ys.length

end Risch.G5

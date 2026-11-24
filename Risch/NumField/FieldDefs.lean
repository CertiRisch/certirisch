import Risch.GC.Defs
import CompPoly.Fields.Extension.Field

/-!
# General number fields: the type `NF P = ℚ[z]/(m)` (ADR 0033, N2: E1–E3, E5)

ADR 0033 (signed off 2026-11-15), Appendix A, verbatim: the parameters `nfParams` (E1), the type
`NF P` (E2, CompPoly's `Ext P` behind a `def`, so `Ext`'s finite-field `Inv` is not found), the
computable inverse `NF.inv` (E3, by CompPoly's `normXgcd`), the gcd-free rational cast and action
`NF.ofRat`, `NF.qsmul` (E4's data; review M-3), the inverse witness `checkInv` (E5) and the bridge
`NF.equivAdjoinRoot` to Mathlib's `AdjoinRoot`. The `Field` instance (E4) and S2a–S2g are in
`Risch/NumField/Field.lean`.
-/

/-! ## N2: the field `ℚ[z]/(m)` (E1–E5) -/

namespace Risch.NumField

open CompPoly CompPoly.Extension Risch.GC

/-- **E1.** The parameters of `ℚ[z]/(m)` for a monic `m` of degree `≥ 2`: its lower
coefficients (the leading `1` is implicit). `q := 0` is read by no statement here: in CompPoly
(`9be21b0`) it is read only by `Ext`'s Fermat `Inv`/`Div` (hidden by `NF`'s `def`) and by
`Cardinality.lean` and `Ext.instField`'s lemmas, all guarded by `[Finite F]`, which fails for `ℚ`
(v2, review L-2; note `Nat.card ℚ = 0`, so `Fact (Nat.card ℚ = q)` alone would not guard them). -/
def nfParams (m : PQ) (h : 2 ≤ m.natDegree) : ExtensionParams ℚ :=
  ⟨m.natDegree, h, Vector.ofFn fun i => m.coeff i, 0⟩

/-- **E2.** The field type: CompPoly's `Ext P` behind a `def`, so that `Ext`'s finite-field `Inv`
(Fermat) is not found. -/
def NF (P : ExtensionParams ℚ) : Type := Ext P

variable {P : ExtensionParams ℚ}

instance : CommRing (NF P) := inferInstanceAs (CommRing (Ext P))
instance : DecidableEq (NF P) := inferInstanceAs (DecidableEq (Ext P))
-- `BEq` and `LawfulBEq` come from `DecidableEq` (core's `instBEqOfDecidableEq`), so generic code and
-- `NF`-level code use one instance (known debt 5, resolved; the lead, 2026-11-23). ADR 0033's E2 had
-- `BEq`/`LawfulBEq` through `Ext P` as well.
instance : Inhabited (NF P) := ⟨0⟩
instance : Nontrivial (NF P) := inferInstanceAs (Nontrivial (Ext P))

/-- The generator `z`. -/
def NF.gen : NF P := (Ext.gen : Ext P)
/-- Coordinates in the power basis. -/
def NF.coord (x : NF P) (i : Fin P.d) : ℚ := Ext.coeff (show Ext P from x) i
/-- The element with coordinates `c`. -/
def NF.ofCoord (c : Fin P.d → ℚ) : NF P := (Ext.ofFn c : Ext P)

/-- `x` as a polynomial of degree `< d`, and the modulus, as CompPoly polynomials. -/
def NF.toCPoly (x : NF P) : PQ := ((List.range P.d).map fun i =>
  pC (if h : i < P.d then x.coord ⟨i, h⟩ else 0) * pX ^ i).sum
def modulusC (P : ExtensionParams ℚ) : PQ :=
  pX ^ P.d + ((List.range P.d).map fun i => pC (P.lowerCoeffNat i) * pX ^ i).sum
def NF.ofCPoly (a : PQ) : NF P :=
  NF.ofCoord fun i => (a % modulusC P).coeff i

/-- **E3.** The inverse: `s` from the normalized extended gcd `s·x + t·m = g`, reduced mod `m`
(`0` when the gcd is not `1`, e.g. at `x = 0`). Computable; used by compiled code only (kernel-side
checks carry inverse witnesses, S2b). -/
def NF.inv (x : NF P) : NF P :=
  let r := CPolynomial.normXgcd x.toCPoly (modulusC P)
  if r.1 == 1 then NF.ofCPoly r.2.1 else 0

instance : Inv (NF P) := ⟨NF.inv⟩
instance : Div (NF P) := ⟨fun x y => x * NF.inv y⟩

/-- **E3 (v2, review L-3).** Every `⁻¹` on `NF P` is `NF.inv` (not `Ext`'s Fermat inverse). -/
theorem inv_eq_NFinv (x : NF P) : x⁻¹ = NF.inv x := rfl

/-- **E4 (v2, review M-3).** The rational cast and the rational action, coordinatewise: no
division in `NF P`, so no `normXgcd` (kernel-side checks compute no gcd). -/
def NF.ofRat (q : ℚ) : NF P := NF.ofCoord fun i => if (i : ℕ) = 0 then q else 0
def NF.qsmul (q : ℚ) (x : NF P) : NF P := NF.ofCoord fun i => q * x.coord i

/-- **E5.** The checked-inverse witness: `y` is accepted as `x⁻¹` when `x·y = 1`. -/
def checkInv (x y : NF P) : Bool := x * y == 1

/-- The bridge to Mathlib (CompPoly's `ringEquivQuot`). -/
noncomputable def NF.equivAdjoinRoot (P : ExtensionParams ℚ) : NF P ≃+* AdjoinRoot P.poly :=
  Ext.ringEquivQuot P

end Risch.NumField

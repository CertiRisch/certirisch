
import Risch.GK.C6c7.Run
import Risch.NumField.Field

/-! # Test support for S-K3 (ADR 0065 §28.54): the shared helpers of `Test/Adr65GKDK2*.lean`

Untrusted test support, not used by any proof: the fields `ℚ(√2)` and `ℚ(i)` as `NF P`, coefficient lists, an
answer's kind, data and refusal reason, and the route flags the run reads (`routeK`). In `Risch/` only because `Test/`
files cannot import each other (lead, 2026-12-22: one shared helper module for the S-K3 files).
-/

set_option autoImplicit false

namespace Risch.GK.C6c7.T

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField

def q (cs : List ℚ) : PQ := ofList cs
/-- `ℚ(√2) = NF (z² − 2)`. -/
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by decide +kernel
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (Risch.AlgC.zcertOf m2) (by decide +kernel)
abbrev K2 := NF P2
/-- `ℚ(i) = NF (z² + 1)`. -/
def mi : PQ := q [1, 0, 1]
theorem mid : 2 ≤ mi.natDegree := by decide +kernel
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid (Risch.AlgC.zcertOf mi) (by decide +kernel)
abbrev Ki := NF Pi

def pK {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (l : List (NF P)) : Poly (NF P) :=
  ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
/-- `√2`, `i`. -/
def r2 : K2 := NF.gen
def ii : Ki := NF.gen
def cK {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (x : NF P) : List ℚ := (List.finRange P.d).map (NF.coord x)
def pqK {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (p : Poly (NF P)) : List (List ℚ) :=
  (List.range (p.natDegree + 1)).map fun i => cK (p.coeff i)
def pqQ (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- An answer's kind: `0` integral, `1` notElementary, `2` refused. -/
def kindK {K : Type} [Field K] {inp : AlgInputK K} : AlgResult2K K inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2
def kindQ {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2

/-- An `integral` answer over `NF P` as data: `v`, and per block `(μ, [(c, (num, den))])`. -/
def outK {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] {inp : AlgInputK (NF P)} : AlgResult2K (NF P) inp →
    Option (List (List (List (List ℚ))) × List (List (List ℚ) × List (List (List ℚ) ×
      (List (List (List (List ℚ))) × List (List (List ℚ))))))
  | .integral a => some (a.v.num.map (·.map pqK), a.blocks.map fun b => (pqK b.1, b.2.map fun cu =>
      (pqK cu.1, (cu.2.num.map (·.map pqK), cu.2.den.map pqK))))
  | _ => none
/-- The same over ℚ. -/
def outQ {inp : AlgInput} : AlgResult2 inp →
    Option (List (List (List ℚ)) × List (List ℚ × List (List ℚ × (List (List (List ℚ)) × List (List ℚ)))))
  | .integral a => some (a.v.num.map (·.map pqQ), a.blocks.map fun b => (pqQ b.1, b.2.map fun cu =>
      (pqQ cu.1, (cu.2.num.map (·.map pqQ), cu.2.den.map pqQ))))
  | _ => none

/-- The route flags the run reads: `(checkAccept, genus, resZeroC, resRatC)`; with `genusMCK`, they name the branch:
`resZeroC` ↦ C4b, else `resRatC` ↦ the rational branch, else the root-block branch, at genus `0` or `≥ 1`. -/
def routeK {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] (inp : AlgInputK K) :
    Option (Bool × ℕ × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    let r := Risch.GK.C6c.remC inp B mc
    some (AC.checkAccept inp.C B mc Bi mci δ, Risch.GC.C5c.genusC δ, Risch.GK.C4.resZeroC inp.C B mc r,
      Risch.GK.C4.resRatC inp.C B mc r)
  | _ => none

def X : PQ := CPolynomial.X

/-- A refusal's reason (`none` for an answer). -/
def whyK {K : Type} [Field K] {inp : AlgInputK K} : AlgResult2K K inp → Option AlgRefuse
  | .refused w => some w
  | _ => none
def whyQ {inp : AlgInput} : AlgResult2 inp → Option AlgRefuse
  | .refused w => some w
  | _ => none

/-- The acceptance check on `absIrrDecide`'s own certificate (`false` if not accepted). -/
def accK {K : Type} [Field K] [DecidableEq K] (C : Curve K) : Bool := match R2.absIrrDecide C with
  | .accept B mc Bi mci δ => AC.checkAccept C B mc Bi mci δ
  | _ => false

/-- Forgery (control): `absIrrDecide`'s certificate with `δ₁ := 0` (`true` if not accepted). -/
def accBadδK {K : Type} [Field K] [DecidableEq K] (C : Curve K) : Bool := match R2.absIrrDecide C with
  | .accept B mc Bi mci δ => AC.checkAccept C B mc Bi mci (δ.set 1 0)
  | _ => true

/-- Forgery (control): `absIrrDecide`'s certificate with `δ₁` raised by one, so the conditions `δ₀ = 0`, `δᵢ ≥ 1` still
hold and only the relation `Bi = z^δ·B` can reject it (`true` if not accepted). (The finite basis given as the basis at
infinity is no forgery on `y² = x` or `y² = x³ − 2`: there the two bases coincide.) -/
def accBadδ1K {K : Type} [Field K] [DecidableEq K] (C : Curve K) : Bool := match R2.absIrrDecide C with
  | .accept B mc Bi mci δ => AC.checkAccept C B mc Bi mci (δ.set 1 (δ.getD 1 0 + 1))
  | _ => true

end Risch.GK.C6c7.T

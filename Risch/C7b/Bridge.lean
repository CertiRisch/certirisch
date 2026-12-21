import Risch.C7b.Defs
import Risch.C7b.Front
import Risch.C7b.Check
/-!
# ADR 0065 C7b: the bridge and the transfer theorem (S5, S6, S7)

Statements signed off as draft v1.1 (ADR 0065 §28.41, §28.42), copied verbatim from
`~/scratch/adr65/c7b/d1/stmt/Draft.v1.1.lean`.
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

section Statements

variable {L : Type} [Field L] [Differential L]

local notation "τ" => CPolynomial.toPoly

/-- **C7b-S5 (the bridge; `bridge3`'s analogue).** For the problem computed from `e` and an input passing the
check, a `D`-stable `K = C(x, w) ⊆ L` carries a realization whose integrand is `e`'s value, and an elementary
integral over `L` is one over `K` (`L ⊇ K` by the `rᵢ`, algebraic over `K`, then the steps). -/
theorem bridgeM (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1) (e : Expr)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) → HasElementaryIntegralAnyConstants K R.gVal) := by
  sorry

/-- **C7b-S6 (any run sound in every realization reads as an answer about `e`).** C7a's `Reads`, unchanged. -/
theorem readsM_of_sound (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) (r : AlgResult2 inp)
    (hr : ∀ (Ck L' : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L'] [Differential L'] [Algebra Ck L']
      [CharZero L'] (R : AlgReal inp Ck L'), r.Holds R) :
    Risch.C7a.Reads C S X e r := by
  sorry

/-- **C7b-S7 (the transfer theorem, several radicals).** The run's answer on the checked input is an answer about
`e`. -/
theorem integrateMC_readsM (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) :
    Risch.C7a.Reads C S X e (Risch.GC.C6c7.integrateMC inp) := by
  sorry

end Statements

end Risch.C7b

import Risch.C7a.Bridge
import Risch.C7a.Run

/-!
# ADR 0065 C7a-S1′ and C7a-S1: the transfer theorem for form 3

S1′ `reads_of_sound`: any answer that holds in every realization reads as an answer about `e` (so M3, M4 and the
genus-0 run can each be tried with its own time budget: whichever answers, its answer reads). S1 `runC7a_reads` is
its corollary for the sequential run (C7a-S2).
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7a

open Risch Risch.Build Risch.Route Risch.AlgC Risch.AlgC.M2

/-- **C7a-S1′ (any run sound in every realization reads as an answer about `e`).** So each run (M3, M4, the genus-0
run) can be tried with its own time budget (review point 4): whichever answers, its answer reads. From S0. -/
theorem reads_of_sound {L : Type} [Field L] [Differential L] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] [CharZero L] (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (inp : AlgInput) (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) (r : AlgResult2 inp)
    (hr : ∀ (Ck L' : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L'] [Differential L'] [Algebra Ck L']
      [CharZero L'] (R : AlgReal inp Ck L'), r.Holds R) :
    Reads C S X e r := by
  obtain ⟨K, hK, R, hval, hdesc⟩ := bridge3 C hconst hC S X hX e hgen hdef p hp inp hi hs
  let _ : Differential K := restrictDifferential K hK
  cases r with
  | integral a => exact ⟨⟨K, hK, R, hval⟩, hr⟩
  | notElementary =>
    intro h
    exact hr C K R (hdesc h)
  | refused why => trivial

/-- **C7a-S1 (the transfer theorem, form 3).** Under `routeExpr6_sound`'s hypotheses, for the input computed from `e`
and passing the source check, the run's answer is an answer about `e`. -/
theorem runC7a_reads {L : Type} [Field L] [Differential L] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] [CharZero L] (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (inp : AlgInput) (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) :
    Reads C S X e (runC7a inp) :=
  reads_of_sound C e hconst hC S X hX hgen hdef p hp inp hi hs (runC7a inp)
    fun Ck L' _ _ _ _ _ _ _ R => runC7a_sound inp Ck L' R

end Risch.C7a

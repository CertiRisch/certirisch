import Risch.Roots.FQ.Lucky

/-!
# ADR 0059 Part F: `FQ k`'s root finder (R-D14, R-D15; R-S6)

The slow path (`rootsSq`: a lucky point by `Nat.find` over R-S5), and `rootsFQ`: the fast path's
candidates if it finds a lucky point for `g`, else the slow path over Yun's factors; every candidate
verified (R-S6, sound for every representative). `rootFinderFQ rep` is the finder the producer takes.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

section FQ
variable {k : ℕ}

/-- **R-D14. The roots of one squarefree `S`** (the slow path): clear, a lucky point by `Nat.find`
over R-S5's existence, then `liftAt`. -/
def rootsSq (rep : Risch.TB.FQRep) (S : Poly (FQ k)) : List (FQ k) :=
  match repsOf rep S with
  | none => []
  | some ps =>
    if h : GoodB S ps then liftAt (clearQ ps) (pt (k + 1) (Nat.find (exists_lucky S ps h))) else []

/-- **R-D15. `FQ k`'s roots:** the fast path's candidates if it finds a lucky point for `g`;
otherwise, over the squarefree factorization of `g` (`squarefreeFactor`, validated Yun, complete over
a field of characteristic 0), each factor's candidates. Kept only if `g(r) = 0` (decided in `FQ k`),
without duplicates. -/
def rootsFQ (rep : Risch.TB.FQRep) (g : Poly (FQ k)) : List (FQ k) :=
  if g = 0 then [] else
  let cands : List (FQ k) :=
    match (repsOf rep g).bind fun ps => (fastPoint (clearQ ps)).map fun a => liftAt (clearQ ps) a with
    | some l => l
    | none =>
      match Poly.squarefreeFactor g with
      | none => []
      | some l => l.flatMap (rootsSq rep)
  (cands.filter fun r => decide (g.eval r = 0)).dedup

/-- **R-S6 (proved). Soundness, for every representative:** every candidate is verified. -/
theorem rootsFQ_sound (rep : Risch.TB.FQRep) (g : Poly (FQ k)) (r : FQ k)
    (h : r ∈ rootsFQ rep g) : (CPolynomial.toPoly g).eval r = 0 := by
  unfold rootsFQ at h
  split at h
  · exact absurd h List.not_mem_nil
  · rw [List.mem_dedup, List.mem_filter, decide_eq_true_iff, CPolynomial.eval_toPoly] at h
    exact h.2

/-- **R-D15. `FQ k`'s finder, for any representative** (sound: R-S6). -/
def rootFinderFQ (rep : Risch.TB.FQRep) : RootFinder (FQ k) :=
  ⟨rootsFQ rep, rootsFQ_sound rep, fun g => by
    unfold rootsFQ; split
    · exact List.nodup_nil
    · exact List.nodup_dedup _⟩

end FQ

end Risch.Roots

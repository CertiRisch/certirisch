import Risch.BuildK.Check

/-!
# ADR 0018, S2: the builder's visiting order over `K` (K15)

**K15 `buildK_rep_order`**: a representation built by `buildK` visits exactly `visitOrderK e`,
in that order. The proof reads `buildK.go`: each step appends the visited position to the
accumulator and drops it from the list still to visit (ADR 0008's `build_rep_order`, whose
proof went through the full `build_spec`; only its order part is needed here).
-/

set_option linter.unusedSectionVars false

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- The builder's loop keeps `acc ++ ps` fixed (positions only). -/
theorem buildK_go_rep (sub : List (ExprK K)) :
    ∀ (ps : List ℕ) (s : St K) (acc : List (ℕ × Ann)) (c : RepCertK),
      buildK.go sub ps s acc = .rep c → c.visit.map Prod.fst = acc.map Prod.fst ++ ps
  | [], s, acc, c, h => by
    simp only [buildK.go, BuildOut.rep.injEq] at h
    subst h; simp
  | p :: ps, s, acc, c, h => by
    simp only [buildK.go] at h
    split at h
    · cases h
    · cases h
    · split at h
      · rw [buildK_go_rep sub ps _ _ c h]; simp
      · cases h

/-- **K15 (ADR 0018, signed off 2026-11-11).** Body equation of the builder over `K`: a
representation built by `buildK` visits exactly `visitOrderK e`, in that order. -/
theorem buildK_rep_order (e : ExprK K) (c : RepCertK) (hb : buildK e = .rep c) :
    c.visit.map Prod.fst = visitOrderK e := by
  have := buildK_go_rep e.subterms _ St.init [] c hb
  simpa using this

end Risch.M2I

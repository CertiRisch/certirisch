import Risch.G5.Defs
import Risch.GC.Div.Bridge
import Risch.GC.Places.Ideal
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Risch.GC.Div.G3b

/-! Moved verbatim from `Risch.G5.NormWdiv` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain UniqueFactorizationMonoid CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- A sum over `zip` of equal-length lists as a sum over `Fin`. -/
lemma sum_zip_fin {α β : Type*} (g : α × β → ℤ) :
    ∀ (l : List α) (ms : List β) (h : ms.length = l.length),
      ((l.zip ms).map g).sum = ∑ i : Fin l.length, g (l[i], ms[i]'(by rw [h]; exact i.2))
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: l, b :: ms, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons,
      sum_zip_fin g l ms (by simpa using h)]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) =>
      g ((a :: l)[i], (b :: ms)[i]'(by rw [h]; exact i.2)))).symm

end Risch.G5

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain UniqueFactorizationMonoid CompPoly

end Risch.G5

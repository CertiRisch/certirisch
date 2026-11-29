import Risch.G5.Defs
import Risch.G5.K.TaylorPrefix
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 G5b: Taylor rows do not depend on the truncation

`taylorRow n f x_A y_A K` lists the first `K` Taylor coefficients; its entries below `K` agree with
those of `taylorRow … K'` for `K ≤ K'` (`Risch.G5.K.sget_taylorRow_monoK`). So the `d` columns that `checkK5`
reads are the first `d` columns of the `g × g` matrix in `nonWeier5`.
-/

namespace Risch.G5

open Risch.GC CompPoly

/-- Lists that agree below `K`. -/
def AgreeBelow (K : ℕ) (a b : List ℚ) : Prop := ∀ k < K, sget a k = sget b k

/-! ### `powSer` as an unconditional recursion -/

/-- One step of `powSer`'s recursion (the new coefficient `s_{k+1}`). -/
def psStep (α : ℚ) (F : List ℚ) (s : List ℚ) (k : ℕ) : List ℚ :=
  s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
    (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)]

/-- `m` unconditional steps. -/
def psIter (α : ℚ) (F : List ℚ) (m : ℕ) : List ℚ := (List.range m).foldl (psStep α F) [1]

private lemma foldl_congr {β γ : Type*} (f g : β → γ → β) :
    ∀ (l : List γ) (b : β), (∀ x ∈ l, ∀ y, f y x = g y x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self b]
    exact foldl_congr f g l _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Every row of `taylorM … K` has `K` entries. -/
lemma length_taylorRow (n : ℕ) (f : PQ) (xA yA : ℚ) (K : ℕ) (ij : ℕ × ℕ) :
    (taylorRow n f xA yA K ij).length = K :=
  Risch.G5.K.length_taylorRowK n f xA yA K ij

end Risch.G5

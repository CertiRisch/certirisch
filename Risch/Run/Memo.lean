import Risch.Lint.DroppedHyp
/-!
# A function on `Fin m`, read from an array evaluated once per index

Compiled Lean does not cache calls of a closure, so a loop that builds each level's coefficient
function `Fin m → α` from the previous level's evaluates the earlier levels again at every call:
the work multiplies level by level (known debt 53: `∫ log(x)/xⁿ` grew about fourfold per unit of
`n` through `Risch.Run.stepsWit`). The fix binds each level's values to an array in the loop
itself, `let a := Array.ofFn f`, and reads it back through `arrFn a (Array.size_ofFn)`, which is
equal to `f` (`arrFn_ofFn`). Loops use this through `@[csimp]` lemmas, so their definitions and
proofs are unchanged and no trust is added.

**Why the array is bound by the caller.** A first version, `memoFn f := let a := Array.ofFn f;
fun i => a[i]`, did not work: the compiler merges the trailing `fun i` into the definition's
parameters, so `memoFn f` is a partial application and `Array.ofFn f` is rebuilt at every lookup
(seen in the generated C, 2026-12-19). Here the array is an argument, computed before the partial
application is formed.
-/

namespace Risch.Run

/-- The function read from an array of size `m`. -/
def arrFn {α : Type _} {m : Nat} (a : Array α) (h : a.size = m) : Fin m → α :=
  fun i => a[i.1]'(h ▸ i.2)

@[simp] theorem arrFn_ofFn {α : Type _} {m : Nat} (f : Fin m → α) (h : (Array.ofFn f).size = m) :
    arrFn (Array.ofFn f) h = f := by
  funext i; simp [arrFn]

end Risch.Run

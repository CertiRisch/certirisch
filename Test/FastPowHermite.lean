import Risch.Monomial.HermiteReduce

/-!
# fastpow F4: `hinner` with its Bézout pair computed once (the lead, 2026-12-22)

`Risch.Poly.hinner_eq_hinnerF` (`@[csimp]`) makes compiled code compute `bezout (U·DV) V` once per `hinner` call
instead of once per step. The reference here is a verbatim copy of `hinner`'s and `hstep`'s bodies (`hinnerOld`,
`hstepOld`), compiled in this file without the theorem; the samples run over `ℚ` with a computable zero derivation
(`t` a monomial over the constants, `Dt = η`), for several `η`, `U`, `V`, `A` and `m = 0, …, 4`, comparing
representatives (numerator and denominator of the fraction part, and the remainder). Controls: the Bézout pair's
components swapped, and the pair of `(V, U·DV)` instead of `(U·DV, V)`, each differ on some sample.
-/

namespace Risch.Test.FastPowHermite

open Risch CompPoly CPolynomial Poly

/-- A computable zero derivation on `ℚ` (the project's scoped instance is noncomputable). -/
def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

instance : Differential ℚ := ⟨zeroDer⟩

def P (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray

/-- Verbatim copy of `hstep`'s body. -/
def hstepOld (η A U V : Poly ℚ) (m : ℕ) : Poly ℚ × Poly ℚ :=
  let ab := bezout (U * polyDM η V) V
  let c : ℚ := (-(m : ℚ))⁻¹
  let B₀ := C c * (ab.1 * A)
  let q := B₀ / V
  let B := B₀ - q * V
  let Cc := ab.2 * A + C (-(m : ℚ)) * q * U * polyDM η V
  (B, Cc - U * polyDM η B)

/-- Verbatim copy of `hinner`'s body (over `hstepOld`). -/
def hinnerOld (η U V : Poly ℚ) : ℕ → Poly ℚ → RatFn ℚ × Poly ℚ
  | 0, A => (0, A)
  | m + 1, A =>
    let BA := hstepOld η A U V (m + 1)
    let r := hinnerOld η U V m BA.2
    (fracPow BA.1 V (m + 1) + r.1, r.2)

/-- Verbatim copy of `hlist`'s body (over `hinnerOld`). -/
def hlistOld (η : Poly ℚ) : Poly ℚ → List (Poly ℚ × ℕ) → Poly ℚ → RatFn ℚ × Poly ℚ
  | _, [], A => (0, A)
  | W, p :: ps, A =>
    let r₁ := hinnerOld η (W * denP ps) p.1 (p.2 - 1) A
    let r₂ := hlistOld η (W * p.1) ps r₁.2
    (r₁.1 + r₂.1, r₂.2)

/-- A wrong version: `hinnerB` with a given (wrong) pair. -/
def hinnerCtl (ab : Poly ℚ × Poly ℚ) (η U V : Poly ℚ) (m : ℕ) (A : Poly ℚ) : RatFn ℚ × Poly ℚ :=
  hinnerB ab η U V m A

def same (x y : RatFn ℚ × Poly ℚ) : Bool :=
  x.1.num == y.1.num && x.1.den == y.1.den && x.2 == y.2

/-- Samples `(η, U, V, A)`: `V` squarefree and coprime to `U·DV` where needed (Hermite's call shape), plus
off-shape ones (`V` not squarefree, `U = 0`) for call-site generality. -/
def cases : List (Poly ℚ × Poly ℚ × Poly ℚ × Poly ℚ) :=
  [ (P [1], P [1], P [1, 0, 1], P [3, -1, 2]),               -- Dt = 1, V = 1 + t²
    (P [0, 1], P [2, 1], P [-2, 0, 1], P [1, 1, 1, 1]),       -- Dt = t (exp-like), V = t² − 2
    (P [1, 0, 1], P [1, -1], P [1, 1, 0, 1], P [0, 5, 0, -1, 2]), -- Dt = 1 + t² (tan-like)
    (P [1], P [1], P [1, 2, 1], P [1, 0, 1]),                  -- V = (1 + t)², not squarefree
    (P [1], P [0], P [1, 0, 1], P [1]) ]                       -- U = 0

def ms : List ℕ := List.range 5

#guard cases.all fun (η, U, V, A) => ms.all fun m => same (hinner η U V m A) (hinnerOld η U V m A)
-- through `hlist`, `hinner`'s caller in the library
#guard cases.all fun (η, U, V, A) =>
  let ps := [(V, 3), (P [3, 1], 2)]
  same (hlist η U ps A) (hlistOld η U ps A)
-- non-vacuous: some fraction parts are nonzero
#guard cases.any fun (η, U, V, A) => !(hinnerOld η U V 3 A).1.num.val.isEmpty

/-! ### Controls -/
#guard !(cases.all fun (η, U, V, A) => ms.all fun m =>
  same (hinnerCtl ((bezout (U * polyDM η V) V).2, (bezout (U * polyDM η V) V).1) η U V m A)
    (hinnerOld η U V m A))
#guard !(cases.all fun (η, U, V, A) => ms.all fun m =>
  same (hinnerCtl (bezout V (U * polyDM η V)) η U V m A) (hinnerOld η U V m A))

end Risch.Test.FastPowHermite

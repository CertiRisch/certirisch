import Risch.AlgC.M4.ClassPBRows
import Risch.AlgC.M4.GoodRed

/-!
# ADR 0062 `classPB_iff`

`classPB C = true ↔ ClassP C` (M4-S0b): the shape, H2 (`gcd(F_n(1, Y), F_n′(1, Y)) = 1` iff `F_n(1, Y)` separable),
smoothness at infinity (from H2), and affine smoothness over `ℚ̄` iff the monic gcd of the `n × n` minors of
`smoothRows` is `1` (`ClassPBCore`: (A) a singular point kills every minor at its `x`; (B), (C) a common zero `ξ`
of the minors gives a singular point over `x = ξ`).
-/

open Polynomial Risch.GC Risch.GC.K CompPoly

namespace Risch.AlgC.M4.PB

/-! ### The gcd fold -/

section Fold

variable {α : Type*} (m : α → PQ)

theorem fold_dvd : ∀ (l : List α) (g : PQ),
    CPolynomial.toPoly (l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) g) ∣ CPolynomial.toPoly g ∧
      ∀ S ∈ l, CPolynomial.toPoly (l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) g) ∣ CPolynomial.toPoly (m S) := by
  intro l
  induction l with
  | nil => intro g; simp
  | cons S l ih =>
    intro g
    obtain ⟨h1, h2⟩ := ih (CPolynomial.gcdMonic g (m S))
    rw [List.foldl_cons]
    rw [CPolynomial.gcdMonic_toPoly_eq_normalize_gcd] at h1
    refine ⟨h1.trans ((normalize_dvd_iff).2 (EuclideanDomain.gcd_dvd_left _ _)), fun S' hS' => ?_⟩
    rcases List.mem_cons.1 hS' with rfl | h
    · exact h1.trans ((normalize_dvd_iff).2 (EuclideanDomain.gcd_dvd_right _ _))
    · exact h2 S' h

theorem fold_eval {L : Type*} [CommRing L] (φ : ℚ[X] →+* L) : ∀ (l : List α) (g : PQ),
    φ (CPolynomial.toPoly g) = 0 → (∀ S ∈ l, φ (CPolynomial.toPoly (m S)) = 0) →
      φ (CPolynomial.toPoly (l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) g)) = 0 := by
  intro l
  induction l with
  | nil => intro g hg _; simpa using hg
  | cons S l ih =>
    intro g hg hl
    rw [List.foldl_cons]
    refine ih _ ?_ fun S' hS' => hl S' (List.mem_cons_of_mem _ hS')
    rw [CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, normalize_apply, map_mul,
      EuclideanDomain.gcd_eq_gcd_ab, map_add, map_mul, map_mul, hg, hl S (List.mem_cons_self ..)]
    ring

end Fold

/-! ### The rows at `x = ξ` -/

section Eval

variable {L : Type} [Field L] [Algebra ℚ L] (C : Curve)

/-- `q ↦ q(ξ)`. -/
noncomputable abbrev evξ (ξ : L) : ℚ[X] →+* L := eval₂RingHom (algebraMap ℚ L) ξ

/-- The `(k, t)` entry of `smoothRows` at `x = ξ`. -/
noncomputable def rowAt (ξ : L) (k t : ℕ) : L := evξ ξ (CPolynomial.toPoly (lget ((smoothRows C).getD k []) t))

theorem rowAt_eq (hv : C.low.length = C.n) (ξ : L) (k t : ℕ) (hk : k < 2 * C.n) :
    rowAt C ξ k t = ((X ^ (k / 2) * (if k % 2 = 0 then (dXL C.toPoly).map (evξ ξ) else
      (derivative C.toPoly).map (evξ ξ))) %ₘ C.toPoly.map (evξ ξ)).coeff t := by
  rw [rowAt, ← Risch.GC.K.coeff_toPolyY, toPolyY_row C hv k hk, ← coeff_map,
    map_modByMonic _ (Risch.GC.K.toPoly_monic C), Polynomial.map_mul, Polynomial.map_pow, map_X]
  split_ifs <;> rfl

/-- A minor of `smoothRows`, at `x = ξ`. -/
theorem minor_eval (ξ : L) (S : List ℕ) (hS : S.length = C.n) :
    evξ ξ (CPolynomial.toPoly (mdet (S.map fun r => (smoothRows C).getD r []) C.n)) =
      (Matrix.of fun i j : Fin C.n => rowAt C ξ (S.getD i 0) j).det := by
  rw [Risch.GC.K.toPoly_mdet, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Risch.GC.K.toMat, Matrix.of_apply, rowAt, mget, lget]
  have hi : (i : ℕ) < S.length := by rw [hS]; exact i.2
  have h1 : (S.map fun r => (smoothRows C).getD r []).getD i [] = (smoothRows C).getD (S.getD i 0) [] := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
      List.getD_eq_getElem S 0 hi]
  rw [h1]

end Eval

end Risch.AlgC.M4.PB

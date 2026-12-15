import Risch.GC.C5b.TabAlg
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.StdBasis

/-!
# ADR 0065 C5b-2: linear algebra on a table algebra (amendment B, B-A's setting)

`TabAlg 𝒯` is an `S`-algebra, free on the coordinate vectors `e_j`. Multiplication by `u` has the matrix
`mulMat u` (`(m, j) ↦ coord (u·e_j) m`), so `lmul`'s characteristic polynomial is `(mulMat u).charpoly`
(Cayley–Hamilton: `χ_u(u) = 0`), and it commutes with base change along any ring homomorphism.
-/

open Finset Polynomial

namespace Risch.GC.C5b.TabAlg

variable {S S' : Type*} [CommRing S] [CommRing S'] {n : ℕ} {𝒯 : Table S n}

instance : Module S (TabAlg 𝒯) := inferInstanceAs (Module S (Fin n → S))

@[simp] theorem coord_smul (r : S) (u : TabAlg 𝒯) (m : Fin n) : coord (r • u) m = r * coord u m := rfl

theorem smul_mul' (r : S) (u v : TabAlg 𝒯) : r • u * v = r • (u * v) := by
  ext m
  simp only [coord_mul, coord_smul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem mul_smul' (r : S) (u v : TabAlg 𝒯) : u * r • v = r • (u * v) := by
  ext m
  simp only [coord_mul, coord_smul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

instance : Algebra S (TabAlg 𝒯) := Algebra.ofModule smul_mul' mul_smul'

/-- Coordinates, as a linear equivalence. -/
def equivPi : TabAlg 𝒯 ≃ₗ[S] (Fin n → S) := LinearEquiv.refl S (Fin n → S)

/-- The coordinate basis `e_j`. -/
noncomputable def basis : Module.Basis (Fin n) S (TabAlg 𝒯) := (Pi.basisFun S (Fin n)).map equivPi.symm

instance : Module.Free S (TabAlg 𝒯) := Module.Free.of_basis basis
instance : Module.Finite S (TabAlg 𝒯) := Module.Finite.of_basis basis

theorem coord_basis (j m : Fin n) : coord (basis j : TabAlg 𝒯) m = if m = j then 1 else 0 := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (Pi.single j (1 : S) : Fin n → S) m = _
  simp [Pi.single_apply]

theorem basis_repr (u : TabAlg 𝒯) (m : Fin n) : basis.repr u m = coord u m := rfl

/-- The matrix of multiplication by `u`. -/
def mulMat (u : TabAlg 𝒯) : Matrix (Fin n) (Fin n) S := fun m j => ∑ i, coord u i * 𝒯.T i j m

theorem mulMat_apply (u : TabAlg 𝒯) (m j : Fin n) : mulMat u m j = ∑ i, coord u i * 𝒯.T i j m := rfl

theorem coord_mul_basis (u : TabAlg 𝒯) (m j : Fin n) : coord (u * basis j) m = mulMat u m j := by
  rw [mulMat, coord_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [coord_basis, hk]) (by simp), coord_basis]
  simp

theorem toMatrix_lmul (u : TabAlg 𝒯) : LinearMap.toMatrix basis basis (Algebra.lmul S (TabAlg 𝒯) u) = mulMat u := by
  ext m j
  rw [LinearMap.toMatrix_apply, basis_repr]
  exact coord_mul_basis u m j

theorem charpoly_lmul (u : TabAlg 𝒯) : (Algebra.lmul S (TabAlg 𝒯) u).charpoly = (mulMat u).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ basis, toMatrix_lmul]

/-- **Cayley–Hamilton** in a table algebra. -/
theorem aeval_charpoly (u : TabAlg 𝒯) : aeval u (mulMat u).charpoly = 0 := by
  rw [← charpoly_lmul]; exact Algebra.aeval_self_charpoly_lmul u

/-- Base change of the multiplication matrix. -/
theorem mulMat_map (f : S →+* S') (u : TabAlg 𝒯) : mulMat (map f u) = (mulMat u).map f := by
  ext m j
  rw [mulMat_apply, Matrix.map_apply, mulMat_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, coord_map]; rfl

/-- Base change of the characteristic polynomial. -/
theorem charpoly_map' (f : S →+* S') (u : TabAlg 𝒯) : (mulMat (map f u)).charpoly = (mulMat u).charpoly.map f := by
  rw [mulMat_map, Matrix.charpoly_map]

end Risch.GC.C5b.TabAlg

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

namespace Risch.GC.C5b.TabAlg

variable {S S' : Type*} [CommRing S] [CommRing S'] {n : ℕ}

/-- **A coordinatewise ring homomorphism** between table algebras whose tables agree after `f`. -/
def mapTo (f : S →+* S') (𝒯 : Table S n) (𝒯' : Table S' n) (hT : ∀ i j k, f (𝒯.T i j k) = 𝒯'.T i j k)
    (hz : 𝒯.z = 𝒯'.z) : TabAlg 𝒯 →+* TabAlg 𝒯' where
  toFun u := ofCoord fun m => f (coord u m)
  map_one' := by
    ext m; simp only [coord_ofCoord, coord_one, hz]; split_ifs <;> simp
  map_mul' u v := by
    ext m; simp only [coord_ofCoord, coord_mul, map_sum, map_mul, hT]
  map_zero' := by ext m; simp
  map_add' u v := by ext m; simp

@[simp] theorem coord_mapTo (f : S →+* S') (𝒯 : Table S n) (𝒯' : Table S' n) (hT) (hz) (u : TabAlg 𝒯) (m : Fin n) :
    coord (mapTo f 𝒯 𝒯' hT hz u) m = f (coord u m) := rfl

end Risch.GC.C5b.TabAlg

namespace Risch.GC.C5b.TabAlg

variable {F : Type*} [Field F] {n : ℕ} {𝒯 : Table F n}

theorem mulMat_mul (u v : TabAlg 𝒯) : mulMat (u * v) = mulMat u * mulMat v := by
  rw [← toMatrix_lmul, ← toMatrix_lmul, ← toMatrix_lmul, map_mul, LinearMap.toMatrix_mul]

/-- The trace form's matrix `Tr(e_j e_k) = Σ_i T_{jki}·Σ_m T_{imm}`. -/
def trMat (𝒯 : Table F n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun j k => ∑ i, 𝒯.T j k i * ∑ m, 𝒯.T i m m

theorem trace_mul_basis (u : TabAlg 𝒯) (k : Fin n) :
    (mulMat (u * basis k)).trace = ∑ j, coord u j * trMat 𝒯 j k := by
  simp only [Matrix.trace, Matrix.diag, mulMat_apply, coord_mul_basis, trMat, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2, x.2.1, x.1), invFun := fun y => (y.2.2, y.2.1, y.1),
      left_inv := fun x => rfl, right_inv := fun y => rfl } _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring

/-- **B2.1**: if the trace form is nondegenerate, the table algebra has no nonzero nilpotents. -/
theorem eq_zero_of_isNilpotent (hdet : (trMat 𝒯).det ≠ 0) (z : TabAlg 𝒯) (hz : IsNilpotent z) : z = 0 := by
  have htr : ∀ k, ∑ j, coord z j * trMat 𝒯 j k = 0 := by
    intro k
    rw [← trace_mul_basis]
    have hn : IsNilpotent (mulMat (z * basis k)) := by
      obtain ⟨m, hm⟩ := (Commute.isNilpotent_mul_right (Commute.all _ _) hz : IsNilpotent (z * basis k))
      refine ⟨m, ?_⟩
      have : ∀ j, mulMat ((z * basis k) ^ j) = mulMat (z * basis k) ^ j := by
        intro j; induction j with
        | zero =>
          rw [pow_zero, pow_zero]
          ext a b
          rw [mulMat_apply, Matrix.one_apply]
          simp only [coord_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, 𝒯.isTab.unit]
          split_ifs <;> simp_all [eq_comm]
        | succ j ih => rw [pow_succ, mulMat_mul, ih, pow_succ]
      rw [← this, hm]
      ext a b; simp [mulMat_apply]
    obtain ⟨m, hm⟩ := Matrix.isNilpotent_trace_of_isNilpotent hn
    exact pow_eq_zero_iff (n := m) (by rintro rfl; simp at hm) |>.1 hm
  have := Matrix.eq_zero_of_vecMul_eq_zero hdet (v := coord z) (funext fun k => by
    rw [Matrix.vecMul, dotProduct]; exact htr k)
  exact TabAlg.ext fun m => congrFun this m

end Risch.GC.C5b.TabAlg

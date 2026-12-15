import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# ADR 0065 C5b-2: the algebra of a multiplication table (common to §10's route and amendment B)

For a commutative ring `S` and a table `T : Fin n → Fin n → Fin n → S` that is commutative, has `e_z` as unit and is
associative (`IsTab`), `TabAlg 𝒯 := Fin n → S` with `(u ⋆ v)_m = Σ_{i,j} uᵢ v_j T_{ijm}` is a commutative ring. This
is `O ⊗_{ℚ[x]} S` in C1's basis when `T` is C1's table pushed to `S`. A ring homomorphism `f : S → S'` induces the
coordinatewise ring homomorphism `TabAlg 𝒯 → TabAlg (𝒯.map f)`.
-/

open Finset

namespace Risch.GC.C5b

/-- **The table identities**: commutative, `e_z` the unit, associative
(`(wᵢw_j)w_k = wᵢ(w_jw_k)`, coefficient of `w_m`). -/
structure IsTab {S : Type*} [CommRing S] {n : ℕ} (T : Fin n → Fin n → Fin n → S) (z : Fin n) : Prop where
  comm : ∀ i j k, T i j k = T j i k
  unit : ∀ j k, T z j k = if j = k then 1 else 0
  assoc : ∀ i j k m, ∑ l, T i j l * T l k m = ∑ l, T j k l * T i l m

/-- A multiplication table with its identities. -/
structure Table (S : Type*) [CommRing S] (n : ℕ) where
  T : Fin n → Fin n → Fin n → S
  z : Fin n
  isTab : IsTab T z

variable {S : Type*} [CommRing S] {n : ℕ}

/-- A ring homomorphism maps a table to a table. -/
def Table.map {S' : Type*} [CommRing S'] (f : S →+* S') (𝒯 : Table S n) : Table S' n where
  T i j k := f (𝒯.T i j k)
  z := 𝒯.z
  isTab :=
    { comm := fun i j k => by rw [𝒯.isTab.comm]
      unit := fun j k => by rw [𝒯.isTab.unit]; split_ifs <;> simp
      assoc := fun i j k m => by simp only [← map_mul, ← map_sum, 𝒯.isTab.assoc] }

/-- The algebra of a table, as coordinates. -/
@[nolint unusedArguments]
def TabAlg (_𝒯 : Table S n) : Type _ := Fin n → S

namespace TabAlg

variable {𝒯 : Table S n}

instance : AddCommGroup (TabAlg 𝒯) := inferInstanceAs (AddCommGroup (Fin n → S))

/-- The coordinates. -/
def coord (u : TabAlg 𝒯) : Fin n → S := u
/-- From coordinates. -/
def ofCoord (u : Fin n → S) : TabAlg 𝒯 := u

@[simp] theorem coord_ofCoord (u : Fin n → S) : coord (ofCoord u : TabAlg 𝒯) = u := rfl
@[simp] theorem ofCoord_coord (u : TabAlg 𝒯) : ofCoord (coord u) = u := rfl
@[simp] theorem coord_add (u v : TabAlg 𝒯) (m : Fin n) : coord (u + v) m = coord u m + coord v m := rfl
@[simp] theorem coord_zero (m : Fin n) : coord (0 : TabAlg 𝒯) m = 0 := rfl
@[simp] theorem coord_neg (u : TabAlg 𝒯) (m : Fin n) : coord (-u) m = -coord u m := rfl
@[simp] theorem coord_sub (u v : TabAlg 𝒯) (m : Fin n) : coord (u - v) m = coord u m - coord v m := rfl

@[ext] theorem ext {u v : TabAlg 𝒯} (h : ∀ m, coord u m = coord v m) : u = v := funext h

instance : Mul (TabAlg 𝒯) := ⟨fun u v => fun m => ∑ i, ∑ j, coord u i * coord v j * 𝒯.T i j m⟩
instance : One (TabAlg 𝒯) := ⟨fun m => if m = 𝒯.z then 1 else 0⟩

theorem coord_mul (u v : TabAlg 𝒯) (m : Fin n) :
    coord (u * v) m = ∑ i, ∑ j, coord u i * coord v j * 𝒯.T i j m := rfl
theorem coord_one (m : Fin n) : coord (1 : TabAlg 𝒯) m = if m = 𝒯.z then 1 else 0 := rfl

theorem sum4 (f : Fin n → Fin n → Fin n → Fin n → S) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ x : Fin n × Fin n × Fin n × Fin n, f x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [Fintype.sum_prod_type]

theorem mul_comm' (u v : TabAlg 𝒯) : u * v = v * u := by
  ext m
  rw [coord_mul, coord_mul, Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [𝒯.isTab.comm]; ring

theorem one_mul' (u : TabAlg 𝒯) : 1 * u = u := by
  ext m
  rw [coord_mul, Finset.sum_eq_single 𝒯.z (fun i _ hi => by simp [coord_one, hi]) (by simp)]
  simp only [coord_one, 𝒯.isTab.unit, mul_ite, mul_one, mul_zero]
  simp

theorem mul_assoc' (u v w : TabAlg 𝒯) : u * v * w = u * (v * w) := by
  ext m
  simp only [coord_mul]
  have hL : ∑ l, ∑ k, (∑ i, ∑ j, coord u i * coord v j * 𝒯.T i j l) * coord w k * 𝒯.T l k m =
      ∑ i, ∑ j, ∑ k, ∑ l, coord u i * coord v j * coord w k * (𝒯.T i j l * 𝒯.T l k m) := by
    simp only [Finset.sum_mul]
    rw [sum4, sum4]
    refine Fintype.sum_equiv
      { toFun := fun x => (x.2.2.1, x.2.2.2, x.2.1, x.1), invFun := fun y => (y.2.2.2, y.2.2.1, y.1, y.2.1),
        left_inv := fun x => rfl, right_inv := fun y => rfl } _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring
  have hR : ∑ i, ∑ l, coord u i * (∑ j, ∑ k, coord v j * coord w k * 𝒯.T j k l) * 𝒯.T i l m =
      ∑ i, ∑ j, ∑ k, ∑ l, coord u i * coord v j * coord w k * (𝒯.T j k l * 𝒯.T i l m) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum4, sum4]
    refine Fintype.sum_equiv
      { toFun := fun x => (x.1, x.2.2.1, x.2.2.2, x.2.1), invFun := fun y => (y.1, y.2.2.2, y.2.1, y.2.2.1),
        left_inv := fun x => rfl, right_inv := fun y => rfl } _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring
  change ∑ l, ∑ k, (∑ i, ∑ j, coord u i * coord v j * 𝒯.T i j l) * coord w k * 𝒯.T l k m =
    ∑ i, ∑ l, coord u i * (∑ j, ∑ k, coord v j * coord w k * 𝒯.T j k l) * 𝒯.T i l m
  rw [hL, hR]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, 𝒯.isTab.assoc]

theorem left_distrib' (u v w : TabAlg 𝒯) : u * (v + w) = u * v + u * w := by
  ext m
  simp only [coord_mul, coord_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem zero_mul' (u : TabAlg 𝒯) : 0 * u = 0 := by
  ext m; simp [coord_mul]

instance : CommRing (TabAlg 𝒯) :=
  { (inferInstance : AddCommGroup (TabAlg 𝒯)) with
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := fun u => by rw [mul_comm', one_mul']
    left_distrib := left_distrib'
    right_distrib := fun u v w => by rw [mul_comm', left_distrib', mul_comm' w, mul_comm' w]
    zero_mul := zero_mul'
    mul_zero := fun u => by rw [mul_comm', zero_mul']
    mul_comm := mul_comm' }

/-- **Base change**: a ring homomorphism `S → S'` acts coordinatewise. -/
def map {S' : Type*} [CommRing S'] (f : S →+* S') : TabAlg 𝒯 →+* TabAlg (𝒯.map f) where
  toFun u := ofCoord fun m => f (coord u m)
  map_one' := by
    ext m
    rw [coord_ofCoord, coord_one, coord_one]
    show f (if m = 𝒯.z then 1 else 0) = if m = 𝒯.z then 1 else 0
    split_ifs <;> simp
  map_mul' u v := by
    ext m; simp only [coord_ofCoord, coord_mul, map_sum, map_mul]; rfl
  map_zero' := by ext m; simp
  map_add' u v := by ext m; simp

@[simp] theorem coord_map {S' : Type*} [CommRing S'] (f : S →+* S') (u : TabAlg 𝒯) (m : Fin n) :
    coord (map f u) m = f (coord u m) := rfl

end TabAlg

end Risch.GC.C5b

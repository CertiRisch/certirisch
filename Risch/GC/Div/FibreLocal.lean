import Risch.GC.Div.Band
import Risch.GC.Div.Key
import Risch.GC.Div.G3a

/-!
# Divisors: the key lemma's hypotheses at a listed fibre (ADR 0029, stage G3b)

From `checkL`'s conjuncts at one fibre (K2: `memFin`; K5: `leftInv L Ψ_π`), the key lemma's
`LocalData` at the places over `π`, with S8's expansions (`localData_fin`).
-/

namespace Risch.GC

open Polynomial CompPoly

section Helpers

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- `aeval x` is the algebra map `ℚ[x] → FF C`. -/
lemma aeval_xF (q : ℚ[X]) : aeval (xF C) q = ιA q := by
  have : (aeval (xF C)).toRingHom = ιA := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact RingHom.congr_fun (Subsingleton.elim ((aeval (xF C)).toRingHom.comp Polynomial.C)
        ((algebraMap (Polynomial ℚ) (FF C)).comp Polynomial.C)) a
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, xF]
      rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C), RatFunc.algebraMap_X]
  exact RingHom.congr_fun this q

variable (B : OrderBasis)

/-- Coordinates multiplied by `xⁱ`. -/
lemma vecL_xpow (u : List PQ) (i : ℕ) :
    vecL B C (u.map (pX ^ i * ·)) = ιA (X ^ i) * vecL B C u := by
  simp only [vecL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : lget (u.map (pX ^ i * ·)) k = pX ^ i * lget u k := by
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases u[(k : ℕ)]? <;> simp
  rw [this, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pX, CPolynomial.X_toPoly, mul_smul,
    Algebra.smul_def (X ^ i)]

end Helpers

/-- The `b`-th column of a `(j, i)`-flattened list. -/
lemma getD_flatMap_range_map {α : Type*} (n d : ℕ) (f : ℕ → ℕ → α) (z : α) (b : ℕ) (hb : b < n * d) :
    ((List.range n).flatMap fun j => (List.range d).map (f j)).getD b z = f (b / d) (b % d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  induction n generalizing b with
  | zero => simp at hb
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hbn : b < n * d
    · rw [List.getD_append _ _ _ _ (by simp [List.length_flatMap, hbn]), ih b hbn]
    · have hlen : ((List.range n).flatMap fun j => (List.range d).map (f j)).length = n * d := by
        simp [List.length_flatMap, mul_comm]
      rw [List.getD_append_right _ _ _ _ (by omega), hlen]
      have hsd : (n + 1) * d = n * d + d := by ring
      have h1 : b / d = n := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
      have h2 : b % d = b - n * d := by
        have := Nat.div_add_mod b d
        rw [h1] at this
        rw [mul_comm] at this; omega
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hsd] at hb; omega)]
      simp [h1, h2]

lemma length_flatMap_range_map {α : Type*} (n d : ℕ) (f : ℕ → ℕ → α) :
    ((List.range n).flatMap fun j => (List.range d).map (f j)).length = n * d := by
  simp [List.length_flatMap, mul_comm]

/-- A sum over `b < n·d` as a double sum over `(j, i)`, `b = j·d + i`. -/
lemma sum_range_mul_div_mod {M : Type*} [AddCommMonoid M] (n d : ℕ) (hd : 0 < d) (g : ℕ → ℕ → M) :
    ∑ b ∈ Finset.range (n * d), g (b / d) (b % d) = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range d, g j i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * d = n * d + d by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show (n * d + i) / d = n by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi, zero_add],
      show (n * d + i) % d = i by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]]

section Bands

variable {C : Curve} (B : OrderBasis)

lemma bandFin_eq (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) :
    bandFin C B δ w m u = (List.range w.e).flatMap fun r =>
      resCoords w.μ (iget (finBand C B δ w m u).2.1 ((finBand C B δ w m []).1 + r)) := by
  simp only [bandFin, finBand]

lemma finBand_ok_eq (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) :
    (finBand C B δ w m u).2.2 = (finBand C B δ w m []).2.2 := by
  simp only [finBand]

lemma length_resCoords (μ a : PQ) : (resCoords μ a).length = μ.natDegree := by simp [resCoords]

lemma length_bandFin (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) :
    (bandFin C B δ w m u).length = w.e * w.μ.natDegree := by
  rw [bandFin_eq, List.length_flatMap]
  simp [length_resCoords, List.sum_replicate, List.map_const']

end Bands

end Risch.GC

import Risch.AlgC.M1.ResDivFibre
import Risch.G5.CompleteDefs

/-!
# ADR 0054 stage M1e: **M1-S19** `resDiv_spec` (amendment C's statement)

`resDivOf F inp = (m, s, mD)` on `S₁` (with `num.length ≤ n`): `1 ≤ m`, `s` passes `checkSuppP`,
`mD` passes `checkMults`, `degW s mD = 0` (the residues over each factor of `D` sum to zero,
`fibre_res_sum`, in a realization over `ℚ̄`: `exists_algReal`), and at every `DPlace` over a place `P`
with index `k`, `m·res = k·mult_P` (`resDiv_forall`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial

local notation "tp" => CPolynomial.toPoly

lemma zip_map_self {α β : Type*} (l : List α) (h : α → β) : l.zip (l.map h) = l.map fun a => (a, h a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma sum_flatMap_int {α : Type*} (l : List α) (g : α → List ℤ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- **`degW = 0`** for the residue divisor, on `S₁`. -/
theorem degW_resDivOf (F : FactorDeliverable) {inp : AlgInput} (hS1 : S1 inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] :
    Risch.G5.degW (resDivOf F inp).2.1 (resDivOf F inp).2.2 = 0 := by
  classical
  obtain ⟨hS, hd, hres⟩ := hS1
  obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal hS
  have hresR := hres (AlgebraicClosure ℚ) L R
  set HW := hermOf inp.C (gOf inp) with hHW
  set s := (resDivOf F inp).2.1 with hs
  set m := (resDivOf F inp).1 with hm
  set h : FibreW → List ℤ := fun fw => fw.places.map fun w => (resAt inp.C.n HW w * (m : ℚ)).num with hh
  have hfin : (resDivOf F inp).2.2.fin = s.fins.map h := by
    simp only [hh, hs, hm, resDivOf, List.map_map, Function.comp_def]
    rfl
  have hinf : (resDivOf F inp).2.2.inf = s.inf.places.map fun _ => 0 := rfl
  unfold degW degE
  rw [hfin, hinf, zip_map_self, zip_map_self, List.map_map]
  have hinf0 : (s.inf.places.map ((fun wk : PlaceW × ℤ => wk.2 * (wk.1.μ.natDegree : ℤ)) ∘
      fun a => (a, (0 : ℤ)))).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    simp
  rw [hinf0, add_zero, List.flatMap_map, sum_flatMap_int]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hx
  dsimp only
  rw [hh, zip_map_self, List.map_map]
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 (by rw [hs, resDivOf_s] at hfw; exact hfw)
  -- in `ℚ`
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, Int.cast_list_sum, List.map_map]
  have hdvd : ∀ w ∈ (fibreOf F inp.C pe.1).places, (resAt inp.C.n HW w).den ∣ m := by
    intro w hw
    rw [hm, show (resDivOf F inp).1 = denLcmL ((s.fins.map fun fw => fw.places.map (resAt inp.C.n HW))).flatten
      from rfl]
    refine den_dvd_denLcmL _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hfw, rfl⟩, List.mem_map.2 ⟨w, hw, rfl⟩⟩)
  have hterm : ∀ w ∈ (fibreOf F inp.C pe.1).places,
      (Int.cast ∘ (fun wk : PlaceW × ℤ => wk.2 * (wk.1.μ.natDegree : ℤ)) ∘
        fun a => (a, (resAt inp.C.n HW a * (m : ℚ)).num)) w =
      (m : ℚ) * (resAt inp.C.n HW w * (w.μ.natDegree : ℚ)) := by
    intro w hw
    simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
    obtain ⟨c, hc⟩ := hdvd w hw
    have hden : (resAt inp.C.n HW w * (m : ℚ)).den = 1 := by
      rw [hc, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num,
        show ((resAt inp.C.n HW w).num : ℚ) * (c : ℚ) = (((resAt inp.C.n HW w).num * c : ℤ) : ℚ) by push_cast; ring]
      exact Rat.den_intCast _
    rw [Rat.coe_int_num_of_den_eq_one hden]; ring
  rw [List.map_congr_left hterm, List.sum_map_mul_left,
    ← Fin.sum_univ_fun_getElem (fibreOf F inp.C pe.1).places (fun w => resAt inp.C.n HW w * (w.μ.natDegree : ℚ))]
  have := fibre_res_sum F hS hd hlen R hresR pe hpe
  simp only [List.get_eq_getElem] at this
  rw [this, mul_zero]

/-- **M1-S19 (bridge 1, amendment C).** -/
theorem resDiv_spec (F : FactorDeliverable) {inp : AlgInput} (hS : S1 inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] :
    1 ≤ (resDivOf F inp).1 ∧ checkSuppP inp.C (resDivOf F inp).2.1 = true ∧
    checkMults (resDivOf F inp).2.1 (resDivOf F inp).2.2 = true ∧
    Risch.G5.degW (resDivOf F inp).2.1 (resDivOf F inp).2.2 = 0 ∧
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : Place inp.C)
      (k : ℕ), DOver R p P k →
      ((resDivOf F inp).1 : Ck) * p.res (R.gVal - g0Val R) =
        (k : Ck) * (wdivFun inp.C (resDivOf F inp).2.1 (resDivOf F inp).2.2 P : Ck) :=
  ⟨resDivOf_m F inp, checkSuppP_resDivOf F hS.1 hS.2.1, checkMults_resDivOf F inp, degW_resDivOf F hS hlen,
    fun _ _ _ _ _ _ _ _ _ R p P k hP => resDiv_forall F hS hlen R p P k hP⟩

end Risch.AlgC.M1

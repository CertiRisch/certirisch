import Risch.Run.LogStageTotal

/-!
# Level 0: the stages before IPP answer neither `no` nor `err` (ADR 0005 P10c, Appendix I v2 §8,
row 9; M-3 (e))

`logStage_base_ok` (signed off). Over `ℚ` with the zero derivation every coefficient is a constant,
so the residue test passes (`no` is impossible). The log part succeeds by the generic totality
chain (`logPartB_isSome_gen`; over `ℚ` the reader is `some`, and a monic divisor of a rational
polynomial is itself rational), and its remainder is a polynomial in the model `C(x)`,
`C = AlgebraicClosure ℚ` with the zero derivation (`logRem_mem_range_gen`: the constants of `C` are
`C`, and `x` adds none since `1` is not a derivative in `C`).
-/

namespace Risch.Run

open Polynomial
open scoped Differential

section Base

/-- With the zero derivation, the constants of an algebraically closed field are algebraically
closed. -/
theorem constantsAlgClosed_zero (C : Type) [Field C] [IsAlgClosed C] :
    letI : Differential C := ⟨0⟩
    ConstantsAlgClosed C := by
  let _ : Differential C := ⟨0⟩
  have hmem : ∀ c : C, c ∈ Constants C := fun c => mem_constants_iff.mpr (Derivation.zero_apply c)
  let e : C ≃+* Constants C :=
    { toFun := fun c => ⟨c, hmem c⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact IsAlgClosed.of_ringEquiv C (Constants C) e

/-- Over `ℚ`, a monic divisor of a rational polynomial is rational (it is itself). -/
theorem toK_rat_self (G : Poly ℚ) : G = toK ℚ G := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [toPoly_toK, show Rat.castHom ℚ = RingHom.id ℚ from RingHom.ext_rat _ _, Polynomial.map_id]

/-- Over `ℚ`, the reader is sound. -/
theorem toRat_rat_sound (x q : ℚ) (h : ToRat.toRat? x = some q) : x = (q : ℚ) := by
  exact Option.some.inj h

/-- **Level 0 (M-3 (e))**: neither `no` (`Dℚ = 0`) nor `err` (the producer, proved in the model
`C(x)`). -/
theorem logStage_base_ok (f : Lvl 0) (Rs : Poly ℚ → List (Poly ℚ)) :
    letI : Differential ℚ := ⟨0⟩
    logStageB (1 : ℚ) Rs f ≠ .err ∧ logStageB (1 : ℚ) Rs f ≠ .no := by
  classical
  let _ : Differential ℚ := ⟨0⟩
  have hmcAll : ∀ R : Poly ℚ, monicConstB R = true := fun R =>
    (monicConstB_iff R).mpr fun i => Derivation.zero_apply _
  have hmon : 0 < (logInputs (1 : ℚ) f).2.2.1.natDegree →
      monicConstB (logInputs (1 : ℚ) f).2.2.2 = true := fun _ => hmcAll _
  have hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly ℚ, G.leadingCoeff = 1 → G ∣ toK ℚ R →
      ∃ Gq : Poly ℚ, G = toK ℚ Gq := fun _ _ G _ _ => ⟨G, toK_rat_self G⟩
  obtain ⟨⟨logs, roots⟩, hp⟩ := Option.isSome_iff_exists.mp
    (logPartB_isSome_gen hrat (fun Gq => readMonic_base _) toRat_rat_sound
      (fun R _ _ => readMonic_base R) (1 : ℚ) f Rs hmon)
  -- the model `C(x)`
  let C := AlgebraicClosure ℚ
  let _ : Differential C := ⟨0⟩
  have hD : ∀ x : ℚ, algebraMap ℚ C x′ = (algebraMap ℚ C x)′ := fun x => by
    change algebraMap ℚ C ((0 : Derivation ℤ ℚ ℚ) x) = (0 : Derivation ℤ C C) _
    rw [Derivation.zero_apply, Derivation.zero_apply, map_zero]
  have hnc : ModelNoNewConstants (Polynomial.C (algebraMap ℚ C 1)) := by
    rw [map_one]
    exact modelNoNewConstants_of_primitive (K := C) (a := 1) fun v hv =>
      one_ne_zero (hv.symm.trans (Derivation.zero_apply (R := ℤ) v))
  have hrem := logRem_mem_range_gen toRat_rat_sound (algebraMap ℚ C) hD
    (constantsAlgClosed_zero C) (1 : ℚ) hnc f Rs logs roots hmon hp
  obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp
    (ippEntryX_isSome (algebraMap ℚ C) (logRem (1 : ℚ) f logs roots).1 hrem)
  have hok := logPartB_roots_ok toRat_rat_sound (1 : ℚ) f Rs logs roots hp
  erw [logStageB_eq]
  simp only [hmcAll, Bool.true_eq_false, and_false, ↓reduceIte]
  split
  · rename_i r hF
    obtain ⟨_, _, _, rfl, -⟩ := logStageFast_spec _ _ _ _ hF
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  unfold logStageTail logStageTailH
  rw [hp]
  simp only
  let _ : Differential (Frac ℚ) := ⟨Frac.derivation (CompPoly.CPolynomial.C (1 : ℚ))⟩
  rw [show roots.all rootOkG = true by simpa [List.all_eq_true] using hok]
  simp only [Bool.true_eq_false, ↓reduceIte]
  erw [hp']
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h

end Base

end Risch.Run

import Risch.AlgC.M2.RB.RBIntegral
import Risch.AlgC.M2.RB.PrinKSpec

/-!
# ADR 0058 part B, B5 (for M2-S1): helpers for the R-B path's `notElementary` answers

* `checkMults_divMults`, `degWK_scaleM`, `degWK_divMults`: §11i's scaled multiplicities keep the shape
  check and degree `0`;
* `principalRel_nsmul`: a principal divisor's multiples are principal;
* `primeRBS_base`: with a base point, the run's R-B prime passes `primeOKRBS` and is found by
  `primeOfRB` (so M2-S22e applies).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial Risch.NumField

set_option linter.unusedSectionVars false

section Mults

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}

lemma checkMults_divMults (s : Risch.GC.K.WSuppK K W) (m : Mults) (g : ℕ)
    (h : Risch.GC.K.checkMults s m = true) : Risch.GC.K.checkMults s (divMults g m) = true := by
  simp only [Risch.GC.K.checkMults, divMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.length_map] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, fun fm hfm => ?_⟩, h3⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  simp only [List.length_zip, List.length_map] at hj
  have := h2 (s.fins[j]'(by omega), m.fin[j]'(by omega))
    (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
  simpa [List.getElem_zip] using this

lemma sum_zip_mulK {α : Type*} (k : ℤ) (w : α → ℤ) :
    ∀ (xs : List α) (ys : List ℤ), ((xs.zip (ys.map (k * ·))).map fun p => p.2 * w p.1).sum =
      k * ((xs.zip ys).map fun p => p.2 * w p.1).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, sum_zip_mulK k w xs ys]; ring

lemma sum_flatMap_zip_mulK {α β : Type*} (k : ℤ) (w : α → ℤ) (pl : β → List α) :
    ∀ (xs : List β) (yss : List (List ℤ)),
      ((xs.zip (yss.map (·.map (k * ·)))).flatMap fun fm =>
        ((pl fm.1).zip fm.2).map fun wk => wk.2 * w wk.1).sum =
      k * ((xs.zip yss).flatMap fun fm => ((pl fm.1).zip fm.2).map fun wk => wk.2 * w wk.1).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, ys :: yss => by
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.sum_append,
      sum_flatMap_zip_mulK k w pl xs yss, sum_zip_mulK k w]
    ring

lemma degWK_scaleM (s : Risch.GC.K.WSuppK K W) (k : ℤ) (m : Mults) :
    degWK s (Risch.G5.scaleM k m) = k * degWK s m := by
  unfold degWK Risch.GC.K.degEK Risch.G5.scaleM
  rw [mul_add]
  congr 1
  · exact sum_flatMap_zip_mulK k (fun w => (w.μ.natDegree : ℤ)) (fun fw => fw.places) s.fins m.fin
  · exact sum_zip_mulK k (fun w => (w.μ.natDegree : ℤ)) s.inf.places m.inf

lemma degWK_divMults (s : Risch.GC.K.WSuppK K W) (m : Mults) (h : degWK s m = 0) :
    degWK s (divMults (scaleOf m) m) = 0 := by
  have h1 := degWK_scaleM s (scaleOf m) (divMults (scaleOf m) m)
  rw [scaleM_divMults, h] at h1
  have hg : (scaleOf m : ℤ) ≠ 0 := by exact_mod_cast (scaleOf_pos m).ne'
  exact (mul_eq_zero.1 h1.symm).resolve_left hg

end Mults

lemma principalRel_nsmul {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K}
    [Fact (Irreducible C.toPolyK)] {D : Risch.GC.K.Divisor C} {a : FF C}
    (h : Risch.GC.K.PrincipalRel C D 0 a) (k : ℕ) :
    Risch.GC.K.PrincipalRel C (k • D) 0 (a ^ k) := by
  refine ⟨pow_ne_zero _ h.1, fun P => ?_⟩
  induction k with
  | zero =>
    rw [pow_zero, zero_smul]
    cases P <;> simp [Risch.GC.K.Place.val]
  | succ k ih =>
    rw [pow_succ, placeVal_mulK, ih, h.2 P, succ_nsmul, ← WithZero.exp_add]
    congr 1
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply]
    ring

/-- With a base point, the run's R-B prime is `primeOfRB`'s answer at its own offset. -/
lemma primeRBS_base (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : superM1 C = true) (f : PQ)
    (hf : Risch.G5.superF C = some f) (x₀ y₀ : ℚ) (hA : basePt C = some (x₀, y₀)) :
    ∃ fuel, primeOfRB (primeOKRBS P s fK C.n f (gwOf f) x₀ y₀) 0 fuel =
      some (primeRBS P s fK C h f hf) := by
  unfold primeRBS
  split
  · rename_i x y hA'
    rw [hA] at hA'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hA')
    exact ⟨_, primeOfRB_primeRunRB _ 0 _⟩
  · rename_i hA'
    rw [hA] at hA'; cases hA'

end Risch.AlgC.M2

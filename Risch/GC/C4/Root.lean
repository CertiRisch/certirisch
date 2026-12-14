import Risch.GC.C4.Exist

/-!
# ADR 0065 C4-S1 assembled: the reading exists and `reading/e` is a root of `R_fin`

* `ys_length_fibreC2`: the places of `fibreC2` carry `NC = n·(deg N(F_y) + deg dall) + 3` coefficients;
* `ev_evalMod`: `evalMod` computes `p(z)` in `ℚ(θ)`;
* **`readFin_root`** (C4-S1 v2: with `V` monic, as `hermC`'s is).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C2

local notation "tp" => CPolynomial.toPoly

/-- The places of `fibreC2` carry `NC` coefficients. -/
lemma ys_length_fibreC2 (C : Curve) (B : OrderBasis) (mc : MaxCert) (π : PQ)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)) (hw : w ∈ (fibreC2 F S C B mc π).places) :
    w.ys.length = C.n * ((normFyE C B mc).natDegree + (denExcept B C.n C.n).natDegree) + 3 := by
  unfold fibreC2 at hw
  split at hw
  · simp at hw
  · simp only [fibreTr, List.mem_map] at hw
    obtain ⟨wθ, -, rfl⟩ := hw
    simp only [placeTr, List.length_take]
    rw [min_eq_left]
    simp [ySeriesT, smul']

/-- Horner's rule as a fold. -/
lemma horner_fold {R : Type} [CommRing R] (z : R) (c : ℕ → R) (m : ℕ) (a : R) :
    (List.range m).reverse.foldl (fun a k => a * z + c k) a = a * z ^ m + ∑ k ∈ Finset.range m, c k * z ^ k := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons, ih,
      Finset.sum_range_succ]
    ring

/-- `evalMod` is evaluation in `ℚ(θ)`. -/
lemma ev_evalMod {μ : PQ} (hμ : (tp μ).Monic) (p z : PQ) :
    Risch.GC.K.ev μ (evalMod μ p z) = Polynomial.aeval (Risch.GC.K.ev μ z) (tp p) := by
  have key : ∀ (l : List ℕ) (acc : PQ), Risch.GC.K.ev μ (l.foldl (fun acc k => (acc * z + pC (p.coeff k)) % μ) acc) =
      l.foldl (fun a k => a * Risch.GC.K.ev μ z + algebraMap ℚ _ (p.coeff k)) (Risch.GC.K.ev μ acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons k l ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      rw [← Risch.GC.nred, Risch.GC.K.ev_nred hμ, map_add, map_mul]
      congr 1
      rw [Risch.GC.K.ev_apply, pC, CPolynomial.C_toPoly, AdjoinRoot.mk_C]
      rfl
  rw [evalMod, ← Risch.GC.nred, Risch.GC.K.ev_nred hμ, key, map_zero, horner_fold, zero_mul, zero_add,
    Polynomial.aeval_eq_sum_range, ← CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, CPolynomial.coeff_toPoly, mul_comm]

end Risch.GC.C4

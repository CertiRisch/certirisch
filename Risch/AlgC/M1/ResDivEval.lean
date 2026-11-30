import Risch.AlgC.M1.ResDivDefs
import Risch.AlgC.M1.ResPolyDef

/-!
# ADR 0054 stage M1e: `resDivOf`'s readings at a root of `μ` (M1-S19)

At a root `θ ∈ Ck` of a monic `μ`, `ρ_θ(v) = v(θ)` (`v ∈ ℚ[θ]`): reduction mod `μ` does not change
it (`eval_nred`); `evK` evaluates (`eval_evK`), `gAtK` is `gAt` (`eval_gAtK`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [CharZero Ck]

/-- `v(θ)` for `v ∈ ℚ[θ]`. -/
noncomputable def evθ (θ : Ck) (v : PQ) : Ck := (tp v).eval₂ (algebraMap ℚ Ck) θ

lemma evθ_add (θ : Ck) (a b : PQ) : evθ θ (a + b) = evθ θ a + evθ θ b := by
  simp [evθ, CPolynomial.toPoly_add, eval₂_add]

lemma evθ_mul (θ : Ck) (a b : PQ) : evθ θ (a * b) = evθ θ a * evθ θ b := by
  simp [evθ, CPolynomial.toPoly_mul, eval₂_mul]

lemma evθ_pow (θ : Ck) (a : PQ) (k : ℕ) : evθ θ (a ^ k) = evθ θ a ^ k := by
  simp [evθ, CPolynomial.toPoly_pow, eval₂_pow]

lemma evθ_pC (θ : Ck) (c : ℚ) : evθ θ (pC c) = algebraMap ℚ Ck c := by
  simp [evθ, Risch.NumField.toPoly_pC]

lemma evθ_list_sum (θ : Ck) (l : List PQ) : evθ θ l.sum = (l.map (evθ θ)).sum := by
  induction l with
  | nil => simp [evθ, CPolynomial.toPoly_zero]
  | cons a l ih => rw [List.sum_cons, evθ_add, ih, List.map_cons, List.sum_cons]

lemma list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Reduction mod a monic `μ` keeps the value at a root. -/
lemma eval_nred {μ : PQ} (hμ : (tp μ).Monic) {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (v : PQ) : evθ θ (nred μ v) = evθ θ v := by
  unfold evθ
  rw [nred, toPoly_mod_monic hμ]
  conv_rhs => rw [← EuclideanDomain.div_add_mod (tp v) (tp μ)]
  rw [eval₂_add, eval₂_mul, hθ, zero_mul, zero_add]

lemma eval_evK {μ : PQ} (hμ : (tp μ).Monic) {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (a p : PQ) : evθ θ (evK μ a p) = ((tp p).map (algebraMap ℚ Ck)).eval (evθ θ a) := by
  rw [evK, eval_nred hμ hθ, evθ_list_sum, List.map_map]
  rw [eval_map, eval₂_eq_sum_range' _ (n := p.natDegree + 1)
    (by rw [← CPolynomial.natDegree_toPoly]; omega)]
  rw [list_range_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, evθ_mul, evθ_pC, evθ_pow, CPolynomial.coeff_toPoly]

lemma eval_gAtK {μ : PQ} (hμ : (tp μ).Monic) {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (α β : PQ) (n : ℕ) (cs : List PQ) :
    evθ θ (gAtK μ α β n cs) = gAt (algebraMap ℚ Ck) n (fun k => tp (lget cs k)) (evθ θ α) (evθ θ β) := by
  rw [gAtK, eval_nred hμ hθ, evθ_list_sum, List.map_map, list_range_sum, gAt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply, evθ_mul, eval_evK hμ hθ, evθ_pow]

end Risch.AlgC.M1

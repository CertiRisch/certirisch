import Risch.AlgC.M1.ResRational

/-!
# ADR 0054 amendment C: M1-S22 on the unreduced input is false (a permanent negative control)

`y² = x³ + 1`, `num = [0, 0, 1]`, `den = (x + 1)²`: `g − g₀ = y²/(x + 1)² = (x² − x + 1)/(x + 1)`. At
the place through `(−1, 0)` (totally ramified, `y` of order `≥ 1`) its residue is `e·3 ≠ 0`
(`e = 2`). So M1-S22 as signed off (no bound on `num.length`) is false; amendment C adds
`inp.num.length ≤ inp.C.n`, which `red inp` satisfies (`length_red`).
-/

namespace Risch.AlgC.M1.T54C

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Polynomial
open scoped Differential

abbrev K : Type := AlgebraicClosure ℚ

local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "tp" => CPolynomial.toPoly

def Tq : PQ := ofList [1, 0, 0, 1]
/-- The counterexample: `y² = x³ + 1`, `g = y²/(x + 1)²`. -/
def CE : AlgInput := ⟨⟨2, [-Tq, 0]⟩, [0, 0, 1], ofList [1, 2, 1]⟩

lemma tp_ofList (cs : List ℚ) :
    tp (ofList cs) = ∑ i ∈ Finset.range cs.length, Polynomial.C (cs.getD i 0) * X ^ i := by
  rw [ofList, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, Risch.NumField.toPoly_pC,
    show tp pX = X from CPolynomial.X_toPoly]

lemma tp_Tq : tp Tq = X ^ 3 + 1 := by
  rw [Tq, tp_ofList]; simp [Finset.sum_range_succ]; ring

lemma tp_den : tp CE.den = (X + 1) ^ 2 := by
  rw [show CE.den = ofList [1, 2, 1] from rfl, tp_ofList]; simp [Finset.sum_range_succ]
  rw [show (Polynomial.C (2 : ℚ) : ℚ[X]) = 2 from map_ofNat _ 2]; ring

lemma hS : superM1 CE.C = true := by decide +kernel

lemma hT : superF CE.C = some Tq := by decide +kernel

lemma hd : CE.den ≠ 0 := fun h => by
  have := congrArg CPolynomial.toPoly h
  rw [tp_den, CPolynomial.toPoly_zero] at this
  exact pow_ne_zero 2 (X_add_C_ne_zero (1 : ℚ)) (by simpa using this)

/-- **The counterexample to M1-S22 as signed off.** -/
theorem res_upper_branch_unreduced_false :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra K L) (_ : CharZero L)
      (R : AlgReal CE K L) (p : DPlace K L), (p.φ R.y).order ≠ 0 ∧ p.res (R.gVal - g0Val R) ≠ 0 := by
  classical
  obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal hS
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, R, ?_⟩
  haveI : Fact (Irreducible (gin CE).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  have htCk : tCk (Ck := K) Tq = X ^ 3 + 1 := by rw [tCk, tp_Tq]; simp
  have hβ : (0 : K) ^ CE.C.n = (tCk (Ck := K) Tq).eval (-1) := by
    rw [htCk]; simp [show CE.C.n = 2 from rfl]; norm_num
  obtain ⟨p, D, hφ, hφy, -⟩ := exists_dplace hS R hT (-1) 0 hβ
  refine ⟨p, ?_, ?_⟩
  · -- `y(0) = 0` and `y ≠ 0`: positive order
    rw [hφy]
    have hY0 : D.Y ≠ 0 := by
      intro h0
      have h := D.hY
      rw [h0, zero_pow (by decide)] at h
      have : ι (X ^ 3 + 1 : K[X]) ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (by
          intro h1; have := congrArg (fun q => q.coeff 0) h1; simp at this)
      rw [← htCk] at this
      exact this ((map_eq_zero_iff _ (Hyp.expand D.s D.hs).injective).1 h.symm)
    intro hord
    have := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hY0).symm
    rw [hord, D.hYc] at this
    exact this rfl
  · -- the residue is `e·3`
    have hsx : p.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
    have hc0 : (p.φ R.x).coeff 0 = -1 := by
      have h1 := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := D.s - HahnSeries.C (-1 : K)) (i := 0)
        (by rw [D.hse]; exact WithTop.coe_lt_coe.2 (by have := D.he; omega))
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_eq_zero] at h1
      rw [hsx, h1]
    have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
      rw [hsx]
      have h1 : D.s = HahnSeries.C (-1 : K) + (D.s - HahnSeries.C (-1)) := by ring
      rw [h1]
      refine le_trans (le_min (orderTop_C (-1 : K)) ?_) HahnSeries.min_orderTop_le_orderTop_add
      rw [D.hse]; exact WithTop.coe_le_coe.2 (by have := D.he; omega)
    have hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (D.e : WithTop ℤ) := by
      rw [hc0, hsx]; exact D.hse
    -- `g − g₀ = (x² − x + 1)/(x + 1)`
    have hvx : ∀ r : PQ, R.vx r = aeval R.x ((tp r).map (algebraMap ℚ K)) := fun r => by
      rw [AlgReal.vx, aeval_map_algebraMap, aeval_def]
    have hy2 : R.y ^ 2 = aeval R.x (X ^ 3 + 1 : K[X]) := by
      have := G.y_pow hT
      rw [htCk, G.ψ_algebraMap] at this
      exact this
    have hx1 : aeval R.x (X + 1 : K[X]) ≠ 0 := R.aeval_x_ne_zero_Ck (X_add_C_ne_zero 1)
    have hg : R.gVal - g0Val R = R.ψ (algebraMap K[X] (RatFunc K) (X ^ 2 - X + 1)) /
        R.ψ (algebraMap K[X] (RatFunc K) (X + 1)) := by
      rw [R.ψ_algebraMap, R.ψ_algebraMap, AlgReal.gVal, g0Val]
      simp only [show CE.num = [0, 0, 1] from rfl, List.length_cons, List.length_nil, Finset.sum_range_succ,
        Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, hvx, tp_den, CPolynomial.toPoly_zero,
        CPolynomial.toPoly_one, Polynomial.map_zero, Polynomial.map_one, map_zero, map_one, zero_mul, zero_add,
        one_mul, zero_div, sub_zero, hy2]
      rw [div_eq_div_iff (by simpa [Polynomial.map_pow] using pow_ne_zero 2 hx1) hx1]
      simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, map_pow, map_add,
        map_sub, aeval_X, map_one]
      ring
    have hsep : (X + 1 : K[X]).Separable := by
      rw [show (X + 1 : K[X]) = X + Polynomial.C 1 by simp]; exact separable_X_add_C 1
    rw [hg, DPlace.res_fin_rat hS R p hT hx D.he hse _ hsep, hc0]
    simp only [eval_add, eval_X, eval_one, neg_add_cancel, if_true, derivative_add, derivative_X, derivative_one,
      add_zero, eval_sub, eval_pow, div_one]
    norm_num
    have := D.he; omega

/-! ## M1-S9 on the unreduced input (amendment C)

`num = [1, 0, (1 − 2x)/7]`, `den = x² − 2` on the same curve: `num₀ + num₂·T ≡ 0 mod den`, so `g` is
a polynomial (residue-free: in `S₁⁰`, decided on `red inp`), but the unreduced `g₀ = 1/(x² − 2)` has
residues `±1/(2√2)`: `g − g₀` is elementary with irrational residues, so no `u` has
`ord u = m·res` (M1-S9's conclusion fails). The guards: `resZero` holds, and the unreduced `g₀`'s
residue polynomial `resPolyQ CE2` has a nonlinear irreducible factor. -/

def CE2 : AlgInput := ⟨⟨2, [-Tq, 0]⟩, [1, 0, ofList [1/7, -2/7]], ofList [-2, 0, 1]⟩
#guard (ofList [1] + ofList [1/7, -2/7] * Tq) % ofList [-2, 0, 1] == 0
#guard resZero CE2
#guard !(factorQ (resPolyQ CE2)).all fun fe => fe.1.natDegree == 1

end Risch.AlgC.M1.T54C

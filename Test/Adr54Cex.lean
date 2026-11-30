import Risch.AlgC.M1.ResRational
import Mathlib.NumberTheory.Real.Irrational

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
residue polynomial `resPolyQ CE2` has a nonlinear irreducible factor. Machine-checked below
(`trager_super_unreduced_false`). -/

def CE2 : AlgInput := ⟨⟨2, [-Tq, 0]⟩, [1, 0, ofList [1/7, -2/7]], ofList [-2, 0, 1]⟩
#guard (ofList [1] + ofList [1/7, -2/7] * Tq) % ofList [-2, 0, 1] == 0
#guard resZero CE2
#guard !(factorQ (resPolyQ CE2)).all fun fe => fe.1.natDegree == 1


/-! ### M1-S9's counterexample, machine-checked (amendment C's review, L-2: the reviewer's
`~/scratch/review-adr54C/ProbeS9.lean`, moved here verbatim) -/

lemma hS2 : superM1 CE2.C = true := by decide +kernel
lemma hT2 : superF CE2.C = some Tq := by decide +kernel

lemma tp_den2 : tp CE2.den = X ^ 2 - 2 := by
  rw [show CE2.den = ofList [-2, 0, 1] from rfl, tp_ofList]; simp [Finset.sum_range_succ]
  rw [show (Polynomial.C (2 : ℚ) : ℚ[X]) = 2 from map_ofNat _ 2]; ring

lemma tp_num2 : tp (ofList [1/7, -2/7]) = Polynomial.C (1/7 : ℚ) - Polynomial.C (2/7 : ℚ) * X := by
  rw [tp_ofList]; simp [Finset.sum_range_succ]
  rw [show (-2/7 : ℚ) = -(2/7) by norm_num, Polynomial.C_neg]; ring

lemma hd2 : CE2.den ≠ 0 := fun h => by
  have := congrArg CPolynomial.toPoly h
  rw [tp_den2, CPolynomial.toPoly_zero] at this
  have h2 := congrArg (fun q => q.coeff 0) this
  simp at h2

section Gen
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

lemma X2_ne : (X ^ 2 - 2 : Ck[X]) ≠ 0 := by
  intro h; have := congrArg (fun q => q.coeff 0) h; simp at this

/-- `g` is the polynomial `(−2x² + x − 4)/7` in every realization. -/
lemma gVal_CE2 (R : AlgReal CE2 Ck L) :
    R.gVal = R.ψ (algebraMap Ck[X] (RatFunc Ck) (Polynomial.C ((1 : Ck) / 7) * (-2 * X ^ 2 + X - 4))) := by
  classical
  haveI : Fact (Irreducible (gin CE2).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS2)⟩
  set G := R.toG hS2
  have htCk : tCk (Ck := Ck) Tq = X ^ 3 + 1 := by rw [tCk, tp_Tq]; simp
  have hvx : ∀ r : PQ, R.vx r = aeval R.x ((tp r).map (algebraMap ℚ Ck)) := fun r => by
    rw [AlgReal.vx, aeval_map_algebraMap, aeval_def]
  have hy2 : R.y ^ 2 = aeval R.x (X ^ 3 + 1 : Ck[X]) := by
    have := G.y_pow hT2
    rw [htCk, G.ψ_algebraMap] at this
    exact this
  have hden : aeval R.x (X ^ 2 - 2 : Ck[X]) ≠ 0 := R.aeval_x_ne_zero_Ck X2_ne
  rw [R.ψ_algebraMap, AlgReal.gVal]
  simp only [show CE2.num = [1, 0, ofList [1/7, -2/7]] from rfl, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, hvx, tp_den2,
    tp_num2, CPolynomial.toPoly_zero, CPolynomial.toPoly_one, Polynomial.map_zero, Polynomial.map_one,
    map_zero, map_one, zero_mul, zero_add, hy2]
  have hden' : aeval R.x ((X ^ 2 - 2 : ℚ[X]).map (algebraMap ℚ Ck)) ≠ 0 := by
    simpa [Polynomial.map_sub, Polynomial.map_pow] using hden
  rw [div_eq_iff hden']
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_ofNat, map_sub, map_mul, map_pow, map_add, map_neg, aeval_X, aeval_C, map_ofNat,
    map_one]
  simp only [map_div₀, map_one, map_ofNat, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

lemma residueFree_CE2 : ResidueFree CE2 := by
  intro Ck L _ _ _ _ _ _ _ R p
  rw [gVal_CE2 R, DPlace.res_poly]

end Gen

/-- **M1-S9 as signed off (no `hlen`) is false**: in a realization over `ℚ̄`, `CE2 ∈ S₁`, the
`y^{≥1}` part `g − g₀` has an elementary integral (M1-S21, built), and no `(m, u)` satisfies
M1-S9's conclusion: at a place over `x = √2` the residue of `g − g₀` is `−e/(2√2)`, irrational. -/
theorem trager_super_unreduced_false :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra K L) (_ : CharZero L)
      (R : AlgReal CE2 K L), S1 CE2 ∧ Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R) ∧
      ¬ ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace K L,
        ((p.φ u).order : K) = (m : K) * p.res (R.gVal - g0Val R) := by
  classical
  obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal hS2
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, R,
    ⟨hS2, hd2, fun Ck L _ _ _ _ _ _ _ R p => ⟨0, by rw [residueFree_CE2 Ck L R p, map_zero]⟩⟩, ?_, ?_⟩
  · -- `g` is a polynomial, so elementary; M1-S21 moves it to `g − g₀`
    refine (elementary_iff_upper hS2 hd2 K L R).1 ?_
    rw [gVal_CE2 R, R.ψ_algebraMap, ← Risch.NLM.Core.psiX_algebraMap R.const R.x_deriv]
    exact (Risch.Hyp.hasElementaryIntegral_of_hasLF (Risch.NLM.Core.hasLF_psiX R.const R.x_deriv _)).anyConstants
  · rintro ⟨m, u, hm, hu, hall⟩
    haveI : Fact (Irreducible (gin CE2).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS2)⟩
    obtain ⟨s2, hs2⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (show 0 < 2 by norm_num)
    have htCk : tCk (Ck := K) Tq = X ^ 3 + 1 := by rw [tCk, tp_Tq]; simp
    obtain ⟨β, hβ'⟩ := IsAlgClosed.exists_pow_nat_eq (s2 ^ 3 + 1 : K) (show 0 < 2 by norm_num)
    have hβ : β ^ CE2.C.n = (tCk (Ck := K) Tq).eval s2 := by
      rw [htCk]; simpa [show CE2.C.n = 2 from rfl] using hβ'
    obtain ⟨p, D, hφ, -, -⟩ := exists_dplace hS2 R hT2 s2 β hβ
    have hsx : p.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
    have hc0 : (p.φ R.x).coeff 0 = s2 := by
      have h1 := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := D.s - HahnSeries.C s2) (i := 0)
        (by rw [D.hse]; exact WithTop.coe_lt_coe.2 (by have := D.he; omega))
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_eq_zero] at h1
      rw [hsx, h1]
    have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
      rw [hsx]
      have h1 : D.s = HahnSeries.C s2 + (D.s - HahnSeries.C s2) := by ring
      rw [h1]
      refine le_trans (le_min (orderTop_C s2) ?_) HahnSeries.min_orderTop_le_orderTop_add
      rw [D.hse]; exact WithTop.coe_le_coe.2 (by have := D.he; omega)
    have hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (D.e : WithTop ℤ) := by
      rw [hc0, hsx]; exact D.hse
    have hvx : ∀ r : PQ, R.vx r = aeval R.x ((tp r).map (algebraMap ℚ K)) := fun r => by
      rw [AlgReal.vx, aeval_map_algebraMap, aeval_def]
    -- `g₀ = 1/(x² − 2)`
    have hg0 : g0Val R = R.ψ (algebraMap K[X] (RatFunc K) 1) /
        R.ψ (algebraMap K[X] (RatFunc K) (X ^ 2 - Polynomial.C 2)) := by
      rw [R.ψ_algebraMap, R.ψ_algebraMap, g0Val]
      simp only [show CE2.num = [1, 0, ofList [1/7, -2/7]] from rfl, List.getD_cons_zero, hvx, tp_den2,
        CPolynomial.toPoly_one, Polynomial.map_one, map_one]
      simp [Polynomial.map_sub, Polynomial.map_pow, map_ofNat]
    have hsep : (X ^ 2 - Polynomial.C 2 : K[X]).Separable :=
      separable_X_pow_sub_C (2 : K) (by norm_num) (by norm_num)
    have hs0 : s2 ≠ 0 := by rintro rfl; norm_num at hs2
    have hres0 : p.res (g0Val R) = (D.e : K) / (2 * s2) := by
      rw [hg0, DPlace.res_fin_rat hS2 R p hT2 hx D.he hse _ hsep, hc0]
      simp only [eval_sub, eval_pow, eval_X, eval_C, derivative_sub, derivative_X_pow, derivative_C, eval_one,
        eval_mul, eval_natCast, sub_zero]
      rw [if_pos (by rw [hs2]; ring)]
      push_cast; ring
    have hresg : p.res R.gVal = 0 := residueFree_CE2 K L R p
    have hres : p.res (R.gVal - g0Val R) = -((D.e : K) / (2 * s2)) := by
      have h1 : R.gVal - g0Val R = R.gVal + algebraMap K L (-1) * g0Val R := by simp [sub_eq_add_neg]
      rw [h1, DPlace.res_add, DPlace.res_const_mul, hresg, hres0]; ring
    have h := hall p
    rw [hres] at h
    -- `ord = −m·e/(2√2)` makes `√2` rational
    set k : ℤ := (p.φ u).order
    have he : (1 : ℤ) ≤ D.e := D.he
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have he0 : (D.e : K) ≠ 0 := Int.cast_ne_zero.2 (by omega)
    have h2 : 2 * s2 * (k : K) = -((m : K) * (D.e : K)) := by
      rw [h]; field_simp
    have hk : (k : K) ≠ 0 := by
      intro h0; rw [h0, mul_zero, eq_comm, neg_eq_zero] at h2; exact mul_ne_zero hm0 he0 h2
    have hs : s2 = algebraMap ℚ K (-(m * D.e : ℚ) / (2 * k)) := by
      simp only [map_div₀, map_neg, map_mul, map_natCast, map_intCast, map_ofNat]
      rw [eq_div_iff (mul_ne_zero two_ne_zero hk)]
      linear_combination h2
    have hq : (-(m * D.e : ℚ) / (2 * k)) ^ 2 = 2 := by
      apply (algebraMap ℚ K).injective
      rw [map_pow, ← hs, hs2, map_ofNat]
    have hirr := irrational_sqrt_two
    have : (√2 : ℝ) = ((|(-(m * D.e : ℚ) / (2 * k))| : ℚ) : ℝ) := by
      rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]; congr 1; exact_mod_cast hq.symm
    exact hirr.ne_rat _ this

end Risch.AlgC.M1.T54C

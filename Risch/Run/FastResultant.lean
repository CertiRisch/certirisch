import Risch.Run.Residue
import Risch.Tower.Level

/-!
# A lawful fast resultant (lead's decision 1, 2026-11-04; ADR 0005 "P10c status 13")

The Euclidean resultant `Poly.resultantMN` over `K(x) = Frac K` suffers coefficient swell (the
remainders reach `x`-degree 45 when the resultant has `x`-degree 16; "P10c status 12"). This file
computes the same value by evaluation in `x` and interpolation.

* `FastResultant K`: a resultant routine with its **correctness law** `res_eq` (equal to
  `Poly.resultantMN` at sizes `m ≥ deg f`, `n ≥ deg g`). Unlike `ToRat`, whose safety rests on any
  reader being harmless, this class is lawful: every instance proves `res_eq`.
* `FastResultant ℚ`: `Poly.resultantMN` itself.
* `FastResultant (Frac K)` for `K` of characteristic `0` with a `FastResultant K`
  (`fracRes`): clear the coefficient denominators of `f` and `g` (`commonDen`, checked by
  `clearOk`; a failed check falls back to `Poly.resultantMN`), take resultants over `K` at
  `x = 0, 1, …, D` with `D = n·deg_x F + m·deg_x G` (fixed Sylvester sizes, so evaluation commutes:
  `resultant_map_map`), interpolate, and rescale (`resultant_C_mul_left/right`). The `x`-degree
  bound is `natDegree_det_le_sum` on the Sylvester matrix's columns.
* `FastResultant (Lvl n)` by recursion on `n`.
* `rtResultantF`: `rtResultantM` with `FastResultant.res` at each point; `rtResultantF_eq`.
-/

namespace Risch.Run

open Polynomial CompPoly

set_option linter.unusedSectionVars false

/-- **A lawful fast resultant**: a routine `res` with the law that it equals the Euclidean
resultant `Poly.resultantMN` at sizes `m ≥ deg f`, `n ≥ deg g`. -/
class FastResultant (K : Type) [Field K] [DecidableEq K] where
  /-- The resultant of `f` and `g` at sizes `m`, `n`. -/
  res : Poly K → Poly K → ℕ → ℕ → K
  /-- The law: it is `Poly.resultantMN`. -/
  res_eq : ∀ (f g : Poly K) (m n : ℕ), f.natDegree ≤ m → g.natDegree ≤ n →
    res f g m n = Poly.resultantMN f g m n

instance : FastResultant ℚ := ⟨Poly.resultantMN, fun _ _ _ _ _ _ => rfl⟩

/-! ## The determinant-degree bound -/

/-- The determinant of a polynomial matrix has degree at most the sum of column bounds. -/
theorem natDegree_det_le_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R[X]) (c : ι → ℕ) (h : ∀ i j, (M i j).natDegree ≤ c j) :
    M.det.natDegree ≤ ∑ j, c j := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h _ _)
  · rw [Units.neg_smul, one_smul, natDegree_neg]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h _ _)

/-- The resultant at sizes `(m, n)` has degree at most `n·dF + m·dG` when the coefficients of
`F` (of `G`) have degree at most `dF` (`dG`). -/
theorem natDegree_resultant_le {R : Type*} [CommRing R] (F G : (R[X])[X]) (m n dF dG : ℕ)
    (hF : ∀ k, (F.coeff k).natDegree ≤ dF) (hG : ∀ k, (G.coeff k).natDegree ≤ dG) :
    (resultant F G m n).natDegree ≤ n * dF + m * dG := by
  rw [resultant]
  have := natDegree_det_le_sum (sylvester F G m n)
    (Fin.addCases (fun _ => dG) (fun _ => dF)) fun i j => by
      refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
      · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact hG _
        · simp
      · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact hF _
        · simp
  rw [Fin.sum_univ_add] at this
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_comm] using this

/-! ## The routine over `Frac K` -/

section Frac

variable {K : Type} [Field K] [DecidableEq K]

/-- A common denominator of the coefficients (an lcm; **unverified**: `clearOk` checks it). -/
def commonDen (f : Poly (Frac K)) : Poly K :=
  (List.range (f.natDegree + 1)).foldl
    (fun acc i => CPolynomial.divR (acc * (f.coeff i).1.den)
      (CPolynomial.gcdU acc (f.coeff i).1.den)) 1

/-- The coefficient `c` cleared by `L`: `num · (L / den)`. -/
def clearNum (L : Poly K) (c : Frac K) : Poly K := c.1.num * CPolynomial.divR L c.1.den

/-- The check that `L ≠ 0` clears every coefficient of `f` exactly. -/
def clearOk (L : Poly K) (f : Poly (Frac K)) : Bool :=
  decide (L ≠ 0) && (List.range (f.natDegree + 1)).all fun i =>
    decide (clearNum L (f.coeff i) * (f.coeff i).1.den = (f.coeff i).1.num * L)

/-- The `x`-degree of the cleared polynomial. -/
def xDeg (L : Poly K) (f : Poly (Frac K)) : ℕ :=
  (Finset.range (f.natDegree + 1)).sup fun i => (clearNum L (f.coeff i)).natDegree

/-- The cleared polynomial with `x` evaluated at `a`. -/
def evalCleared (L : Poly K) (f : Poly (Frac K)) (a : K) : Poly K :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    CPolynomial.C ((clearNum L (f.coeff i)).eval a) * CPolynomial.X ^ i

/-- A polynomial of `K` as an element of `Frac K`. -/
def ofP (p : Poly K) : Frac K := Frac.mk (RatFn.ofPoly p)

variable [CharZero K] [FastResultant K]

/-- **The resultant over `Frac K` by evaluation and interpolation in `x`.** -/
def fracRes (f g : Poly (Frac K)) (m n : ℕ) : Frac K :=
  let Lf := commonDen f
  let Lg := commonDen g
  if clearOk Lf f && clearOk Lg g then
    let D := n * xDeg Lf f + m * xDeg Lg g
    let R : Poly K := CPolynomial.CLagrange.interpolate (Finset.range (D + 1))
      (fun j : ℕ => (j : K))
      (fun j : ℕ => FastResultant.res (evalCleared Lf f (j : K)) (evalCleared Lg g (j : K)) m n)
    ofP R / (ofP Lf ^ n * ofP Lg ^ m)
  else Poly.resultantMN f g m n

end Frac

/-! ## Correctness of `fracRes` -/

section Proof

variable {K : Type} [Field K] [DecidableEq K]

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

lemma toRF_ofP (p : Poly K) : Frac.toRF (ofP p) = ι (CPolynomial.toPoly p) := by
  simp [ofP, Frac.toRF_mk, RatFn.toRatFunc_ofPoly]

lemma clearOk_spec {L : Poly K} {f : Poly (Frac K)} (h : clearOk L f = true) :
    L ≠ 0 ∧ ∀ i < f.natDegree + 1,
      clearNum L (f.coeff i) * (f.coeff i).1.den = (f.coeff i).1.num * L := by
  simpa only [clearOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] using h

lemma toRF_mul_eq_clearNum {L : Poly K} {c : Frac K}
    (h : clearNum L c * c.1.den = c.1.num * L) :
    Frac.toRF c * ι (CPolynomial.toPoly L) = ι (CPolynomial.toPoly (clearNum L c)) := by
  have hd : ι (CPolynomial.toPoly c.1.den) ≠ 0 := RatFn.ι_ne_zero c.1.den_ne_zero
  have h' := congrArg (fun p => ι (CPolynomial.toPoly p)) h
  simp only [CPolynomial.toPoly_mul, map_mul] at h'
  rw [Frac.toRF, RatFn.toRatFunc_def, div_mul_eq_mul_div, div_eq_iff hd]
  exact h'.symm

/-- The cleared polynomial, in `K[x][t]`. -/
noncomputable def clearedPoly (L : Poly K) (f : Poly (Frac K)) : (Polynomial K)[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (CPolynomial.toPoly (clearNum L (f.coeff i))) * Polynomial.X ^ i

/-- Clearing denominators: `f = (1/L) · F` in `K(x)[t]`. -/
lemma map_toPoly_eq {L : Poly K} {f : Poly (Frac K)} (h : clearOk L f = true) :
    (CPolynomial.toPoly f).map Frac.toRFHom =
      Polynomial.C (ι (CPolynomial.toPoly L))⁻¹ * (clearedPoly L f).map ι := by
  obtain ⟨hL, hc⟩ := clearOk_spec h
  have hL' : ι (CPolynomial.toPoly L) ≠ 0 := RatFn.ι_ne_zero hL
  conv_lhs => rw [(CPolynomial.toPoly f).as_sum_range_C_mul_X_pow]
  rw [← CPolynomial.natDegree_toPoly]
  simp only [clearedPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, ← Polynomial.C_mul, ← CPolynomial.coeff_toPoly, Frac.toRFHom_apply,
    ← toRF_mul_eq_clearNum (hc i (Finset.mem_range.mp hi)), mul_comm (Frac.toRF _), ← mul_assoc,
    inv_mul_cancel₀ hL', one_mul]

/-- Evaluating the cleared polynomial at `x = a`. -/
lemma clearedPoly_map_eval (L : Poly K) (f : Poly (Frac K)) (a : K) :
    (clearedPoly L f).map (Polynomial.evalRingHom a) =
      CPolynomial.toPoly (evalCleared L f a) := by
  simp only [clearedPoly, evalCleared, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.coe_evalRingHom]
  rw [← CPolynomial.toPolyRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, CPolynomial.toPolyRingHom_apply, CPolynomial.toPolyRingHom_apply,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly, CPolynomial.eval_toPoly]

lemma natDegree_evalCleared_le (L : Poly K) (f : Poly (Frac K)) (a : K) :
    (evalCleared L f a).natDegree ≤ f.natDegree := by
  rw [CPolynomial.natDegree_toPoly, ← clearedPoly_map_eval]
  refine Polynomial.natDegree_map_le.trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

lemma natDegree_clearedPoly_coeff_le (L : Poly K) (f : Poly (Frac K)) (k : ℕ) :
    ((clearedPoly L f).coeff k).natDegree ≤ xDeg L f := by
  simp only [clearedPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq]
  split_ifs with hk
  · rw [← CPolynomial.natDegree_toPoly]
    exact Finset.le_sup (f := fun i => (clearNum L (f.coeff i)).natDegree) hk
  · simp

/-- **The law for `fracRes`.** -/
theorem fracRes_eq [CharZero K] [FastResultant K] (f g : Poly (Frac K)) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    fracRes f g m n = Poly.resultantMN f g m n := by
  unfold fracRes
  dsimp only
  split_ifs with h
  swap
  · rfl
  simp only [Bool.and_eq_true] at h
  obtain ⟨hfo, hgo⟩ := h
  apply Frac.toRF_injective
  set Lf := commonDen f
  set Lg := commonDen g
  set Rm := resultant (clearedPoly Lf f) (clearedPoly Lg g) m n
  have hdeg_f := fun a : K => (natDegree_evalCleared_le Lf f a).trans hf
  have hdeg_g := fun a : K => (natDegree_evalCleared_le Lg g a).trans hg
  have hvals : ∀ j ∈ Finset.range (n * xDeg Lf f + m * xDeg Lg g + 1),
      Rm.eval ((fun j : ℕ => (j : K)) j) =
        (fun j : ℕ => FastResultant.res (evalCleared Lf f (j : K)) (evalCleared Lg g (j : K))
          m n) j := by
    intro j _
    simp only
    rw [FastResultant.res_eq _ _ _ _ (hdeg_f _) (hdeg_g _),
      Poly.toPoly_resultantMN _ _ (hdeg_f _) (hdeg_g _), ← clearedPoly_map_eval,
      ← clearedPoly_map_eval, resultant_map_map, Polynomial.coe_evalRingHom]
  have hinj : Set.InjOn (fun j : ℕ => (j : K))
      ↑(Finset.range (n * xDeg Lf f + m * xDeg Lg g + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  have hdeg : Rm.degree < (Finset.range (n * xDeg Lf f + m * xDeg Lg g + 1)).card := by
    rw [Finset.card_range]
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    have := natDegree_resultant_le (clearedPoly Lf f) (clearedPoly Lg g) m n _ _
      (natDegree_clearedPoly_coeff_le Lf f) (natDegree_clearedPoly_coeff_le Lg g)
    exact_mod_cast Nat.lt_succ_of_le this
  have hR := Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg hvals
  rw [Frac.toRF_div, Frac.toRF_mul, Frac.toRF_npow, Frac.toRF_npow, toRF_ofP, toRF_ofP, toRF_ofP,
    CPolynomial.CLagrange.cinterpolate_eq_interpolate, ← hR,
    Poly.toPoly_resultantMN f g hf hg, ← Frac.toRFHom_apply,
    ← resultant_map_map (φ := Frac.toRFHom), map_toPoly_eq hfo, map_toPoly_eq hgo, resultant_C_mul_left,
    resultant_C_mul_right, resultant_map_map]
  ring

instance [CharZero K] [FastResultant K] : FastResultant (Frac K) := ⟨fracRes, fracRes_eq⟩

end Proof

/-- `FastResultant` at every level (by recursion, as `lvlToRat`). -/
@[instance_reducible] def lvlFastRes : (n : ℕ) → FastResultant (Lvl n)
  | 0 => inferInstanceAs (FastResultant (Frac ℚ))
  | n + 1 =>
    letI : FastResultant (Lvl n) := lvlFastRes n
    inferInstanceAs (FastResultant (Frac (Lvl n)))

instance (n : ℕ) : FastResultant (Lvl n) := lvlFastRes n

/-! ## The Rothstein–Trager resultant with `FastResultant` -/

section RT

variable {k : Type} [Field k] [DecidableEq k] [FastResultant k]

/-- `rtResultantM` with `FastResultant.res` at each evaluation point. -/
def rtResultantF (a B d : Poly k) : Poly k :=
  CPolynomial.CLagrange.interpolate (Finset.range (d.natDegree + max a.natDegree B.natDegree + 1))
    (fun i : ℕ => (i : k))
    (fun i : ℕ => FastResultant.res d (a - CPolynomial.C (i : k) * B) d.natDegree
      (max a.natDegree B.natDegree))

/-- **It is `rtResultantM`** (by the law, pointwise). -/
theorem rtResultantF_eq (a B d : Poly k) : rtResultantF a B d = rtResultantM a B d := by
  unfold rtResultantF rtResultantM
  congr 1
  funext i
  refine FastResultant.res_eq _ _ _ _ le_rfl ?_
  rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
    CPolynomial.C_toPoly]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le_max ?_ ?_)
  · rw [← CPolynomial.natDegree_toPoly]
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [← CPolynomial.natDegree_toPoly])

end RT

end Risch.Run

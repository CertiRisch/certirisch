import Risch.AlgC.M4.P6.RedHyp
import Risch.K0.G5Compat

/-!
# ADR 0062 P6-D14 `RedHypP`: sanity tests (signed off with the definition, §2.27.23–24)

The cubic `y³ = x³ + 1` over `ℚ` (`F = y³ + g(x)`, `g = −x³ − 1`), with the flexes `P₁ = (0, 1)` (`F_y ≠ 0`,
`e = 1`) and `P₂ = (−1, 0)` (`F_y = 0`, `F_x ≠ 0`, `e = 3`) in the fibres `x = 0` and `x = −1`, and the two places at
infinity `w = 1` and `w² + w + 1 = 0`. The witness data is what the hypotheses read (`μ`, `α`, `ys₀`, `e`).

1. **At `p = 7` the hypotheses hold** (`redHyp_7`).
2. **At `p = 3`, `good` fails** (`not_redHyp_3`): `F̄ = (y − x − 1)³` is singular at `(0, 1)`.
3. **A mislabelled ramification fails `ok`** (`not_redHyp_mislabel`): `P₂` with `e = 1` needs `F̄_y ≠ 0`.
4. **Colliding fibres fail `piSep`** (`not_redHyp_collide`): `π₂ = x − 7` reduces to `x`, so `Π π̄ = x²`.
-/

open Polynomial Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6 CompPoly Valued

namespace Adr62P6RedHyp

/-! ### The data -/

/-- A `Poly ℚ` from integer coefficients. -/
def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))

/-- `y³ + g(x)`, `g = −x³ − 1`. -/
def CF : Curve ℚ := ⟨3, [oz [-1, 0, 0, -1], 0, 0]⟩

def wP (μ α y : List ℤ) (e : ℕ) : PlaceWK ℚ Unit :=
  { (default : PlaceWK ℚ Unit) with μ := oz μ, α := oz α, e := e, ys := [oz y] }

def sGen (e₂ : ℕ) (π₂ : List ℤ) (α₂ : List ℤ) : WSuppK ℚ Unit :=
  ⟨[⟨oz [0, 1], [wP [0, 1] [] [1] 1], []⟩, ⟨oz π₂, [wP [0, 1] α₂ [] e₂], []⟩],
    ⟨oz [0, 1], [wP [-1, 1] [] [0, 1] 1, wP [1, 1, 1] [] [0, 1] 1], []⟩⟩

/-- The support of the test: `P₁` (`x = 0`), `P₂` (`x = −1`, `e = 3`), the places at infinity. -/
def sF : WSuppK ℚ Unit := sGen 3 [1, 1] [-1]
/-- `P₂` mislabelled `e = 1`. -/
def sMis : WSuppK ℚ Unit := sGen 1 [1, 1] [-1]
/-- The second fibre `x − 7` (≡ `x` mod 7). -/
def sCol : WSuppK ℚ Unit := sGen 3 [-7, 1] [7]

/-! ### Reductions (any `p`) -/

noncomputable def intPoly {L : Type} [Field L] (cs : List ℤ) : L[X] :=
  ∑ k ∈ Finset.range cs.length, Polynomial.C ((cs.getD k 0 : ℤ) : L) * X ^ k

lemma coeff_intPoly {L : Type} [Field L] (cs : List ℤ) (k : ℕ) :
    (intPoly (L := L) cs).coeff k = ((cs.getD k 0 : ℤ) : L) := by
  classical
  rw [intPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by simpa using h)]; simp

lemma toPoly_oz (cs : List ℤ) : CPolynomial.toPoly (oz cs) = intPoly cs := by
  ext k
  rw [oz, Risch.AlgC.M3.toPoly_ofList_coeff, coeff_intPoly, show (0 : ℚ) = ((0 : ℤ) : ℚ) by simp, List.getD_map]

variable (p : ℕ) [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

abbrev Rq : DegOnePrime ℚ := Risch.K0.G5C.Rp p
noncomputable abbrev σq : ℚ →+* ℚ_[p] := algebraMap ℚ ℚ_[p]

lemma rd_natCast (n : ℕ) : Risch.JacK.rd ((n : 𝕂)) = (n : 𝓀[𝕂]) := by
  induction n with
  | zero => simp [rd_zero']
  | succ n ih =>
    push_cast
    rw [Risch.JacK.rd_add (IsUltrametricDist.norm_natCast_le_one 𝕂 n) (by simp), ih, Risch.JacK.rd_one]

lemma rd_intCast (z : ℤ) : Risch.JacK.rd ((z : 𝕂)) = (z : 𝓀[𝕂]) := by
  rcases z with n | n
  · simpa using rd_natCast p n
  · rw [Int.cast_negSucc, Int.cast_negSucc, Risch.JacK.rd_neg (by
      simpa using IsUltrametricDist.norm_natCast_le_one 𝕂 (n + 1)), ← rd_natCast p (n + 1)]

lemma rd_embσ_intCast (z : ℤ) : Risch.JacK.rd (embσ (σq p) (z : ℚ)) = (z : 𝓀[𝕂]) := by
  rw [map_intCast]; exact rd_intCast p z

lemma redPoly_oz (cs : List ℤ) : redPolyσ (σq p) (CPolynomial.toPoly (oz cs)) = intPoly cs := by
  ext k
  rw [redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map, toPoly_oz, coeff_intPoly, coeff_intPoly,
    rd_embσ_intCast]

theorem toPoly_CF : CF.toPoly = X ^ 3 + Polynomial.C (intPoly [-1, 0, 0, -1]) := by
  ext i j
  rw [Risch.GC.K.coeff_toPoly_curve CF rfl, coeff_add, coeff_X_pow, coeff_C]
  rcases i with _ | _ | _ | _ | i
  · simp [lget, CF, toPoly_oz]
  · simp [lget, CF]
  · simp [lget, CF]
  · simp [CF]
  · simp [show i + 4 ≠ 3 by omega, lget, CF]

/-- `F̄ = y³ + ḡ(x)`, `ḡ = −x³ − 1`. -/
theorem Fbar : redBivσ (σq p) CF.toPoly = X ^ 3 + Polynomial.C (-X ^ 3 - 1 : 𝓀[𝕂][X]) := by
  ext i j
  rw [coeff_coeff_redBivσ, toPoly_CF]
  simp only [coeff_add, coeff_X_pow, coeff_C, coeff_zero, zero_add, add_zero]
  rcases i with _ | _ | _ | _ | i
  · simp only [show (0 : ℕ) ≠ 3 by norm_num, ↓reduceIte, coeff_zero, zero_add, coeff_intPoly]
    rw [rd_embσ_intCast]
    simp only [coeff_sub, coeff_neg, coeff_X_pow, coeff_one]
    rcases j with _ | _ | _ | _ | j <;> simp
  · simp [rd_zero']
  · simp [rd_zero']
  · simp only [↓reduceIte, show (3 : ℕ) ≠ 0 by norm_num, coeff_zero, add_zero, coeff_one]
    split_ifs
    · rw [map_one]; exact Risch.JacK.rd_one
    · rw [map_zero, rd_zero']
  · simp [show i + 4 ≠ 3 by omega, rd_zero']

variable {p}

section Eval

variable {L : Type} [Field L]

theorem evalAt_cubic (g : L[X]) (ξ η : L) : evalAt (X ^ 3 + Polynomial.C g) ξ η = η ^ 3 + g.eval ξ := by
  simp [evalAt]

theorem dY_cubic (g : L[X]) (ξ η : L) : evalAt (derivative (X ^ 3 + Polynomial.C g)) ξ η = 3 * η ^ 2 := by
  rw [derivative_add, derivative_X_pow, derivative_C, add_zero]
  simp [evalAt]

theorem dXL_cubic (g : L[X]) : dXL (X ^ 3 + Polynomial.C g) = Polynomial.C (derivative g) := by
  ext1 i
  rw [coeff_dXL', coeff_add, coeff_X_pow, coeff_C, coeff_C]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · simp only [show i ≠ 0 by omega, ↓reduceIte, add_zero]
    split_ifs <;> simp

theorem dX_cubic (g : L[X]) (ξ η : L) : evalAt (dXL (X ^ 3 + Polynomial.C g)) ξ η = (derivative g).eval ξ := by
  rw [dXL_cubic]; simp [evalAt]

theorem fibre_cubic (g : L[X]) (x : L) :
    (X ^ 3 + Polynomial.C g).map (evalRingHom x) = X ^ 3 + Polynomial.C (g.eval x) := by
  simp

theorem topF_cubic (g : L[X]) : topF 3 (X ^ 3 + Polynomial.C g) = X ^ 3 + Polynomial.C (g.coeff 3) := by
  simp only [topF, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_add, coeff_X_pow, coeff_C]
  norm_num
  rw [← C_mul_X_pow_eq_monomial, ← monomial_zero_left]; simp; ring

lemma g_eval (x : L) : (-X ^ 3 - 1 : L[X]).eval x = -x ^ 3 - 1 := by simp
lemma g_deriv (x : L) : (derivative (-X ^ 3 - 1 : L[X])).eval x = -3 * x ^ 2 := by
  simp only [derivative_sub, derivative_neg, derivative_X_pow, derivative_one, sub_zero, eval_neg, eval_mul,
    eval_C, eval_pow, eval_X]
  push_cast; ring
lemma g_coeff3 : (-X ^ 3 - 1 : L[X]).coeff 3 = -1 := by
  rw [coeff_sub, coeff_neg, coeff_X_pow, coeff_one]; norm_num

/-- A root with nonzero derivative is simple. -/
lemma mult_le_one (q : L[X]) (hq : q ≠ 0) (y : L) (h : (derivative q).eval y ≠ 0) : q.rootMultiplicity y ≤ 1 := by
  by_contra hlt
  push Not at hlt
  exact h ((one_lt_rootMultiplicity_iff_isRoot hq).1 hlt).2

lemma ptCond_one (G : L[X][X]) (x y : L) (hG : G.map (evalRingHom x) ≠ 0) (h0 : evalAt G x y = 0)
    (h1 : evalAt (derivative G) x y ≠ 0) : PtCondP G 1 x y := by
  refine ⟨h0, fun _ => h1, fun h => absurd rfl h, mult_le_one _ hG y ?_⟩
  rwa [derivative_map]

/-- **Smoothness of `y³ + g(x)`** (projective closure), when `3 ≠ 0`, `g` is coprime to `g′` and `[x³]g = −1`
(as in `Test/Adr62NonVacuity.lean`). -/
theorem smooth_cubic (g : L[X]) (h3 : (3 : L) ≠ 0) (hg3 : g.coeff 3 = -1)
    (hcop : IsCoprime g (derivative g)) : SmoothProjP 3 (X ^ 3 + Polynomial.C g) := by
  constructor
  · intro ξ η h
    rw [evalAt_cubic] at h
    by_contra hb
    push Not at hb
    obtain ⟨h1, h2⟩ := hb
    rw [dX_cubic] at h1
    rw [dY_cubic] at h2
    have hη : η = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h h3
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    rw [hη] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (eval ξ) hab
    simp only [eval_add, eval_mul, h, h1, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  · intro β hβ
    left
    rw [topF_cubic, hg3] at hβ ⊢
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hβ
    simp only [derivative_add, derivative_X_pow, derivative_C, add_zero, eval_mul, eval_pow, eval_X]
    have hβ0 : β ≠ 0 := by rintro rfl; norm_num at hβ
    rw [eval_C]
    push_cast
    exact mul_ne_zero h3 (pow_ne_zero _ hβ0)

lemma g_coprime (h3 : (3 : L) ≠ 0) : IsCoprime (-X ^ 3 - 1 : L[X]) (derivative (-X ^ 3 - 1 : L[X])) := by
  have hd : derivative (-X ^ 3 - 1 : L[X]) = -(Polynomial.C 3 * X ^ 2) := by
    simp only [derivative_sub, derivative_neg, derivative_X_pow, derivative_one, sub_zero]
    norm_num
  have h : Polynomial.C (3 : L)⁻¹ * Polynomial.C 3 = 1 := by rw [← C_mul, inv_mul_cancel₀ h3, C_1]
  refine ⟨-1, Polynomial.C (3 : L)⁻¹ * X, ?_⟩
  rw [hd]
  linear_combination (-X ^ 3 : L[X]) * h

lemma intPoly_eval (cs : List ℤ) (t : L) :
    (intPoly (L := L) cs).eval t = ∑ k ∈ Finset.range cs.length, ((cs.getD k 0 : ℤ) : L) * t ^ k := by
  simp [intPoly, eval_finset_sum]

end Eval


section Pts

variable {L : Type} [Field L]

lemma intPoly_01 : intPoly (L := L) [0, 1] = X := by
  ext k; rw [coeff_intPoly, coeff_X]; rcases k with _ | _ | k <;> simp
lemma intPoly_11 : intPoly (L := L) [1, 1] = X + 1 := by
  ext k; rw [coeff_intPoly, coeff_add, coeff_X, coeff_one]; rcases k with _ | _ | k <;> simp
lemma intPoly_nil (t : L) : (intPoly (L := L) []).eval t = 0 := by simp [intPoly]
lemma intPoly_c (c : ℤ) (t : L) : (intPoly (L := L) [c]).eval t = c := by simp [intPoly]

/-- The affine point conditions on the cubic, `e = 1`. -/
lemma pt_unram (h3 : (3 : L) ≠ 0) :
    PtCondP (X ^ 3 + Polynomial.C (-X ^ 3 - 1 : L[X])) 1 0 1 := by
  refine ptCond_one _ 0 1 ?_ ?_ ?_
  · rw [fibre_cubic]; exact (monic_X_pow_add_C _ (by norm_num)).ne_zero
  · rw [evalAt_cubic, g_eval]; ring
  · rw [dY_cubic]; simpa using h3

/-- The ramified flex, `e = 3`. -/
lemma pt_ram (h3 : (3 : L) ≠ 0) :
    PtCondP (X ^ 3 + Polynomial.C (-X ^ 3 - 1 : L[X])) 3 (-1) 0 := by
  refine ⟨by rw [evalAt_cubic, g_eval]; ring, fun h => absurd h (by norm_num), fun _ => ⟨?_, ?_⟩, ?_⟩
  · rw [dY_cubic]; ring
  · rw [dX_cubic, g_deriv]; simpa using h3
  · rw [fibre_cubic, g_eval]
    have : (X ^ 3 + Polynomial.C (-(-1 : L) ^ 3 - 1) : L[X]) = (X - Polynomial.C 0) ^ 3 := by simp; ring
    rw [this, rootMultiplicity_X_sub_C_pow]

/-- A point at infinity of the cubic: `t³ = 1`. -/
lemma pt_inf (h3 : (3 : L) ≠ 0) (t : L) (ht : t ^ 3 = 1) :
    PtCondP (Fst 3 (X ^ 3 + Polynomial.C (-X ^ 3 - 1 : L[X]))) 1 0 t := by
  have htop : (Fst 3 (X ^ 3 + Polynomial.C (-X ^ 3 - 1 : L[X]))).map (evalRingHom 0) = X ^ 3 - 1 := by
    rw [Fst_map_eval_zero, topF_cubic, g_coeff3]; simp [sub_eq_add_neg]
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  refine ptCond_one _ 0 t ?_ ?_ ?_
  · rw [htop]; exact (monic_X_pow_sub_C _ (by norm_num)).ne_zero
  · rw [evalAt, htop]; simp [ht]
  · rw [evalAt, ← derivative_map, htop, derivative_sub, derivative_one, sub_zero, derivative_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    norm_num
    exact ⟨h3, ht0⟩

end Pts

/-! ### The tests -/

lemma isInt_intCast (q : ℕ) [Fact q.Prime] (z : ℤ) : (Rq q).isInt (z : ℚ) = true := by
  have h1 : 1 % q = 1 := Nat.mod_eq_of_lt (Fact.out : q.Prime).one_lt
  simp [Rq, Risch.K0.G5C.Rp, h1]

lemma coeff_CF_int (i j : ℕ) : ∃ z : ℤ, (CF.toPoly.coeff i).coeff j = z := by
  rw [Risch.GC.K.coeff_toPoly_curve CF rfl]
  rcases i with _ | _ | _ | _ | i
  · exact ⟨([-1, 0, 0, -1] : List ℤ).getD j 0, by simp [lget, CF, toPoly_oz, coeff_intPoly]⟩
  · exact ⟨0, by simp [lget, CF]⟩
  · exact ⟨0, by simp [lget, CF]⟩
  · by_cases hj : j = 0
    · exact ⟨1, by simp [CF, hj]⟩
    · exact ⟨0, by simp [CF, coeff_one, hj]⟩
  · exact ⟨0, by simp [CF, lget, show i + 4 ≠ 3 by omega]⟩

lemma intF (q : ℕ) [Fact q.Prime] : BivIntK (Rq q) CF.toPoly := by
  intro i j
  obtain ⟨z, hz⟩ := coeff_CF_int i j
  rw [hz]; exact isInt_intCast q z

lemma hR (q : ℕ) [Fact q.Prime] : (Rq q).Realizes (σq q) := Risch.K0.G5C.realizes_alg (p := q)

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

lemma three_ne_zero7 : (3 : 𝓀[PadicAlgCl 7]) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff (𝓀[PadicAlgCl 7]) 7 3).1 (by exact_mod_cast h)
  norm_num at this

lemma three_eq_zero3 : (3 : 𝓀[PadicAlgCl 3]) = 0 := by
  exact_mod_cast (CharP.cast_eq_zero_iff (𝓀[PadicAlgCl 3]) 3 3).2 dvd_rfl

lemma seven_eq_zero7 : (7 : 𝓀[PadicAlgCl 7]) = 0 := by
  exact_mod_cast (CharP.cast_eq_zero_iff (𝓀[PadicAlgCl 7]) 7 7).2 dvd_rfl

lemma red_oz7 (cs : List ℤ) : redPolyσ (σq 7) (CPolynomial.toPoly (oz cs)) = intPoly cs := redPoly_oz 7 cs

lemma fbar_fibre_ne (q : ℕ) [Fact q.Prime] (x : 𝓀[PadicAlgCl q]) :
    (redBivσ (σq q) CF.toPoly).map (evalRingHom x) ≠ 0 := by
  rw [Fbar, fibre_cubic]
  exact (monic_X_pow_add_C _ (by norm_num)).ne_zero

noncomputable abbrev F7 : 𝓀[PadicAlgCl 7][X][X] := redBivσ (p := 7) (σq 7) CF.toPoly
noncomputable abbrev r7 (a : CPolynomial ℚ) : 𝓀[PadicAlgCl 7][X] := redPolyσ (p := 7) (σq 7) (CPolynomial.toPoly a)

lemma qInt7 (cs : List ℤ) (h : polyIntK (Rq 7) (oz cs) = true) : QIntσ (σq 7) (CPolynomial.toPoly (oz cs)) :=
  qInt_toPolyσ (Rq 7) (hR 7) (oz cs) h

/-- **Test 1: at `p = 7` the hypotheses hold.** -/
theorem redHyp_7 : RedHypP (Rq 7) (σq 7) CF sF where
  intF := intF 7
  good := by
    show SmoothProjP 3 F7
    rw [F7, Fbar]; exact smooth_cubic _ three_ne_zero7 g_coeff3 (g_coprime three_ne_zero7)
  topSep := by
    show (topF 3 F7).Separable
    rw [F7, Fbar, topF_cubic, g_coeff3, map_neg, map_one, ← sub_eq_add_neg, ← C_1]
    exact separable_X_pow_sub_C 1 (by exact_mod_cast three_ne_zero7) one_ne_zero
  hint := by unfold Risch.AlgC.M2.HintK; decide +kernel
  hintInf := by decide +kernel
  piInt := by decide +kernel
  piSep := by
    show (r7 (Risch.AlgC.M2.piProdK sF)).Separable
    have hpi : CPolynomial.toPoly (Risch.AlgC.M2.piProdK sF) =
        CPolynomial.toPoly (oz [0, 1]) * CPolynomial.toPoly (oz [1, 1]) := by
      simp [Risch.AlgC.M2.piProdK, sF, sGen, CPolynomial.toPoly_mul]
    rw [r7, hpi, redPoly_mulσ (qInt7 _ (by decide +kernel)) (qInt7 _ (by decide +kernel)), red_oz7, red_oz7,
      intPoly_01, intPoly_11]
    exact separable_X.mul (separable_X_add_C 1) ⟨-1, 1, by ring⟩
  ok := by
    show ∀ fw ∈ sF.fins, ∀ w ∈ fw.places, ∀ t : 𝓀[PadicAlgCl 7], (r7 w.μ).eval t = 0 →
      PtCondP F7 w.e ((r7 w.α).eval t) ((r7 (lget w.ys 0)).eval t)
    intro fw hfw w hw t ht
    have h1 : fw.places = [wP [0, 1] [] [1] 1] ∨ fw.places = [wP [0, 1] [-1] [] 3] := by
      simp only [sF, sGen, List.mem_cons, List.not_mem_nil, or_false] at hfw
      rcases hfw with rfl | rfl <;> simp
    rcases h1 with h1 | h1 <;> rw [h1, List.mem_singleton] at hw <;> subst hw <;>
      simp only [r7, wP, lget, List.getD_cons_zero, red_oz7, intPoly_01, eval_X] at ht ⊢ <;> subst ht <;>
      rw [F7, Fbar, intPoly_nil, intPoly_c]
    · exact_mod_cast pt_unram three_ne_zero7
    · exact_mod_cast pt_ram three_ne_zero7
  okInf := by
    show ∀ w ∈ sF.inf.places, w.e = 1 ∧ ∀ t : 𝓀[PadicAlgCl 7], (r7 w.μ).eval t = 0 →
      PtCondP (Fst CF.n F7) 1 ((r7 w.α).eval t) ((r7 (lget w.ys 0)).eval t)
    intro w hw
    simp only [sF, sGen, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> refine ⟨rfl, fun t ht => ?_⟩ <;>
      simp only [r7, wP, lget, List.getD_cons_zero, red_oz7, intPoly_01, intPoly_nil, eval_X] at ht ⊢ <;>
      rw [show CF.n = 3 from rfl, F7, Fbar] <;> refine pt_inf three_ne_zero7 t ?_ <;>
      simp only [intPoly_eval, List.length, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
        List.getD_cons_succ] at ht <;> push_cast at ht
    · linear_combination (t ^ 2 + t + 1) * ht
    · linear_combination (t - 1) * ht

/-- **Test 2: at `p = 3`, `good` fails**: `F̄ = (y − x − 1)³` is singular at `(0, 1)`. -/
theorem not_redHyp_3 (s : WSuppK ℚ Unit) : ¬ RedHypP (Rq 3) (σq 3) CF s := by
  intro h
  have hg : SmoothProjP 3 (redBivσ (p := 3) (σq 3) CF.toPoly) := h.good
  rw [Fbar] at hg
  have := hg.1 0 1 (by rw [evalAt_cubic, g_eval]; ring)
  rw [dX_cubic, dY_cubic, g_deriv, three_eq_zero3] at this
  simp at this

/-- **Test 3: a mislabelled ramification fails `ok`**: `P₂` with `e = 1` needs `F̄_y ≠ 0` at `(−1, 0)`. -/
theorem not_redHyp_mislabel : ¬ RedHypP (Rq 7) (σq 7) CF sMis := by
  intro h
  have hok : ∀ fw ∈ sMis.fins, ∀ w ∈ fw.places, ∀ t : 𝓀[PadicAlgCl 7], (r7 w.μ).eval t = 0 →
      PtCondP F7 w.e ((r7 w.α).eval t) ((r7 (lget w.ys 0)).eval t) := h.ok
  have := hok ⟨oz [1, 1], [wP [0, 1] [-1] [] 1], []⟩ (by simp [sMis, sGen]) (wP [0, 1] [-1] [] 1) (by simp) 0
    (by simp only [r7, wP, red_oz7, intPoly_01, eval_X])
  simp only [r7, wP, lget, List.getD_cons_zero, red_oz7, intPoly_nil, intPoly_c] at this
  rw [F7, Fbar] at this
  have h1 := this.2.1 rfl
  rw [dY_cubic] at h1
  simp at h1

/-- **Test 4: colliding fibres fail `piSep`**: `x · (x − 7) ≡ x²` mod 7. -/
theorem not_redHyp_collide : ¬ RedHypP (Rq 7) (σq 7) CF sCol := by
  intro h
  have hs : (r7 (Risch.AlgC.M2.piProdK sCol)).Separable := h.piSep
  have hpi : CPolynomial.toPoly (Risch.AlgC.M2.piProdK sCol) =
      CPolynomial.toPoly (oz [0, 1]) * CPolynomial.toPoly (oz [-7, 1]) := by
    simp [Risch.AlgC.M2.piProdK, sCol, sGen, CPolynomial.toPoly_mul]
  rw [r7, hpi, redPoly_mulσ (qInt7 _ (by decide +kernel)) (qInt7 _ (by decide +kernel)), red_oz7, red_oz7] at hs
  have h7 : intPoly (L := 𝓀[PadicAlgCl 7]) [-7, 1] = X := by
    ext k; rw [coeff_intPoly, coeff_X]
    rcases k with _ | _ | k
    · simp only [List.getD_cons_zero]; push_cast; rw [seven_eq_zero7]; simp
    · simp
    · simp
  rw [intPoly_01, h7] at hs
  have := rootMultiplicity_le_one_of_separable hs 0
  rw [show (X * X : 𝓀[PadicAlgCl 7][X]) = (X - Polynomial.C 0) ^ 2 by simp; ring,
    rootMultiplicity_X_sub_C_pow] at this
  omega

end Adr62P6RedHyp

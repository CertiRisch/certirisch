import Risch.AlgC.M4.P7.PrimeAuxP
import Risch.AlgC.M4.P7.SpecGlobP
import Risch.AlgC.M4.P6.RedHyp

/-!
# ADR 0062 P7 (C, step 3): reading the tests mod `p`

`red_evalPtK`: the reduction of `G(α(t), y(t))`, evaluated at `t̄`, is `Ḡ(ᾱ(t̄), ȳ(t̄))` (through an integral lift of
`t̄`, `rd_eval`, `eval₂_evalPtK` and `rd_evalAt`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued CompPoly Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.JacK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Red

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

local notation "𝕂" => PadicAlgCl R.p

include hR in
lemma redPoly_eval_lift (P : Poly K) (hP : polyIntK R P = true) (x : 𝒪[𝕂]) :
    (redPolyσ σ (CPolynomial.toPoly P)).eval (resK x) = rd ((CPolynomial.toPoly P).eval₂ (embσ σ) (x : 𝕂)) := by
  have hI : IntPoly ((CPolynomial.toPoly P).map (embσ σ)) := intPoly_toKKσ σ _ (qInt_toPolyσ R hR P hP)
  rw [← eval_map, rd_eval hI ((Risch.JacK.mem_integer_iff' _).1 x.2), rd_coe]
  rfl

include hR in
/-- **The reduction of `G(α, y)` at a residue.** -/
theorem red_evalPtK (G : List (Poly K)) (hG : ∀ i j, ‖σ (((bivL G).coeff i).coeff j)‖ ≤ 1) (α y : Poly K)
    (hα : polyIntK R α = true) (hy : polyIntK R y = true) (hH : polyIntK R (evalPtK G α y) = true)
    (t : Valued.ResidueField 𝕂) :
    (redPolyσ σ (CPolynomial.toPoly (evalPtK G α y))).eval t =
      evalAt (redBivσ σ (bivL G)) ((redPolyσ σ (CPolynomial.toPoly α)).eval t)
        ((redPolyσ σ (CPolynomial.toPoly y)).eval t) := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective t
  have hθ : ‖(x : 𝕂)‖ ≤ 1 := (Risch.JacK.mem_integer_iff' _).1 x.2
  rw [show IsLocalRing.residue 𝒪[𝕂] x = resK x from rfl, redPoly_eval_lift R hR _ hH, redPoly_eval_lift R hR _ hα,
    redPoly_eval_lift R hR _ hy, eval₂_evalPtK, ← bivσ_map_psi σ _ hG, ← bivσ_map_red σ _ hG]
  refine rd_evalAt (bivσ σ (bivL G)) ?_ ?_
  · rw [← eval_map]; exact norm_eval_le_one (intPoly_toKKσ σ _ (qInt_toPolyσ R hR α hα)) hθ
  · rw [← eval_map]; exact norm_eval_le_one (intPoly_toKKσ σ _ (qInt_toPolyσ R hR y hy)) hθ

end Red

section Comm

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

lemma norm_natCast_add_one (i : ℕ) : ‖σ ((i : K) + 1)‖ ≤ 1 := by
  rw [map_add, map_natCast, map_one, show ((i : ℚ_[p]) + 1) = (((i : ℤ) + 1 : ℤ) : ℚ_[p]) by push_cast; ring]
  exact Padic.norm_int_le_one _

lemma int_derivative (P : K[X][X]) (hP : ∀ i j, ‖σ ((P.coeff i).coeff j)‖ ≤ 1) :
    ∀ i j, ‖σ (((derivative P).coeff i).coeff j)‖ ≤ 1 := fun i j => by
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C, map_mul, norm_mul]
  exact mul_le_one₀ (hP _ _) (norm_nonneg _) (norm_natCast_add_one σ i)

/-- Reduction commutes with `∂_y`. -/
lemma redBivσ_derivative (P : K[X][X]) (hP : ∀ i j, ‖σ ((P.coeff i).coeff j)‖ ≤ 1) :
    redBivσ σ (derivative P) = derivative (redBivσ σ P) := by
  have hinj : Function.Injective (mapRingHom (mapRingHom ψ)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ psi_injective)
  have hb : bivσ σ (derivative P) = derivative (bivσ σ P) := hinj (a₁ := bivσ σ (derivative P))
      (a₂ := derivative (bivσ σ P)) (by
    simp only [coe_mapRingHom]
    rw [bivσ_map_psi σ _ (int_derivative σ P hP), ← derivative_map, ← bivσ_map_psi σ _ hP, derivative_map])
  rw [← bivσ_map_red σ _ (int_derivative σ P hP), hb, ← derivative_map, bivσ_map_red σ _ hP]

lemma int_dXL (P : K[X][X]) (hP : ∀ i j, ‖σ ((P.coeff i).coeff j)‖ ≤ 1) :
    ∀ i j, ‖σ (((dXL P).coeff i).coeff j)‖ ≤ 1 := fun i j => by
  rw [coeff_dXL', coeff_derivative, show ((j : K) + 1) = (j : K) + 1 from rfl, map_mul, norm_mul]
  exact mul_le_one₀ (hP _ _) (norm_nonneg _) (norm_natCast_add_one σ j)

/-- Reduction commutes with `∂_x`. -/
lemma redBivσ_dXL (P : K[X][X]) (hP : ∀ i j, ‖σ ((P.coeff i).coeff j)‖ ≤ 1) :
    redBivσ σ (dXL P) = dXL (redBivσ σ P) := by
  have hinj : Function.Injective (mapRingHom (mapRingHom ψ)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ psi_injective)
  have hb : bivσ σ (dXL P) = dXR (bivσ σ P) := hinj (a₁ := bivσ σ (dXL P)) (a₂ := dXR (bivσ σ P)) (by
    simp only [coe_mapRingHom]
    rw [bivσ_map_psi σ _ (int_dXL σ P hP), dXR_map, bivσ_map_psi σ _ hP, dXR_eq_dXL, dXL_map])
  rw [← bivσ_map_red σ _ (int_dXL σ P hP), hb, dXR_map, bivσ_map_red σ _ hP, dXR_eq_dXL]

end Comm

section Pt

/-- `μ ∣ H` with an `R`-integral quotient. -/
def divTestK (R : DegOnePrime K) (μ H : Poly K) : Bool :=
  (H.divByMonic μ) * μ == H && polyIntK R (H.divByMonic μ)

/-- `∂_y^e`, on lists. -/
def csDn (e : ℕ) (G : List (Poly K)) : List (Poly K) := csD^[e] G

/-- **The point test** for a witness `(μ, α, y₀, e)` on `G`. -/
def ptTestP (R : DegOnePrime K) (G : List (Poly K)) (e : ℕ) (μ α y : Poly K) : Bool :=
  polyIntK R μ && polyIntK R α && polyIntK R y && polyIntK R (evalPtK G α y) && divTestK R μ (evalPtK G α y) &&
  (if e = 1 then copTestK R μ (evalPtK (csD G) α y)
    else polyIntK R (evalPtK (csD G) α y) && divTestK R μ (evalPtK (csD G) α y) &&
      copTestK R μ (evalPtK (dxL G) α y)) &&
  copTestK R μ (evalPtK (csDn e G) α y)

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

include hR in
lemma divTest_sound (μ H : Poly K) (h : divTestK R μ H = true) (hμ : polyIntK R μ = true)
    (t : Valued.ResidueField (PadicAlgCl R.p)) (ht : (redPolyσ σ (CPolynomial.toPoly μ)).eval t = 0) :
    (redPolyσ σ (CPolynomial.toPoly H)).eval t = 0 := by
  simp only [divTestK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hq, hqi⟩ := h
  rw [← hq, CPolynomial.toPoly_mul, redPoly_mulσ (qInt_toPolyσ R hR _ hqi) (qInt_toPolyσ R hR _ hμ), eval_mul, ht,
    mul_zero]

lemma bivL_csDn (e : ℕ) (G : List (Poly K)) : bivL (csDn e G) = derivative^[e] (bivL G) := by
  induction e generalizing G with
  | zero => rfl
  | succ e ih =>
    rw [csDn, Function.iterate_succ_apply', Function.iterate_succ_apply', ← csDn, bivL_csD, ih]

lemma int_iterate_derivative {p : ℕ} [Fact p.Prime] (σ' : K →+* ℚ_[p]) (e : ℕ) (P : K[X][X])
    (hP : ∀ i j, ‖σ' ((P.coeff i).coeff j)‖ ≤ 1) : ∀ i j, ‖σ' (((derivative^[e] P).coeff i).coeff j)‖ ≤ 1 := by
  induction e with
  | zero => exact hP
  | succ e ih => rw [Function.iterate_succ_apply']; exact int_derivative σ' _ ih

lemma redBivσ_iterate_derivative {p : ℕ} [Fact p.Prime] (σ' : K →+* ℚ_[p]) (e : ℕ) (P : K[X][X])
    (hP : ∀ i j, ‖σ' ((P.coeff i).coeff j)‖ ≤ 1) :
    redBivσ σ' (derivative^[e] P) = derivative^[e] (redBivσ σ' P) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', redBivσ_derivative σ' _
      (int_iterate_derivative σ' e P hP), ih]

include hR in
/-- **The point test gives the point conditions mod `p`** at every root of `μ̄`. -/
theorem ptTest_sound (G : List (Poly K)) (hG : ∀ i j, ‖σ (((bivL G).coeff i).coeff j)‖ ≤ 1) (e : ℕ)
    (μ α y : Poly K) (h : ptTestP R G e μ α y = true) (t : Valued.ResidueField (PadicAlgCl R.p))
    (ht : (redPolyσ σ (CPolynomial.toPoly μ)).eval t = 0) :
    P6.PtCondP (redBivσ σ (bivL G)) e ((redPolyσ σ (CPolynomial.toPoly α)).eval t)
      ((redPolyσ σ (CPolynomial.toPoly y)).eval t) := by
  simp only [ptTestP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hμ, hα⟩, hy⟩, hH0⟩, hdiv0⟩, hmid⟩, hcopE⟩ := h
  have hGd : ∀ i j, ‖σ (((bivL (csD G)).coeff i).coeff j)‖ ≤ 1 := by
    rw [bivL_csD]; exact int_derivative σ _ hG
  have hGx : ∀ i j, ‖σ (((bivL (dxL G)).coeff i).coeff j)‖ ≤ 1 := by
    rw [bivL_dxL]; exact int_dXL σ _ hG
  have hGe : ∀ i j, ‖σ (((bivL (csDn e G)).coeff i).coeff j)‖ ≤ 1 := by
    rw [bivL_csDn]; exact int_iterate_derivative σ e _ hG
  have hcopInt : ∀ a b, copTestK R a b = true → polyIntK R b = true := fun a b hc => by
    simp only [copTestK, Bool.and_eq_true] at hc; exact hc.2
  refine ⟨?_, fun he => ?_, fun he => ?_, ?_⟩
  · rw [← red_evalPtK R hR G hG α y hα hy hH0]; exact divTest_sound R hR μ _ hdiv0 hμ t ht
  · rw [if_pos he] at hmid
    have := copTest_sound R hR μ _ hmid t ht
    rwa [red_evalPtK R hR (csD G) hGd α y hα hy (hcopInt _ _ hmid), bivL_csD, redBivσ_derivative σ _ hG] at this
  · rw [if_neg he] at hmid
    simp only [Bool.and_eq_true] at hmid
    obtain ⟨⟨hHy, hdy⟩, hcx⟩ := hmid
    refine ⟨?_, ?_⟩
    · have := divTest_sound R hR μ _ hdy hμ t ht
      rwa [red_evalPtK R hR (csD G) hGd α y hα hy hHy, bivL_csD, redBivσ_derivative σ _ hG] at this
    · have := copTest_sound R hR μ _ hcx t ht
      rwa [red_evalPtK R hR (dxL G) hGx α y hα hy (hcopInt _ _ hcx), bivL_dxL, redBivσ_dXL σ _ hG] at this
  · have hne := copTest_sound R hR μ _ hcopE t ht
    rw [red_evalPtK R hR (csDn e G) hGe α y hα hy (hcopInt _ _ hcopE), bivL_csDn,
      redBivσ_iterate_derivative σ e _ hG, evalAt, ← iterate_derivative_map] at hne
    by_contra hlt
    exact hne (isRoot_iterate_derivative_of_lt_rootMultiplicity (not_le.1 hlt))

include hR in
/-- The coprimality test gives coprime reductions. -/
lemma copTest_coprime (a b : Poly K) (h : copTestK R a b = true) :
    IsCoprime (redPolyσ σ (CPolynomial.toPoly a)) (redPolyσ σ (CPolynomial.toPoly b)) := by
  simp only [copTestK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hg, hs⟩, ht'⟩, ha⟩, hb⟩ := h
  obtain ⟨hchk, -⟩ := Risch.Run.gcdWit_check a b
  simp only [Risch.Run.GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hid := congrArg CPolynomial.toPoly hchk.2
  rw [hg, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_one] at hid
  have qs := qInt_toPolyσ R hR _ hs
  have qt := qInt_toPolyσ R hR _ ht'
  have qa := qInt_toPolyσ R hR _ ha
  have qb := qInt_toPolyσ R hR _ hb
  have hred := congrArg (redPolyσ σ) hid
  rw [redPoly_addσ (qInt_mulσ qs qa) (qInt_mulσ qt qb), redPoly_mulσ qs qa, redPoly_mulσ qt qb, redPoly_oneσ] at hred
  exact ⟨_, _, hred⟩

include hR in
lemma polyIntK_pCK (x : K) (hx : pIntK R x = true) : polyIntK R (Risch.GC.pCK x) = true := by
  rw [polyIntK_iff R hR]
  intro i
  rw [Risch.GC.pCK, CPolynomial.C_toPoly, coeff_C]
  split_ifs
  · exact hx
  · exact (isInt_zero_res_zeroσ R hR).1

include hR in
lemma polyIntK_pXK : polyIntK R (Risch.GC.pXK : Poly K) = true := by
  rw [polyIntK_iff R hR]
  intro i
  rw [Risch.GC.pXK, CPolynomial.X_toPoly, coeff_X]
  split_ifs
  · exact (hR.isInt_iff 1).2 (by simp)
  · exact (isInt_zero_res_zeroσ R hR).1

lemma redPolyσ_Cσ (x : K) : redPolyσ σ (Polynomial.C x) = Polynomial.C (Risch.JacK.rd (embσ σ x)) := by
  ext k
  rw [redPolyσ, Risch.JacK.coeff_redP, toKKσ, Polynomial.map_C, coeff_C, coeff_C]
  split_ifs
  · rfl
  · rw [show (0 : PadicAlgCl R.p) = ((0 : 𝒪[PadicAlgCl R.p]) : PadicAlgCl R.p) from rfl, Risch.JacK.rd_coe, map_zero]

include hR in
/-- The reduction of a fibre `G(x, T)`. -/
lemma redPoly_fibre (G : List (Poly K)) (hG : ∀ i j, ‖σ (((bivL G).coeff i).coeff j)‖ ≤ 1) (x : K)
    (hx : pIntK R x = true) (hH : polyIntK R (evalPtK G (Risch.GC.pCK x) Risch.GC.pXK) = true) :
    redPolyσ σ (CPolynomial.toPoly (evalPtK G (Risch.GC.pCK x) Risch.GC.pXK)) =
      (redBivσ σ (bivL G)).map (evalRingHom (Risch.JacK.rd (embσ σ x))) := by
  refine Polynomial.funext fun t => ?_
  rw [red_evalPtK R hR G hG _ _ (polyIntK_pCK R hR x hx) (polyIntK_pXK R hR) hH, Risch.GC.pCK,
    CPolynomial.C_toPoly, redPolyσ_Cσ, eval_C, Risch.GC.pXK, CPolynomial.X_toPoly, redPolyσ_X, eval_X, evalAt]

end Pt

end Risch.AlgC.M4.P7

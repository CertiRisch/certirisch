import Risch.AlgC.M4.P7.SmoothCertP

/-!
# ADR 0062 P7 (C, step 2): evaluating a bivariate at a polynomial point, computably

`compK q α = q(α)` and `evalPtK G α y = G(α(t), y(t))` on `Poly K` (through a computable `K →+* Poly K`), with
`toPoly` and the value at a root `θ`: `(evalPtK G α y)(θ) = G^τ(α(θ), y(θ))` (`eval₂_evalPtK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.AlgC.M4.P2

variable {K : Type} [Field K] [DecidableEq K]

/-- The constants, as a ring hom (computable). -/
def CK : K →+* Poly K where
  toFun := CPolynomial.C
  map_one' := CPolynomial.toPoly_injective (by rw [CPolynomial.C_toPoly, CPolynomial.toPoly_one, map_one])
  map_mul' a b := CPolynomial.toPoly_injective (by
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.C_toPoly, CPolynomial.C_toPoly, map_mul])
  map_zero' := CPolynomial.toPoly_injective (by rw [CPolynomial.C_toPoly, CPolynomial.toPoly_zero, map_zero])
  map_add' a b := CPolynomial.toPoly_injective (by
    rw [CPolynomial.toPoly_add, CPolynomial.C_toPoly, CPolynomial.C_toPoly, CPolynomial.C_toPoly, map_add])

/-- `q(α)`. -/
def compK (q α : Poly K) : Poly K := CPolynomial.eval₂ CK α q

lemma toPoly_compK (q α : Poly K) : CPolynomial.toPoly (compK q α) = (CPolynomial.toPoly q).comp (CPolynomial.toPoly α) := by
  rw [compK, CPolynomial.eval₂_toPoly, ← CPolynomial.ringEquiv_apply,
    show CPolynomial.ringEquiv (Polynomial.eval₂ CK α (CPolynomial.toPoly q)) =
      (CPolynomial.ringEquiv.toRingHom : Poly K →+* K[X]) (Polynomial.eval₂ CK α (CPolynomial.toPoly q)) from rfl,
    Polynomial.hom_eval₂, comp]
  congr 1
  ext c : 1
  simp [CK, CPolynomial.ringEquiv_apply, CPolynomial.C_toPoly]

/-- `G(α(t), y(t))` for `G = Σ G_j yʲ`. -/
def evalPtK (G : List (Poly K)) (α y : Poly K) : Poly K :=
  ((List.range G.length).map fun j => compK (G.getD j 0) α * y ^ j).sum

lemma list_sum_range' {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **The value at a root.** -/
theorem eval₂_evalPtK {T : Type} [Field T] (τ : K →+* T) (G : List (Poly K)) (α y : Poly K) (θ : T) :
    (CPolynomial.toPoly (evalPtK G α y)).eval₂ τ θ =
      evalAt ((bivL G).map (mapRingHom τ)) ((CPolynomial.toPoly α).eval₂ τ θ) ((CPolynomial.toPoly y).eval₂ τ θ) := by
  rw [evalPtK, ← CPolynomial.ringEquiv_apply,
    show CPolynomial.ringEquiv (List.map (fun j => compK (G.getD j 0) α * y ^ j) (List.range G.length)).sum =
      (CPolynomial.ringEquiv.toRingHom : Poly K →+* K[X])
        (List.map (fun j => compK (G.getD j 0) α * y ^ j) (List.range G.length)).sum from rfl,
    map_list_sum, List.map_map, ← Polynomial.coe_eval₂RingHom, map_list_sum, List.map_map, list_sum_range',
    evalAt, bivL, Polynomial.map_sum, Polynomial.map_sum, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
    CPolynomial.ringEquiv_apply, toPoly_compK, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, coe_mapRingHom, coe_evalRingHom,
    Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_comp]

section Cop

open Risch.GC.K Risch.G5.K

variable [CharZero K]

/-- **The coprimality test**: a `gcdWit` Bézout pair `s·a + t·b = 1` with everything `R`-integral. -/
def copTestK (R : DegOnePrime K) (a b : Poly K) : Bool :=
  let x := Risch.Run.gcdWit a b
  x.g == 1 && polyIntK R x.s && polyIntK R x.t && polyIntK R a && polyIntK R b

/-- **Soundness**: mod `p`, `ā` and `b̄` have no common root. -/
theorem copTest_sound (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (a b : Poly K) (h : copTestK R a b = true) (t : Valued.ResidueField (PadicAlgCl R.p))
    (ht : (redPolyσ σ (CPolynomial.toPoly a)).eval t = 0) : (redPolyσ σ (CPolynomial.toPoly b)).eval t ≠ 0 := by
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
  intro h0
  have := congrArg (Polynomial.eval t) hred
  rw [eval_add, eval_mul, eval_mul, ht, h0, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

/-- Integrality of finitely many polynomials holds past some bound. -/
theorem polyIntK_cofinite (D : DegOnePrimeSystem K) (L : List (Poly K)) :
    ∃ B₀, ∀ B, B₀ ≤ B → ∀ a ∈ L, polyIntK (D.find B 1) a = true := by
  obtain ⟨B₀, hB⟩ := cofinite_listK D 1 (L.flatMap fun a => (List.range (a.natDegree + 1)).map a.coeff)
  refine ⟨B₀, fun B hB0 a ha => ?_⟩
  have : Fact (D.find B 1).p.Prime := ⟨D.prime B 1⟩
  obtain ⟨σ, hσ⟩ := D.realizes B 1
  rw [polyIntK, List.all_eq_true]
  intro i hi
  by_cases h0 : a.coeff i = 0
  · rw [pIntK, h0]; exact (isInt_zero_res_zeroσ _ hσ).1
  · exact (hB B hB0 _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨i, hi, rfl⟩⟩) h0).1

/-- **Cofiniteness**: coprime `a`, `b` (not both `0`) pass the test past some bound. -/
theorem copTest_cofinite (D : DegOnePrimeSystem K) (a b : Poly K) (hab : a ≠ 0 ∨ b ≠ 0)
    (hcop : IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) :
    ∃ B₀, ∀ B, B₀ ≤ B → copTestK (D.find B 1) a b = true := by
  obtain ⟨B₀, hB⟩ := polyIntK_cofinite D [(Risch.Run.gcdWit a b).s, (Risch.Run.gcdWit a b).t, a, b]
  refine ⟨B₀, fun B hB0 => ?_⟩
  simp only [copTestK, gcdWit_g_eq_one a b hab hcop, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  exact ⟨⟨⟨hB B hB0 _ (by simp), hB B hB0 _ (by simp)⟩, hB B hB0 _ (by simp)⟩, hB B hB0 _ (by simp)⟩

end Cop

end Risch.AlgC.M4.P7

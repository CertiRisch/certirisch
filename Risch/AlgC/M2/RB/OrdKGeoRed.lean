import Risch.AlgC.M2.RB.OrdKGeo
import Risch.AlgC.M2.RB.ChainDefs
import Risch.AlgC.M1.OrdRedGeoRed
import Risch.G5.K.RedInt
import Risch.G5.K.RedGood2
import Risch.G5.K.NilDisc

/-!
# ADR 0058 part B, B3: reducing roots over `K` (milestone 1's `OrdRedGeoRed`, its `ℚ` half)

Milestone 1's `redP_prod`, `roots_redP`, `rd_injOn_roots`, `redP_X_pow_sub_C` are statements over `𝕂`
and are used as they are. Here, through `σ₀ : K →+* ℚ_[p]` with `R.Realizes σ₀`: `rd_aevalσ`,
`red_pt_factsσ`, `redPoly_finset_prodσ`, and under M2-D22's `SepRedK`: `sepRed_prodK`, `sep_fibreK`,
and `red_injK` (reduction is injective on the points over the listed fibres).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

include hR

/-- The reduction of `a(ξ)` for `R`-integral `a` and integral `ξ`. -/
lemma rd_aevalσ (a : Poly K) (ha : polyIntK R a = true) (ξ : 𝕂) (hξ : ‖ξ‖ ≤ 1) :
    Risch.JacK.rd ((CPolynomial.toPoly a).eval₂ (embσ σ₀) ξ) =
      (redPolyσ σ₀ (CPolynomial.toPoly a)).eval (Risch.JacK.rd ξ) := by
  rw [← eval_map, redPolyσ]
  exact Risch.JacK.rd_eval (intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR a ha)) hξ

/-- **A fibre point and its reduction.** -/
lemma red_pt_factsσ (n : ℕ) (hn : 0 < n) (f : Poly K) (hfi : polyIntK R f = true) (π : Poly K)
    (hπm : (CPolynomial.toPoly π).Monic) (hπi : polyIntK R π = true) (ξ η : 𝕂)
    (hπ : (CPolynomial.toPoly π).eval₂ (embσ σ₀) ξ = 0)
    (hη : η ^ n = (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ) :
    ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ (redPolyσ σ₀ (CPolynomial.toPoly π)).eval (Risch.JacK.rd ξ) = 0 ∧
      Risch.JacK.rd η ^ n = (redPolyσ σ₀ (CPolynomial.toPoly f)).eval (Risch.JacK.rd ξ) := by
  have hξ : ‖ξ‖ ≤ 1 := norm_le_one_of_rootσ R hR π hπm hπi ξ hπ
  have hfξ : ‖(CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ‖ ≤ 1 := norm_eval₂_le_oneσ R hR f hfi ξ hξ
  have hη1 : ‖η‖ ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < ‖η‖ ^ n := one_lt_pow₀ h (by omega)
    rw [← norm_pow, hη] at this
    linarith
  refine ⟨hξ, hη1, ?_, ?_⟩
  · rw [← rd_aevalσ R hR π hπi ξ hξ, hπ, rd_zero]
  · rw [← Risch.JacK.rd_pow hη1, hη, rd_aevalσ R hR f hfi ξ hξ]

omit hR in
lemma qInt_finset_prodσ {ι' : Type*} (S : Finset ι') (g : ι' → K[X]) (hg : ∀ k ∈ S, QIntσ σ₀ (g k)) :
    QIntσ σ₀ (∏ k ∈ S, g k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact qInt_mulσ (hg a (Finset.mem_insert_self _ _)) (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

omit hR in
/-- `redPolyσ` of a finite product of integral polynomials. -/
lemma redPoly_finset_prodσ {ι' : Type*} (S : Finset ι') (g : ι' → K[X]) (hg : ∀ k ∈ S, QIntσ σ₀ (g k)) :
    redPolyσ σ₀ (∏ k ∈ S, g k) = ∏ k ∈ S, redPolyσ σ₀ (g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [redPoly_oneσ]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      redPoly_mulσ (hg a (Finset.mem_insert_self _ _)) (qInt_finset_prodσ R S g fun k hk =>
        hg k (Finset.mem_insert_of_mem hk)), ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]

/-- **The fibre polynomials under `SepRedK`:** the product of the reductions is separable. -/
lemma sepRed_prodK (s : WSuppK K W) (f : Poly K) (hsep : SepRedK R σ₀ s f) :
    (∏ k : Fin s.fins.length, redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).Separable := by
  classical
  have hprod : ∀ l : List (Poly K), CPolynomial.toPoly l.prod = (l.map CPolynomial.toPoly).prod := by
    intro l
    induction l with
    | nil => simp [CPolynomial.toPoly_one]
    | cons a l ih => simp [List.prod_cons, CPolynomial.toPoly_mul, ih]
  have hP : CPolynomial.toPoly (piProdK s) =
      ∏ k : Fin s.fins.length, CPolynomial.toPoly (s.fins[(k : ℕ)]).π := by
    rw [piProdK, hprod, List.map_map, ← List.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have h := hsep.2.1
  rw [Risch.G5.K.redPolyσ, ← redPolyσ, hP, redPoly_finset_prodσ R _ _ fun k _ =>
    qInt_toPolyσ R hR _ (hsep.1 _ (List.getElem_mem k.2))] at h
  exact h

/-- Each fibre polynomial reduces separably, and distinct ones to coprime ones. -/
lemma sep_fibreK (s : WSuppK K W) (f : Poly K) (hsep : SepRedK R σ₀ s f) (i : Fin s.fins.length) :
    (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(i : ℕ)]).π)).Separable ∧
      ∀ j : Fin s.fins.length, j ≠ i →
        IsCoprime (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(i : ℕ)]).π))
          (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(j : ℕ)]).π)) := by
  classical
  have h := sepRed_prodK R hR s f hsep
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  refine ⟨h.of_mul_left, fun j hji => ?_⟩
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hj, ← mul_assoc] at h
  exact h.of_mul_left.isCoprime

/-- **Reduction is injective on the listed points** (`SepRedK`, `p ∤ n`). -/
theorem red_injK (n : ℕ) (hn : 0 < n) (hnK : ((n : ℕ) : 𝓀[𝕂]) ≠ 0) (s : WSuppK K W) (f : Poly K)
    (hfi : polyIntK R f = true) (hsep : SepRedK R σ₀ s f)
    (hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic)
    (i j : Fin s.fins.length) (ξ η ξ' η' : 𝕂)
    (hπ : (CPolynomial.toPoly (s.fins[(i : ℕ)]).π).eval₂ (embσ σ₀) ξ = 0)
    (hη : η ^ n = (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ)
    (hπ' : (CPolynomial.toPoly (s.fins[(j : ℕ)]).π).eval₂ (embσ σ₀) ξ' = 0)
    (hη' : η' ^ n = (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ')
    (hx : Risch.JacK.rd ξ = Risch.JacK.rd ξ') (hy : Risch.JacK.rd η = Risch.JacK.rd η') :
    i = j ∧ ξ = ξ' ∧ η = η' := by
  have hπi : ∀ k : Fin s.fins.length, polyIntK R (s.fins[(k : ℕ)]).π = true :=
    fun k => hsep.1 _ (List.getElem_mem k.2)
  obtain ⟨hξ1, hη1, hr, hy0⟩ := red_pt_factsσ R hR n hn f hfi _ (hπm i) (hπi i) ξ η hπ hη
  obtain ⟨hξ1', hη1', hr', hy0'⟩ := red_pt_factsσ R hR n hn f hfi _ (hπm j) (hπi j) ξ' η' hπ' hη'
  have hij : i = j := by
    by_contra hne
    obtain ⟨u, v, huv⟩ := (sep_fibreK R hR s f hsep j).2 i hne
    have := congrArg (eval (Risch.JacK.rd ξ)) huv
    rw [eval_add, eval_mul, eval_mul, hr, hx, hr', mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  subst hij
  set G := toKKσ (embσ σ₀) (CPolynomial.toPoly (s.fins[(i : ℕ)]).π) with hG
  have hGm : G.Monic := (hπm i).map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ (hπi i))
  have hmem : ∀ x : 𝕂, (CPolynomial.toPoly (s.fins[(i : ℕ)]).π).eval₂ (embσ σ₀) x = 0 → x ∈ G.roots :=
    fun x hx0 => by rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map]; exact hx0
  have hGr : ∀ x ∈ G.roots, ‖x‖ ≤ 1 := fun x hx0 => by
    rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map] at hx0
    exact norm_le_one_of_rootσ R hR _ (hπm i) (hπi i) x hx0
  have hξξ : ξ = ξ' := Risch.AlgC.M1.rd_injOn_roots G hGm hGi hGr (sep_fibreK R hR s f hsep i).1
    (hmem ξ hπ) (hmem ξ' hπ') hx
  subst hξξ
  refine ⟨rfl, rfl, ?_⟩
  rcases hsep.2.2 _ (List.getElem_mem i.2) with hdvd | hcop
  · have hf0 : (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ = 0 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, eval₂_mul, hπ, zero_mul]
    rw [hf0] at hη hη'
    rw [pow_eq_zero_iff (by omega)] at hη hη'
    rw [hη, hη']
  · set c := (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ with hcdef
    have hc1 : ‖c‖ ≤ 1 := norm_eval₂_le_oneσ R hR f hfi ξ hξ1
    obtain ⟨hHi, hHr⟩ := Risch.AlgC.M1.redP_X_pow_sub_C n hn c hc1
    have hHm : (X ^ n - C c : 𝕂[X]).Monic := monic_X_pow_sub_C c (by omega)
    have hmemH : ∀ x : 𝕂, x ^ n = c → x ∈ (X ^ n - C c : 𝕂[X]).roots := fun x hx0 => by
      rw [mem_roots hHm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hx0, sub_self]
    have hHr' : ∀ x ∈ (X ^ n - C c : 𝕂[X]).roots, ‖x‖ ≤ 1 := fun x hx0 => by
      rw [mem_roots hHm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx0
      by_contra h
      push Not at h
      have : 1 < ‖x‖ ^ n := one_lt_pow₀ h (by omega)
      rw [← norm_pow, hx0] at this
      linarith
    have hc0 : Risch.JacK.rd c ≠ 0 := by
      rw [hcdef, rd_aevalσ R hR f hfi ξ hξ1]
      intro h0
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (eval (Risch.JacK.rd ξ)) huv
      rw [eval_add, eval_mul, eval_mul, hr, h0, mul_zero, mul_zero, add_zero, eval_one] at this
      exact zero_ne_one this
    have hsepH : (Risch.JacK.redP (X ^ n - C c : 𝕂[X])).Separable := by
      rw [hHr]; exact separable_X_pow_sub_C _ hnK hc0
    exact Risch.AlgC.M1.rd_injOn_roots _ hHm hHi hHr' hsepH (hmemH η hη) (hmemH η' hη') hy

end

end Risch.AlgC.M2

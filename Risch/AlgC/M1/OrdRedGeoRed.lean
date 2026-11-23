import Risch.AlgC.M1.OrdRedGeo

/-!
# ADR 0054 `ordRed`: reducing roots

For a monic `G ∈ 𝕂[x]` with integral coefficients and integral roots, `Ḡ = Π (x − ξ̄)` over the roots
`ξ` of `G` (`redP_prod`). So the roots of `Ḡ` are the reductions of the roots of `G`
(`roots_redP`), and when `Ḡ` is separable, reduction is injective on the roots of `G`
(`rd_injOn_roots`).
-/

namespace Risch.AlgC.M1

open Polynomial Risch.GC Risch.G5 Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ι" => algebraMap 𝒪[𝕂] 𝕂

/-- **The reduction of a split monic integral polynomial.** -/
lemma redP_prod (G : 𝕂[X]) (hG : G.Monic) (hGi : Risch.JacK.IntPoly G)
    (hr : ∀ ξ ∈ G.roots, ‖ξ‖ ≤ 1) :
    Risch.JacK.redP G = (G.roots.map fun ξ => X - C (Risch.JacK.rd ξ)).prod := by
  classical
  have hsplit : G = (G.roots.map fun ξ => X - C ξ).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hG
      (IsAlgClosed.card_roots_eq_natDegree (k := 𝕂))).symm
  set G' : 𝒪[𝕂][X] := (G.roots.map fun ξ => X - C (Risch.JacK.lift ξ)).prod with hG'
  have hmap : G'.map ι = G := by
    rw [hG', Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [hsplit]
    congr 1
    apply Multiset.map_congr rfl
    intro ξ hξ
    simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
    congr 2
    exact Risch.JacK.lift_coe (hr ξ hξ)
  have hlift : Risch.JacK.intLift G = G' := by
    apply Polynomial.map_injective ι (fun a b h => Subtype.ext h)
    rw [Risch.JacK.intLift_map hGi, hmap]
  rw [Risch.JacK.redP, hlift, hG', Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro ξ _
  simp [Risch.JacK.rd]

lemma roots_redP (G : 𝕂[X]) (hG : G.Monic) (hGi : Risch.JacK.IntPoly G)
    (hr : ∀ ξ ∈ G.roots, ‖ξ‖ ≤ 1) : (Risch.JacK.redP G).roots = G.roots.map Risch.JacK.rd := by
  rw [redP_prod G hG hGi hr]
  rw [show (G.roots.map fun ξ => X - C (Risch.JacK.rd ξ)) =
    ((G.roots.map Risch.JacK.rd).map fun a => X - C a) by rw [Multiset.map_map]; rfl]
  exact roots_multiset_prod_X_sub_C _

/-- With a separable reduction, reduction is injective on the roots. -/
lemma rd_injOn_roots (G : 𝕂[X]) (hG : G.Monic) (hGi : Risch.JacK.IntPoly G)
    (hr : ∀ ξ ∈ G.roots, ‖ξ‖ ≤ 1) (hsep : (Risch.JacK.redP G).Separable) {ξ ξ' : 𝕂}
    (hξ : ξ ∈ G.roots) (hξ' : ξ' ∈ G.roots) (h : Risch.JacK.rd ξ = Risch.JacK.rd ξ') : ξ = ξ' := by
  have hnd := nodup_roots hsep
  rw [roots_redP G hG hGi hr] at hnd
  exact Multiset.inj_on_of_nodup_map hnd ξ hξ ξ' hξ' h

/-- The reduction of `a(ξ)` for `p`-integral `a` and integral `ξ`. -/
lemma rd_aeval (a : PQ) (ha : polyInt p a = true) (ξ : 𝕂) (hξ : ‖ξ‖ ≤ 1) :
    Risch.JacK.rd (aeval ξ (CompPoly.CPolynomial.toPoly a)) =
      (redPoly (p := p) (CompPoly.CPolynomial.toPoly a)).eval (Risch.JacK.rd ξ) := by
  rw [aeval_eq_toKK, redPoly]
  exact Risch.JacK.rd_eval (intPoly_toKK _ (qInt_toPoly a ha)) hξ

/-- **A fibre point and its reduction.** -/
lemma red_pt_facts (n : ℕ) (hn : 0 < n) (f : PQ) (hfi : polyInt p f = true) (π : PQ)
    (hπm : (CompPoly.CPolynomial.toPoly π).Monic) (hπi : polyInt p π = true) (ξ η : 𝕂)
    (hπ : aeval ξ (CompPoly.CPolynomial.toPoly π) = 0)
    (hη : η ^ n = aeval ξ (CompPoly.CPolynomial.toPoly f)) :
    ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ (redPoly (p := p) (CompPoly.CPolynomial.toPoly π)).eval (Risch.JacK.rd ξ) = 0 ∧
      Risch.JacK.rd η ^ n = (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)).eval (Risch.JacK.rd ξ) := by
  have hξ : ‖ξ‖ ≤ 1 := norm_le_one_of_root π hπm hπi ξ hπ
  have hfξ : ‖aeval ξ (CompPoly.CPolynomial.toPoly f)‖ ≤ 1 := norm_aeval_le_one f hfi ξ hξ
  have hη1 : ‖η‖ ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < ‖η‖ ^ n := one_lt_pow₀ h (by omega)
    rw [← norm_pow, hη] at this
    linarith
  refine ⟨hξ, hη1, ?_, ?_⟩
  · rw [← rd_aeval π hπi ξ hξ, hπ, rd_zero]
  · rw [← Risch.JacK.rd_pow hη1, hη, rd_aeval f hfi ξ hξ]

lemma qInt_finset_prod {ι' : Type*} (S : Finset ι') (g : ι' → ℚ[X]) (hg : ∀ k ∈ S, QInt p (g k)) :
    QInt p (∏ k ∈ S, g k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact qInt_mul (hg a (Finset.mem_insert_self _ _)) (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

/-- `redPoly` of a finite product of `p`-integral polynomials. -/
lemma redPoly_finset_prod {ι' : Type*} (S : Finset ι') (g : ι' → ℚ[X]) (hg : ∀ k ∈ S, QInt p (g k)) :
    redPoly (p := p) (∏ k ∈ S, g k) = ∏ k ∈ S, redPoly (p := p) (g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [redPoly_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      redPoly_mul (hg a (Finset.mem_insert_self _ _)) (qInt_finset_prod S g fun k hk =>
        hg k (Finset.mem_insert_of_mem hk)), ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]

/-- **The fibre polynomials under `hsep`:** the product of the reductions is separable. -/
lemma sepRed_prod (s : WSupp) (f : PQ) (hsep : SepRed p s f) :
    (∏ k : Fin s.fins.length,
      redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).Separable := by
  classical
  have hprod : ∀ l : List PQ, CompPoly.CPolynomial.toPoly l.prod = (l.map CompPoly.CPolynomial.toPoly).prod := by
    intro l
    induction l with
    | nil => simp [CompPoly.CPolynomial.toPoly_one]
    | cons a l ih => simp [List.prod_cons, CompPoly.CPolynomial.toPoly_mul, ih]
  have hP : CompPoly.CPolynomial.toPoly (piProd s) =
      ∏ k : Fin s.fins.length, CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π := by
    rw [piProd, hprod, List.map_map, ← List.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have h := hsep.2.1
  rw [hP, redPoly_finset_prod _ _ fun k _ => qInt_toPoly _ (hsep.1 _ (List.getElem_mem k.2))] at h
  exact h

/-- Each fibre polynomial reduces to a separable polynomial, and distinct ones to coprime ones. -/
lemma sep_fibre (s : WSupp) (f : PQ) (hsep : SepRed p s f) (i : Fin s.fins.length) :
    (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(i : ℕ)]).π)).Separable ∧
      ∀ j : Fin s.fins.length, j ≠ i →
        IsCoprime (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(i : ℕ)]).π))
          (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(j : ℕ)]).π)) := by
  classical
  have h := sepRed_prod s f hsep
  set g : Fin s.fins.length → (𝓀[𝕂])[X] := fun k =>
    redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π) with hg
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  refine ⟨h.of_mul_left, fun j hji => ?_⟩
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hj, ← mul_assoc] at h
  exact h.of_mul_left.isCoprime

/-- `Xⁿ − c` for integral `c`: integral, and its reduction is `Xⁿ − c̄`. -/
lemma redP_X_pow_sub_C (n : ℕ) (hn : 0 < n) (c : 𝕂) (hc : ‖c‖ ≤ 1) :
    Risch.JacK.IntPoly (X ^ n - C c : 𝕂[X]) ∧
      Risch.JacK.redP (X ^ n - C c : 𝕂[X]) = X ^ n - C (Risch.JacK.rd c) := by
  have hco : ∀ k, (X ^ n - C c : 𝕂[X]).coeff k =
      (if k = n then 1 else 0) - (if k = 0 then c else 0) := by
    intro k; rw [coeff_sub, coeff_X_pow, coeff_C]
  refine ⟨fun k => ?_, ?_⟩
  · rw [hco]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · simp [hc]
    · simp
  · ext k
    rw [Risch.JacK.coeff_redP, hco, coeff_sub, coeff_X_pow, coeff_C]
    by_cases hkn : k = n
    · subst hkn
      rw [if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega), sub_zero, sub_zero]
      exact Risch.JacK.rd_one
    · rw [if_neg hkn, if_neg hkn, zero_sub, zero_sub]
      split_ifs
      · exact Risch.JacK.rd_neg hc
      · simp [rd_zero]

/-- **Reduction is injective on the listed points** (`hsep`, `p ∤ n`). -/
theorem red_inj (n : ℕ) (hn : 0 < n) (hnK : ((n : ℕ) : 𝓀[𝕂]) ≠ 0) (s : WSupp) (f : PQ)
    (hfi : polyInt p f = true) (hsep : SepRed p s f)
    (hdiv : ∀ k : Fin s.fins.length,
      CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π ∣ CompPoly.CPolynomial.toPoly f ∨
        IsCoprime (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π))
          (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)))
    (hπm : ∀ k : Fin s.fins.length, (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic)
    (i j : Fin s.fins.length) (ξ η ξ' η' : 𝕂)
    (hπ : aeval ξ (CompPoly.CPolynomial.toPoly (s.fins[(i : ℕ)]).π) = 0)
    (hη : η ^ n = aeval ξ (CompPoly.CPolynomial.toPoly f))
    (hπ' : aeval ξ' (CompPoly.CPolynomial.toPoly (s.fins[(j : ℕ)]).π) = 0)
    (hη' : η' ^ n = aeval ξ' (CompPoly.CPolynomial.toPoly f))
    (hx : Risch.JacK.rd ξ = Risch.JacK.rd ξ') (hy : Risch.JacK.rd η = Risch.JacK.rd η') :
    i = j ∧ ξ = ξ' ∧ η = η' := by
  have hπi : ∀ k : Fin s.fins.length, polyInt p (s.fins[(k : ℕ)]).π = true :=
    fun k => hsep.1 _ (List.getElem_mem k.2)
  obtain ⟨hξ1, hη1, hr, hy0⟩ := red_pt_facts n hn f hfi _ (hπm i) (hπi i) ξ η hπ hη
  obtain ⟨hξ1', hη1', hr', hy0'⟩ := red_pt_facts n hn f hfi _ (hπm j) (hπi j) ξ' η' hπ' hη'
  -- the same fibre
  have hij : i = j := by
    by_contra hne
    obtain ⟨u, v, huv⟩ := (sep_fibre s f hsep j).2 i hne
    have := congrArg (eval (Risch.JacK.rd ξ)) huv
    rw [eval_add, eval_mul, eval_mul, hr, hx, hr', mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  subst hij
  -- the same `ξ`
  set G := toKK (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(i : ℕ)]).π) with hG
  have hGm : G.Monic := (hπm i).map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKK _ (qInt_toPoly _ (hπi i))
  have hmem : ∀ x : 𝕂, aeval x (CompPoly.CPolynomial.toPoly (s.fins[(i : ℕ)]).π) = 0 → x ∈ G.roots :=
    fun x hx0 => by rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK]; exact hx0
  have hGr : ∀ x ∈ G.roots, ‖x‖ ≤ 1 := fun x hx0 => by
    rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK] at hx0
    exact norm_le_one_of_root _ (hπm i) (hπi i) x hx0
  have hξξ : ξ = ξ' := rd_injOn_roots G hGm hGi hGr (sep_fibre s f hsep i).1 (hmem ξ hπ)
    (hmem ξ' hπ') hx
  subst hξξ
  refine ⟨rfl, rfl, ?_⟩
  -- the same `η`
  rcases hdiv i with hdvd | hcop
  · -- a branch fibre over `ℚ`: `f(ξ) = 0`, so `η = η' = 0`
    have hf0 : aeval ξ (CompPoly.CPolynomial.toPoly f) = 0 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, map_mul, hπ, zero_mul]
    rw [hf0] at hη hη'
    rw [pow_eq_zero_iff (by omega)] at hη hη'
    rw [hη, hη']
  · set c := aeval ξ (CompPoly.CPolynomial.toPoly f) with hcdef
    have hc1 : ‖c‖ ≤ 1 := norm_aeval_le_one f hfi ξ hξ1
    obtain ⟨hHi, hHr⟩ := redP_X_pow_sub_C n hn c hc1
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
      rw [hcdef, rd_aeval f hfi ξ hξ1]
      intro h0
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (eval (Risch.JacK.rd ξ)) huv
      rw [eval_add, eval_mul, eval_mul, hr, h0, mul_zero, mul_zero, add_zero, eval_one] at this
      exact zero_ne_one this
    have hsepH : (Risch.JacK.redP (X ^ n - C c : 𝕂[X])).Separable := by
      rw [hHr]; exact separable_X_pow_sub_C _ hnK hc0
    exact rd_injOn_roots _ hHm hHi hHr' hsepH (hmemH η hη) (hmemH η' hη') hy

end Risch.AlgC.M1

import Risch.G5.RedPrim

/-!
# G5c milestone 2 (C2g): D-S3e, `red(div a) = div(ā)` (signed off)

`red_principal` (statement verbatim from the ADR's Appendix A). For `a·q = Σ bₖ yᵏ`:
* D-S1 for `primB b` and `primB q` (`p`-integral and primitive, `primB_pInt`/`primB_pUnit`), with
  `ordK_smul` to drop the scaling: both sides are sums over the points `P ↦ P̄` of `C` over `𝕂`;
* at each such point, `ordK(z) = ordK(q) + (D − E)(v)` if `P` lies over `v` (`ordK_bridge` for `z`
  and `q`, and `PrincipalRel`), and both orders vanish if `P` lies over no place
  (`overPl_unique`);
* regrouping the points by places (`overPl_finite`, `overPl_atMostOne`) gives `red D − red E`.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Apply

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)

open Classical in
lemma ptsRed_apply (v : Place C) (hfin : {P : PtK 𝕂 | OverPl (p := p) C f v P}.Finite)
    (Pb : PtK 𝓀[𝕂]) :
    ptsRed (p := p) C f v Pb = ((hfin.toFinset.filter fun P => redPt P = Pb).card : ℤ) := by
  rw [ptsRed, dif_pos hfin, Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

lemma redDiv_apply (D : Divisor C) (Pb : PtK 𝓀[𝕂]) (U : Finset (Place C)) (hU : D.support ⊆ U) :
    redDiv (p := p) C f D Pb = ∑ v ∈ U, D v * ptsRed (p := p) C f v Pb := by
  rw [redDiv, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_subset hU (fun v _ hv => by rw [Finsupp.notMem_support_iff.1 hv, zero_smul,
    Finsupp.zero_apply])]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]

end Apply


section Facts

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma Place.val_mul' (v : Place C) (x y : FF C) :
    Place.val C v (x * y) = Place.val C v x * Place.val C v y := by
  rcases v with v | w <;> simp [Place.val, map_mul]

lemma Place.val_ne_zero' (v : Place C) {x : FF C} (hx : x ≠ 0) : Place.val C v x ≠ 0 := by
  rcases v with v | w
  · exact (Valuation.ne_zero_iff _).2 hx
  · show w.1.valuation (FF C.atInf) (phiInf C x) ≠ 0
    exact (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ (phiInf C).injective).2 hx)

lemma overPl_onCurve {f : PQ} (v : Place C) (P : PtK 𝕂) (h : OverPl (p := p) C f v P) :
    onCurveK C.n (toKK (p := p) (CPolynomial.toPoly f)) P := by
  rcases v with v | w <;> rcases P with _ | ⟨ξ, η⟩
  · exact (show False from h).elim
  · exact ((overPl_inl_iff C v ξ η).1 h).1
  · trivial
  · exact (show False from h).elim

lemma redPoly_zero : redPoly (p := p) (0 : ℚ[X]) = 0 := by
  have h := redPoly_map_int (p := p) 0
  rwa [Polynomial.map_zero, Polynomial.map_zero] at h

end Facts

/-- **D-S3e (C2's divisor form, `red(div a) = div(ā)`).** At a good prime, if `D = E + (a)` on `C`
(`PrincipalRel`) and `a·q = Σ bₖ yᵏ` (`q ≠ 0`), then at every point of `C̄`:
`ord(z̄′) = ord(q̄′) + (red D − red E)`, with `(z̄′, q̄′) = ā` (`redFn`). -/
theorem red_principal (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (D E : Divisor C) (a : FF C) (hDE : PrincipalRel C D E a)
    (b : Fin C.n → Polynomial ℚ) (q : Polynomial ℚ) (hq : q ≠ 0)
    (hz : InR C (a * algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)) b)
    (Pb : PtK 𝓀[𝕂]) (hPb : onCurveK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) Pb) :
    ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (redFn (p := p) b q).1 Pb =
      ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
          (fun k => if (k : ℕ) = 0 then (redFn (p := p) b q).2 else 0) Pb +
        ((redDiv (p := p) C f D Pb - redDiv (p := p) C f E Pb : ℤ) : WithTop ℤ) := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  obtain ⟨hmod, -, -, -, -, hgw⟩ := goodRed5_unpack hp
  have hnK : (C.n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ιq := algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)
  have hιq : ιq = algebraMap ℚ[X] (FF C) q := (IsScalarTower.algebraMap_apply _ _ _ _).symm
  have ha0 : a ≠ 0 := hDE.1
  have hιq0 : ιq ≠ 0 := by
    rw [hιq]; exact (map_ne_zero_iff _ (algebraMap_injective C)).2 hq
  set z := a * ιq
  have hz0 : z ≠ 0 := mul_ne_zero ha0 hιq0
  have hb0 : b ≠ 0 := by
    rintro rfl; apply hz0; rw [hz]; simp
  have hbex : ∃ k, b k ≠ 0 := by by_contra h; push Not at h; exact hb0 (funext h)
  have hbq : InR C ιq (polyB C.n q) := by rw [hιq]; exact inR_polyB C q
  have hqex : ∃ k, polyB C.n q k ≠ 0 := ⟨⟨0, by omega⟩, by simp [polyB, hq]⟩
  -- Step 1: D-S1 for `primB b`
  have hcpos : ∀ c : ℤ, algebraMap ℚ 𝕂 ((p : ℚ) ^ c) ≠ 0 := fun c => by
    rw [map_ne_zero_iff _ (algebraMap ℚ 𝕂).injective]
    exact zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hL := specialization_cases hp hgcd (primB p b) (primB_pInt b) (primB_pUnit b hb0) Pb hPb
  have hsc : ∀ P, ordK C.n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (primB p b k)) P =
      ordK C.n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P := fun P => by
    simp_rw [toKK_primB]; exact ordK_smul _ _ _ _ (hcpos _) P
  -- Step 2: D-S1 for `polyB (primB q)`
  set qq : Fin 1 → ℚ[X] := fun _ => q
  have hqq0 : qq ≠ 0 := fun h => hq (congrFun h 0)
  set q' := primB p qq 0
  set B2 := polyB C.n q'
  have hB2int : ∀ k i, pInt p ((B2 k).coeff i) = true := by
    intro k i
    by_cases hk : (k : ℕ) = 0
    · simp only [B2, polyB, hk, if_true]; exact primB_pInt qq 0 i
    · simp only [B2, polyB, hk, if_false, coeff_zero]; exact pInt_zero (p := p)
  have hB2unit : ∃ k i, pUnit p ((B2 k).coeff i) = true := by
    obtain ⟨k, i, h⟩ := primB_pUnit (p := p) qq hqq0
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    exact ⟨⟨0, by omega⟩, i, by simpa [B2, polyB] using h⟩
  have hQ := specialization_cases hp hgcd B2 hB2int hB2unit Pb hPb
  have hLHS2 : (fun k : Fin C.n => if (k : ℕ) = 0 then (redFn (p := p) b q).2 else 0) =
      fun k => redPoly (p := p) (B2 k) := by
    funext k
    by_cases hk : (k : ℕ) = 0
    · simp [B2, polyB, hk, redFn, q', qq]
    · simp [B2, polyB, hk, redPoly_zero]
  have hsc2 : ∀ P, ordK C.n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (B2 k)) P =
      ordK C.n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (polyB C.n q k)) P := fun P => by
    have : (fun k => toKK (p := p) (B2 k)) = fun k =>
        Polynomial.C (algebraMap ℚ 𝕂 ((p : ℚ) ^ (-pCont p qq))) * toKK (p := p) (polyB C.n q k) := by
      funext k
      by_cases hk : (k : ℕ) = 0
      · simp only [B2, polyB, hk, ite_true, q']; exact toKK_primB qq 0
      · simp only [B2, polyB, hk, ite_false]; unfold toKK; rw [Polynomial.map_zero, mul_zero]
    rw [this]; exact ordK_smul _ _ _ _ (hcpos _) P
  rw [show (redFn (p := p) b q).1 = fun k => redPoly (p := p) (primB p b k) from rfl, hL, hLHS2, hQ]
  simp_rw [hsc, hsc2]
  -- the two orders, the norms, the points that matter
  set F := toKK (p := p) (CPolynomial.toPoly f) with hFdef
  set L : PtK 𝕂 → WithTop ℤ := fun P => ordK C.n F (fun k => toKK (p := p) (b k)) P
  set Q : PtK 𝕂 → WithTop ℤ := fun P => ordK C.n F (fun k => toKK (p := p) (polyB C.n q k)) P
  set cond : PtK 𝕂 → Prop := fun P => onCurveK C.n F P ∧ redPt P = Pb
  obtain ⟨a₀, ha₀, ha₀2⟩ := exists_simple_root_K (p := p) hp hgcd
  have hinj := (algebraMap ℚ 𝕂).injective
  have hbK : (fun k => toKK (p := p) (b k)) ≠ 0 := fun h =>
    hb0 (funext fun k => (Polynomial.map_eq_zero_iff hinj).1 (congrFun h k))
  set Nb := nrmK C.n F (fun k => toKK (p := p) (b k))
  set Nq := nrmK C.n F (fun k => toKK (p := p) (polyB C.n q k))
  have hNb : Nb ≠ 0 := nrmK_ne_zero C.n (by omega) _ a₀ ha₀ ha₀2 _ hbK
  have hqK : toKK (p := p) q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hq
  have hNq : Nq ≠ 0 := by
    simp only [Nq]; rw [toKK_polyB, nrmK_polyB]; exact pow_ne_zero _ hqK
  have hroot : ∀ (c : Fin C.n → 𝕂[X]), nrmK C.n F c ≠ 0 → ∀ ξ η : 𝕂, η ^ C.n = F.eval ξ →
      ordK C.n F c (some (ξ, η)) ≠ 0 → (nrmK C.n F c).eval ξ = 0 := fun c hc ξ η hP h0 => by
    by_contra h; exact h0 (ordK_eq_zero_of_not_root C.n hnK F c hc ξ η hP h)
  set T : Finset (PtK 𝕂) := insert none (ptsOver C.n F ((Nb * Nq).roots.toFinset))
  have hT : ∀ P, cond P → (L P ≠ 0 ∨ Q P ≠ 0) → P ∈ T := by
    rintro (_ | ⟨ξ, η⟩) hc h
    · exact Finset.mem_insert_self _ _
    · have hon : η ^ C.n = F.eval ξ := hc.1
      apply Finset.mem_insert_of_mem
      apply mem_ptsOver C.n (by omega) F _ ξ η _ hon
      rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hNb hNq), IsRoot, eval_mul]
      rcases h with h | h
      · rw [hroot _ hNb ξ η hon h, zero_mul]
      · rw [hroot _ hNq ξ η hon h, mul_zero]
  -- the per-point identity
  set δ : PtK 𝕂 → ℤ := fun P =>
    if h : ∃ v, OverPl (p := p) C f v P then D h.choose - E h.choose else 0
  have hpt : ∀ P, cond P → L P = Q P + ((δ P : ℤ) : WithTop ℤ) := by
    intro P hc
    by_cases h : ∃ v, OverPl (p := p) C f v P
    · have hv : OverPl (p := p) C f h.choose P := h.choose_spec
      have hLv := ordK_bridge C f hf gw hgw hgcd h.choose P hv z b hz hz0
      have hQv := ordK_bridge C f hf gw hgw hgcd h.choose P hv ιq (polyB C.n q) hbq hιq0
      have hδ : δ P = D h.choose - E h.choose := by simp only [δ, dif_pos h]
      have hlog : WithZero.log (Place.val C h.choose z) =
          WithZero.log (Place.val C h.choose a) + WithZero.log (Place.val C h.choose ιq) := by
        rw [Place.val_mul', WithZero.log_mul (Place.val_ne_zero' C _ ha0)
          (Place.val_ne_zero' C _ hιq0)]
      have ha : WithZero.log (Place.val C h.choose a) = E h.choose - D h.choose := by
        rw [hDE.2 h.choose, WithZero.log_exp]
      show ordK C.n F (fun k => toKK (p := p) (b k)) P =
        ordK C.n F (fun k => toKK (p := p) (polyB C.n q k)) P + _
      rw [hLv, hQv, hδ, ← WithTop.coe_add]
      congr 1
      rw [hlog, ha]; ring
    · have hδ : δ P = 0 := by simp only [δ, dif_neg h]
      have hL0 : L P = 0 := by
        by_contra h0
        obtain ⟨v, hv, -⟩ := overPl_unique C f hf gw hgw hgcd P hc.1 b hbex h0
        exact h ⟨v, hv⟩
      have hQ0 : Q P = 0 := by
        by_contra h0
        obtain ⟨v, hv, -⟩ := overPl_unique C f hf gw hgw hgcd P hc.1 (polyB C.n q) hqex h0
        exact h ⟨v, hv⟩
      rw [hL0, hQ0, hδ]; rfl
  -- reduce to finite sums over `T`
  have hsupp : ∀ R : PtK 𝕂 → WithTop ℤ, (∀ P, cond P → R P ≠ 0 → P ∈ T) →
      Function.support (fun P => ∑ᶠ (_ : cond P), R P) ⊆ ↑T := by
    intro R hR P hP
    rw [Function.mem_support, finsum_eq_if] at hP
    split_ifs at hP with hc
    · exact hR P hc hP
    · exact absurd rfl hP
  show ∑ᶠ (P : PtK 𝕂) (_ : cond P), L P = ∑ᶠ (P : PtK 𝕂) (_ : cond P), Q P + _
  rw [finsum_eq_sum_of_support_subset _ (hsupp L fun P hc h => hT P hc (Or.inl h)),
    finsum_eq_sum_of_support_subset _ (hsupp Q fun P hc h => hT P hc (Or.inr h))]
  simp only [finsum_eq_if]
  have hsum : ∑ P ∈ T, (if cond P then L P else 0) = ∑ P ∈ T, (if cond P then Q P else 0) +
      ((∑ P ∈ T, if cond P then δ P else 0 : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with hc
    · exact hpt P hc
    · simp
  rw [hsum]
  congr 2
  -- the regrouping by places
  set U := D.support ∪ E.support
  rw [redDiv_apply C f D Pb U Finset.subset_union_left, redDiv_apply C f E Pb U Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  have hcnt : ∀ v ∈ U, D v * ptsRed (p := p) C f v Pb - E v * ptsRed (p := p) C f v Pb =
      ∑ P ∈ T, (if cond P ∧ OverPl (p := p) C f v P then D v - E v else 0) := by
    intro v _
    rw [← sub_mul, ptsRed_apply C f v (overPl_finite C hf gw hgw v)]
    by_cases hc0 : D v - E v = 0
    · rw [hc0, zero_mul]; simp
    · have hset : (overPl_finite C hf gw hgw v).toFinset.filter (fun P => redPt P = Pb) =
          T.filter (fun P => cond P ∧ OverPl (p := p) C f v P) := by
        ext P
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hv, hred⟩
          have hcP : cond P := ⟨overPl_onCurve C v P hv, hred⟩
          refine ⟨hT P hcP ?_, hcP, hv⟩
          by_contra hboth
          push Not at hboth
          have hδv : δ P = D v - E v := by
            have h : ∃ v, OverPl (p := p) C f v P := ⟨v, hv⟩
            simp only [δ, dif_pos h]
            rw [overPl_atMostOne C hf gw hgw hgcd _ v P h.choose_spec hv]
          have := hpt P hcP
          rw [hboth.1, hboth.2, hδv, zero_add] at this
          exact hc0 (WithTop.coe_eq_zero.1 this.symm)
        · rintro ⟨-, ⟨-, hred⟩, hv⟩; exact ⟨hv, hred⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hset,
        mul_comm]
  rw [Finset.sum_congr rfl hcnt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases hc : cond P
  · rw [if_pos hc]
    by_cases h : ∃ v, OverPl (p := p) C f v P
    · have hv0 : OverPl (p := p) C f h.choose P := h.choose_spec
      have hδ : δ P = D h.choose - E h.choose := by simp only [δ, dif_pos h]
      rw [hδ, Finset.sum_eq_single h.choose]
      · rw [if_pos ⟨hc, hv0⟩]
      · intro v _ hne
        rw [if_neg (fun (h' : cond P ∧ OverPl (p := p) C f v P) =>
          hne (overPl_atMostOne C hf gw hgw hgcd _ _ P h'.2 hv0))]
      · intro hnot
        rw [if_pos ⟨hc, hv0⟩]
        simp only [U, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        rw [hnot.1, hnot.2, sub_self]
    · have hδ : δ P = 0 := by simp only [δ, dif_neg h]
      rw [hδ]
      exact (Finset.sum_eq_zero fun v _ =>
        if_neg fun (h' : cond P ∧ OverPl (p := p) C f v P) => h ⟨v, h'.2⟩).symm
  · rw [if_neg hc]
    exact (Finset.sum_eq_zero fun v _ =>
      if_neg fun (h' : cond P ∧ OverPl (p := p) C f v P) => hc h'.1).symm

end Risch.G5

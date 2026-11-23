import Risch.AlgC.F2.Sqf

/-!
# ADR 0056 stage F2e: factorization over `NF P` (F2-S4)

F1's assembly (`Risch/Fac/FactorQ.lean`: `yun_monic`, `fpart`, `factorQ_spec`) over `NF P`, with
`factorSqf` replaced by `factorSqfNF` (F2-S3): Yun's parts over the characteristic-0 field `NF P`
are monic, squarefree and pairwise coprime (`yun_monicNF`, `squarefreeFactor_eq_some`), so
`factorNF` returns B-D2's factorization (review L-3: the generalization named in F2e).
-/

open Polynomial CompPoly Risch Risch.GC Risch.NumField Risch.AlgC UniqueFactorizationMonoid

namespace Risch.AlgC.F2

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

section Gen

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

open Risch.Yun in
/-- **Yun's parts are monic over a characteristic-0 field** (F1's `yun_monic`, stated over `ℚ`, generalized; review L-3). -/
theorem yun_monic_gen (A : Poly K) (hA : A ≠ 0) : ∀ a ∈ Risch.Poly.yun A, (CPolynomial.toPoly a).Monic := by
  open Risch.Poly CPolynomial in
  have hA' : CPolynomial.toPoly A ≠ 0 := Risch.Poly.toPoly_ne_zero hA
  have hlc : A.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.mpr hA'
  set S := CPolynomial.C A.leadingCoeff⁻¹ * A with hSdef
  have hSp : CPolynomial.toPoly S = Polynomial.C A.leadingCoeff⁻¹ * CPolynomial.toPoly A := by
    rw [hSdef, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
  have hSm : (CPolynomial.toPoly S).Monic := by
    rw [hSp]; exact monic_C_mul_of_mul_leadingCoeff_eq_one
      (by rw [← CPolynomial.leadingCoeff_toPoly]; exact inv_mul_cancel₀ hlc)
  obtain ⟨Q, hQ, hEQ, hlen⟩ := exists_good _ hSm.ne_zero
  have hE : E 1 Q = CPolynomial.toPoly S :=
    eq_of_monic_of_associated (monic_E (fun q hq => (hQ.1 q hq).1) 1) hSm hEQ
  have hE0 : (E 0 Q).Monic := monic_E (fun q hq => (hQ.1 q hq).1) 0
  have hS1 : CPolynomial.toPoly S = E 0 Q * Q.prod := by rw [← hE, ← E_succ]
  have hS2 : CPolynomial.toPoly (CPolynomial.derivative S) = E 0 Q * ys 1 Q := by
    rw [CPolynomial.derivative_toPoly, ← hE, derivative_E]
  have hg : CPolynomial.toPoly (CPolynomial.gcdU S (CPolynomial.derivative S)) = E 0 Q := by
    rw [CPolynomial.gcdU_eq, CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, hS1, hS2]
    exact normalize_gcd_mul hE0 (isCoprime_prod_ys one_ne_zero hQ)
  obtain ⟨Q', hQ', hT⟩ := Risch.Poly.yunLoop_spec (S.natDegree + 1)
    (S / CPolynomial.gcdU S (CPolynomial.derivative S))
    (CPolynomial.derivative S / CPolynomial.gcdU S (CPolynomial.derivative S)) [] Q hQ
    (by rw [CPolynomial.natDegree_toPoly]; exact hlen)
    (by rw [Risch.Poly.toPoly_div', hS1, hg, mul_div_cancel_left₀ _ hE0.ne_zero])
    (by rw [Risch.Poly.toPoly_div', hS2, hg, mul_div_cancel_left₀ _ hE0.ne_zero])
  have hyun : (Risch.Poly.yun A).map CPolynomial.toPoly = Q' := by
    rw [List.map_nil, List.nil_append] at hQ'; exact hQ'
  obtain ⟨hQ'g, -⟩ := hT.good hQ
  intro a ha
  exact (hQ'g.1 _ (hyun ▸ List.mem_map_of_mem ha)).1

/-! ### `factorQ` -/

end Gen

/-- `toPoly` of a list product (through `ringEquiv`, so for the instances in context). -/
lemma tpl_prod (l : List (Poly (NF P))) : tp l.prod = (l.map tp).prod := by
  rw [← CPolynomial.ringEquiv_apply, map_list_prod]
  exact congrArg List.prod (List.map_congr_left fun q _ => CPolynomial.ringEquiv_apply q)

theorem yun_monicNF (A : Poly (NF P)) (hA : A ≠ 0) : ∀ a ∈ Risch.Poly.yun A, (tp a).Monic :=
  yun_monic_gen A hA

/-- F2-S3 in F1's `factorSqf_spec` shape. -/
theorem factorSqfNF_spec' (m : Poly (NF P)) (hm : m.leadingCoeff = 1) (hsq : Squarefree (tp m))
    (hn : 1 ≤ m.natDegree) :
    ((factorSqfNF m).map tp).prod = tp m ∧
      ∀ q ∈ factorSqfNF m, q.leadingCoeff = 1 ∧ Irreducible (tp q) := by
  obtain ⟨hp, -, hq⟩ := factorSqfNF_spec m hm hsq hn
  exact ⟨by rw [← tpl_prod, hp], hq⟩

theorem nodup_of_squarefreeNF (l : List (Poly (NF P))) (hu : ∀ g ∈ l, ¬ IsUnit (CPolynomial.toPoly g))
    (hsq : Squarefree (l.map CPolynomial.toPoly).prod) : l.Nodup := by
  classical
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons] at hsq
    refine List.nodup_cons.2 ⟨fun ha => ?_, ih (fun g hg => hu g (List.mem_cons_of_mem _ hg))
      hsq.of_mul_right⟩
    have he := List.prod_map_erase CPolynomial.toPoly ha
    apply hu a List.mem_cons_self
    apply hsq
    rw [← he, ← mul_assoc]
    exact dvd_mul_right _ _

theorem list_prod_map_pow' {M : Type*} [CommMonoid M] (l : List M) (n : ℕ) :
    (l.map (· ^ n)).prod = l.prod ^ n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, mul_pow]

theorem map_mapIdx'' {α β γ : Type*} (g : β → γ) :
    ∀ (l : List α) (f : ℕ → α → β), (l.mapIdx f).map g = l.mapIdx (fun i a => g (f i a)) := by
  intro l
  induction l with
  | nil => intro f; simp
  | cons a l ih => intro f; rw [List.mapIdx_cons, List.mapIdx_cons, List.map_cons, ih]

/-- The pieces of one Yun part (F2-D6's body). -/
noncomputable def fpartNF (ae : Poly (NF P) × ℕ) : List (Poly (NF P) × ℕ) :=
  if ae.1.natDegree = 0 then [] else (factorSqfNF ae.1).map fun q => (q, ae.2)

theorem factorNF_eq (g : Poly (NF P)) (hg : g ≠ 0) :
    factorNF g = ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fpartNF := by
  unfold factorNF fpartNF
  rw [if_neg hg]

theorem fst_flatMap_fpartNF : ∀ (l : List (Poly (NF P))) (f : ℕ → Poly (NF P) → Poly (NF P) × ℕ), (∀ i a, (f i a).1 = a) →
    ((l.mapIdx f).flatMap fpartNF).map (·.1) =
      l.flatMap fun a => if a.natDegree = 0 then [] else factorSqfNF a := by
  intro l
  induction l with
  | nil => intro f _; simp
  | cons a l ih =>
    intro f hf
    rw [List.mapIdx_cons, List.flatMap_cons, List.flatMap_cons, List.map_append,
      ih _ fun i b => hf (i + 1) b]
    congr 1
    unfold fpartNF
    rw [hf 0 a]
    split_ifs
    · rfl
    · rw [List.map_map]; exact List.map_id' _

theorem prod_flatMap_fpartNF : ∀ (l : List (Poly (NF P) × ℕ)),
    (∀ ae ∈ l, ae.1.leadingCoeff = 1 ∧ Squarefree (CPolynomial.toPoly ae.1)) →
    CPolynomial.toPoly ((l.flatMap fpartNF).map fun qe => qe.1 ^ qe.2).prod =
      (l.map fun ae => CPolynomial.toPoly ae.1 ^ ae.2).prod := by
  intro l
  induction l with
  | nil => intro _; simp [CPolynomial.toPoly_one]
  | cons ae l ih =>
    intro h
    rw [List.flatMap_cons, List.map_append, List.prod_append, CPolynomial.toPoly_mul,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx), List.map_cons, List.prod_cons]
    congr 1
    obtain ⟨hlc, hsq⟩ := h ae List.mem_cons_self
    have hm : (CPolynomial.toPoly ae.1).Monic := by
      rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
    unfold fpartNF
    split_ifs with h0
    · rw [eq_one_of_monic_natDegree_zero hm (by rw [← CPolynomial.natDegree_toPoly]; exact h0)]
      simp [CPolynomial.toPoly_one]
    · obtain ⟨hprod, -⟩ := factorSqfNF_spec' ae.1 hlc hsq (by omega)
      rw [List.map_map, tpl_prod, List.map_map, ← hprod, ← list_prod_map_pow',
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro q _
      simp [CPolynomial.toPoly_pow]

/-- **F2-S4 (factorization over `NF P`; ADR 0052 B-D2's `spec`).** -/
theorem factorNF_spec (g : Poly (NF P)) (hg : g ≠ 0) :
    CPolynomial.C g.leadingCoeff * ((factorNF g).map fun qe => qe.1 ^ qe.2).prod = g ∧
      ((factorNF g).map (·.1)).Nodup ∧
      ∀ qe ∈ factorNF g, qe.1.leadingCoeff = 1 ∧ Irreducible (tp qe.1) ∧ 1 ≤ qe.2 := by
  classical
  obtain ⟨hY, hYsq, hYcop⟩ :=
    Risch.Poly.squarefreeFactor_spec (Risch.Poly.squarefreeFactor_eq_some hg)
  have hYm := yun_monicNF g hg
  have hYlc : ∀ a ∈ Risch.Poly.yun g, a.leadingCoeff = 1 := fun a ha => by
    rw [CPolynomial.leadingCoeff_toPoly]; exact (hYm a ha).leadingCoeff
  set Y := Risch.Poly.yun g with hYdef
  set L := Y.mapIdx fun i a => (a, i + 1) with hL
  have hmemL : ∀ ae ∈ L, ae.1 ∈ Y ∧ 1 ≤ ae.2 := by
    intro ae hae
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hae
    exact ⟨List.getElem_mem hi, by omega⟩
  rw [factorNF_eq g hg]
  -- membership in the result
  have hmem : ∀ qe ∈ L.flatMap fpartNF, ∃ ae ∈ L, 1 ≤ ae.1.natDegree ∧ qe.1 ∈ factorSqfNF ae.1 ∧
      qe.2 = ae.2 := by
    intro qe hqe
    obtain ⟨ae, hae, hq⟩ := List.mem_flatMap.1 hqe
    unfold fpartNF at hq
    split_ifs at hq with h0
    · simp at hq
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
      exact ⟨ae, hae, by omega, hq', rfl⟩
  refine ⟨?_, ?_, fun qe hqe => ?_⟩
  · -- the product
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, prod_flatMap_fpartNF L (fun ae hae =>
      ⟨hYlc _ (hmemL ae hae).1, hYsq _ (hmemL ae hae).1⟩), hL, map_mapIdx']
    conv_rhs => rw [hY]
    rw [CPolynomial.leadingCoeff_toPoly]
  · -- distinct factors
    rw [fst_flatMap_fpartNF _ _ fun _ _ => rfl, List.nodup_flatMap]
    have hdvd : ∀ a ∈ Y, 1 ≤ a.natDegree → ∀ q ∈ factorSqfNF a,
        CPolynomial.toPoly q ∣ CPolynomial.toPoly a := fun a ha hd q hq => by
      rw [← (factorSqfNF_spec' a (hYlc a ha) (hYsq a ha) hd).1]
      exact List.dvd_prod (List.mem_map_of_mem hq)
    refine ⟨fun a ha => ?_, ?_⟩
    · split_ifs with h0
      · exact List.nodup_nil
      · obtain ⟨hprod, hirr⟩ := factorSqfNF_spec' a (hYlc a ha) (hYsq a ha) (by omega)
        exact nodup_of_squarefreeNF _ (fun q hq => (hirr q hq).2.not_isUnit)
          (by rw [hprod]; exact hYsq a ha)
    · refine (hYcop.imp_of_mem fun ha hb hcop => ?_)
      intro q hqa hqb
      dsimp only at hqa hqb
      split_ifs at hqa hqb with h1 h2 h2
      · simp at hqa
      · simp at hqa
      · simp at hqb
      · have ia := hdvd _ ha (by omega) q hqa
        have ib := hdvd _ hb (by omega) q hqb
        obtain ⟨-, hirr⟩ := factorSqfNF_spec' _ (hYlc _ ha) (hYsq _ ha) (by omega)
        exact (hirr q hqa).2.not_isUnit (hcop.isUnit_of_dvd' ia ib)
  · obtain ⟨ae, hae, hd, hq, he⟩ := hmem qe hqe
    obtain ⟨hY1, he1⟩ := hmemL ae hae
    obtain ⟨-, hirr⟩ := factorSqfNF_spec' ae.1 (hYlc _ hY1) (hYsq _ hY1) hd
    exact ⟨(hirr _ hq).1, (hirr _ hq).2, by omega⟩

end Risch.AlgC.F2

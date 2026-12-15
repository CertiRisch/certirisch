import Risch.GC.C5.RedAccept

/-!
# ADR 0065 C5a-S2: `checkAccept` transfers to `𝔽_q`, and `q ∤ badBound` gives good reduction
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC

namespace Risch.GC.C5

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma lc_num_ne_zero_ne {a : Poly ℚ} (h : (((tp a).leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0) : a ≠ 0 := by
  rintro rfl; apply h; simp

theorem checkAccept_red {C : Curve ℚ} {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hC : IC q C) (hlc : LcUnit q C) (hB : IB q B) (hBi : IB q Bi) (hmc : IMC q mc) (hmci : IMC q mci)
    (hden : ∀ j < C.n, rc q (lget B.den j) ≠ 0) (hdenI : ∀ j < C.n, rc q (lget Bi.den j) ≠ 0)
    (hdet : rc q (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (B.num.getD j []) i) C.n) ≠ 0)
    (hdetI : rc q (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (Bi.num.getD j []) i) C.n) ≠ 0)
    (hlcp : (((tp mc.p).leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0)
    (hlcpI : (((tp mci.p).leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0)
    (hw : rc q mc.w ≠ 0)
    (h : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    Risch.GC.AC.checkAccept (rcC q C) (rcB q B) (rcMC q mc) (rcB q Bi) (rcMC q mci) δ = true := by
  simp only [Risch.GC.AC.checkAccept, checkMax, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hw0⟩, -⟩, hMI⟩, hX⟩, hδl⟩, hδ0⟩, hδp⟩, h00⟩, h0r⟩, hrel⟩ := h
  have hn : (rcC q C).n = C.n := rfl
  have hI : C.atInf.n = C.n := rfl
  have hX' : mci.p = pXK := by simpa using hX
  have hBn : ∀ j, (rcB q B).num.getD j [] = rcL q (B.num.getD j []) := fun j => getD_rcM q B.num j
  have hBin : ∀ j, (rcB q Bi).num.getD j [] = rcL q (Bi.num.getD j []) := fun j => getD_rcM q Bi.num j
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact checkMaxAt_red q hC hB hmc hden hdet (lc_num_ne_zero_ne q hlcp) hlcp hM
  · have := natDegree_rc_le q mc.w
    simp only [beq_iff_eq] at hw0 ⊢
    change CPolynomial.natDegree (rc q mc.w) = 0
    omega
  · exact bne_zero_rc q hw
  · rw [atInf_rc q hlc]
    exact checkMaxAt_red q (IC_atInf q hC) hBi hmci hdenI hdetI (lc_num_ne_zero_ne q hlcpI) hlcpI hMI
  · change (rc q mci.p == pXK) = true
    rw [hX', show (pXK : Poly ℚ) = pXK ^ 1 from (pow_one _).symm, rc_X, pow_one]; exact beq_self_eq_true _
  · exact hδl
  · exact hδ0
  · exact hδp
  · rw [hBn, lget_rcL, show (rcB q B).den = rcL q B.den from rfl, lget_rcL]
    exact beq_rc q h00
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h0r ⊢
    intro r hr
    rcases h0r r hr with h | h
    · exact Or.inl h
    · right; rw [hBn, lget_rcL, h, rc_zero]
  · simp only [List.all_eq_true, List.mem_range] at hrel ⊢
    intro j hj
    rw [infExp_rc q hlc, hn, hBn, hBin, show (rcB q B).den = rcL q B.den from rfl,
      show (rcB q Bi).den = rcL q Bi.den from rfl, lget_rcL, lget_rcL]
    exact deltaRelJ_rc q (IL_getD q hB.1 j) (lget_mem q hB.2 j) (IL_getD q hBi.1 j) (lget_mem q hBi.2 j)
      (hrel j hj)

/-! ## `q ∤ badBound` gives integrality and the nonvanishing -/

lemma natCast_ne_of_dvd {a N : ℕ} (hd : a ∣ N) (hq : ¬ q ∣ N) : ((a : ℕ) : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => hq (h.trans hd)

lemma ratCast_ne_zero {r : ℚ} (hn : ((r.num.natAbs : ℕ) : ZMod q) ≠ 0) (hd : ((r.den : ℕ) : ZMod q) ≠ 0) :
    ((r : ℚ) : ZMod q) ≠ 0 := by
  rw [Rat.cast_def]
  refine div_ne_zero ?_ hd
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, ← ZMod.natCast_eq_zero_iff]; exact hn

/-- A `q`-integral polynomial whose leading coefficient has a `q`-unit numerator reduces to a nonzero polynomial of the
same degree. -/
lemma lc_cast_ne {a : Poly ℚ} (ha : a ∈ PI q) (hn : ((a.leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0) :
    (((tp a).leadingCoeff : ℚ) : ZMod q) ≠ 0 := by
  rw [CPolynomial.leadingCoeff_toPoly] at hn
  exact ratCast_ne_zero q hn ((mem_Zq q).1 (coeff_mem_of_PI q ha _))

lemma coeff_mem_coeffsL {l : List (Poly ℚ)} {a : Poly ℚ} (ha : a ∈ l) {i : ℕ} (hi : i ≤ a.natDegree) :
    a.coeff i ∈ coeffsL l :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩⟩

lemma IL_of_coeffsL {l : List (Poly ℚ)} (h : ∀ r ∈ coeffsL l, ((r.den : ℕ) : ZMod q) ≠ 0) : IL q l := by
  intro a ha
  refine mem_PI_of_coeff q fun i => ?_
  rw [← CPolynomial.coeff_toPoly]
  by_cases hi : i ≤ a.natDegree
  · exact (mem_Zq q).2 (h _ (coeff_mem_coeffsL ha hi))
  · rw [CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    exact (Zq q).zero_mem

lemma IL_sub {l L : List (Poly ℚ)} (h : IL q L) (hs : ∀ x ∈ l, x ∈ L) : IL q l := fun x hx => h x (hs x hx)

lemma IM_of_flat {A : Mat ℚ} (h : IL q A.flatten) : IM q A := fun r hr x hx => h x (List.mem_flatten.2 ⟨r, hr, hx⟩)

lemma I3_of_flat {T : List (Mat ℚ)} (h : IL q T.flatten.flatten) : I3 q T := fun A hA =>
  IM_of_flat q fun x hx => by
    obtain ⟨r, hr, hx⟩ := List.mem_flatten.1 hx
    exact h x (List.mem_flatten.2 ⟨r, List.mem_flatten.2 ⟨A, hA, hr⟩, hx⟩)

lemma IMC_of_coeffs {c : MaxCert ℚ} (h : ∀ r ∈ coeffsMC c, ((r.den : ℕ) : ZMod q) ≠ 0) : IMC q c := by
  unfold coeffsMC at h
  have hL := IL_of_coeffsL q h
  have s : ∀ {l : List (Poly ℚ)}, (∀ x ∈ l, x ∈ c.one ++ c.m.flatten.flatten ++ [c.p, c.a, c.a₂, c.w, c.al', c.be',
      c.s, c.t] ++ c.U.flatten ++ c.V.flatten ++ c.Vi.flatten ++ c.d ++ c.g ++ c.h ++ c.al ++ c.be ++
      c.ch.flatten.flatten ++ c.chW.flatten.flatten.flatten ++ c.Cw.flatten.flatten ++ c.Psi.flatten ++ c.R.flatten) →
      IL q l := fun hs => IL_sub q hL hs
  have e : ∀ x, x ∈ [c.p, c.a, c.a₂, c.w, c.al', c.be', c.s, c.t] → x ∈ PI q := fun x hx =>
    hL x (by simp only [List.mem_append, hx, true_or, or_true])
  refine ⟨s fun x hx => ?_, I3_of_flat q (s fun x hx => ?_), e _ (by simp), e _ (by simp), e _ (by simp),
    e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp), IM_of_flat q (s fun x hx => ?_),
    IM_of_flat q (s fun x hx => ?_), IM_of_flat q (s fun x hx => ?_), s fun x hx => ?_, s fun x hx => ?_,
    s fun x hx => ?_, s fun x hx => ?_, s fun x hx => ?_, I3_of_flat q (s fun x hx => ?_), fun T hT => ?_,
    I3_of_flat q (s fun x hx => ?_), IM_of_flat q (s fun x hx => ?_), IM_of_flat q (s fun x hx => ?_)⟩
  all_goals first
    | simp only [List.mem_append, hx, true_or, or_true]
    | exact I3_of_flat q (s fun x hx => by
        have : x ∈ c.chW.flatten.flatten.flatten := by
          obtain ⟨r, hr, hx⟩ := List.mem_flatten.1 hx
          obtain ⟨A, hA, hr⟩ := List.mem_flatten.1 hr
          exact List.mem_flatten.2 ⟨r, List.mem_flatten.2 ⟨A, List.mem_flatten.2 ⟨T, hT, hA⟩, hr⟩, hx⟩
        simp only [List.mem_append, this, true_or, or_true])

lemma lget_mem_of_ne {u : List (Poly ℚ)} {j : ℕ} (h : lget u j ≠ 0) : lget u j ∈ u := by
  rw [lget, List.getD_eq_getElem?_getD] at h ⊢
  cases hx : u[j]? with
  | none => rw [hx] at h; exact absurd rfl h
  | some x => exact List.mem_of_getElem? hx

lemma mdet_T {K : Type} [Field K] [DecidableEq K] (f : ℕ → ℕ → Poly K) (n : ℕ) :
    mdet ((List.range n).map fun j => (List.range n).map fun i => f i j) n =
      mdet ((List.range n).map fun i => (List.range n).map fun j => f i j) n := by
  apply CPolynomial.toPoly_injective
  rw [Risch.GC.K.toPoly_mdet, Risch.GC.K.toPoly_mdet, ← Matrix.det_transpose]
  congr 1; ext i j
  simp [Risch.GC.K.toMat, mget, List.getD_eq_getElem?_getD]

/-- **C5a-S2 `goodRedC_of_not_dvd`.** Under C1's `checkAccept` over `ℚ`, every prime `q ∤ badBound` has good
reduction. -/
theorem goodRedC_of_not_dvd' {C : Curve ℚ} {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (h : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hq : ¬ q ∣ badBound C B mc Bi mci) :
    goodRedC q C B mc Bi mci δ = true := by
  have hD : ∀ r ∈ coeffsL C.low ++ coeffsL B.num.flatten ++ coeffsL B.den ++ coeffsMC mc ++ coeffsL Bi.num.flatten ++
      coeffsL Bi.den ++ coeffsMC mci, ((r.den : ℕ) : ZMod q) ≠ 0 := fun r hr =>
    natCast_ne_of_dvd q ((List.dvd_prod (List.mem_map.2 ⟨r, hr, rfl⟩)).trans
      (by unfold badBound; exact (dvd_mul_left _ 2).mul_right _)) hq
  have hN : ∀ r ∈ nonvanish C.n B mc ++ nonvanish C.n Bi mci ++ (C.low.filter (· != 0)).map (·.leadingCoeff),
      ((r.num.natAbs : ℕ) : ZMod q) ≠ 0 := fun r hr =>
    natCast_ne_of_dvd q ((List.dvd_prod (List.mem_map.2 ⟨r, hr, rfl⟩)).trans
      (show _ ∣ badBound C B mc Bi mci by unfold badBound; exact dvd_mul_left _ _)) hq
  have hC : IC q C := IL_of_coeffsL q fun r hr => hD r (by simp only [List.mem_append, hr, true_or, or_true])
  have hB : IB q B := ⟨IM_of_flat q (IL_of_coeffsL q fun r hr => hD r (by simp only [List.mem_append, hr, true_or,
      or_true])), IL_of_coeffsL q fun r hr => hD r (by simp only [List.mem_append, hr, true_or, or_true])⟩
  have hBi : IB q Bi := ⟨IM_of_flat q (IL_of_coeffsL q fun r hr => hD r (by simp only [List.mem_append, hr, true_or,
      or_true])), IL_of_coeffsL q fun r hr => hD r (by simp only [List.mem_append, hr, true_or, or_true])⟩
  have hmc : IMC q mc := IMC_of_coeffs q fun r hr => hD r (by simp only [List.mem_append, hr, true_or, or_true])
  have hmci : IMC q mci := IMC_of_coeffs q fun r hr => hD r (by simp only [List.mem_append, hr, true_or, or_true])
  have h' := h
  simp only [Risch.GC.AC.checkAccept, checkMax, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, -⟩, -⟩, hMI⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h'
  have hdj : ∀ (B' : OrderBasis ℚ) (c' : MaxCert ℚ) (C' : Curve ℚ), checkMaxAt C' B' c' = true →
      ∀ j < C'.n, lget B'.den j ≠ 0 := by
    intro B' c' C' hM' j hj
    simp only [checkMaxAt, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne] at hM'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hd⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hM'
    exact (hd j hj).1
  have hnv : ∀ r ∈ nonvanish C.n B mc, ((r.num.natAbs : ℕ) : ZMod q) ≠ 0 := fun r hr =>
    hN r (by simp only [List.mem_append, hr, true_or])
  have hnvI : ∀ r ∈ nonvanish C.n Bi mci, ((r.num.natAbs : ℕ) : ZMod q) ≠ 0 := fun r hr =>
    hN r (by simp only [List.mem_append, hr, true_or, or_true])
  have hlc : LcUnit q C := fun a ha ha0 => lc_cast_ne q (hC a ha)
    (hN _ (by simp only [List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]; exact Or.inr ⟨a, ⟨ha, ha0⟩, rfl⟩))
  have hden : ∀ (B' : OrderBasis ℚ) (c' : MaxCert ℚ), IB q B' → (∀ r ∈ nonvanish C.n B' c', ((r.num.natAbs : ℕ) : ZMod q) ≠ 0) →
      (∀ j < C.n, lget B'.den j ≠ 0) → ∀ j < C.n, rc q (lget B'.den j) ≠ 0 := by
    intro B' c' hB' hnv' hd j hj
    refine rc_ne_zero q (lc_cast_ne q (lget_mem q hB'.2 j) (hnv' _ ?_))
    simp only [nonvanish, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, lget_mem_of_ne (hd j hj), rfl⟩
  have hdet : ∀ (B' : OrderBasis ℚ) (c' : MaxCert ℚ), IB q B' → (∀ r ∈ nonvanish C.n B' c', ((r.num.natAbs : ℕ) : ZMod q) ≠ 0) →
      rc q (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (B'.num.getD j []) i) C.n) ≠ 0 := by
    intro B' c' hB' hnv'
    have hm : IM q ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (B'.num.getD j []) i) := by
      intro r hr; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
      exact IL_map q _ _ fun j _ => lget_mem q (IL_getD q hB'.1 j) i
    refine rc_ne_zero q (lc_cast_ne q (mdet_mem q hm C.n) ?_)
    rw [← mdet_T (fun i j => lget (B'.num.getD j []) i)]
    exact hnv' _ (by simp [nonvanish])
  have hp : ∀ (B' : OrderBasis ℚ) (c' : MaxCert ℚ), IMC q c' → (∀ r ∈ nonvanish C.n B' c', ((r.num.natAbs : ℕ) : ZMod q) ≠ 0) →
      (((tp c'.p).leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0 := by
    intro B' c' _ hnv'
    rw [← CPolynomial.leadingCoeff_toPoly]; exact hnv' _ (by simp [nonvanish])
  have hw : rc q mc.w ≠ 0 := rc_ne_zero q (lc_cast_ne q hmc.2.2.2.2.2.1 (hnv _ (by simp [nonvanish])))
  have hacc := checkAccept_red q hC hlc hB hBi hmc hmci (hden B mc hB hnv (hdj B mc C hM))
    (hden Bi mci hBi hnvI (hdj Bi mci C.atInf hMI)) (hdet B mc hB hnv) (hdet Bi mci hBi hnvI) (hp B mc hmc hnv)
    (hp Bi mci hmci hnvI) hw h
  unfold goodRedC
  rw [redC_eq q hC, redB_eq q hB, redMC_eq q hmc, redB_eq q hBi, redMC_eq q hmci]
  exact hacc

end Risch.GC.C5

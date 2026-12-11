import Risch.TB.NL.RXModel

/-!
# ADR 0063 step 2: L5 at an exp node, for empty-ledger witness-free runs

The recorded radicals descend to pieces over `K₀` (`rad_desc`); a piece's points are the irreducible
factors of its model polynomial, so a point sum is a sum of multiplicities (`ind_rsP`); with
`flat_pure` and (Sat) every coordinate is integral (`l5_nl`).
-/

open Polynomial CompPoly

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.TB.SF Risch.TB.R3 Risch.TB.BC
  Risch.TB.Sat Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K}
  {K₁ : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁]

theorem pv_map0 (a₀ : Poly K₀) :
    pv 0 (⟨0, polyMapF φ a₀⟩ : Piece K) = LvlK.mapRH φ 0 (pv 0 (⟨0, a₀⟩ : Piece K₀)) := by
  rw [pv_self_zero, pv_self_zero, LvlK.mapRH_coe]
  exact (frac_mapF_ofP φ a₀).symm

theorem pv_mapS (j : ℕ) (a₀ : Poly (LvlK K₀ j)) :
    pv (j + 1) (⟨j + 1, polyMapF (LvlK.mapRH φ j) a₀⟩ : Piece K) =
      LvlK.mapRH φ (j + 1) (pv (j + 1) (⟨j + 1, a₀⟩ : Piece K₀)) := by
  rw [pv_self_succ, pv_self_succ]
  exact (frac_mapF_ofP (LvlK.mapRH φ j) a₀).symm

/-- **A piece in class has a preimage over `K₀`** whose value lifts to the piece's value at every
level above it. -/
theorem QP.desc {pc : Piece K} (h : QP φ pc) : ∃ pc₀ : Piece K₀, pc₀.1 = pc.1 ∧
    (∀ n, pc.1 ≤ n → pv n pc = LvlK.mapRH φ n (pv n pc₀)) := by
  rcases pc with ⟨_ | j, a⟩
  · obtain ⟨⟨a₀, rfl, -, -⟩, -⟩ := h
    refine ⟨⟨0, a₀⟩, rfl, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact pv_map0 a₀
    | succ n hn ih =>
      erw [pv_up _ hn, pv_up (⟨0, a₀⟩ : Piece K₀) (Nat.zero_le n), ih, mapRH_up]
  · obtain ⟨⟨a₀, rfl, -, -⟩, -⟩ := h
    refine ⟨⟨j + 1, a₀⟩, rfl, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact pv_mapS j a₀
    | succ n hn ih =>
      erw [pv_up _ hn, pv_up (⟨j + 1, a₀⟩ : Piece K₀) hn, ih, mapRH_up]

/-- The piece over `K` lifted from a piece over `K₀`. -/
noncomputable def mapPc (φ : K₀ →+* K) : Piece K₀ → Piece K
  | ⟨0, a₀⟩ => ⟨0, polyMapF φ (show Poly K₀ from a₀)⟩
  | ⟨j + 1, a₀⟩ => ⟨j + 1, polyMapF (LvlK.mapRH φ j) (show Poly (LvlK K₀ j) from a₀)⟩

theorem mapPc_fst (pc₀ : Piece K₀) : (mapPc φ pc₀).1 = pc₀.1 := by rcases pc₀ with ⟨_ | j, a⟩ <;> rfl

/-- A `K₀`-piece in class: squarefree, nonzero and monic. -/
def Good₀ : Piece K₀ → Prop
  | ⟨0, a₀⟩ => Squarefree (tp (show Poly K₀ from a₀)) ∧ (tp (show Poly K₀ from a₀)).Monic
  | ⟨j + 1, a₀⟩ => Squarefree (tp (show Poly (LvlK K₀ j) from a₀)) ∧
      (tp (show Poly (LvlK K₀ j) from a₀)).Monic

theorem monic_of_map {F₀ F : Type} [Field F₀] [DecidableEq F₀] [Field F] [DecidableEq F] (ψ : F₀ →+* F)
    {a₀ : Poly F₀} (h : (tp (polyMapF ψ a₀)).Monic) : (tp a₀).Monic := by
  rw [polyMapF_toPoly] at h
  have := h.leadingCoeff
  rw [Polynomial.leadingCoeff_map] at this
  exact ψ.injective (by rw [this, map_one])

/-- **A piece in class is the lift of a good `K₀`-piece.** -/
theorem QP.desc' {pc : Piece K} (h : QP φ pc) : ∃ pc₀ : Piece K₀, pc = mapPc φ pc₀ ∧ Good₀ pc₀ := by
  rcases pc with ⟨_ | j, a⟩
  · obtain ⟨⟨a₀, rfl, hsq, -⟩, hm⟩ := h
    exact ⟨⟨0, a₀⟩, rfl, hsq, monic_of_map φ hm⟩
  · obtain ⟨⟨a₀, rfl, hsq, -⟩, hm⟩ := h
    exact ⟨⟨j + 1, a₀⟩, rfl, hsq, monic_of_map _ hm⟩

theorem pv_mapPc (pc₀ : Piece K₀) : ∀ n, pc₀.1 ≤ n → pv n (mapPc φ pc₀) = LvlK.mapRH φ n (pv n pc₀) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rcases pc₀ with ⟨_ | j, a₀⟩
    · exact pv_map0 a₀
    · exact pv_mapS j a₀
  | succ n hn ih =>
    rw [pv_up (mapPc φ pc₀) (by rw [mapPc_fst]; exact hn), pv_up pc₀ hn, ih, mapRH_up]

section Bridge

variable (κ : K₀ →+* ℂ)

theorem sq_map {F₀ E : Type} [Field F₀] [DecidableEq F₀] [CharZero F₀] [Field E] (ψ : F₀ →+* E)
    {P : F₀[X]} (h : Squarefree P) : Squarefree (P.map ψ) :=
  ((PerfectField.separable_iff_squarefree.mpr h).map).squarefree

/-- For a monic irreducible `q`, membership in a good polynomial's factor set is its multiplicity. -/
theorem ind_rsG₀ {F₀ E : Type} [Field F₀] [DecidableEq F₀] [CharZero F₀] [Field E] [DecidableEq E]
    [CharZero E] (ψ : F₀ →+* E) {a₀ : Poly F₀} (hsq : Squarefree (tp a₀)) (hm : (tp a₀).Monic)
    {q : E[X]} (hq : Irreducible q) (hqm : q.Monic) :
    ind (rsG₀ ψ a₀) q = (cnt q ((tp a₀).map ψ) : ℚ) := by
  have h0 : tp a₀ ≠ 0 := hm.ne_zero
  have hP0 : (tp a₀).map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr h0
  unfold ind
  by_cases hd : q ∣ (tp a₀).map ψ
  · rw [if_pos ((mem_rsG₀ h0 q).mpr ⟨hq, hqm.normalize_eq_self, hd⟩),
      cnt_sq_of_dvd hq hqm hP0 (sq_map ψ hsq) hd]; simp
  · rw [if_neg (fun h' => hd ((mem_rsG₀ h0 q).mp h').2.2), cnt_of_not_dvd hd]; simp

theorem ind_image {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (s : Finset α) (x : α) : ind (s.image f) (f x) = ind s x := by
  unfold ind; simp only [hf.mem_finset_image]

theorem ind_image_out {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} (s : Finset α) (y : β)
    (hy : ∀ x, f x ≠ y) : ind (s.image f) y = 0 := by
  unfold ind
  rw [if_neg]
  intro hm
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
  exact hy x hx

theorem inrS_inj (ℓ : ℕ) : Function.Injective (fun q : (MO ℂ ℓ)[X] => (Sum.inr ⟨ℓ, q⟩ : Pt)) :=
  fun x y h => by simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h; exact h

theorem ind_rsP_inl (pc₀ : Piece K₀) (hg : Good₀ pc₀) {q : ℂ[X]} (hq : Irreducible q) (hqm : q.Monic) :
    ind (rsP φ κ (mapPc φ pc₀)) (Sum.inl q) = (cnt q (mp0 κ pc₀) : ℚ) := by
  rcases pc₀ with ⟨_ | j, a₀⟩
  · show ind (rs0 φ κ (polyMapF φ (show Poly K₀ from a₀))) (Sum.inl q) = _
    unfold rs0
    rw [rsG_map, ind_image Sum.inl_injective]
    exact ind_rsG₀ κ hg.1 hg.2 hq hqm
  · show ind (rsS φ κ j (polyMapF (LvlK.mapRH φ j) (show Poly (LvlK K₀ j) from a₀))) (Sum.inl q) =
      (cnt q 1 : ℚ)
    unfold rsS
    rw [cnt_one, ind_image_out _ _ (fun x h => by cases h)]; simp

theorem ind_rsP_inr (pc₀ : Piece K₀) (hg : Good₀ pc₀) (ℓ : ℕ) {q : (MO ℂ ℓ)[X]} (hq : Irreducible q)
    (hqm : q.Monic) : ind (rsP φ κ (mapPc φ pc₀)) (Sum.inr ⟨ℓ, q⟩) = (cnt q (mpS κ ℓ pc₀) : ℚ) := by
  rcases pc₀ with ⟨_ | j, a₀⟩
  · show ind (rs0 φ κ (polyMapF φ (show Poly K₀ from a₀))) (Sum.inr ⟨ℓ, q⟩) = (cnt q 1 : ℚ)
    unfold rs0
    rw [cnt_one, ind_image_out _ _ (fun x h => by cases h)]; simp
  · show ind (rsS φ κ j (polyMapF (LvlK.mapRH φ j) (show Poly (LvlK K₀ j) from a₀))) (Sum.inr ⟨ℓ, q⟩) = _
    unfold rsS
    rw [rsG_map]
    by_cases hℓ : j = ℓ
    · subst hℓ
      have hmS : mpS κ j (⟨j + 1, a₀⟩ : Piece K₀) =
          (tp (show Poly (LvlK K₀ j) from a₀)).map (S2.embK ℂ κ j) := by simp [mpS]
      rw [hmS, ind_image (inrS_inj j)]
      exact ind_rsG₀ _ hg.1 hg.2 hq hqm
    · rw [show mpS κ ℓ (⟨j + 1, a₀⟩ : Piece K₀) = 1 from mpS_ne κ ℓ _ (by simp [hℓ]), cnt_one,
        ind_image_out _ _ (fun x h => by
          simp only [Sum.inr.injEq, Sigma.mk.injEq] at h; exact hℓ h.1)]
      simp

end Bridge

section Assembly

variable {κ : K₀ →+* ℂ} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)} {e₀ : ExprK K₀}

theorem good_onePc : Good₀ (onePc : Piece K₀) := by
  show Squarefree (tp (1 : Poly K₀)) ∧ (tp (1 : Poly K₀)).Monic
  rw [CPolynomial.toPoly_one]; exact ⟨squarefree_one, Polynomial.monic_one⟩

/-- **A recorded radical descends** to a constant times a good `K₀`-piece. -/
theorem rad_desc {s : StC K} (I : RX φ κ'' S e₀ s) {rn : BRun K} {isExp : List Bool} {gpos : List ℕ}
    {base : List (Piece K × Bool)} {cls : List (Option (Piece K))}
    (hS : SIn φ κ rn s.T isExp gpos base cls) (j : Fin s.n) {pc : Piece K}
    (hj : cls.getD j none = some pc) :
    ∃ pc₀ : Piece K₀, ∃ c₀ : K₀, Good₀ pc₀ ∧ pc₀.1 ≤ s.n ∧ c₀ ≠ 0 ∧ pc = mapPc φ pc₀ ∧
      I.T₀.rad j = LvlK.cst s.n c₀ * pv s.n pc₀ := by
  obtain ⟨hle, hq, c, hc, hr⟩ := hS.spl j pc hj
  obtain ⟨pc₀, rfl, hg⟩ := QP.desc' hq
  have hle₀ : pc₀.1 ≤ s.n := by rw [← mapPc_fst (φ := φ)]; exact hle
  have hpv := pv_mapPc (φ := φ) pc₀ s.n hle₀
  have hrad0 : I.T₀.rad j ≠ 0 := (TowerK.rad_specS I.T₀ j).1
  have hpv0 : pv s.n pc₀ ≠ 0 := by
    intro h0
    apply (TowerK.rad_specS s.T j).1
    rw [hr, hpv, h0, map_zero, mul_zero]
  have hq' : LvlK.mapRH φ s.n (I.T₀.rad j / pv s.n pc₀) = LvlK.cst s.n c := by
    rw [map_div₀, ← I.hrl j, hr, hpv, mul_div_assoc, div_self ((_root_.map_ne_zero _).mpr hpv0), mul_one]
  obtain ⟨d, hd⟩ := Risch.TB.L5.const_desc s.n _ c hq'
  have hrd : I.T₀.rad j = LvlK.cst s.n d * pv s.n pc₀ := by rw [← hd, div_mul_cancel₀ _ hpv0]
  refine ⟨pc₀, d, hg, hle₀, fun h0 => hrad0 ?_, rfl, hrd⟩
  rw [hrd, h0, map_zero, zero_mul]

/-- **The exp value's power in the model**: with ChainTrans, `ŷ ∈ F_p ⊆ Ev φ₀`, and its model image
`Y` satisfies `Yᴺ = γ · Π embK(radⱼ)^{aⱼ}`. -/
theorem l5_model_eq (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    {s : StC K} (I : RX φ κ'' S e₀ s) (hT : IsRegularTowerK s.T)
    {p : ℕ} {b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some (.exp b₀))
    {v : LvlK K s.n} (hg : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some v) {r : Fin s.n → ℚ}
    (hr : spanQS s.T.w (s.T.D v) = some r) (hdA : b₀.eval κ'' S (X z₀) ∈ S.A)
    (hvis : ∀ q, q < p ↔ ∃ pv ∈ s.val, pv.1 = q)
    (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {N : ℕ} (hN : N ≠ 0)
    {a : Fin s.n → ℤ} (ha : ∀ j, (a j : ℚ) = N * r j) :
    ∃ γ : ℂ, γ ≠ 0 ∧ ∃ Y : MO ℂ s.n,
      Y ^ N = algebraMap ℂ (MO ℂ s.n) γ * ∏ j, S2.embK ℂ κ s.n (I.T₀.rad j) ^ a j := by
  obtain ⟨γ, hγ, hpow⟩ := I.pow hι hn₀ hg hr hdA hN ha
  set y := S.E (b₀.eval κ'' S (X z₀)) with hy
  have hFp : IntermediateField.adjoin ℂ (insert (X z₀) {y | ∃ q < p,
      y = (e₀.subterms.getD q .x).eval κ'' S (X z₀)}) = Fv κ'' S e₀ s := by
    unfold Fv; congr 2; ext y'
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩; obtain ⟨pv, hpv, rfl⟩ := (hvis q).mp hq; exact ⟨pv, hpv, rfl⟩
    · rintro ⟨pv, hpv, rfl⟩; exact ⟨pv.1, (hvis _).mpr ⟨pv, hpv, rfl⟩, rfl⟩
  have hw : cc z₀ γ * ∏ j, I.φ₀ (I.T₀.rad j) ^ a j ∈ Fv κ'' S e₀ s :=
    mul_mem (IntermediateField.algebraMap_mem _ γ)
      (prod_mem fun j _ => zpow_mem (I.hrad j) _)
  have hyF : y ∈ Fv κ'' S e₀ s := by
    have halg := isAlgebraic_of_pow hN hw hpow
    have hp : p < e₀.subterms.length := (List.getElem?_eq_some_iff.mp hn₀).1
    have := hch p hp (by rw [getD_of_getElem?K hn₀]; trivial)
    simp only at this
    rw [getD_of_getElem?K hn₀, hFp] at this
    exact this halg
  have hyE := I.Fv_le_Ev hyF
  have hκ' : ∀ c, κ'' c = cc z₀ (κ c) := hκ
  letI := restrictDifferential (Ev I.φ₀) (Ev_deriv_mem I.hD)
  obtain ⟨ρR, hρR⟩ := I.realizationK κ hκ'
  have hκeq : ρR.κ = κ := by
    ext c
    have h1 := congrArg Subtype.val (ρR.cst c)
    rw [hρR, I.hc, hκ] at h1
    exact (algebraMap ℂ (M z₀)).injective h1.symm
  have hreg := I.lift.regular hT
  let Φ := ρR.equivModel hreg
  refine ⟨γ, hγ, Φ.symm ⟨y, hyE⟩, ?_⟩
  have hΦ : ∀ x, ((Φ (S2.embK ℂ κ s.n x) : Ev I.φ₀) : M z₀) = I.φ₀ x := by
    intro x; rw [← hκeq]; exact (congrArg Subtype.val (ρR.equivModel_emb hreg x)).trans (hρR x)
  apply Φ.injective
  rw [map_pow, AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.commutes, map_prod]
  apply Subtype.ext
  push_cast
  rw [hpow]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hΦ, map_zpow₀ Φ]
  exact (map_zpow₀ (Ev I.φ₀).val (Φ (S2.embK ℂ κ s.n (I.T₀.rad j))) (a j)).symm

/-- Per generator: a good `K₀`-piece and constant for its radical (recorded), or the unit piece with
the radical an `N`-th power (unrecorded). -/
theorem gen_data (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) {s : StC K} (I : RX φ κ'' S e₀ s)
    {rn : BRun K} {isExp : List Bool} {gpos : List ℕ} {base : List (Piece K × Bool)}
    {cls : List (Option (Piece K))} (hS : SIn φ κ rn s.T isExp gpos base cls) {N : ℕ}
    {a : Fin s.n → ℤ} (hun : ∀ j : Fin s.n, cls.getD j none = none → (N : ℤ) ∣ a j) (j : Fin s.n) :
    ∃ pc₀ : Piece K₀, ∃ c₀ : K₀, ∃ m : ℤ, Good₀ pc₀ ∧ pc₀.1 ≤ s.n ∧ c₀ ≠ 0 ∧ pv s.n pc₀ ≠ 0 ∧
      S2.embK ℂ κ s.n (I.T₀.rad j) ^ a j =
        (algebraMap ℂ (MO ℂ s.n) (κ c₀) * S2.embK ℂ κ s.n (pv s.n pc₀)) ^ a j *
          (S2.embK ℂ κ s.n (I.T₀.rad j) ^ m) ^ N ∧
      (∀ pc, cls.getD j none = some pc → pc = mapPc φ pc₀) ∧
      (cls.getD j none = none → pc₀ = onePc) := by
  cases hj : cls.getD j none with
  | some pc =>
    obtain ⟨pc₀, c₀, hg, hle, hc0, rfl, hrad⟩ := rad_desc I hS j hj
    have hpv0 : pv s.n pc₀ ≠ 0 := by
      intro h0; apply (TowerK.rad_specS I.T₀ j).1; rw [hrad, h0, mul_zero]
    refine ⟨pc₀, c₀, 0, hg, hle, hc0, hpv0, ?_, fun pc h => (Option.some_injective _ h).symm, fun h => by simp at h⟩
    rw [hrad, map_mul, S2.embK_cst, zpow_zero, one_pow, mul_one]
  | none =>
    obtain ⟨m, hm⟩ := hun j hj
    refine ⟨onePc, 1, m, good_onePc, Nat.zero_le _, one_ne_zero, by rw [pv_onePc]; exact one_ne_zero,
      ?_, fun pc h => by simp at h, fun _ => rfl⟩
    rw [pv_onePc, map_one, map_one, map_one, mul_one, one_zpow, one_mul, hm, ← zpow_natCast,
      ← zpow_mul, mul_comm]

theorem Good₀.mp0_monic {pc₀ : Piece K₀} (h : Good₀ pc₀) : (mp0 κ pc₀).Monic := by
  rcases pc₀ with ⟨_ | j, a₀⟩
  · exact h.2.map κ
  · exact Polynomial.monic_one

theorem Good₀.mpS_monic {pc₀ : Piece K₀} (h : Good₀ pc₀) (ℓ : ℕ) : (mpS κ ℓ pc₀).Monic := by
  rcases pc₀ with ⟨_ | j, a₀⟩
  · exact Polynomial.monic_one
  · simp only [mpS]
    split_ifs with hj
    · subst hj; exact h.2.map _
    · exact Polynomial.monic_one

/-- The unit piece has no points. -/
theorem ind_onePc (α : Pt) : ind (rsP φ κ (mapPc φ (onePc : Piece K₀))) α = 0 := by
  show ind (rs0 φ κ (polyMapF φ (1 : Poly K₀))) α = 0
  rw [(rsAxL0 φ κ).zero _ (by rw [polyMapF_natDegree]; rfl)]
  simp [ind]

/-- A point that is not a monic irreducible lies in no piece. -/
theorem ind_rsP_inl_out (pc₀ : Piece K₀) (hg : Good₀ pc₀) {q : ℂ[X]} (hq : ¬ (Irreducible q ∧ q.Monic)) :
    ind (rsP φ κ (mapPc φ pc₀)) (Sum.inl q) = 0 := by
  rcases pc₀ with ⟨_ | j, a₀⟩
  · show ind (rs0 φ κ (polyMapF φ (show Poly K₀ from a₀))) (Sum.inl q) = 0
    unfold rs0
    rw [rsG_map, ind_image Sum.inl_injective]
    unfold ind
    rw [if_neg]
    intro hm
    obtain ⟨hi, hn, -⟩ := (mem_rsG₀ hg.2.ne_zero q).mp hm
    exact hq ⟨hi, by rw [← hn]; exact monic_normalize hi.ne_zero⟩
  · show ind (rsS φ κ j _) (Sum.inl q) = 0
    unfold rsS
    exact ind_image_out _ _ (fun x h => by cases h)

theorem ind_rsP_inr_out (pc₀ : Piece K₀) (hg : Good₀ pc₀) (ℓ : ℕ) {q : (MO ℂ ℓ)[X]}
    (hq : ¬ (Irreducible q ∧ q.Monic)) : ind (rsP φ κ (mapPc φ pc₀)) (Sum.inr ⟨ℓ, q⟩) = 0 := by
  rcases pc₀ with ⟨_ | j, a₀⟩
  · show ind (rs0 φ κ _) (Sum.inr ⟨ℓ, q⟩) = 0
    unfold rs0
    exact ind_image_out _ _ (fun x h => by cases h)
  · show ind (rsS φ κ j (polyMapF (LvlK.mapRH φ j) (show Poly (LvlK K₀ j) from a₀))) (Sum.inr ⟨ℓ, q⟩) = 0
    unfold rsS
    rw [rsG_map]
    by_cases hℓ : j = ℓ
    · subst hℓ
      rw [ind_image (inrS_inj j)]
      unfold ind
      rw [if_neg]
      intro hm
      obtain ⟨hi, hn, -⟩ := (mem_rsG₀ hg.2.ne_zero q).mp hm
      exact hq ⟨hi, by rw [← hn]; exact monic_normalize hi.ne_zero⟩
    · exact ind_image_out _ _ (fun x h => by
        simp only [Sum.inr.injEq, Sigma.mk.injEq] at h; exact hℓ h.1)

/-- A point sum over generators, as a sum over the chosen `K₀`-pieces. -/
theorem tmG_eq {cls : List (Option (Piece K))} {n : ℕ} (hlen : cls.length = n) (pcF : Fin n → Piece K₀)
    (hrec : ∀ j : Fin n, ∀ pc, cls.getD j none = some pc → pc = mapPc φ (pcF j))
    (hnone : ∀ j : Fin n, cls.getD j none = none → pcF j = onePc) (r : Fin n → ℚ) (α : Pt) :
    ∑ i ∈ Finset.range cls.length, tmG (rsP φ κ) (cls.getD i none)
        (if h : i < n then r ⟨i, h⟩ else 0) α =
      ∑ j : Fin n, r j * ind (rsP φ κ (mapPc φ (pcF j))) α := by
  rw [hlen, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos j.2]
  cases hj : cls.getD j none with
  | some pc => rw [hrec j pc hj]; rfl
  | none => rw [hnone j hj, ind_onePc, mul_zero]; rfl

/-- **The core of L5 in the model**: from `Yᴺ = γ·Π embK(radⱼ)^{N rⱼ}`, with the unrecorded
coordinates integral, every coordinate is integral. -/
theorem l5_core (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) {s : StC K} (I : RX φ κ'' S e₀ s)
    {rn : BRun K} {isExp : List Bool} {gpos : List ℕ} {base : List (Piece K × Bool)}
    {cls : List (Option (Piece K))} (hS : SIn φ κ rn s.T isExp gpos base cls) {N : ℕ} (hN : N ≠ 0)
    {r : Fin s.n → ℚ} {a : Fin s.n → ℤ} (ha : ∀ j, (a j : ℚ) = N * r j)
    (hun : ∀ j : Fin s.n, cls.getD j none = none → (r j).den = 1) {γ : ℂ} (hγ : γ ≠ 0)
    {Y : MO ℂ s.n} (hY : Y ^ N = algebraMap ℂ (MO ℂ s.n) γ * ∏ j, S2.embK ℂ κ s.n (I.T₀.rad j) ^ a j) :
    ∀ j, (r j).den = 1 := by
  classical
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hunN : ∀ j : Fin s.n, cls.getD j none = none → (N : ℤ) ∣ a j := by
    intro j hj
    refine ⟨(r j).num, ?_⟩
    have h1 := ha j
    rw [← Rat.num_div_den (r j), hun j hj] at h1
    exact_mod_cast (by simpa using h1 : (a j : ℚ) = N * (r j).num)
  choose pcF c₀ m hg hle hc0 hpv heq hrec hnone using gen_data hκ I hS hunN
  set W : MO ℂ s.n := ∏ j, S2.embK ℂ κ s.n (I.T₀.rad j) ^ m j
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _
    ((map_ne_zero_iff _ (S2.embK ℂ κ s.n).injective).mpr (TowerK.rad_specS I.T₀ j).1)
  set γ' : ℂ := γ * ∏ j, κ (c₀ j) ^ a j
  have hγ' : γ' ≠ 0 := mul_ne_zero hγ (Finset.prod_ne_zero_iff.mpr fun j _ =>
    zpow_ne_zero _ ((map_ne_zero_iff _ κ.injective).mpr (hc0 j)))
  have hY' : (Y / W) ^ N = algebraMap ℂ (MO ℂ s.n) γ' * ∏ j, S2.embK ℂ κ s.n (pv s.n (pcF j)) ^ a j := by
    have e1 : Y ^ N = (algebraMap ℂ (MO ℂ s.n) γ * ∏ j, (algebraMap ℂ (MO ℂ s.n) (κ (c₀ j)) *
        S2.embK ℂ κ s.n (pv s.n (pcF j))) ^ a j) * W ^ N := by
      rw [hY, Finset.prod_congr rfl fun j _ => heq j, Finset.prod_mul_distrib, Finset.prod_pow]; ring
    rw [div_pow, e1, mul_div_cancel_right₀ _ (pow_ne_zero _ hW)]
    simp only [mul_zpow, Finset.prod_mul_distrib, γ', map_mul, map_prod, map_zpow₀]
    ring
  obtain ⟨C0, CS⟩ := flat_pure κ hN s.n pcF a (Y / W) γ' hγ' hle hpv
    (fun j => (hg j).mp0_monic) (fun j ℓ => (hg j).mpS_monic ℓ) hY'
  -- (Sat)
  have hsums : ∀ α : Pt, ∃ z : ℤ, ∑ i ∈ Finset.range cls.length, tmG (rsP φ κ) (cls.getD i none)
      (if h : i < s.n then r ⟨i, h⟩ else 0) α = z := by
    intro α
    rw [tmG_eq hS.len.1 pcF hrec hnone r α]
    rcases α with q | ⟨ℓ, q⟩
    · by_cases hq : Irreducible q ∧ q.Monic
      · obtain ⟨z, hz⟩ := C0 q hq.1 hq.2
        refine ⟨z, ?_⟩
        have h1 : ∑ j, r j * ind (rsP φ κ (mapPc φ (pcF j))) (Sum.inl q) =
            (∑ j, (a j : ℚ) * cnt q (mp0 κ (pcF j))) / N := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ind_rsP_inl κ (pcF j) (hg j) hq.1 hq.2, ha j]; field_simp
        rw [h1]
        have h2 : (∑ j, (a j : ℚ) * cnt q (mp0 κ (pcF j))) = ((N : ℤ) * z : ℤ) := by
          rw [← hz]; push_cast; rfl
        rw [h2]; push_cast; field_simp
      · exact ⟨0, by simp [ind_rsP_inl_out _ (hg _) hq]⟩
    · by_cases hq : Irreducible q ∧ q.Monic
      · obtain ⟨z, hz⟩ := CS ℓ q hq.1 hq.2
        refine ⟨z, ?_⟩
        have h1 : ∑ j, r j * ind (rsP φ κ (mapPc φ (pcF j))) (Sum.inr ⟨ℓ, q⟩) =
            (∑ j, (a j : ℚ) * cnt q (mpS κ ℓ (pcF j))) / N := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ind_rsP_inr κ (pcF j) (hg j) ℓ hq.1 hq.2, ha j]; field_simp
        rw [h1]
        have h2 : (∑ j, (a j : ℚ) * cnt q (mpS κ ℓ (pcF j))) = ((N : ℤ) * z : ℤ) := by
          rw [← hz]; push_cast; rfl
        rw [h2]; push_cast; field_simp
      · exact ⟨0, by simp [ind_rsP_inr_out _ (hg _) ℓ hq]⟩
  intro j
  cases hj : cls.getD j none with
  | none => exact hun j hj
  | some pc =>
    obtain ⟨z, hz⟩ := hS.sat _ hsums j pc hj
    rw [dif_pos j.2] at hz
    rw [hz]; rfl

/-- **L5 for empty-ledger witness-free runs.** At a pass state with both invariants (positions
`[0, p)` visited), an exp node whose argument's derivative has span coordinates `r`, with its unsplit
log coordinates integral, has every coordinate integral. -/
theorem l5_nl (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    {rn : BRun K} {b : BSt K₁ K} (I : RX φ κ'' S e₀ b.s) (hT : IsRegularTowerK b.s.T)
    {cls : List (Option (Piece K))} (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls)
    {p : ℕ} {b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some (.exp b₀))
    {v : LvlK K b.s.n} (hg : b.s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some v)
    {r : Fin b.s.n → ℚ} (hr : spanQS b.s.T.w (b.s.T.D v) = some r)
    (hdA : b₀.eval κ'' S (X z₀) ∈ S.A)
    (hvis : ∀ q, q < p ↔ ∃ pv ∈ b.s.val, pv.1 = q)
    (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀)
    (huns : ∀ j : Fin b.s.n, (r j).den ≠ 1 → b.isExp.getD j false = false →
      b.gpos.getD j 0 ∈ rn.splitAt) :
    ∀ j, (r j).den = 1 := by
  obtain ⟨N, hN, a, ha⟩ := Risch.TB.L5.common_den r
  obtain ⟨γ, hγ, Y, hY⟩ := l5_model_eq hι hκ I hT hn₀ hg hr hdA hvis hch hN ha
  refine l5_core hκ I hS hN ha (fun j hj => ?_) hγ hY
  by_contra hd
  obtain ⟨he, hns⟩ := hS.uns j hj
  exact hns (huns j hd he)

end Assembly

end Risch.TB.NL

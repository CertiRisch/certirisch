import Risch.TB.NL.AlgDeriv
import Risch.TB.Absorbed
import Risch.TB.L17

/-!
# ADR 0063 step 3: every defined exp-free expression has a transcendental chain

`ChainTrans` asks, at each exp/log subterm, that its value lie in the field `F_p` generated over `C`
by `X` and the earlier subterms' values once it is algebraic over `F_p`. Each `F_p` is closed under
`′` (`chainF_deriv_mem`: the values' derivatives are polynomial in earlier values). A log's value has
derivative `a′/a ∈ F_p`, so the trace lemma (`mem_of_isAlgebraic_deriv_mem`) gives it. Hence every
defined input without `exp` meets `ChainTrans` (`chainTrans_of_expFree`). An exp's value has only its
power in `F_p` from the trace argument; exps are not covered here.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] [CharZero L]

/-- The field of `ChainTrans` at position `p`. -/
noncomputable def chainF (σ' : K₀ →+* L) (S : ExpLog L) (X : L) (e₀ : ExprK K₀) (p : ℕ) :
    IntermediateField C L :=
  IntermediateField.adjoin C (insert X {y | ∃ q < p, y = (e₀.subterms.getD q .x).eval σ' S X})

theorem chainF_mono {σ' : K₀ →+* L} {S : ExpLog L} {X : L} {e₀ : ExprK K₀} {p p' : ℕ} (h : p ≤ p') :
    chainF (C := C) σ' S X e₀ p ≤ chainF σ' S X e₀ p' := by
  refine IntermediateField.adjoin.mono _ _ _ (Set.insert_subset_insert ?_)
  rintro y ⟨q, hq, rfl⟩; exact ⟨q, lt_of_lt_of_le hq h, rfl⟩

theorem val_mem_chainF {σ' : K₀ →+* L} {S : ExpLog L} {X : L} {e₀ : ExprK K₀} {q p : ℕ} (h : q < p) :
    (e₀.subterms.getD q .x).eval σ' S X ∈ chainF (C := C) σ' S X e₀ p :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨q, h, rfl⟩)

theorem X_mem_chainF {σ' : K₀ →+* L} {S : ExpLog L} {X : L} {e₀ : ExprK K₀} {p : ℕ} :
    X ∈ chainF (C := C) σ' S X e₀ p :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

/-- A child of the subterm at `q` is the subterm at some earlier position. -/
theorem child_earlier {e₀ : ExprK K₀} {q : ℕ} (hq : q < e₀.subterms.length) {c : ExprK K₀}
    (hc : c ∈ (e₀.subterms.getD q .x).children) : ∃ i < q, e₀.subterms.getD i .x = c := by
  rw [List.getD_eq_getElem _ _ hq] at hc
  have hm := Risch.TB.ExprK.childrenFirst_subterms e₀ q hq c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  exact ⟨j, lt_of_lt_of_le hj (Nat.min_le_left _ _), List.getD_eq_getElem _ _ _⟩

/-- **The values' derivatives**: the subterm at `q` has its derivative in `F_{q+1}`. -/
theorem val_deriv_mem {σ' : K₀ →+* L} {S : ExpLog L} {X : L} (hX : X′ = 1)
    (hσ : ∀ c, (σ' c)′ = 0) {e₀ : ExprK K₀} (hdef : e₀.Defined σ' S X) :
    ∀ q, q < e₀.subterms.length →
      ((e₀.subterms.getD q .x).eval σ' S X)′ ∈ chainF (C := C) σ' S X e₀ (q + 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq
  have hmem : e₀.subterms.getD q .x ∈ e₀.subterms := by
    rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq
  have hds := defined_of_mem hdef hmem
  -- a child's value and derivative lie in `F_{q+1}`
  have hch : ∀ c ∈ (e₀.subterms.getD q .x).children,
      c.eval σ' S X ∈ chainF (C := C) σ' S X e₀ (q + 1) ∧
      (c.eval σ' S X)′ ∈ chainF (C := C) σ' S X e₀ (q + 1) := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := child_earlier hq hc
    exact ⟨val_mem_chainF (by omega),
      chainF_mono (by omega) (ih i hi (lt_trans hi hq))⟩
  have hself : (e₀.subterms.getD q .x).eval σ' S X ∈ chainF (C := C) σ' S X e₀ (q + 1) :=
    val_mem_chainF (Nat.lt_succ_self q)
  set F := chainF (C := C) σ' S X e₀ (q + 1)
  revert hch hself hds
  generalize e₀.subterms.getD q .x = s
  intro hds hch hself
  cases s with
  | x => simp only [ExprK.eval, hX]; exact F.one_mem
  | cst c => simp only [ExprK.eval, hσ]; exact F.zero_mem
  | add a b =>
    obtain ⟨-, ha⟩ := hch a (by simp [ExprK.children])
    obtain ⟨-, hb⟩ := hch b (by simp [ExprK.children])
    simp only [ExprK.eval, map_add]; exact F.add_mem ha hb
  | mul a b =>
    obtain ⟨ha0, ha⟩ := hch a (by simp [ExprK.children])
    obtain ⟨hb0, hb⟩ := hch b (by simp [ExprK.children])
    simp only [ExprK.eval, Derivation.leibniz, smul_eq_mul]
    exact F.add_mem (F.mul_mem ha0 hb) (F.mul_mem hb0 ha)
  | neg a =>
    obtain ⟨-, ha⟩ := hch a (by simp [ExprK.children])
    simp only [ExprK.eval, map_neg]; exact F.neg_mem ha
  | inv a =>
    obtain ⟨ha0, ha⟩ := hch a (by simp [ExprK.children])
    simp only [ExprK.eval, Derivation.leibniz_inv, smul_eq_mul]
    exact F.mul_mem (F.neg_mem (pow_mem (F.inv_mem ha0) 2)) ha
  | zpow a k =>
    obtain ⟨ha0, ha⟩ := hch a (by simp [ExprK.children])
    simp only [ExprK.eval, Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul]
    exact F.mul_mem (F.intCast_mem k) (F.mul_mem (F.toSubfield.zpow_mem ha0 _) ha)
  | exp a =>
    obtain ⟨ha0, ha⟩ := hch a (by simp [ExprK.children])
    simp only [ExprK.eval]
    rw [S.deriv_E _ hds.2]
    exact F.mul_mem ha hself
  | log a =>
    obtain ⟨ha0, ha⟩ := hch a (by simp [ExprK.children])
    simp only [ExprK.eval]
    rw [S.deriv_Lg hds.2]
    exact F.div_mem ha ha0

/-- **Each `F_p` is closed under `′`.** -/
theorem chainF_deriv_mem {σ' : K₀ →+* L} {S : ExpLog L} {X : L} (hX : X′ = 1)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hσ : ∀ c, (σ' c)′ = 0) {e₀ : ExprK K₀}
    (hdef : e₀.Defined σ' S X) (p : ℕ) :
    ∀ a ∈ chainF (C := C) σ' S X e₀ p, a′ ∈ chainF (C := C) σ' S X e₀ p := by
  intro a ha
  set F := chainF (C := C) σ' S X e₀ p
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨q, hq, rfl⟩
    · rw [hX]; exact F.one_mem
    · by_cases hql : q < e₀.subterms.length
      · exact chainF_mono (by omega) (val_deriv_mem hX hσ hdef q hql)
      · rw [List.getD_eq_default _ _ (by omega)]; simp only [ExprK.eval, hX]; exact F.one_mem
  | algebraMap c => rw [hconst]; exact F.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact F.add_mem hx hy
  | mul x y hx0 hy0 hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact F.add_mem (F.mul_mem hx0 hy) (F.mul_mem hy0 hx)
  | inv x hx0 hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact F.mul_mem (F.neg_mem (pow_mem (F.inv_mem hx0) 2)) hx

/-- **Every defined exp-free expression has a transcendental chain** (constants of `L` in `C`). -/
theorem chainTrans_of_expFree {σ' : K₀ →+* L} {S : ExpLog L} {X : L} (hX : X′ = 1)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (hσ : ∀ c, (σ' c)′ = 0) {e₀ : ExprK K₀} (hdef : e₀.Defined σ' S X)
    (hexp : ∀ a, ExprK.exp a ∉ e₀.subterms) : ChainTrans (C := C) σ' S X e₀ := by
  intro p hp hkind
  have hmem : e₀.subterms.getD p .x ∈ e₀.subterms := by
    rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp
  have hds := defined_of_mem hdef hmem
  have hF := chainF_deriv_mem (C := C) hX hconst hσ hdef p
  revert hkind hmem hds
  generalize hs : e₀.subterms.getD p .x = s
  intro hkind hmem hds
  cases s with
  | exp a => exact absurd hmem (hexp a)
  | log a =>
    dsimp only
    intro halg
    obtain ⟨i, hi, hia⟩ := child_earlier (c := a) hp (by rw [hs]; simp [ExprK.children])
    have ha0 : a.eval σ' S X ∈ chainF (C := C) σ' S X e₀ p := by rw [← hia]; exact val_mem_chainF hi
    have ha : (a.eval σ' S X)′ ∈ chainF (C := C) σ' S X e₀ p := by
      rw [← hia]
      exact chainF_mono (by omega) (val_deriv_mem hX hσ hdef i (lt_trans hi hp))
    have hv : (S.Lg (a.eval σ' S X))′ ∈ chainF (C := C) σ' S X e₀ p := by
      rw [S.deriv_Lg hds.2]; exact (chainF σ' S X e₀ p).div_mem ha ha0
    exact mem_of_isAlgebraic_deriv_mem hC (chainF σ' S X e₀ p) hF hv halg
  | _ => exact absurd hkind (by simp)

end Risch.TB.NL

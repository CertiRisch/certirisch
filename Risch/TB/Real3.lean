import Risch.TB.S6Undef
import Risch.TB.SF

/-!
# ADR 0055 stage 2b-ii: L3, the realization of a pass state's descended tower

* `TLift.regular`: the descended tower `T₀` is regular when `T` is (a step target in the `ℚ`-span
  of `T₀`'s `w`s maps into the span of `T`'s).
-/

namespace Risch.TB.SF

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly

section Regular

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K}

omit [ConstSpan K₀] [ConstSpan K] in
theorem mapRH_combQK {n m : ℕ} (r : Fin m → ℚ) (g : Fin m → LvlK K₀ n) :
    LvlK.mapRH φ n (combQK r g) = combQK r (fun j => LvlK.mapRH φ n (g j)) := by
  unfold combQK
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_ratCast]

/-- A step target that maps into the span of `T`'s `w`s: the snoc of `T₀` is regular when `T`'s is. -/
theorem regular_snoc_lift {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (hT : TLift φ T₀ T)
    (hT₀ : IsRegularTowerK T₀) (hTr : IsRegularTowerK T) {s₀ : StepK K₀ n} {s : StepK K n}
    (hs : IsRegularTowerK (T.snoc s))
    (htgt : LvlK.mapRH φ n (stepTargetS T₀ s₀) = stepTargetS T s) :
    IsRegularTowerK (T₀.snoc s₀) := by
  apply regular_snoc hT₀
  rw [spanQS_none_iff]
  intro r hr
  have hnone : spanQS T.w (stepTargetS T s) = none := by
    by_contra hne
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
    have h1 := (stepCheckS_spec T hTr s).1.mpr hs
    unfold stepCheckS at h1
    rw [hq] at h1
    revert h1
    cases s <;> simp only [stepFromS] <;> (try split_ifs) <;> simp
  rw [spanQS_none_iff] at hnone
  apply hnone r
  rw [← htgt, ← hr, mapRH_combQK]
  exact congrArg _ (funext fun j => hT.w j)

/-- **The descended tower is regular** when `T` is. -/
theorem TLift.regular {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (h : TLift φ T₀ T)
    (hT : IsRegularTowerK T) : IsRegularTowerK T₀ := by
  induction h with
  | base => exact IsRegularTowerK.base
  | @log n T₀ T u₀ u hu₀ hu k hT' hw ih =>
    have hTr := IsRegularTowerK.of_snoc hT
    have hk : LvlK.cst n k ≠ 0 := fun h0 => hu (by rw [hw, h0, zero_mul])
    refine regular_snoc_lift hT' (ih hTr) hTr hT ?_
    show LvlK.mapRH φ n (T₀.D u₀ / u₀) = T.D u / u
    rw [map_div₀, hT'.D, hw, Derivation.leibniz, Risch.StructureK.D_cst, smul_zero, add_zero,
      smul_eq_mul, mul_div_mul_left _ _ hk]
  | @exp n T₀ T b₀ b c hT' hw ih =>
    have hTr := IsRegularTowerK.of_snoc hT
    refine regular_snoc_lift hT' (ih hTr) hTr hT ?_
    show LvlK.mapRH φ n (T₀.D b₀) = T.D b
    rw [hT'.D, hw, Derivation.map_add, Risch.StructureK.D_cst, add_zero]

end Regular

end Risch.TB.SF

namespace Risch.TB.R3

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section Act

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}

/-- A constant of `M z₀`. -/
noncomputable abbrev cc (z₀ : ℂ) (γ : ℂ) : M z₀ := algebraMap ℂ (M z₀) γ

/-- **The actual-value relation** of a visited value `v` (of the `K`-level) with the realization `φ₀`
of the descended tower, by the subterm's SF class: `P` exactly, `S` up to an additive constant, `F`
up to a constant factor, `C` a constant; nothing for `T`. -/
def ActOK (φ : K₀ →+* K) (κ'' : K₀ →+* M z₀) (S : ExpLog (M z₀)) (e : ExprK K₀) {n : ℕ}
    (φ₀ : LvlK K₀ n →+* M z₀) (v : LvlK K n) : Prop :=
  match (sfShape e).1 with
  | .P => ∃ v₀, v = LvlK.mapRH φ n v₀ ∧ e.eval κ'' S (X z₀) = φ₀ v₀
  | .S => ∃ v₀ c γ, v = LvlK.mapRH φ n v₀ + LvlK.cst n c ∧ e.eval κ'' S (X z₀) = φ₀ v₀ + cc z₀ γ
  | .F => ∃ v₀ c γ, v = LvlK.cst n c * LvlK.mapRH φ n v₀ ∧ e.eval κ'' S (X z₀) = cc z₀ γ * φ₀ v₀
  | .C => ∃ c γ, v = LvlK.cst n c ∧ e.eval κ'' S (X z₀) = cc z₀ γ
  | .T => True

/-- The `S` view (`P`, `S`, `C`). -/
theorem ActOK.Sv {e : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {v : LvlK K n}
    (h : ActOK φ κ'' S e φ₀ v) (hS : (sfShape e).1 = .P ∨ (sfShape e).1 = .S ∨ (sfShape e).1 = .C) :
    ∃ v₀ c γ, v = LvlK.mapRH φ n v₀ + LvlK.cst n c ∧ e.eval κ'' S (X z₀) = φ₀ v₀ + cc z₀ γ := by
  unfold ActOK at h
  rcases hS with hS | hS | hS <;> rw [hS] at h
  · obtain ⟨v₀, rfl, he⟩ := h; exact ⟨v₀, 0, 0, by simp, by simp [he]⟩
  · exact h
  · obtain ⟨c, γ, rfl, he⟩ := h; exact ⟨0, c, γ, by simp, by simp [he]⟩

/-- The `F` view (`P`, `F`, `C`). -/
theorem ActOK.Fv {e : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {v : LvlK K n}
    (h : ActOK φ κ'' S e φ₀ v) (hF : (sfShape e).1 = .P ∨ (sfShape e).1 = .F ∨ (sfShape e).1 = .C) :
    ∃ v₀ c γ, v = LvlK.cst n c * LvlK.mapRH φ n v₀ ∧ e.eval κ'' S (X z₀) = cc z₀ γ * φ₀ v₀ := by
  unfold ActOK at h
  rcases hF with hF | hF | hF <;> rw [hF] at h
  · obtain ⟨v₀, rfl, he⟩ := h; exact ⟨v₀, 1, 1, by simp, by simp [he]⟩
  · exact h
  · obtain ⟨c, γ, rfl, he⟩ := h; exact ⟨1, c, γ, by simp, by simp [he]⟩

/-- The `P` view. -/
theorem ActOK.Pv {e : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {v : LvlK K n}
    (h : ActOK φ κ'' S e φ₀ v) (hP : (sfShape e).1 = .P) :
    ∃ v₀, v = LvlK.mapRH φ n v₀ ∧ e.eval κ'' S (X z₀) = φ₀ v₀ := by
  unfold ActOK at h; rw [hP] at h; exact h

/-- The `C` view. -/
theorem ActOK.Cv {e : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {v : LvlK K n}
    (h : ActOK φ κ'' S e φ₀ v) (hC : (sfShape e).1 = .C) :
    ∃ c γ, v = LvlK.cst n c ∧ e.eval κ'' S (X z₀) = cc z₀ γ := by
  unfold ActOK at h; rw [hC] at h; exact h

theorem actOK_of {e : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {v : LvlK K n}
    (h : match (sfShape e).1 with
      | .P => ∃ v₀, v = LvlK.mapRH φ n v₀ ∧ e.eval κ'' S (X z₀) = φ₀ v₀
      | .S => ∃ v₀ c γ, v = LvlK.mapRH φ n v₀ + LvlK.cst n c ∧ e.eval κ'' S (X z₀) = φ₀ v₀ + cc z₀ γ
      | .F => ∃ v₀ c γ, v = LvlK.cst n c * LvlK.mapRH φ n v₀ ∧ e.eval κ'' S (X z₀) = cc z₀ γ * φ₀ v₀
      | .C => ∃ c γ, v = LvlK.cst n c ∧ e.eval κ'' S (X z₀) = cc z₀ γ
      | .T => True) : ActOK φ κ'' S e φ₀ v := h

/-- **Lifting along a new level**: the relation for `v` at `φ₀` gives it for `up v` at any extension. -/
theorem ActOK.up {e : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {ψ : LvlK K₀ (n + 1) →+* M z₀}
    (hψ : ∀ a, ψ (LvlK.up a) = φ₀ a) {v : LvlK K n} (h : ActOK φ κ'' S e φ₀ v) :
    ActOK φ κ'' S e ψ (LvlK.up v) := by
  unfold ActOK at h ⊢
  revert h
  cases (sfShape e).1
  · rintro ⟨v₀, rfl, he⟩; exact ⟨LvlK.up v₀, (mapRH_up φ n v₀).symm, by rw [he, hψ]⟩
  · rintro ⟨v₀, c, γ, rfl, he⟩
    exact ⟨LvlK.up v₀, c, γ, by rw [map_add, mapRH_up, LvlK.up_cst], by rw [he, hψ]⟩
  · rintro ⟨v₀, c, γ, rfl, he⟩
    exact ⟨LvlK.up v₀, c, γ, by rw [map_mul, mapRH_up, LvlK.up_cst], by rw [he, hψ]⟩
  · rintro ⟨c, γ, rfl, he⟩; exact ⟨c, γ, LvlK.up_cst n c, he⟩
  · intro; trivial

/-- An `x`-free defined subterm's value is a constant. -/
theorem eval_xfree_const (hκ : ∀ c, (κ'' c)′ = 0) :
    ∀ (e : ExprK K₀), xFreeE e = true → e.Defined κ'' S (X z₀) → (e.eval κ'' S (X z₀))′ = 0
  | .x, h, _ => by simp [xFreeE] at h
  | .cst c, _, _ => hκ c
  | .add a b, h, hd => by
    simp only [xFreeE, Bool.and_eq_true] at h
    simp only [ExprK.eval, Derivation.map_add, eval_xfree_const hκ a h.1 hd.1,
      eval_xfree_const hκ b h.2 hd.2, add_zero]
  | .mul a b, h, hd => by
    simp only [xFreeE, Bool.and_eq_true] at h
    simp only [ExprK.eval, Derivation.leibniz, eval_xfree_const hκ a h.1 hd.1,
      eval_xfree_const hκ b h.2 hd.2, smul_zero, add_zero]
  | .neg a, h, hd => by
    simp only [ExprK.eval, Derivation.map_neg, eval_xfree_const hκ a h hd, neg_zero]
  | .inv a, h, hd => by
    simp only [ExprK.eval]
    rw [Derivation.leibniz_inv, eval_xfree_const hκ a h hd.1]; simp
  | .zpow a k, h, hd => by
    simp only [ExprK.eval]
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [zpow_natCast, Derivation.leibniz_pow, eval_xfree_const hκ a h hd.1]; simp
    · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk.le
      rw [hm, zpow_neg, zpow_natCast, Derivation.leibniz_inv, Derivation.leibniz_pow,
        eval_xfree_const hκ a h hd.1]; simp
  | .exp a, h, hd => by
    simp only [ExprK.eval]
    rw [S.deriv_E _ hd.2, eval_xfree_const hκ a h hd.1, zero_mul]
  | .log a, h, hd => by
    simp only [ExprK.eval]
    rw [S.deriv_Lg hd.2, eval_xfree_const hκ a h hd.1, zero_div]

/-- The `C` class from `TB-S8a`'s relation and the constancy of `x`-free values. -/
theorem actOK_xfreeE (hκ : ∀ c, (κ'' c)′ = 0) {e : ExprK K₀} (hx : xFreeE e = true)
    (hE : hasELE e = true) (hd : e.Defined κ'' S (X z₀)) {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀}
    {v : LvlK K n} (hv : ∃ c, v = LvlK.cst n c) : ActOK φ κ'' S e φ₀ v := by
  obtain ⟨c, rfl⟩ := hv
  obtain ⟨γ, hγ⟩ := constants (𝕜 := ℂ) z₀ _ (eval_xfree_const hκ e hx hd)
  apply actOK_of
  rw [sfShape_xfree hx]
  simp only [hE, ↓reduceIte]
  exact ⟨c, γ, rfl, hγ.symm⟩

theorem shape_P_of_xfree {e : ExprK K₀} (hx : xFreeE e = true) (hE : hasELE e = false) :
    (sfShape e).1 = .P := by
  rw [sfShape_xfree hx]; simp [hE]

/-- A sum. -/
theorem act_add (hκ : ∀ c, (κ'' c)′ = 0) {b c : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀}
    {v₁ v₂ : LvlK K n} (h₁ : ActOK φ κ'' S b φ₀ v₁) (h₂ : ActOK φ κ'' S c φ₀ v₂)
    (hd : (ExprK.add b c).Defined κ'' S (X z₀))
    (hC : xFreeE (ExprK.add b c) = true → hasELE (ExprK.add b c) = true → ∃ d, v₁ + v₂ = LvlK.cst n d) :
    ActOK φ κ'' S (.add b c) φ₀ (v₁ + v₂) := by
  by_cases hx : xFreeE (ExprK.add b c) = true
  · by_cases hE : hasELE (ExprK.add b c) = true
    · exact actOK_xfreeE hκ hx hE hd (hC hx hE)
    · simp only [Bool.not_eq_true] at hE
      have hb : xFreeE b = true := by simp [xFreeE] at hx; exact hx.1
      have hc : xFreeE c = true := by simp [xFreeE] at hx; exact hx.2
      have hEb : hasELE b = false := by simp [hasELE] at hE; exact hE.1
      have hEc : hasELE c = false := by simp [hasELE] at hE; exact hE.2
      obtain ⟨a₁, rfl, e₁⟩ := h₁.Pv (shape_P_of_xfree hb hEb)
      obtain ⟨a₂, rfl, e₂⟩ := h₂.Pv (shape_P_of_xfree hc hEc)
      apply actOK_of
      rw [shape_P_of_xfree hx hE]
      exact ⟨a₁ + a₂, by rw [map_add], by simp only [ExprK.eval, e₁, e₂, map_add]⟩
  · simp only [Bool.not_eq_true] at hx
    apply actOK_of
    simp only [sfShape, hx, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hP hS
    · obtain ⟨a₁, rfl, e₁⟩ := h₁.Pv hP.1
      obtain ⟨a₂, rfl, e₂⟩ := h₂.Pv hP.2
      exact ⟨a₁ + a₂, by rw [map_add], by simp only [ExprK.eval, e₁, e₂, map_add]⟩
    · obtain ⟨a₁, c₁, γ₁, rfl, e₁⟩ := h₁.Sv hS.1
      obtain ⟨a₂, c₂, γ₂, rfl, e₂⟩ := h₂.Sv hS.2
      exact ⟨a₁ + a₂, c₁ + c₂, γ₁ + γ₂, by rw [map_add, map_add]; ring,
        by simp only [ExprK.eval, e₁, e₂, map_add]; ring⟩
    · trivial

/-- A product. -/
theorem act_mul (hκ : ∀ c, (κ'' c)′ = 0) {b c : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀}
    {v₁ v₂ : LvlK K n} (h₁ : ActOK φ κ'' S b φ₀ v₁) (h₂ : ActOK φ κ'' S c φ₀ v₂)
    (hd : (ExprK.mul b c).Defined κ'' S (X z₀))
    (hC : xFreeE (ExprK.mul b c) = true → hasELE (ExprK.mul b c) = true → ∃ d, v₁ * v₂ = LvlK.cst n d)
    (h₁c : xFreeE b = true → hasELE b = false → ∃ d, v₁ = LvlK.cst n (φ d))
    (h₂c : xFreeE c = true → hasELE c = false → ∃ d, v₂ = LvlK.cst n (φ d))
    (hφc : ∀ d, φ₀ (LvlK.cst n d) = κ'' d) :
    ActOK φ κ'' S (.mul b c) φ₀ (v₁ * v₂) := by
  by_cases hx : xFreeE (ExprK.mul b c) = true
  · by_cases hE : hasELE (ExprK.mul b c) = true
    · exact actOK_xfreeE hκ hx hE hd (hC hx hE)
    · simp only [Bool.not_eq_true] at hE
      have hb : xFreeE b = true := by simp [xFreeE] at hx; exact hx.1
      have hc : xFreeE c = true := by simp [xFreeE] at hx; exact hx.2
      have hEb : hasELE b = false := by simp [hasELE] at hE; exact hE.1
      have hEc : hasELE c = false := by simp [hasELE] at hE; exact hE.2
      obtain ⟨a₁, rfl, e₁⟩ := h₁.Pv (shape_P_of_xfree hb hEb)
      obtain ⟨a₂, rfl, e₂⟩ := h₂.Pv (shape_P_of_xfree hc hEc)
      apply actOK_of
      rw [shape_P_of_xfree hx hE]
      exact ⟨a₁ * a₂, by rw [map_mul], by simp only [ExprK.eval, e₁, e₂, map_mul]⟩
  · simp only [Bool.not_eq_true] at hx
    apply actOK_of
    simp only [sfShape, hx, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hP hF hS
    · obtain ⟨a₁, rfl, e₁⟩ := h₁.Pv hP.1
      obtain ⟨a₂, rfl, e₂⟩ := h₂.Pv hP.2
      exact ⟨a₁ * a₂, by rw [map_mul], by simp only [ExprK.eval, e₁, e₂, map_mul]⟩
    · obtain ⟨a₁, c₁, γ₁, rfl, e₁⟩ := h₁.Fv hF.1
      obtain ⟨a₂, c₂, γ₂, rfl, e₂⟩ := h₂.Fv hF.2
      exact ⟨a₁ * a₂, c₁ * c₂, γ₁ * γ₂, by rw [map_mul, map_mul]; ring,
        by simp only [ExprK.eval, e₁, e₂, map_mul]; ring⟩
    · rcases hS with ⟨hS1, hP2, hxc⟩ | ⟨hS2, hP1, hxb⟩
      · obtain ⟨a₁, c₁, γ₁, rfl, e₁⟩ := h₁.Sv (Or.inr (Or.inl hS1))
        obtain ⟨a₂, rfl, e₂⟩ := h₂.Pv hP2
        have hE : hasELE c = false := by
          by_contra hE
          simp only [Bool.not_eq_false] at hE
          rw [sfShape_xfree hxc] at hP2
          simp [hE] at hP2
        obtain ⟨d, hd'⟩ := h₂c hxc hE
        have ha₂ : a₂ = LvlK.cst n d := (LvlK.mapRH φ n).injective (by rw [hd', mapRH_cst])
        subst ha₂
        obtain ⟨δ, hδ⟩ := constants (𝕜 := ℂ) z₀ _ (hκ d)
        refine ⟨a₁ * LvlK.cst n d, c₁ * φ d, γ₁ * δ, by rw [map_mul, mapRH_cst, map_mul]; ring, ?_⟩
        simp only [ExprK.eval, e₁, e₂, map_mul, hφc, ← hδ, cc]
        ring
      · obtain ⟨a₂, c₂, γ₂, rfl, e₂⟩ := h₂.Sv (Or.inr (Or.inl hS2))
        obtain ⟨a₁, rfl, e₁⟩ := h₁.Pv hP1
        have hE : hasELE b = false := by
          by_contra hE
          simp only [Bool.not_eq_false] at hE
          rw [sfShape_xfree hxb] at hP1
          simp [hE] at hP1
        obtain ⟨d, hd'⟩ := h₁c hxb hE
        have ha₁ : a₁ = LvlK.cst n d := (LvlK.mapRH φ n).injective (by rw [hd', mapRH_cst])
        subst ha₁
        obtain ⟨δ, hδ⟩ := constants (𝕜 := ℂ) z₀ _ (hκ d)
        refine ⟨LvlK.cst n d * a₂, φ d * c₂, δ * γ₂, by rw [map_mul, mapRH_cst, map_mul]; ring, ?_⟩
        simp only [ExprK.eval, e₁, e₂, map_mul, hφc, ← hδ, cc]
        ring
    · trivial

/-- A negation. -/
theorem act_neg (hκ : ∀ c, (κ'' c)′ = 0) {b : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀}
    {v : LvlK K n} (h : ActOK φ κ'' S b φ₀ v) (hd : (ExprK.neg b).Defined κ'' S (X z₀))
    (hC : xFreeE (ExprK.neg b) = true → hasELE (ExprK.neg b) = true → ∃ d, -v = LvlK.cst n d) :
    ActOK φ κ'' S (.neg b) φ₀ (-v) := by
  by_cases hx : xFreeE (ExprK.neg b) = true
  · by_cases hE : hasELE (ExprK.neg b) = true
    · exact actOK_xfreeE hκ hx hE hd (hC hx hE)
    · simp only [Bool.not_eq_true] at hE
      obtain ⟨a, rfl, e₁⟩ := h.Pv (shape_P_of_xfree (e := b) hx hE)
      apply actOK_of
      rw [shape_P_of_xfree hx hE]
      exact ⟨-a, by rw [map_neg], by simp only [ExprK.eval, e₁, map_neg]⟩
  · simp only [Bool.not_eq_true] at hx
    have hb : xFreeE b = false := hx
    apply actOK_of
    simp only [sfShape, hx, Bool.false_eq_true, ↓reduceIte]
    unfold ActOK at h
    revert h
    cases (sfShape b).1
    · rintro ⟨a, rfl, e₁⟩; exact ⟨-a, by rw [map_neg], by simp only [ExprK.eval, e₁, map_neg]⟩
    · rintro ⟨a, c, γ, rfl, e₁⟩
      exact ⟨-a, -c, -γ, by rw [map_neg, map_neg]; ring, by simp only [ExprK.eval, e₁, map_neg, cc]; ring⟩
    · rintro ⟨a, c, γ, rfl, e₁⟩
      exact ⟨a, -c, -γ, by rw [map_neg]; ring, by simp only [ExprK.eval, e₁, map_neg, cc]; ring⟩
    · rintro ⟨c, γ, rfl, e₁⟩; exact ⟨-c, -γ, by rw [map_neg], by simp only [ExprK.eval, e₁, map_neg, cc]⟩
    · intro; trivial

/-- An inverse. -/
theorem act_inv (hκ : ∀ c, (κ'' c)′ = 0) {b : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀}
    {v : LvlK K n} (h : ActOK φ κ'' S b φ₀ v) (hd : (ExprK.inv b).Defined κ'' S (X z₀))
    (hC : xFreeE (ExprK.inv b) = true → hasELE (ExprK.inv b) = true → ∃ d, v⁻¹ = LvlK.cst n d) :
    ActOK φ κ'' S (.inv b) φ₀ v⁻¹ := by
  by_cases hx : xFreeE (ExprK.inv b) = true
  · by_cases hE : hasELE (ExprK.inv b) = true
    · exact actOK_xfreeE hκ hx hE hd (hC hx hE)
    · simp only [Bool.not_eq_true] at hE
      obtain ⟨a, rfl, e₁⟩ := h.Pv (shape_P_of_xfree (e := b) hx hE)
      apply actOK_of
      rw [shape_P_of_xfree hx hE]
      exact ⟨a⁻¹, by rw [map_inv₀], by simp only [ExprK.eval, e₁, map_inv₀]⟩
  · simp only [Bool.not_eq_true] at hx
    apply actOK_of
    simp only [sfShape, hx, Bool.false_eq_true, ↓reduceIte]
    unfold ActOK at h
    revert h
    cases (sfShape b).1
    · rintro ⟨a, rfl, e₁⟩; exact ⟨a⁻¹, by rw [map_inv₀], by simp only [ExprK.eval, e₁, map_inv₀]⟩
    · intro; trivial
    · rintro ⟨a, c, γ, rfl, e₁⟩
      exact ⟨a⁻¹, c⁻¹, γ⁻¹, by rw [map_inv₀, mul_inv, map_inv₀],
        by simp only [ExprK.eval, e₁, map_inv₀, mul_inv, cc]⟩
    · rintro ⟨c, γ, rfl, e₁⟩
      exact ⟨c⁻¹, γ⁻¹, by rw [map_inv₀], by simp only [ExprK.eval, e₁, map_inv₀, cc]⟩
    · intro; trivial

/-- An integer power. -/
theorem act_zpow (hκ : ∀ c, (κ'' c)′ = 0) {b : ExprK K₀} (z : ℤ) {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀}
    {v : LvlK K n} (h : ActOK φ κ'' S b φ₀ v) (hd : (ExprK.zpow b z).Defined κ'' S (X z₀))
    (hC : xFreeE (ExprK.zpow b z) = true → hasELE (ExprK.zpow b z) = true → ∃ d, v ^ z = LvlK.cst n d) :
    ActOK φ κ'' S (.zpow b z) φ₀ (v ^ z) := by
  by_cases hx : xFreeE (ExprK.zpow b z) = true
  · by_cases hE : hasELE (ExprK.zpow b z) = true
    · exact actOK_xfreeE hκ hx hE hd (hC hx hE)
    · simp only [Bool.not_eq_true] at hE
      obtain ⟨a, rfl, e₁⟩ := h.Pv (shape_P_of_xfree (e := b) hx hE)
      apply actOK_of
      rw [shape_P_of_xfree hx hE]
      exact ⟨a ^ z, by rw [map_zpow₀], by simp only [ExprK.eval, e₁, map_zpow₀]⟩
  · simp only [Bool.not_eq_true] at hx
    apply actOK_of
    simp only [sfShape, hx, Bool.false_eq_true, ↓reduceIte]
    unfold ActOK at h
    revert h
    cases (sfShape b).1
    · rintro ⟨a, rfl, e₁⟩; exact ⟨a ^ z, by rw [map_zpow₀], by simp only [ExprK.eval, e₁, map_zpow₀]⟩
    · intro; trivial
    · rintro ⟨a, c, γ, rfl, e₁⟩
      exact ⟨a ^ z, c ^ z, γ ^ z, by rw [map_zpow₀, mul_zpow, map_zpow₀],
        by simp only [ExprK.eval, e₁, map_zpow₀, mul_zpow, cc]⟩
    · rintro ⟨c, γ, rfl, e₁⟩
      exact ⟨c ^ z, γ ^ z, by rw [map_zpow₀], by simp only [ExprK.eval, e₁, map_zpow₀, cc]⟩
    · intro; trivial

end Act

section ExpAt

variable {F : Type} [Field F] [DecidableEq F] [CharZero F]

/-- The levels of a tower whose step is an exp. -/
def IsExpAt : {n : ℕ} → TowerK F n → ℕ → Prop
  | _, .base, _ => False
  | _, .snoc T (.log _ _), j => IsExpAt T j
  | _, .snoc (n := m) T (.exp _), j => j = m ∨ IsExpAt T j

theorem isExpAt_lt : ∀ {n : ℕ} {T : TowerK F n} {j : ℕ}, IsExpAt T j → j < n
  | _, .base, _, h => h.elim
  | _, .snoc T (.log _ _), _, h => Nat.lt_succ_of_lt (isExpAt_lt (T := T) h)
  | _, .snoc T (.exp _), _, h => by
    rcases h with rfl | h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (isExpAt_lt h)

theorem isExpAt_snoc {n : ℕ} {T : TowerK F n} (st : StepK F n) {j : ℕ} (h : IsExpAt T j) :
    IsExpAt (T.snoc st) j := by
  cases st <;> simp only [IsExpAt] <;> first | exact h | exact Or.inr h

theorem isExpAt_of_snoc {n : ℕ} {T : TowerK F n} {st : StepK F n} {j : ℕ} (hj : j < n)
    (h : IsExpAt (T.snoc st) j) : IsExpAt T j := by
  cases st with
  | log u hu => exact h
  | exp b => rcases h with rfl | h; exacts [absurd hj (Nat.lt_irrefl _), h]

theorem not_isExpAt_log {n : ℕ} (T : TowerK F n) (u : LvlK F n) (hu : u ≠ 0) :
    ¬ IsExpAt (T.snoc (.log u hu)) n := fun h => Nat.lt_irrefl _ (isExpAt_lt (T := T) h)

end ExpAt

section State

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

/-- The field generated over `ℂ` by a realization's image. -/
noncomputable def Ev {n : ℕ} (φ₀ : LvlK K₀ n →+* M z₀) : IntermediateField ℂ (M z₀) :=
  IntermediateField.adjoin ℂ (Set.range φ₀)

/-- The field generated over `ℂ` by `X` and the visited positions' values (`ChainTrans`'s `F_p`). -/
noncomputable def Fv (κ'' : K₀ →+* M z₀) (S : ExpLog (M z₀)) (e₀ : ExprK K₀) (s : StC K) :
    IntermediateField ℂ (M z₀) :=
  IntermediateField.adjoin ℂ
    (insert (X z₀) {y | ∃ pv ∈ s.val, y = (e₀.subterms.getD pv.1 .x).eval κ'' S (X z₀)})

theorem mem_Ev {n : ℕ} (φ₀ : LvlK K₀ n →+* M z₀) (a : LvlK K₀ n) : φ₀ a ∈ Ev φ₀ :=
  IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩

theorem cc_mem_Ev {n : ℕ} (φ₀ : LvlK K₀ n →+* M z₀) (γ : ℂ) : cc z₀ γ ∈ Ev φ₀ :=
  IntermediateField.algebraMap_mem _ γ

theorem Ev_mono {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {ψ : LvlK K₀ (n + 1) →+* M z₀}
    (hψ : ∀ a, ψ (LvlK.up a) = φ₀ a) : Ev φ₀ ≤ Ev ψ :=
  IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ => ha ▸ hψ a ▸ mem_Ev ψ _

theorem mem_Fv {s : StC K} {pv : ℕ × LvlK K s.n} (h : pv ∈ s.val) :
    (e₀.subterms.getD pv.1 .x).eval κ'' S (X z₀) ∈ Fv κ'' S e₀ s :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨pv, h, rfl⟩)

theorem X_mem_Fv (s : StC K) : X z₀ ∈ Fv κ'' S e₀ s :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

/-- `Fv` grows when the visited positions do. -/
theorem Fv_mono {s s' : StC K} (h : ∀ pv ∈ s.val, ∃ pv' ∈ s'.val, pv'.1 = pv.1) :
    Fv κ'' S e₀ s ≤ Fv κ'' S e₀ s' := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro y (rfl | ⟨pv, hpv, rfl⟩)
  · exact X_mem_Fv s'
  · obtain ⟨pv', hpv', he⟩ := h pv hpv
    rw [← he]; exact mem_Fv hpv'

/-- **The realization invariant (L3)** at a checker state: a descended tower `T₀` with a differential
embedding of its level into `M z₀` (`x ↦ X`, `K₀` by `κ''`), every visited value related to its
subterm's actual value by its SF class, every actual value in the realization's field, and every
generator's radical realized in `F_p`. -/
structure RI (φ : K₀ →+* K) (κ'' : K₀ →+* M z₀) (S : ExpLog (M z₀)) (e₀ : ExprK K₀) (s : StC K) where
  T₀ : TowerK K₀ s.n
  φ₀ : LvlK K₀ s.n →+* M z₀
  lift : TLift φ T₀ s.T
  hD : ∀ a, φ₀ (T₀.D a) = (φ₀ a)′
  hx : φ₀ (LvlK.x s.n) = X z₀
  hc : ∀ c, φ₀ (LvlK.cst s.n c) = κ'' c
  hval : ∀ pv ∈ s.val, ActOK φ κ'' S (e₀.subterms.getD pv.1 .x) φ₀ pv.2
  hE : ∀ pv ∈ s.val, (e₀.subterms.getD pv.1 .x).eval κ'' S (X z₀) ∈ Ev φ₀
  hrad : ∀ j, φ₀ (T₀.rad j) ∈ Fv κ'' S e₀ s
  /-- (2b-ii-a, argument (i)) an exp generator's radical is realized in `S.P`. -/
  hexp : ∀ j : Fin s.n, IsExpAt T₀ j → φ₀ (T₀.rad j) ∈ S.P

/-- Setting a position keeps the invariant, given the new value's relation and field membership. -/
def RI.set {s : StC K} (I : RI φ κ'' S e₀ s) (p : ℕ) (v : LvlK K s.n)
    (hv : ActOK φ κ'' S (e₀.subterms.getD p .x) I.φ₀ v)
    (hE : (e₀.subterms.getD p .x).eval κ'' S (X z₀) ∈ Ev I.φ₀) : RI φ κ'' S e₀ (s.set p v) where
  T₀ := I.T₀
  φ₀ := I.φ₀
  lift := I.lift
  hD := I.hD
  hx := I.hx
  hc := I.hc
  hval := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · exact I.hval pv hpv
    · cases hpv with
      | head => exact hv
      | tail _ h => cases h
  hE := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · exact I.hE pv hpv
    · cases hpv with
      | head => exact hE
      | tail _ h => cases h
  hrad := fun j => (Fv_mono (s := s) (s' := s.set p v)
    (fun pv hpv => ⟨pv, List.mem_append_left _ hpv, rfl⟩)) (I.hrad j)
  hexp := I.hexp

/-- `Fv` grows along a push. -/
theorem Fv_push (s : StC K) (st : StepK K s.n) (p : ℕ) (h : K) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) :
    Fv κ'' S e₀ s ≤ Fv κ'' S e₀ (s.push st p h f) :=
  Fv_mono fun pv hpv => ⟨(pv.1, LvlK.up pv.2), List.mem_append_left _ (List.mem_map_of_mem hpv), rfl⟩

theorem Fv_pushW (s : StC K) (st : StepK K s.n) (h : K) :
    Fv κ'' S e₀ s ≤ Fv κ'' S e₀ (s.pushW st h) :=
  Fv_mono fun pv hpv => ⟨(pv.1, LvlK.up pv.2), List.mem_map_of_mem hpv, rfl⟩

theorem Fv_pushW_eq (s : StC K) (st : StepK K s.n) (h : K) :
    Fv κ'' S e₀ (s.pushW st h) ≤ Fv κ'' S e₀ s :=
  Fv_mono fun pv hpv => by
    obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact ⟨pv', hpv', rfl⟩

/-- **A pushed step's realization** (`extend_stepK`): new level, new data, the old values lifted. -/
theorem RI.push_gen {s : StC K} (I : RI φ κ'' S e₀ s) {st₀ : StepK K₀ s.n} {st : StepK K s.n}
    (hlift : TLift φ (I.T₀.snoc st₀) (s.T.snoc st)) (hreg : IsRegularTowerK (s.T.snoc st))
    {y : M z₀} (hy : StepLawK I.T₀ I.φ₀ st₀ y) {s' : StC K}
    (hs' : ∀ ψ : LvlK K₀ (s.n + 1) →+* M z₀, (∀ a, ψ ((I.T₀.snoc st₀).D a) = (ψ a)′) →
      (∀ a, ψ (LvlK.up a) = I.φ₀ a) → ψ (LvlK.t s.n) = y → Nonempty (RI φ κ'' S e₀ s')) :
    Nonempty (RI φ κ'' S e₀ s') := by
  obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK I.T₀ st₀ (hlift.regular hreg) I.φ₀ I.hD y hy
  exact hs' ψ hD hup ht

/-- **The push of a step with a new position's value.** -/
def RI.ofPush {s : StC K} (I : RI φ κ'' S e₀ s) {st₀ : StepK K₀ s.n} {st : StepK K s.n} {p : ℕ}
    {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hlift : TLift φ (I.T₀.snoc st₀) (s.T.snoc st))
    (ψ : LvlK K₀ (s.n + 1) →+* M z₀) (hD : ∀ a, ψ ((I.T₀.snoc st₀).D a) = (ψ a)′)
    (hup : ∀ a, ψ (LvlK.up a) = I.φ₀ a)
    (hnew : ActOK φ κ'' S (e₀.subterms.getD p .x) ψ (f (LvlK.t s.n)))
    (hnewE : (e₀.subterms.getD p .x).eval κ'' S (X z₀) ∈ Ev ψ)
    (hlast : ψ ((I.T₀.snoc st₀).rad (Fin.last s.n)) ∈ Fv κ'' S e₀ (s.push st p hh f))
    (hcs : ∀ j : Fin s.n, (I.T₀.snoc st₀).rad j.castSucc = LvlK.up (I.T₀.rad j))
    (hlastE : IsExpAt (I.T₀.snoc st₀) s.n → ψ ((I.T₀.snoc st₀).rad (Fin.last s.n)) ∈ S.P) :
    RI φ κ'' S e₀ (s.push st p hh f) where
  T₀ := I.T₀.snoc st₀
  φ₀ := ψ
  lift := hlift
  hD := hD
  hx := by show ψ (LvlK.up (LvlK.x s.n)) = _; rw [hup, I.hx]
  hc := fun c => by show ψ (LvlK.cst (s.n + 1) c) = _; rw [← LvlK.up_cst, hup, I.hc]
  hval := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
      exact (I.hval pv' hpv').up hup
    · cases hpv with
      | head => exact hnew
      | tail _ h => cases h
  hE := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
      exact Ev_mono hup (I.hE pv' hpv')
    · cases hpv with
      | head => exact hnewE
      | tail _ h => cases h
  hrad := fun j => by
    refine Fin.lastCases hlast (fun i => ?_) j
    erw [hcs i, hup]
    exact Fv_push s st p hh f (I.hrad i)
  hexp := fun j => by
    refine Fin.lastCases (fun h => hlastE h) (fun i h => ?_) j
    erw [hcs i, hup]
    exact I.hexp i (isExpAt_of_snoc i.2 h)

/-- **The push of a witness step** (no position gets a value). -/
def RI.ofPushW {s : StC K} (I : RI φ κ'' S e₀ s) {st₀ : StepK K₀ s.n} {st : StepK K s.n} {hh : K}
    (hlift : TLift φ (I.T₀.snoc st₀) (s.T.snoc st))
    (ψ : LvlK K₀ (s.n + 1) →+* M z₀) (hD : ∀ a, ψ ((I.T₀.snoc st₀).D a) = (ψ a)′)
    (hup : ∀ a, ψ (LvlK.up a) = I.φ₀ a)
    (hlast : ψ ((I.T₀.snoc st₀).rad (Fin.last s.n)) ∈ Fv κ'' S e₀ s)
    (hcs : ∀ j : Fin s.n, (I.T₀.snoc st₀).rad j.castSucc = LvlK.up (I.T₀.rad j))
    (hlastE : IsExpAt (I.T₀.snoc st₀) s.n → ψ ((I.T₀.snoc st₀).rad (Fin.last s.n)) ∈ S.P) :
    RI φ κ'' S e₀ (s.pushW st hh) where
  T₀ := I.T₀.snoc st₀
  φ₀ := ψ
  lift := hlift
  hD := hD
  hx := by show ψ (LvlK.up (LvlK.x s.n)) = _; rw [hup, I.hx]
  hc := fun c => by show ψ (LvlK.cst (s.n + 1) c) = _; rw [← LvlK.up_cst, hup, I.hc]
  hval := fun pv hpv => by
    obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact (I.hval pv' hpv').up hup
  hE := fun pv hpv => by
    obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact Ev_mono hup (I.hE pv' hpv')
  hrad := fun j => by
    refine Fin.lastCases (Fv_pushW s st hh hlast) (fun i => ?_) j
    erw [hcs i, hup]
    exact Fv_pushW s st hh (I.hrad i)
  hexp := fun j => by
    refine Fin.lastCases (fun h => hlastE h) (fun i h => ?_) j
    erw [hcs i, hup]
    exact I.hexp i (isExpAt_of_snoc i.2 h)

end State

section Visit

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

theorem getD_child (hι : Function.Injective φ) {p : ℕ} {node₀ b₀ : ExprK K₀}
    (hn₀ : e₀.subterms[p]? = some node₀) (hc : b₀ ∈ node₀.children) :
    e₀.subterms.getD (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) .x = b₀ := by
  rw [subterms_mapC hι, posOf_map hι, getD_of_getElem?K (getElem?_posOf
    (ExprK.child_mem_subterms (List.mem_of_getElem? hn₀) hc))]

/-- A visited child's relation and memberships. -/
theorem RI.child (hι : Function.Injective φ) {s : StC K} (I : RI φ κ'' S e₀ s) {p : ℕ}
    {node₀ b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some node₀) (hc : b₀ ∈ node₀.children)
    {vb : LvlK K s.n} (hb : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some vb) :
    ActOK φ κ'' S b₀ I.φ₀ vb ∧ b₀.eval κ'' S (X z₀) ∈ Ev I.φ₀ ∧ b₀.eval κ'' S (X z₀) ∈ Fv κ'' S e₀ s := by
  have hmem := StC.mem_val_of_get hb
  have e := getD_child (φ := φ) hι hn₀ hc
  refine ⟨?_, ?_, ?_⟩
  · have := I.hval _ hmem; simp only at this; rwa [e] at this
  · have := I.hE _ hmem; simp only at this; rwa [e] at this
  · have := mem_Fv (κ'' := κ'') (S := S) (e₀ := e₀) hmem; simp only at this; rwa [e] at this

theorem mapRH_x (n : ℕ) : LvlK.mapRH φ n (LvlK.x n) = LvlK.x n := by
  obtain ⟨ψ, hψ, hx, -⟩ := LvlK.mapF_hom φ n
  rw [LvlK.mapRH_coe, ← hψ, hx]

/-- The node's constant value at an `x`-free position with an exp or log (TB-S8a's relation). -/
theorem node_const {s : StC K} (hS : SInv φ (e₀.mapC φ).subterms s) {p : ℕ} {node₀ : ExprK K₀}
    (hι : Function.Injective φ) (hn₀ : e₀.subterms[p]? = some node₀) {v : LvlK K s.n}
    (hmem : (p, v) ∈ s.val) : xFreeE node₀ = true → hasELE node₀ = true → ∃ d, v = LvlK.cst s.n d := by
  intro hx _
  have h := hS.2 _ hmem
  simp only at h
  rw [subterms_mapC hι, List.getD_eq_getElem?_getD, List.getElem?_map, hn₀, Option.map_some, Option.getD_some] at h
  exact h.const (by rw [xFreeE_mapC]; exact hx)

/-- A child's `K₀`-constant value at an `x`-free position without exp or log. -/
theorem child_const0 {s : StC K} (hS : SInv φ (e₀.mapC φ).subterms s) (hι : Function.Injective φ)
    {p : ℕ} {node₀ b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some node₀) (hc : b₀ ∈ node₀.children)
    {vb : LvlK K s.n} (hb : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some vb) :
    xFreeE b₀ = true → hasELE b₀ = false → ∃ d, vb = LvlK.cst s.n (φ d) := by
  intro hx hE
  have hn : (e₀.mapC φ).subterms[p]? = some (node₀.mapC φ) := by
    rw [subterms_mapC hι, List.getElem?_map, hn₀]; rfl
  have h := hS.child rfl hn (by rw [children_mapC]; exact List.mem_map_of_mem hc) hb
  exact h.const0 (by rw [xFreeE_mapC]; exact hx) (by rw [hasELE_mapC]; exact hE)

theorem set_mem (s : StC K) (p : ℕ) (v : LvlK K s.n) : (p, v) ∈ (s.set p v).val :=
  List.mem_append_right _ (List.mem_singleton_self _)

/-- **The plain visits keep the realization invariant** (`x`, constants, `+`, `·`, `−`, `⁻¹`, powers). -/
theorem RI.visit_plain (hι : Function.Injective φ) (hκ : ∀ c, (κ'' c)′ = 0)
    (hdef : e₀.Defined κ'' S (X z₀))
    {σ : List K} {L : List (LedgerE K)} {s s' : StC K} {p : ℕ} (I : RI φ κ'' S e₀ s)
    (hS : SInv φ (e₀.mapC φ).subterms s) (hS' : SInv φ (e₀.mapC φ).subterms s')
    (hV : VisitedC σ L (e₀.mapC φ).subterms s p .plain s') : Nonempty (RI φ κ'' S e₀ s') := by
  have hdn : ∀ {node₀ : ExprK K₀}, e₀.subterms[p]? = some node₀ → node₀.Defined κ'' S (X z₀) :=
    fun hn₀ => defined_of_mem hdef (List.mem_of_getElem? hn₀)
  cases hV with
  | x hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    refine ⟨I.set p _ ?_ ?_⟩ <;> rw [getD_of_getElem?K hn₀]
    · exact ⟨LvlK.x s.n, (mapRH_x s.n).symm, I.hx.symm⟩
    · show X z₀ ∈ _; rw [← I.hx]; exact mem_Ev _ _
  | cst c hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i c₀
    subst he
    refine ⟨I.set p _ ?_ ?_⟩ <;> rw [getD_of_getElem?K hn₀]
    · exact ⟨LvlK.cst s.n c₀, (mapRH_cst φ s.n c₀).symm, (I.hc c₀).symm⟩
    · show κ'' c₀ ∈ _; rw [← I.hc]; exact mem_Ev _ _
  | add b c vb vc hn hb hc =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ c₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h₁, e₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨h₂, e₂, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hc
    refine ⟨I.set p _ ?_ ?_⟩ <;> rw [getD_of_getElem?K hn₀]
    · exact act_add hκ h₁ h₂ (hdn hn₀) (node_const hS' hι hn₀ (set_mem s p _))
    · exact IntermediateField.add_mem _ e₁ e₂
  | mul b c vb vc hn hb hc =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ c₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h₁, e₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨h₂, e₂, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hc
    refine ⟨I.set p _ ?_ ?_⟩ <;> rw [getD_of_getElem?K hn₀]
    · exact act_mul hκ h₁ h₂ (hdn hn₀) (node_const hS' hι hn₀ (set_mem s p _))
        (child_const0 hS hι hn₀ (by simp [ExprK.children]) hb)
        (child_const0 hS hι hn₀ (by simp [ExprK.children]) hc) I.hc
    · exact IntermediateField.mul_mem _ e₁ e₂
  | neg b vb hn hb =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h₁, e₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    refine ⟨I.set p _ ?_ ?_⟩ <;> rw [getD_of_getElem?K hn₀]
    · exact act_neg hκ h₁ (hdn hn₀) (node_const hS' hι hn₀ (set_mem s p _))
    · exact IntermediateField.neg_mem _ e₁
  | inv b vb hn hb _ =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h₁, e₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    refine ⟨I.set p _ ?_ ?_⟩ <;> rw [getD_of_getElem?K hn₀]
    · exact act_inv hκ h₁ (hdn hn₀) (node_const hS' hι hn₀ (set_mem s p _))
    · exact IntermediateField.inv_mem _ e₁
  | zpow b z vb hn hb _ =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ z₀'
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h₁, e₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    refine ⟨I.set p _ ?_ ?_⟩ <;> rw [getD_of_getElem?K hn₀]
    · exact act_zpow hκ _ h₁ (hdn hn₀) (node_const hS' hι hn₀ (set_mem s p _))
    · exact zpow_mem e₁ _

theorem cc_deriv (γ : ℂ) : (cc z₀ γ)′ = 0 := const_deriv z₀ γ

/-- Equal derivatives differ by a constant. -/
theorem const_diff {a b : M z₀} (h : a′ = b′) : ∃ γ, a = b + cc z₀ γ := by
  obtain ⟨γ, hγ⟩ := constants (𝕜 := ℂ) z₀ (a - b) (by rw [Derivation.map_sub, h, sub_self])
  exact ⟨γ, by rw [cc, hγ]; ring⟩

/-- Proportional logarithmic derivatives give a constant ratio. -/
theorem const_ratio {a b : M z₀} (hb : b ≠ 0) (h : a′ * b = a * b′) : ∃ γ, a = cc z₀ γ * b := by
  obtain ⟨γ, hγ⟩ := constants (𝕜 := ℂ) z₀ (a / b) (by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; rw [mul_comm b, h, sub_self, mul_zero])
  exact ⟨γ, by rw [cc, hγ, div_mul_cancel₀ _ hb]⟩

/-- A difference of lifts that is a constant has derivative `0` downstairs. -/
theorem D_zero_of_lift_cst {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (hT : TLift φ T₀ T)
    {a : LvlK K₀ n} {c : K} (h : LvlK.mapRH φ n a = LvlK.cst n c) : T₀.D a = 0 := by
  apply (LvlK.mapRH φ n).injective
  rw [hT.D, h, Risch.StructureK.D_cst, map_zero]

theorem logDeriv_rad0 {n : ℕ} (T₀ : TowerK K₀ n) (k : Fin n → ℤ) :
    radProdK k T₀.rad ≠ 0 ∧ T₀.D (radProdK k T₀.rad) =
      radProdK k T₀.rad * combQK (fun j => (k j : ℚ)) T₀.w := by
  obtain ⟨h0, h1⟩ := logDeriv_radProdKS T₀ k T₀.rad (fun i => (TowerK.rad_specS T₀ i).1)
  refine ⟨h0, ?_⟩
  rw [← div_mul_cancel₀ (T₀.D (radProdK k T₀.rad)) h0, h1, mul_comm]
  congr 1
  unfold combQK
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hr, hD⟩ := TowerK.rad_specS T₀ i
  rw [hD, mul_div_cancel_right₀ _ hr, Rat.cast_intCast]

/-- **An exp rewrite's relation** (`rwE`, an `F` value up to a constant factor). -/
theorem act_rwE {s : StC K} (I : RI φ κ'' S e₀ s) {b₀ : ExprK K₀} (hx : xFreeE (ExprK.exp b₀) = false)
    (hsh : (sfShape b₀).1 = .P ∨ (sfShape b₀).1 = .S ∨ (sfShape b₀).1 = .C)
    {vb : LvlK K s.n} (h₁ : ActOK φ κ'' S b₀ I.φ₀ vb) (hdA : b₀.eval κ'' S (X z₀) ∈ S.A)
    {k : List ℤ} {q c' : K} (hvb : vb = combZ (vecOf k s.n) s.T.theta + LvlK.cst s.n q) :
    ActOK φ κ'' S (.exp b₀) I.φ₀ (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n c') ∧
      (ExprK.exp b₀).eval κ'' S (X z₀) ∈ Ev I.φ₀ := by
  obtain ⟨v₀, c₁, γ, hv₀, he⟩ := h₁.Sv hsh
  obtain ⟨cθ, hθ⟩ := I.lift.theta
  obtain ⟨κr, -, hκr⟩ := I.lift.rad
  set k' : Fin s.n → ℚ := fun j => (vecOf k s.n j : ℚ)
  have hz := combQK_lift (φ := φ) k' hθ
  -- `D₀ v₀ = Σ kⱼ w₀ⱼ`
  have hD0 : I.T₀.D (v₀ - combQK k' I.T₀.theta) = 0 := by
    refine D_zero_of_lift_cst I.lift (c := (∑ j, (k' j : K) * cθ j) + q - c₁) ?_
    have : combZ (vecOf k s.n) s.T.theta = combQK k' s.T.theta := rfl
    rw [hvb, this, hz] at hv₀
    simp only [map_sub, map_add]
    linear_combination hv₀.symm
  have hDv : I.T₀.D v₀ = combQK k' I.T₀.w := by
    let _ : Differential (LvlK K₀ s.n) := ⟨I.T₀.D⟩
    have h2 : I.T₀.D v₀ - I.T₀.D (combQK k' I.T₀.theta) = 0 := by
      have := hD0; rwa [Derivation.map_sub] at this
    rw [sub_eq_zero.mp h2, D_combQKS]
    exact congrArg _ (funext fun i => TowerK.D_thetaS I.T₀ i)
  obtain ⟨hR0, hRD⟩ := logDeriv_rad0 I.T₀ (vecOf k s.n)
  set R₀ := radProdK (vecOf k s.n) I.T₀.rad
  have hφR : I.φ₀ R₀ ≠ 0 := (map_ne_zero I.φ₀).mpr hR0
  -- the actual value
  set y := S.E (b₀.eval κ'' S (X z₀))
  have hy : y′ = I.φ₀ (I.T₀.D v₀) * y := by
    have h1 : (b₀.eval κ'' S (X z₀))′ = I.φ₀ (I.T₀.D v₀) := by
      rw [he, Derivation.map_add, cc_deriv, add_zero, I.hD]
    show (S.E _)′ = _
    rw [S.deriv_E _ hdA, h1]
  have hR' : (I.φ₀ R₀)′ = I.φ₀ R₀ * I.φ₀ (I.T₀.D v₀) := by
    rw [← I.hD, hRD, map_mul, hDv]
  obtain ⟨γ', hγ'⟩ := const_ratio hφR (a := y) (by rw [hy, hR']; ring)
  have hval : (ExprK.exp b₀).eval κ'' S (X z₀) = cc z₀ γ' * I.φ₀ R₀ := hγ'
  refine ⟨?_, by rw [hval]; exact IntermediateField.mul_mem _ (cc_mem_Ev _ _) (mem_Ev _ _)⟩
  apply actOK_of
  rw [(shape_exp hx).1]
  refine ⟨R₀, (∏ j, κr j ^ (vecOf k s.n j)) * c', γ', ?_, hval⟩
  rw [radProdK_lift (φ := φ) (vecOf k s.n) hκr, map_mul]
  ring

theorem combQK_divN {n m : ℕ} (k : Fin m → ℚ) (N : ℕ) (g : Fin m → LvlK K₀ n) :
    combQK (fun j => k j / N) g = ((N : LvlK K₀ n))⁻¹ * combQK k g := by
  unfold combQK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.cast_div, Rat.cast_natCast]; ring

/-- **A log rewrite's relation** (`rwL`, an `S` value up to an additive constant). -/
theorem act_rwL {s : StC K} (I : RI φ κ'' S e₀ s) {b₀ : ExprK K₀} (hx : xFreeE (ExprK.log b₀) = false)
    (hsh : (sfShape b₀).1 = .P ∨ (sfShape b₀).1 = .F ∨ (sfShape b₀).1 = .C)
    {vb : LvlK K s.n} (h₁ : ActOK φ κ'' S b₀ I.φ₀ vb) (hdP : b₀.eval κ'' S (X z₀) ∈ S.P)
    (hv0 : vb ≠ 0) {N : ℕ} (hN : N ≠ 0) {k : List ℤ} {c'' c' : K}
    (hpow : vb ^ N = LvlK.cst s.n c'' * radProdK (vecOf k s.n) s.T.rad) :
    ActOK φ κ'' S (.log b₀) I.φ₀
        (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta + LvlK.cst s.n c') ∧
      (ExprK.log b₀).eval κ'' S (X z₀) ∈ Ev I.φ₀ := by
  obtain ⟨v₀, c, γ, hv₀, he⟩ := h₁.Fv hsh
  obtain ⟨cθ, hθ⟩ := I.lift.theta
  obtain ⟨κr, hκr0, hκr⟩ := I.lift.rad
  set k' : Fin s.n → ℚ := fun j => (vecOf k s.n j : ℚ)
  obtain ⟨hR0, hRD⟩ := logDeriv_rad0 I.T₀ (vecOf k s.n)
  set R₀ := radProdK (vecOf k s.n) I.T₀.rad
  have hc0 : c ≠ 0 := fun h0 => hv0 (by rw [hv₀, h0, map_zero, zero_mul])
  have hv₀0 : v₀ ≠ 0 := fun h0 => hv0 (by rw [hv₀, h0, map_zero, mul_zero])
  -- `N·D₀v₀ = v₀·Σ kⱼ w₀ⱼ`
  have hq : LvlK.mapRH φ s.n (v₀ ^ N / R₀) =
      LvlK.cst s.n (c'' * (∏ j, κr j ^ (vecOf k s.n j)) / c ^ N) := by
    rw [radProdK_lift (φ := φ) (vecOf k s.n) hκr, hv₀, mul_pow] at hpow
    have hcN : LvlK.cst s.n c ^ N ≠ 0 := pow_ne_zero _ ((map_ne_zero _).mpr hc0)
    have hR : LvlK.mapRH φ s.n R₀ ≠ 0 := (map_ne_zero _).mpr hR0
    rw [map_div₀, map_pow, map_div₀, map_mul, map_pow]
    field_simp
    linear_combination hpow
  have hD0 := D_zero_of_lift_cst I.lift hq
  have hDv : (N : LvlK K₀ s.n) * I.T₀.D v₀ = v₀ * combQK k' I.T₀.w := by
    let _ : Differential (LvlK K₀ s.n) := ⟨I.T₀.D⟩
    have h1 : I.T₀.D (v₀ ^ N / R₀) = 0 := hD0
    rw [Derivation.leibniz_div, Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul] at h1
    have hRD' : I.T₀.D R₀ = R₀ * combQK k' I.T₀.w := hRD
    rw [nsmul_eq_mul, hRD'] at h1
    have hpos : 0 < N := Nat.pos_of_ne_zero hN
    obtain ⟨M', rfl⟩ : ∃ M', N = M' + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1
    have hRinv : (R₀⁻¹ ^ 2) ≠ 0 := pow_ne_zero _ (inv_ne_zero hR0)
    have h2 := (mul_eq_zero.mp h1).resolve_left hRinv
    have h3 : R₀ * v₀ ^ M' * ((↑(M' + 1) : LvlK K₀ s.n) * I.T₀.D v₀ - v₀ * combQK k' I.T₀.w) = 0 := by
      linear_combination h2
    have h4 : R₀ * v₀ ^ M' ≠ 0 := mul_ne_zero hR0 (pow_ne_zero _ hv₀0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h4)
  set Θ₀ := combQK (fun j => k' j / N) I.T₀.theta
  have hDΘ : I.T₀.D Θ₀ = I.T₀.D v₀ / v₀ := by
    rw [D_combQKS]
    have : (fun i => I.T₀.D (I.T₀.theta i)) = I.T₀.w := funext fun i => TowerK.D_thetaS I.T₀ i
    rw [this, combQK_divN]
    have hN' : (N : LvlK K₀ s.n) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp
    linear_combination -hDv
  -- the actual value
  have hy0 : b₀.eval κ'' S (X z₀) ≠ 0 := S.P_ne_zero _ hdP
  have hγ0 : cc z₀ γ ≠ 0 := fun h0 => hy0 (by rw [he, h0, zero_mul])
  have hφv : I.φ₀ v₀ ≠ 0 := (map_ne_zero _).mpr hv₀0
  have hy : (S.Lg (b₀.eval κ'' S (X z₀)))′ = (I.φ₀ Θ₀)′ := by
    rw [S.deriv_Lg hdP, ← I.hD, hDΘ, map_div₀, I.hD, he, Derivation.leibniz, cc_deriv, smul_zero,
      add_zero, smul_eq_mul]
    field_simp
  obtain ⟨γ', hγ'⟩ := const_diff hy
  have hval : (ExprK.log b₀).eval κ'' S (X z₀) = I.φ₀ Θ₀ + cc z₀ γ' := hγ'
  refine ⟨?_, by rw [hval]; exact IntermediateField.add_mem _ (mem_Ev _ _) (cc_mem_Ev _ _)⟩
  apply actOK_of
  rw [(shape_log hx).1]
  have hz := combQK_lift (φ := φ) (fun j => k' j / N) hθ
  refine ⟨Θ₀, (∑ j, ((k' j / N : ℚ) : K) * cθ j) + c', γ', ?_, hval⟩
  rw [hz, map_add]; ring

theorem push_mem (s : StC K) (st : StepK K s.n) (p : ℕ) (h : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) : (p, f (LvlK.t s.n)) ∈ (s.push st p h f).val :=
  List.mem_append_right _ (List.mem_singleton_self _)

theorem rad_snoc_cs {n : ℕ} (T₀ : TowerK K₀ n) (st : StepK K₀ n) (j : Fin n) :
    (T₀.snoc st).rad j.castSucc = LvlK.up (T₀.rad j) := by
  cases st <;> simp only [TowerK.rad, Fin.lastCases_castSucc]

/-- **A new log generator keeps the realization invariant** (`genL`): the generator is realized as
its subterm's value `Lg(b̂)`. -/
theorem RI.visit_genL (hι : Function.Injective φ) {s : StC K} (I : RI φ κ'' S e₀ s) {p : ℕ}
    {b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some (.log b₀)) (hx : xFreeE (ExprK.log b₀) = false)
    (hsh : (sfShape b₀).1 = .P ∨ (sfShape b₀).1 = .F ∨ (sfShape b₀).1 = .C)
    (hdP : b₀.eval κ'' S (X z₀) ∈ S.P) {vb : LvlK K s.n} (hv : vb ≠ 0) (h : K)
    (hb : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some vb)
    (hreg : IsRegularTowerK (s.T.snoc (.log vb hv))) :
    Nonempty (RI φ κ'' S e₀ (s.push (.log vb hv) p h (fun t => t - LvlK.cst (s.n + 1) h))) := by
  obtain ⟨h₁, -, hF⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
  obtain ⟨v₀, c, γ, hv₀, he⟩ := h₁.Fv hsh
  have hv₀0 : v₀ ≠ 0 := fun h0 => hv (by rw [hv₀, h0, map_zero, mul_zero])
  have hlift := TLift.log hv₀0 hv c I.lift hv₀
  have hy0 : b₀.eval κ'' S (X z₀) ≠ 0 := S.P_ne_zero _ hdP
  have hγ0 : cc z₀ γ ≠ 0 := fun h0 => hy0 (by rw [he, h0, zero_mul])
  have hφv : I.φ₀ v₀ ≠ 0 := (map_ne_zero _).mpr hv₀0
  have hlaw : StepLawK I.T₀ I.φ₀ (.log v₀ hv₀0) (S.Lg (b₀.eval κ'' S (X z₀))) := by
    show _ = I.φ₀ (I.T₀.D v₀) / I.φ₀ v₀
    rw [S.deriv_Lg hdP, I.hD, he, Derivation.leibniz, cc_deriv, smul_zero, add_zero, smul_eq_mul]
    field_simp
  refine RI.push_gen I hlift hreg hlaw fun ψ hD hup ht => ⟨I.ofPush hlift ψ hD hup ?_ ?_ ?_
    (rad_snoc_cs I.T₀ _) (fun h' => (not_isExpAt_log _ _ _ h').elim)⟩
  · rw [getD_of_getElem?K hn₀]
    apply actOK_of
    rw [(shape_log hx).1]
    exact ⟨LvlK.t s.n, -h, 0, by rw [mapRH_t, map_neg, sub_eq_add_neg],
      by rw [ht]; simp only [cc, map_zero, add_zero]; rfl⟩
  · rw [getD_of_getElem?K hn₀]
    show S.Lg _ ∈ _
    rw [← ht]; exact mem_Ev _ _
  · have hr : (I.T₀.snoc (.log v₀ hv₀0)).rad (Fin.last s.n) = LvlK.up v₀ := by
      simp only [TowerK.rad, Fin.lastCases_last]
    erw [hr, hup]
    have : I.φ₀ v₀ = (cc z₀ γ)⁻¹ * b₀.eval κ'' S (X z₀) := by rw [he]; field_simp
    rw [this]
    exact Fv_push s _ p h _ (IntermediateField.mul_mem _ (IntermediateField.inv_mem _
      (IntermediateField.algebraMap_mem _ γ)) hF)

theorem combZ_zero {n : ℕ} (g : Fin n → LvlK K n) : combZ (0 : Fin n → ℤ) g = 0 := by
  unfold combZ combQK; simp

theorem radProdK_zero {n : ℕ} (g : Fin n → LvlK K n) : radProdK (fun j => -(0 : Fin n → ℤ) j) g = 1 := by
  unfold radProdK; simp

/-- **A new exp generator keeps the realization invariant** (`genE` without rescaling or log
combination, as in pass 1 of an in-class run): the generator is realized as its subterm's value. -/
theorem RI.visit_genE (hι : Function.Injective φ) {s : StC K} (I : RI φ κ'' S e₀ s) {p : ℕ}
    {b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some (.exp b₀)) (hx : xFreeE (ExprK.exp b₀) = false)
    (hsh : (sfShape b₀).1 = .P ∨ (sfShape b₀).1 = .S ∨ (sfShape b₀).1 = .C)
    (hdA : b₀.eval κ'' S (X z₀) ∈ S.A) {vb : LvlK K s.n} {c : List ℤ} (hc : ∀ z ∈ c, z = 0)
    (q : K) (cb : K) (hb : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some vb)
    (hreg : IsRegularTowerK (s.T.snoc
      (.exp ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((1 : ℕ) : LvlK K s.n))))) :
    Nonempty (RI φ κ'' S e₀ (s.push
      (.exp ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((1 : ℕ) : LvlK K s.n))) p 0
      (fun t => npowB t 1 * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad *
        LvlK.cst s.n cb)))) := by
  obtain ⟨h₁, -, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
  obtain ⟨v₀, c₁, γ, hv₀, he⟩ := h₁.Sv hsh
  have hz : vecOf c s.n = 0 := vecOf_zero hc s.n
  have harg : (vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((1 : ℕ) : LvlK K s.n) =
      LvlK.mapRH φ s.n v₀ + LvlK.cst s.n (c₁ - q) := by
    rw [hz, combZ_zero, hv₀, map_sub]; simp; ring
  have hlift := TLift.exp (c₁ - q) I.lift harg
  set y := S.E (b₀.eval κ'' S (X z₀))
  have hy0 : y ≠ 0 := S.P_ne_zero _ (S.E_mem _ hdA)
  have hlaw : StepLawK I.T₀ I.φ₀ (.exp v₀) y := by
    refine ⟨hy0, ?_⟩
    have h1 : (b₀.eval κ'' S (X z₀))′ = I.φ₀ (I.T₀.D v₀) := by
      rw [he, Derivation.map_add, cc_deriv, add_zero, I.hD]
    show (S.E _)′ = _
    rw [S.deriv_E _ hdA, h1]
  have hnode : (e₀.subterms.getD p .x).eval κ'' S (X z₀) = y := by rw [getD_of_getElem?K hn₀]; rfl
  refine RI.push_gen I hlift hreg hlaw fun ψ hD hup ht => ⟨I.ofPush hlift ψ hD hup ?_ ?_ ?_
    (rad_snoc_cs I.T₀ _) (fun _ => ?_)⟩
  · rw [getD_of_getElem?K hn₀]
    apply actOK_of
    rw [(shape_exp hx).1]
    refine ⟨LvlK.t s.n, cb, 1, ?_, by rw [ht]; simp only [cc, map_one, one_mul]; rfl⟩
    rw [hz, radProdK_zero, npowB_eq, pow_one, mapRH_t, one_mul, LvlK.up_cst, mul_comm]
  · rw [hnode, ← ht]; exact mem_Ev _ _
  · have hr : (I.T₀.snoc (.exp v₀)).rad (Fin.last s.n) = LvlK.t s.n := by
      simp only [TowerK.rad, Fin.lastCases_last]
    erw [hr, ht, ← hnode]
    exact mem_Fv (push_mem s _ p 0 _)
  · have hr : (I.T₀.snoc (.exp v₀)).rad (Fin.last s.n) = LvlK.t s.n := by
      simp only [TowerK.rad, Fin.lastCases_last]
    erw [hr, ht]
    exact S.E_mem _ hdA

/-- **A witness generator keeps the realization invariant** (`genW`), given its piece's descent, the
piece's realization in `F_p`, and a primitive of its logarithmic derivative (argument (i)). -/
theorem RI.visit_genW {s : StC K} (I : RI φ κ'' S e₀ s) {u : LvlK K s.n} (hu : u ≠ 0) (hh : K)
    {u₀ : LvlK K₀ s.n} {k : K} (hu₀ : u = LvlK.cst s.n k * LvlK.mapRH φ s.n u₀)
    (hF : I.φ₀ u₀ ∈ Fv κ'' S e₀ s) {y : M z₀} (hy : y′ = I.φ₀ (I.T₀.D u₀) / I.φ₀ u₀)
    (hreg : IsRegularTowerK (s.T.snoc (.log u hu))) :
    Nonempty (RI φ κ'' S e₀ (s.pushW (.log u hu) hh)) := by
  have hu₀0 : u₀ ≠ 0 := fun h0 => hu (by rw [hu₀, h0, map_zero, mul_zero])
  have hlift := TLift.log hu₀0 hu k I.lift hu₀
  refine RI.push_gen I hlift hreg (y := y) hy fun ψ hD hup _ => ⟨I.ofPushW hlift ψ hD hup ?_
    (rad_snoc_cs I.T₀ _) (fun h' => (not_isExpAt_log _ _ _ h').elim)⟩
  have hr : (I.T₀.snoc (.log u₀ hu₀0)).rad (Fin.last s.n) = LvlK.up u₀ := by
    simp only [TowerK.rad, Fin.lastCases_last]
  erw [hr, hup]
  exact hF

/-- The `C` class at an `x`-free position: relation and field membership. -/
theorem act_xfree (hι : Function.Injective φ) (hκ : ∀ c, (κ'' c)′ = 0) {s' : StC K}
    (hS' : SInv φ (e₀.mapC φ).subterms s') {p : ℕ} {node₀ : ExprK K₀}
    (hn₀ : e₀.subterms[p]? = some node₀) (hx : xFreeE node₀ = true) (hE : hasELE node₀ = true)
    (hd : node₀.Defined κ'' S (X z₀)) {v : LvlK K s'.n} (hmem : (p, v) ∈ s'.val) {n : ℕ}
    (φ₀ : LvlK K₀ n →+* M z₀) (hn : s'.n = n) :
    ActOK φ κ'' S node₀ φ₀ (hn ▸ v) ∧ node₀.eval κ'' S (X z₀) ∈ Ev φ₀ := by
  subst hn
  have hc := node_const hS' hι hn₀ hmem hx hE
  have h := actOK_xfreeE (φ := φ) (φ₀ := φ₀) hκ hx hE hd hc
  obtain ⟨_, γ, -, hγ⟩ := h.Cv (by rw [sfShape_xfree hx]; simp [hE])
  exact ⟨h, by rw [hγ]; exact cc_mem_Ev _ _⟩

/-- **One checker visit keeps the realization invariant**, given `sfIn`'s shapes, definedness, the
builder's annotations at `x`-free positions, pass 1's exp generators (no rescaling, no log
combination), and for a witness generator its piece's descent, realization in `F_p` and a primitive. -/
theorem RI.visit (hι : Function.Injective φ) (hκ : ∀ c, (κ'' c)′ = 0)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    {σ : List K} {L : List (LedgerE K)} {s s' : StC K} {p : ℕ} {a : AnnC K} (I : RI φ κ'' S e₀ s)
    (hS : SInv φ (e₀.mapC φ).subterms s) (hS' : SInv φ (e₀.mapC φ).subterms s')
    (hv : visitC σ L (e₀.mapC φ).subterms s p a = .ok s')
    (hxf : ∀ node, (e₀.mapC φ).subterms[p]? = some node → xFreeE node = true → AnnXF a)
    (hgenE : ∀ d c q m, a = .genE d c q m → d = 1 ∧ ∀ z ∈ c, z = 0)
    (hW : ∀ u hh, a = .genW u hh → ∃ u₀ k, u.eval s.n = LvlK.cst s.n k * LvlK.mapRH φ s.n u₀ ∧
      I.φ₀ u₀ ∈ Fv κ'' S e₀ s ∧ ∃ y : M z₀, y′ = I.φ₀ (I.T₀.D u₀) / I.φ₀ u₀)
    (hreg : IsRegularTowerK s'.T) : Nonempty (RI φ κ'' S e₀ s') := by
  have hdn : ∀ {node₀ : ExprK K₀}, e₀.subterms[p]? = some node₀ → node₀.Defined κ'' S (X z₀) :=
    fun hn₀ => defined_of_mem hdef (List.mem_of_getElem? hn₀)
  have hsn : ∀ {node₀ : ExprK K₀}, e₀.subterms[p]? = some node₀ → (sfShape node₀).2 = true :=
    fun hn₀ => hsf _ (List.mem_of_getElem? hn₀)
  have hxf₀ : ∀ {node₀ : ExprK K₀}, e₀.subterms[p]? = some node₀ → xFreeE node₀ = true → AnnXF a :=
    fun hn₀ hx => hxf _ (by rw [subterms_mapC hι, List.getElem?_map, hn₀]; rfl)
      (by rw [xFreeE_mapC]; exact hx)
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨u₀, k, hu₀, hF, y, hy⟩ := hW u hh rfl
    simp only [visitC] at hv
    by_cases h0 : u.eval s.n = 0
    · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
    · simp only [h0, dite_false, pure, Except.pure, Except.ok.injEq] at hv
      subst hv
      exact I.visit_genW h0 hh hu₀ hF hy hreg
  push Not at ha
  obtain ⟨-, hV⟩ := visitC_ok ha hv
  cases hV with
  | x hn => exact I.visit_plain (σ := σ) (L := L) hι hκ hdef hS hS' (.x hn)
  | cst c hn => exact I.visit_plain (σ := σ) (L := L) hι hκ hdef hS hS' (.cst c hn)
  | add b c vb vc hn hb hc => exact I.visit_plain (σ := σ) (L := L) hι hκ hdef hS hS' (.add b c vb vc hn hb hc)
  | mul b c vb vc hn hb hc => exact I.visit_plain (σ := σ) (L := L) hι hκ hdef hS hS' (.mul b c vb vc hn hb hc)
  | neg b vb hn hb => exact I.visit_plain (σ := σ) (L := L) hι hκ hdef hS hS' (.neg b vb hn hb)
  | inv b vb hn hb h0 => exact I.visit_plain (σ := σ) (L := L) hι hκ hdef hS hS' (.inv b vb hn hb h0)
  | zpow b z vb hn hb h0 => exact I.visit_plain (σ := σ) (L := L) hι hκ hdef hS hS' (.zpow b z vb hn hb h0)
  | genL b vb hv0 hh hn hb =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    by_cases hx : xFreeE (ExprK.log b₀) = true
    · exact (hxf₀ hn₀ hx).elim
    simp only [Bool.not_eq_true] at hx
    exact I.visit_genL hι hn₀ hx ((shape_log hx).2 (hsn hn₀)) (hdn hn₀).2 hv0 hh hb hreg
  | genE b vb d c q m hn hb hd _ _ =>
    obtain ⟨rfl, hc⟩ := hgenE d c q m rfl
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    by_cases hx : xFreeE (ExprK.exp b₀) = true
    · exact (hxf₀ hn₀ hx).elim
    simp only [Bool.not_eq_true] at hx
    exact I.visit_genE hι hn₀ hx ((shape_exp hx).2 (hsn hn₀)) (hdn hn₀).2 hc q _ hb hreg
  | rwE b vb k m q hn hb _ hvb _ =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h₁, -, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    by_cases hx : xFreeE (ExprK.exp b₀) = true
    · obtain ⟨hA, hEv⟩ := act_xfree (φ := φ) hι hκ hS' hn₀ hx rfl (hdn hn₀) (set_mem s p _) I.φ₀ rfl
      exact ⟨I.set p _ (by rw [getD_of_getElem?K hn₀]; exact hA) (by rw [getD_of_getElem?K hn₀]; exact hEv)⟩
    simp only [Bool.not_eq_true] at hx
    obtain ⟨hA, hEv⟩ := act_rwE I hx ((shape_exp hx).2 (hsn hn₀)) h₁ (hdn hn₀).2 (c' := combB σ L m) hvb
    exact ⟨I.set p _ (by rw [getD_of_getElem?K hn₀]; exact hA) (by rw [getD_of_getElem?K hn₀]; exact hEv)⟩
  | rwL b vb N k m hn hb hv0 hN _ hpow =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h₁, -, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    by_cases hx : xFreeE (ExprK.log b₀) = true
    · obtain ⟨hA, hEv⟩ := act_xfree (φ := φ) hι hκ hS' hn₀ hx rfl (hdn hn₀) (set_mem s p _) I.φ₀ rfl
      exact ⟨I.set p _ (by rw [getD_of_getElem?K hn₀]; exact hA) (by rw [getD_of_getElem?K hn₀]; exact hEv)⟩
    simp only [Bool.not_eq_true] at hx
    obtain ⟨hA, hEv⟩ := act_rwL I hx ((shape_log hx).2 (hsn hn₀)) h₁ (hdn hn₀).2 hv0 hN
      (c' := (combA σ L m - s.shK k) / (N : K)) hpow
    exact ⟨I.set p _ (by rw [getD_of_getElem?K hn₀]; exact hA) (by rw [getD_of_getElem?K hn₀]; exact hEv)⟩

end Visit

section Step

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

/-- The witness hypothesis at a state (argument (i)'s conclusion for a piece). -/
def WitOK (φ : K₀ →+* K) (κ'' : K₀ →+* M z₀) (S : ExpLog (M z₀)) (e₀ : ExprK K₀) (u : LW K) : Prop :=
  ∀ (s : StC K) (I : RI φ κ'' S e₀ s), u.eval s.n ≠ 0 →
    ∃ u₀ k, u.eval s.n = LvlK.cst s.n k * LvlK.mapRH φ s.n u₀ ∧ I.φ₀ u₀ ∈ Fv κ'' S e₀ s ∧
      ∃ y : M z₀, y′ = I.φ₀ (I.T₀.D u₀) / I.φ₀ u₀

/-- (2b-ii-a) A witness that is `X` at an exp level: covered, so the split never pushes it. -/
def CovX {n : ℕ} (T : TowerK K n) (u : LW K) : Prop :=
  ∃ j a, u = pieceLW (j + 1) a ∧ CPolynomial.toPoly (show Poly (LvlK K j) from a) = Polynomial.X ∧
    IsExpAt T j

theorem cov_X : ∀ {n : ℕ} (T : TowerK K n) {j : ℕ}, IsExpAt T j → ∀ (a : Poly (LvlK K j)),
    CPolynomial.toPoly a = Polynomial.X →
    InSp T (T.D (pv n ⟨j + 1, a⟩) / pv n ⟨j + 1, a⟩)
  | _, .base, _, h, _, _ => h.elim
  | m + 1, .snoc T st, j, h, a, ha => by
    have hj := isExpAt_lt h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [pv_up _ (show j + 1 ≤ m from hj), TowerK.D_up, ← map_div₀]
      exact (cov_X T (isExpAt_of_snoc hj h) a ha).up st
    · have haX : a = CPolynomial.X := CPolynomial.toPoly_injective (by rw [ha, CPolynomial.X_toPoly])
      subst haX
      cases st with
      | log u hu => exact absurd h (not_isExpAt_log T u hu)
      | exp b =>
        rw [pv_self_succ]
        show InSp _ ((T.snoc (.exp b)).D (LvlK.t j) / LvlK.t j)
        rw [TowerK.D_exp_t, mul_div_assoc, div_self (LvlK.t_ne_zero j), mul_one]
        exact InSp.exp_last T b

theorem pushF_tower {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} {u : LW K} {bb0 bb1 : BSt K₀ K}
    (h : pushF cf sub sub0 p rn (.go bb0) u = .go bb1) {j : ℕ} (hj : IsExpAt bb0.s.T j) :
    IsExpAt bb1.s.T j := by
  unfold pushF at h
  dsimp only at h
  split_ifs at h with h0
  · cases h; exact hj
  split at h
  · cases h; exact hj
  split at h
  · rename_i s' hv
    cases h
    obtain ⟨_, rfl⟩ := visitC_genW_step hv
    exact isExpAt_snoc _ hj
  · cases h

theorem CovX.mono {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} {w : LW K} {bb0 bb1 : BSt K₀ K}
    (h : pushF cf sub sub0 p rn (.go bb0) w = .go bb1) {u : LW K} (hu : CovX bb0.s.T u) :
    CovX bb1.s.T u := by
  obtain ⟨j, a, rfl, ha, hj⟩ := hu
  exact ⟨j, a, rfl, ha, pushF_tower h hj⟩

/-- **One witness push keeps the realization invariant.** -/
theorem pushF_step_ri (hι : Function.Injective φ) (hκ : ∀ c, (κ'' c)′ = 0)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    {cf : BCfg K₀ K} {p : ℕ} {rn : BRun K} {u : LW K} {bb0 bb1 : BSt K₀ K}
    (I : RI φ κ'' S e₀ bb0.s) (hS0 : SInv φ (e₀.mapC φ).subterms bb0.s)
    (hS1 : SInv φ (e₀.mapC φ).subterms bb1.s) (hT0 : IsRegularTowerK bb0.s.T)
    (hu' : WitOK φ κ'' S e₀ u ∨ CovX bb0.s.T u)
    (h : pushF cf (e₀.mapC φ).subterms e₀.subterms p rn (.go bb0) u = .go bb1) :
    Nonempty (RI φ κ'' S e₀ bb1.s) := by
  unfold pushF at h
  dsimp only at h
  split_ifs at h with h0
  · cases h; exact ⟨I⟩
  split at h
  · cases h; exact ⟨I⟩
  rename_i hsp
  have hu : WitOK φ κ'' S e₀ u := by
    rcases hu' with hu | ⟨j, a, rfl, ha, hj⟩
    · exact hu
    · exfalso
      have hin := cov_X bb0.s.T hj a ha
      have hle : j + 1 ≤ bb0.s.n := isExpAt_lt hj
      rw [← InSp_iff] at hin
      change (spanQS bb0.s.T.w (bb0.s.T.D (pv bb0.s.n ⟨j + 1, a⟩) / pv bb0.s.n ⟨j + 1, a⟩)).isSome at hin
      unfold pv at hin
      rw [hsp] at hin
      cases hin
  split at h
  · rename_i s' hv
    cases h
    have hreg := visitC_regular hT0 hv (by intros; simp_all) (by intros; simp_all)
      (fun u' hh' ha => by cases ha; exact hsp)
    obtain ⟨u₀, k, hu₀, hF, y, hy⟩ := hu bb0.s I h0
    exact I.visit hι hκ hdef hsf hS0 hS1 hv (fun _ _ _ => trivial) (fun _ _ _ _ ha => nomatch ha)
      (fun u' hh' ha => by cases ha; exact ⟨u₀, k, hu₀, hF, y, hy⟩) hreg
  · cases h

theorem pushF_step_reg {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} {u : LW K} {bb0 bb1 : BSt K₀ K} (hT : IsRegularTowerK bb0.s.T)
    (h : pushF cf sub sub0 p rn (.go bb0) u = .go bb1) : IsRegularTowerK bb1.s.T := by
  unfold pushF at h
  dsimp only at h
  split_ifs at h with h0
  · cases h; exact hT
  split at h
  · cases h; exact hT
  rename_i hsp
  split at h
  · rename_i s' hv
    cases h
    exact visitC_regular hT hv (by intros; simp_all) (by intros; simp_all)
      (fun u' hh' ha => by cases ha; exact hsp)
  · cases h

/-- **The split's witness pushes keep the realization invariant** (with TB-S8a's and L1's). -/
theorem pushF_fold_ri (hι : Function.Injective φ) (hκ : ∀ c, (κ'' c)′ = 0)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ (e₀.mapC φ).subterms → ∃ c₀, c = φ c₀)
    {cf : BCfg K₀ K} {p : ℕ} {rn : BRun K} (N : ℕ) :
    ∀ (ws : List (LW K)) (bb0 bb : BSt K₀ K),
      (∀ u ∈ ws, (∃ j a, u = pieceLW j a ∧ j ≤ N ∧ BC.LiftsLv φ j a) ∧
        (WitOK φ κ'' S e₀ u ∨ CovX bb0.s.T u)) →
      N ≤ bb0.s.n → SInv φ (e₀.mapC φ).subterms bb0.s → IsRegularTowerK bb0.s.T →
      RI φ κ'' S e₀ bb0.s →
      ws.foldl (pushF cf (e₀.mapC φ).subterms e₀.subterms p rn) (.go bb0) = .go bb →
      SInv φ (e₀.mapC φ).subterms bb.s ∧ IsRegularTowerK bb.s.T ∧ Nonempty (RI φ κ'' S e₀ bb.s)
  | [], bb0, bb, _, _, hS, hT, I, h => by cases h; exact ⟨hS, hT, ⟨I⟩⟩
  | u :: ws, bb0, bb, hws, hN, hS, hT, I, h => by
    have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
      intro y hy
      rw [subterms_mapC hι] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      rw [sfShape_mapC]; exact hsf y₀ hy₀
    rw [List.foldl_cons] at h
    obtain ⟨⟨j, a, hu, hj, hl⟩, hW⟩ := hws u (List.mem_cons_self ..)
    cases hst : pushF cf (e₀.mapC φ).subterms e₀.subterms p rn (.go bb0) u with
    | go bb1 =>
      rw [hst] at h
      obtain ⟨h1, -, h3⟩ := pushF_step_sinv (φ := φ) rfl hsf' hcst ⟨j, a, hu, hj.trans hN, hl⟩ hS hst
      have hT1 := pushF_step_reg hT hst
      obtain ⟨I1⟩ := pushF_step_ri hι hκ hdef hsf I hS h1 hT hW hst
      have hws' : ∀ u ∈ ws, (∃ j a, u = pieceLW j a ∧ j ≤ N ∧ BC.LiftsLv φ j a) ∧
          (WitOK φ κ'' S e₀ u ∨ CovX bb1.s.T u) := fun u hu =>
        let h' := hws u (List.mem_cons_of_mem _ hu)
        ⟨h'.1, h'.2.imp id (CovX.mono hst)⟩
      exact pushF_fold_ri hι hκ hdef hsf hcst N ws bb1 bb hws' (hN.trans h3) h1 hT1 I1 h
    | _ =>
      rw [hst, pushF_fold_nongo cf _ _ p rn ws _ (fun bb h' => by cases h')] at h
      cases h

/-- **A log rewrite keeps the realization invariant.** -/
theorem logRw_ri (hι : Function.Injective φ) (hκ : ∀ c, (κ'' c)′ = 0)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    {cf : BCfg K₀ K} {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K}
    (hn : (e₀.mapC φ).subterms[p]? = some (.log c)) (I : RI φ κ'' S e₀ b.s)
    (hS : SInv φ (e₀.mapC φ).subterms b.s) (hS' : SInv φ (e₀.mapC φ).subterms b'.s)
    (hT' : IsRegularTowerK b'.s.T)
    (h : bstep.logRw cf (e₀.mapC φ).subterms e₀.subterms b p c = .go b') :
    Nonempty (RI φ κ'' S e₀ b'.s) := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨N', k', m', ha⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    exact I.visit hι hκ hdef hsf hS hS' (apply_fields h).1
      (xf_logRw rfl hS hn ‹_› ‹_› ‹_›) (fun _ _ _ _ h' => by rw [ha] at h'; cases h')
      (fun _ _ h' => by rw [ha] at h'; cases h') hT'

theorem genE_ann_ok {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = []) {p n : ℕ}
    {isE : List Bool} {gpos : List ℕ} {q : K} {m : List ℤ} {d : ℕ} {cv : List ℤ} {q' : K} {m' : List ℤ}
    (ha : AnnC.genE (lookD rn.scale p 1) ((List.range n).map fun j =>
        if isE.getD j false then 0 else lookD (lookD rn.lc p []) (gpos.getD j 0) 0) q m =
      AnnC.genE d cv q' m') : d = 1 ∧ ∀ z ∈ cv, z = 0 := by
  cases ha
  refine ⟨by rw [hscale]; rfl, fun z hz => ?_⟩
  simp only [hlc, lookD_nil, ite_self, List.mem_map] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

/-- **Every builder step of pass 1 keeps the realization invariant** (no tower rescale in the run's
choices), given argument (i)'s conclusion for the split's witnesses. -/
theorem bstep_go_ri (hι : Function.Injective φ) (hκ : ∀ c, (κ'' c)′ = 0)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ (e₀.mapC φ).subterms → ∃ c₀, c = φ c₀)
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = []) {b b' : BSt K₀ K}
    {p : ℕ} (I : RI φ κ'' S e₀ b.s) (hS : SInv φ (e₀.mapC φ).subterms b.s) (hB : BL φ b)
    (hT : IsRegularTowerK b.s.T)
    (hArg : ∀ c v, (e₀.mapC φ).subterms[p]? = some (.log c) → b.s.get (posOf (e₀.mapC φ).subterms c) = some v →
      v ≠ 0 → spanQS b.s.T.w (b.s.T.D v / v) = none →
      ∀ u ∈ (splitIn b.base (decompLv b.s.n v).1).2, WitOK φ κ'' S e₀ u ∨ CovX b.s.T u)
    (h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p = .go b') :
    Nonempty (RI φ κ'' S e₀ b'.s) := by
  have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
    intro y hy
    rw [subterms_mapC hι] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rw [sfShape_mapC]; exact hsf y₀ hy₀
  have hS' := (Risch.TB.SF.bstep_go_sinv (φ := φ) rfl hsf' hcst hS hB h).1
  have hT' := bstep_go_rinv hT h
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact I.visit hι hκ hdef hsf hS hS' (apply_fields h).1 (fun _ _ _ => trivial)
        (fun _ _ _ _ ha => nomatch ha) (fun _ _ ha => nomatch ha) hT'
    | exact logRw_ri hι hκ hdef hsf ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)› I hS hS' hT' h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | exact I.visit hι hκ hdef hsf hS hS' (apply_fields h).1
        (fun nd hn hx => (xf_log_none rfl hS ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)›
          ‹b.s.get (posOf _ _) = some _› ‹spanQS _ (_ / _) = none› nd hn hx).elim)
        (fun _ _ _ _ ha => nomatch ha) (fun _ _ ha => nomatch ha) hT'
    | exact I.visit hι hκ hdef hsf hS hS' (apply_fields h).1
        (xf_exp_some rfl hS ‹(ExprK.mapC _ e₀).subterms[p]? = some (.exp _)› ‹b.s.get (posOf _ _) = some _›
          ‹spanQS _ (b.s.T.D _) = some _› _) (fun _ _ _ _ ha => nomatch ha) (fun _ _ ha => nomatch ha) hT'
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       exact I.visit hι hκ hdef hsf hS hS' (apply_fields hap).1
          (fun nd hn hx => (xf_exp_none rfl hS ‹(ExprK.mapC _ e₀).subterms[p]? = some (.exp _)›
            ‹b.s.get (posOf _ _) = some _› ‹spanQS _ _ = none› nd hn hx).elim)
          (fun d cv q' m' ha => by
            rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
              (rw [hm] at ha; exact genE_ann_ok hscale hlc ha))
          (fun u hh ha => by
            rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at ha; cases ha))
          hT')
    | skip
  -- the split's pushes, then the rewrite
  all_goals
    have hn := ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)›
    have hg := ‹b.s.get (posOf _ _) = some _›
    obtain ⟨v₀, k, hk, hvk⟩ := log_arg_F (φ := φ) rfl hsf' hS hn hg ‹spanQS _ (_ / _) = none›
      (by assumption)
    obtain ⟨-, wsP, hws, g2⟩ := split_lifts hB (by assumption) hk hvk
    have hfold' : List.foldl (pushF cf _ _ p rn) _ _ = _ := hfold
    obtain ⟨f1, f2, ⟨I'⟩⟩ := pushF_fold_ri hι hκ hdef hsf hcst b.s.n _ _ _
      (by exact fun u hu => ⟨by
        rw [hws] at hu
        obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hu
        exact ⟨pc.1, pc.2, rfl, (g2 pc hpc).1, (g2 pc hpc).2⟩,
          hArg _ _ hn hg (by assumption) ‹spanQS _ (_ / _) = none› u hu⟩)
      (by exact le_rfl) (by exact hS) (by exact hT) (by exact I) hfold'
    exact logRw_ri hι hκ hdef hsf hn I' f1 hS' hT' h

/-- **The realization along a pass** up to its last `go` state, given a predicate on states that the
steps keep and that gives argument (i)'s conclusion for every split's witnesses. -/
theorem walk_ri (hι : Function.Injective φ) (hκ : ∀ c, (κ'' c)′ = 0)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ (e₀.mapC φ).subterms → ∃ c₀, c = φ c₀)
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (Q : BSt K₀ K → Prop)
    (hQ : ∀ b b' p, RI φ κ'' S e₀ b.s → SInv φ (e₀.mapC φ).subterms b.s → Q b →
      bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p = .go b' → Q b')
    (hQarg : ∀ b, RI φ κ'' S e₀ b.s → SInv φ (e₀.mapC φ).subterms b.s → Q b →
      ∀ (p : ℕ) (c : ExprK K) (v : LvlK K b.s.n), (e₀.mapC φ).subterms[p]? = some (ExprK.log c) →
      b.s.get (posOf (e₀.mapC φ).subterms c) = some v → v ≠ 0 →
      spanQS b.s.T.w (b.s.T.D v / v) = none →
      ∀ u ∈ (splitIn b.base (decompLv b.s.n v).1).2, WitOK φ κ'' S e₀ u ∨ CovX b.s.T u) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), RI φ κ'' S e₀ b.s → SInv φ (e₀.mapC φ).subterms b.s → BL φ b →
      IsRegularTowerK b.s.T → Q b →
      Nonempty (RI φ κ'' S e₀ (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms ps b).s)
  | [], b, I, _, _, _, _ => ⟨I⟩
  | p :: ps, b, I, hS, hB, hT, hQb => by
    have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
      intro y hy
      rw [subterms_mapC hι] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      rw [sfShape_mapC]; exact hsf y₀ hy₀
    simp only [W0.lastGo]
    cases h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p with
    | go b' =>
      dsimp only
      obtain ⟨I'⟩ := bstep_go_ri hι hκ hdef hsf hcst hscale hlc I hS hB hT
        (fun c v hn hg h0 hsp => hQarg b I hS hQb p c v hn hg h0 hsp) h
      obtain ⟨hS', hB'⟩ := Risch.TB.SF.bstep_go_sinv (φ := φ) rfl hsf' hcst hS hB h
      exact walk_ri hι hκ hdef hsf hcst hscale hlc Q hQ hQarg ps b' I' hS' hB' (bstep_go_rinv hT h)
        (hQ b b' p I hS hQb h)
    | _ => exact ⟨I⟩

/-- **The initial state's realization**: the base level, `x ↦ X`, `K₀` by `κ''`. -/
theorem RI.init (hκ : ∀ c, (κ'' c)′ = 0) : Nonempty (RI φ κ'' S e₀ StC.init) := by
  obtain ⟨φ₀, hD, hx, hc⟩ := exists_baseC κ'' hκ (X z₀) (X_deriv z₀)
  exact ⟨⟨.base, φ₀, .base, hD, hx, hc, (fun pv h => by cases h),
    (fun pv h => by cases h), fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩⟩

end Step

end Risch.TB.R3

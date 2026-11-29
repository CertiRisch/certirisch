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

end Risch.TB.R3

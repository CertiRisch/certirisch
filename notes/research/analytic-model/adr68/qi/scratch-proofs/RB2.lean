
/-! # Scratch: QI-RB v2, part 2: rebasing preserves definedness and the value (in `D`'s structure) -/

namespace Risch.Analytic.QI

open Filter Topology
open Risch Risch.M2I Risch.Analytic
open scoped Differential

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `P` holds at every subterm. -/
def Each (P : ExprK K → Prop) (e : ExprK K) : Prop := ∀ t ∈ e.subterms, P t

theorem each_add {P : ExprK K → Prop} {a b : ExprK K} (ha : Each P a) (hb : Each P b) (h : P (.add a b)) :
    Each P (.add a b) := fun t ht => by
  rcases ExprK.mem_subterms_add.1 ht with rfl | h1 | h1
  · exact h
  · exact ha t h1
  · exact hb t h1
theorem each_mul {P : ExprK K → Prop} {a b : ExprK K} (ha : Each P a) (hb : Each P b) (h : P (.mul a b)) :
    Each P (.mul a b) := fun t ht => by
  rcases ExprK.mem_subterms_mul.1 ht with rfl | h1 | h1
  · exact h
  · exact ha t h1
  · exact hb t h1
theorem each_unary {P : ExprK K → Prop} {a : ExprK K} {f : ExprK K → ExprK K}
    (hf : (f a).allSub = a.allSub ++ [f a]) (ha : Each P a) (h : P (f a)) : Each P (f a) := fun t ht => by
  rcases (ExprK.mem_subterms_unary hf).1 ht with rfl | h1
  · exact h
  · exact ha t h1
theorem each_cst {P : ExprK K → Prop} (c : K) (h : P (.cst c)) : Each P (.cst c) := fun t ht => by
  have : t = .cst c := by simpa [ExprK.subterms, ExprK.post, ExprK.ins] using ht
  exact this ▸ h
theorem each_sub {P : ExprK K → Prop} {e s : ExprK K} (h : Each P e) (hs : s ∈ e.subterms) : Each P s :=
  fun t ht => h t (subG_trans ht hs)

theorem each_cf {P : ExprK K → Prop} (l : List (ExprK K × ℤ)) (hl : ∀ an ∈ l, Each P an.1)
    (hadd : ∀ a b, P (.add a b)) (hmul : ∀ a b, P (.mul a b)) (hcst : ∀ c, P (.cst c)) : Each P (cf l) := by
  induction l with
  | nil => exact each_cst _ (hcst _)
  | cons an l ih =>
    exact each_add (each_mul (each_cst _ (hcst _)) (hl an (List.mem_cons_self ..)) (hmul _ _))
      (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)) (hadd _ _)

theorem each_mf {P : ExprK K → Prop} (l : List (ExprK K × ℤ)) (hl : ∀ bk ∈ l, Each P bk.1)
    (hexp : ∀ bk ∈ l, P (.exp bk.1)) (hz : ∀ bk ∈ l, P (.zpow (.exp bk.1) bk.2))
    (hmul : ∀ a b, P (.mul a b)) (hcst : ∀ c, P (.cst c)) : Each P (mf l) := by
  induction l with
  | nil => exact each_cst _ (hcst _)
  | cons bk l ih =>
    have h1 := List.mem_cons_self (a := bk) (l := l)
    exact each_mul (each_unary (f := (.zpow · bk.2)) rfl (each_unary (f := .exp) rfl (hl bk h1) (hexp bk h1))
      (hz bk h1)) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hz x (List.mem_cons_of_mem _ hx))) (hmul _ _)

theorem lookup_mem {l : List (ExprK K × List ℤ)} {a : ExprK K} {m : List ℤ} (h : l.lookup a = some m) :
    (a, m) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons bm l ih =>
    obtain ⟨b, m'⟩ := bm
    simp only [List.lookup] at h
    split at h
    · rename_i hb
      have : a = b := by simpa using hb
      subst this; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

variable (κ : K →+* ℂ) (z₀ : ℂ) (D : ExpDomain z₀)

/-- `LocalOK` in `D`'s structure. -/
def LOK (t : ExprK K) : Prop := t.LocalOK ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀)

theorem defined_iffQ (e : ExprK K) :
    e.Defined ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ↔ Each (LOK κ z₀ D) e :=
  ExprK.defined_iff _ _ _ e

/-- **Rebasing preserves definedness and the value**, given the checked identities and the basis in `D.A`. -/
theorem rebase_eval (w : RebaseW K)
    (hA : ∀ b ∈ basW w, evQ κ z₀ D b ∈ D.A) (hD : ∀ b ∈ basW w, Each (LOK κ z₀ D) b)
    (hid : ∀ am ∈ w.coords, evQ κ z₀ D am.1 = evQ κ z₀ D (linW w am.2)) :
    ∀ s : ExprK K, Each (LOK κ z₀ D) s → Each (LOK κ z₀ D) (rebase w s) ∧ evQ κ z₀ D (rebase w s) = evQ κ z₀ D s := by
  intro s
  induction s with
  | x => intro h; exact ⟨h, rfl⟩
  | cst c => intro h; exact ⟨h, rfl⟩
  | add a b iha ihb =>
    intro h
    obtain ⟨da, ea⟩ := iha (each_sub h (subG_add_left (selfG a)))
    obtain ⟨db, eb⟩ := ihb (each_sub h (subG_add_right (selfG b)))
    exact ⟨each_add da db trivial, by show evQ κ z₀ D (rebase w a) + evQ κ z₀ D (rebase w b) = _; rw [ea, eb]; rfl⟩
  | mul a b iha ihb =>
    intro h
    obtain ⟨da, ea⟩ := iha (each_sub h (subG_mul_left (selfG a)))
    obtain ⟨db, eb⟩ := ihb (each_sub h (subG_mul_right (selfG b)))
    exact ⟨each_mul da db trivial, by show evQ κ z₀ D (rebase w a) * evQ κ z₀ D (rebase w b) = _; rw [ea, eb]; rfl⟩
  | neg a ih =>
    intro h
    obtain ⟨da, ea⟩ := ih (each_sub h (subG_unary (f := .neg) rfl (selfG a)))
    exact ⟨each_unary (f := .neg) rfl da trivial, by show -evQ κ z₀ D (rebase w a) = _; rw [ea]; rfl⟩
  | inv a ih =>
    intro h
    obtain ⟨da, ea⟩ := ih (each_sub h (subG_unary (f := .inv) rfl (selfG a)))
    have hl : LOK κ z₀ D (.inv a) := h _ (selfG _)
    refine ⟨each_unary (f := .inv) rfl da ?_, by show (evQ κ z₀ D (rebase w a))⁻¹ = _; rw [ea]; rfl⟩
    show evQ κ z₀ D (rebase w a) ≠ 0
    rw [ea]; exact hl
  | zpow a k ih =>
    intro h
    obtain ⟨da, ea⟩ := ih (each_sub h (subG_unary (f := (.zpow · k)) rfl (selfG a)))
    have hl : LOK κ z₀ D (.zpow a k) := h _ (selfG _)
    refine ⟨each_unary (f := (.zpow · k)) rfl da ?_, by show evQ κ z₀ D (rebase w a) ^ k = _; rw [ea]; rfl⟩
    show k < 0 → evQ κ z₀ D (rebase w a) ≠ 0
    rw [ea]; exact hl
  | exp a ih =>
    intro h
    have hl : LOK κ z₀ D (.exp a) := h _ (selfG _)
    cases hm : w.coords.lookup a with
    | none =>
      obtain ⟨da, ea⟩ := ih (each_sub h (subG_unary (f := .exp) rfl (selfG a)))
      have hr : rebase w (.exp a) = .exp (rebase w a) := by simp [rebase, hm]
      rw [hr]
      refine ⟨each_unary (f := .exp) rfl da ?_, by show expAn z₀ (evQ κ z₀ D (rebase w a)) = _; rw [ea]; rfl⟩
      show evQ κ z₀ D (rebase w a) ∈ D.A
      rw [ea]; exact hl
    | some m =>
      have hr : rebase w (.exp a) = monoW w m := by simp [rebase, hm]
      have hmem := lookup_mem hm
      have hzip : ∀ bk ∈ (basW w).zip m, bk.1 ∈ basW w := fun bk hbk => (List.of_mem_zip hbk).1
      rw [hr, monoW_eq]
      refine ⟨each_mf _ (fun bk hbk => hD _ (hzip bk hbk)) (fun bk hbk => hA _ (hzip bk hbk))
        (fun bk hbk _ => expAn_ne_zero (D.an _ (hA _ (hzip bk hbk)))) (fun _ _ => trivial) (fun _ => trivial), ?_⟩
      rw [evQ_mf κ z₀ D _ fun bk hbk => hA _ (hzip bk hbk), ← linW_eq, ← hid _ hmem]
      rfl
  | log a ih =>
    intro h
    obtain ⟨da, ea⟩ := ih (each_sub h (subG_unary (f := .log) rfl (selfG a)))
    have hl : LOK κ z₀ D (.log a) := h _ (selfG _)
    refine ⟨each_unary (f := .log) rfl da ?_, by show D.Lg (evQ κ z₀ D (rebase w a)) = _; rw [ea]; rfl⟩
    show evQ κ z₀ D (rebase w a) ∈ D.P
    rw [ea]; exact hl

end

end Risch.Analytic.QI

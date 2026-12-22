import Risch.Analytic.QI.Lower
import Risch.Analytic.QI.RealFormK
import Risch.Analytic.Coverage3b
import Risch.Analytic.RealForm
import Risch.Analytic.TrigGerm2
import Risch.BuildK.Check

/-!
# ADR 0076 Q2: rebasing (QI-D3 v2) and QI-RB `rebase_germ`

Signed off (ADR 0076 §2, v2 §4–§5; texts as in the frozen draft v2): the rebasing witness `RebaseW` and its check
(`coordsIn`, `chkQ`, `idsZero`), and **QI-RB `rebase_germ`**: a passing witness does not change the reading (any
witness, rule 9c). The proof is ADR 0076 §5's (made at the level of `ExprK.eval` in `D`'s own exp/log structure,
with the canonical branches `Lc`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Risch.Analytic.QI

open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig

/-! ## QI-D3: rebasing (design §2(d)) -/

section Rebase

variable {K : Type} [Field K] [DecidableEq K]

/-- **QI-D3. A rebasing witness** (a producer's choice, rule 9c): the `exp` arguments `aⱼ` it rewrites with their
integer coordinates `mⱼ` over a new basis (`coords`), and the basis itself as **integer combinations of the listed
arguments** (`basis`: `bₖ = Σⱼ nₖⱼ·aⱼ`), so every new exponent is defined wherever the input is. -/
structure RebaseW (K : Type) where
  coords : List (ExprK K × List ℤ)
  basis : List (List ℤ)

/-- **QI-D3.** `Σⱼ nⱼ·aⱼ` over the listed arguments. -/
def combW (w : RebaseW K) (n : List ℤ) : ExprK K :=
  ((w.coords.map (·.1)).zip n).foldr (fun an acc => .add (.mul (.cst (an.2 : K)) an.1) acc) (.cst 0)

/-- **QI-D3.** The basis exponents `bₖ`. -/
def basW (w : RebaseW K) : List (ExprK K) := w.basis.map (combW w)

/-- **QI-D3.** `∏ₖ exp(bₖ)^{mₖ}`. -/
def monoW (w : RebaseW K) (m : List ℤ) : ExprK K :=
  ((basW w).zip m).foldr (fun bk acc => .mul (.zpow (.exp bk.1) bk.2) acc) (.cst 1)

/-- **QI-D3.** `Σₖ mₖ·bₖ`. -/
def linW (w : RebaseW K) (m : List ℤ) : ExprK K :=
  ((basW w).zip m).foldr (fun bk acc => .add (.mul (.cst (bk.2 : K)) bk.1) acc) (.cst 0)

/-- **QI-D3.** Replace every `exp a` with `a` listed in `coords` by its monomial (top-down; other nodes recurse). -/
def rebase (w : RebaseW K) : ExprK K → ExprK K
  | .x => .x
  | .cst c => .cst c
  | .add a b => .add (rebase w a) (rebase w b)
  | .mul a b => .mul (rebase w a) (rebase w b)
  | .neg a => .neg (rebase w a)
  | .inv a => .inv (rebase w a)
  | .zpow a k => .zpow (rebase w a) k
  | .exp a => match w.coords.lookup a with
    | some m => monoW w m
    | none => .exp (rebase w a)
  | .log a => .log (rebase w a)

/-- **QI-D3.** The identities to check: `a − Σₖ mₖ·bₖ` for every listed `a`. -/
def idsW (w : RebaseW K) : List (ExprK K) :=
  w.coords.map fun am => .add am.1 (.neg (linW w am.2))

/-- **QI-D3 (v2).** Every listed argument `a` is the argument of an `exp` node of `k` (so it, and every identity, is
built from subterms of `k`). -/
def coordsIn (w : RebaseW K) (k : ExprK K) : Bool :=
  w.coords.all fun am => decide (ExprK.exp am.1 ∈ k.subterms)

/-- **QI-D3 (v2).** The expression the identities are checked in: the identities alone (not `k`, which the builder
refuses when rebasing is needed). -/
def chkQ (w : RebaseW K) : ExprK K := (idsW w).foldr .add (.cst 0)

variable [CharZero K]

/-- **QI-D3 (v2). The check:** in the tower built from `c` (the run passes `chkQ w`), **each** identity's value is
`0`, separately (two nonzero ones cannot cancel). -/
def idsZero (w : RebaseW K) (c : ExprK K) (o : RepOutK K) : Bool :=
  (idsW w).all fun d => (o.vals.lookup (c.subterms.idxOf d)) == some 0

end Rebase

end Risch.Analytic.QI

end

namespace Risch.Analytic.QI
section RB1


open Filter Topology
open Risch Risch.M2I Risch.Analytic
open scoped Differential

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `Σ n·a` over a list, as `combW`/`linW` write it. -/
def cf (l : List (ExprK K × ℤ)) : ExprK K := l.foldr (fun an acc => .add (.mul (.cst (an.2 : K)) an.1) acc) (.cst 0)
/-- `∏ exp(b)^k` over a list, as `monoW` writes it. -/
def mf (l : List (ExprK K × ℤ)) : ExprK K := l.foldr (fun bk acc => .mul (.zpow (.exp bk.1) bk.2) acc) (.cst 1)

theorem combW_eq (w : RebaseW K) (n : List ℤ) : combW w n = cf ((w.coords.map (·.1)).zip n) := rfl
theorem linW_eq (w : RebaseW K) (m : List ℤ) : linW w m = cf ((basW w).zip m) := rfl
theorem monoW_eq (w : RebaseW K) (m : List ℤ) : monoW w m = mf ((basW w).zip m) := rfl

variable (κ : K →+* ℂ) (z₀ : ℂ) (D : ExpDomain z₀)

/-- The values, in the domain's structure. -/
def evQ (t : ExprK K) : M z₀ := t.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀)

theorem evQ_intCst (k : ℤ) : evQ κ z₀ D (.cst (k : K)) = (k : M z₀) := by
  simp [evQ, ExprK.eval]

theorem evQ_cf (l : List (ExprK K × ℤ)) :
    evQ κ z₀ D (cf l) = (l.map fun an => (an.2 : M z₀) * evQ κ z₀ D an.1).sum := by
  induction l with
  | nil => simp [cf, evQ, ExprK.eval]
  | cons an l ih =>
    simp only [cf, List.foldr_cons] at ih ⊢
    rw [show evQ κ z₀ D (.add (.mul (.cst (an.2 : K)) an.1) (l.foldr _ (.cst 0))) =
      evQ κ z₀ D (.cst (an.2 : K)) * evQ κ z₀ D an.1 + evQ κ z₀ D (l.foldr (fun an acc =>
        ExprK.add (.mul (.cst (an.2 : K)) an.1) acc) (.cst 0)) from rfl, ih, evQ_intCst]
    simp

theorem evQ_cf_mem (l : List (ExprK K × ℤ)) (h : ∀ an ∈ l, evQ κ z₀ D an.1 ∈ D.A) :
    evQ κ z₀ D (cf l) ∈ D.A := by
  rw [evQ_cf]
  refine D.A.list_sum_mem fun x hx => ?_
  obtain ⟨an, han, rfl⟩ := List.mem_map.1 hx
  rw [← zsmul_eq_mul]
  exact D.A.zsmul_mem (h an han) _

theorem expAn_zsmul {a : M z₀} (ha : a ∈ AnG z₀) (k : ℤ) : expAn z₀ ((k : M z₀) * a) = expAn z₀ a ^ k := by
  obtain ⟨f, hf, rfl⟩ := ha
  have hk : AnalyticAt ℂ (fun z => (k : ℂ) * f z) z₀ := analyticAt_const.mul hf
  have e1 : (k : M z₀) * mk z₀ f hf.meromorphicAt = mk z₀ (fun z => (k : ℂ) * f z) hk.meromorphicAt := by
    rw [show (k : M z₀) = algebraMap ℂ (M z₀) (k : ℂ) by simp]
    exact mk_mul z₀ (MeromorphicAt.const _ _) hf.meromorphicAt
  rw [e1, expAn_mk hk, expAn_mk hf]
  obtain ⟨hFk, ek⟩ := mk_zpowC hf.cexp k (.inr (Complex.exp_ne_zero _))
  rw [ek, mk_eq_mk]
  refine Eventually.of_forall fun z => ?_
  simp only [Function.comp]
  rw [← Complex.exp_int_mul]

theorem expAn_zeroQ : expAn z₀ (0 : M z₀) = 1 := by
  have h : (0 : M z₀) = mk z₀ (fun _ => (0 : ℂ)) (analyticAt_const (v := (0 : ℂ))).meromorphicAt := rfl
  rw [h, expAn_mk analyticAt_const, mk_one, mk_eq_mk]
  exact Eventually.of_forall fun z => by simp

theorem evQ_mf (l : List (ExprK K × ℤ)) (h : ∀ bk ∈ l, evQ κ z₀ D bk.1 ∈ D.A) :
    evQ κ z₀ D (mf l) = expAn z₀ (evQ κ z₀ D (cf l)) := by
  induction l with
  | nil =>
    simp only [mf, cf, List.foldr_nil]
    show (algebraMap ℂ (M z₀)) (κ 1) = expAn z₀ ((algebraMap ℂ (M z₀)) (κ 0))
    rw [map_one, map_one, map_zero, map_zero, expAn_zeroQ]
  | cons bk l ih =>
    have hb := h bk (List.mem_cons_self ..)
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hcf : evQ κ z₀ D (cf l) ∈ AnG z₀ := D.an _ (evQ_cf_mem κ z₀ D l fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hkb : (bk.2 : M z₀) * evQ κ z₀ D bk.1 ∈ AnG z₀ := by
      rw [← zsmul_eq_mul]; exact (anSub z₀).zsmul_mem (D.an _ hb) _
    show expAn z₀ (evQ κ z₀ D bk.1) ^ bk.2 * evQ κ z₀ D (mf l) =
      expAn z₀ (evQ κ z₀ D (.cst (bk.2 : K)) * evQ κ z₀ D bk.1 + evQ κ z₀ D (cf l))
    rw [evQ_intCst, expAn_add hkb hcf, expAn_zsmul z₀ (D.an _ hb)]
    rw [hl]

end

end RB1

section RB2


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

end RB2

section RB3


open Filter Topology
open Risch Risch.M2I Risch.Analytic Risch.Analytic.A6b
open scoped Differential

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (κ : K →+* ℂ) (z₀ : ℂ) (D : ExpDomain z₀)

/-- Nonvanishing at `z₀` of an inverted argument, through any analytic representative. -/
def NZ (t : ExprK K) : Prop :=
  match t with
  | .inv a => ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D a = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0
  | .zpow a k => k < 0 → ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D a = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0
  | _ => True

open Classical in
/-- The canonical branches: an analytic representative of `D`'s logarithm. -/
def Lc (t : ExprK K) : ℂ → ℂ :=
  if h : ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, mk z₀ f hf.meromorphicAt = D.Lg (evQ κ z₀ D t) then h.choose
  else fun _ => 0

theorem Lg_mem_of_P {p : M z₀} (hp : p ∈ D.P) : D.Lg p ∈ D.A ∧ expAn z₀ (D.Lg p) = p := by
  obtain ⟨a, ha, rfl⟩ := hp
  rw [D.Lg_E ha]; exact ⟨ha, rfl⟩

theorem Lc_spec {t : ExprK K} (hp : evQ κ z₀ D t ∈ D.P) :
    ∃ hf : AnalyticAt ℂ (Lc κ z₀ D t) z₀, mk z₀ (Lc κ z₀ D t) hf.meromorphicAt = D.Lg (evQ κ z₀ D t) := by
  have hex : ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, mk z₀ f hf.meromorphicAt = D.Lg (evQ κ z₀ D t) := by
    obtain ⟨f, hf, e⟩ := D.an _ (Lg_mem_of_P z₀ D hp).1
    exact ⟨f, hf, e.symm⟩
  unfold Lc; rw [dif_pos hex]; exact hex.choose_spec

theorem nz_val {a : ExprK K} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F z₀) (he : evQ κ z₀ D a = mk z₀ F hF.meromorphicAt)
    (h : ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D a = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0) : F z₀ ≠ 0 := by
  obtain ⟨f, hf, ef, h0⟩ := h
  have := (eq_nhds_of_mk hF hf (he.symm.trans ef)).self_of_nhds
  rw [this]; exact h0

theorem cond_nonzero_mem {e a : ExprK K} (h : ExprK.Cond.nonzero a ∈ e.conditions) :
    ∃ t ∈ e.subterms, t = .inv a ∨ ∃ k, k < 0 ∧ t = .zpow a k := by
  obtain ⟨t, ht, ht'⟩ := List.mem_filterMap.1 h
  refine ⟨t, ht, ?_⟩
  cases t with
  | inv b => cases ht'; exact .inl rfl
  | zpow b k =>
    by_cases hk : k < 0
    · simp [hk] at ht'; subst ht'; exact .inr ⟨k, hk, rfl⟩
    · simp [hk] at ht'
  | _ => simp at ht'

/-- **Branches from definedness.** If `e` is defined in `D`'s structure and its inverted arguments are nonzero at `z₀`,
the canonical branches meet `KHypsκ`, and every subterm's value is the germ of its reading. -/
theorem khyps_of_each (e : ExprK K) (hD : Each (LOK κ z₀ D) e) (hN : Each (NZ κ z₀ D) e) :
    KHypsκ κ e z₀ (Lc κ z₀ D) D ∧ ∀ t ∈ e.subterms, ∃ hF : AnalyticAt ℂ (cvalκ κ (Lc κ z₀ D) t) z₀,
      evQ κ z₀ D t = mk z₀ (cvalκ κ (Lc κ z₀ D) t) hF.meromorphicAt := by
  have R : ∀ t ∈ e.subterms, ∃ hF : AnalyticAt ℂ (cvalκ κ (Lc κ z₀ D) t) z₀,
      evQ κ z₀ D t = mk z₀ (cvalκ κ (Lc κ z₀ D) t) hF.meromorphicAt := by
    intro t
    induction t with
    | x => intro _; exact ⟨analyticAt_id, rfl⟩
    | cst c => intro _; exact ⟨analyticAt_const, rfl⟩
    | add a b iha ihb =>
      intro hs
      obtain ⟨ha, ea⟩ := iha (subG_trans (subG_add_left (selfG a)) hs)
      obtain ⟨hb, eb⟩ := ihb (subG_trans (subG_add_right (selfG b)) hs)
      exact ⟨ha.add hb, by show evQ κ z₀ D a + evQ κ z₀ D b = _; rw [ea, eb, mk_add]; rfl⟩
    | mul a b iha ihb =>
      intro hs
      obtain ⟨ha, ea⟩ := iha (subG_trans (subG_mul_left (selfG a)) hs)
      obtain ⟨hb, eb⟩ := ihb (subG_trans (subG_mul_right (selfG b)) hs)
      exact ⟨ha.mul hb, by show evQ κ z₀ D a * evQ κ z₀ D b = _; rw [ea, eb, mk_mul]; rfl⟩
    | neg a ih =>
      intro hs
      obtain ⟨ha, ea⟩ := ih (subG_trans (subG_unary (f := .neg) rfl (selfG a)) hs)
      exact ⟨ha.neg, by show -evQ κ z₀ D a = _; rw [ea, mk_neg]; rfl⟩
    | inv a ih =>
      intro hs
      obtain ⟨ha, ea⟩ := ih (subG_trans (subG_unary (f := .inv) rfl (selfG a)) hs)
      have h0 := nz_val κ z₀ D ha ea (hN _ hs)
      exact ⟨ha.inv h0, by show (evQ κ z₀ D a)⁻¹ = _; rw [ea]; exact mk_inv _ ha h0⟩
    | zpow a k ih =>
      intro hs
      obtain ⟨ha, ea⟩ := ih (subG_trans (subG_unary (f := (.zpow · k)) rfl (selfG a)) hs)
      have hk : 0 ≤ k ∨ cvalκ κ (Lc κ z₀ D) a z₀ ≠ 0 := by
        by_cases hk : k < 0
        · exact .inr (nz_val κ z₀ D ha ea ((hN _ hs) hk))
        · exact .inl (by omega)
      obtain ⟨hFk, ek⟩ := mk_zpowC ha k hk
      exact ⟨hFk, by show evQ κ z₀ D a ^ k = _; rw [ea]; exact ek⟩
    | exp a ih =>
      intro hs
      obtain ⟨ha, ea⟩ := ih (subG_trans (subG_unary (f := .exp) rfl (selfG a)) hs)
      exact ⟨ha.cexp, by show expAn z₀ (evQ κ z₀ D a) = _; rw [ea, expAn_mk ha]; rfl⟩
    | log a ih =>
      intro hs
      have hP : evQ κ z₀ D a ∈ D.P := hD _ hs
      obtain ⟨hf, ef⟩ := Lc_spec κ z₀ D hP
      exact ⟨hf, by show D.Lg (evQ κ z₀ D a) = _; rw [← ef]; rfl⟩
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, fun a ha h => ?_, fun a ha h => ?_⟩, R⟩
  · have hs : a ∈ e.subterms := subG_trans (subG_unary (f := .log) rfl (selfG a)) ha
    have hP : evQ κ z₀ D a ∈ D.P := hD _ ha
    obtain ⟨hf, ef⟩ := Lc_spec κ z₀ D hP
    obtain ⟨hFa, ea⟩ := R a hs
    refine ⟨hf, ?_⟩
    have h1 : mk z₀ (Complex.exp ∘ Lc κ z₀ D a) hf.cexp.meromorphicAt =
        mk z₀ (cvalκ κ (Lc κ z₀ D) a) hFa.meromorphicAt := by
      rw [← expAn_mk hf, ef, (Lg_mem_of_P z₀ D hP).2, ea]
    exact eq_nhds_of_mk hf.cexp hFa h1
  · obtain ⟨t, ht, h⟩ := cond_nonzero_mem ha
    rcases h with rfl | ⟨k, hk, rfl⟩
    · obtain ⟨hFa, ea⟩ := R a (subG_trans (subG_unary (f := .inv) rfl (selfG a)) ht)
      exact nz_val κ z₀ D hFa ea (hN _ ht)
    · obtain ⟨hFa, ea⟩ := R a (subG_trans (subG_unary (f := (.zpow · k)) rfl (selfG a)) ht)
      exact nz_val κ z₀ D hFa ea ((hN _ ht) hk)
  · obtain ⟨hFa, ea⟩ := R a (subG_trans (subG_unary (f := .exp) rfl (selfG a)) ha)
    have hA : evQ κ z₀ D a ∈ D.A := hD _ ha
    rw [ea] at hA; exact hA
  · have hP : evQ κ z₀ D a ∈ D.P := hD _ ha
    obtain ⟨hf, ef⟩ := Lc_spec κ z₀ D hP
    rw [ef]; exact (Lg_mem_of_P z₀ D hP).1

end

end RB3

section RB4


open Filter Topology
open Risch Risch.M2I Risch.Analytic Risch.Analytic.A6b
open scoped Differential

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem each_foldr_add {P : ExprK K → Prop} (l : List (ExprK K)) (hl : ∀ d ∈ l, Each P d)
    (hadd : ∀ a b, P (.add a b)) (hcst : ∀ c, P (.cst c)) : Each P (l.foldr ExprK.add (ExprK.cst 0)) := by
  induction l with
  | nil => exact each_cst _ (hcst _)
  | cons d l ih =>
    exact each_add (hl d (List.mem_cons_self ..)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)) (hadd _ _)

theorem mem_foldr_add {l : List (ExprK K)} {d : ExprK K} (hd : d ∈ l) : d ∈ (l.foldr ExprK.add (ExprK.cst 0)).subterms := by
  induction l with
  | nil => cases hd
  | cons x l ih =>
    rcases List.mem_cons.1 hd with rfl | h
    · exact subG_add_left (selfG _)
    · exact subG_add_right (ih h)

theorem lookup_mem' {α β : Type} [DecidableEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons xy l ih =>
    obtain ⟨x, y⟩ := xy
    simp only [List.lookup] at h
    split at h
    · rename_i hx
      have : a = x := by simpa using hx
      subst this; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

variable (κ : K →+* ℂ) (z₀ : ℂ) (D : ExpDomain z₀)

theorem nz_exp {b : ExprK K} (hb : evQ κ z₀ D b ∈ AnG z₀) :
    ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D (.exp b) = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0 := by
  obtain ⟨g, hg, e⟩ := hb
  refine ⟨Complex.exp ∘ g, hg.cexp, ?_, Complex.exp_ne_zero _⟩
  show expAn z₀ (evQ κ z₀ D b) = _
  rw [e, expAn_mk hg]

/-- **Nonvanishing after rebasing.** -/
theorem rebase_nz (w : RebaseW K)
    (hA : ∀ b ∈ basW w, evQ κ z₀ D b ∈ D.A) (hD : ∀ b ∈ basW w, Each (LOK κ z₀ D) b)
    (hNb : ∀ b ∈ basW w, Each (NZ κ z₀ D) b)
    (hid : ∀ am ∈ w.coords, evQ κ z₀ D am.1 = evQ κ z₀ D (linW w am.2)) :
    ∀ s : ExprK K, Each (LOK κ z₀ D) s → Each (NZ κ z₀ D) s → Each (NZ κ z₀ D) (rebase w s) := by
  have RE := rebase_eval κ z₀ D w hA hD hid
  intro s
  induction s with
  | x => intro _ h; exact h
  | cst c => intro _ h; exact h
  | add a b iha ihb =>
    intro hl h
    exact each_add (iha (each_sub hl (subG_add_left (selfG a))) (each_sub h (subG_add_left (selfG a))))
      (ihb (each_sub hl (subG_add_right (selfG b))) (each_sub h (subG_add_right (selfG b)))) trivial
  | mul a b iha ihb =>
    intro hl h
    exact each_mul (iha (each_sub hl (subG_mul_left (selfG a))) (each_sub h (subG_mul_left (selfG a))))
      (ihb (each_sub hl (subG_mul_right (selfG b))) (each_sub h (subG_mul_right (selfG b)))) trivial
  | neg a ih =>
    intro hl h
    exact each_unary (f := .neg) rfl (ih (each_sub hl (subG_unary (f := .neg) rfl (selfG a)))
      (each_sub h (subG_unary (f := .neg) rfl (selfG a)))) trivial
  | inv a ih =>
    intro hl h
    have hla := each_sub hl (subG_unary (f := .inv) rfl (selfG a))
    refine each_unary (f := .inv) rfl (ih hla (each_sub h (subG_unary (f := .inv) rfl (selfG a)))) ?_
    show ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D (rebase w a) = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0
    rw [(RE a hla).2]; exact h _ (selfG _)
  | zpow a k ih =>
    intro hl h
    have hla := each_sub hl (subG_unary (f := (.zpow · k)) rfl (selfG a))
    refine each_unary (f := (.zpow · k)) rfl (ih hla (each_sub h (subG_unary (f := (.zpow · k)) rfl (selfG a)))) ?_
    show k < 0 → ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D (rebase w a) = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0
    rw [(RE a hla).2]; exact h _ (selfG _)
  | exp a ih =>
    intro hl h
    have hla := each_sub hl (subG_unary (f := .exp) rfl (selfG a))
    cases hm : w.coords.lookup a with
    | none =>
      have hr : rebase w (.exp a) = .exp (rebase w a) := by simp [rebase, hm]
      rw [hr]
      exact each_unary (f := .exp) rfl (ih hla (each_sub h (subG_unary (f := .exp) rfl (selfG a)))) trivial
    | some m =>
      have hr : rebase w (.exp a) = monoW w m := by simp [rebase, hm]
      have hzip : ∀ bk ∈ (basW w).zip m, bk.1 ∈ basW w := fun bk hbk => (List.of_mem_zip hbk).1
      rw [hr, monoW_eq]
      exact each_mf _ (fun bk hbk => hNb _ (hzip bk hbk)) (fun _ _ => trivial)
        (fun bk hbk _ => nz_exp κ z₀ D (D.an _ (hA _ (hzip bk hbk)))) (fun _ _ => trivial) (fun _ => trivial)
  | log a ih =>
    intro hl h
    exact each_unary (f := .log) rfl (ih (each_sub hl (subG_unary (f := .log) rfl (selfG a)))
      (each_sub h (subG_unary (f := .log) rfl (selfG a)))) trivial

variable [ConstCoords K]

/-- **QI-RB v2 (`rebase_germ`), proved.** -/
theorem rebase_germ_proof (w : RebaseW K) (k : ExprK K) (hco : coordsIn w k = true) (rc : RepCertK)
    (o : RepOutK K) (h : repOfK (chkQ w) rc = .ok o) (hz : idsZero w (chkQ w) o = true)
    (L : ExprK K → ℂ → ℂ) (hk : KHypsκ κ k z₀ L D) :
    ∃ (L' : ExprK K → ℂ → ℂ), KHypsκ κ (rebase w k) z₀ L' D ∧ ∀ᶠ z in 𝓝 z₀,
      cvalκ κ L' (rebase w k) z = cvalκ κ L k z := by
  have G := kbridgeκ_sub κ z₀ L D k hk
  -- every subterm of `k` is defined, with nonvanishing inverted arguments
  have hDk : Each (LOK κ z₀ D) k := (defined_iffQ κ z₀ D k).1 (G k (selfG k)).1
  have hNk : Each (NZ κ z₀ D) k := by
    intro t ht
    cases t with
    | inv a =>
      obtain ⟨-, hF, e⟩ := G a (subG_trans (subG_unary (f := .inv) rfl (selfG a)) ht)
      exact ⟨_, hF, e, hk.hnz a (List.mem_filterMap.2 ⟨.inv a, ht, rfl⟩)⟩
    | zpow a j =>
      intro hj
      obtain ⟨-, hF, e⟩ := G a (subG_trans (subG_unary (f := (.zpow · j)) rfl (selfG a)) ht)
      exact ⟨_, hF, e, hk.hnz a (List.mem_filterMap.2 ⟨.zpow a j, ht, by simp [hj]⟩)⟩
    | _ => trivial
  -- the listed arguments: `exp` arguments of `k`
  have hco' : ∀ am ∈ w.coords, ExprK.exp am.1 ∈ k.subterms := by
    intro am ham
    have := List.all_eq_true.1 hco am ham
    simpa using this
  have hArg : ∀ am ∈ w.coords, am.1 ∈ k.subterms := fun am ham =>
    subG_trans (subG_unary (f := .exp) rfl (selfG _)) (hco' am ham)
  have hArgA : ∀ am ∈ w.coords, evQ κ z₀ D am.1 ∈ D.A := fun am ham => hDk _ (hco' am ham)
  -- the basis
  have hbas : ∀ b ∈ basW w, ∃ n : List ℤ, b = cf ((w.coords.map (·.1)).zip n) := by
    intro b hb
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb
    exact ⟨n, rfl⟩
  have hzipArg : ∀ n : List ℤ, ∀ an ∈ (w.coords.map (·.1)).zip n, ∃ am ∈ w.coords, am.1 = an.1 := by
    intro n an han
    obtain ⟨am, ham, e⟩ := List.mem_map.1 (List.of_mem_zip han).1
    exact ⟨am, ham, e⟩
  have hA : ∀ b ∈ basW w, evQ κ z₀ D b ∈ D.A := by
    intro b hb
    obtain ⟨n, rfl⟩ := hbas b hb
    exact evQ_cf_mem κ z₀ D _ fun an han => by
      obtain ⟨am, ham, e⟩ := hzipArg n an han; rw [← e]; exact hArgA am ham
  have hD : ∀ b ∈ basW w, Each (LOK κ z₀ D) b := by
    intro b hb
    obtain ⟨n, rfl⟩ := hbas b hb
    exact each_cf _ (fun an han => by
      obtain ⟨am, ham, e⟩ := hzipArg n an han; rw [← e]; exact each_sub hDk (hArg am ham))
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
  have hNb : ∀ b ∈ basW w, Each (NZ κ z₀ D) b := by
    intro b hb
    obtain ⟨n, rfl⟩ := hbas b hb
    exact each_cf _ (fun an han => by
      obtain ⟨am, ham, e⟩ := hzipArg n an han; rw [← e]; exact each_sub hNk (hArg am ham))
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
  -- the identities, from the tower built from `chkQ w`
  have hlin : ∀ m, Each (LOK κ z₀ D) (linW w m) := fun m =>
    each_cf _ (fun bk hbk => hD _ (List.of_mem_zip hbk).1) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ => trivial)
  have hDc : Each (LOK κ z₀ D) (chkQ w) := by
    refine each_foldr_add _ (fun d hd => ?_) (fun _ _ => trivial) (fun _ => trivial)
    obtain ⟨am, ham, rfl⟩ := List.mem_map.1 hd
    exact each_add (each_sub hDk (hArg am ham)) (each_unary (f := .neg) rfl (hlin am.2) trivial) trivial
  obtain ⟨-, -, hrep⟩ := repOfK_sound (L := M z₀) (chkQ w) rc o h
  obtain ⟨φ, ⟨-, -, -, hvals⟩, -⟩ := hrep ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) (X_deriv z₀)
    ((defined_iffQ κ z₀ D _).2 hDc)
  have hid : ∀ am ∈ w.coords, evQ κ z₀ D am.1 = evQ κ z₀ D (linW w am.2) := by
    intro am ham
    have hd : ExprK.add am.1 (.neg (linW w am.2)) ∈ idsW w := List.mem_map.2 ⟨am, ham, rfl⟩
    have hz1 := List.all_eq_true.1 hz _ hd
    have hl : o.vals.lookup ((chkQ w).subterms.idxOf (.add am.1 (.neg (linW w am.2)))) = some 0 := by
      simpa using hz1
    have hv := hvals _ (lookup_mem' hl)
    have hmem : ExprK.add am.1 (.neg (linW w am.2)) ∈ (chkQ w).subterms := mem_foldr_add hd
    have hg : (chkQ w).subterms.getD ((chkQ w).subterms.idxOf (.add am.1 (.neg (linW w am.2)))) .x =
        .add am.1 (.neg (linW w am.2)) := getD_of_getElem?K (getElem?_posOf hmem)
    dsimp only at hv
    rw [hg, map_zero] at hv
    have h0 : evQ κ z₀ D am.1 + -evQ κ z₀ D (linW w am.2) = 0 := hv.symm
    linear_combination h0
  -- rebasing preserves definedness, the value and nonvanishing; the canonical branches then meet `KHypsκ`
  obtain ⟨hDr, her⟩ := rebase_eval κ z₀ D w hA hD hid k hDk
  have hNr := rebase_nz κ z₀ D w hA hD hNb hid k hDk hNk
  obtain ⟨hkr, R⟩ := khyps_of_each κ z₀ D (rebase w k) hDr hNr
  refine ⟨Lc κ z₀ D, hkr, ?_⟩
  obtain ⟨hF', e'⟩ := R _ (selfG _)
  obtain ⟨-, hF, e⟩ := G k (selfG k)
  exact eq_nhds_of_mk hF' hF (e'.symm.trans (her.trans e))

end

end RB4

/-! ## QI-RB -/

section RB

open Filter Topology
open Risch Risch.M2I Risch.Analytic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- **QI-RB (v2).** A passing rebasing witness does not change the reading: if every listed argument is an `exp`
argument of `k` and every identity is `0` in the tower built from `chkQ w`, then under `KHypsκ` for `k` some branches
meet `KHypsκ` for `rebase w k`, with the same germ (any witness: rule 9c). -/
theorem rebase_germ (w : RebaseW K) (k : ExprK K) (hco : coordsIn w k = true) (rc : RepCertK) (o : RepOutK K)
    (h : repOfK (chkQ w) rc = .ok o) (hz : idsZero w (chkQ w) o = true)
    (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsκ κ k z₀ L D) :
    ∃ (L' : ExprK K → ℂ → ℂ), KHypsκ κ (rebase w k) z₀ L' D ∧ ∀ᶠ z in 𝓝 z₀,
      cvalκ κ L' (rebase w k) z = cvalκ κ L k z :=
  rebase_germ_proof κ z₀ D w k hco rc o h hz L hk

end RB

end Risch.Analytic.QI

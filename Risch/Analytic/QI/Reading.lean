import Risch.Analytic.Branch
import Risch.Analytic.Complex
import Risch.BuildK.Expr

/-!
# ADR 0076 Q1: the reading with the embedding as a parameter (QI-D6, QI-KB, QI-CJ)

Signed off (ADR 0076 §2; texts as in the frozen draft v2, `notes/research/analytic-model/adr68/qi/Draft.lean`):

* **QI-D6** `cvalκ`, `cvalP`, `LprinK`, `KHypsκ`: AC-1's ℚ(i) reading (`cvalL`, `KHypsK`) with the embedding `κ` as a
  parameter; `cvalκ_σC` is the bridge to AC-1's texts.
* **QI-KB** `kbridgeκ`: AC-1's A4-K for any `κ` (proved here without `CharZero`).
* **QI-CJ** `cvalκ_conj`: the conjugate embedding, with conjugated branches, gives the conjugate reading. Shared with
  GC. Specific to conjugate embeddings: for `ℚ(√2)` the other embedding changes the integrand, so a reading there
  must fix the user's root.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Risch.Analytic.QI

open Filter Topology
open Risch Risch.M2I Risch.Analytic Risch.Trig
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K]

/-- **QI-D6.** AC-1's `cvalL` with the constants read by `κ` (any embedding). -/
def cvalκ (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) : ExprK K → ℂ → ℂ
  | .x => fun z => z
  | .cst c => fun _ => κ c
  | .add a b => fun z => cvalκ κ L a z + cvalκ κ L b z
  | .mul a b => fun z => cvalκ κ L a z * cvalκ κ L b z
  | .neg a => fun z => -cvalκ κ L a z
  | .inv a => fun z => (cvalκ κ L a z)⁻¹
  | .zpow a k => fun z => cvalκ κ L a z ^ k
  | .exp a => fun z => Complex.exp (cvalκ κ L a z)
  | .log a => L a

/-- **QI-D6.** The principal reading. -/
def cvalP (κ : K →+* ℂ) : ExprK K → ℂ → ℂ
  | .x => fun z => z
  | .cst c => fun _ => κ c
  | .add a b => fun z => cvalP κ a z + cvalP κ b z
  | .mul a b => fun z => cvalP κ a z * cvalP κ b z
  | .neg a => fun z => -cvalP κ a z
  | .inv a => fun z => (cvalP κ a z)⁻¹
  | .zpow a k => fun z => cvalP κ a z ^ k
  | .exp a => fun z => Complex.exp (cvalP κ a z)
  | .log a => fun z => Complex.log (cvalP κ a z)

/-- **QI-D6.** The principal branches. -/
def LprinK (κ : K →+* ℂ) : ExprK K → ℂ → ℂ := fun a z => Complex.log (cvalP κ a z)

/-- **QI-D6.** AC-1's `KHypsK` with `cvalκ κ`. -/
structure KHypsκ (κ : K →+* ℂ) (e : ExprK K) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) : Prop where
  hL : ∀ a, ExprK.log a ∈ e.subterms →
    AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalκ κ L a z
  hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalκ κ L a z₀ ≠ 0
  hexp : ∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalκ κ L a) z₀,
    mk z₀ (cvalκ κ L a) h.meromorphicAt ∈ D.A
  hlogA : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
    mk z₀ (L a) h.meromorphicAt ∈ D.A

/-- The bridge to AC-1's texts: at `κ = σC` the reading is `cvalL`. -/
theorem cvalκ_σC (L : ExprK QI → ℂ → ℂ) : cvalκ σC L = cvalL L := by
  funext e; induction e <;> simp_all [cvalκ, cvalL]

/-! ## QI-KB -/

theorem mem_insG {s e : ExprK K} {acc : List (ExprK K)} : s ∈ ExprK.ins e acc ↔ s ∈ acc ∨ s = e := by
  unfold ExprK.ins; split_ifs with h
  · exact ⟨Or.inl, fun h' => h'.elim id (fun h'' => h'' ▸ h)⟩
  · simp

theorem mem_postG {s : ExprK K} (e : ExprK K) :
    ∀ acc : List (ExprK K), s ∈ e.post acc ↔ s ∈ acc ∨ s ∈ e.allSub := by
  induction e with
  | x => intro acc; simp [ExprK.post, ExprK.allSub, mem_insG]
  | cst c => intro acc; simp [ExprK.post, ExprK.allSub, mem_insG]
  | add a b iha ihb => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ihb, iha, List.mem_append, List.mem_singleton]; tauto
  | mul a b iha ihb => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ihb, iha, List.mem_append, List.mem_singleton]; tauto
  | neg a ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto
  | inv a ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto
  | zpow a k ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto
  | exp a ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto
  | log a ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto

theorem mem_subtermsG {s e : ExprK K} : s ∈ e.subterms ↔ s ∈ e.allSub := by
  rw [ExprK.subterms, mem_postG]; simp

theorem mem_allSub_selfG (e : ExprK K) : e ∈ e.allSub := by
  cases e <;> simp [ExprK.allSub]

theorem allSub_transG {s e' : ExprK K} (hs : s ∈ e'.allSub) : ∀ {e : ExprK K}, e' ∈ e.allSub → s ∈ e.allSub
  | .x, h | .cst _, h => by simp [ExprK.allSub] at h; subst h; exact hs
  | .add a b, h | .mul a b, h => by
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with (h | h) | rfl
    · exact .inl (.inl (allSub_transG hs h))
    · exact .inl (.inr (allSub_transG hs h))
    · simpa only [ExprK.allSub, List.mem_append, List.mem_singleton] using hs
  | .neg a, h | .inv a, h | .zpow a _, h | .exp a, h | .log a, h => by
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact .inl (allSub_transG hs h)
    · simpa only [ExprK.allSub, List.mem_append, List.mem_singleton] using hs

theorem subG_trans {s a e : ExprK K} (hs : s ∈ a.subterms) (ha : a ∈ e.subterms) : s ∈ e.subterms := by
  rw [mem_subtermsG] at *
  exact allSub_transG hs ha
theorem selfG (e : ExprK K) : e ∈ e.subterms := mem_subtermsG.2 (mem_allSub_selfG e)
theorem subG_add_left {s a b : ExprK K} (h : s ∈ a.subterms) : s ∈ (ExprK.add a b).subterms := by
  rw [mem_subtermsG] at *; simp only [ExprK.allSub, List.mem_append]; exact .inl (.inl h)
theorem subG_add_right {s a b : ExprK K} (h : s ∈ b.subterms) : s ∈ (ExprK.add a b).subterms := by
  rw [mem_subtermsG] at *; simp only [ExprK.allSub, List.mem_append]; exact .inl (.inr h)
theorem subG_mul_left {s a b : ExprK K} (h : s ∈ a.subterms) : s ∈ (ExprK.mul a b).subterms := by
  rw [mem_subtermsG] at *; simp only [ExprK.allSub, List.mem_append]; exact .inl (.inl h)
theorem subG_mul_right {s a b : ExprK K} (h : s ∈ b.subterms) : s ∈ (ExprK.mul a b).subterms := by
  rw [mem_subtermsG] at *; simp only [ExprK.allSub, List.mem_append]; exact .inl (.inr h)
theorem subG_unary {s a : ExprK K} {f : ExprK K → ExprK K} (hf : (f a).allSub = a.allSub ++ [f a])
    (h : s ∈ a.subterms) : s ∈ (f a).subterms := by
  rw [mem_subtermsG] at *; rw [hf]; exact List.mem_append_left _ h

/-- What `kbridgeκ` proves of a subterm. -/
def GoodLκ (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (s : ExprK K) : Prop :=
  s.Defined ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalκ κ L s) z₀,
    s.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) = mk z₀ (cvalκ κ L s) hF.meromorphicAt

/-- `kbridgeκ` for every subterm (the induction). -/
theorem kbridgeκ_sub (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK K)
    (hk : KHypsκ κ e z₀ L D) : ∀ s, s ∈ e.subterms → GoodLκ κ z₀ L D s := by
  obtain ⟨hL, hnz, hexp, hlogA⟩ := hk
  intro s
  induction s with
  | x => intro _; exact ⟨trivial, analyticAt_id, rfl⟩
  | cst c => intro _; exact ⟨trivial, analyticAt_const, rfl⟩
  | add a b iha ihb =>
    intro hs
    obtain ⟨da, ha, ea⟩ := iha (subG_trans (subG_add_left (selfG a)) hs)
    obtain ⟨db, hb, eb⟩ := ihb (subG_trans (subG_add_right (selfG b)) hs)
    exact ⟨⟨da, db⟩, ha.add hb, by simp only [ExprK.eval, ea, eb, mk_add]; rfl⟩
  | mul a b iha ihb =>
    intro hs
    obtain ⟨da, ha, ea⟩ := iha (subG_trans (subG_mul_left (selfG a)) hs)
    obtain ⟨db, hb, eb⟩ := ihb (subG_trans (subG_mul_right (selfG b)) hs)
    exact ⟨⟨da, db⟩, ha.mul hb, by simp only [ExprK.eval, ea, eb, mk_mul]; rfl⟩
  | neg a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := .neg) rfl (selfG a)) hs)
    exact ⟨da, ha.neg, by simp only [ExprK.eval, ea, mk_neg]; rfl⟩
  | inv a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := .inv) rfl (selfG a)) hs)
    have h0 : cvalκ κ L a z₀ ≠ 0 := hnz a (List.mem_filterMap.2 ⟨.inv a, hs, rfl⟩)
    refine ⟨⟨da, ?_⟩, ha.inv h0, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha h0
    · simp only [ExprK.eval, ea]; exact mk_inv _ ha h0
  | zpow a k ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := (.zpow · k)) rfl (selfG a)) hs)
    have hk : 0 ≤ k ∨ cvalκ κ L a z₀ ≠ 0 := by
      by_cases hk : k < 0
      · exact .inr (hnz a (List.mem_filterMap.2 ⟨.zpow a k, hs, by simp [hk]⟩))
      · exact .inl (by omega)
    obtain ⟨hFk, ek⟩ := mk_zpowC ha k hk
    refine ⟨⟨da, fun hk' => ?_⟩, hFk, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha (hk.resolve_left (by omega))
    · simp only [ExprK.eval, ea]; exact ek
  | exp a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := .exp) rfl (selfG a)) hs)
    have hmem := hexp a hs ha
    refine ⟨⟨da, ?_⟩, ha.cexp, ?_⟩
    · show a.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∈ D.A
      rw [ea]; exact hmem
    · show expAn z₀ (a.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀)) = _
      rw [ea, expAn_mk ha]; rfl
  | log a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := .log) rfl (selfG a)) hs)
    obtain ⟨hLa, hEL⟩ := hL a hs
    have hmem := hlogA a hs hLa
    obtain ⟨hP, hLg⟩ := D.Lg_mk hLa hmem
    have heq : mk z₀ (Complex.exp ∘ L a) hLa.cexp.meromorphicAt =
        mk z₀ (cvalκ κ L a) ha.meromorphicAt :=
      (mk_eq_mk _ _ _).2 (by filter_upwards [nhdsWithin_le_nhds hEL] with z hz; exact hz)
    refine ⟨⟨da, ?_⟩, hLa, ?_⟩
    · show a.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∈ D.P
      rw [ea, ← heq]; exact hP
    · show D.Lg (a.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀)) = _
      rw [ea, ← heq, hLg]; rfl

/-- **QI-KB.** AC-1's `kbridge` (A4-K) with the embedding as a parameter: any `κ`, any `e`, any `z₀`, any branches. -/
theorem kbridgeκ (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK K)
    (hk : KHypsκ κ e z₀ L D) :
    e.Defined ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalκ κ L e) z₀,
      e.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) = mk z₀ (cvalκ κ L e) hF.meromorphicAt :=
  kbridgeκ_sub κ z₀ L D e hk e (selfG e)

/-! ## QI-CJ -/

/-- **QI-CJ.** The reading through the conjugate embedding, with conjugated branches, is the conjugate reading
(any `e`, any branches). Shared: GC reuses it. Specific to conjugate embeddings (design v2: for `ℚ(√2)` the other
embedding changes the integrand). -/
theorem cvalκ_conj [CharZero K] (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (e : ExprK K) (z : ℂ) :
    cvalκ ((starRingEnd ℂ).comp κ) (fun a z => (starRingEnd ℂ) (L a ((starRingEnd ℂ) z))) e z =
      (starRingEnd ℂ) (cvalκ κ L e ((starRingEnd ℂ) z)) := by
  induction e generalizing z with
  | x => simp [cvalκ]
  | cst c => simp [cvalκ]
  | add a b iha ihb => simp [cvalκ, iha, ihb]
  | mul a b iha ihb => simp [cvalκ, iha, ihb]
  | neg a ih => simp [cvalκ, ih]
  | inv a ih => simp [cvalκ, ih]
  | zpow a k ih => simp [cvalκ, ih]
  | exp a ih => simp [cvalκ, ih, ← Complex.exp_conj]
  | log a ih => simp [cvalκ]

end Risch.Analytic.QI

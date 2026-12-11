import Risch.TB.NL.RXRw

/-!
# ADR 0063 step 2: one checker visit keeps the exact realization

With the ledger empty (`combA = 0`, `combB = 1`), every recorded shift `0`, pass 1's exp generators
(`d = 1`, no log combination), log generators with shift `0`, and no witness generator, every visit
keeps `RX` and the zero shifts (`RX.visit`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

theorem combA_nil (σ : List K) (m : List ℤ) : combA σ [] m = 0 := by simp [combA]

theorem combB_nil (σ : List K) (m : List ℤ) : combB σ [] m = 1 := by simp [combB]

theorem foldr_sh_zero : ∀ (l : List (ℤ × K)), (∀ x ∈ l, (x.1 : K) * x.2 = 0) →
    l.foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0 = 0
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldr_cons, h x (List.mem_cons_self ..),
      foldr_sh_zero l fun y hy => h y (List.mem_cons_of_mem _ hy), add_zero]

theorem shK_zero_sh {s : StC K} (hsh : ∀ h ∈ s.sh, h = 0) (k : List ℤ) : s.shK k = 0 :=
  foldr_sh_zero _ fun x hx => by rw [hsh x.2 (List.of_mem_zip hx).2, mul_zero]

theorem shK_zero_k (s : StC K) {k : List ℤ} (hk : ∀ z ∈ k, z = 0) : s.shK k = 0 :=
  foldr_sh_zero _ fun x hx => by rw [hk x.1 (List.of_mem_zip hx).1, Int.cast_zero, zero_mul]

/-- **One visit keeps the exact realization and the zero shifts.** -/
theorem RX.visit (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀))
    {σ : List K} {s s' : StC K} {p : ℕ} {a : AnnC K} (I : RX φ κ'' S e₀ s)
    (hsh : ∀ h ∈ s.sh, h = 0)
    (hv : visitC σ [] (e₀.mapC φ).subterms s p a = .ok s')
    (hgenE : ∀ d c q m, a = .genE d c q m → d = 1 ∧ ∀ z ∈ c, z = 0)
    (hgenL : ∀ h, a = .genL h → h = 0)
    (hW : ∀ u hh, a ≠ .genW u hh)
    (hreg : IsRegularTowerK s'.T) : Nonempty (RX φ κ'' S e₀ s') ∧ ∀ h ∈ s'.sh, h = 0 := by
  have hdn : ∀ {node₀ : ExprK K₀}, e₀.subterms[p]? = some node₀ → node₀.Defined κ'' S (X z₀) :=
    fun hn₀ => defined_of_mem hdef (List.mem_of_getElem? hn₀)
  have hpush : ∀ {st : StepK K s.n} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} {h : K}, h = 0 →
      ∀ x ∈ (s.push st p h f).sh, x = 0 := by
    intro st f h h0 x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsh x hx
    · rw [List.mem_singleton.mp hx, h0]
  obtain ⟨-, hV⟩ := visitC_ok hW hv
  cases hV with
  | x hn => exact ⟨I.visit_plain (σ := σ) (L := []) hι hdef (.x hn), hsh⟩
  | cst c hn => exact ⟨I.visit_plain (σ := σ) (L := []) hι hdef (.cst c hn), hsh⟩
  | add b c vb vc hn hb hc =>
    exact ⟨I.visit_plain (σ := σ) (L := []) hι hdef (.add b c vb vc hn hb hc), hsh⟩
  | mul b c vb vc hn hb hc =>
    exact ⟨I.visit_plain (σ := σ) (L := []) hι hdef (.mul b c vb vc hn hb hc), hsh⟩
  | neg b vb hn hb => exact ⟨I.visit_plain (σ := σ) (L := []) hι hdef (.neg b vb hn hb), hsh⟩
  | inv b vb hn hb h0 => exact ⟨I.visit_plain (σ := σ) (L := []) hι hdef (.inv b vb hn hb h0), hsh⟩
  | zpow b z vb hn hb h0 =>
    exact ⟨I.visit_plain (σ := σ) (L := []) hι hdef (.zpow b z vb hn hb h0), hsh⟩
  | genL b vb hv0 hh hn hb =>
    have hh0 := hgenL hh rfl
    subst hh0
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    exact ⟨I.visit_genL hι hn₀ (hdn hn₀).2 hv0 hb hreg, hpush rfl⟩
  | genE b vb d c q m hn hb hd _ hq =>
    obtain ⟨rfl, hc⟩ := hgenE d c q m rfl
    have hq0 : q = 0 := by rw [combA_nil, shK_zero_k s hc, sub_zero] at hq; exact hq
    subst hq0
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    rw [combB_nil] at hreg ⊢
    exact ⟨I.visit_genE hι hn₀ (hdn hn₀).2 hc hb hreg, hpush rfl⟩
  | rwE b vb k m q hn hb _ hvb hq =>
    have hq0 : q = 0 := by rw [combA_nil, shK_zero_sh hsh, add_zero] at hq; exact hq
    subst hq0
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    rw [combB_nil]
    exact ⟨⟨I.set p _ (by rw [getD_of_getElem?K hn₀]; exact I.act_rwE hι (hdn hn₀).2 h₁ hvb)⟩, hsh⟩
  | rwL b vb N k m hn hb hv0 hN _ hpow =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    rw [combB_nil] at hpow
    rw [combA_nil, shK_zero_sh hsh, sub_zero, zero_div]
    exact ⟨⟨I.set p _ (by rw [getD_of_getElem?K hn₀]; exact I.act_rwL hι (hdn hn₀).2 h₁ hN hpow)⟩,
      hsh⟩

end Risch.TB.NL

import Risch.TB.Real4

/-!
# ADR 0063 step 2: the exact realization invariant

On a run whose pass 1 keeps an empty ledger and pushes no witness generator (ADR 0063 §9.7), every
visited value is the lift of a `K₀` value whose realization is the subterm's actual value, exactly
(`RX`): no `sfShape` classes are needed. Every generator's `θ` and radical are realized in `cS`'s
`A` and `P` with `E(θ) = radical`, so exp and log rewrites are exact identities. This file: the invariant and the plain visits.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

/-- The exact value relation: `v` is the lift of `v₀`, realized as the subterm's actual value. -/
def ActX (φ : K₀ →+* K) (κ'' : K₀ →+* M z₀) (S : ExpLog (M z₀)) (e : ExprK K₀) {n : ℕ}
    (φ₀ : LvlK K₀ n →+* M z₀) (v : LvlK K n) : Prop :=
  ∃ v₀, v = LvlK.mapRH φ n v₀ ∧ e.eval κ'' S (X z₀) = φ₀ v₀

/-- **The exact realization invariant** at a checker state. -/
structure RX (φ : K₀ →+* K) (κ'' : K₀ →+* M z₀) (S : ExpLog (M z₀)) (e₀ : ExprK K₀) (s : StC K) where
  T₀ : TowerK K₀ s.n
  φ₀ : LvlK K₀ s.n →+* M z₀
  lift : TLift φ T₀ s.T
  /-- The lift is exact on the generators' `θ` and radicals (no constant offsets). -/
  hθl : ∀ j, s.T.theta j = LvlK.mapRH φ s.n (T₀.theta j)
  hrl : ∀ j, s.T.rad j = LvlK.mapRH φ s.n (T₀.rad j)
  hD : ∀ a, φ₀ (T₀.D a) = (φ₀ a)′
  hx : φ₀ (LvlK.x s.n) = X z₀
  hc : ∀ c, φ₀ (LvlK.cst s.n c) = κ'' c
  hval : ∀ pv ∈ s.val, ActX φ κ'' S (e₀.subterms.getD pv.1 .x) φ₀ pv.2
  hrad : ∀ j, φ₀ (T₀.rad j) ∈ Fv κ'' S e₀ s
  /-- Every generator's `θ` is realized in `A`, its radical in `P`, and `E(θ) = radical`. -/
  hthr : ∀ j, φ₀ (T₀.theta j) ∈ S.A ∧ φ₀ (T₀.rad j) ∈ S.P ∧ S.E (φ₀ (T₀.theta j)) = φ₀ (T₀.rad j)

theorem ActX.mem_Ev {e : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {v : LvlK K n}
    (h : ActX φ κ'' S e φ₀ v) : e.eval κ'' S (X z₀) ∈ Ev φ₀ := by
  obtain ⟨v₀, -, he⟩ := h; rw [he]; exact R3.mem_Ev φ₀ v₀

/-- Setting a position keeps the invariant. -/
def RX.set {s : StC K} (I : RX φ κ'' S e₀ s) (p : ℕ) (v : LvlK K s.n)
    (hv : ActX φ κ'' S (e₀.subterms.getD p .x) I.φ₀ v) : RX φ κ'' S e₀ (s.set p v) where
  T₀ := I.T₀
  φ₀ := I.φ₀
  lift := I.lift
  hθl := I.hθl
  hrl := I.hrl
  hD := I.hD
  hx := I.hx
  hc := I.hc
  hval := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · exact I.hval pv hpv
    · cases hpv with
      | head => exact hv
      | tail _ h => cases h
  hrad := fun j => (Fv_mono (s := s) (s' := s.set p v)
    (fun pv hpv => ⟨pv, List.mem_append_left _ hpv, rfl⟩)) (I.hrad j)
  hthr := I.hthr

/-- A visited child's exact relation and its membership in `F_p`. -/
theorem RX.child (hι : Function.Injective φ) {s : StC K} (I : RX φ κ'' S e₀ s) {p : ℕ}
    {node₀ b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some node₀) (hc : b₀ ∈ node₀.children)
    {vb : LvlK K s.n} (hb : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some vb) :
    ActX φ κ'' S b₀ I.φ₀ vb ∧ b₀.eval κ'' S (X z₀) ∈ Fv κ'' S e₀ s := by
  have hmem := StC.mem_val_of_get hb
  have e := getD_child (φ := φ) hι hn₀ hc
  refine ⟨?_, ?_⟩
  · have := I.hval _ hmem; simp only at this; rwa [e] at this
  · have := mem_Fv (κ'' := κ'') (S := S) (e₀ := e₀) hmem; simp only at this; rwa [e] at this

/-- **The plain visits keep the exact invariant.** -/
theorem RX.visit_plain (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀))
    {σ : List K} {L : List (LedgerE K)} {s s' : StC K} {p : ℕ} (I : RX φ κ'' S e₀ s)
    (hV : VisitedC σ L (e₀.mapC φ).subterms s p .plain s') : Nonempty (RX φ κ'' S e₀ s') := by
  have hdn : ∀ {node₀ : ExprK K₀}, e₀.subterms[p]? = some node₀ → node₀.Defined κ'' S (X z₀) :=
    fun hn₀ => defined_of_mem hdef (List.mem_of_getElem? hn₀)
  cases hV with
  | x hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    refine ⟨I.set p _ ?_⟩; rw [getD_of_getElem?K hn₀]
    exact ⟨LvlK.x s.n, (mapRH_x s.n).symm, I.hx.symm⟩
  | cst c hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i c₀
    subst he
    refine ⟨I.set p _ ?_⟩; rw [getD_of_getElem?K hn₀]
    exact ⟨LvlK.cst s.n c₀, (mapRH_cst φ s.n c₀).symm, (I.hc c₀).symm⟩
  | add b c vb vc hn hb hc =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ c₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨u₀, rfl, eu⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨⟨w₀, rfl, ew⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hc
    refine ⟨I.set p _ ?_⟩; rw [getD_of_getElem?K hn₀]
    exact ⟨u₀ + w₀, by rw [map_add], by simp only [ExprK.eval, eu, ew, map_add]⟩
  | mul b c vb vc hn hb hc =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ c₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨u₀, rfl, eu⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨⟨w₀, rfl, ew⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hc
    refine ⟨I.set p _ ?_⟩; rw [getD_of_getElem?K hn₀]
    exact ⟨u₀ * w₀, by rw [map_mul], by simp only [ExprK.eval, eu, ew, map_mul]⟩
  | neg b vb hn hb =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨⟨u₀, rfl, eu⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    refine ⟨I.set p _ ?_⟩; rw [getD_of_getElem?K hn₀]
    exact ⟨-u₀, by rw [map_neg], by simp only [ExprK.eval, eu, map_neg]⟩
  | inv b vb hn hb _ =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨⟨u₀, rfl, eu⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    refine ⟨I.set p _ ?_⟩; rw [getD_of_getElem?K hn₀]
    exact ⟨u₀⁻¹, by rw [map_inv₀], by simp only [ExprK.eval, eu, map_inv₀]⟩
  | zpow b z vb hn hb _ =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ z'
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨u₀, rfl, eu⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    refine ⟨I.set p _ ?_⟩; rw [getD_of_getElem?K hn₀]
    exact ⟨u₀ ^ z, by rw [map_zpow₀], by simp only [ExprK.eval, eu, map_zpow₀]⟩

section ExpLogAlg

variable {L : Type} [Field L] [Differential L] (S' : ExpLog L)

theorem E_zsmul {a : L} (ha : a ∈ S'.A) : ∀ k : ℤ, S'.E (k • a) = S'.E a ^ k := by
  have hn : ∀ m : ℕ, S'.E ((m : ℤ) • a) = S'.E a ^ (m : ℤ) := by
    intro m
    induction m with
    | zero => simp [S'.E_zero]
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, S'.E_add _ (S'.A.zsmul_mem ha _) _ ha, ih, zpow_add₀
        (S'.P_ne_zero _ (S'.E_mem _ ha)), zpow_one]
  intro k
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact hn m
  · have h0 : S'.E ((m : ℤ) • a) * S'.E (-((m : ℤ) • a)) = 1 := by
      rw [← S'.E_add _ (S'.A.zsmul_mem ha _) _ (S'.A.neg_mem (S'.A.zsmul_mem ha _)), add_neg_cancel,
        S'.E_zero]
    rw [neg_smul, zpow_neg, ← hn m]
    exact eq_inv_of_mul_eq_one_right h0

theorem E_zsum {ι : Type*} (s : Finset ι) (k : ι → ℤ) (a : ι → L) (ha : ∀ i ∈ s, a i ∈ S'.A) :
    S'.E (∑ i ∈ s, k i • a i) = ∏ i ∈ s, S'.E (a i) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S'.E_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj,
      S'.E_add _ (S'.A.zsmul_mem (ha j (Finset.mem_insert_self _ _)) _) _
        (S'.A.sum_mem fun i hi => S'.A.zsmul_mem (ha i (Finset.mem_insert_of_mem hi)) _),
      E_zsmul S' (ha j (Finset.mem_insert_self _ _)), ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

/-- `Lg` of a product of integer powers of `E`-values. -/
theorem Lg_zprod {ι : Type*} (s : Finset ι) (k : ι → ℤ) (a : ι → L) (ha : ∀ i ∈ s, a i ∈ S'.A) :
    S'.Lg (∏ i ∈ s, S'.E (a i) ^ k i) = ∑ i ∈ s, k i • a i := by
  rw [← E_zsum S' s k a ha, S'.Lg_E _ (S'.A.sum_mem fun i hi => S'.A.zsmul_mem (ha i hi) _)]

/-- `Lg (yᴺ) = N · Lg y` on `P`. -/
theorem Lg_pow {y : L} (hy : y ∈ S'.P) (N : ℕ) : S'.Lg (y ^ N) = (N : ℤ) • S'.Lg y := by
  have hA := S'.Lg_mem y hy
  conv_lhs => rw [← S'.E_Lg y hy]
  rw [← zpow_natCast, ← E_zsmul S' hA, S'.Lg_E _ (S'.A.zsmul_mem hA _)]

end ExpLogAlg

end Risch.TB.NL

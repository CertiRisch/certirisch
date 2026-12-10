import Risch.S2b.FreeLift

/-!
# S2b: ledger independence along a pass (moved from `FreeE`)

Known debt 27, the restart alternative (ADR 0051, 2026-12-09): the general facts of F2's
`FreeE.lean` that the free-ledger lemma keeps after F2's canonical forms are deleted: `ListInd`,
the `spanQS` helpers, a new log symbol outside the span (`sigma_notin_span`), no fractional
coordinate on a log entry (`frac_not_log`, by F1), and the log rewrite's new entry.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF

section Ind

variable {K : Type} [Field K] [CharZero K]

/-- **Independence of a list of exponents** (set form, closed under appends). -/
def ListInd (as : List K) : Prop := as.Nodup ∧ LinearIndepOn ℚ id {x | x ∈ as}

theorem ListInd.nil : ListInd ([] : List K) := ⟨List.nodup_nil, by simp⟩

theorem ListInd.snoc {as : List K} (h : ListInd as) {x : K}
    (hx : x ∉ Submodule.span ℚ {y | y ∈ as}) : ListInd (as ++ [x]) := by
  have hxm : x ∉ {y | y ∈ as} := fun hm => hx (Submodule.subset_span hm)
  refine ⟨List.nodup_append.2 ⟨h.1, List.nodup_singleton _, fun a ha b hb hab => ?_⟩, ?_⟩
  · simp at hb; subst hb; exact hxm (hab ▸ ha)
  · have hset : {y | y ∈ as ++ [x]} = insert x {y | y ∈ as} := by ext y; simp [or_comm]
    rw [hset]
    exact h.2.id_insert hx

/-- **`ListInd` gives `LedgerFree`'s form**: a `ℚ`-relation among the entries is trivial. -/
theorem ListInd.sum_eq_zero {as : List K} (h : ListInd as) (r : Fin as.length → ℚ)
    (hr : ∑ i, (r i : K) * as.get i = 0) : r = 0 := by
  have hli : LinearIndependent ℚ (fun i : Fin as.length => as.get i) := by
    have h2 : LinearIndependent ℚ (fun x : {y | y ∈ as} => (x : K)) := h.2
    have := h2.comp (fun i : Fin as.length => (⟨as.get i, List.get_mem _ _⟩ : {y | y ∈ as}))
      (fun i j hij => List.nodup_iff_injective_get.1 h.1 (congrArg Subtype.val hij))
    exact this
  funext i
  exact (Fintype.linearIndependent_iff.1 hli) r (by simpa [Rat.smul_def] using hr) i

/-- Coefficients of the same element are equal. -/
theorem ListInd.coeff_eq {as : List K} (h : ListInd as) (r r' : Fin as.length → ℚ)
    (hr : ∑ i, (r i : K) * as.get i = ∑ i, (r' i : K) * as.get i) : r = r' := by
  have := h.sum_eq_zero (r - r') (by
    simp only [Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hr, sub_self])
  funext i; exact sub_eq_zero.1 (congrFun this i)

end Ind

section Help

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

theorem apply_epos {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') : b'.epos = epos := by
  unfold BSt.apply at h
  cases hv : visitC cf.σ L sub b.s p a with
  | error m => rw [hv] at h; cases h
  | ok s' => rw [hv] at h; cases h; rfl

theorem spanQS_cst_some {as : List K} {Q : K} {rr : Fin as.length → ℚ}
    (h : spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) = some rr) :
    ∑ j, (rr j : K) * as.get j = Q := by
  have hspec := (spanQS_spec _ _).1 _ h
  rw [combQK_cst] at hspec
  exact RingHom.injective (LvlK.cst (K := K) 0) hspec

theorem spanQS_cst_none {as : List K} {Q : K}
    (h : spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) = none) :
    Q ∉ Submodule.span ℚ {x | x ∈ as} := by
  intro hm
  have hset : Set.range (fun j : Fin as.length => as.get j) = {x | x ∈ as} := by
    ext y; simp [List.mem_iff_get]
  rw [← hset, Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  refine (spanQS_spec _ _).2 h c ?_
  rw [combQK_cst, ← hc]
  simp [Rat.smul_def]

theorem filter_den_nil {n : ℕ} {r : Fin n → ℚ}
    (h : ¬((List.finRange n).filter fun j => (r j).den ≠ 1) ≠ []) : ∀ j, (r j).den = 1 := by
  intro j
  by_contra hj
  apply h
  intro h0
  have : j ∈ (List.finRange n).filter fun j => (r j).den ≠ 1 := by simp [hj]
  rw [h0] at this; cases this

end Help

section FQI

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

/-- **A new log symbol is outside the ledger's span.** -/
theorem sigma_notin_span {L : List (LedgerE KJ)} (hD : LedI (liftHom k J) L)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlt : L.length < J) :
    FQ.fvar (k + J) ⟨k + 1 + L.length, by omega⟩ ∉
      Submodule.span ℚ {x | x ∈ L.map (·.a (symsFQ k J))} := by
  set v := k + 1 + L.length
  have hsub : ∀ x ∈ L.map (·.a (symsFQ k J)), x ∈ FQ.otherSub (k + J) v := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    obtain ⟨h1, h2⟩ := hD _ (List.getElem_mem hj)
    cases hel : L[j] with
    | expK i a =>
      obtain ⟨a₀, rfl⟩ := h1 i a hel
      exact lift_mem_otherSub (by omega) a₀
    | logK i c bb ab =>
      have hi := hidx j _ (List.getElem?_eq_getElem hj)
      rw [hel] at hi
      simp only [LedgerE.idx] at hi
      simp only [LedgerE.a]
      rw [h2 i c bb ab hel, one_mul, hi, symsFQ_getD k J _ (by omega)]
      exact Subfield.subset_closure ⟨⟨k + 1 + j, by omega⟩, by simp; omega, rfl⟩
  have key : ∀ x ∈ Submodule.span ℚ {x | x ∈ L.map (·.a (symsFQ k J))}, x ∈ FQ.otherSub (k + J) v := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hsub x hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul q x _ hx => rw [Rat.smul_def]; exact mul_mem (SubfieldClass.ratCast_mem _ q) hx
  exact fun hm => fvar_notMem_otherSub (m := k + J) (v := v) (by omega) (key _ hm)

/-- F1, per coordinate: a fractional coefficient is not on a log entry. -/
theorem frac_not_log {L : List (LedgerE KJ)} {Q : KJ} (hD : LedI (liftHom k J) L)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    (hQι : ∃ Q₀, Q = liftHom k J Q₀) {rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr)
    (j : Fin (L.map (·.a (symsFQ k J))).length) (hj : (rr j).den ≠ 1) :
    ∀ i c bb ab, L.getD j (.expK 0 0) ≠ .logK i c bb ab := by
  intro i c bb ab he
  rw [logCoeff_zero hD hidx hlen hQι hrr j ⟨i, c, bb, ab, he⟩] at hj
  exact hj rfl

end FQI

section LogNew

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- What a log constant's annotation does to the ledger, with its flag (no witness generator). -/
theorem logConstAnn_new {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K}
    (hw : W0.hasW b = false) {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool}
    (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    (isNew = false ∧ L' = b.L) ∨
      (isNew = true ∧ b.L.length < cf.J ∧ ∃ κ0, L' = b.L ++ [LedgerE.logK b.L.length 1 κ0 false]) := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl⟩)
    | (cases h; done)
    | (rename_i hT _; exact absurd (hw.symm.trans (show W0.hasW b = true from hT)) (by decide))
    | skip
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact .inr ⟨rfl, ‹_›, _, rfl⟩

end LogNew

end Risch.S2b

import Risch.S2b.FreeQ

/-!
# ADR 0051 S2b-P2: F2, the exp entries of the ledger

The canonical exp constant `QStar` of an exp position that is not a generator (`expConst_canon`
makes it the builder's constant in every pass), and the canonical greedy list of exp-entry positions
`canonEnt` (a position whose constant is outside the `ℚ`-span of the earlier entries' constants).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF

section Canon

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

open Classical in
/-- **The canonical exp constant** at position `e` (`0` where there is none). -/
noncomputable def QStar (sub : List (ExprK K)) (e : ℕ) : K :=
  match sub.getD e .x with
  | .exp c => if h : ∃ Q : K, canonF c - LvlK.cst 0 Q ∈ Submodule.span ℚ {x | x ∈ canonGen sub e} then
      h.choose else 0
  | _ => 0

/-- **A constant with the canonical property is `QStar`.** -/
theorem QStar_eq {sub : List (ExprK K)} {e : ℕ} {c : ExprK K} (he : sub.getD e .x = .exp c) {Q : K}
    (hQ : canonF c - LvlK.cst 0 Q ∈ Submodule.span ℚ {x | x ∈ canonGen sub e}) : QStar sub e = Q := by
  have hex : ∃ Q : K, canonF c - LvlK.cst 0 Q ∈ Submodule.span ℚ {x | x ∈ canonGen sub e} := ⟨Q, hQ⟩
  simp only [QStar, he, dif_pos hex]
  have hd := sub_mem hQ hex.choose_spec
  rw [sub_sub_sub_cancel_left, ← map_sub] at hd
  exact sub_eq_zero.1 (const_zero_of_span (canonGen_indep sub e) hd)

open Classical in
/-- **The canonical exp-entry positions**, greedily: an exp position that is not a generator and
whose constant is outside the span of the earlier entries' constants. -/
noncomputable def canonEnt (sub : List (ExprK K)) : ℕ → List ℕ
  | 0 => []
  | e + 1 =>
    let E := canonEnt sub e
    if (∃ c, sub.getD e .x = .exp c ∧
        D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub e})) ∧
      QStar sub e ∉ Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ E}) then E ++ [e] else E

theorem canonEnt_succ_in {sub : List (ExprK K)} {e : ℕ}
    (h1 : ∃ c, sub.getD e .x = .exp c ∧ D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub e}))
    (h2 : QStar sub e ∉ Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub e})) :
    canonEnt sub (e + 1) = canonEnt sub e ++ [e] := by
  simp only [canonEnt]; rw [if_pos ⟨h1, h2⟩]

theorem canonEnt_succ_out {sub : List (ExprK K)} {e : ℕ}
    (h : ¬((∃ c, sub.getD e .x = .exp c ∧
        D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub e})) ∧
      QStar sub e ∉ Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub e}))) :
    canonEnt sub (e + 1) = canonEnt sub e := by
  simp only [canonEnt]; rw [if_neg h]

theorem canonEnt_lt (sub : List (ExprK K)) : ∀ (p : ℕ), ∀ e ∈ canonEnt sub p, e < p
  | 0, e, he => by simp [canonEnt] at he
  | p + 1, e, he => by
    simp only [canonEnt] at he
    split_ifs at he
    · rcases List.mem_append.1 he with he | he
      · exact Nat.lt_succ_of_lt (canonEnt_lt sub p e he)
      · simp at he; omega
    · exact Nat.lt_succ_of_lt (canonEnt_lt sub p e he)

theorem canonEnt_nodup (sub : List (ExprK K)) : ∀ (p : ℕ), (canonEnt sub p).Nodup
  | 0 => by simp [canonEnt]
  | p + 1 => by
    simp only [canonEnt]
    split_ifs
    · exact List.nodup_append.2 ⟨canonEnt_nodup sub p, List.nodup_singleton _,
        fun a ha b hb hab => by
          simp at hb; rw [hab, hb] at ha; exact lt_irrefl _ (canonEnt_lt sub _ _ ha)⟩
    · exact canonEnt_nodup sub p

theorem canonEnt_prefix (sub : List (ExprK K)) {p q : ℕ} (h : p ≤ q) :
    canonEnt sub p <+: canonEnt sub q := by
  induction q, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ q _ ih =>
    refine ih.trans ?_
    simp only [canonEnt]
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_rfl

end Canon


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

section View

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **The ledger's exp entries**, with their positions. -/
def expView (L : List (LedgerE K)) (epos : List ℕ) : List (ℕ × K) :=
  (L.zip epos).filterMap fun le => match le.1 with | .expK _ a => some (le.2, a) | _ => none

theorem expView_snoc_exp (L : List (LedgerE K)) (epos : List ℕ) (h : epos.length = L.length)
    (i : ℕ) (a : K) (p : ℕ) :
    expView (L ++ [.expK i a]) (epos ++ [p]) = expView L epos ++ [(p, a)] := by
  simp [expView, List.zip_append h.symm, List.filterMap_append]

theorem expView_snoc_log (L : List (LedgerE K)) (epos : List ℕ) (h : epos.length = L.length)
    (i : ℕ) (c b : K) (ab : Bool) (p : ℕ) :
    expView (L ++ [.logK i c b ab]) (epos ++ [p]) = expView L epos := by
  simp [expView, List.zip_append h.symm, List.filterMap_append]

end View

end Risch.S2b

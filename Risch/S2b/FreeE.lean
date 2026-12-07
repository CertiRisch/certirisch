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

/-- **At an exp step's integral branch the builder's constant is `QStar`**, and the position is
not a generator. -/
theorem step_QStar {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true) {s : StC K} (hreg : IsRegularTowerK s.T)
    (hG : ExpStepsAre s.T (canonGen sub p)) (hsh : ShOK s) (hC : CanonVal sub s) {c : ExprK K}
    (hn : sub[p]? = some (.exp c)) {v : LvlK K s.n} (hg : s.get (posOf sub c) = some v)
    {r : Fin s.n → ℚ} (hr : spanQS s.T.w (s.T.D v) = some r) (hint : ∀ j, (r j).den = 1) {q : K}
    (hq : constOfK (v - combZ (vecOf ((List.finRange s.n).map fun j => (r j).num) s.n) s.T.theta) = some q) :
    q + s.shK ((List.finRange s.n).map fun j => (r j).num) = QStar sub p ∧
      D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub p}) := by
  have hv := exp_child_canon hsub hexp hC hn hg
  subst hv
  exact ⟨(QStar_eq (getD_of_get hn) (expConst_canon hreg hG hsh hr hint hq)).symm,
    dec_some hreg hG hr⟩

end Help

section FQH

variable {k J : ℕ}

/-- **An exp constant written through the ledger lies in the span of its exp entries** (F1: no
coefficient on a log entry). -/
theorem mem_span_expAs {L : List (LedgerE (FQ (k + J)))} (hD : LedI (liftHom k J) L)
    (hidx : ∀ (i : ℕ) (e : LedgerE (FQ (k + J))), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    {Q : FQ (k + J)} (hQ : ∃ Q₀, Q = liftHom k J Q₀) (rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ)
    (hsum : ∑ j, (rr j : FQ (k + J)) * (L.map (·.a (symsFQ k J))).get j = Q) :
    Q ∈ Submodule.span ℚ {a | ∃ i, LedgerE.expK i a ∈ L} := by
  rw [← hsum]
  refine sum_mem fun j _ => ?_
  have hjL : (j : ℕ) < L.length := by simpa using j.isLt
  cases he : L[(j : ℕ)]'hjL with
  | logK i c bb ab =>
    rw [logCoeff_zero' hD hidx hlen hQ rr hsum j ⟨i, c, bb, ab, by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, he]; rfl⟩]
    simp
  | expK i a =>
    have hg : (L.map (·.a (symsFQ k J))).get j = a := by
      rw [List.get_eq_getElem, List.getElem_map]
      simp only [he]; rfl
    rw [hg, ← Rat.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by rw [← he]; exact List.getElem_mem hjL⟩)

end FQH

end Risch.S2b

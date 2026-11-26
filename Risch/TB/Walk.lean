import Risch.TB.Check
import Risch.BuildK.Rep

/-!
# ADR 0055, stage 1: the checker's walk, step by step

What a successful visit of the checker `visitC` is (`VisitedC`, one constructor per accepting
branch other than the witness generators `genW`), induction along the walk, and the positions it
visits (distinct, in range; all of them when there are as many values as subterms). The model is
ADR 0018's `Risch.M2I.Visited` (`Risch/BuildK/Walk.lean`), with the shifts, scales and the ledger
of ADR 0055's certificate.
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open scoped Differential

universe u

set_option linter.unusedSectionVars false

section Walk

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `constOfK` returns only constants. -/
theorem constOfK_spec : ∀ {n : ℕ} {v : LvlK K n} {c : K}, constOfK v = some c → LvlK.cst n c = v
  | 0, v, c, h => by
    simp only [constOfK] at h
    split_ifs at h with h1 h2
    cases h; exact h2
  | n + 1, v, c, h => by
    simp only [constOfK] at h
    split_ifs at h with h1
    split at h
    · split_ifs at h with h2
      cases h; exact h2
    · cases h

theorem StC.mem_val_of_get {s : StC K} {q : ℕ} {w : LvlK K s.n} (h : s.get q = some w) :
    (q, w) ∈ s.val := by
  unfold StC.get at h
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hq := List.find?_some hf
    simp only [decide_eq_true_eq] at hq
    rw [← h, ← hq]
    exact hmem

theorem StC.get_eq_none {s : StC K} {p : ℕ} (h : s.get p = none) : p ∉ s.val.map Prod.fst := by
  intro hp
  obtain ⟨pv, hpv, rfl⟩ := List.mem_map.mp hp
  unfold StC.get at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h pv hpv (by simp)

/-- The value at position `p` of `push`'s new level. -/
def lenOK (s : StC K) (L : List (LedgerE K)) (k m : List ℤ) : Prop :=
  k.length = s.n ∧ m.length ≤ L.length ∧ absEven L m = true

/-- **A successful visit** (other than a witness generator): one of the checker's branches at an
unvisited position. -/
inductive VisitedC (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (s : StC K) (p : ℕ) :
    AnnC K → StC K → Prop
  | x : sub[p]? = some .x → VisitedC σ L sub s p .plain (s.set p (LvlK.x s.n))
  | cst (c : K) : sub[p]? = some (.cst c) → VisitedC σ L sub s p .plain (s.set p (LvlK.cst s.n c))
  | add (b c : ExprK K) (vb vc : LvlK K s.n) : sub[p]? = some (.add b c) →
      s.get (posOf sub b) = some vb → s.get (posOf sub c) = some vc →
      VisitedC σ L sub s p .plain (s.set p (vb + vc))
  | mul (b c : ExprK K) (vb vc : LvlK K s.n) : sub[p]? = some (.mul b c) →
      s.get (posOf sub b) = some vb → s.get (posOf sub c) = some vc →
      VisitedC σ L sub s p .plain (s.set p (vb * vc))
  | neg (b : ExprK K) (vb : LvlK K s.n) : sub[p]? = some (.neg b) →
      s.get (posOf sub b) = some vb → VisitedC σ L sub s p .plain (s.set p (-vb))
  | inv (b : ExprK K) (vb : LvlK K s.n) : sub[p]? = some (.inv b) →
      s.get (posOf sub b) = some vb → vb ≠ 0 → VisitedC σ L sub s p .plain (s.set p vb⁻¹)
  | zpow (b : ExprK K) (z : ℤ) (vb : LvlK K s.n) : sub[p]? = some (.zpow b z) →
      s.get (posOf sub b) = some vb → (z < 0 → vb ≠ 0) → VisitedC σ L sub s p .plain (s.set p (vb ^ z))
  | genL (b : ExprK K) (vb : LvlK K s.n) (hv : vb ≠ 0) (h : K) : sub[p]? = some (.log b) →
      s.get (posOf sub b) = some vb →
      VisitedC σ L sub s p (.genL h) (s.push (.log vb hv) p h (fun t => t - LvlK.cst (s.n + 1) h))
  | genE (b : ExprK K) (vb : LvlK K s.n) (d : ℕ) (c : List ℤ) (q : K) (m : List ℤ) :
      sub[p]? = some (.exp b) → s.get (posOf sub b) = some vb → d ≠ 0 → lenOK s L c m →
      q - s.shK c = combA σ L m →
      VisitedC σ L sub s p (.genE d c q m) (s.push
        (.exp ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK K s.n))) p 0
        (fun t => npowB t d * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad *
          LvlK.cst s.n (combB σ L m))))
  | rwE (b : ExprK K) (vb : LvlK K s.n) (k m : List ℤ) (q : K) : sub[p]? = some (.exp b) →
      s.get (posOf sub b) = some vb → lenOK s L k m →
      vb = combZ (vecOf k s.n) s.T.theta + LvlK.cst s.n q → q + s.shK k = combA σ L m →
      VisitedC σ L sub s p (.rwE k m) (s.set p (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ L m)))
  | rwL (b : ExprK K) (vb : LvlK K s.n) (N : ℕ) (k m : List ℤ) : sub[p]? = some (.log b) →
      s.get (posOf sub b) = some vb → vb ≠ 0 → N ≠ 0 → lenOK s L k m →
      vb ^ N = LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad →
      VisitedC σ L sub s p (.rwL N k m) (s.set p (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta +
        LvlK.cst s.n ((combA σ L m - s.shK k) / (N : K))))

set_option linter.unusedSimpArgs false in
/-- **A successful visit** without a witness generator is one of the checker's branches, at an
unvisited position. -/
theorem visitC_ok {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (ha : ∀ u h, a ≠ .genW u h) (h : visitC σ L sub s p a = .ok s') :
    s.get p = none ∧ VisitedC σ L sub s p a s' := by
  unfold visitC at h
  by_cases hv : (s.get p).isSome
  · cases a <;> first | exact absurd rfl (ha _ _) |
      simp [hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  refine ⟨Option.not_isSome_iff_eq_none.mp hv, ?_⟩
  cases hn : sub[p]? with
  | none =>
    cases a <;> first | exact absurd rfl (ha _ _) |
      simp [hv, hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | some node =>
    cases a with
    | genW u h' => exact absurd rfl (ha u h')
    | plain =>
      simp only [hv, hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases node
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      case x => cases h; exact .x hn
      case cst c => cases h; exact .cst c hn
      case add b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [StC.getE, hb, hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .add b c _ _ hn hb hc
      case mul b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [StC.getE, hb, hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .mul b c _ _ hn hb hc
      case neg b =>
        cases hb : s.get (posOf sub b) <;>
          simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .neg b _ hn hb
      case inv b =>
        cases hb : s.get (posOf sub b) <;>
          simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .inv b _ hn hb h0
      case zpow b z =>
        cases hb : s.get (posOf sub b) <;>
          simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .zpow b z _ hn hb (fun hk h0' => h0 ⟨hk, h0'⟩)
    | genL h' =>
      simp only [hv, hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases node
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      case log b =>
        cases hb : s.get (posOf sub b) <;>
          simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .genL b _ h0 h' hn hb
    | genE d c q m =>
      simp only [hv, hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases node
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      case exp b =>
        cases hb : s.get (posOf sub b) with
        | none => simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        | some vb =>
          simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
          split_ifs at h with h1 h2 h3
          cases h
          convert VisitedC.genE b vb d c q m hn hb h1 (by simpa [lenOK, and_assoc] using h2) h3 using 3
          simp [map_mul]
    | rwE k m =>
      simp only [hv, hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases node
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      case exp b =>
        cases hb : s.get (posOf sub b) with
        | none => simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        | some vb =>
          simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
          split_ifs at h with h1
          cases hq : constOfK (vb - combZ (vecOf k s.n) s.T.theta) with
          | none => simp [hq] at h
          | some q' =>
            simp only [hq] at h
            split_ifs at h with h2
            cases h
            refine VisitedC.rwE b vb k m q' hn hb (by simpa [lenOK, and_assoc] using h1) ?_ (by simpa using h2)
            rw [constOfK_spec hq]; ring
    | rwL N k m =>
      simp only [hv, hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases node
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      case log b =>
        cases hb : s.get (posOf sub b) with
        | none => simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        | some vb =>
          simp [StC.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
          split_ifs at h with h0 h1 h2 h3
          cases h
          convert VisitedC.rwL b vb N k m hn hb h0 h1 (by simpa [lenOK, and_assoc] using h2)
            (by rw [← npowB_eq]; simpa using h3) using 3
          simp [map_sub, map_div₀]

/-- **Induction along the walk** (no witness generator): a property of states that holds initially
and is kept by every successful visit holds at the end. -/
theorem walkC_induction {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)}
    (Q : StC K → Prop) (vs₀ : List (ℕ × AnnC K))
    (hstep : ∀ s p a s', (p, a) ∈ vs₀ → s.get p = none → VisitedC σ L sub s p a s' → Q s → Q s') :
    ∀ (vs : List (ℕ × AnnC K)), vs ⊆ vs₀ → (∀ pa ∈ vs, ∀ u h, pa.2 ≠ .genW u h) → ∀ (s₀ s : StC K), Q s₀ →
      vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) s₀ = .ok s → Q s
  | [], _, _, s₀, s, h0, h => by
    simp only [List.foldlM_nil, pure, Except.pure] at h
    cases h; exact h0
  | pa :: vs, hsub, hW, s₀, s, h0, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases h1 : visitC σ L sub s₀ pa.1 pa.2 with
    | error m => rw [h1] at h; cases h
    | ok s₁ =>
      rw [h1] at h
      obtain ⟨hn, hv⟩ := visitC_ok (hW pa List.mem_cons_self) h1
      exact walkC_induction Q vs₀ hstep vs (fun _ h' => hsub (List.mem_cons_of_mem _ h'))
        (fun pa' h' => hW pa' (List.mem_cons_of_mem _ h')) s₁ s
        (hstep _ _ _ _ (hsub List.mem_cons_self) hn hv h0) h

theorem walkC_induction' {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)}
    (Q : StC K → Prop) (h0 : Q StC.init)
    {vs : List (ℕ × AnnC K)}
    (hstep : ∀ s p a s', (p, a) ∈ vs → s.get p = none → VisitedC σ L sub s p a s' → Q s → Q s')
    (hW : ∀ pa ∈ vs, ∀ u h, pa.2 ≠ .genW u h) {s : StC K}
    (h : walkC σ L sub vs = .ok s) : Q s :=
  walkC_induction Q vs hstep vs (fun _ h => h) hW StC.init s h0 h

/-- Positions are distinct and in range along the walk. -/
def PosInvC (sub : List (ExprK K)) (s : StC K) : Prop :=
  (s.val.map Prod.fst).Nodup ∧ ∀ q ∈ s.val.map Prod.fst, q < sub.length

theorem VisitedC.fst_eq {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (hv : VisitedC σ L sub s p a s') :
    s'.val.map Prod.fst = s.val.map Prod.fst ++ [p] ∧ p < sub.length := by
  have hlt : ∀ node, sub[p]? = some node → p < sub.length := fun _ hn =>
    (List.getElem?_eq_some_iff.mp hn).1
  cases hv with
  | genL b vb hv h hn =>
    refine ⟨?_, hlt _ hn⟩
    simp [StC.push, List.map_map, Function.comp_def]
  | genE b vb d c q m hn =>
    refine ⟨?_, hlt _ hn⟩
    simp [StC.push, List.map_map, Function.comp_def]
  | x hn => exact ⟨by simp [StC.set], hlt _ hn⟩
  | cst c hn => exact ⟨by simp [StC.set], hlt _ hn⟩
  | add b c vb vc hn => exact ⟨by simp [StC.set], hlt _ hn⟩
  | mul b c vb vc hn => exact ⟨by simp [StC.set], hlt _ hn⟩
  | neg b vb hn => exact ⟨by simp [StC.set], hlt _ hn⟩
  | inv b vb hn => exact ⟨by simp [StC.set], hlt _ hn⟩
  | zpow b z vb hn => exact ⟨by simp [StC.set], hlt _ hn⟩
  | rwE b vb k m q hn => exact ⟨by simp [StC.set], hlt _ hn⟩
  | rwL b vb N k m hn => exact ⟨by simp [StC.set], hlt _ hn⟩

theorem PosInvC.visit {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (hn : s.get p = none) (hv : VisitedC σ L sub s p a s') (h : PosInvC sub s) :
    PosInvC sub s' := by
  have hp := StC.get_eq_none hn
  obtain ⟨heq, hlt⟩ := hv.fst_eq
  unfold PosInvC
  rw [heq]
  refine ⟨List.nodup_append.mpr ⟨h.1, List.nodup_singleton p, ?_⟩, ?_⟩
  · intro a ha b hb; rw [List.mem_singleton.mp hb]; rintro rfl; exact hp ha
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.2 q hq
    · rw [List.mem_singleton.mp hq]; exact hlt

theorem PosInvC.covers {sub : List (ExprK K)} {s : StC K} (h : PosInvC sub s)
    (hl : s.val.length = sub.length) : ∀ p < sub.length, ∃ v, (p, v) ∈ s.val := by
  intro p hp
  set l := s.val.map Prod.fst
  have hsub : l.toFinset ⊆ Finset.range sub.length := fun q hq =>
    Finset.mem_range.mpr (h.2 q (List.mem_toFinset.mp hq))
  have hcard : (Finset.range sub.length).card ≤ l.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup h.1, List.length_map, hl]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : p ∈ l := List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hp)
  obtain ⟨pv, hpv, rfl⟩ := List.mem_map.mp this
  exact ⟨pv.2, hpv⟩

end Walk

end Risch.TB

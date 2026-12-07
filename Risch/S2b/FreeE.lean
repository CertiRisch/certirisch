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
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true) {s : StC K} (hreg : IsRegularTowerK s.T) {p : ℕ}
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


section Inv2

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

/-- **The view invariant**: the ledger's exp entries are the canonical ones up to
`max B position`, each with constant `QStar / ediv`. -/
def EV (sub : List (ExprK KJ)) (B : ℕ) (ediv : List (ℕ × ℕ)) {K₀ : Type} [Field K₀] [DecidableEq K₀]
    [CharZero K₀] (b : BSt K₀ KJ) : Prop :=
  b.epos.length = b.L.length ∧ expView b.L b.epos =
    (canonEnt sub (max B b.s.val.length)).map fun e => (e, QStar sub e / ((lookD ediv e 1 : ℕ) : KJ))

/-- **The run invariant**: at a charged re-basing position the canonical constant is an integer
combination of the canonical entries before it, with the run's divisors. -/
def IntInv (sub : List (ExprK KJ)) (charged : List (ℕ × ℕ)) (ediv : List (ℕ × ℕ)) : Prop :=
  ∀ p, (1, p) ∈ charged → QStar sub p ∈ AddSubgroup.closure
    ((fun e => QStar sub e / ((lookD ediv e 1 : ℕ) : KJ)) '' {x | x ∈ canonEnt sub p})

theorem expAs_sub_view {L : List (LedgerE KJ)} {epos : List ℕ} (hl : epos.length = L.length) :
    {a | ∃ i, LedgerE.expK i a ∈ L} ⊆ {a | ∃ e, (e, a) ∈ expView L epos} := by
  rintro a ⟨i, hi⟩
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hi
  refine ⟨epos[j]'(by omega), ?_⟩
  unfold expView
  rw [List.mem_filterMap]
  refine ⟨(L[j], epos[j]'(by omega)), ?_, by rw [hje]⟩
  rw [List.mem_iff_getElem]
  exact ⟨j, by simp; omega, by simp⟩

theorem view_mem_L {L : List (LedgerE KJ)} {epos : List ℕ} {e : ℕ} {a : KJ}
    (h : (e, a) ∈ expView L epos) : a ∈ L.map (·.a (symsFQ k J)) := by
  unfold expView at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨le, q⟩, hm, hle⟩ := h
  have hmL := (List.of_mem_zip hm).1
  cases le with
  | logK => cases hle
  | expK i a' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hle
    rw [← hle.2]
    exact List.mem_map.2 ⟨_, hmL, rfl⟩

/-- Spans of `Q / d` and of `Q` agree (`d ≠ 0`). -/
theorem span_div_le (E : List ℕ) (f : ℕ → KJ) (d : ℕ → ℕ) :
    Submodule.span ℚ ((fun e => f e / (d e : KJ)) '' {x | x ∈ E}) ≤ Submodule.span ℚ (f '' {x | x ∈ E}) := by
  rw [Submodule.span_le]
  rintro _ ⟨e, he, rfl⟩
  show f e / (d e : KJ) ∈ _
  have : f e / (d e : KJ) = ((d e : ℚ)⁻¹) • f e := by
    rw [Rat.smul_def]; push_cast; ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, rfl⟩)

theorem span_le_div (E : List ℕ) (f : ℕ → KJ) (d : ℕ → ℕ) (hd : ∀ e, d e ≠ 0) :
    Submodule.span ℚ (f '' {x | x ∈ E}) ≤ Submodule.span ℚ ((fun e => f e / (d e : KJ)) '' {x | x ∈ E}) := by
  rw [Submodule.span_le]
  rintro _ ⟨e, he, rfl⟩
  have : f e = ((d e : ℚ)) • (f e / (d e : KJ)) := by
    rw [Rat.smul_def]; push_cast; field_simp [Nat.cast_ne_zero.2 (hd e)]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, rfl⟩)

/-- **The integer-coefficient lemma**: if an element of an independent list is in the additive
subgroup generated by some of its members, any `ℚ`-relation writing it has integer coefficients. -/
theorem coeffs_int {as : List KJ} (hI : ListInd as) {Q : KJ} (rr : Fin as.length → ℚ)
    (hsum : ∑ j, (rr j : KJ) * as.get j = Q) (S : Set KJ) (hS : S ⊆ {x | x ∈ as})
    (hQ : Q ∈ AddSubgroup.closure S) : ∀ j, (rr j).den = 1 := by
  classical
  have key : ∀ x ∈ AddSubgroup.closure S, ∃ l : KJ →₀ ℚ, l ∈ Finsupp.supported ℚ ℚ S ∧
      (∀ y, ∃ m : ℤ, l y = m) ∧ Finsupp.linearCombination ℚ id l = x := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      refine ⟨Finsupp.single x 1, Finsupp.single_mem_supported ℚ _ hx, fun y => ?_, by simp⟩
      by_cases h : x = y
      · exact ⟨1, by simp [Finsupp.single_apply, h]⟩
      · exact ⟨0, by simp [Finsupp.single_apply, h]⟩
    | zero => exact ⟨0, zero_mem _, fun y => ⟨0, by simp⟩, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨l, hl, hz, he⟩ := hx
      obtain ⟨l', hl', hz', he'⟩ := hy
      refine ⟨l + l', add_mem hl hl', fun w => ?_, by rw [map_add, he, he']⟩
      obtain ⟨m, hm⟩ := hz w; obtain ⟨m', hm'⟩ := hz' w
      exact ⟨m + m', by simp [hm, hm']⟩
    | neg x _ hx =>
      obtain ⟨l, hl, hz, he⟩ := hx
      refine ⟨-l, neg_mem hl, fun w => ?_, by rw [map_neg, he]⟩
      obtain ⟨m, hm⟩ := hz w
      exact ⟨-m, by simp [hm]⟩
  obtain ⟨l2, hl2, hint, hlc2⟩ := key Q hQ
  let l1 : KJ →₀ ℚ := ∑ j, Finsupp.single (as.get j) (rr j)
  have hl1 : l1 ∈ Finsupp.supported ℚ ℚ {x | x ∈ as} :=
    sum_mem fun j _ => Finsupp.single_mem_supported ℚ _ (List.get_mem _ _)
  have hlc1 : Finsupp.linearCombination ℚ id l1 = Q := by
    rw [← hsum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.linearCombination_single, Rat.smul_def]; rfl
  have heq : l1 = l2 := sub_eq_zero.1 ((linearIndepOn_iff.1 hI.2) (l1 - l2)
    (sub_mem hl1 (Finsupp.supported_mono hS hl2)) (by rw [map_sub, hlc1, hlc2, sub_self]))
  intro j
  have h1 : l1 (as.get j) = rr j := by
    simp only [l1, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg]
      exact fun h' => hij (List.nodup_iff_injective_get.1 hI.1 h')
    · simp
  obtain ⟨m, hm⟩ := hint (as.get j)
  rw [← h1, heq, hm]
  exact Rat.den_intCast m

end Inv2


section Help2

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

/-- An eligible position below `B` has its constant in the span of the canonical entries up to `B`. -/
theorem eligible_mem_span {sub : List (ExprK KJ)} {a B : ℕ} (hab : a < B)
    (hel : ∃ c, sub.getD a .x = .exp c ∧ D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub a})) :
    QStar sub a ∈ Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub B}) := by
  have hpre := canonEnt_prefix sub (Nat.succ_le_of_lt hab)
  have hmono : ∀ {E E' : List ℕ}, E <+: E' → Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ E}) ≤
      Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ E'}) := fun h =>
    Submodule.span_mono (Set.image_mono fun x hx => h.subset hx)
  by_cases hn : QStar sub a ∈ Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub a})
  · exact hmono ((canonEnt_prefix sub (Nat.le_succ a)).trans hpre) hn
  · rw [canonEnt_succ_in hel hn] at hpre
    exact Submodule.subset_span ⟨a, hpre.subset (by simp), rfl⟩

theorem canonEnt_max_stay {sub : List (ExprK KJ)} {a B : ℕ}
    (h : a < B ∨ ¬((∃ c, sub.getD a .x = .exp c ∧
        D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub a})) ∧
      QStar sub a ∉ Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub a}))) :
    canonEnt sub (max B (a + 1)) = canonEnt sub (max B a) := by
  rcases h with h | h
  · rw [max_eq_left (by omega), max_eq_left (by omega)]
  · by_cases hB : a < B
    · rw [max_eq_left (by omega), max_eq_left (by omega)]
    · rw [max_eq_right (by omega), max_eq_right (by omega)]
      exact canonEnt_succ_out h

end Help2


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


section Main

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

theorem EV_stay {sub : List (ExprK KJ)} {B a : ℕ} {ediv : List (ℕ × ℕ)} {b b' : BSt (FQ k) KJ}
    (hEV : EV sub B ediv b) (hL : b'.L = b.L) (hep : b'.epos = b.epos) (hlen : b.s.val.length = a)
    (hlen' : b'.s.val.length = a + 1) (hc : canonEnt sub (max B (a + 1)) = canonEnt sub (max B a)) :
    EV sub B ediv b' := by
  refine ⟨by rw [hL, hep]; exact hEV.1, ?_⟩
  rw [hL, hep, hEV.2, hlen', hc, hlen]

theorem logRw_EV (rep : FQRep) {sub : List (ExprK KJ)} {sub0 : List (ExprK (FQ k))} {B a : ℕ}
    {ediv : List (ℕ × ℕ)} {b b' : BSt (FQ k) KJ} {c : ExprK KJ} (hn : sub[a]? = some (.log c))
    (hw : W0.hasW b = false) (hD : LedI (liftHom k J) b.L) (hJ : LedJ J b.L)
    (hEV : EV sub B ediv b) (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (hlen : b.s.val.length = a) (hlen' : b'.s.val.length = a + 1)
    (h : bstep.logRw (cfFQ rep k J) sub sub0 b a c = .go b') :
    EV sub B ediv b' ∧ ListInd (b'.L.map (·.a (symsFQ k J))) := by
  have hc : canonEnt sub (max B (a + 1)) = canonEnt sub (max B a) :=
    canonEnt_max_stay (.inr fun ⟨⟨c', hc', _⟩, _⟩ => by rw [getD_of_get hn] at hc'; cases hc')
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    have hL := (apply_fields h).2.2
    have hep := apply_epos h
    rcases logConstAnn_new hw ‹logConstAnn _ _ _ _ _ = Except.ok _› with ⟨hnew, hs⟩ | ⟨hnew, hlt, κ0, hs⟩
    · first
        | exact ⟨EV_stay hEV (hL.trans hs) hep hlen hlen' hc, by rw [hL, hs]; exact hAI⟩
        | (exfalso; simp only [hnew] at *; contradiction)
    · first
        | (refine ⟨⟨by rw [hL, hs, hep]; simp [hEV.1], ?_⟩, ?_⟩
           · rw [hL, hs, hep, expView_snoc_log _ _ hEV.1, hEV.2, hlen', hc, hlen]
           · rw [hL, hs, List.map_append]
             refine hAI.snoc ?_
             simp only [List.map_cons, List.map_nil, LedgerE.a, one_mul]
             rw [symsFQ_getD k J _ hlt]
             exact sigma_notin_span hD hJ.2 hlt)
        | (exfalso; simp only [hnew] at *; contradiction)

end Main




section ExpCases

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

theorem view_set (E : List ℕ) (g : ℕ → KJ) :
    {x | ∃ e, (e, x) ∈ E.map fun e => (e, g e)} = g '' {e | e ∈ E} := by
  ext x; simp [eq_comm]

/-- The exp-step context: the builder's constant is `QStar`, lies in `ι`'s image, and the position is
eligible. -/
theorem expCtx {e₀ : ExprK (FQ k)} {sub : List (ExprK KJ)}
    (hsub : sub = (e₀.mapC (liftHom k J)).subterms) (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true)
    {s : StC KJ} (hreg : IsRegularTowerK s.T) (hL0 : L0Inv sub s) (hI : IInv (φ := liftHom k J) sub s)
    {a : ℕ} (hG : ExpStepsAre s.T (canonGen sub a)) (hC : CanonVal sub s) {c : ExprK KJ}
    (hn : sub[a]? = some (.exp c)) {v : LvlK KJ s.n} (hg : s.get (posOf sub c) = some v)
    {r : Fin s.n → ℚ} (hr : spanQS s.T.w (s.T.D v) = some r)
    (hbad : ¬((List.finRange s.n).filter fun j => (r j).den ≠ 1) ≠ []) {κ : KJ}
    (hq : constOfK (v - combZ (vecOf ((List.finRange s.n).map fun j => (r j).num) s.n) s.T.theta) = some κ) :
    κ + s.shK ((List.finRange s.n).map fun j => (r j).num) = QStar sub a ∧
      (∃ Q₀, κ + s.shK ((List.finRange s.n).map fun j => (r j).num) = liftHom k J Q₀) ∧
      (∃ c, sub.getD a .x = .exp c ∧ D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub a})) := by
  obtain ⟨h1, h2⟩ := step_QStar hsub hexp hreg hG hI.2.2 hC hn hg hr (filter_den_nil hbad) hq
  obtain ⟨hv, hv0⟩ := exp_child_inv hsub hexp hI hL0 hn hg
  exact ⟨h1, expConst_mem hI hreg hL0.1 hv hv0 hr hq, c, getD_of_get hn, h2⟩

/-- The ledger's exp entries span the canonical constants' span (`d ≠ 0`), and conversely. -/
theorem span_expAs_le {sub : List (ExprK KJ)} {B a : ℕ} {ediv : List (ℕ × ℕ)} {b : BSt (FQ k) KJ}
    (hEV : EV sub B ediv b) (hlen : b.s.val.length = a) :
    Submodule.span ℚ {x | ∃ i, LedgerE.expK i x ∈ b.L} ≤
      Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub (max B a)}) := by
  refine (Submodule.span_mono (expAs_sub_view hEV.1)).trans ?_
  rw [hEV.2, view_set, hlen]
  exact span_div_le _ _ _

theorem span_canon_le {sub : List (ExprK KJ)} {B a : ℕ} {ediv : List (ℕ × ℕ)} {b : BSt (FQ k) KJ}
    (hEV : EV sub B ediv b) (hlen : b.s.val.length = a) (hed : ∀ q, lookD ediv q 1 ≠ 0) :
    Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub (max B a)}) ≤
      Submodule.span ℚ {x | x ∈ b.L.map (·.a (symsFQ k J))} := by
  refine (span_le_div _ _ _ hed).trans (Submodule.span_mono ?_)
  rintro _ ⟨e, he, rfl⟩
  apply view_mem_L (epos := b.epos) (e := e)
  rw [hEV.2, hlen]
  exact List.mem_map.2 ⟨e, he, rfl⟩

end ExpCases


section Cases

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

variable {sub : List (ExprK (FQ (k + J)))} {B a : ℕ} {ediv : List (ℕ × ℕ)}
  {b b' : BSt (FQ k) (FQ (k + J))} {Q : FQ (k + J)}

/-- **The integral branch (`rwE`)**: the ledger stays and the position is not a canonical entry. -/
theorem case_rwE (hEV : EV sub B ediv b) (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (hlen : b.s.val.length = a) (hlen' : b'.s.val.length = a + 1) (hQs : Q = QStar sub a)
    (hQι : ∃ Q₀, Q = liftHom k J Q₀) (hD : LedI (liftHom k J) b.L) (hJ : LedJ J b.L)
    {rr : Fin (b.L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (b.L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((b.L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr)
    (hL : b'.L = b.L) (hep : b'.epos = b.epos) :
    EV sub B ediv b' ∧ ListInd (b'.L.map (·.a (symsFQ k J))) := by
  refine ⟨EV_stay hEV hL hep hlen hlen' (canonEnt_max_stay ?_), by rw [hL]; exact hAI⟩
  by_cases hab : a < B
  · exact .inl hab
  refine .inr fun ⟨_, hnot⟩ => hnot ?_
  have hm := mem_span_expAs hD hJ.2 hJ.1 hQι rr (spanQS_cst_some hrr)
  have := span_expAs_le hEV hlen hm
  rw [max_eq_right (by omega)] at this
  rwa [hQs] at this

/-- **A new exp entry when the span test fails**: the position is the next canonical entry and the
ledger stays independent. -/
theorem case_none (hEV : EV sub B ediv b) (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (hlen : b.s.val.length = a) (hlen' : b'.s.val.length = a + 1) (hQs : Q = QStar sub a)
    (hel : ∃ c, sub.getD a .x = .exp c ∧ D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub a}))
    (hed : ∀ q, lookD ediv q 1 ≠ 0)
    (hnone : spanQS (k := 0) (fun j : Fin (b.L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((b.L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = none)
    (hL : b'.L = b.L ++ [.expK b.L.length (Q / ((lookD ediv a 1 : ℕ) : KJ))])
    (hep : b'.epos = b.epos ++ [a]) :
    EV sub B ediv b' ∧ ListInd (b'.L.map (·.a (symsFQ k J))) := by
  have hQn := spanQS_cst_none hnone
  have hle := span_canon_le hEV hlen hed
  have hab : ¬ a < B := fun hab => hQn (hle (by
    rw [max_eq_left (by omega), hQs]; exact eligible_mem_span hab hel))
  have hnot : QStar sub a ∉ Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub a}) := by
    intro hm; apply hQn; rw [hQs]; apply hle; rwa [max_eq_right (by omega)]
  have hc : canonEnt sub (max B (a + 1)) = canonEnt sub (max B a) ++ [a] := by
    rw [max_eq_right (by omega), max_eq_right (by omega)]; exact canonEnt_succ_in hel hnot
  refine ⟨⟨by rw [hL, hep]; simp [hEV.1], ?_⟩, ?_⟩
  · rw [hL, hep, expView_snoc_exp _ _ hEV.1, hEV.2, hlen', hc, hlen, List.map_append, hQs]; rfl
  · rw [hL, List.map_append]
    refine hAI.snoc ?_
    simp only [List.map_cons, List.map_nil, LedgerE.a]
    intro hm
    apply hQn
    have hd : ((lookD ediv a 1 : ℕ) : KJ) ≠ 0 := Nat.cast_ne_zero.2 (hed a)
    have : Q = ((lookD ediv a 1 : ℕ) : ℚ) • (Q / ((lookD ediv a 1 : ℕ) : KJ)) := by
      rw [Rat.smul_def]; push_cast; field_simp
    rw [this]
    exact Submodule.smul_mem _ _ hm

/-- **The fallback is never taken**: no fractional coefficient on a log entry (F1), and at a charged
position the coefficients are integers (`IntInv`, by uniqueness). -/
theorem case_fallback (hEV : EV sub B ediv b) (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (hlen : b.s.val.length = a) (hQs : Q = QStar sub a) (hQι : ∃ Q₀, Q = liftHom k J Q₀)
    (hD : LedI (liftHom k J) b.L) (hJ : LedJ J b.L) {charged : List (ℕ × ℕ)}
    (hInt : IntInv sub charged ediv) {rr : Fin (b.L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (b.L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((b.L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr)
    (hfr : ¬((List.finRange (b.L.map (·.a (symsFQ k J))).length).filter fun j => (rr j).den ≠ 1) = [])
    (hch : (1, a) ∈ charged) : False := by
  have hz := hInt a hch
  have hsum := spanQS_cst_some hrr
  have hint := coeffs_int hAI rr hsum
    ((fun e => QStar sub e / ((lookD ediv e 1 : ℕ) : KJ)) '' {x | x ∈ canonEnt sub a}) (by
      rintro _ ⟨e, he, rfl⟩
      apply view_mem_L (epos := b.epos) (e := e)
      rw [hEV.2, hlen]
      refine List.mem_map.2 ⟨e, ?_, rfl⟩
      exact (canonEnt_prefix sub (le_max_right B a)).subset he) (by rw [hQs]; exact hz)
  apply hfr
  rw [List.filter_eq_nil_iff]
  intro j _
  simp [hint j]

/-- F1, per coordinate: a fractional coefficient is not on a log entry. -/
theorem frac_not_log {L : List (LedgerE KJ)} (hD : LedI (liftHom k J) L)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    (hQι : ∃ Q₀, Q = liftHom k J Q₀) {rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr)
    (j : Fin (L.map (·.a (symsFQ k J))).length) (hj : (rr j).den ≠ 1) :
    ∀ i c bb ab, L.getD j (.expK 0 0) ≠ .logK i c bb ab := by
  intro i c bb ab he
  rw [logCoeff_zero hD hidx hlen hQι hrr j ⟨i, c, bb, ab, he⟩] at hj
  exact hj rfl

end Cases

section Step

variable {k J : ℕ}

theorem not_elig {sub : List (ExprK (FQ (k + J)))} {a : ℕ} {node : ExprK (FQ (k + J))}
    (hn : sub[a]? = some node) (hnx : ∀ c, node = .exp c → False) :
    ¬((∃ c, sub.getD a .x = .exp c ∧
        D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub a})) ∧
      QStar sub a ∉ Submodule.span ℚ ((fun e' => QStar sub e') '' {x | x ∈ canonEnt sub a})) :=
  fun ⟨⟨c, hc, _⟩, _⟩ => hnx c (by rw [getD_of_get hn] at hc; exact hc)

local notation "KJ" => FQ (k + J)

/-- **F2's step: every in-class step on the headline's scope keeps the view invariant and the
ledger's independence.** -/
theorem bstep_go_EV (rep : FQRep) {e₀ : ExprK (FQ k)} {sub : List (ExprK KJ)}
    (hsub : sub = (e₀.mapC (liftHom k J)).subterms) (hsubm : sub = e₀.subterms.map (ExprK.mapC (liftHom k J)))
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true) {rn : BRun KJ} (hscale : rn.scale = [])
    (hlc : rn.lc = []) (hsp : rn.splitAt = []) (hInt : IntInv sub rn.charged rn.ediv)
    (hed : ∀ q, lookD rn.ediv q 1 ≠ 0) {B a : ℕ} {b b' : BSt (FQ k) KJ} (hlen : b.s.val.length = a)
    (hreg : IsRegularTowerK b.s.T) (hF : FrInv (liftHom k J) sub J b) (hQ : QInv sub e₀.subterms b)
    (hEV : EV sub B rn.ediv b) (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (h : bstep (cfFQ rep k J) rn sub e₀.subterms b a = .go b') :
    EV sub B rn.ediv b' ∧ ListInd (b'.L.map (·.a (symsFQ k J))) := by
  have hlen' : b'.s.val.length = a + 1 := by
    have := congrArg List.length (bstep_go_fst h); simpa [hlen] using this
  obtain ⟨hL0, hI, hD, hJ, -, hw⟩ := hF
  obtain ⟨hC, hM, hG⟩ := hQ
  rw [hlen] at hG
  have hsh : ShOK b.s := hI.2.2
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (simp [hsp] at *; done)
    | exact (‹∀ (b' : BSt (FQ k) KJ), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : KJ) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | exact logRw_EV rep ‹sub[a]? = some (ExprK.log _)› hw hD hJ hEV hAI hlen hlen' h
    | (obtain ⟨hQs, hQι, -⟩ := expCtx hsub hexp hreg hL0 hI hG hC ‹sub[a]? = some (ExprK.exp _)›
        ‹b.s.get (posOf sub _) = some _› ‹spanQS b.s.T.w (b.s.T.D _) = some _›
        ‹¬(List.filter _ (List.finRange b.s.n)) ≠ []› ‹constOfK _ = some _›
       exact case_rwE hEV hAI hlen hlen' hQs hQι hD hJ ‹spanQS _ (LvlK.cst 0 _) = some _›
        (apply_fields h).2.2 (apply_epos h))
    | (obtain ⟨hQs, -, hel⟩ := expCtx hsub hexp hreg hL0 hI hG hC ‹sub[a]? = some (ExprK.exp _)›
        ‹b.s.get (posOf sub _) = some _› ‹spanQS b.s.T.w (b.s.T.D _) = some _›
        ‹¬(List.filter _ (List.finRange b.s.n)) ≠ []› ‹constOfK _ = some _›
       exact case_none hEV hAI hlen hlen' hQs hel hed ‹spanQS _ (LvlK.cst 0 _) = none›
        (apply_fields h).2.2 (apply_epos h))
    | (obtain ⟨hQs, hQι, -⟩ := expCtx hsub hexp hreg hL0 hI hG hC ‹sub[a]? = some (ExprK.exp _)›
        ‹b.s.get (posOf sub _) = some _› ‹spanQS b.s.T.w (b.s.T.D _) = some _›
        ‹¬(List.filter _ (List.finRange b.s.n)) ≠ []› ‹constOfK _ = some _›
       exact (case_fallback hEV hAI hlen hQs hQι hD hJ hInt ‹spanQS _ (LvlK.cst 0 _) = some _›
        ‹¬(List.filter _ _) = []› ‹¬(_ && _) = true›).elim)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       have hn := ‹sub[a]? = some (ExprK.exp _)›
       have hvA := exp_child_canon hsub hexp hC hn ‹b.s.get (posOf sub _) = some _›
       have hnd := dec_none hG (by rw [← hvA]; exact ‹spanQS b.s.T.w (b.s.T.D _) = none›)
       refine ⟨EV_stay hEV (apply_fields hap).2.2 (apply_epos hap) hlen hlen' (canonEnt_max_stay ?_),
         by rw [(apply_fields hap).2.2]; exact hAI⟩
       refine .inr fun ⟨⟨c', hc', hd'⟩, _⟩ => hnd ?_
       rw [getD_of_get hn] at hc'
       cases hc'
       exact hd')
    | exact ⟨EV_stay hEV (apply_fields h).2.2 (apply_epos h) hlen hlen' (canonEnt_max_stay (.inr
        (not_elig ‹sub[a]? = some _› fun c hc => ‹∀ (c : ExprK KJ), _ = ExprK.exp c → False› c hc))),
        by rw [(apply_fields h).2.2]; exact hAI⟩
    | skip
  case h_1.isFalse.isFalse.isTrue =>
    obtain ⟨hQs, hQι, -⟩ := expCtx hsub hexp hreg hL0 hI hG hC ‹sub[a]? = some (ExprK.exp _)›
        ‹b.s.get (posOf sub _) = some _› ‹spanQS b.s.T.w (b.s.T.D _) = some _›
        ‹¬(List.filter _ (List.finRange b.s.n)) ≠ []› ‹constOfK _ = some _›
    have hrr := ‹spanQS _ (LvlK.cst 0 _) = some _›
    have hc := ‹¬(_ && _) = true›
    have hch : (1, a) ∈ rn.charged := by
      by_contra hn
      apply hc
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      refine ⟨List.any_eq_false.2 fun j hj => ?_, by simpa using hn⟩
      have hden := (List.mem_filter.1 hj).2
      have hnl := frac_not_log hD hJ.2 hJ.1 hQι hrr j (by simpa using hden)
      cases hg : b.L.getD j (.expK 0 0) with
      | logK i c bb ab => exact absurd hg (hnl i c bb ab)
      | expK _ _ => simp
    exact (case_fallback hEV hAI hlen hQs hQι hD hJ hInt hrr (by assumption) hch).elim
  case h_1 =>
    cases h
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    have hn := ‹sub[a]? = some (ExprK.exp _)›
    have hvA := exp_child_canon hsub hexp hC hn ‹b.s.get (posOf sub _) = some _›
    have hnd := dec_none hG (by rw [← hvA]; exact ‹spanQS b.s.T.w (b.s.T.D _) = none›)
    have hL := (apply_fields hap).2.2
    have hep := apply_epos hap
    refine ⟨EV_stay hEV hL hep hlen hlen' (canonEnt_max_stay ?_), by
      show ListInd (List.map _ (BSt.L _)); rw [hL]; exact hAI⟩
    refine .inr fun ⟨⟨c', hc', hd'⟩, _⟩ => hnd ?_
    rw [getD_of_get hn] at hc'
    cases hc'
    exact hd'
  all_goals
    exact ⟨EV_stay hEV (apply_fields h).2.2 (apply_epos h) hlen hlen' (canonEnt_max_stay (.inr
        (not_elig ‹sub[a]? = some _› fun c hc => by cases hc))),
        by rw [(apply_fields h).2.2]; exact hAI⟩

end Step

end Risch.S2b

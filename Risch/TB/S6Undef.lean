import Risch.TB.Const2b
import Risch.TB.Absorbed
import Risch.TB.Guard

/-!
# ADR 0055 stage 2b-ii: TB-S6's `undefined` clause

`buildFQ` refuses `undefined` only on inputs that are not valid (`¬ ValidC e₀`). The refusing pass's
steps before its failing one keep the walk's invariant (`walk_W`), with the symbols' values fixed by
the rule (`exists_fix`, `Gsym`), which are constants (`symbols_const`), so the base specialization
exists over `FQ` (`hP0_FQ`); the failing step then refuses `undefined` at an invariant state, which
`bstep_undef_W` excludes.

* `bstep_undef_anns`: a step refusing `undefined` carries a state extending the step's annotations
  (so the pass's last `go` state has no witness generator when the refusing state has none);
* `lastGo_len`: the ledger grows by at most one entry per exp/log position;
* `hP0_FQ`: the base specialization over `FQ` for constant symbol values (zero above `J`);
* `buildFQ_undefined`: TB-S6's `undefined` clause.
-/

namespace Risch.TB.W0

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

section Fail

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {cf : BCfg K₀ K}

/-- **The failing-step lemma** (for `undefined`): the state a step refusing `undefined` carries
extends the step's annotations (it is the step's state, or the state after its witness pushes). -/
theorem bstep_undef_anns {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b bf : BSt K₀ K} {p : ℕ} (h : bstep cf rn sub sub0 b p = .fail .undefined bf) :
    ∃ R, bf.anns = b.anns ++ R := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals try (simp only [BR.fail.injEq, reduceCtorEq, false_and] at h; done)
  all_goals first
    | (simp only [BR.fail.injEq, true_and] at h; subst h; exact ⟨[], (List.append_nil _).symm⟩)
    | (obtain rfl := logRw_fail_st h; exact ⟨[], (List.append_nil _).symm⟩)
    | exact (apply_ne_undef h).elim
    | (have hfold' : List.foldl (pushF cf sub sub0 p rn) _ _ = BR.go _ := ‹List.foldl _ _ _ = _›
       obtain rfl := logRw_fail_st h
       obtain ⟨⟨R, hR, -, -, -⟩, -⟩ := pushF_fold_noW (cf := cf) _ _ p rn _ _ _ hfold'
       exact ⟨R, hR⟩)
    | exact (pushF_fold_ne_undef (cf := cf) _ _ p rn _ _ bf (by intro b h'; cases h') h).elim

/-- **The ledger's growth along a pass**: at most one entry per exp/log position. -/
theorem lastGo_len (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ∀ (k p : ℕ) (b : BSt K₀ K),
      (lastGo cf rn sub sub0 (List.range' p k) b).L.length + cntEL sub p ≤
        b.L.length + cntEL sub (p + k)
  | 0, p, b => by simp [lastGo]
  | k + 1, p, b => by
    rw [List.range'_succ]
    simp only [lastGo]
    cases h : bstep cf rn sub sub0 b p with
    | go b' =>
      dsimp only
      have h1 := lastGo_len rn sub sub0 k (p + 1) b'
      have h2 := grow_le h
      rw [cntEL_succ, show p + 1 + k = p + (k + 1) by omega] at h1
      split_ifs at h1 h2 <;> omega
    | _ =>
      dsimp only
      have := cntEL_mono sub (show p ≤ p + (k + 1) by omega)
      omega

end Fail

section FQ

open Risch.Analytic LocalSpecF

/-- **The base specialization over `FQ`**: for constant symbol values, zero from `J` on, a local
specialization of `FQ (k + J)` with the parameters at `κ''` and the symbols at the values. -/
theorem hP0_FQ {L : Type} [Field L] [Differential L] (k J : ℕ) (κ'' : FQ k →+* L)
    (hκ : ∀ c, (κ'' c)′ = 0) (σ : List L) (hσc : ∀ i, (σ.getD i 0)′ = 0)
    (hσJ : ∀ i, J ≤ i → σ.getD i 0 = 0) :
    ∃ P0 : Const.LocalSpec (0 : Derivation ℤ (FQ (k + J)) (FQ (k + J))) L,
      (∀ c₀, FQL.liftFn J c₀ ∈ P0.A ∧ F P0 (FQL.liftFn J c₀) = κ'' c₀) ∧
      ∀ i, (symsFQ k J).getD i 0 ∈ P0.A ∧ F P0 ((symsFQ k J).getD i 0) = σ.getD i 0 := by
  obtain ⟨ψ, h1, h2⟩ := exists_psi k J κ'' σ
  have hc : ∀ a, (ψ a)′ = 0 := by
    rintro ⟨a, ha⟩
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c₀, rfl⟩ | hx
      · rw [h1]; exact hκ c₀
      · obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
        have key : ∀ y (hy : y ∈ Subring.closure (Set.range (FQL.liftFn (k := k) J) ∪
            {y | y ∈ symsFQ k J})), y = (symsFQ k J).getD i 0 → (ψ ⟨y, hy⟩)′ = 0 := by
          rintro y hy rfl; rw [h2 i hi hy]; exact hσc i
        exact key _ _ (by rw [List.getD_eq_getElem _ _ hi, hxi])
    | zero =>
      have e : ψ ⟨0, Subring.zero_mem _⟩ = 0 := map_zero ψ
      rw [e]; exact Derivation.map_zero _
    | one =>
      have e : ψ ⟨1, Subring.one_mem _⟩ = 1 := map_one ψ
      rw [e]; exact Derivation.map_one_eq_zero _
    | add x y hx hy ihx ihy =>
      have e : ψ ⟨x + y, Subring.add_mem _ hx hy⟩ = ψ ⟨x, hx⟩ + ψ ⟨y, hy⟩ := map_add ψ ⟨x, hx⟩ ⟨y, hy⟩
      rw [e, Derivation.map_add, ihx, ihy, add_zero]
    | neg x hx ih =>
      have e : ψ ⟨-x, Subring.neg_mem _ hx⟩ = -ψ ⟨x, hx⟩ := map_neg ψ ⟨x, hx⟩
      rw [e, Derivation.map_neg, ih, neg_zero]
    | mul x y hx hy ihx ihy =>
      have e : ψ ⟨x * y, Subring.mul_mem _ hx hy⟩ = ψ ⟨x, hx⟩ * ψ ⟨y, hy⟩ := map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩
      rw [e, Derivation.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]
  obtain ⟨P, hP, -⟩ := exists_locSpec _ ψ hc ⊤ (fun _ => Subfield.mem_top _)
  refine ⟨P, fun c₀ => ?_, fun i => ?_⟩
  · obtain ⟨h, hv⟩ := hP _ (Subring.subset_closure (Or.inl ⟨c₀, rfl⟩))
    exact ⟨h, by rw [F_of h, hv, h1]⟩
  · by_cases hi : i < (symsFQ k J).length
    · have hm : (symsFQ k J).getD i 0 ∈ Subring.closure (Set.range (FQL.liftFn (k := k) J) ∪
          {y | y ∈ symsFQ k J}) := by
        rw [List.getD_eq_getElem _ _ hi]; exact Subring.subset_closure (Or.inr (List.getElem_mem hi))
      obtain ⟨h, hv⟩ := hP _ hm
      exact ⟨h, by rw [F_of h, hv, h2 i hi hm]⟩
    · rw [List.getD_eq_default _ _ (by omega), hσJ i (by rw [symsFQ_length] at hi; omega)]
      exact ⟨P.A.zero_mem, F_zero⟩

/-- **TB-S6's `undefined` clause** (stage 2b-ii): `buildFQ` refuses `undefined` only on inputs that
are not valid, for every representative. -/
theorem buildFQ_undefined (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀ := by
  rintro ⟨κ, r, -, hdef⟩
  obtain ⟨rn, bf, -, hshift, hp, hWf⟩ := Ex.buildC_undefined (cf := cfFQ rep k (nEL e₀)) h
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  have hJt : cntEL (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms.length ≤ (cfFQ rep k (nEL e₀)).J := by
    rw [cntEL_full, subterms_mapC hι, List.filter_map, List.length_map, nEL_eq]
    apply le_of_eq; congr 1; apply List.filter_congr; intro y _; exact isEL_mapC _ y
  have hloc := (ExprK.defined_iff _ _ _ e₀).mp hdef
  have hκc : ∀ c, ((algebraMap ℂ (M (r : ℂ))).comp κ c)′ = 0 := fun c => by rw [RingHom.comp_apply]; exact const_deriv (r : ℂ) (κ c)
  have hp' := hp
  unfold bpass at hp'
  rcases bpass_go_last (cf := cfFQ rep k (nEL e₀)) rn _ _ _ _ with h1 | ⟨p, h1, -⟩
  · rw [hp'] at h1; cases h1
  rw [hp'] at h1
  obtain ⟨R, hR⟩ := bstep_undef_anns h1.symm
  have hWF : hasW (lastGo (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      e₀.subterms (List.range (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms.length)
      ⟨StC.init, [], [], [], [], [], [], (some []).map fun L0 => (StC.init, [], L0), []⟩) = false := by
    unfold hasW
    rw [hR, List.any_append, Bool.or_eq_false_iff] at hWf
    exact hWf.1
  have hNJ := lastGo_len (cf := cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
    e₀.subterms (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms.length 0
    ⟨StC.init, [], [], [], [], [], [], (some []).map fun L0 => (StC.init, [], L0), []⟩
  rw [← List.range_eq_range', Nat.zero_add] at hNJ
  have h0 : cntEL (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms 0 = 0 := by simp [cntEL]
  simp only [h0, List.length_nil, Nat.zero_add, Nat.add_zero] at hNJ
  have hdivS : ∀ a ∈ (cS r).A, ∀ d : ℕ, 0 < d → a / (d : M (r : ℂ)) ∈ (cS r).A :=
    fun a ha d hd => cS_div r d hd a ha
  obtain ⟨s, hsl, hs⟩ := exists_fix (Gsym ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r)
    (expC (cS r) hdivS) (fun _ => 0) (X (r : ℂ)) e₀
    (lastGo (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      e₀.subterms (List.range (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms.length)
      ⟨StC.init, [], [], [], [], [], [], (some []).map fun L0 => (StC.init, [], L0), []⟩))
    (fun t s s' hag => Gsym_agree _ t s s' hag) _
  have hP0 := fun σ hσc hσJ => hP0_FQ k (nEL e₀) ((algebraMap ℂ (M (r : ℂ))).comp κ) hκc σ hσc hσJ
  have hInvW : ∀ p ps (b b' : BSt (FQ k) (FQ (k + nEL e₀))),
      hasW (lastGo (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms (p :: ps) b)
        = false →
      bstep (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms b p = .go b' →
      hasW (lastGo (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms ps b')
        = false := fun p ps b b' hI h => by simpa only [lastGo, h] using hI
  have hPW : ∀ (C : CExp (M (r : ℂ))) evW s', PushOK (cfFQ rep k (nEL e₀))
      ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) C evW (X (r : ℂ)) e₀ s' rn
      (fun ps b => hasW (lastGo (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
        e₀.subterms ps b) = false) := by
    intro C evW s' p ps b b' _ hI h hw'
    exfalso
    simp only [lastGo, h] at hI
    obtain ⟨⟨R, hR, -⟩, -⟩ := chain_prefix rn _ _ ps b'
    unfold hasW at hI hw'
    rw [hR, List.any_append, Bool.or_eq_false_iff] at hI
    rw [hI.1] at hw'
    cases hw'
  have hsc := symbols_const (cf := cfFQ rep k (nEL e₀)) hι (expC (cS r) hdivS) (compat_expC hdivS)
    hdivS hloc hshift (X_deriv _) hP0 (some []) _ hInvW (hPW _ _) hWF
    (hNJ.trans hJt) s hsl (fun t ht => hs t (hsl ▸ ht))
  obtain ⟨P0, hι0, hσ0⟩ := hP0 s hsc (fun i hi => List.getD_eq_default _ _ (by
    have h4 := hNJ.trans hJt
    rw [show (cfFQ rep k (nEL e₀)).J = nEL e₀ from rfl] at h4
    rw [hsl]; omega))
  obtain ⟨W0⟩ := init_WInv (cf := cfFQ rep k (nEL e₀)) (e₀ := e₀) (expC (cS r) hdivS) (X_deriv _)
    hι0 hσ0 (some [])
  obtain ⟨⟨WF⟩, -⟩ := walk_W hι (compat_expC hdivS) hdivS
    hloc hshift s
    _ hInvW (hPW _ _ _)
    _ _ W0 (fun pa hpa => by cases hpa) rfl (by intro pa hpa; cases hpa) List.pairwise_lt_range hWF
    (fun t _ ht => hs t (hsl ▸ ht))
  exact bstep_undef_W hι hloc (compat_expC hdivS) hdivS WF
    (lastGo_AnnR hι hloc rn _ _ (fun pa hpa => by cases hpa)) h1.symm (fun h => by
      have h' : hasW bf = false := hWf
      rw [h'] at h; cases h)

end FQ

end Risch.TB.W0

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

/-- **TB-S6's `undefined` clause** (pinned by the statement check, in `Risch.TB`): an `undefined`
refusal means the input is defined at no real point. -/
theorem buildFQ_undefined (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀ :=
  W0.buildFQ_undefined rep k e₀ h

end Risch.TB

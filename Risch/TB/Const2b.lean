import Risch.TB.Walk0

/-!
# ADR 0055 stage 2b-ii: the symbols' values are constants (the constancy induction)

The base specialization reads the symbols as constants, so the values the rule `Gsym` gives must be
constants. Entry by entry: entry `t`'s value is computed at the step creating it from the run's
state, which carries the invariant for the symbol vector padded below `t` (constant by induction);
there the new constant is a specialized `cst c`, whose derivative is `0`, and `E`/`Lg` of a constant
are constants (ADR 0055, "The constancy induction").
-/

namespace Risch.TB.W0

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

set_option linter.unusedSectionVars false

section Const

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {evW : LW K → L} {X : L} {e₀ : ExprK K₀} {s : List L}

/-- **The new entry's value is a constant.** -/
theorem newVal_const {C : CExp L} {b b' : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) (hNV : NewVal W b')
    (hi : b.L.length < b'.L.length) :
    (symVal C (b'.L[b.L.length]'hi)
      ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0)))′ = 0 := by
  obtain ⟨-, c, hc, hcase⟩ := hNV hi
  have hd : (F W.P (LvlK.cst b.s.n c))′ = 0 := by
    rw [← F_deriv hc, Risch.StructureK.D_cst, F_zero]
  rcases hcase with ⟨hA, he⟩ | ⟨hA, hE⟩
  · rw [he, C.deriv_E _ hA, hd, zero_mul]
  · have h := C.deriv_E _ hA
    rw [hE, hd] at h
    exact (mul_eq_zero.mp h.symm).resolve_right fun h0 => C.E_ne _ hA (hE.trans h0)

/-- **`Gsym` at a chain state**: with `F` extending `b'` (annotations by visits at positions not in
`b'`'s, creation positions, ledger), entry `t` of `F` reads what `b'`'s shadow says. -/
theorem gsym_prefix {C : CExp L} {F b' : BSt K₀ K} {R : List (ℕ × AnnC K)} {E : List ℕ} {Lr : List (LedgerE K)}
    (hR : F.anns = b'.anns ++ R) (hE : F.epos = b'.epos ++ E) (hLr : F.L = b'.L ++ Lr)
    (hb'E : ∀ pa ∈ b'.anns, pa.1 ∉ E) {t : ℕ} (s' : List L) (hi : t < b'.L.length)
    (hlen' : t < (shadow κ'' S C evW X e₀ s' b'.epos b'.anns).ent.length) :
    symVal C (F.L[t]'(by rw [hLr, List.length_append]; omega))
        ((shadow κ'' S C evW X e₀ s' F.epos F.anns).ent.getD t (0, 0)) =
      symVal C (b'.L[t]'hi) ((shadow κ'' S C evW X e₀ s' b'.epos b'.anns).ent.getD t (0, 0)) := by
  rw [List.getElem_of_eq hLr, List.getElem_append_left hi]
  congr 1
  have hdec : shadow κ'' S C evW X e₀ s' F.epos F.anns =
      R.foldl (shStep κ'' S C evW X e₀ s' (b'.epos ++ E)) (shadow κ'' S C evW X e₀ s' b'.epos b'.anns) := by
    unfold shadow
    rw [hR, hE, List.foldl_append, shadow_epos_list κ'' S C evW X e₀ _ b'.epos E b'.anns _ hb'E]
  rw [hdec]
  exact fold_ent_prefix κ'' S C evW X e₀ _ _ R _ _ hlen'

/-- **Entry `T`'s value is a constant**, given the rule below `T`: the walk carries the invariant up
to the step creating entry `T`, whose new value is a constant (`newVal_const`). -/
theorem walk_const (hι : Function.Injective cf.ι) (C : CExp L) (hcomp : Compat S C)
    (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X) {rn : BRun K} (hshift : rn.shift = [])
    (s : List L) (T : ℕ) (Inv : List ℕ → BSt K₀ K → Prop)
    (hInv : ∀ p ps b b', Inv (p :: ps) b → bstep cf rn (e₀.mapC cf.ι).subterms e₀.subterms b p = .go b' →
      Inv ps b')
    (hP : PushOK cf κ'' S C evW X e₀ s rn Inv) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), WInv cf κ'' S C evW X e₀ s b → AnnR κ'' S X e₀ b.anns →
      b.epos.length = b.L.length →
      (∀ pa ∈ b.anns, ∀ q ∈ ps, pa.1 < q) → ps.Pairwise (· < ·) →
      Inv ps b →
      (∀ t, b.L.length ≤ t → t < T →
        t < (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b).L.length →
        s.getD t 0 = Gsym κ'' S C evW X e₀ (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b) t s) →
      b.L.length ≤ T → T < (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b).L.length →
      (Gsym κ'' S C evW X e₀ (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b) T s)′ = 0
  | [], b, _, _, _, _, _, _, _, hbT, hT => by simp only [lastGo] at hT; omega
  | p :: ps, b, W, hAR, hep, hpos, hsort, hW, hfix, hbT, hT => by
    simp only [lastGo] at hfix hT ⊢
    cases h : bstep cf rn (e₀.mapC cf.ι).subterms e₀.subterms b p
    case go b' =>
      rw [h] at hfix hT
      simp only at hfix hT ⊢
      set F := lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b'
      obtain ⟨⟨R, hR, hRp⟩, ⟨E, hE, hEp⟩, ⟨Lr, hLr⟩⟩ := chain_prefix rn _ _ ps b'
      obtain ⟨⟨R1, hR1, hR1p⟩, -⟩ := bstep_go_facts h
      have hsort' := List.pairwise_cons.mp hsort
      have hpos' : ∀ pa ∈ b'.anns, ∀ q ∈ ps, pa.1 < q := by
        intro pa hpa q hq
        rw [hR1] at hpa
        rcases List.mem_append.mp hpa with hpa | hpa
        · exact hpos pa hpa q (List.mem_cons_of_mem _ hq)
        · rw [hR1p pa hpa]; exact hsort'.1 q hq
      have hb'E : ∀ pa ∈ b'.anns, pa.1 ∉ E := fun pa hpa hE' =>
        lt_irrefl _ (hpos' pa hpa _ (hEp _ hE'))
      have hstep := bstep_W hι hcomp hdiv hAR hdef hshift W hep
        (fun pa hpa h' => lt_irrefl _ (h' ▸ hpos pa hpa p List.mem_cons_self)) h
        (fun h' => hP p ps b b' W hW h h')
      obtain ⟨R2, hR2, hR2l⟩ := bstep_go_grow h
      have hR2l' : R2.length ≤ 1 := hR2l.trans (by split <;> simp)
      have hb'l : b'.L.length = b.L.length + R2.length := by rw [hR2, List.length_append]
      have hFl : F.L.length = b'.L.length + Lr.length := by rw [hLr, List.length_append]
      by_cases hTb : b'.L.length ≤ T
      · obtain ⟨⟨W'⟩, hep'⟩ := hstep.2 (fun hi hlen' => by
          have hF := hfix b.L.length le_rfl (by omega) (by omega)
          rw [hF, Gsym, dif_pos (by omega), gsym_prefix hR hE hLr hb'E _ hi hlen'])
        exact walk_const hι C hcomp hdiv hdef hshift s T Inv hInv hP ps b' W' (bstep_AnnR hι hdef h hAR) hep'
          hpos' hsort'.2 (hInv p ps b b' hW h)
          (fun t ht ht' ht'' => hfix t (by omega) ht' ht'') hTb hT
      · obtain ⟨b₁, W₁, hb₁L, hNV⟩ := hstep.1
        have hbT' : b₁.L.length = T := by rw [hb₁L]; omega
        have hi : b₁.L.length < b'.L.length := by rw [hb₁L]; omega
        have hc := newVal_const W₁ hNV hi
        rw [Gsym, dif_pos hT]
        obtain ⟨hlen', -⟩ := hNV hi
        subst hbT'
        rw [gsym_prefix hR hE hLr hb'E _ hi hlen']
        exact hc
    all_goals
      rw [h] at hT
      simp only at hT
      omega

/-- **The initial invariant** from a base specialization reading the input's constants by `κ''` and
the symbols by `s`. -/
theorem init_WInv (C : CExp L) {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} (hX : X′ = 1)
    (hι0 : ∀ c₀, cf.ι c₀ ∈ P0.A ∧ F P0 (cf.ι c₀) = κ'' c₀)
    (hσ0 : ∀ i, cf.σ.getD i 0 ∈ P0.A ∧ F P0 (cf.σ.getD i 0) = s.getD i 0)
    (L0 : Option (List (LedgerE K₀))) :
    Nonempty (WInv cf κ'' S C evW X e₀ s
      (⟨StC.init, [], [], [], [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩ : BSt K₀ K)) := by
  obtain ⟨I⟩ := SpecInvR.init (P0 := P0) (κ'' := κ'') (e₀ := e₀) (S := S) (C := C) hX
  refine ⟨⟨I.P, I.hx, fun c₀ => ?_, fun i => ?_, I.hval, fun j => Fin.elim0 j,
    fun i hi => by simp at hi, fun j => Fin.elim0 j, rfl, ⟨rfl, rfl, rfl⟩⟩⟩
  · obtain ⟨h1, h2⟩ := hι0 c₀
    obtain ⟨g1, g2⟩ := I.hc _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨h1, h2⟩ := hσ0 i
    obtain ⟨g1, g2⟩ := I.hc _ h1
    exact ⟨g1, g2.trans h2⟩

/-- **The constancy induction** (ADR 0055, 2b-ii): if the run's symbol values follow the rule
`Gsym` read off the pass's last state `F`, and every vector of constants (zero beyond `J`) has a
base specialization, then every symbol value is a constant. -/
theorem symbols_const (hι : Function.Injective cf.ι) (C : CExp L) (hcomp : Compat S C)
    (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X) {rn : BRun K} (hshift : rn.shift = [])
    (hX : X′ = 1)
    (hP0 : ∀ σ : List L, (∀ i, (σ.getD i 0)′ = 0) → (∀ i, cf.J ≤ i → σ.getD i 0 = 0) →
      ∃ P0 : Const.LocalSpec (0 : Derivation ℤ K K) L, (∀ c₀, cf.ι c₀ ∈ P0.A ∧ F P0 (cf.ι c₀) = κ'' c₀) ∧
        ∀ i, cf.σ.getD i 0 ∈ P0.A ∧ F P0 (cf.σ.getD i 0) = σ.getD i 0)
    (L0 : Option (List (LedgerE K₀)))
    (Inv : List ℕ → BSt K₀ K → Prop)
    (hInv : ∀ p ps b b', Inv (p :: ps) b → bstep cf rn (e₀.mapC cf.ι).subterms e₀.subterms b p = .go b' →
      Inv ps b')
    (hP : ∀ s', PushOK cf κ'' S C evW X e₀ s' rn Inv)
    (hW : Inv (List.range (e₀.mapC cf.ι).subterms.length)
      ⟨StC.init, [], [], [], [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩)
    (hNJ : (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms (List.range (e₀.mapC cf.ι).subterms.length)
      ⟨StC.init, [], [], [], [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩).L.length ≤ cf.J)
    (s : List L)
    (hsl : s.length = (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms
      (List.range (e₀.mapC cf.ι).subterms.length)
      ⟨StC.init, [], [], [], [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩).L.length)
    (hs : ∀ t < s.length, s.getD t 0 = Gsym κ'' S C evW X e₀ (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms
      (List.range (e₀.mapC cf.ι).subterms.length)
      ⟨StC.init, [], [], [], [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩) t s) :
    ∀ t, (s.getD t 0)′ = 0 := by
  set b0 : BSt K₀ K := ⟨StC.init, [], [], [], [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩
  set F := lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms (List.range (e₀.mapC cf.ι).subterms.length) b0
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases htN : t < s.length
    swap
    · rw [List.getD_eq_default _ _ (by omega)]; exact Derivation.map_zero _
    set σ := padTo s t
    have hσc : ∀ i, (σ.getD i 0)′ = 0 := by
      intro i
      by_cases hi : i < t
      · rw [padTo_getD s t i hi]; exact ih i hi
      · rw [List.getD_eq_default _ _ (by simp [σ, padTo]; omega)]; exact Derivation.map_zero _
    have hσJ : ∀ i, cf.J ≤ i → σ.getD i 0 = 0 := by
      intro i hi
      rw [List.getD_eq_default _ _ (by simp [σ, padTo]; omega)]
    obtain ⟨P0, hι0, hσ0⟩ := hP0 σ hσc hσJ
    obtain ⟨W0'⟩ := init_WInv (cf := cf) (S := S) (e₀ := e₀) C hX hι0 hσ0 L0
    have hagree : ∀ t' ≤ t, AgreeBelow s σ t' := fun t' ht' i hi =>
      (padTo_getD s t i (by omega)).symm
    have hc := walk_const hι C hcomp hdiv hdef hshift σ t Inv hInv (hP σ) _ b0 W0' (fun pa hpa => by simp [b0] at hpa) rfl
      (fun pa hpa => by simp [b0] at hpa) List.pairwise_lt_range hW
      (fun t' _ ht' ht'' => by
        rw [padTo_getD s t t' ht', hs t' (by omega), Gsym_agree F t' s σ (hagree t' ht'.le)])
      (Nat.zero_le _) (lt_of_lt_of_eq htN hsl)
    rw [hs t htN, Gsym_agree F t s σ (hagree t le_rfl)]
    exact hc

end Const

end Risch.TB.W0

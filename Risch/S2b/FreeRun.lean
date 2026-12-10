import Risch.S2b.Claim

/-!
# ADR 0051 S2b-P2: the free-ledger lemma (known debt 27, steps 3–4: without F2)

The builder's certificate on the headline's scope (`S2bInR` v4: `sfIn`, no log in an exp's argument)
has a free ledger. Its ledger is a finished pass's:
- pass 1's under reached choices, which on the widened scope is its uncharged pass (the strictly
  increasing claim, `reached_final`);
- or pass 2's (the shift pass), which runs uncharged (option (S)) from pass 1's ledger
  (`pass_free`).

Along an uncharged pass the ledger's exponents stay independent (`bstep_go_LIndF`, F1 on the
widened scope) and its log entries free (`bstep_go_logfr`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.R3
  Risch.TB.L5 Risch.TB.Sat Risch.TB.AI Risch.Analytic CompPoly
open scoped Differential

section Top

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem setFlags_map {β : Type} (L : List (LedgerE K)) (vs : List (ℕ × AnnC K)) (f : LedgerE K → β)
    (hf : ∀ j c b ab ab', f (.logK j c b ab) = f (.logK j c b ab')) :
    (setFlags L vs L).map f = L.map f := by
  unfold setFlags
  rw [List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 L, List.map_map]
  refine List.map_congr_left fun ei _ => ?_
  rcases ei with ⟨e, i⟩
  cases e with
  | logK j c b ab => exact hf j c b _ ab
  | expK _ _ => rfl

theorem logBs_setFlags (L : List (LedgerE K)) (vs : List (ℕ × AnnC K)) :
    logBs (setFlags L vs L) = logBs L := by
  unfold logBs setFlags
  rw [List.filterMap_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 L, List.filterMap_map]
  congr 1
  funext ei
  rcases ei with ⟨e, i⟩
  cases e <;> rfl

end Top

/-- **The free-ledger lemma** (S2b-P2; widened at known debt 27's steps 3–4). On the headline's
scope (`sfIn`, no log in an exp's argument), for a lawful representative and real parameters in
class, every certificate the builder returns has a free ledger, with nonzero log entries. -/
theorem buildFQ_ledgerFree (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k : ℕ)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger ∧ ∀ x ∈ logBs c.ledger, x ≠ 0 := by
  have hι : Function.Injective (liftHom k (nEL e₀)) := (liftHom k (nEL e₀)).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfin
  have hnl' := noLogArg_of (J := nEL e₀) hι hnl
  set cf := cfFQ rep k (nEL e₀) with hcf
  set sub := (e₀.mapC cf.ι).subterms with hsubdef
  have key : ∃ bb : BSt (FQ k) (FQ (k + nEL e₀)), (LogFr bb ∧
      ListInd (bb.L.map (·.a (symsFQ k (nEL e₀))))) ∧ c.ledger = setFlags bb.L bb.anns bb.L := by
    unfold buildFQ buildC buildCT at hb
    dsimp only at hb
    rcases loopA_spec (cf := cf) (sub := sub) (sub0 := e₀.subterms) (fuelOf e₀) {} false
        BSt.init .init with ⟨bb, hf⟩ | ⟨bb, hf⟩ | ⟨hreach, hbp, hgf⟩
    · split at hb
      · rename_i hla; rw [hla] at hf; cases hf; split_ifs at hb <;> simp at hb
      all_goals (rename_i hla; rw [hla] at hf; cases hf)
    · split at hb
      · rename_i hla; rw [hla] at hf; cases hf; split_ifs at hb <;> simp at hb
      all_goals (rename_i hla; rw [hla] at hf; cases hf)
    split at hb
    · split_ifs at hb <;> simp at hb
    all_goals first
      | (rename_i hla; rw [hla] at hgf; exact hgf.elim)
      | skip
    rename_i b1 rn tw hla
    rw [hla] at hbp hreach
    obtain ⟨hscale, hlc⟩ := reached_scale (φ := liftHom k (nEL e₀)) hι κ (fun _ => rfl)
      (fun y hy => ANZ.of_Pc hy) hdef hsf hch hreach
    have hsp : rn.splitAt = [] :=
      reached_noS (φ := liftHom k (nEL e₀)) hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf
        hch hnl' hreach
    have hed := (reached_runOK hreach).2.2
    obtain ⟨hI1, hF1⟩ := reached_final rep hrep κ r hdef hch hsfin hnl hreach hbp
    have one : ∀ c', c' = b1.cert cf sub ∨ c' = { b1.cert cf sub with descent := none } →
        ∃ bb : BSt (FQ k) (FQ (k + nEL e₀)), (LogFr bb ∧
          ListInd (bb.L.map (·.a (symsFQ k (nEL e₀))))) ∧ c'.ledger = setFlags bb.L bb.anns bb.L := by
      rintro c' (rfl | rfl)
      · exact ⟨b1, ⟨hI1.2.2.1, (hF1 b1.L (List.prefix_refl _)).2.2⟩, rfl⟩
      · exact ⟨b1, ⟨hI1.2.2.1, (hF1 b1.L (List.prefix_refl _)).2.2⟩, rfl⟩
    split_ifs at hb
    · rcases List.mem_cons.1 (pickC_mem _ _ _ _ hb) with rfl | hm
      · exact one _ (.inl rfl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact one _ (.inr hm)
    · split at hb
      · rename_i b2 hb2
        obtain ⟨-, hlf2, hAI2⟩ := pass_free rep hrep κ r hdef hsfin hnl
          (rn := { rn with shift := shiftsOf cf b1, charged := [] }) hscale hlc hsp rfl hed
          hI1.2.1 hI1.2.2.1 (fun Lf hpre => ⟨(hF1 Lf hpre).2.1, (hF1 Lf hpre).2.2⟩) hb2
        split_ifs at hb
        · have hm := pickC_mem _ _ _ _ hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact ⟨b2, ⟨hlf2, hAI2⟩, rfl⟩
          · exact one _ (.inl rfl)
          · exact one _ (.inr rfl)
        · have hm := pickC_mem _ _ _ _ hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact one _ (.inl rfl)
          · exact one _ (.inr rfl)
      · have hm := pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact one _ (.inl rfl)
        · exact one _ (.inr rfl)
  obtain ⟨bb, ⟨hlf, hAI⟩, hled⟩ := key
  rw [hled]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [logBs_setFlags]; exact hlf.1.indep
  · intro rv hrv
    have hm := setFlags_map bb.L bb.anns (·.a (symsFQ k (nEL e₀))) (fun _ _ _ _ _ => rfl)
    revert rv
    rw [hm]
    exact fun rv hrv => hAI.sum_eq_zero rv hrv
  · rw [logBs_setFlags]; exact hlf.2

end Risch.S2b

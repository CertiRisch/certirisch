import Risch.TB.NL.Ev
import Risch.TB.NL.Complete
import Risch.TB.SF

/-!
# ADR 0063 S3-S1: on a `NoLedgerRun` input the certificate is witness-free with an empty ledger

Pass 1 ends `.go b1` at a reached choice (`loopA_spec`); `NoLedgerRun` gives `b1.L = []` and no
witness generator; then `b1.ev = []` (`NL.bpass_ev`), so `buildCT` picks among pass 1's candidates,
whose visit is `b1.anns` and whose ledger is `setFlags [] … = []` (`pass1_replay`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I

/-- **S3-S1.** -/
theorem buildFQ_noLedger_cert (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    c.hasW = false ∧ c.ledger = [] := by
  set sub := (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms with hsubdef
  unfold buildFQ buildC buildCT at hb
  dsimp only at hb
  rcases loopA_spec (cf := cfFQ rep k (nEL e₀)) (sub := sub) (sub0 := e₀.subterms) (fuelOf e₀) {} false
      BSt.init .init with ⟨bb, hf⟩ | ⟨bb, hf⟩ | ⟨hrn, hbp, hgf⟩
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
  rw [hla] at hbp hrn
  dsimp only at hbp hrn
  obtain ⟨hL, hW⟩ := NL.NoLedgerRun.reached h hrn
  rw [hbp] at hL hW
  change b1.L = [] at hL
  change NL.hasW b1 = false at hW
  have hev : b1.ev = [] := NL.bpass_ev hbp hL
  simp only [hev, ite_true] at hb
  have hmem := SF.pickC_mem _ _ _ _ hb
  obtain ⟨hfl, -⟩ := SF.pass1_replay (cfFQ rep k (nEL e₀)) rn e₀ hbp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨hW, by show setFlags b1.L b1.anns b1.L = []; rw [hfl, hL]⟩
  · exact ⟨hW, by show setFlags b1.L b1.anns b1.L = []; rw [hfl, hL]⟩

end Risch.S2b

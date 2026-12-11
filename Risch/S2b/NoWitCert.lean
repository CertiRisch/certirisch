import Risch.TB.NL.NoWit
import Risch.S2b.NoLedgerCert

/-!
# ADR 0063 S4-S4, the pass-1 half: on a witness-free run a certificate without a descent is pass 1's

Pass 1 ends `.go b1` at a reached choice (`loopA_spec`). `buildCT` picks among pass 2's certificate
(only if it has a descent) and pass 1's two (`c1`, and `c1` without its descent). A picked certificate
without a descent is therefore one of pass 1's: its visit is `b1.anns` (no witness generator, by
`NoWitRun`) and its ledger `setFlags b1.L b1.anns b1.L = b1.L` (`pass1_replay`).

S4-S4's other half (a certificate **with** a descent, possibly pass 2's, has no witness generator)
needs pass 2's annotations and is stage 4.3's.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I

/-- **S4-S4, the no-descent half.** -/
theorem buildFQ_noWit_cert_nodesc (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :
    c.hasW = false ∧ ∃ rn,
      Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn ∧
      c.ledger = (BR.st (bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
        e₀.subterms [] [] (some []))).L := by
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
  have hW := NL.NoWitRun.reached h hrn
  rw [hbp] at hW
  change NL.hasW b1 = false at hW
  obtain ⟨hfl, -⟩ := SF.pass1_replay (cfFQ rep k (nEL e₀)) rn e₀ hbp
  have hst : (BR.st (bpass (cfFQ rep k (nEL e₀)) rn sub e₀.subterms [] [] (some []))).L = b1.L := by
    rw [hbp]; rfl
  -- a pass-1 candidate has the claimed properties
  have one : ∀ c', (c' = b1.cert (cfFQ rep k (nEL e₀)) sub ∨
      c' = { b1.cert (cfFQ rep k (nEL e₀)) sub with descent := none }) →
      c'.hasW = false ∧ ∃ rn',
        Reached (cfFQ rep k (nEL e₀)) sub e₀.subterms rn' ∧
        c'.ledger = (BR.st (bpass (cfFQ rep k (nEL e₀)) rn' sub e₀.subterms [] [] (some []))).L := by
    rintro c' (rfl | rfl)
    · exact ⟨hW, rn, hrn, by rw [hst]; show setFlags b1.L b1.anns b1.L = b1.L; exact hfl⟩
    · exact ⟨hW, rn, hrn, by rw [hst]; show setFlags b1.L b1.anns b1.L = b1.L; exact hfl⟩
  split_ifs at hb
  · have hm := SF.pickC_mem _ _ _ _ hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact one c hm
  · split at hb
    · split_ifs at hb with hds
      · have hm := SF.pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | hm
        · rw [hd] at hds; simp at hds
        · exact one c hm
      · have hm := SF.pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact one c hm
    · have hm := SF.pickC_mem _ _ _ _ hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact one c hm

/-- **ADR 0063 S4-S4. On a witness-free run, a built certificate has no witness generator, and if it
has no descent its ledger is a reached pass-1 ledger** (pass 1's last). Pass 2's certificate is taken
only when it carries no witness generator (D1(a), the lead 2026-12-11). -/
theorem buildFQ_noWit_cert (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    c.hasW = false ∧ (c.descent = none → ∃ rn,
      Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn ∧
      c.ledger = (BR.st (bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
        e₀.subterms [] [] (some []))).L) := by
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
  have hW := NL.NoWitRun.reached h hrn
  rw [hbp] at hW
  change NL.hasW b1 = false at hW
  obtain ⟨hfl, -⟩ := SF.pass1_replay (cfFQ rep k (nEL e₀)) rn e₀ hbp
  have hst : (BR.st (bpass (cfFQ rep k (nEL e₀)) rn sub e₀.subterms [] [] (some []))).L = b1.L := by
    rw [hbp]; rfl
  -- a pass-1 candidate has the claimed properties
  have one : ∀ c', (c' = b1.cert (cfFQ rep k (nEL e₀)) sub ∨
      c' = { b1.cert (cfFQ rep k (nEL e₀)) sub with descent := none }) →
      c'.hasW = false ∧ (c'.descent = none → ∃ rn',
        Reached (cfFQ rep k (nEL e₀)) sub e₀.subterms rn' ∧
        c'.ledger = (BR.st (bpass (cfFQ rep k (nEL e₀)) rn' sub e₀.subterms [] [] (some []))).L) := by
    rintro c' (rfl | rfl)
    · exact ⟨hW, fun _ => ⟨rn, hrn, by rw [hst]; show setFlags b1.L b1.anns b1.L = b1.L; exact hfl⟩⟩
    · exact ⟨hW, fun _ => ⟨rn, hrn, by rw [hst]; show setFlags b1.L b1.anns b1.L = b1.L; exact hfl⟩⟩
  split_ifs at hb
  · have hm := SF.pickC_mem _ _ _ _ hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact one c hm
  · split at hb
    · split_ifs at hb with hds
      · have hm := SF.pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | hm
        · rw [Bool.and_eq_true] at hds
          refine ⟨?_, fun hd => ?_⟩
          · have h2 := hds.2
            unfold RepCertC.hasW
            revert h2
            cases List.any _ _ <;> decide
          rw [hd] at hds; simp at hds
        · exact one c hm
      · have hm := SF.pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact one c hm
    · have hm := SF.pickC_mem _ _ _ _ hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact one c hm

end Risch.S2b

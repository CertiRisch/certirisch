import Risch.S2b.RadOK

/-!
# ADR 0064 N1-S4 (R3): the assembly, modulo R2

On an N1 input the builder's certificate is a reached pass's (`buildFQ_pass1`); without a descent and
a free whole ledger, the zero-log hook passes to the radical route, whose single candidate
(`gensOf_some`, `reduceTop_ok` under `hypRad_of_N1`) passes the run's four checks once its free entries
pass `freeE` (R2, taken as a hypothesis: N1-S4's known debt). Every part is decided
(`rischDyn_decided`), so the run decides (`runE_total_N1`), and N1-S4 holds modulo R2
(`integrateE_completeOn_N1_of_R2`).
-/

namespace Risch.S2b
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b.RadDyn Risch.Analytic Risch.Roots
open Risch.Build (ExpLog)
open scoped Differential

set_option maxHeartbeats 1600000 in
/-- **(R3) The radical route decides an N1 input** whose free entries pass `freeE` (R2, a hypothesis
here: N1-S4's known debt). -/
theorem relRoute_decided_N1 (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) {k : ℕ}
    (e₀ : ExprK (FQ k)) (hS : S2bInN1 rep e₀) (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (hc : buildFQ rep k e₀ = .ok c) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none)
    (hfe : freeE rep ptDyn k (nEL e₀) o.ledger = false)
    (hR2 : ∀ gens ders, RadDyn.gensOf c.ledger (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).1
      (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).2 = some (gens, ders) →
      freeE rep ptDyn k (nEL e₀) (c.ledger.filter fun ent => !(RadCert.mk gens ders).dep.contains ent.idx) = true) :
    (integrateE.relRoute (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn ptDyn true rep e₀
      c o h hd).Decided := by
  classical
  obtain ⟨⟨-, -⟩, hNW, hRF, hK, κ, r, hκ, hdef, -, hLI⟩ := hS
  have hcd := repOfC_descent_none h hd
  obtain ⟨hW, -⟩ := buildFQ_noWit_cert_nodesc rep k e₀ hNW hc hcd
  obtain ⟨rn, b1, hrn, hbp, hvis, hled⟩ := buildFQ_pass1 rep k e₀ hc hcd
  obtain ⟨v, -, ho⟩ := out_of_pass1 rep k e₀ hbp hvis hled h hd
  obtain ⟨s', -, -, hreg, v', -, ho'⟩ := repOfC_ok_none h hd
  have hregO : IsRegularTowerK o.T := by rw [ho']; exact hreg
  have hsh : ∀ y ∈ b1.s.sh, y = 0 := by
    have h0 := hbp
    unfold bpass at h0
    exact bpass_go_sh (Ex.reached_shift hrn) _ _ _ (fun y hy => by simp [StC.init] at hy) h0
  have hst : BR.st (bpass (cfFQ rep k (nEL e₀)) rn ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms)
      e₀.subterms [] [] (some [])) = b1 := by rw [hbp]; rfl
  subst ho
  -- the Smith-form certificate
  obtain ⟨⟨gens, ders⟩, hg⟩ := RadDyn.gensOf_some (free := (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ b1.L).1)
    (deps := (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ b1.L).2) b1.L
  have hdep := RadDyn.gensOf_dep b1.L hg
  have hR2' := hR2 gens ders (by rw [hled]; exact hg)
  rw [hled] at hR2'
  -- no dependent entry: the whole ledger is free (contradiction)
  by_cases hdeps : (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ b1.L).2 = []
  · exfalso
    have : (RadCert.mk gens ders).dep = [] := by rw [hdep, hdeps]; rfl
    rw [this] at hR2'
    simp only [List.contains_nil, Bool.not_false, List.filter_true] at hR2'
    rw [hR2'] at hfe; cases hfe
  -- the certificate's checks
  have hrcC := radCert_check_ok rep k (cfFQ rep k (nEL e₀)).σ b1.L (checkHyps_of_pass rep e₀ hRF hrn hbp) hg
  have htf : ∀ j ∈ (RadCert.mk gens ders).dep, towerFreeOfVar canonRep (symVar k j) b1.s.T = true := by
    intro j hj
    have hR1 := hRF rn hrn
    dsimp only at hR1
    rw [hst] at hR1
    rw [hdep] at hj
    exact hR1.1 j hj
  have hyp := hypRad_of_N1 rep e₀ κ r hLI hK hrn hbp hg hrcC hsh
  rw [← hvis] at hyp
  obtain ⟨sc, hrt, hchk⟩ := reduceTop_ok rep e₀ c _ h hW (RadCert.mk gens ders) hrcC htf hsh κ
    (const_deriv (r : ℂ)) (cS r) (X (r : ℂ)) (X_deriv (r : ℂ)) hdef hregO hyp
  have hk : (k + nEL e₀) - (cfFQ rep k (nEL e₀)).σ.length = k := by
    simp [cfFQ, symsFQ]
  have hrad : RadDyn.radDyn (n := b1.s.n) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms c.visit
      (cfFQ rep k (nEL e₀)).σ b1.L v = [(RadCert.mk gens ders, sc)] := by
    unfold RadDyn.radDyn
    simp only [hk, hdeps, ↓reduceIte, hg, hrt]
  have hok : ((RadCert.mk gens ders).check rep k (cfFQ rep k (nEL e₀)).σ b1.L &&
      sc.check k (cfFQ rep k (nEL e₀)).σ b1.L (RadCert.mk gens ders) v &&
      (RadCert.mk gens ders).dep.all (fun j => towerFreeOfVar canonRep (symVar k j) b1.s.T) &&
      freeE rep ptDyn k (nEL e₀) (b1.L.filter fun ent => !(RadCert.mk gens ders).dep.contains ent.idx)) = true := by
    simp only [hrcC, hchk, hR2', Bool.and_true, Bool.true_and, List.all_eq_true]
    exact htf
  have hT : checkTowerS b1.s.T = .regular := (checkTowerS_regular_iff _).mpr hregO
  unfold integrateE.relRoute
  simp only [Bool.not_true, Bool.false_or, hW, Bool.false_eq_true, ↓reduceIte]
  unfold radRoute
  simp only [relDyn, hrad, List.find?_cons, hok]
  have hdec : ∀ fi : LvlK (FQ (k + nEL e₀)) b1.s.n,
      decidedR (rischK₀E (E1b.RunParamsE.dyn (rootFinderFQ (k := k + nEL e₀) rep)) checkTowerS b1.s.T fi) :=
    fun fi => rischDyn_decided rep hrep (k + nEL e₀) b1.s.T fi hT
  refine (Classical.em _).elim (fun hall => Or.inl hall) (fun hall => Or.inr ?_)
  rw [List.all_eq_true] at hall
  push_neg at hall
  obtain ⟨pr, hpr, hni⟩ := hall
  refine List.any_eq_true.mpr ⟨pr, hpr, ?_⟩
  obtain ⟨fi, -, hfi⟩ := List.mem_map.mp hpr
  subst hfi
  have hd := hdec fi
  revert hni hd
  generalize rischK₀E _ _ b1.s.T fi = res
  cases res <;> simp [decidedR]

/-- **(R3) The builder's route decides an N1 input**, given R2. -/
theorem fromBuilder_decided_N1 (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) {k : ℕ}
    (e₀ : ExprK (FQ k)) (hS : S2bInN1 rep e₀)
    (hR2 : ∀ c : RepCertC (FQ k) (FQ (k + nEL e₀)), buildFQ rep k e₀ = .ok c → c.descent = none →
      ∀ gens ders, RadDyn.gensOf c.ledger (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).1
        (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).2 = some (gens, ders) →
        freeE rep ptDyn k (nEL e₀) (c.ledger.filter fun ent => !(RadCert.mk gens ders).dep.contains ent.idx) = true) :
    (integrateE.fromBuilder (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn
      zrDyn ptDyn true (towerBuilderFQ k) rep e₀).Decided := by
  have hS' := hS
  obtain ⟨⟨⟨κ, r, hκ, hdef, hch⟩, hsf⟩, hNW, -⟩ := hS'
  obtain ⟨c, hc⟩ := (towerBuilderFQ k).complete rep e₀ κ r hκ hdef hch (Or.inl hsf)
  have hc' : buildFQ rep k e₀ = .ok c := hc
  obtain ⟨hW, -⟩ := buildFQ_noWit_cert rep k e₀ hNW hc'
  unfold integrateE.fromBuilder
  simp only [show (towerBuilderFQ k).build rep e₀ = .ok c from hc]
  split
  · rename_i m hm
    obtain ⟨o, ho⟩ := (towerBuilderFQ k).checked rep e₀ c hc
    rw [ho] at hm; cases hm
  · rename_i o h
    unfold integrateE.runCert
    simp only [hW, Bool.false_eq_true, if_false]
    split
    · rename_i T₀ top₀ hd
      exact decided_ranAbs (rischDyn_decided rep hrep k T₀ _ (repOfC_descent_regular h hd))
    · rename_i hd
      by_cases hfe : freeE rep ptDyn k (nEL e₀) o.ledger = true
      · obtain ⟨s, -, -, hreg, v, -, ho⟩ := repOfC_ok_none h hd
        simp only [hfe, if_true, hW, Bool.false_eq_true, if_false]
        have hT : checkTowerS o.T = .regular := by
          subst ho; exact (checkTowerS_regular_iff _).mpr hreg
        exact decided_ranGen (rischDyn_decided rep hrep (k + nEL e₀) o.T _ hT)
      · simp only [Bool.not_eq_true] at hfe
        simp only [hfe, Bool.false_eq_true, if_false]
        have hz : zrDyn rep e₀ (zeroLogs o.ledger) = none := rfl
        split
        · rename_i hz'; rw [hz] at hz'; cases hz'
        · exact relRoute_decided_N1 rep hrep e₀ hS c hc' o h hd hfe
            (hR2 c hc' (repOfC_descent_none h hd))

/-- **N1-S4's totality on `S2bInN1`, given R2.** -/
theorem runE_total_N1 (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) {k : ℕ}
    (e₀ : ExprK (FQ k)) (hS : S2bInN1 rep e₀)
    (hR2 : ∀ c : RepCertC (FQ k) (FQ (k + nEL e₀)), buildFQ rep k e₀ = .ok c → c.descent = none →
      ∀ gens ders, RadDyn.gensOf c.ledger (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).1
        (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).2 = some (gens, ders) →
        freeE rep ptDyn k (nEL e₀) (c.ledger.filter fun ent => !(RadCert.mk gens ders).dep.contains ent.idx) = true) :
    (runE (towerBuilderFQ k) rep true e₀).Decided := by
  have fromB := fromBuilder_decided_N1 rep hrep e₀ hS hR2
  show (integrateE _ relDyn zrDyn ptDyn true (towerBuilderFQ k) rep e₀).Decided
  unfold integrateE
  split
  · split
    · rename_i c _ o h
      obtain ⟨s, -, -, hreg, w, -, rfl⟩ := repOfS_ok h
      exact decided_viaP (rischDyn_decided rep hrep k s.T _ ((checkTowerS_regular_iff _).mpr hreg))
    · exact fromB
  · exact fromB

/-- **N1-S4 (`integrateE_completeOn_N1`), proved modulo R2**: S2b is complete on
`S2bInW₂ ∨ S2bInN1`, provided the free entries of N1 inputs' certificates pass `freeE` (R2, N1-S4's
known debt, ADR 0064 §16.24). -/
theorem integrateE_completeOn_N1_of_R2 (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {k : ℕ}
    (hR2 : ∀ e₀ : ExprK (FQ k), S2bInN1 rep e₀ → ∀ c : RepCertC (FQ k) (FQ (k + nEL e₀)),
      buildFQ rep k e₀ = .ok c → c.descent = none →
      ∀ gens ders, RadDyn.gensOf c.ledger (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).1
        (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).2 = some (gens, ders) →
        freeE rep ptDyn k (nEL e₀) (c.ledger.filter fun ent => !(RadCert.mk gens ders).dep.contains ent.idx) = true) :
    ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1 rep e₀) (runE (towerBuilderFQ k) rep) := by
  have htot : ∀ e₀, (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1 rep e₀) e₀ → (runE (towerBuilderFQ k) rep true e₀).Decided :=
    fun e₀ hS => hS.elim (runE_total rep hrep e₀) (fun h => runE_total_N1 rep hrep e₀ h (hR2 e₀ h))
  refine ⟨integrateE_sound _ (fun m => E1b.RunParamsE.dyn_sound _) _ _ _ _ _ _,
    fun e₀ _ hS => htot e₀ hS, fun e₀ why h => ?_⟩
  cases why with
  | builder w =>
    exact (towerBuilderFQ k).refused_meaning rep e₀ w (integrateE_builder _ _ _ _ _ _ _ _ w h)
  | _ =>
    rintro ⟨-, hS⟩
    have := htot e₀ hS
    rw [h] at this
    exact this

end Risch.S2b

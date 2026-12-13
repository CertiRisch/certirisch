import Risch.S2b.RadCertCorrect
import Risch.S2b.CompleteOn
import Risch.S2b.HypIndep


/-!
# N1-S4: the run's pass-1 state

With `buildFQ_pass1` (`HypIndep`: a built certificate without a descent is a reached pass 1's own),
`out_of_pass1`: the checked output is that pass's state. `checkHyps_of_pass`:
`RadCertCorrect`'s hypotheses on such a pass, from `LInv` and `RadFlatRun` (ii), (iii).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Roots

/-- **Pass 1's ledger invariant on a finished pass** (from `bpass_go_p1`, no scope hypotheses). -/
theorem linv_of_bpass {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] (cf : BCfg K₀ K) (rn : BRun K)
    (e₀ : ExprK K₀) {b1 : BSt K₀ K}
    (h : bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []) = .go b1) : LInv cf.J b1 := by
  have h0 : P1Inv cf (e₀.mapC cf.ι).subterms [] (⟨StC.init, [], [], [], [], [], [],
      (some [] : Option (List (LedgerE K₀))).map fun L0 => (StC.init, [], L0), []⟩ : BSt K₀ K) :=
    ⟨rfl, ⟨Nat.zero_le _, fun i e he => by simp at he, fun e he => by simp at he,
      fun i hi => by simp at hi⟩, IsRegularTowerK.base, rfl⟩
  unfold bpass at h
  exact (bpass_go_p1 cf rn _ e₀.subterms _ [] _ _ h0 h).2.1

/-- **`CheckHyps` on a finished pass 1 of an N1 input**: the ledger facts from `LInv`, clauses (ii)
and (iii) from `RadFlatRun`. -/
theorem checkHyps_of_pass {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) (hR : RadFlatRun rep e₀)
    {rn : BRun (FQ (k + nEL e₀))}
    (hrn : Reached (cfFQ rep k (nEL e₀)) ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms) e₀.subterms rn)
    {b1 : BSt (FQ k) (FQ (k + nEL e₀))}
    (h : bpass (cfFQ rep k (nEL e₀)) rn ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms) e₀.subterms
      [] [] (some []) = .go b1) :
    RadDyn.CheckHyps k (cfFQ rep k (nEL e₀)).σ b1.L
      (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ b1.L).1
      (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ b1.L).2 := by
  obtain ⟨-, hidx, hdat, -⟩ := linv_of_bpass _ rn e₀ h
  have hR' := hR rn hrn
  simp only [h, BR.st] at hR'
  obtain ⟨-, hii, hiii⟩ := hR'
  refine ⟨RadDyn.splitLedger_spec _ _, fun p hp => hidx p _ (List.getElem?_eq_getElem hp),
    fun e he i c b hab => ?_, hii, hiii⟩
  have := (hdat e he i c b true hab).1
  exact Bool.noConfusion this

/-- **The checked output without a descent is pass 1's state.** -/
theorem out_of_pass1 (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) {rn : BRun (FQ (k + nEL e₀))}
    {b1 : BSt (FQ k) (FQ (k + nEL e₀))}
    (hbp : bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms [] []
        (some []) = .go b1)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hv : c.visit = b1.anns) (hl : c.ledger = b1.L)
    {o : RepOutC (FQ k) (FQ (k + nEL e₀))}
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) :
    ∃ v, b1.s.get ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms.length - 1) = some v ∧
      o = ⟨b1.s.n, b1.s.T, b1.s.val, b1.s.sh, v, b1.L, none⟩ := by
  obtain ⟨s, hw, -, -, v, hv', ho⟩ := repOfC_ok_none h hd
  obtain ⟨-, hrep⟩ := SF.pass1_replay (cfFQ rep k (nEL e₀)) rn e₀ hbp
  rw [hv, hl, hrep] at hw
  cases hw
  exact ⟨v, hv', by rw [ho, hl]⟩

end Risch.S2b

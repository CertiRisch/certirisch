import Risch.S2b.CompleteOn
import Risch.S2b.HypReal
import Risch.TB.L17

/-!
# ADR 0063 S4-S6: independence is what a `ranGen` answer needs

S4-S6 (E2 option (a), signed off 2026-12-11) for the headline's run `runE (towerBuilderFQ k) rep`.
With `ranGen`'s hypothesis reading the certificate through `κ'` (E3 option (i), `CertInAκ`):

* a `ranGen` answer of a run with the rebuild `zrNone` (`zrDyn`) carries the builder's certificate
  (`integrateE_genB`);
* without a descent that certificate is pass 1's: its visit and ledger are a reached pass's final
  state's (`buildFQ_pass1`), whose shifts are `0` (`bpass_go_sh`, from `bstep_go_sinv`);
* `LedgerIndep` gives `IndepRun`'s `κ'`, consistent with every reached pass-1 ledger; it reads the
  shifts (`0`) and the exponents (`LedgerConsistent`) into `A`, and `cS r` meets the division clause
  (`cS_div`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic Risch.Roots
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

/-- A `ranGen` answer's certificate is the builder's (untrusted helper). -/
def GenB (B : TowerBuilderFQ k) (rep : FQRep) {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Prop
  | .ranGen c .. => B.build rep e₀ = .ok c
  | _ => True

section GenB

variable (P : (m : ℕ) → RunParamsE (FQ m))

theorem genB_relRoute (rel : RelProp) (pp : PtProp) (kummer : Bool) (B : TowerBuilderFQ k)
    (rep : FQRep) (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) :
    GenB B rep (integrateE.relRoute P rel pp kummer rep e₀ c o h hd) := by
  unfold integrateE.relRoute
  dsimp only
  repeat' split
  all_goals trivial

/-- **With the rebuild that proposes nothing, a `ranGen` answer carries the builder's certificate**
(any parameters, proposers, `kummer`, builder). -/
theorem integrateE_genB (rel : RelProp) (pp : PtProp) (kummer : Bool) (B : TowerBuilderFQ k)
    (rep : FQRep) (e₀ : ExprK (FQ k)) :
    GenB B rep (integrateE P rel zrNone pp kummer B rep e₀) := by
  have hfb : GenB B rep (integrateE.fromBuilder P rel zrNone pp kummer B rep e₀) := by
    unfold integrateE.fromBuilder
    dsimp only
    cases hb : B.build rep e₀ with
    | error w => trivial
    | ok c =>
      dsimp only
      split
      · trivial
      · next o h =>
        unfold integrateE.runCert
        dsimp only
        repeat' split
        all_goals first
          | trivial
          | exact hb
          | exact genB_relRoute P rel pp kummer B rep e₀ c o h ‹_›
          | (exfalso; simp_all [zrNone])
  unfold integrateE
  split
  · split
    · trivial
    · exact hfb
  · exact hfb

end GenB

/-- **(S4-S6) A built certificate without a descent is pass 1's**: a reached pass ends `.go b1` with
the certificate's visit and ledger. -/
theorem buildFQ_pass1 (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :
    ∃ rn b1, Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn ∧
      bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms [] []
        (some []) = .go b1 ∧ c.visit = b1.anns ∧ c.ledger = b1.L := by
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
  obtain ⟨hfl, -⟩ := SF.pass1_replay (cfFQ rep k (nEL e₀)) rn e₀ hbp
  have one : ∀ c', (c' = b1.cert (cfFQ rep k (nEL e₀)) sub ∨
      c' = { b1.cert (cfFQ rep k (nEL e₀)) sub with descent := none }) →
      ∃ rn' b1', Reached (cfFQ rep k (nEL e₀)) sub e₀.subterms rn' ∧
        bpass (cfFQ rep k (nEL e₀)) rn' sub e₀.subterms [] [] (some []) = .go b1' ∧
        c'.visit = b1'.anns ∧ c'.ledger = b1'.L := by
    rintro c' (rfl | rfl)
    · exact ⟨rn, b1, hrn, hbp, rfl, hfl⟩
    · exact ⟨rn, b1, hrn, hbp, rfl, hfl⟩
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
          rw [hd] at hds; simp at hds
        · exact one c hm
      · have hm := SF.pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact one c hm
    · have hm := SF.pickC_mem _ _ _ _ hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact one c hm

section Sh

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- (S4-S6) A pass with no shifts keeps every shift `0`. -/
theorem bpass_go_sh {cf : BCfg K₀ K} {rn : BRun K} (hrn : rn.shift = []) {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} :
    ∀ (ps : List ℕ) (b b' : BSt K₀ K), (∀ y ∈ b.s.sh, y = 0) →
      bpass.go cf rn sub sub0 ps b = .go b' → ∀ y ∈ b'.s.sh, y = 0
  | [], b, b', hI, h => by rw [bpass.go] at h; cases h; exact hI
  | p :: ps, b, b', hI, h => by
    rw [bpass.go] at h
    cases hst : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hst] at h
      exact bpass_go_sh hrn ps b1 b' (_root_.Risch.TB.bstep_go_sinv hrn hI hst) h
    | _ => rw [hst] at h; cases h

end Sh

/-- **S4-S6 (new; C-S1 extended; E2 option (a), signed off 2026-12-11: for the headline's run;
`ranGen`'s hypothesis as amended by E3 option (i)). Independence is exactly what a `ranGen` answer
needs**: on a witness-free run, at real parameter values where `e₀` is defined and the ledger's
constants are independent over `κ(FQ k)`, every answer's hypothesis holds, `ranGen` included. -/
theorem hyp_real_indep (rep : FQRep) (e₀ : ExprK (FQ k))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .ranRel .. => False
      | _ => True) :
    (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r) := by
  have ho := integrateE_origin (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn zrDyn
    ptDyn true (towerBuilderFQ k) rep e₀
  have hg := integrateE_genB (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn
    ptDyn true (towerBuilderFQ k) rep e₀
  change GenB (towerBuilderFQ k) rep (runE (towerBuilderFQ k) rep true e₀) at hg
  change Origin (runE (towerBuilderFQ k) rep true e₀) at ho
  revert hg; revert ho; revert hcase
  generalize runE (towerBuilderFQ k) rep true e₀ = res
  intro hcase ho hg
  cases res with
  | viaP => trivial
  | ranAbs c o h T₀ top₀ hd _ =>
    exact absorbed_nonvacuous rep k e₀ κ r hκ hdef c ho o h T₀ top₀ hd
  | ranAbsW => exact ho.elim
  | ranGenW => exact ho.elim
  | ranRel => exact hcase.elim
  | refused => trivial
  | ranGen c o h hd _ =>
    have hb : buildFQ rep k e₀ = .ok c := hg
    obtain ⟨rn, b1, hrn, hbp, hvis, hled⟩ := buildFQ_pass1 rep k e₀ hb (repOfC_descent_none h hd)
    obtain ⟨κ', hκι, hLC⟩ := indepRun_of_ledgerIndep rep e₀ κ r hi
    have hLC1 := hLC rn hrn
    rw [hbp] at hLC1
    change LedgerConsistent _ b1.L κ' (cS r) at hLC1
    obtain ⟨s, hws, -, -, v, -, hoeq⟩ := repOfC_ok_none h hd
    have hoL : o.ledger = c.ledger := by rw [hoeq]
    have hoS : o.sh = s.sh := by rw [hoeq]
    -- the re-walk is pass 1's final state
    have hrw := (SF.pass1_replay (cfFQ rep k (nEL e₀)) rn e₀ hbp).2
    rw [hvis, hled] at hws
    rw [hws] at hrw
    cases hrw
    have hsh : ∀ y ∈ b1.s.sh, y = 0 := by
      have h0 := hbp
      unfold bpass at h0
      exact bpass_go_sh (Ex.reached_shift hrn) _ _ _ (fun y hy => by simp [StC.init] at hy) h0
    refine ⟨κ', hκι, by rw [hoL, hled]; exact hLC1, ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · rw [hoS] at hy
        rw [hsh y hy, map_zero, map_zero]
        exact (cS r).A.zero_mem
      · rw [hoL, hled] at hy
        obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hy
        exact (hLC1 ent hent).1
    · intro pa _ d' cv q m _ a ha
      rcases Nat.eq_zero_or_pos d' with h0 | hpos'
      · subst h0; simp only [Nat.cast_zero, div_zero]; exact (cS r).A.zero_mem
      · exact cS_div r d' hpos' a ha

end Risch.S2b

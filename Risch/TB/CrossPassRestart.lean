import Risch.TB.CrossPassPass
import Risch.TB.Fuel

/-!
# The restart position after a re-basing (known debt 27, the restart alternative)

ADR 0051, the restart alternative (signed off 2026-12-09; option (a′)): a re-basing request at
`p` carries the fractional coordinates `rr` of the dropped or rewritten constant on the ledger's
exponents (exp entries only). After the restart, the ledger is re-based by exactly those
denominators (`inpassFd rr`), so at `p` the coordinates are integral and the step makes no
re-basing request (`bstep_restart_noRE`). This is the step of "kind-`1` positions strictly increase
within an epoch" at the restart position itself.
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The re-based coordinates by the request's own denominators are integral. -/
theorem coords_integral_after {cf : BCfg K₀ K} (h : RebaseLawful cf) {L : List (LedgerE K)}
    {rr : Fin (L.map (·.a cf.σ)).length → ℚ}
    (hok : RebaseOK (rebaseMap cf (inpassFd rr)) cf.σ (inpassFd rr) L)
    (hind : QIndep (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j)))
    {Q : K}
    (hs : spanQS (k := 0) (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j))
      (LvlK.cst 0 Q) = some rr) :
    ∃ r', spanQS (k := 0)
        (fun j : Fin ((LedgerE.mapRebase (rebaseMap cf (inpassFd rr)) (inpassFd rr) L).map (·.a cf.σ)).length =>
          LvlK.cst 0 (((LedgerE.mapRebase (rebaseMap cf (inpassFd rr)) (inpassFd rr) L).map (·.a cf.σ)).get j))
        (LvlK.cst 0 (rebaseMap cf (inpassFd rr) Q)) = some r' ∧ ∀ j, (r' j).den = 1 := by
  rcases ledger_coords_mapRebase (L := L) (fd := inpassFd rr) h hok hind Q with ⟨h1, -⟩ | ⟨r, r', h1, h2, hrr⟩
  · rw [h1] at hs; cases hs
  · rw [h1] at hs; cases hs
    refine ⟨r', h2, fun j => ?_⟩
    have hlen' : ((LedgerE.mapRebase (rebaseMap cf (inpassFd rr)) (inpassFd rr) L).map (·.a cf.σ)).length =
        (L.map (·.a cf.σ)).length := by simp [mapRebase_length]
    have := hrr (Fin.cast hlen' j)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    rw [this]
    have hl := lookD_inpassFd rr (Fin.cast hlen' j)
    rw [hl]
    rw [Rat.mul_den_eq_num, Rat.den_intCast]


theorem isRE_of_isGF {r : BR K₀ K} (h : r.isGF) : r.isRE = false := by
  cases r <;> first | rfl | exact h.elim


theorem genERebase_none_of_int {σ : List K} {L : List (LedgerE K)} (epos : List ℕ) {Q : K}
    {r' : Fin (L.map (·.a σ)).length → ℚ}
    (hs : spanQS (k := 0) (fun j : Fin (L.map (·.a σ)).length => LvlK.cst 0 ((L.map (·.a σ)).get j))
      (LvlK.cst 0 Q) = some r') (hint : ∀ j, (r' j).den = 1) :
    genERebase σ L epos Q = none := by
  unfold genERebase
  dsimp only
  rw [hs]
  have hfr : (List.finRange (L.map (·.a σ)).length).filter (fun j => (r' j).den ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]; intro j _; simpa using hint j
  simp only [hfr]
  simp

/-- **No re-basing request at the restart position after its re-basing** (the uncharged runs; the
re-basing by the request's own denominators `inpassFd rr`). -/
theorem bstep_restart_noRE {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b : BSt K₀ K} {p : ℕ} {upd : List (ℕ × ℕ)} {p' : ℕ} {b' : BSt K₀ K}
    (hR : RebaseCtx cf sub) (ιh : K₀ →+* K) (hιh : ⇑ιh = cf.ι) (hg : GInv sub b)
    (hsc : rn'.scale = rn.scale) (hlc : rn'.lc = rn.lc) (hsp : rn'.splitAt = rn.splitAt)
    (hc0 : rn.charged = []) (hc0' : rn'.charged = [])
    (hreg : IsRegularTowerK b.s.T) (hsh : ∀ y ∈ b.s.sh, y = 0)
    (hind : QIndep (fun j : Fin (b.L.map (·.a cf.σ)).length => LvlK.cst 0 ((b.L.map (·.a cf.σ)).get j)))
    (hidx : ∀ (i : ℕ) (e : LedgerE K), b.L[i]? = some e → e.idx = i) (hJ : b.L.length ≤ cf.J)
    (h : bstep cf rn sub sub0 b p = .rescaleE upd p' b') :
    ∃ rr : Fin (b.L.map (·.a cf.σ)).length → ℚ,
      upd = (inpassFd rr).map (fun jd => (b.epos.getD jd.1 0, jd.2)) ∧ p' = p ∧
      (∀ jd ∈ inpassFd rr, jd.1 < b.L.length ∧ 0 < jd.2 ∧ isLogAt b.L jd.1 = false) ∧
      (bstep cf rn' sub sub0 (b.mapRebase cf (inpassFd rr)) p).isRE = false := by
  obtain ⟨-, h1, -⟩ := bstep_restart (rn := rn) (cf := cf) (sub0 := sub0) (p := p) hg
  obtain ⟨rfl, c, hn⟩ := h1 upd p' b' h
  have hR' := hR
  obtain ⟨hl, hσJ, hsub⟩ := hR
  have hf : ∀ fd, ∃ φ : K →+* K, ⇑φ = rebaseMap cf fd := fun fd => ⟨_, rebaseRH_coe cf hl fd⟩
  obtain ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ := b
  unfold bstep at h
  simp only [hn] at h
  simp only [hc0, List.contains_nil, Bool.not_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte] at h
  try dsimp only at h
  cases hv : StC.get ⟨n, T, val, sh⟩ (posOf sub c) with
  | none => simp only [hv] at h; cases h
  | some v =>
  simp only [hv] at h
  cases hs : spanQS T.w (T.D v) with
  | none =>
    simp only [hs] at h
    split at h
    · rename_i upd0 hge
      cases h
      have hge0 := hge
      unfold genERebase at hge
      try dsimp only at hge
      split at hge
      · rename_i rr hrr
        split_ifs at hge with hcond
        cases hge
        obtain ⟨hokE, hfdσ⟩ := inpass_ok hR' hidx hJ (by simp) hcond.2
        refine ⟨rr, by unfold inpassFd; rw [List.map_map]; rfl, rfl, ?_, ?_⟩
        · intro jd hjd
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hjd
          have hlog := hcond.2
          simp only [Bool.not_eq_true', List.any_eq_false] at hlog
          exact ⟨by simpa using j.2, (rr j).den_pos, by simpa using hlog j hj⟩
        · obtain ⟨r', hr', hint⟩ := coords_integral_after hl hokE hind hrr
          have hψ := rebaseRH_coe cf hl (inpassFd rr)
          have hf1 := hf (inpassFd rr)
          have hfd' := hfdσ
          rw [show BSt.mapRebase cf (inpassFd rr) ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ =
              ⟨⟨n, TowerK.mapF (rebaseMap cf (inpassFd rr)) T,
                val.map (fun pv => (pv.1, LvlK.mapF (rebaseMap cf (inpassFd rr)) n pv.2)),
                sh.map (rebaseMap cf (inpassFd rr))⟩,
                anns.map (fun pa => (pa.1, AnnC.mapRebase (rebaseMap cf (inpassFd rr)) (inpassFd rr)
                  (LW.mapK (rebaseMap cf (inpassFd rr))) pa.2)),
                LedgerE.mapRebase (rebaseMap cf (inpassFd rr)) (inpassFd rr) L, epos, isExp, gpos, ev,
                m0.map (fun m => (m.1, m.2.1.map (fun pa => (pa.1, AnnC.mapRebase id (inpassFd rr) id pa.2)),
                  LedgerE.mapRebase id (inpassFd rr) m.2.2)),
                base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf (inpassFd rr)) pc.1.1 pc.1.2⟩, pc.2)⟩
              from rfl]
          unfold bstep
          simp only [hn]
          simp only [hc0', List.contains_nil, Bool.not_false, Bool.and_true, Bool.false_eq_true,
            ↓reduceIte]
          try dsimp only
          rw [rec_get (rebaseMap cf (inpassFd rr)) n T val sh]
          simp only [hv, Option.map_some]
          rw [rec_spanQS_w (rebaseMap cf (inpassFd rr)) hf1 T hreg v, hs]
          have hc : ∀ v0, constOfK (LvlK.mapF (rebaseMap cf (inpassFd rr)) n v - LvlK.mapF cf.ι n v0) =
              (constOfK (v - LvlK.mapF cf.ι n v0)).map (rebaseMap cf (inpassFd rr)) := fun v0 =>
            rec_constOfK (rebaseMap cf (inpassFd rr)) hf1 v _ (psi_iota_lvl hl hfd' ιh hιh n v0)
          have hq : ∀ G : Option (LvlK K₀ n),
              (G.bind fun a => constOfK (LvlK.mapF (rebaseMap cf (inpassFd rr)) n v - LvlK.mapF cf.ι n a)).getD 0 =
                rebaseMap cf (inpassFd rr) ((G.bind fun a => constOfK (v - LvlK.mapF cf.ι n a)).getD 0) := by
            intro G; cases G with
            | none => exact (rec_zero _ hf1).symm
            | some a => simp only [Option.bind_some]; rw [hc]; exact getD_map_zero _ hf1 _
          dsimp only [BSt.get0, StC.shK] at hge0 hr' ⊢
          simp only [Option.bind_map, Function.comp_def, hlc, hsc] at ⊢
          split
          · rename_i upd1 hg'
            exfalso
            rw [hq, rec_shK_fold (rebaseMap cf (inpassFd rr)) hf1, rec_sub (rebaseMap cf (inpassFd rr)) hf1,
              genERebase_none_of_int epos hr' hint] at hg'
            cases hg'
          · repeat' split
            all_goals first | rfl | exact isRE_of_isGF (apply_isGF' ‹_›) | exact isRE_of_isGF (apply_isGF' rfl)
      · cases hge
    · exfalso
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (have := apply_isGF' h
           simp [BR.isGF] at this)
        | (rename_i hap
           subst h
           have := apply_isGF' hap
           simp [BR.isGF] at this)
  | some r =>
    simp only [hs] at h
    split at h
    · cases h
    rename_i c1
    split at h
    · split at h <;> cases h
    rename_i c2
    split at h
    · cases h
    rename_i c3
    cases hcq : constOfK (v - combZ (vecOf (List.map (fun j => (r j).num) (List.finRange n)) n) T.theta) with
    | none => simp only [hcq] at h; cases h
    | some q =>
      simp only [hcq] at h
      have hsh0 := fold_sh_zero sh hsh
      simp only [StC.shK, hsh0, add_zero] at h
      split at h
      · rename_i rr hrr
        split_ifs at h with hfr hlog
        · exfalso
          have := apply_isGF' h
          simp [BR.isGF] at this
        · cases h
          obtain ⟨hokE, hfdσ⟩ := inpass_ok hR' hidx hJ (by simp) hlog
          refine ⟨rr, by unfold inpassFd; rw [List.map_map]; rfl, rfl, ?_, ?_⟩
          · intro jd hjd
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hjd
            have hlog' := hlog
            simp only [Bool.not_eq_true', List.any_eq_false] at hlog'
            exact ⟨by simpa using j.2, (rr j).den_pos, by simpa using hlog' j hj⟩
          · obtain ⟨r', hr', hint⟩ := coords_integral_after hl hokE hind hrr
            have hf1 := hf (inpassFd rr)
            rw [show BSt.mapRebase cf (inpassFd rr) ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ =
                ⟨⟨n, TowerK.mapF (rebaseMap cf (inpassFd rr)) T,
                  val.map (fun pv => (pv.1, LvlK.mapF (rebaseMap cf (inpassFd rr)) n pv.2)),
                  sh.map (rebaseMap cf (inpassFd rr))⟩,
                  anns.map (fun pa => (pa.1, AnnC.mapRebase (rebaseMap cf (inpassFd rr)) (inpassFd rr)
                    (LW.mapK (rebaseMap cf (inpassFd rr))) pa.2)),
                  LedgerE.mapRebase (rebaseMap cf (inpassFd rr)) (inpassFd rr) L, epos, isExp, gpos, ev,
                  m0.map (fun m => (m.1, m.2.1.map (fun pa => (pa.1, AnnC.mapRebase id (inpassFd rr) id pa.2)),
                    LedgerE.mapRebase id (inpassFd rr) m.2.2)),
                  base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf (inpassFd rr)) pc.1.1 pc.1.2⟩, pc.2)⟩
                from rfl]
            unfold bstep
            simp only [hn]
            simp only [hc0', List.contains_nil, Bool.not_false, Bool.and_true, Bool.false_eq_true,
              ↓reduceIte]
            try dsimp only
            rw [rec_get (rebaseMap cf (inpassFd rr)) n T val sh]
            simp only [hv, Option.map_some]
            rw [rec_spanQS_w (rebaseMap cf (inpassFd rr)) hf1 T hreg v, hs]
            simp only [hsp]
            rw [if_neg c1, if_neg c2, if_neg c3]
            simp only [rec_constOfK_combZ (rebaseMap cf (inpassFd rr)) hf1 T v, hcq, Option.map_some]
            have hsh0' := fold_sh_zero (sh.map (rebaseMap cf (inpassFd rr))) (by
              intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; rw [hsh x hx]; exact rec_zero _ hf1)
            simp only [StC.shK, hsh0', add_zero]
            rw [hr']
            have hfr' : (List.finRange ((LedgerE.mapRebase (rebaseMap cf (inpassFd rr)) (inpassFd rr) L).map
                (·.a cf.σ)).length).filter (fun j => (r' j).den ≠ 1) = [] := by
              rw [List.filter_eq_nil_iff]; intro j _; simpa using hint j
            simp only [hfr', ↓reduceIte]
            exact isRE_of_isGF (apply_isGF' rfl)
        all_goals exfalso
        all_goals first | (cases h; done) | (have := apply_isGF' h; simp [BR.isGF] at this)
      · exfalso
        try split_ifs at h
        all_goals first | (cases h; done) | (have := apply_isGF' h; simp [BR.isGF] at this)

end Risch.TB

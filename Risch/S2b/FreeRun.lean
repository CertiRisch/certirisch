import Risch.S2b.FreeE

/-!
# ADR 0051 S2b-P2: F2 along passes and runs

`mergeE` multiplies each divisor (`lookD_mergeE`); F2's invariants hold along every in-class pass on
the headline's scope (`walk_C`), and the run invariant `IntInv` holds for every choice the run
reaches (`reached_IntInv`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.R3
  Risch.TB.L5 Risch.TB.Sat Risch.TB.AI Risch.Analytic CompPoly
open scoped Differential

section Merge

theorem lookD_upd (l : List (ℕ × ℕ)) (k v e d : ℕ) :
    lookD (l.filter (·.1 ≠ k) ++ [(k, v)]) e d = if e = k then v else lookD l e d := by
  unfold lookD
  rw [List.find?_append]
  split_ifs with he
  · subst he
    have : (l.filter (·.1 ≠ e)).find? (·.1 = e) = none := by
      rw [List.find?_eq_none]; intro x hx; simp at hx ⊢; exact hx.2
    rw [this]; simp
  · have : (l.filter (·.1 ≠ k)).find? (·.1 = e) = l.find? (·.1 = e) := by
      rw [List.find?_filter]
      congr 1; funext x
      by_cases hx : x.1 = e
      · simp [hx, he]
      · simp [hx]
    rw [this]
    cases h : l.find? (·.1 = e) <;> simp [he, Ne.symm he]

/-- **`mergeE` multiplies each divisor by the updates at its key.** -/
theorem lookD_mergeE (e : ℕ) : ∀ (upd old : List (ℕ × ℕ)),
    lookD (mergeE old upd) e 1 = lookD old e 1 * ((upd.filter (·.1 = e)).map (·.2)).prod
  | [], old => by simp [mergeE]
  | pd :: upd, old => by
    have hstep : mergeE old (pd :: upd) =
        mergeE ((old.filter (·.1 ≠ pd.1)) ++ [(pd.1, lookD old pd.1 1 * pd.2)]) upd := rfl
    rw [hstep, lookD_mergeE e upd, lookD_upd]
    by_cases he : e = pd.1
    · subst he; simp [List.filter_cons, mul_assoc]
    · have : ¬ pd.1 = e := Ne.symm he
      simp [List.filter_cons, he, this]

end Merge


section Walk2

variable {k J : ℕ} {z₀ : ℂ} {κ'' : FQ k →+* M z₀} {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK (FQ k)}

/-- **F2's combined pass invariant.** -/
def CInv (J B : ℕ) (e₀ : ExprK (FQ k)) (ediv : List (ℕ × ℕ)) (b : BSt (FQ k) (FQ (k + J))) : Prop :=
  FrInv (liftHom k J) (e₀.mapC (liftHom k J)).subterms J b ∧
    QInv (e₀.mapC (liftHom k J)).subterms e₀.subterms b ∧
    EV (e₀.mapC (liftHom k J)).subterms B ediv b ∧ ListInd (b.L.map (·.a (symsFQ k J)))

theorem bstep_go_CInv (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC (liftHom k J)).subterms → xFreeE (ExprK.exp b) = false →
      hasLogS b = false)
    (hexp : ∀ b, ExprK.exp b ∈ (e₀.mapC (liftHom k J)).subterms → noEL b = true)
    {rn : BRun (FQ (k + J))} (hscale : rn.scale = []) (hlc : rn.lc = []) (hsp : rn.splitAt = [])
    (hInt : IntInv (e₀.mapC (liftHom k J)).subterms rn.charged rn.ediv)
    (hed : ∀ q, lookD rn.ediv q 1 ≠ 0) {B : ℕ} {κ : FQ k →+* ℂ} {a : ℕ}
    {b b' : BSt (FQ k) (FQ (k + J))} (hP : PInv (liftHom k J) κ'' S e₀ κ rn a b)
    (hC : CInv J B e₀ rn.ediv b)
    (h : bstep (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms b a = .go b') :
    CInv J B e₀ rn.ediv b' := by
  have hι : Function.Injective (liftHom k J) := (liftHom k J).injective
  have hsubm : (e₀.mapC (liftHom k J)).subterms = e₀.subterms.map (ExprK.mapC (liftHom k J)) :=
    subterms_mapC hι e₀
  obtain ⟨hF, hQ, hEV, hAI⟩ := hC
  have hpos := hP.2.2.2.2.2.2
  have hreg := hP.2.2.2.1
  have hlen : b.s.val.length = a := by simpa using congrArg List.length hpos
  obtain ⟨hEV', hAI'⟩ := bstep_go_EV rep rfl hsubm hexp hscale hlc hsp hInt hed hlen hreg hF hQ hEV hAI h
  exact ⟨bstep_go_FrInv hι rfl (logRelOK_FQ rep hrep k J) hlc hsp hsf hnl hexp hP hF h,
    bstep_go_QInv (φ := liftHom k J) rfl hscale hlc hsp rfl rfl hsubm hexp hreg hpos hQ h, hEV', hAI'⟩

theorem CInv.start {J B : ℕ} {e₀ : ExprK (FQ k)} {ediv : List (ℕ × ℕ)}
    {L : List (LedgerE (FQ (k + J)))} {epos : List ℕ} {L0 : Option (List (LedgerE (FQ k)))}
    (hD : LedI (liftHom k J) L) (hJ : LedJ J L) (hlf : PrefInd (logBs L) ∧ ∀ x ∈ logBs L, x ≠ 0)
    (hep : epos.length = L.length)
    (hv : expView L epos = (canonEnt (e₀.mapC (liftHom k J)).subterms B).map
      fun e => (e, QStar (e₀.mapC (liftHom k J)).subterms e / ((lookD ediv e 1 : ℕ) : FQ (k + J))))
    (hAI : ListInd (L.map (·.a (symsFQ k J)))) :
    CInv J B e₀ ediv (⟨StC.init, [], L, epos, [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩ :
      BSt (FQ k) (FQ (k + J))) :=
  ⟨FrInv.start hD hJ hlf epos _, QInv.start _ _ L epos L0, ⟨hep, by simpa [StC.init] using hv⟩, hAI⟩

end Walk2


section NoRE

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K]

theorem apply_ne_rescaleE {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    {upd : List (ℕ × ℕ)} {p' : ℕ} :
    b.apply cf sub sub0 p a L a0 gen ev epos base ≠ .rescaleE upd p' b' := by
  unfold BSt.apply
  split <;> simp

theorem logRw_ne_rescaleE {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K} {upd : List (ℕ × ℕ)} {p' : ℕ} :
    bstep.logRw cf sub sub0 b p c ≠ .rescaleE upd p' b' := by
  intro h
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | exact apply_ne_rescaleE h

end NoRE


section RE

variable {k J : ℕ}

theorem view_of_idx {L : List (LedgerE (FQ (k + J)))} {epos : List ℕ} (hl : epos.length = L.length)
    {j : ℕ} (hj : j < L.length) {i : ℕ} {a : FQ (k + J)} (he : L[j] = .expK i a) :
    (epos.getD j 0, a) ∈ expView L epos := by
  unfold expView
  rw [List.mem_filterMap]
  refine ⟨(L[j], epos[j]'(by omega)), ?_, by
    rw [he]; simp [List.getElem?_eq_getElem (by omega : j < epos.length)]⟩
  rw [List.mem_iff_getElem]
  exact ⟨j, by simp; omega, by simp⟩

/-- (known debt 27, the restart alternative) At an exp position outside the tower's span (a genE
position), the canonical constant is `0`. -/
theorem QStar_zero_of {sub : List (ExprK (FQ (k + J)))} {e : ℕ} {c : ExprK (FQ (k + J))}
    (he : sub.getD e .x = .exp c)
    (hnd : D0 (canonF c) ∉ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub e})) : QStar sub e = 0 := by
  simp only [QStar, he]
  rw [dif_neg]
  rintro ⟨Q, hQ⟩
  apply hnd
  have := Submodule.mem_map_of_mem (f := D0) hQ
  rwa [Submodule.map_span, map_sub, D0_apply (LvlK.cst 0 Q), Risch.StructureK.D_cst, sub_zero] at this

/-- **The re-basing step**: a pass that stops for a re-basing at `m` makes `QStar m` an integer
combination of the canonical entries with the new divisors. -/
theorem bstep_rescaleE_int (rep : FQRep) {e₀ : ExprK (FQ k)}
    (hexp : ∀ b, ExprK.exp b ∈ (e₀.mapC (liftHom k J)).subterms → noEL b = true)
    {rn : BRun (FQ (k + J))} (hsp : rn.splitAt = []) (hed : ∀ q, lookD rn.ediv q 1 ≠ 0)
    {F b : BSt (FQ k) (FQ (k + J))} {m p : ℕ}
    {upd : List (ℕ × ℕ)} (hlen : F.s.val.length = m) (hreg : IsRegularTowerK F.s.T)
    (hC : CInv J 0 e₀ rn.ediv F)
    (h : bstep (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms F m = .rescaleE upd p b) :
    p = m ∧ (∀ x ∈ upd, x.2 ≠ 0) ∧ QStar (e₀.mapC (liftHom k J)).subterms m ∈ AddSubgroup.closure
      ((fun e => QStar (e₀.mapC (liftHom k J)).subterms e /
        ((lookD (mergeE rn.ediv upd) e 1 : ℕ) : FQ (k + J))) ''
        {x | x ∈ canonEnt (e₀.mapC (liftHom k J)).subterms m}) := by
  obtain ⟨⟨hL0, hI, hD, hJ, -, hw⟩, ⟨hC', hM, hG⟩, hEV, hAI⟩ := hC
  rw [hlen] at hG
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | exact (apply_ne_rescaleE h).elim
    | exact (logRw_ne_rescaleE h).elim
    | (simp [hsp] at *; done)
    | skip
  -- (known debt 27, the restart alternative) the genE site: a genE position, `QStar = 0`
  all_goals first
    | (have hge := ‹(if _ then none else genERebase _ _ _ _) = some _›
       injection h with hupd hp hb
       subst hp; subst hupd
       refine ⟨rfl, ?_, ?_⟩
       · split at hge
         · cases hge
         · exact genERebase_den hge
       · have hn := ‹_[m]? = some (ExprK.exp _)›
         have hvA := exp_child_canon rfl hexp hC' hn ‹F.s.get _ = some _›
         have hnd := dec_none hG (by rw [← hvA]; exact ‹spanQS F.s.T.w (F.s.T.D _) = none›)
         rw [QStar_zero_of (getD_of_get hn) hnd]
         exact zero_mem _)
    | skip
  rename_i rr _ _ _
  injection h with hupd hp hb
  subst hp
  have hrr := ‹spanQS _ (LvlK.cst 0 _) = some _›
  obtain ⟨hQs, hQι, -⟩ := expCtx rfl hexp hreg hL0 hI hG hC' ‹_[m]? = some (ExprK.exp _)›
    ‹F.s.get _ = some _› ‹spanQS F.s.T.w (F.s.T.D _) = some _›
    ‹¬(List.filter _ (List.finRange F.s.n)) ≠ []› ‹constOfK _ = some _›
  have hsum := spanQS_cst_some hrr
  have hupd0 : ∀ x ∈ upd, x.2 ≠ 0 := by
    intro x hx
    rw [← hupd] at hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact (Rat.den_pos _).ne'
  refine ⟨rfl, hupd0, ?_⟩
  rw [← hQs, ← hsum]
  refine sum_mem fun j _ => ?_
  have hjL : (j : ℕ) < F.L.length := by simpa using j.isLt
  cases he : F.L[(j : ℕ)]'hjL with
  | logK i c bb ab =>
    rw [logCoeff_zero' hD hJ.2 hJ.1 hQι _ hsum j ⟨i, c, bb, ab, by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, he]; rfl⟩]
    simp
  | expK i a =>
    have hv := view_of_idx hEV.1 hjL he
    rw [hEV.2, hlen, max_eq_right (Nat.zero_le _)] at hv
    obtain ⟨e, hem, heq⟩ := List.mem_map.1 hv
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hepos, ha⟩ := heq
    have hg : (F.L.map (·.a (cfFQ rep k J).σ)).get j = a := by
      rw [List.get_eq_getElem, List.getElem_map]; simp only [he]; rfl
    rw [hg, ← ha]
    set t := ((upd.filter (·.1 = e)).map (·.2)).prod with ht
    have hmerge := lookD_mergeE e upd rn.ediv
    rw [← ht] at hmerge
    have ht0 : t ≠ 0 := by
      rw [ht]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨x, hx, hx0⟩ := List.mem_map.1 h0
      exact hupd0 x (List.mem_filter.1 hx).1 hx0
    have hzi : ∃ z : ℤ, ((rr j : ℚ) * t) = z := by
      by_cases hd : (rr j).den = 1
      · have h1 := (Rat.den_eq_one_iff _).1 hd
        exact ⟨(rr j).num * t, by push_cast; rw [h1]⟩
      · have hmem : (e, (rr j).den) ∈ upd := by
          rw [← hupd, List.mem_map]
          exact ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hd⟩, by rw [hepos]⟩
        have hdvd : (rr j).den ∣ t := by
          rw [ht]
          exact List.dvd_prod (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem, by simp⟩, rfl⟩)
        obtain ⟨u, hu⟩ := hdvd
        refine ⟨(rr j).num * u, ?_⟩
        rw [hu]; push_cast
        rw [← mul_assoc, Rat.mul_den_eq_num]
    obtain ⟨z, hz⟩ := hzi
    have hd0 : ((lookD rn.ediv e 1 : ℕ) : FQ (k + J)) ≠ 0 := Nat.cast_ne_zero.2 (hed e)
    have ht0' : (t : FQ (k + J)) ≠ 0 := Nat.cast_ne_zero.2 ht0
    have hterm : ((rr j : ℚ) : FQ (k + J)) *
        (QStar (e₀.mapC (liftHom k J)).subterms e / ((lookD rn.ediv e 1 : ℕ) : FQ (k + J))) =
        z • (QStar (e₀.mapC (liftHom k J)).subterms e / ((lookD (mergeE rn.ediv upd) e 1 : ℕ) : FQ (k + J))) := by
      have hz' : ((z : ℚ) : FQ (k + J)) = ((rr j : ℚ) : FQ (k + J)) * (t : FQ (k + J)) := by
        rw [← hz]; push_cast; rfl
      rw [hmerge, zsmul_eq_mul, ← Rat.cast_intCast, hz']
      push_cast
      field_simp
    rw [hterm]
    have hmemS : QStar (e₀.mapC (liftHom k J)).subterms e /
        ((lookD (mergeE rn.ediv upd) e 1 : ℕ) : FQ (k + J)) ∈ AddSubgroup.closure
        ((fun e => QStar (e₀.mapC (liftHom k J)).subterms e /
          ((lookD (mergeE rn.ediv upd) e 1 : ℕ) : FQ (k + J))) ''
          {x | x ∈ canonEnt (e₀.mapC (liftHom k J)).subterms m}) :=
      AddSubgroup.subset_closure ⟨e, hem, rfl⟩
    exact zsmul_mem hmemS z

end RE


section Passes

variable {k J : ℕ} {e₀ : ExprK (FQ k)}

/-- **F2 along a finished pass, and up to where a pass stops.** -/
theorem pass_CInv (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (κ : FQ k →+* ℂ)
    (r : ℝ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC (liftHom k J)).subterms → xFreeE (ExprK.exp b) = false → hasLogS b = false)
    (hexp : ∀ b, ExprK.exp b ∈ (e₀.mapC (liftHom k J)).subterms → noEL b = true) {rn : BRun (FQ (k + J))} (hscale : rn.scale = [])
    (hlc : rn.lc = []) (hsp : rn.splitAt = []) (hInt : IntInv (e₀.mapC (liftHom k J)).subterms rn.charged rn.ediv)
    (hed : ∀ q, lookD rn.ediv q 1 ≠ 0) {B : ℕ} {L : List (LedgerE (FQ (k + J)))} {epos : List ℕ}
    {L0 : Option (List (LedgerE (FQ k)))}
    (h0 : CInv J B e₀ rn.ediv (⟨StC.init, [], L, epos, [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩ :
      BSt (FQ k) (FQ (k + J)))) :
    (∀ b1, bpass (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms L epos L0 = .go b1 → CInv J B e₀ rn.ediv b1) ∧
    (∀ upd p b, bpass (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms L epos L0 = .rescaleE upd p b →
      ∃ F m, PInv (liftHom k J) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) e₀ κ rn m F ∧
        CInv J B e₀ rn.ediv F ∧
        bstep (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms F m = .rescaleE upd p b) := by
  have hι : Function.Injective (liftHom k J) := (liftHom k J).injective
  have hκ' : ∀ c, (((algebraMap ℂ (M (r : ℂ))).comp κ) c)′ = 0 := fun c => const_deriv _ _
  have hcst := fun c (hc : ExprK.cst c ∈ (e₀.mapC (liftHom k J)).subterms) => cst_mem_mapC hι hc
  have hstep : ∀ (a : ℕ) (b b' : BSt (FQ k) (FQ (k + J))),
      PInv (liftHom k J) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) e₀ κ rn a b →
      CInv J B e₀ rn.ediv b → bstep (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms b a = .go b' →
      CInv J B e₀ rn.ediv b' :=
    fun _ _ _ hP hC hs => bstep_go_CInv rep hrep hsf hnl hexp hscale hlc hsp hInt hed hP hC hs
  have hP0 := pinv_start' (φ := liftHom k J) (S := cS r) (e₀ := e₀) hκ' κ rn L epos
    (L0.map fun L0 => (StC.init, [], L0))
  have hW := walk_inv hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf hcst hscale hlc
    (CInv J B e₀ rn.ediv) hstep (e₀.mapC (liftHom k J)).subterms.length 0 _ hP0 h0
  obtain ⟨m, hPm, hg | hg⟩ := walk_all hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf hcst
    (cf := cfFQ rep k J) hscale hlc (e₀.mapC (liftHom k J)).subterms.length 0 _ hP0
  · refine ⟨fun b1 h => ?_, fun upd p b h => ?_⟩
    · unfold bpass at h; rw [List.range_eq_range', hg] at h; cases h; exact hW
    · unfold bpass at h; rw [List.range_eq_range', hg] at h; cases h
  · refine ⟨fun b1 h => ?_, fun upd p b h => ?_⟩
    · unfold bpass at h; rw [List.range_eq_range', hg] at h; exact hstep m _ _ hPm hW h
    · unfold bpass at h; rw [List.range_eq_range', hg] at h; exact ⟨_, m, hPm, hW, h⟩

end Passes


section Reach

variable {k J : ℕ} {e₀ : ExprK (FQ k)}

theorem closure_scale {E : List ℕ} {f : ℕ → FQ (k + J)} {d d' : ℕ → ℕ} (hd : ∀ e, d e ≠ 0)
    (h : ∀ e, ∃ t : ℕ, t ≠ 0 ∧ d' e = d e * t) :
    AddSubgroup.closure ((fun e => f e / (d e : FQ (k + J))) '' {x | x ∈ E}) ≤
      AddSubgroup.closure ((fun e => f e / (d' e : FQ (k + J))) '' {x | x ∈ E}) := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨t, ht, hdt⟩ := h e
  have hd0 : (d e : FQ (k + J)) ≠ 0 := Nat.cast_ne_zero.2 (hd e)
  have ht0 : (t : FQ (k + J)) ≠ 0 := Nat.cast_ne_zero.2 ht
  have : f e / (d e : FQ (k + J)) = (t : ℤ) • (f e / (d' e : FQ (k + J))) := by
    rw [hdt, zsmul_eq_mul]; push_cast; field_simp
  show f e / (d e : FQ (k + J)) ∈ _
  rw [this]
  exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem
    (fun e => f e / (d' e : FQ (k + J))) he)) _

/-- **The run invariant holds for every choice the run reaches** (in class, on the headline's scope). -/
theorem reached_IntInv (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    (κ : FQ k →+* ℂ) (r : ℝ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC (liftHom k J)).subterms → xFreeE (ExprK.exp b) = false →
      hasLogS b = false)
    (hexp : ∀ b, ExprK.exp b ∈ (e₀.mapC (liftHom k J)).subterms → noEL b = true)
    {rn : BRun (FQ (k + J))}
    (hr : Reached (cfFQ rep k J) (e₀.mapC (liftHom k J)).subterms e₀.subterms rn) :
    IntInv (e₀.mapC (liftHom k J)).subterms rn.charged rn.ediv := by
  have hι : Function.Injective (liftHom k J) := (liftHom k J).injective
  induction hr with
  | init => intro p hp; simp at hp
  | @step rn rn' tw tw' b hr hs ih =>
    obtain ⟨hscale, hlc⟩ := reached_scale (φ := liftHom k J) hι κ (fun _ => rfl)
      (fun y hy => ANZ.of_Pc hy) hdef hsf hch hr
    have hsp : rn.splitAt = [] := reached_noS (φ := liftHom k J) hι κ (fun _ => rfl)
      (fun y hy => ANZ.of_Pc hy) hdef hsf hch hnl hr
    have hed := (reached_runOK hr).2.2
    unfold loopStep at hs
    dsimp only at hs
    split at hs
    · rename_i upd p b hb
      exact ((bpass_nr (φ := liftHom k J) hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf
        hch hscale hlc).2 upd p hb).elim
    · rename_i ps b hb
      split_ifs at hs
      cases hs
      intro q hq
      simp only [List.mem_append, List.mem_map] at hq
      rcases hq with hq | ⟨_, _, hq⟩
      · exact absurd (List.mem_filter.1 hq).2 (by simp)
      · cases hq
    · rename_i upd p b hb
      split_ifs at hs
      cases hs
      have h0 : CInv J 0 e₀ rn.ediv (⟨StC.init, [], [], [], [], [], [],
          (some ([] : List (LedgerE (FQ k)))).map fun L0 => (StC.init, [], L0), []⟩ :
          BSt (FQ k) (FQ (k + J))) :=
        CInv.start (fun e he => by cases he) ⟨Nat.zero_le _, fun i e he => by simp at he⟩
          ⟨fun i hi => by simp [logBs] at hi, fun x hx => by simp [logBs] at hx⟩ rfl
          (by simp [expView, canonEnt]) ListInd.nil
      obtain ⟨F, m, hPm, hCF, hst⟩ := (pass_CInv rep hrep κ r hdef hsf hnl hexp hscale hlc hsp ih hed
        h0).2 upd p b hb
      have hlen : F.s.val.length = m := by simpa using congrArg List.length hPm.2.2.2.2.2.2
      obtain ⟨rfl, hupd0, hnew⟩ := bstep_rescaleE_int rep hexp hsp hed hlen hPm.2.2.2.1 hCF hst
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · refine closure_scale hed (fun e => ⟨_, ?_, lookD_mergeE e upd rn.ediv⟩) (ih q hq)
        refine List.prod_ne_zero fun h0 => ?_
        obtain ⟨x, hx, hx0⟩ := List.mem_map.1 h0
        exact hupd0 x (List.mem_filter.1 hx).1 hx0
      · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hq
        subst hq
        exact hnew
    all_goals cases hs

end Reach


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

/-- **The free-ledger lemma** (S2b-P2). On the headline's scope (`sfIn`, no log in an exp's argument,
both narrowings), for a lawful representative and real parameters in class, every certificate the
builder returns has a free ledger, with nonzero log entries. -/
theorem buildFQ_ledgerFree (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k : ℕ)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false) (hn1 : expArgHasXFreeExp e₀ = false)
    (hn2 : xFreeExpArgHasExp e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger ∧ ∀ x ∈ logBs c.ledger, x ≠ 0 := by
  have hι : Function.Injective (liftHom k (nEL e₀)) := (liftHom k (nEL e₀)).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfin
  have hnl' := noLogArg_of (J := nEL e₀) hι hnl
  have hexp := exp_args_noEL_mapC (J := nEL e₀) hι (exp_args_noEL hsfin hnl hn1 hn2)
  obtain ⟨rn, bb, hreach, hscale, hlc, hsp, hprov, hF, hled⟩ :=
    buildFQ_FrInv rep hrep k e₀ κ r hdef hch hsfin hnl hn1 hn2 hb
  have hInt := reached_IntInv (J := nEL e₀) rep hrep κ r hdef hch hsf hnl' hexp hreach
  have hed := (reached_runOK hreach).2.2
  have h0 : CInv (nEL e₀) 0 e₀ rn.ediv (⟨StC.init, [], [], [], [], [], [],
      (some ([] : List (LedgerE (FQ k)))).map fun L0 => (StC.init, [], L0), []⟩ :
      BSt (FQ k) (FQ (k + nEL e₀))) :=
    CInv.start (fun e he => by cases he) ⟨Nat.zero_le _, fun i e he => by simp at he⟩
      ⟨fun i hi => by simp [logBs] at hi, fun x hx => by simp [logBs] at hx⟩ rfl
      (by simp [expView, canonEnt]) ListInd.nil
  have hP1 := (pass_CInv rep hrep κ r hdef hsf hnl' hexp hscale hlc hsp hInt hed h0).1
  have hAI : ListInd (bb.L.map (·.a (symsFQ k (nEL e₀)))) := by
    rcases hprov with hp1 | ⟨b1, hp1, hp2⟩
    · exact (hP1 bb hp1).2.2.2
    · have hC1 := hP1 b1 hp1
      have h0' : CInv (nEL e₀) b1.s.val.length e₀ rn.ediv (⟨StC.init, [], b1.L, b1.epos, [], [], [],
          (b1.m0.map (·.2.2)).map fun L0 => (StC.init, [], L0), []⟩ : BSt (FQ k) (FQ (k + nEL e₀))) :=
        CInv.start hC1.1.2.2.1 hC1.1.2.2.2.1 hC1.1.2.2.2.2.1 hC1.2.2.1.1
          (by have := hC1.2.2.1.2; rwa [max_eq_right (Nat.zero_le _)] at this) hC1.2.2.2
      exact ((pass_CInv (rn := { rn with shift := shiftsOf (cfFQ rep k (nEL e₀)) b1 }) rep hrep κ r hdef
        hsf hnl' hexp hscale hlc hsp hInt hed h0').1 bb hp2).2.2.2
  rw [hled]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [logBs_setFlags]; exact hF.2.2.2.2.1.1.indep
  · intro rv hrv
    have hm := setFlags_map bb.L bb.anns (·.a (symsFQ k (nEL e₀))) (fun _ _ _ _ _ => rfl)
    revert rv
    rw [hm]
    exact fun rv hrv => hAI.sum_eq_zero rv hrv
  · rw [logBs_setFlags]; exact hF.2.2.2.2.1.2

end Risch.S2b

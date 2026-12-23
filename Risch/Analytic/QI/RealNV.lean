import Risch.Analytic.QI.Adm
import Risch.ParamFront.Sound
import Risch.Analytic.Coverage3c

/-!
# ADR 0076 Q2: QI-NV, the real reading (`runQ_real_nonvacuous`; option (a))

Signed off by the lead (2026-12-22, ADR 0076 §7, option (a)): A6b-NV's shape for `runQ`, with `hadm : AdmQ e = true`.

* **The domain moves with the point** (`cset_eventually`, `khyps_eventually`): A3b's admissibility at `r` holds at
  every nearby real point (the imaginary part's analytic continuation to `[0, r]` covers `[0, s]` for `s` near `r`),
  so one branch choice `L'` meets `KHypsκ` with `acDom s` on a neighbourhood of `r`.
* **Coherence** (`coherent_of_gensK`, `run_gensK`): the run's maps along that neighbourhood read each generator as the
  germ of one fixed function, so every tower element is read coherently (A6-G over `K`).
* Then AC-3c's generic layer (`exclSet_discrete_genK`, `cross_reps_exist_genK`) and a continuous argument of every
  log term on an interval to the right of `r`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Risch.Analytic.QI

open Filter Topology
open scoped Differential
open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig
open Risch.Analytic.AC1 Risch.Analytic.AC3 Risch.Analytic.A6b Risch.S2b.E1b
open Risch.Analytic.A6 (CohF CohF.const CohF.add CohF.mul CohF.neg CohF.inv)

/-! ## The domain moves with the point -/

theorem ev_real {P : ℂ → Prop} {r : ℝ} (h : ∀ᶠ z in 𝓝 (r : ℂ), P z) : ∀ᶠ s : ℝ in 𝓝 r, P s :=
  (Complex.continuous_ofReal.tendsto r).eventually h

theorem uIcc_eventually {u : ℝ → ℝ} {c r : ℝ} (hu : AnalyticOnNhd ℝ u (Set.uIcc c r)) :
    ∀ᶠ s in 𝓝 r, AnalyticOnNhd ℝ u (Set.uIcc c s) := by
  have hr : {x | AnalyticAt ℝ u x} ∈ 𝓝 r := (isOpen_analyticAt ℝ u).mem_nhds (hu r Set.right_mem_uIcc)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hr
  filter_upwards [Metric.ball_mem_nhds r hδ] with s hs
  intro x hx
  rcases Set.uIcc_subset_uIcc_union_uIcc (b := r) hx with h | h
  · exact hu x h
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc h) hs

/-- A3b's admissibility at the anchor `c`, at `r`, holds at every nearby real point. -/
theorem cset_eventually {c : ℚ} {r : ℝ} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F r)
    (hm : mk (r : ℂ) F hF.meromorphicAt ∈ CsetAt c r) :
    ∀ᶠ s : ℝ in 𝓝 r, ∀ h : AnalyticAt ℂ F s, mk (s : ℂ) F h.meromorphicAt ∈ CsetAt c s := by
  obtain ⟨f, hf, u, ⟨hu, β, hβ⟩, hfu, he⟩ := hm
  have hFf : ∀ᶠ t : ℝ in 𝓝 r, F t = f t := ev_real (eq_nhds_of_mk hF hf he)
  have hIm : ∀ᶠ t : ℝ in 𝓝 r, (F t).im = u t := by
    filter_upwards [hFf, hfu] with t h1 h2; rw [h1, h2]
  filter_upwards [hIm.eventually_nhds, uIcc_eventually hu] with s hs hus h
  exact ⟨F, h, u, ⟨hus, β, hβ⟩, hs, rfl⟩

section Move

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- What `KHypsκ` asks of one subterm at a real point, for branches `L` and `acDom s`. -/
def HypAt (κ : K →+* ℂ) (c : ℚ) (L : ExprK K → ℂ → ℂ) (s : ℝ) : ExprK K → Prop
  | .log a => (AnalyticAt ℂ (L a) s ∧ ∀ᶠ z in 𝓝 (s : ℂ), Complex.exp (L a z) = cvalκ κ L a z) ∧
      ∀ h : AnalyticAt ℂ (L a) s, mk (s : ℂ) (L a) h.meromorphicAt ∈ CsetAt c s
  | .exp a => ∀ h : AnalyticAt ℂ (cvalκ κ L a) s, mk (s : ℂ) (cvalκ κ L a) h.meromorphicAt ∈ CsetAt c s
  | .inv a => cvalκ κ L a s ≠ 0
  | .zpow a n => n < 0 → cvalκ κ L a s ≠ 0
  | _ => True

theorem khyps_of_hypAt (κ : K →+* ℂ) (c : ℚ) (L : ExprK K → ℂ → ℂ) (k : ExprK K) (s : ℝ)
    (h : ∀ t ∈ k.subterms, HypAt κ c L s t) : KHypsκ κ k s L (acDomAt c s) := by
  refine ⟨fun a ha => (h _ ha).1, fun a ha => ?_, fun a ha hA => h _ ha hA, fun a ha hA => (h _ ha).2 hA⟩
  obtain ⟨t, ht, ht'⟩ := cond_nonzero_mem ha
  rcases ht' with rfl | ⟨n, hn, rfl⟩
  · exact h _ ht
  · exact h _ ht hn

/-- **One branch choice on a neighbourhood.** If `L` meets `KHypsκ` with `acDom r` at a real `r`, it meets it with
`acDom s` at every real `s` near `r`. -/
theorem khyps_eventually (κ : K →+* ℂ) (c : ℚ) (k : ExprK K) (r : ℝ) (L : ExprK K → ℂ → ℂ)
    (hk : KHypsκ κ k r L (acDomAt c r)) : ∀ᶠ s : ℝ in 𝓝 r, KHypsκ κ k s L (acDomAt c s) := by
  have G := kbridgeκ_sub κ r L (acDomAt c r) k hk
  have hall : ∀ t ∈ k.subterms, ∀ᶠ s : ℝ in 𝓝 r, HypAt κ c L s t := by
    intro t ht
    cases t with
    | log a =>
      obtain ⟨hA, hev⟩ := hk.hL a ht
      filter_upwards [ev_real hA.eventually_analyticAt, ev_real hev.eventually_nhds,
        cset_eventually hA (hk.hlogA a ht hA)] with s h1 h2 h3
      exact ⟨⟨h1, h2⟩, h3⟩
    | exp a =>
      obtain ⟨-, hF, -⟩ := G a (subG_trans (subG_unary (f := .exp) rfl (selfG a)) ht)
      exact cset_eventually hF (hk.hexp a ht hF)
    | inv a =>
      obtain ⟨-, hF, -⟩ := G a (subG_trans (subG_unary (f := .inv) rfl (selfG a)) ht)
      have h0 := hk.hnz a (List.mem_filterMap.2 ⟨.inv a, ht, rfl⟩)
      exact ev_real (hF.continuousAt.eventually_ne h0)
    | zpow a n =>
      by_cases hn : n < 0
      · obtain ⟨-, hF, -⟩ := G a (subG_trans (subG_unary (f := (.zpow · n)) rfl (selfG a)) ht)
        have h0 := hk.hnz a (List.mem_filterMap.2 ⟨.zpow a n, ht, by simp [hn]⟩)
        filter_upwards [ev_real (hF.continuousAt.eventually_ne h0)] with s hs _ using hs
      · exact .of_forall fun s h => absurd h hn
    | _ => exact .of_forall fun _ => trivial
  have hfin := (Filter.eventually_all_finite (List.finite_toSet k.subterms)).2 hall
  filter_upwards [hfin] with s hs
  exact khyps_of_hypAt κ c L k s hs

end Move

/-! ## Coherence from the generators, over `K` -/

section Coh

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {n : ℕ} (I : Set ℝ)
  (φ : ∀ s : ℝ, s ∈ I → (LvlK K n →+* M (s : ℂ)))

/-- The coherent elements of the tower form a subfield. -/
def cohSubK : Subfield (LvlK K n) where
  carrier := {a | CohF I fun s hs => φ s hs a}
  zero_mem' := by
    have := CohF.const (I := I) 0
    simp only [map_zero] at this
    simpa only [Set.mem_ofPred_eq, map_zero] using this
  one_mem' := by
    have := CohF.const (I := I) 1
    simp only [map_one] at this
    simpa only [Set.mem_ofPred_eq, map_one] using this
  add_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_add] using CohF.add ha hb
  mul_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_mul] using CohF.mul ha hb
  neg_mem' := fun {a} ha => by simpa only [Set.mem_ofPred_eq, map_neg] using CohF.neg ha
  inv_mem' := fun a ha => by simpa only [Set.mem_ofPred_eq, map_inv₀] using CohF.inv ha

/-- **A6-G over `K`.** Constants read by `κ`, every generator read at every `s ∈ I` as the germ of a fixed function:
every element of the tower is read coherently on `I`. -/
theorem coherent_of_gensK (κ : K →+* ℂ)
    (hc : ∀ s hs c, φ s hs (LvlK.cst n c) = algebraMap ℂ (M (s : ℂ)) (κ c))
    (g : Fin (n + 1) → ℂ → ℂ)
    (hg : ∀ i s (hs : s ∈ I), ∃ h : AnalyticAt ℂ (g i) s,
      φ s hs (LvlK.gens n i) = mk (s : ℂ) (g i) h.meromorphicAt)
    (a : LvlK K n) : CohF I fun s hs => φ s hs a := by
  refine LvlK.mem_of_gens n (cohSubK I φ) (fun c => ?_) (fun i r hr => ?_) a
  · show CohF I fun s hs => φ s hs (LvlK.cst n c)
    simp only [hc]; exact CohF.const (κ c)
  · refine ⟨g i, Eventually.of_forall fun s hs => ?_⟩
    obtain ⟨h, e⟩ := hg i s hs
    exact ⟨h.meromorphicAt, e⟩

end Coh

/-- The run's generators: every generator but `x` is the value of a position of the input's subterms. -/
theorem run_gensK {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K] {k' : ExprK K}
    {rc : RepCertK} {o : RepOutK K} (h : repOfK k' rc = .ok o) :
    ∀ i : Fin (o.n + 1), i ≠ 0 → ∃ p < k'.subterms.length, (p, LvlK.gens o.n i) ∈ o.vals := by
  obtain ⟨st, hw, -, -, v, -, rfl⟩ := repOfK_ok h
  have hgi : Risch.PF.GenInvS st :=
    walk_induction' Risch.PF.GenInvS Risch.PF.GenInvS.init (fun _ _ _ _ hv h => h.visit hv) hw
  have hpos : PosInvK k'.subterms st :=
    walk_induction' (PosInvK k'.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
      (fun _ _ _ hn hv h => h.visit hn hv) hw
  intro i hi
  obtain ⟨p, hp⟩ := hgi i hi
  exact ⟨p, hpos.2 _ (List.mem_map.mpr ⟨_, hp, rfl⟩), hp⟩

/-! ## QI-NV, the real reading -/

/-- **QI-NV′ (the real reading at an anchor; ADR 0076 §15).** For an `integral` answer, a checked anchor `c` and a real
point `r` reachable from `c` where the input is defined, every right neighbourhood of `r` contains an open interval on
which `RealReadOn` is met. -/
theorem runQ_real_nonvacuous_at (pr : ExprK KI → RebaseW KI) (e : DExpr) (c : ℚ) (hc : AdmQAt c e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (cc : TowerIntegralCertK o.T o.top)
    (hcc : checkTowerIntegralK o.T o.top cc = true) (hr : runQ PE ιI pr e = .ran k' rc o h (.integral cc hcc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (r : ℝ) (hseg : SegOK c r e) (hdef : e.DefinedAt (fun _ => 0) r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧ ∃ φ V U θU S θS,
      RealReadOn κ o.top cc (Set.Ioo a b) (fun t => e.val (fun _ => 0) t) φ V U θU S θS := by
  classical
  obtain ⟨k, hk, -⟩ := runQ_ran hr
  -- at `r`: the principal branches for `k`, then the run's branches `L'` for `k'`
  have hkh : KHypsκ κ k r (LprinK κ) (acDomAt c r) := khyps_of_good κ c r k (lower_good κ ιI hκ c r e k hk hc hseg hdef)
  obtain ⟨L', hk2, heq⟩ := runQ_khyps hr hk κ r (LprinK κ) (acDomAt c r) hkh
  obtain ⟨-, hFr, -⟩ := kbridgeκ κ r L' (acDomAt c r) k' hk2
  obtain ⟨-, eP⟩ := lowerQ_real κ ιI hκ e k hk r hdef
  set Fc : ℂ → ℂ := cvalκ κ L' k' with hFcdef
  have hFe : ∀ᶠ t : ℝ in 𝓝 r, Fc t = (e.val (fun _ => 0) t : ℂ) := by
    filter_upwards [ev_real heq, eP] with t h1 h2
    rw [h1, cvalκ_LprinK, h2]
  -- a ball around `r` where `L'` meets `KHypsκ`, `Fc` is analytic and reads the integrand
  have hall : ∀ᶠ s : ℝ in 𝓝 r, KHypsκ κ k' s L' (acDomAt c s) ∧ AnalyticAt ℂ Fc s ∧
      ∀ᶠ t : ℝ in 𝓝 s, Fc t = (e.val (fun _ => 0) t : ℂ) :=
    (khyps_eventually κ c k' r L' hk2).and ((ev_real hFr.eventually_analyticAt).and hFe.eventually_nhds)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  set I : Set ℝ := Metric.ball r δ with hIdef
  have hI : ∀ s ∈ I, KHypsκ κ k' s L' (acDomAt c s) ∧ AnalyticAt ℂ Fc s ∧
      ∀ᶠ t : ℝ in 𝓝 s, Fc t = (e.val (fun _ => 0) t : ℂ) := fun s hs => hball hs
  -- the run's maps on `I`
  have hex : ∀ s (hs : s ∈ I), ∃ φ : LvlK KI o.n →+* M (s : ℂ),
      IsRepK ((algebraMap ℂ (M (s : ℂ))).comp κ) k'.subterms o.T o.vals (acDomAt c s).toExpLog (X (s : ℂ)) φ ∧
        φ o.top = k'.eval ((algebraMap ℂ (M (s : ℂ))).comp κ) (acDomAt c s).toExpLog (X (s : ℂ)) := by
    intro s hs
    obtain ⟨hdef', -, -⟩ := kbridgeκ κ s L' (acDomAt c s) k' (hI s hs).1
    exact (repOfK_sound (L := M (s : ℂ)) k' rc o h).2.2 _ _ _ (X_deriv (s : ℂ)) hdef'
  let φ : ∀ s : ℝ, s ∈ I → (LvlK KI o.n →+* M (s : ℂ)) := fun s hs => (hex s hs).choose
  have hφ : ∀ s (hs : s ∈ I), IsRepK ((algebraMap ℂ (M (s : ℂ))).comp κ) k'.subterms o.T o.vals
      (acDomAt c s).toExpLog (X (s : ℂ)) (φ s hs) := fun s hs => (hex s hs).choose_spec.1
  have hφD : ∀ s hs a, φ s hs (o.T.D a) = (φ s hs a)′ := fun s hs => (hφ s hs).1
  have hφc : ∀ s hs c₀, φ s hs (LvlK.cst o.n c₀) = algebraMap ℂ (M (s : ℂ)) (κ c₀) := fun s hs c₀ =>
    (hφ s hs).2.2.1 c₀
  have htop : ∀ s (hs : s ∈ I), φ s hs o.top = mk (s : ℂ) Fc (hI s hs).2.1.meromorphicAt := by
    intro s hs
    obtain ⟨-, hF', hev'⟩ := kbridgeκ κ s L' (acDomAt c s) k' (hI s hs).1
    exact (hex s hs).choose_spec.2.trans hev'
  -- coherence: each generator is read as the germ of one fixed function
  have hgen := run_gensK h
  let pos : Fin (o.n + 1) → ℕ := fun i => if hi : i = 0 then 0 else (hgen i hi).choose
  let g : Fin (o.n + 1) → ℂ → ℂ := fun i => if i = 0 then id else cvalκ κ L' (k'.subterms.getD (pos i) .x)
  have hg : ∀ i s (hs : s ∈ I), ∃ h : AnalyticAt ℂ (g i) s,
      φ s hs (LvlK.gens o.n i) = mk (s : ℂ) (g i) h.meromorphicAt := by
    intro i s hs
    by_cases hi : i = 0
    · subst hi
      refine ⟨by simpa [g] using analyticAt_id, ?_⟩
      simp only [g, ite_true]
      rw [Risch.PF.LvlK.gens_zeroS]; exact (hφ s hs).2.1
    · obtain ⟨hlt, hp⟩ := (hgen i hi).choose_spec
      have hmem : k'.subterms.getD (pos i) .x ∈ k'.subterms := by
        simp only [pos, hi, dite_false]
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      obtain ⟨-, hA, ev⟩ := kbridgeκ_sub κ s L' (acDomAt c s) k' (hI s hs).1 _ hmem
      refine ⟨by simpa [g, hi] using hA, ?_⟩
      have := (hφ s hs).2.2.2 _ hp
      simp only [g, hi, ite_false]
      rw [this]
      simp only [pos, hi, dite_false] at ev ⊢
      exact ev
  have hcoh : ∀ a : LvlK KI o.n, CohF I fun s hs => φ s hs a :=
    coherent_of_gensK I φ κ hφc g hg
  -- the certificate's identity at every point (S14′ over `KI`)
  have hF : ∀ s ∈ I, AnalyticAt ℂ Fc s := fun s hs => (hI s hs).2.1
  have hid : ∀ s (hs : s ∈ I), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs cc.v)′ +
      (cc.logs.map fun cu => algebraMap ℂ (M (s : ℂ)) (κ cu.1) * Differential.logDeriv (φ s hs cu.2)).sum +
      (cc.roots.map fun rs => ∑ α ∈ rootsCK κ rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArgK (s : ℂ) (φ s hs) rs α)).sum := by
    intro s hs
    rw [← htop s hs, checkTowerIntegralK_sound_gen (C := ℂ) cc hcc κ (φ s hs) (hφD s hs) (hφc s hs)
      (const_deriv (s : ℂ))]
    congr 2
    congr 1
    refine List.map_congr_left fun cu _ => ?_
    rw [hφc _ hs]
  -- representatives off the excluded set, which avoids a punctured neighbourhood of `r`
  have hIo : IsOpen I := Metric.isOpen_ball
  have hrI : r ∈ I := Metric.mem_ball_self hδ
  have hZ := exclSet_discrete_genK κ cc hcc I hIo φ hφc hcoh r hrI
  obtain ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩ := cross_reps_exist_genK κ cc hcc I hIo φ hφc hcoh Fc hF hid
  obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hZ)
  let η : ℝ := min δ' (min δ ε) / 2
  have hη : 0 < η := by positivity
  have hηδ' : η < δ' := by have := min_le_left δ' (min δ ε); simp only [η]; linarith
  have hηδ : η < δ := by
    have := min_le_right δ' (min δ ε); have := min_le_left δ ε; simp only [η]; linarith
  have hηε : η < ε := by
    have := min_le_right δ' (min δ ε); have := min_le_right δ ε; simp only [η]; linarith
  set J : Set ℝ := Set.Ioo (r + η / 2) (r + η) with hJdef
  have hJZ : ∀ s ∈ J, s ∈ I \ exclSetK κ I φ cc := by
    intro s ⟨h1, h2⟩
    have hd : dist s r < η := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    refine ⟨?_, hball' (by linarith) ?_⟩
    · show dist s r < δ; linarith
    · intro hsr; rw [hsr] at h1; linarith
  have hJI : ∀ s ∈ J, s ∈ I := fun s hs => (hJZ s hs).1
  let φJ : ∀ s : ℝ, s ∈ J → (LvlK KI o.n →+* M (s : ℂ)) := fun s hs => φ s (hJI s hs)
  -- continuous arguments of the log terms on `J`
  have hUJ : ∀ cu ∈ cc.logs, RealRep J (fun s hs => φJ s hs cu.2) (U cu.2) := fun cu hcu t ht =>
    hU cu hcu t (hJZ t ht)
  let θU : LvlK KI o.n → ℝ → ℝ := fun a =>
    if hθ' : ∃ θ', ContArg J (U a) θ' then hθ'.choose else fun _ => 0
  have hθU : ∀ cu ∈ cc.logs, ContArg J (U cu.2) (θU cu.2) := by
    intro cu hcu
    have hθ' : ∃ θ', ContArg J (U cu.2) θ' :=
      contArg_exists J isOpen_Ioo (convex_Ioo _ _) _ (hUJ cu hcu).continuousOn
        (fun t ht => hU0 cu hcu t (hJZ t ht))
    simp only [θU, hθ', ↓reduceDIte]; exact hθ'.choose_spec
  refine ⟨r + η / 2, r + η, by linarith, by linarith, by linarith, φJ, V, U, θU, S, θ, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s hs => ⟨hφD s (hJI s hs), hφc s (hJI s hs)⟩
  · intro t ht
    obtain ⟨-, hA, hev⟩ := hI t (hJI t ht)
    exact ⟨Fc, hA, htop t (hJI t ht), by filter_upwards [hev] with s hs; exact hs.symm⟩
  · exact fun t ht => hV t (hJZ t ht)
  · exact fun cu hcu => ⟨hUJ cu hcu, fun t ht => hU0 cu hcu t (hJZ t ht), hθU cu hcu⟩
  · intro rs hrs α hα
    refine ⟨fun t ht => hS rs hrs α hα t (hJZ t ht), fun t ht => hS0 rs hrs α hα t (hJZ t ht), fun _ => ?_⟩
    obtain ⟨hcc', he'⟩ := hθ rs hrs α hα
    exact ⟨hcc'.mono fun t ht => hJZ t ht, fun t ht => he' t (hJZ t ht)⟩


/-- **QI-NV (the real reading; option (a)).** For an `integral` answer on an admissible input with a real point `r`
where the input is defined, every right neighbourhood of `r` contains an open interval on which `RealReadOn` is met
(A6b-NV's shape): `runQ_real_nonvacuous_at` at `c = 0`. -/
theorem runQ_real_nonvacuous (pr : ExprK KI → RebaseW KI) (e : DExpr) (hadm : AdmQ e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true)
    (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (r : ℝ) (hdef : e.DefinedAt (fun _ => 0) r) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧ ∃ φ V U θU S θS,
      RealReadOn κ o.top c (Set.Ioo a b) (fun t => e.val (fun _ => 0) t) φ V U θU S θS :=
  runQ_real_nonvacuous_at pr e 0 (admQ_imp_at0 e hadm) k' rc o h c hc hr κ hκ r (segOK_of_admQ e hadm r) hdef ε hε

end Risch.Analytic.QI

import Risch.P11b.Spec.QsCore
import Risch.P11b.Spec.Questions
import Risch.Run.CitedUndecided

/-!
# P11b: the drivers' questions (S3 `drvs_param_cited`, S4 `drvs_param_logTower`,
S7 `drvs_li_exp_noQuestion`)

* S3: every question is a `askAt` the oracle left `undecided`, or a lift of such a question one
  level down (`citedBy_askAt`, `citedBy_lift`).
* S4: on log towers nothing is asked.
* S7: LimitedIntegrate at an exp level only passes the level below's questions up.
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- `liFromParam`'s questions are the parametric answer's (or none). -/
theorem liFromParam_qs {n : ℕ} {Q : Type} (ans : Option (ParamRdeAns (Lvl n) 2 × List Q))
    (r : LIAnswer (Lvl n)) (qs : List Q) (h : liFromParam ans = some (r, qs)) :
    qs = [] ∨ ∃ a, ans = some (a, qs) := by
  unfold liFromParam liFromParamK at h
  split at h
  · cases h
  rename_i a qs'
  split at h
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr ⟨a, rfl⟩

section ExpTop

variable {n : ℕ} (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n)

/-- **`paramExpX0`'s questions**: the stages' own (an `askAt` left `undecided`), or lifts of the
core's, which are the level below's. -/
theorem paramExpX0_qsP (P : PLDQ (T'.snoc (.exp b0)) → Prop) (P₀ : PLDQ T' → Prop)
    (hask : ∀ α s B, orc T' (T'.D b0) α = .undecided → P (askAt T' b0 α s B))
    (hlift : ∀ q₀, P₀ q₀ → P (q₀.lift (.exp b0)))
    (below : BelowP T') (hb : BelowQs P₀ below) (f : Lvl (n + 1)) {M : ℕ}
    (g : Fin M → Lvl (n + 1)) (a : ParamRdeAns (Frac (Lvl n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0)))) (h : paramExpX0 orc T' b0 below f g = some (a, qs)) :
    ∀ q ∈ qs, P q := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold paramExpX0 at h
  split at h
  · cases h
  rename_i F hF
  split at h
  · cases h
  rename_i nS qs₁ hsd
  dsimp only at h
  split at h
  · cases h
  rename_i nD qs₂ hbd
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  cases hre
  have hcore := coreG_qs P₀ Kind.exp (T'.D b0) below hb _ _ _ r.1 r.2 hr
  intro q hq
  simp only [List.mem_append, List.mem_map] at hq
  rcases hq with (hq | hq) | ⟨q₀, hq₀, rfl⟩
  · obtain ⟨α, -, hu, rfl⟩ := sdStage_questions orc T' b0 F hsd q hq
    exact hask α _ _ hu
  · obtain ⟨α, -, hu, rfl⟩ := bdStage_questions orc T' b0 _ hbd q hq
    exact hask α _ _ hu
  · exact hlift q₀ (hcore q₀ hq₀)

end ExpTop

/-- The drivers' questions at a tower satisfy `CitedBy`. -/
def AllCited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) : Prop :=
  (∀ f M g a qs, (drvs orc T).param f M g = some (a, qs) → ∀ q ∈ qs, CitedBy orc q) ∧
    (∀ f w r qs, (drvs orc T).li f w = some (r, qs) → ∀ q ∈ qs, CitedBy orc q) ∧
    (∀ α r qs, logDeriv3 orc T α = some (r, qs) → ∀ q ∈ qs, CitedBy orc q)

set_option maxHeartbeats 4000000 in
/-- The log level's parametric questions are cited. -/
theorem log_param_cited (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (ih : AllCited orc T') :
    ∀ f M g a qs, (drvs orc (T'.snoc (.log u hu))).param f M g = some (a, qs) →
      ∀ q ∈ qs, CitedBy orc q := by
  obtain ⟨ih1, ih2, ih3⟩ := ih
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  intro f M g a qs h
  have h' : (paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
      (ofL f) (fun i => ofL (g i))).map (fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) =
        some (a, qs) := h
  obtain ⟨⟨ra, rq⟩, hr, hfr⟩ := Option.map_eq_some_iff.mp h'
  have hqs : qs = rq.map (PLDQ.lift (.log u hu)) := (congrArg Prod.snd hfr).symm
  subst hqs
  have e : paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
      (ofL f) (fun i => ofL (g i)) = viaWeak (CPolynomial.C (T'.D u / u))
        (weakNormWitG (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u)))
          (ofL f)).1
        (fun f' _ g' => paramPrimX0 (T'.D u / u) (drvs orc T').li (logDeriv3 orc T')
          (drvs orc T').param f' g') (ofL f) (fun i => ofL (g i)) := rfl
  rw [e] at hr
  intro q hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [citedBy_lift]
  refine viaWeak_qs (CitedBy orc) _ _ _ (fun f' m g' a' qs' h'' => ?_) _ _ ra rq hr q₀ hq₀
  exact paramPrimX0_qs (CitedBy orc) _ _ (fun α β r qs h q hq => ih2 α β r qs h q hq)
    _ (fun α r qs h q hq => ih3 α r qs h q hq) _
    (fun b' M rhs a qs h q hq => ih1 b' M rhs a qs h q hq) f' g' a' qs' h''

/-- The log level's LimitedIntegrate questions are cited. -/
theorem log_li_cited (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (hparam : ∀ f M g a qs, (drvs orc (T'.snoc (.log u hu))).param f M g = some (a, qs) →
      ∀ q ∈ qs, CitedBy orc q) :
    ∀ f w r qs, (drvs orc (T'.snoc (.log u hu))).li f w = some (r, qs) →
      ∀ q ∈ qs, CitedBy orc q := by
  intro f w r qs h
  by_cases hL : T'.isLogB = true
  · have h' : (if T'.isLogB then some (limitedIntegrateX (T'.snoc (.log u hu)) f w, [])
        else liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
          some (r, qs) := h
    rw [_root_.if_pos hL] at h'
    cases h'; simp
  · have h' : liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) =
        some (r, qs) := by
      have h'' : (if T'.isLogB then some (limitedIntegrateX (T'.snoc (.log u hu)) f w, [])
          else liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
            some (r, qs) := h
      rwa [_root_.if_neg hL] at h''
    rcases liFromParam_qs _ r qs h' with rfl | ⟨a, ha⟩
    · simp
    · exact hparam 0 2 _ a qs ha

/-- The log level's P9b questions are cited. -/
theorem log_ld_cited (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (ih3 : ∀ α r qs, logDeriv3 orc T' α = some (r, qs) → ∀ q ∈ qs, CitedBy orc q) :
    ∀ α r qs, logDeriv3 orc (T'.snoc (.log u hu)) α = some (r, qs) → ∀ q ∈ qs, CitedBy orc q := by
  intro α r qs h
  simp only [logDeriv3] at h
  split at h
  · split_ifs at h
    · cases h; simp
    · split at h
      · split_ifs at h; cases h; simp
      · rename_i qs' hb
        cases h
        intro q hq
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        rw [citedBy_lift]
        exact ih3 _ _ _ hb q₀ hq₀
      · cases h
  · cases h; simp
  · cases h

set_option maxHeartbeats 4000000 in
/-- The exp level's questions are cited. -/
theorem exp_cited (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (ih1 : ∀ f M g a qs, (drvs orc T').param f M g = some (a, qs) → ∀ q ∈ qs, CitedBy orc q) :
    AllCited orc (T'.snoc (.exp b0)) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hb : BelowQs (CitedBy orc) (drvs orc T').param :=
    fun b' M rhs a qs h q hq => ih1 b' M rhs a qs h q hq
  have hask : ∀ α s B, orc T' (T'.D b0) α = .undecided → CitedBy orc (askAt T' b0 α s B) :=
    fun α s B hu => (citedBy_askAt orc T' b0 α s B).mpr hu
  have hlift : ∀ q₀ : PLDQ T', CitedBy orc q₀ → CitedBy orc (q₀.lift (.exp b0)) :=
    fun q₀ h => (citedBy_lift orc _ q₀).mpr h
  refine ⟨fun f M g a qs h => ?_, fun f w r qs h => ?_, fun α r qs h => ?_⟩
  · have h' : paramExpX orc T' b0 (drvs orc T').param f g = some (a, qs) := h
    rw [paramExpX_eq] at h'
    exact viaWeak_qs (CitedBy orc) _ _ _ (fun f' m g' a' qs' h'' =>
      paramExpX0_qsP orc T' b0 (CitedBy orc) (CitedBy orc) hask hlift _ hb _ _ a' qs' h'')
      _ _ a qs h'
  · have h' : liFromParam (n := n + 1)
        ((paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w]).map
          fun r => (r.1, r.2.map (PLDQ.lift (.exp b0)))) = some (r, qs) := h
    rcases liFromParam_qs _ r qs h' with rfl | ⟨a, ha⟩
    · simp
    · intro q hq
      rcases hx : paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w] with
        _ | ⟨a', qs'⟩
      · rw [hx] at ha; cases ha
      · rw [hx] at ha
        have hqs : qs = qs'.map (PLDQ.lift (.exp b0)) :=
          (congrArg Prod.snd (Option.some.inj ha)).symm
        subst hqs
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact hlift q₀ (coreG_qs (CitedBy orc) Kind.exp (T'.D b0) _ hb _ _ _ a' qs' hx q₀ hq₀)
  · intro q hq
    obtain ⟨α₀, -, hu, rfl⟩ := logDeriv3_exp_questions orc T' b0 α r qs h q hq
    exact hask α₀ _ _ hu

/-- **S3 and its companions, by induction on the tower.** -/
theorem drvs_allCited (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n), AllCited orc T
  | 0, .base => by
    refine ⟨fun f M g a qs h => ?_, fun f w r qs h => ?_, fun α r qs h => ?_⟩
    · obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
    · cases h; simp
    · simp only [logDeriv3] at h
      obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
  | _, .snoc T' (.log u hu) => by
    have ih := drvs_allCited orc T'
    have hparam := log_param_cited orc T' u hu ih
    exact ⟨hparam, log_li_cited orc T' u hu hparam, log_ld_cited orc T' u hu ih.2.2⟩
  | _, .snoc T' (.exp b0) => exp_cited orc T' b0 (drvs_allCited orc T').1

/-- **S3: every cited question was left undecided by the oracle** (statements v4
`drvs_param_cited`). -/
theorem drvs_param_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) {M : ℕ}
    (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) : ∀ q ∈ qs, CitedBy orc q :=
  (drvs_allCited orc T).1 f M g a qs h

/-- A list all of whose members satisfy `False` is empty. -/
theorem eq_nil_of_false {α : Type*} {l : List α} (h : ∀ q ∈ l, False) : l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun q hq => h q hq

set_option maxHeartbeats 4000000 in
/-- **On log towers nothing is asked**, by induction (the parametric driver, LimitedIntegrate
and P9b). -/
theorem drvs_noQs_logTower (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n), T.IsLogTower →
    (∀ f M g a qs, (drvs orc T).param f M g = some (a, qs) → ∀ q ∈ qs, False) ∧
      (∀ f w r qs, (drvs orc T).li f w = some (r, qs) → ∀ q ∈ qs, False) ∧
      (∀ α r qs, logDeriv3 orc T α = some (r, qs) → ∀ q ∈ qs, False)
  | 0, .base, _ => by
    refine ⟨fun f M g a qs h => ?_, fun f w r qs h => ?_, fun α r qs h => ?_⟩
    · obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
    · cases h; simp
    · simp only [logDeriv3] at h
      obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
  | _, .snoc T' (.log u hu), hT => by
    rename_i n
    have hT' : T'.IsLogTower := hT
    obtain ⟨ih1, ih2, ih3⟩ := drvs_noQs_logTower orc T' hT'
    let _ : Differential (Lvl n) := ⟨T'.D⟩
    refine ⟨fun f M g a qs h => ?_, fun f w r qs h => ?_, fun α r qs h => ?_⟩
    · have h' : ((paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
          (ofL f) (fun i => ofL (g i))).map (fun r => (r.1, r.2.map (PLDQ.lift (.log u hu))))) =
            some (a, qs) := h
      obtain ⟨⟨ra, rq⟩, hr, hfr⟩ := Option.map_eq_some_iff.mp h'
      have hqs : qs = rq.map (PLDQ.lift (.log u hu)) := (congrArg Prod.snd hfr).symm
      subst hqs
      have e : paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
          (ofL f) (fun i => ofL (g i)) = viaWeak (CPolynomial.C (T'.D u / u))
            (weakNormWitG (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u)))
              (ofL f)).1
            (fun f' _ g' => paramPrimX0 (T'.D u / u) (drvs orc T').li (logDeriv3 orc T')
              (drvs orc T').param f' g') (ofL f) (fun i => ofL (g i)) := rfl
      rw [e] at hr
      intro q hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      refine viaWeak_qs (fun _ => False) _ _ _ (fun f' m g' a' qs' h'' => ?_) _ _ ra rq hr q₀ hq₀
      exact paramPrimX0_qs (fun _ => False) _ _ (fun α β r qs h q hq => ih2 α β r qs h q hq)
        _ (fun α r qs h q hq => ih3 α r qs h q hq) _
        (fun b' M rhs a qs h q hq => ih1 b' M rhs a qs h q hq) f' g' a' qs' h''
    · have hL : T'.isLogB = true := (Tower.isLogB_iff T').mpr hT'
      have h' : (if T'.isLogB then some (limitedIntegrateX (T'.snoc (.log u hu)) f w, [])
          else liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
            some (r, qs) := h
      rw [_root_.if_pos hL] at h'
      cases h'; simp
    · simp only [logDeriv3] at h
      split at h
      · split_ifs at h
        · cases h; simp
        · split at h
          · split_ifs at h; cases h; simp
          · rename_i qs' hb
            cases h
            intro q hq
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            exact ih3 _ _ _ hb q₀ hq₀
          · cases h
      · cases h; simp
      · cases h
  | _, .snoc _ (.exp _), hT => absurd hT id

/-- **S4: on log towers the driver asks nothing** (statements v4 `drvs_param_logTower`). -/
theorem drvs_param_logTower (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) : qs = [] :=
  eq_nil_of_false ((drvs_noQs_logTower orc T hT).1 f M g a qs h)

set_option maxHeartbeats 4000000 in
/-- **S7: LimitedIntegrate at an exp level asks no question there** (statements v4
`drvs_li_exp_noQuestion`): its questions are lifts from one level down. -/
theorem drvs_li_exp_noQuestion (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f w : Lvl (n + 1)) (r : LIAnswer (Lvl (n + 1))) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : (drvs orc (T'.snoc (.exp b0))).li f w = some (r, qs)) : ∀ q ∈ qs, q.j < n := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have h' : liFromParam (n := n + 1)
      ((paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w]).map
        fun r => (r.1, r.2.map (PLDQ.lift (.exp b0)))) = some (r, qs) := h
  rcases liFromParam_qs _ r qs h' with rfl | ⟨a, ha⟩
  · simp
  · intro q hq
    rcases hx : paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w] with
      _ | ⟨a', qs'⟩
    · rw [hx] at ha; cases ha
    · rw [hx] at ha
      have hqs : qs = qs'.map (PLDQ.lift (.exp b0)) :=
        (congrArg Prod.snd (Option.some.inj ha)).symm
      subst hqs
      obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hq
      show q₀.j < n
      have := q₀.hj
      omega

end Risch.P11b

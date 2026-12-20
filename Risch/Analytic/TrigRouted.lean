import Risch.Analytic.HypAlong
import Risch.Analytic.TrigCross

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

variable {L : Type u} [Field L] [Differential L]

theorem toTrig_sound_rad (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : ExprK QI)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p) :
    σ (ι * (p.q : QI)) * X ∈ S.A ∧
    let u := uOf σ S X p.q
    let t := tOf σ u
    u ≠ 0 ∧ u + 1 ≠ 0 ∧ t′ = ((p.q / 2 : ℚ) : L) * (1 + t ^ 2) ∧ t′ ≠ 0 ∧
    p.et.Defined S t ∧ e.eval σ S X = t′ * p.et.eval S t ∧
    (lvlExpr p.aT).eval S t = ((radicandK e).getD (.cst 1)).eval σ S X ∧
    p.et = etOf p.aT p.terms := by
  have _ : CharZero L := charZero_of_sigma σ
  simp only [toTrig, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨q, hq, s, hs, hp⟩ := hp
  -- T2-gcd: `q` is an integer combination of the trig nodes' exponents (S-T2a), each node's `σ(ir)X ∈ S.A`, so
  -- `σ(i·q)·X ∈ S.A` (S-T2b)
  obtain ⟨hq0, hqcl, -⟩ := chooseQ_spec hq
  have hA : σ (ι * (q : QI)) * X ∈ S.A := by
    refine sigma_mul_mem_of_closure σ S X (fun r hr => ?_) hqcl
    obtain ⟨s0, hs0, hs0q⟩ := List.mem_filterMap.mp hr
    obtain ⟨a0, rfl, hlin0, -⟩ := trigNode?_spec hs0q
    have := (ExprK.defined_of_mem_subterms hs0 hdef).2
    rwa [linK_eval σ S X a0 _ _ hlin0, map_zero, add_zero] at this
  obtain ⟨hu0, hu1, ht', ht'0, -, -, hmob⟩ := uOf_tOf σ hσ S X hX hq0 hA
  -- transcendence of `u` and `t`, and the evaluations
  have hu' : (uOf σ S X q)′ ≠ 0 := by
    rw [uOf_deriv σ hσ S X hX hA]
    exact mul_ne_zero (mul_ne_zero (sigma_iota_ne_zero σ) (Rat.cast_ne_zero.mpr hq0)) hu0
  have htU := eval₂_ne_zero_of_deriv σ hσ hu'
  have htK := eval₂_ne_zero_of_deriv σ hσ ht'0
  have htQ := eval₂_ne_zero_of_deriv (Rat.castHom L) (fun c => by
    change ((c : ℚ) : L)′ = 0
    rw [← map_ratCast σ c]
    exact hσ _) ht'0
  set u := uOf σ S X q with hu
  set t := tOf σ u with ht
  set φ := evK σ u htU with hφ
  have hφx : φ (LvlK.x 0) = uOf σ S X q := evK_x σ u htU
  have hφc : ∀ c, φ (LvlK.const c) = σ c := evK_const σ u htU
  -- the radicand: its value is in `P` and is `φ aK`; `aT` reads it at `t`
  have key : ∀ (Aexp : ExprK QI) (aK : LvlK QI 0) (aT : Lvl 0),
      Aexp.eval σ S X ∈ S.P → φ aK = Aexp.eval σ S X → realQ (toT aK) = some aT →
      nf q Aexp e = some s →
      ∀ terms : List (ℚ × Lvl 0),
        List.mapM (fun p => (realQ (toT p.2 * invTp q)).bind fun a => some (p.1, a)) s =
          some terms →
      (etOf aT terms).Defined S t ∧ e.eval σ S X = t′ * (etOf aT terms).eval S t ∧
        (lvlExpr aT).eval S t = Aexp.eval σ S X := by
    intro Aexp aK aT hP hφA haT hs terms hterms
    obtain ⟨hok, heval⟩ := nf_sound hq0 hA φ hφx hφc e s hs hdef
    have hAT : evK (Rat.castHom L) t htQ aT = Aexp.eval σ S X := by
      rw [realQ_eval σ htK htQ haT, evK_toT σ htU htK hmob, ← hφA]
    have hR : List.Forall₂ (fun a b => b.1 = a.1 ∧ t′ * evK (Rat.castHom L) t htQ b.2 = φ a.2)
        s terms := (mapM_forall₂ _ s terms hterms).imp (fun {a b} h => by
      obtain ⟨g, hg, hb⟩ := Option.bind_eq_some_iff.mp h
      cases hb
      refine ⟨rfl, ?_⟩
      change t′ * evK (Rat.castHom L) t htQ g = φ a.2
      rw [realQ_eval σ htK htQ hg, map_mul, evK_toT σ htU htK hmob, evK_invTp, ht']
      have h1t : 1 + t ^ 2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ht'; exact ht'0 ht'
      have hq2 : ((q / 2 : ℚ) : L) * ((2 / q : ℚ) : L) = 1 := by
        rw [← Rat.cast_mul, div_mul_div_comm, mul_comm q 2, div_self (by positivity), Rat.cast_one]
      calc _ = (((q / 2 : ℚ) : L) * ((2 / q : ℚ) : L)) * φ a.2 * ((1 + t ^ 2) / (1 + t ^ 2)) := by
            ring
        _ = φ a.2 := by rw [hq2, div_self h1t]; ring)
    obtain ⟨h1, h2⟩ := etOf_sound S htQ φ (t′) aT hAT hP s terms hR hok.1 (.rat 0) trivial
    refine ⟨h1, ?_, (lvlExpr_spec S htQ aT).2.trans hAT⟩
    have h2' : t′ * (etOf aT terms).eval S t = tval φ (wA σ S X Aexp) s := by
      rw [etOf, h2]; simp [Expr.eval]
    rw [h2', heval]
  rcases hr : radicandK e with _ | a
  · simp only [hr, Option.pure_def, Option.bind_eq_some_iff] at hp
    obtain ⟨aK, haK, aT, haT, terms, hterms, hp⟩ := hp
    cases haK
    cases hp
    simp only [hr, Option.getD_none] at hs
    simp only [Option.getD_none]
    refine ⟨hA, hu0, hu1, ht', ht'0, ?_⟩
    refine (fun h => ⟨h.1, h.2.1, h.2.2, by trivial⟩) (key (.cst 1) 1 aT ?_ ?_ haT hs terms hterms)
    · rw [ExprK.eval, map_one, ← S.E_zero]; exact S.E_mem _ S.A.zero_mem
    · rw [ExprK.eval, map_one, map_one]
  · simp only [hr, Option.pure_def, Option.bind_eq_some_iff] at hp
    obtain ⟨sa, hna, hp⟩ := hp
    split at hp
    · rename_i c
      simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨aK, haK, aT, haT, terms, hterms, hp⟩ := hp
      cases haK
      cases hp
      simp only [hr, Option.getD_some] at hs hna
      change nf q a a = some [((0 : ℚ), c)] at hna
      obtain ⟨hadef, haP⟩ := radicandK_defined hdef hr
      obtain ⟨-, haval⟩ := nf_sound hq0 hA φ hφx hφc a _ hna hadef
      simp only [Option.getD_some]
      refine ⟨hA, hu0, hu1, ht', ht'0, ?_⟩
      refine (fun h => ⟨h.1, h.2.1, h.2.2, by trivial⟩) (key a c aT haP ?_ haT hs terms hterms)
      rw [haval, tval_cons, tval_nil, wA_zero, mul_one, add_zero]
    · simp at hp

end Risch.Trig

namespace Risch.Analytic.A6d2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6d Risch.Analytic.A5b Risch.Build Risch.Trig
open Risch.M2I Risch.Analytic.A6e
open Filter Topology
open scoped Differential

/-! ## Evaluating an `Expr` along an analytic map -/

/-- The arguments of `e`'s `log` nodes (with repetitions). -/
def logArgs : Expr → List Expr
  | .x | .rat _ => []
  | .add a b | .mul a b => logArgs a ++ logArgs b
  | .neg a | .inv a | .zpow a _ | .exp a => logArgs a
  | .log a => a :: logArgs a

theorem ratCast_mk (z₀ : ℂ) (q : ℚ) :
    ((q : M z₀)) = mk z₀ (fun _ => ((q : ℚ) : ℂ)) (MeromorphicAt.const _ z₀) := by
  rw [show ((q : M z₀)) = algebraMap ℂ (M z₀) ((q : ℚ) : ℂ) by simp]
  rfl

/-- `D`'s logarithm of `b`'s value along `G` is the principal one. -/
def LgPrin {z₀ : ℂ} (D : ExpDomain z₀) (G : ℂ → ℂ) (b : Expr) : Prop :=
  ∀ hm : MeromorphicAt (fun z => cval (toK b) (G z)) z₀,
    ∃ hl : MeromorphicAt (fun z => Complex.log (cval (toK b) (G z))) z₀,
      D.toExpLog.Lg (mk z₀ _ hm) = mk z₀ _ hl

/-- **Evaluation along `G`.** In `D`'s structure at the germ of an analytic `G`, an `Expr` defined
there, whose `log` arguments all have `D`'s logarithm principal along `G`, has the germ of
`cval (toK s) ∘ G` as its value. -/
theorem eval_along {z₀ : ℂ} (D : ExpDomain z₀) (G : ℂ → ℂ) (hG : AnalyticAt ℂ G z₀) :
    ∀ s : Expr, (∀ b ∈ logArgs s, LgPrin D G b) →
      s.Defined D.toExpLog (mk z₀ G hG.meromorphicAt) →
      ∃ hm : MeromorphicAt (fun z => cval (toK s) (G z)) z₀,
        s.eval D.toExpLog (mk z₀ G hG.meromorphicAt) = mk z₀ _ hm := by
  intro s
  induction s with
  | x => intro _ _; exact ⟨hG.meromorphicAt, rfl⟩
  | rat q =>
    intro _ _
    have hc : (fun z => cval (toK (.rat q)) (G z)) = fun _ => ((q : ℚ) : ℂ) :=
      funext fun z => by simp only [toK, cval, map_ratCast]
    rw [hc]
    exact ⟨MeromorphicAt.const _ z₀, by rw [Expr.eval, ratCast_mk]⟩
  | add a b iha ihb =>
    intro hl hd
    obtain ⟨ha, ea⟩ := iha (fun c hc => hl c (List.mem_append_left _ hc)) hd.1
    obtain ⟨hb, eb⟩ := ihb (fun c hc => hl c (List.mem_append_right _ hc)) hd.2
    exact ⟨ha.add hb, by rw [Expr.eval, ea, eb, mk_add]; rfl⟩
  | mul a b iha ihb =>
    intro hl hd
    obtain ⟨ha, ea⟩ := iha (fun c hc => hl c (List.mem_append_left _ hc)) hd.1
    obtain ⟨hb, eb⟩ := ihb (fun c hc => hl c (List.mem_append_right _ hc)) hd.2
    exact ⟨ha.mul hb, by rw [Expr.eval, ea, eb, mk_mul]; rfl⟩
  | neg a ih =>
    intro hl hd
    obtain ⟨ha, ea⟩ := ih hl hd
    exact ⟨ha.neg, by rw [Expr.eval, ea, mk_neg]; rfl⟩
  | inv a ih =>
    intro hl hd
    obtain ⟨ha, ea⟩ := ih hl hd.1
    exact ⟨ha.inv, by rw [Expr.eval, ea, mk_inv']; rfl⟩
  | zpow a k ih =>
    intro hl hd
    obtain ⟨ha, ea⟩ := ih hl hd.1
    have hm : MeromorphicAt (fun z => cval (toK (.zpow a k)) (G z)) z₀ := by
      exact (ha.zpow k).congr (Eventually.of_forall fun z => by simp [toK, cval])
    refine ⟨hm, ?_⟩
    rw [Expr.eval, ea]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, mk_pow]
      exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [toK, cval])
    · rw [zpow_neg, zpow_natCast, mk_pow, mk_inv']
      exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [toK, cval, zpow_neg])
  | exp a ih =>
    intro hl hd
    obtain ⟨ha, ea⟩ := ih hl hd.1
    obtain ⟨f, hf, ef⟩ := D.an _ hd.2
    have hfe : f =ᶠ[𝓝[≠] z₀] fun z => cval (toK a) (G z) :=
      (mk_eq_mk z₀ hf.meromorphicAt ha).1 (ef.symm.trans ea)
    have hexp : (fun z => Complex.exp (f z)) =ᶠ[𝓝[≠] z₀]
        fun z => cval (toK (.exp a)) (G z) := by
      filter_upwards [hfe] with z hz
      simp only [toK, cval, hz]
    have hm : MeromorphicAt (fun z => cval (toK (.exp a)) (G z)) z₀ :=
      hf.cexp.meromorphicAt.congr hexp
    refine ⟨hm, ?_⟩
    change expAn z₀ (a.eval D.toExpLog _) = _
    rw [ef, expAn_mk hf, mk_eq_mk]
    exact hexp
  | log a ih =>
    intro hl hd
    obtain ⟨ha, ea⟩ := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) hd.1
    obtain ⟨hl', el⟩ := hl a List.mem_cons_self ha
    exact ⟨hl', by rw [Expr.eval, ea]; exact el⟩

/-! ## The `log` nodes of `e_t` -/

theorem logArgs_foldl {α : Type} (f : Expr → α → Expr) (P : Expr → Prop)
    (hf : ∀ acc a, (∀ b ∈ logArgs acc, P b) → ∀ b ∈ logArgs (f acc a), P b) :
    ∀ (l : List α) (acc : Expr), (∀ b ∈ logArgs acc, P b) → ∀ b ∈ logArgs (l.foldl f acc), P b := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons a l ih => intro acc h; exact ih _ (hf acc a h)

theorem logArgs_polyExpr (p : Poly ℚ) : logArgs (polyExpr p) = [] := by
  have := logArgs_foldl (fun acc i => Expr.add (.mul acc .x) (.rat (p.coeff i))) (fun _ => False)
    (fun acc a h b hb => by simp only [logArgs, List.append_nil] at hb; exact h b hb)
    (List.range (p.natDegree + 1)).reverse (.rat 0) (by simp [logArgs])
  unfold polyExpr
  exact List.eq_nil_iff_forall_not_mem.2 fun b hb => this b hb

theorem logArgs_lvlExpr (g : Lvl 0) : logArgs (lvlExpr g) = [] := by
  simp [lvlExpr, logArgs, logArgs_polyExpr]

theorem logArgs_etOf (aT : Lvl 0) (terms : List (ℚ × Lvl 0)) :
    ∀ b ∈ logArgs (etOf aT terms), b = lvlExpr aT := by
  unfold etOf
  refine logArgs_foldl _ (fun b => b = lvlExpr aT) (fun acc a h b hb => ?_) terms _ (by simp [logArgs])
  simp only [logArgs, List.mem_append] at hb
  rcases hb with hb | hb
  · exact h b hb
  · split_ifs at hb
    · simp [logArgs_lvlExpr] at hb
    · simp only [logArgs, logArgs_lvlExpr, List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | hb
      · rfl
      · simp [logArgs_lvlExpr] at hb

/-! ## Principal logarithms -/

/-- An analytic logarithm of `f` that is real at `x` is the principal one near `x`. -/
theorem log_principal {f ℓ : ℂ → ℂ} {x : ℂ} (hℓ : AnalyticAt ℂ ℓ x)
    (he : ∀ᶠ z in 𝓝 x, Complex.exp (ℓ z) = f z) (him : (ℓ x).im = 0) :
    ℓ =ᶠ[𝓝 x] fun z => Complex.log (f z) := by
  have hfx : f x = Complex.exp (ℓ x) := he.self_of_nhds.symm
  have hslit : f x ∈ Complex.slitPlane := by
    rw [hfx, ← Complex.re_add_im (ℓ x), him, Complex.ofReal_zero, zero_mul, add_zero,
      ← Complex.ofReal_exp]
    exact Complex.ofReal_mem_slitPlane.2 (Real.exp_pos _)
  have hfc : ContinuousAt f x :=
    (hℓ.continuousAt.cexp).congr_of_eventuallyEq (he.mono fun z hz => hz.symm)
  have hg : ContinuousAt (fun z => ℓ z - Complex.log (f z)) x :=
    hℓ.continuousAt.sub (hfc.clog hslit)
  have hg0 : ℓ x - Complex.log (f x) = 0 := by
    rw [hfx, Complex.log_exp] <;> simp [him, Real.pi_pos.le, Real.pi_pos]
  have hsmall : ∀ᶠ z in 𝓝 x, ‖ℓ z - Complex.log (f z)‖ < 2 * Real.pi := by
    exact hg.norm.eventually (Iio_mem_nhds (by
      show ‖ℓ x - Complex.log (f x)‖ < _
      rw [hg0, norm_zero]; exact Real.two_pi_pos))
  filter_upwards [he, hsmall] with z hz hs
  have hf0 : f z ≠ 0 := by rw [← hz]; exact Complex.exp_ne_zero _
  have h1 : Complex.exp (ℓ z - Complex.log (f z)) = 1 := by
    rw [Complex.exp_sub, hz, Complex.exp_log hf0, div_self hf0]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  rw [hn] at hs
  have hn0 : n = 0 := by
    by_contra hne
    have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [this] at hs
    nlinarith [Real.pi_pos]
  rw [hn0] at hn
  simpa [sub_eq_zero] using hn

/-! ## `KHypsK` for subterms -/

theorem cond_sub {e s : ExprK QI} (hs : s ∈ e.subterms) {c : ExprK.Cond QI} (hc : c ∈ s.conditions) :
    c ∈ e.conditions := by
  obtain ⟨u, hu, huc⟩ := List.mem_filterMap.1 hc
  exact List.mem_filterMap.2 ⟨u, subK_trans hu hs, huc⟩

theorem khyps_sub {e s : ExprK QI} (hs : s ∈ e.subterms) {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ}
    {D : ExpDomain z₀} (hk : KHypsK e z₀ L D) : KHypsK s z₀ L D :=
  ⟨fun a ha => hk.hL a (subK_trans ha hs), fun a ha => hk.hnz a (cond_sub hs ha),
    fun a ha => hk.hexp a (subK_trans ha hs), fun a ha => hk.hlogA a (subK_trans ha hs)⟩

theorem log_radicand_mem {e a : ExprK QI} (h : radicandK e = some a) :
    ExprK.log a ∈ e.subterms := by
  obtain ⟨s, hs, c, hsc⟩ := radicandK_spec h
  rcases radNodeK?_spec hsc with rfl | rfl
  · exact subK_trans (subK_unary (f := .exp) rfl (subK_mul_right (selfK _))) hs
  · exact subK_trans (subK_unary (f := .exp) rfl (subK_mul_left (selfK _))) hs

/-! ## A6d-2-P: the answer-independent pullback -/

/-- Punctured equality of two functions continuous at `z₀` is equality near `z₀`. -/
theorem eventuallyEq_of_punctured {f g : ℂ → ℂ} {z₀ : ℂ} (hf : ContinuousAt f z₀)
    (hg : ContinuousAt g z₀) (h : f =ᶠ[𝓝[≠] z₀] g) : f =ᶠ[𝓝 z₀] g := by
  have h0 : f z₀ = g z₀ := tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz
  by_cases hzz : z = z₀
  · rw [hzz]; exact h0
  · exact hz hzz

/-- **A6d-2-P (the pullback, answer-independent; amended with `hbr`, §22.11).** For any `e` that
`toTrig` accepts, at a real `x` with `KHypsK`, `cos(qx/2) ≠ 0`, `e_t`'s real conditions at
`tan(qx/2)`, and the principal branch on `e`'s `log` nodes at `x`: near `x`,
`e = e_t(τ_q)·τ_q′`. -/
theorem trig_pullback_gen (e : ExprK QI) (p : TrigProblem) (hp : toTrig e = some p) {x : ℝ}
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hbr : ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    cvalL L e =ᶠ[𝓝 (x : ℂ)] fun z => cval (toK p.et) (tauq p.q z) * deriv (tauq p.q) z := by
  obtain ⟨hdef, hF, hev⟩ := kbridge x L D e hk.hL hk.hnz hk.hexp hk.hlogA
  obtain ⟨-, -, -, -, ht'0, hdefT, heval, hrad, het⟩ :=
    toTrig_sound_rad (σZ (x : ℂ)) (σZ_const _) D.toExpLog (X (x : ℂ)) (X_deriv _) e hdef p hp
  obtain ⟨hτA, hτv, -⟩ := tauq_real p.q hcos
  have ht : tOf (σZ (x : ℂ)) (uOf (σZ (x : ℂ)) D.toExpLog (X (x : ℂ)) p.q) =
      mk (x : ℂ) (tauq p.q) hτA.meromorphicAt := tGerm_eq D p.q
  rw [ht] at hdefT heval hrad ht'0
  -- `B`, the radicand in `t`, evaluates along `τ`
  set B := lvlExpr p.aT with hBdef
  have htQ := eval₂_ne_zero_of_deriv (Rat.castHom (M (x : ℂ))) (fun c => by
    change ((c : ℚ) : M (x : ℂ))′ = 0
    rw [← map_ratCast (σZ (x : ℂ)) c]
    exact σZ_const _ _) ht'0
  obtain ⟨hBm, hBev⟩ := eval_along D (tauq p.q) hτA B (by simp [hBdef, logArgs_lvlExpr])
    (lvlExpr_spec D.toExpLog htQ p.aT).1
  -- `D`'s logarithm of `B` is principal
  have hLgB : LgPrin D (tauq p.q) B := by
    intro hm
    have hBev' : B.eval D.toExpLog (mk (x : ℂ) (tauq p.q) hτA.meromorphicAt) = mk (x : ℂ) _ hm :=
      hBev
    rcases hra : radicandK e with _ | a
    · rw [hra, Option.getD_none] at hrad
      have h1 : mk (x : ℂ) (fun z => cval (toK B) (tauq p.q z)) hm = 1 := by
        rw [← hBev', hrad]; simp [ExprK.eval]
      have hR : (fun z => cval (toK B) (tauq p.q z)) =ᶠ[𝓝[≠] (x : ℂ)] fun _ => (1 : ℂ) :=
        (mk_eq_mk (x : ℂ) hm (MeromorphicAt.const 1 _)).1 (h1.trans (mk_one (x : ℂ)))
      have hlog : (fun _ => (0 : ℂ)) =ᶠ[𝓝[≠] (x : ℂ)]
          fun z => Complex.log (cval (toK B) (tauq p.q z)) := by
        filter_upwards [hR] with z hz; rw [hz, Complex.log_one]
      refine ⟨(MeromorphicAt.const 0 _).congr hlog, ?_⟩
      rw [h1, ← (mk_eq_mk (x : ℂ) (MeromorphicAt.const 0 _) _).2 hlog]
      have h0 := D.toExpLog.Lg_E 0 D.toExpLog.A.zero_mem
      rw [D.toExpLog.E_zero] at h0
      rw [h0]; rfl
    · rw [hra, Option.getD_some] at hrad
      have hla := log_radicand_mem hra
      obtain ⟨hdl, hFl, hevl⟩ := kbridge x L D (.log a) (khyps_sub hla hk).hL (khyps_sub hla hk).hnz
        (khyps_sub hla hk).hexp (khyps_sub hla hk).hlogA
      obtain ⟨hda, hFa, heva⟩ := kbridge x L D a (khyps_sub (subK_unary (f := .log) rfl (selfK a)) (khyps_sub hla hk)).hL
        (khyps_sub (subK_unary (f := .log) rfl (selfK a)) (khyps_sub hla hk)).hnz
        (khyps_sub (subK_unary (f := .log) rfl (selfK a)) (khyps_sub hla hk)).hexp
        (khyps_sub (subK_unary (f := .log) rfl (selfK a)) (khyps_sub hla hk)).hlogA
      obtain ⟨hLa, hLe⟩ := hk.hL a hla
      have hprin := log_principal hLa hLe (hbr a hla)
      have hRa : cvalL L a =ᶠ[𝓝[≠] (x : ℂ)] fun z => cval (toK B) (tauq p.q z) :=
        (mk_eq_mk (x : ℂ) hFa.meromorphicAt hm).1 (heva.symm.trans (hrad.symm.trans hBev'))
      have hlog : L a =ᶠ[𝓝[≠] (x : ℂ)] fun z => Complex.log (cval (toK B) (tauq p.q z)) := by
        filter_upwards [nhdsWithin_le_nhds hprin, hRa] with z h1 h2
        rw [h1, h2]
      refine ⟨hLa.meromorphicAt.congr hlog, ?_⟩
      rw [← hBev', hrad, ← (mk_eq_mk (x : ℂ) hLa.meromorphicAt _).2 hlog]
      have : (ExprK.log a).eval (σZ (x : ℂ)) D.toExpLog (X (x : ℂ)) = D.toExpLog.Lg
          (a.eval (σZ (x : ℂ)) D.toExpLog (X (x : ℂ))) := rfl
      rw [← this, hevl]
      rfl
  -- `e_t` along `τ`
  have hall : ∀ b ∈ logArgs p.et, LgPrin D (tauq p.q) b := by
    intro b hb
    rw [het] at hb
    rw [logArgs_etOf _ _ b hb]
    exact hLgB
  obtain ⟨hm, hevt⟩ := eval_along D (tauq p.q) hτA p.et hall hdefT
  have hdτ : AnalyticAt ℂ (deriv (tauq p.q)) x := hτA.deriv
  have hgerm : mk (x : ℂ) (cvalL L e) hF.meromorphicAt =
      mk (x : ℂ) (fun z => cval (toK p.et) (tauq p.q z) * deriv (tauq p.q) z)
        (hm.mul hdτ.meromorphicAt) := by
    rw [← hev, heval, hevt, deriv_mk, mul_comm, mk_mul]
    rfl
  obtain ⟨hFt, -, -⟩ := A6b.integrand_real p.et hcond
  have hR : AnalyticAt ℂ (fun z => cval (toK p.et) (tauq p.q z) * deriv (tauq p.q) z) x :=
    ((show AnalyticAt ℂ (cval (toK p.et)) (tauq p.q x) by rw [hτv]; exact hFt).comp hτA).mul hdτ
  exact eventuallyEq_of_punctured hF.continuousAt hR.continuousAt
    ((mk_eq_mk (x : ℂ) _ _).1 hgerm)

/-! ## Definitions (ADR 0069 §22.5, signed off 2026-12-16) -/

/-- **D-FX0′.** A log-term list read in `x` through `tan(qz/2)`. -/
noncomputable def termsX (q : ℚ) (T : LTerms) : LTerms := T.map fun cu => (cu.1, cu.2 ∘ tauq q)

/-! ## The chart near a real point -/

/-- `q ≠ 0` (from the transfer at any point with `KHypsK`). -/
theorem toTrig_q_ne_zero {e : ExprK QI} {p : TrigProblem} (hp : toTrig e = some p) {x : ℝ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain (x : ℂ)} (hk : KHypsK e x L D) : p.q ≠ 0 := by
  obtain ⟨hdef, -, -⟩ := kbridge x L D e hk.hL hk.hnz hk.hexp hk.hlogA
  obtain ⟨-, -, -, ht', ht'0, -⟩ :=
    toTrig_sound_rad (σZ (x : ℂ)) (σZ_const _) D.toExpLog (X (x : ℂ)) (X_deriv _) e hdef p hp
  intro h0
  apply ht'0
  rw [ht', h0]
  simp

/-- `τ_q` maps a punctured neighbourhood of a real `x` (`cos(qx/2) ≠ 0`, `q ≠ 0`) into one of `τ_q x`. -/
theorem tendsto_tauq {q : ℚ} (hq : q ≠ 0) {x : ℝ} (hcos : Real.cos (q * x / 2) ≠ 0) :
    Tendsto (tauq q) (𝓝[≠] (x : ℂ)) (𝓝[≠] (tauq q x)) := by
  obtain ⟨hτA, hτv, hτd⟩ := tauq_real q hcos
  have h1 : (0 : ℝ) < 1 + Real.tan (q * x / 2) ^ 2 := by positivity
  have hd0 : ((q / 2 * (1 + Real.tan (q * x / 2) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero (div_ne_zero (Rat.cast_ne_zero.2 hq) two_ne_zero) h1.ne')
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact hτA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [hτd.eventually_ne hd0] with z hz using hz

/-- A function nonzero frequently on a punctured neighbourhood of `τ_q x`, read through `τ_q`. -/
theorem order_comp_ne_top {q : ℚ} (hq : q ≠ 0) {x : ℝ} (hcos : Real.cos (q * x / 2) ≠ 0) {U : ℂ → ℂ}
    (hU : MeromorphicAt U (tauq q x)) (hfr : ∃ᶠ w in 𝓝[≠] (tauq q x), U w ≠ 0) :
    MeromorphicAt (U ∘ tauq q) x ∧ meromorphicOrderAt (U ∘ tauq q) x ≠ ⊤ := by
  obtain ⟨hτA, -, -⟩ := tauq_real q hcos
  have hm : MeromorphicAt (U ∘ tauq q) x := hU.comp_analyticAt hτA
  refine ⟨hm, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).2 ?_⟩
  rcases hU.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact absurd (h0.and_frequently hfr) (by simp)
  · exact (tendsto_tauq hq hcos).eventually hne

/-! ## The composition: a `t`-level log form gives an `x`-level one -/

/-- **The composition (proof-internal).** A6d-2-P near every point of `I`, and at `t = tan(qx/2)` the
`t`-level identity `e_t = V′ + Σ cᵢ·Uᵢ′/Uᵢ` (punctured): A6e-C's conclusion for `e` on `I`, with `V ∘ τ_q`
and the terms read through `τ_q`. -/
theorem formB_trig (e : ExprK QI) (p : TrigProblem) (hp : toTrig e = some p) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x)) (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) {V : ℂ → ℂ} {T : LTerms}
    (hV : ∀ x ∈ I, MeromorphicAt V (tauq p.q x))
    (hU : ∀ cu ∈ T, ∀ x ∈ I, MeromorphicAt cu.2 (tauq p.q x) ∧ ∃ᶠ w in 𝓝[≠] (tauq p.q x), cu.2 w ≠ 0)
    (hid : ∀ x ∈ I, cval (toK p.et) =ᶠ[𝓝[≠] (tauq p.q x)]
      fun w => deriv V w + (T.map fun cu => cu.1 * logDeriv cu.2 w).sum) :
    FormB I (cvalL L e) (V ∘ tauq p.q) (termsX p.q T) := by
  classical
  refine logForm_along hIo hIc (fun x hx => ?_) (fun x hx => ?_) (fun cu hcu x hx => ?_) (fun x hx => ?_)
  · obtain ⟨-, hF, -⟩ := kbridge x L (D x) e (hk x hx).hL (hk x hx).hnz (hk x hx).hexp (hk x hx).hlogA
    exact hF
  · exact (hV x hx).comp_analyticAt (tauq_real p.q (hcos x hx)).1
  · obtain ⟨cu', hcu', rfl⟩ := List.mem_map.1 hcu
    exact order_comp_ne_top (toTrig_q_ne_zero hp (hk x hx)) (hcos x hx) (hU cu' hcu' x hx).1 (hU cu' hcu' x hx).2
  · obtain ⟨hτA, -, -⟩ := tauq_real p.q (hcos x hx)
    have hτt := tendsto_tauq (toTrig_q_ne_zero hp (hk x hx)) (hcos x hx)
    have hpb := trig_pullback_gen e p hp L (D x) (hk x hx) (hcos x hx) (hcond x hx) (hbr x hx)
    -- near `x` (punctured): `τ` analytic, `V` and every `Uᵢ` analytic at `τ z`, and the `t`-level identity
    have hVa : ∀ᶠ z in 𝓝[≠] (x : ℂ), AnalyticAt ℂ V (tauq p.q z) :=
      hτt.eventually (hV x hx).eventually_analyticAt
    have hUa : ∀ᶠ z in 𝓝[≠] (x : ℂ), ∀ cu ∈ T.toFinset, AnalyticAt ℂ cu.2 (tauq p.q z) :=
      (Filter.eventually_all_finset _).2 fun cu hcu =>
        hτt.eventually (hU cu (List.mem_toFinset.1 hcu) x hx).1.eventually_analyticAt
    have hτn : ∀ᶠ z in 𝓝[≠] (x : ℂ), AnalyticAt ℂ (tauq p.q) z :=
      nhdsWithin_le_nhds hτA.eventually_analyticAt
    filter_upwards [hVa, hUa, hτn, hτt.eventually (hid x hx), nhdsWithin_le_nhds hpb]
      with z hVz hUz hτz hidz hpbz
    rw [hpbz, hidz, add_mul, termsX, List.map_map, ← List.sum_map_mul_right]
    congr 1
    · exact (deriv_comp z hVz.differentiableAt hτz.differentiableAt).symm
    · congr 1
      refine List.map_congr_left fun cu hcu => ?_
      simp only [Function.comp_apply]
      rw [logDeriv_comp ((hUz cu (List.mem_toFinset.2 hcu)).differentiableAt) hτz.differentiableAt]
      ring

/-! ## A6d-2a: between chart points -/

theorem lvlFn_analytic_of_ne {a : Lvl 0} {z : ℂ} (h : lvlFn a z ≠ 0) : AnalyticAt ℂ (lvlFn a) z := by
  have hd : AC1.polyQ (show Frac ℚ from a).1.toRatFunc.denom z ≠ 0 := by
    intro h0; apply h; simp only [lvlFn, AC1.ratFnC, h0, div_zero]
  exact (AC1.polyQ_analytic _ z).div (AC1.polyQ_analytic _ z) hd

/-- `tan(q·/2)` is continuous on `I` where `cos(q·/2) ≠ 0`. -/
theorem tan_continuousOn {q : ℚ} {I : Set ℝ} (hcos : ∀ x ∈ I, Real.cos (q * x / 2) ≠ 0) :
    ContinuousOn (fun x : ℝ => Real.tan (q * x / 2)) I := fun x hx => by
  have h1 : ContinuousAt (fun y : ℝ => (q : ℝ) * y / 2) x :=
    ((continuous_const.mul continuous_id).div_const (2 : ℝ)).continuousAt
  have h2 : ContinuousAt Real.tan ((q : ℝ) * x / 2) := Real.continuousAt_tan.2 (hcos x hx)
  exact (ContinuousAt.comp (f := fun y : ℝ => (q : ℝ) * y / 2) h2 h1).continuousWithinAt

/-- **The common proof of A6d-2a.** For a family whose log form `(V, T)` at a branch `Y` satisfies the
family's identity, meromorphy and `hnz` at every point where `Y` is analytic with `Y² = P`: with the
sibling bridge `hsib` for `e_t`, a branch along `tan(q·I/2)` and A6e-C's conclusion on `I`. -/
theorem along_trig (e : ExprK QI) (p : TrigProblem) (hp : toTrig e = some p) {inp : Risch.Hyp.HypInput}
    (hsib : SibHyp inp p.et) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn inp.P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0)
    (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms)
    (hfam : ∀ (Y : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ Y t → (∀ᶠ w in 𝓝 t, Y w ^ 2 = lvlFn inp.P w) →
      MeromorphicAt (VT Y).1 t ∧ (∀ cu ∈ (VT Y).2, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0) ∧
      hypSrcFn inp Y =ᶠ[𝓝[≠] t] fun w => deriv (VT Y).1 w + ((VT Y).2.map fun cu => cu.1 * logDeriv cu.2 w).sum) :
    ∃ Y : ℂ → ℂ, HypAlong inp.P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
      FormB I (cvalL L e) ((VT Y).1 ∘ tauq p.q) (termsX p.q (VT Y).2) := by
  set J := (fun x : ℝ => Real.tan (p.q * x / 2)) '' I with hJ
  have hJc : IsPreconnected J := hIc.image _ (tan_continuousOn hcos)
  obtain ⟨Y, hY, hE⟩ := eAlong_of_sib hsib hJc
    (by rintro _ ⟨x, hx, rfl⟩; exact hcond x hx)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨lvlFn_analytic_of_ne (hP x hx), hP x hx⟩)
  have hτ : ∀ x ∈ I, tauq p.q x = ((Real.tan (p.q * x / 2) : ℝ) : ℂ) := fun x hx =>
    (tauq_real p.q (hcos x hx)).2.1
  have hmem : ∀ x ∈ I, Real.tan (p.q * x / 2) ∈ J := fun x hx => ⟨x, hx, rfl⟩
  refine ⟨Y, hY, formB_trig e p hp hIo hIc L D hk hcos hcond hbr (fun x hx => ?_) (fun cu hcu x hx => ?_)
    (fun x hx => ?_)⟩
  · rw [hτ x hx]
    exact (hfam Y _ (hY _ (hmem x hx)).1 (hY _ (hmem x hx)).2).1
  · rw [hτ x hx]
    exact (hfam Y _ (hY _ (hmem x hx)).1 (hY _ (hmem x hx)).2).2.1 cu hcu
  · rw [hτ x hx]
    exact (hE _ (hmem x hx)).2.1.symm.trans (hfam Y _ (hY _ (hmem x hx)).1 (hY _ (hmem x hx)).2).2.2

open Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.G0 Risch.G0K in
/-- **A6d-2a-H (Hyp, normalized; amended with `hbr`).** -/
theorem trig_hyp_formB (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r) {f : HypFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
      FormB I (cvalL L e) (hypV f Y ∘ tauq p.q) (termsX p.q (hypTerms f)) := by
  obtain ⟨-, ⟨c, -, rfl⟩, -⟩ := routeExpr3_hyp pr pr2 p.et pE hpE nq hq s r hr
  exact along_trig e p hp (fun hc hC S X hX hg hd => hyp_bridge_norm_evX hpE hq s
      (HypResult.src_of_full _ hf) hc hC S X hX hg hd) hIo hIc L D hk hcos hcond hP hbr
    (fun Y => (hypV f Y, hypTerms f)) fun Y t hYa hsq =>
      ⟨(lvlFn_mero _ _).add ((lvlFn_mero _ _).mul hYa.meromorphicAt),
        fun cu hcu => ⟨baseTerms_mero f.base cu hcu t, hyp_hnz _ _ hf cu hcu t⟩, hyp_hid _ _ hf hYa hsq⟩

open Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.G0 Risch.G0K in
/-- **A6d-2a-B (HypB, normalized; amended with `hbr`).** -/
theorem trig_hypB_formB (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r) {f : HypBFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
      FormB I (cvalL L e) (hypBV f Y ∘ tauq p.q) (termsX p.q (hypBTerms f Y)) := by
  obtain ⟨-, ⟨ca, cl, -, rfl⟩, -⟩ := routeExpr3_hypB pr pr2 p.et pE hpE nq hq s r hr
  exact along_trig e p hp (fun hc hC S X hX hg hd => hyp_bridge_norm_evX hpE hq s
      (HypBResult.src_of_full _ hf) hc hC S X hX hg hd) hIo hIc L D hk hcos hcond hP hbr
    (fun Y => (hypBV f Y, hypBTerms f Y)) fun Y t hYa hsq =>
      ⟨(lvlFn_mero _ _).add ((lvlFn_mero _ _).mul hYa.meromorphicAt),
        fun cu hcu => ⟨hypBTerms_mero f hYa cu hcu, hypB_hnz _ _ _ hf hYa hsq cu hcu⟩,
        hypB_hid _ _ _ hf hYa hsq⟩

open Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.G0 Risch.G0K in
/-- **A6d-2a-K (HypK, normalized; amended with `hbr`).** For every embedding `σ`. -/
theorem trig_hypK_formB (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r) {f : HypKFull (QF o.d) (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
      FormB I (cvalL L e) (hypKV σ f Y ∘ tauq p.q) (termsX p.q (hypKTerms σ f Y)) := by
  have hrK := (routeExpr3_hypK pr pr2 p.et pE hpE nq hq s o r hr).2.2.1
  subst hrK
  exact along_trig e p hp (fun hc hC S X hX hg hd => hyp_bridge_norm_evX hpE hq s
      (HypKResult.src_of_full _ hf) hc hC S X hX hg hd) hIo hIc L D hk hcos hcond hP hbr
    (fun Y => (hypKV σ f Y, hypKTerms σ f Y)) fun Y t hYa hsq =>
      ⟨(lvlFn_mero _ _).add ((lvlKFn_mero σ _ _).mul hYa.meromorphicAt),
        fun cu hcu => ⟨hypKTerms_mero σ f hYa cu hcu, hypK_hnz _ _ _ _ hf σ hYa hsq cu hcu⟩,
        hypK_hid _ _ _ _ hf σ hYa hsq⟩

open Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.G0 Risch.G0K in
/-- **A6d-2a-H (Hyp, unnormalized; amended with `hbr`).** -/
theorem trig_hyp_formB_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.hyp pE hpE hk' hn s r))) {f : HypFull (pE.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
      FormB I (cvalL L e) (hypV f Y ∘ tauq p.q) (termsX p.q (hypTerms f)) := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 p.et _ h2).symm
  obtain ⟨-, c, -, rfl⟩ := routeExpr_hyp pr p.et pE hpE hk' hn s r h1
  exact along_trig e p hp (fun hc hC S X hX hg hd => hyp_bridge_evX hpE hk' hn s
      (HypResult.src_of_full _ hf) hc hC S X hX hg hd) hIo hIc L D hk hcos hcond hP hbr
    (fun Y => (hypV f Y, hypTerms f)) fun Y t hYa hsq =>
      ⟨(lvlFn_mero _ _).add ((lvlFn_mero _ _).mul hYa.meromorphicAt),
        fun cu hcu => ⟨baseTerms_mero f.base cu hcu t, hyp_hnz _ _ hf cu hcu t⟩, hyp_hid _ _ hf hYa hsq⟩

open Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.G0 Risch.G0K in
/-- **A6d-2a-B (HypB, unnormalized; amended with `hbr`).** -/
theorem trig_hypB_formB_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r)) {f : HypBFull (pE.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
      FormB I (cvalL L e) (hypBV f Y ∘ tauq p.q) (termsX p.q (hypBTerms f Y)) := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, rfl⟩, -⟩ := routeExpr2_hypB pr pr2 p.et pE hpE hk' hn s r h2
  exact along_trig e p hp (fun hc hC S X hX hg hd => hyp_bridge_evX hpE hk' hn s
      (HypBResult.src_of_full _ hf) hc hC S X hX hg hd) hIo hIc L D hk hcos hcond hP hbr
    (fun Y => (hypBV f Y, hypBTerms f Y)) fun Y t hYa hsq =>
      ⟨(lvlFn_mero _ _).add ((lvlFn_mero _ _).mul hYa.meromorphicAt),
        fun cu hcu => ⟨hypBTerms_mero f hYa cu hcu, hypB_hnz _ _ _ hf hYa hsq cu hcu⟩,
        hypB_hid _ _ _ hf hYa hsq⟩

open Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.G0 Risch.G0K in
/-- **A6d-2a-K (HypK, unnormalized; amended with `hbr`).** For every embedding `σ`. -/
theorem trig_hypK_formB_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r)) {f : HypKFull (QF o.d) (pE.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
      FormB I (cvalL L e) (hypKV σ f Y ∘ tauq p.q) (termsX p.q (hypKTerms σ f Y)) := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  have hrK := (routeExpr2_hypK pr pr2 p.et pE hpE hk' hn s o r h2).2.2.1
  subst hrK
  exact along_trig e p hp (fun hc hC S X hX hg hd => hyp_bridge_evX hpE hk' hn s
      (HypKResult.src_of_full _ hf) hc hC S X hX hg hd) hIo hIc L D hk hcos hcond hP hbr
    (fun Y => (hypKV σ f Y, hypKTerms σ f Y)) fun Y t hYa hsq =>
      ⟨(lvlFn_mero _ _).add ((lvlKFn_mero σ _ _).mul hYa.meromorphicAt),
        fun cu hcu => ⟨hypKTerms_mero σ f hYa cu hcu, hypK_hnz _ _ _ _ hf σ hYa hsq cu hcu⟩,
        hypK_hid _ _ _ _ hf σ hYa hsq⟩

end Risch.Analytic.A6d2

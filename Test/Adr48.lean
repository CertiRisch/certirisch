import Risch.Analytic.TrigGerm2

/-! # ADR 0048 (stage A5b): tests

The tests of ADR 0048's draft (signed off as v2), with the re-review's L-2 folded in at A5b-b:
`pair_to_ratio` applied (`pair_ratio_instance`); `PiControl.pi_control` shows the inclusion is
strict. -/

noncomputable section

namespace Risch.Analytic.TestsA5b

open Risch Risch.Analytic Risch.Analytic.Alg Risch.Analytic.A5b Risch.Build Risch.G0 Risch.Hyp
open Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology

/-! ## The scale is genuine: `w = 1` is A7's form, and the scale is read -/

/-- With `w = 1`, A5b-HS is A7-H-S (the same conclusion). -/
example {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (hι : ∀ a : K, ι a′ = (ι a)′) (prod : HypInput → Option HypCert) (inp : HypInput)
    {f : HypFull inp} (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  have := hyp_germ_struct_w ι 1 (fun a => by rw [one_mul]; exact hι a) prod inp hf R ℓ ρ hℓ hρ
  rwa [one_mul] at this

/-- `map_logDeriv_w` reads the scale: with `ι` scaling by `w`, `logDeriv` is scaled by `w`
(on `K = M z₀` with the derivation `w·d/dz`, `ι = id`): the identity at `a = X`. -/
example (z₀ : ℂ) (w : M z₀) :
    w * Differential.logDeriv (X z₀) = w * (X z₀)⁻¹ := by
  rw [Differential.logDeriv, X_deriv, one_div]

/-! ## Degenerate settings -/

/-- HypK's `.base` answer is unreachable through `routeExpr3` (empty stage-2a and `ℚ`-log
producers), at any input and any `ℚ(√d)` producer. -/
example (o : HypKOffer) (inp : HypInput) (r' : HypBResult inp) :
    rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) inp ≠ .base r' :=
  rischHypK_none_ne_base _ inp r'

/-- **`cos(qz₀/2) = 0` is not excluded by the trig layer.** At `z = π` (`q = 1`), `u = e^{iz} = −1`
and `t = −i(u − 1)/(u + 1)` has a pole; `trig_model`'s hypotheses (`KHypsK` and the route's
answer) say nothing about `u + 1`, and its germ `w = (t′)⁻¹` is nonzero (`scaled_setup`): the
germ field holds `t`'s pole. Here, the point is genuinely reached: `exp(iπ) = −1`. -/
example : Complex.exp (Complex.I * Real.pi) + 1 = 0 := by
  rw [mul_comm, Complex.exp_mul_I]
  simp

/-! ## Non-vacuity of the reads' existence halves (consumed) -/

theorem trigG0Reads_realization {e : ExprK QI} {q : ℚ} {inp : G0Input} {g : Lvl inp.m}
    {ic : TowerIntegralCert inp.T g} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : TrigG0Reads e q inp ic z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : OrigRealization inp ℂ K, ∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx⟩

theorem trigHypReads_realization {e : ExprK QI} {q : ℚ} {inp : HypInput} {f : HypFull inp} {z₀ : ℂ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : TrigHypReads e q inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K, ∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx⟩

theorem trigHypBReads_realization {e : ExprK QI} {q : ℚ} {inp : HypInput} {f : HypBFull inp} {z₀ : ℂ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : TrigHypBReads e q inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K, ∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx⟩

theorem trigHypKReads_realization {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {e : ExprK QI} {q : ℚ} {inp : HypInput} {f : HypKFull k inp} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ}
    {D : ExpDomain z₀} (h : TrigHypKReads e q inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealizationK k inp ℂ K,
          ∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx⟩

/-- **(v2, L-3.)** The `direct` reads' existence half names the pullback exactly: the run's map reads
`x` as `t`, and the scale is `(t′)⁻¹`. -/
theorem trigDirectReads_pullback {e : ExprK QI} {q : ℚ} {o : RepOut}
    {c : TowerIntegralCert o.T o.top} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : TrigDirectReads e q o c z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ ∃ ψ : Lvl o.n →+* K, ι (ψ (Lvl.x o.n)) = tGerm D q := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, -, ψ, -, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, ψ, hx⟩

/-! ## (v2, L-1) `w = 0` admits no realization (the review's probe 10): `w ≠ 0` is derivable -/

theorem no_orig_w0 {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = 0 * (ι a)′) {inp : G0Input}
    (R : OrigRealization inp ℂ K) : False := by
  have h := hι (R.ev (Lvl.x 0))
  rw [R.x_deriv, map_one, zero_mul] at h
  exact one_ne_zero h

theorem no_hyp_w0 {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = 0 * (ι a)′) {inp : HypInput}
    (R : HypRealization inp ℂ K) : False := by
  have h := hι (R.ev (Lvl.x 0))
  rw [R.x_deriv, map_one, zero_mul] at h
  exact one_ne_zero h

theorem no_hypK_w0 {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    {k : Type} [Field k] [DecidableEq k] [CharZero k]
    (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = 0 * (ι a)′) {inp : HypInput}
    (R : HypRealizationK k inp ℂ K) : False := no_hyp_w0 ι hι R.toHypRealization

/-! ## Re-review L-2: pair branches give ratio branches -/

/-- `pair_to_ratio` on one term: logarithms `a`, `b` of `u = expAn a`, `v = expAn b` give the ratio
branch `a − b` of `u/v`. (`PiControl.pi_control` below shows the converse fails at `z₀ = π`.) -/
theorem pair_ratio_instance {z₀ : ℂ} {a b : M z₀} (ha : a ∈ AnG z₀) (hb : b ∈ AnG z₀) :
    RatioBranches z₀ [()] (fun _ => expAn z₀ a) (fun _ => expAn z₀ b) (fun _ => a - b) :=
  pair_to_ratio z₀ [()] _ _ (fun _ => a) (fun _ => b) fun _ _ => ⟨ha, rfl, hb, rfl⟩

end Risch.Analytic.TestsA5b

/-! ## M-1 (a): the control at `z₀ = π` (the HypK entry `m:458`, `q = 1`)

The entry's certificate has one log term `⟨i/2, x, −i/2⟩` on `Y² = 2 + 2x⁴` (the normalized
radicand, `ELHypK`'s `PLit`). Read at the pullback (`x ↦ t`, `t = tan(z/2)`), its conjugate arguments
are `t ± β·Y` with `β = −i/2`. At `π`, `t` has a pole: **both arguments have double poles (no pair
branches), while their ratio is analytic with value `−1` (a ratio branch exists).** `S = cot(z/2)`,
written `i(e^{iz} + 1)/(e^{iz} − 1)`, is analytic at `π` with `S(π) = 0`; `t = S⁻¹`. -/

namespace PiControl

open Risch Risch.Analytic Risch.Analytic.Alg Risch.Analytic.A5b
open scoped Differential
open Filter Topology

noncomputable def pt : ℂ := (Real.pi : ℂ)

noncomputable def ef (z : ℂ) : ℂ := Complex.exp (Complex.I * z)
noncomputable def sfun (z : ℂ) : ℂ := Complex.I * (ef z + 1) / (ef z - 1)

theorem exp_pt : ef pt = -1 := by
  rw [ef, pt, mul_comm, Complex.exp_mul_I]; simp

theorem den_ne : ef pt - 1 ≠ 0 := by rw [exp_pt]; norm_num

theorem ef_an : AnalyticAt ℂ ef pt := (analyticAt_const.mul analyticAt_id).cexp

theorem sfun_an : AnalyticAt ℂ sfun pt :=
  (analyticAt_const.mul (ef_an.add analyticAt_const)).div (ef_an.sub analyticAt_const) den_ne

theorem sfun_pt : sfun pt = 0 := by simp [sfun, exp_pt]

/-- `S = cot(z/2)` as a germ at `π`, and `t = S⁻¹ = tan(z/2)`. -/
noncomputable def S : M pt := mk pt sfun sfun_an.meromorphicAt
noncomputable def t : M pt := S⁻¹

/-- A constant as a germ. -/
theorem cst (c : ℂ) : algebraMap ℂ (M pt) c = mk pt (fun _ => c) (MeromorphicAt.const c pt) := rfl

/-- `S ≠ 0`: its derivative at `π` is `−1/2`. -/
theorem S_ne : S ≠ 0 := by
  intro h0
  have hd : (S)′ = 0 := by rw [h0, map_zero]
  have he : HasDerivAt ef (ef pt * Complex.I) pt :=
    ((hasDerivAt_id pt).const_mul Complex.I).cexp.congr_deriv (by simp [ef])
  have hsd : HasDerivAt sfun (-(1 / 2)) pt := by
    have h := ((he.add_const 1).const_mul Complex.I).div (he.sub_const 1) den_ne
    refine h.congr_deriv ?_
    rw [exp_pt]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [S, deriv_mk] at hd
  exact mk_ne_zero pt sfun_an.deriv (by rw [hsd.deriv]; norm_num) hd

/-- The analytic square root of `2·S⁴ + 2` near `π` (value `√2`). -/
noncomputable def gfun (z : ℂ) : ℂ := 2 * sfun z ^ 4 + 2
noncomputable def rfun (z : ℂ) : ℂ := gfun z ^ ((2 : ℂ)⁻¹)

theorem gfun_pt : gfun pt = 2 := by simp [gfun, sfun_pt]

theorem rfun_an : AnalyticAt ℂ rfun pt := by
  have hg : AnalyticAt ℂ gfun pt := (analyticAt_const.mul (sfun_an.pow 4)).add analyticAt_const
  exact hg.cpow analyticAt_const (by rw [gfun_pt]; simp [Complex.slitPlane])

theorem rfun_sq (z : ℂ) : rfun z ^ 2 = gfun z := Complex.cpow_ofNat_inv_pow _ 2

theorem rfun_pt_ne : rfun pt ≠ 0 := by
  intro h; have := rfun_sq pt; rw [h, gfun_pt] at this; norm_num at this

/-- `β = −i/2`, the log term's `b`, read by `σC`. -/
noncomputable def β : ℂ := -Complex.I / 2

theorem β_ne : β ≠ 0 := by simp [β, Complex.I_ne_zero]

/-- The numerators `S ± β·V`, `V = S²·Y = ε·√(2S⁴ + 2)`, as analytic functions. -/
noncomputable def nfun (s ε : ℂ) (z : ℂ) : ℂ := sfun z + s * β * (ε * rfun z)

theorem nfun_an (s ε : ℂ) : AnalyticAt ℂ (nfun s ε) pt :=
  sfun_an.add (analyticAt_const.mul (analyticAt_const.mul rfun_an))

theorem nfun_pt (s ε : ℂ) : nfun s ε pt = s * β * (ε * rfun pt) := by simp [nfun, sfun_pt]

theorem nfun_ne {s ε : ℂ} (hs : s ≠ 0) (hε : ε ≠ 0) : nfun s ε pt ≠ 0 := by
  rw [nfun_pt]; exact mul_ne_zero (mul_ne_zero hs β_ne) (mul_ne_zero hε rfun_pt_ne)

/-- **The control.** For every `Y` with `Y² = 2 + 2t⁴` at `π` (either sign of the curve's branch):
no pair branches of `t ± β·Y`, and a ratio branch of `(t + β·Y)/(t − β·Y)`. -/
theorem pi_control (Y : M pt) (hY : Y ^ 2 = 2 + 2 * t ^ 4) :
    (¬ ∃ lp lm : Unit → M pt, PairBranches pt [()] (fun _ => t + algebraMap ℂ (M pt) β * Y)
      (fun _ => t - algebraMap ℂ (M pt) β * Y) lp lm) ∧
    ∃ lam : Unit → M pt, RatioBranches pt [()] (fun _ => t + algebraMap ℂ (M pt) β * Y)
      (fun _ => t - algebraMap ℂ (M pt) β * Y) lam := by
  have hS := S_ne
  set R := mk pt rfun rfun_an.meromorphicAt with hRdef
  have hR0 : R ≠ 0 := mk_ne_zero pt rfun_an rfun_pt_ne
  -- `(S²·Y)² = R²`
  have hV2 : (S ^ 2 * Y) ^ 2 = R ^ 2 := by
    have h1 : (S ^ 2 * Y) ^ 2 = algebraMap ℂ (M pt) 2 * S ^ 4 + algebraMap ℂ (M pt) 2 := by
      rw [mul_pow, hY, map_ofNat]
      have : t = S⁻¹ := rfl
      rw [this]; field_simp
    rw [h1]
    simp only [cst, S, hRdef, mk_pow, mk_mul, mk_add]
    rw [mk_eq_mk]
    exact Eventually.of_forall fun z => by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, rfun_sq, gfun]
  -- so `S²·Y = ε·R`, `ε = ±1`
  obtain ⟨ε, hε, hVe⟩ : ∃ ε : ℂ, ε ≠ 0 ∧ S ^ 2 * Y = algebraMap ℂ (M pt) ε * R := by
    have hq : (S ^ 2 * Y / R) * (S ^ 2 * Y / R) = 1 := by
      rw [← sq, div_pow, hV2, div_self (pow_ne_zero 2 hR0)]
    rcases mul_self_eq_one_iff.mp hq with h | h
    · exact ⟨1, one_ne_zero, by rw [map_one, one_mul, ← div_eq_one_iff_eq hR0, h]⟩
    · refine ⟨-1, by norm_num, ?_⟩
      rw [div_eq_iff hR0] at h
      rw [h, map_neg, map_one]
  -- `S²·(t ± β·Y)` is the analytic, nonzero-at-`π` germ `mk (nfun (±1) ε)`
  have hN : ∀ s : ℂ, S ^ 2 * (t + algebraMap ℂ (M pt) (s * β) * Y) =
      mk pt (nfun s ε) (nfun_an s ε).meromorphicAt := by
    intro s
    have : t = S⁻¹ := rfl
    have e1 : S ^ 2 * (t + algebraMap ℂ (M pt) (s * β) * Y) =
        S + algebraMap ℂ (M pt) (s * β) * (S ^ 2 * Y) := by
      rw [this]; field_simp
    rw [e1, hVe]
    simp only [cst, S, hRdef, mk_mul, mk_add]
    rw [mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [nfun, mul_assoc]
  have hplus : t + algebraMap ℂ (M pt) β * Y = t + algebraMap ℂ (M pt) (1 * β) * Y := by
    rw [one_mul]
  have hminus : t - algebraMap ℂ (M pt) β * Y = t + algebraMap ℂ (M pt) (-1 * β) * Y := by
    rw [neg_one_mul, map_neg, neg_mul, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rintro ⟨lp, lm, h⟩
    obtain ⟨hA, hE, -, -⟩ := h () (List.mem_singleton_self _)
    obtain ⟨G, hG, -, hGe⟩ := (branch_exists_iff pt _).1 ⟨_, hA, hE⟩
    have h2 := hN 1
    have hGe' : t + algebraMap ℂ (M pt) β * Y = mk pt G hG.meromorphicAt := hGe
    rw [← hplus, hGe', S, mk_pow, mk_mul, mk_eq_mk] at h2
    have h3 := eq_of_punctured pt ((sfun_an.pow 2).mul hG).continuousAt
      (nfun_an 1 ε).continuousAt h2
    simp only [Pi.mul_apply, Pi.pow_apply, sfun_pt] at h3
    exact nfun_ne one_ne_zero hε (by rw [← h3]; ring)
  · have hp := hN 1
    have hm := hN (-1)
    rw [← hplus] at hp
    rw [← hminus] at hm
    have hquot : (t + algebraMap ℂ (M pt) β * Y) / (t - algebraMap ℂ (M pt) β * Y) =
        mk pt (fun z => nfun 1 ε z / nfun (-1) ε z)
          ((nfun_an 1 ε).div (nfun_an (-1) ε) (nfun_ne (by norm_num) hε)).meromorphicAt := by
      rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hS), hp, hm, div_eq_mul_inv,
        mk_inv pt (nfun_an (-1) ε) (nfun_ne (by norm_num) hε), mk_mul]
      rfl
    obtain ⟨a, hA, hE⟩ := (branch_exists_iff pt _).2 ⟨_,
      (nfun_an 1 ε).div (nfun_an (-1) ε) (nfun_ne (by norm_num) hε),
      div_ne_zero (nfun_ne one_ne_zero hε) (nfun_ne (by norm_num) hε), hquot⟩
    exact ⟨fun _ => a, fun _ _ => ⟨hA, hE⟩⟩

end PiControl

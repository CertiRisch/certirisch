import Risch.Analytic.TrigCross
import Risch.Analytic.FloorForm
import Risch.Analytic.Improper
import Risch.Analytic.RiobooTrigQ

/-! # ADR 0066 (stage A6d-1a): the path test on `1/(2 + cos x)` (kernel run)

`routeTrig3`'s run on `1/(2 + cos x)` with producers that offer nothing, checked in the kernel (`ctlT_ok`): A6d's
statements on the run's own certificate over `J = ℝ`, chart points included; the jump `2π/√3` across `π` and its
lattice membership; refutations of the mutated statements (review M-1) and the controls. The kernel run costs about
9 GB (sequential phase at the build).
-/

namespace Risch.Analytic.KernelA6dT

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
open Risch.Build Risch.Trig Risch.Route Risch.M2I Risch.Interval Risch.Analytic.Alg Risch.Analytic.A5b
open scoped Differential
open Filter Topology

def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- `1/(2 + cos x)`, with `cos x = (e^{ix} + e^{−ix})/2`. -/
def eCos : ExprK QI := .inv (.add (.cst 2) (.mul (.add (.exp (.mul (.cst ι) .x))
  (.exp (.neg (.mul (.cst ι) .x)))) (.inv (.cst 2))))

/-- `toTrig`'s `e_t = 2/(t² + 3)`, as the run spells it. -/
def etCos : Expr := .add (.rat 0) (.mul (.add (.mul (.rat 0) .x) (.rat 2))
  (.inv (.add (.mul (.add (.mul (.add (.mul (.rat 0) .x) (.rat 1)) .x) (.rat 0)) .x) (.rat 3))))

/-- The run of `routeTrig3` on `1/(2 + cos x)`: `q = 1`, `e_t = etCos`, a `direct` `integral`
answer on `ℚ(x)` with `v = 0`, no logs and one root sum `R = z² + 1/3`, `S = x + 3z`. -/
def ctlT : Bool :=
  match toTrig eCos with
  | none => false
  | some p => decide (p.q = 1) && decide (p.et = etCos) &&
    match routeExpr3 pr0 pr20 p.et with
    | Routed3.base (Routed2.base (Routed.direct (ExprResult.ran _ o _ (RischResult.integral c _)))) =>
      decide (o.n = 0) && decide (c.v = 0) && c.logs.isEmpty &&
      match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1/3) &&
          decide (rs.R.coeff 1 = 0) && decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&
          decide (rs.S.coeff 0 = Lvl.x o.n) && decide (rs.S.coeff 1 = 3)
      | _ => false
    | _ => false

theorem ctlT_ok : ctlT = true := by decide +kernel

/-! ## The integrand's values and `KHypsK` at every real point -/

theorem σC_two : σC (2 : QI) = 2 := map_ofNat σC 2

theorem cval_cos (z : ℂ) : cvalL Lprin eCos z = (2 + Complex.cos z)⁻¹ := by
  simp only [eCos, cvalL, σC_two, σC_ι, Complex.cos]
  congr 1
  rw [show -(Complex.I * z) = -z * Complex.I by ring, mul_comm Complex.I z]
  ring

theorem cval_cos_real (t : ℝ) : cvalL Lprin eCos t = ((2 + Real.cos t)⁻¹ : ℝ) := by
  rw [cval_cos]; push_cast; rfl

theorem two_add_cos_pos (t : ℝ) : 0 < 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]

theorem iqx_mem (q : ℝ) (x : ℝ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f x)
    (hfe : ∀ z, f z = Complex.I * (q * z)) (hq : ∃ β : ℚ, (β : ℝ) = q) :
    mk (x : ℂ) f hf.meromorphicAt ∈ (cSDom x).A := by
  obtain ⟨β, hβ⟩ := hq
  refine ⟨f, hf, fun t => q * t, ⟨(analyticOnNhd_const.mul analyticOnNhd_id), 0, by simp⟩,
    Eventually.of_forall fun t => ?_, rfl⟩
  rw [hfe]; simp

def eArg : ExprK QI := .mul (.cst ι) .x

def eDen : ExprK QI := .add (.cst 2) (.mul (.add (.exp eArg) (.exp (.neg eArg))) (.inv (.cst 2)))

def chkSub : Bool := eCos.subterms.all fun s => match s with
  | .log _ => false
  | .exp a => decide (a = eArg) || decide (a = .neg eArg)
  | _ => true

def chkCond : Bool := eCos.conditions.all fun c => match c with
  | .nonzero a => decide (a = eDen) || decide (a = .cst 2)
  | _ => true

theorem chkSub_ok : chkSub = true := by decide +kernel
theorem chkCond_ok : chkCond = true := by decide +kernel

theorem no_log (a : ExprK QI) (ha : ExprK.log a ∈ eCos.subterms) : False := by
  have := List.all_eq_true.1 chkSub_ok _ ha
  simp at this

theorem exp_args (a : ExprK QI) (ha : ExprK.exp a ∈ eCos.subterms) : a = eArg ∨ a = .neg eArg := by
  have := List.all_eq_true.1 chkSub_ok _ ha
  simpa using this

theorem nz_args (a : ExprK QI) (ha : ExprK.Cond.nonzero a ∈ eCos.conditions) :
    a = eDen ∨ a = .cst 2 := by
  have := List.all_eq_true.1 chkCond_ok _ ha
  simpa using this

theorem eCos_hyps (x : ℝ) : KHypsK eCos x Lprin (cSDom x) where
  hL a ha := (no_log a ha).elim
  hnz a ha := by
    rcases nz_args a ha with rfl | rfl
    · have h2 : cvalL Lprin eDen x = ((2 + Real.cos x : ℝ) : ℂ) := by
        have := cval_cos x
        simp only [eCos, eDen, eArg, cvalL] at this ⊢
        have h := congrArg (·⁻¹) this
        simp only [inv_inv] at h
        rw [h]; push_cast; rfl
      rw [h2]; exact_mod_cast (two_add_cos_pos x).ne'
    · simp [cvalL, σC_two]
  hexp a ha h := by
    rcases exp_args a ha with rfl | rfl
    · exact iqx_mem 1 x _ h (fun z => by simp [eArg, cvalL, σC_ι]) ⟨1, by simp⟩
    · exact iqx_mem (-1) x _ h (fun z => by simp [eArg, cvalL, σC_ι]) ⟨-1, by simp⟩
  hlogA a ha := (no_log a ha).elim

/-! ## The run's data -/

theorem toPoly_eval {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K)
    {L : Type} [Field L] (ψ : K →+* L) (y : L) :
    ((CompPoly.CPolynomial.toPoly p).map ψ).eval y =
      ∑ i ∈ Finset.range ((CompPoly.CPolynomial.toPoly p).natDegree + 1),
        ψ (p.coeff i) * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := (CompPoly.CPolynomial.toPoly p).natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, CompPoly.CPolynomial.coeff_toPoly]

theorem rootsC_quad {n : ℕ} (rs : RootSumX n) (c₀ : ℚ) (hd : rs.R.natDegree = 2)
    (h0 : rs.R.coeff 0 = c₀) (h1 : rs.R.coeff 1 = 0) (h2 : rs.R.coeff 2 = 1) (a b : ℂ)
    (hab : a ≠ b) (ha : a ^ 2 + c₀ = 0) (hb : b ^ 2 + c₀ = 0) : rootsC rs = {a, b} := by
  classical
  set P := (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) with hP
  have hdeg : (CompPoly.CPolynomial.toPoly rs.R).natDegree = 2 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  have hne : P ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 fun h => ?_
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  have hev : ∀ z : ℂ, P.eval z = z ^ 2 + c₀ := fun z => by
    rw [hP, toPoly_eval rs.R (algebraMap ℚ ℂ), hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2]
    rw [eq_ratCast (algebraMap ℚ ℂ) c₀]; push_cast; ring
  have hmem : ∀ z : ℂ, z ^ 2 + (c₀ : ℂ) = 0 → z ∈ rootsC rs := fun z hz => by
    simp only [rootsC, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots' ).2 ⟨hne, by rw [Polynomial.IsRoot, hev, hz]⟩
  have hsub : ({a, b} : Finset ℂ) ⊆ rootsC rs := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hmem _ ha, hmem _ hb]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair hab]
  calc (rootsC rs).card ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ ≤ (CompPoly.CPolynomial.toPoly rs.R).natDegree := Polynomial.natDegree_map_le
    _ = 2 := hdeg

theorem rootArg_lin1 {n : ℕ} (rs : RootSumX n) (hd : rs.S.natDegree = 1) {z₀ : ℂ}
    (φ : Lvl n →+* M z₀) (α : ℂ) :
    rootArg z₀ φ rs α = φ (rs.S.coeff 0) + φ (rs.S.coeff 1) * algebraMap ℂ (M z₀) α := by
  have hdeg : (CompPoly.CPolynomial.toPoly rs.S).natDegree = 1 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  rw [rootArg, toPoly_eval rs.S φ, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- The roots `±i/√3` of `z² + 1/3`. -/
noncomputable def αp : ℂ := Complex.I / (Real.sqrt 3 : ℂ)

theorem sqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'

theorem sqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem αp_sq : αp ^ 2 + ((1/3 : ℚ) : ℂ) = 0 := by
  rw [αp, div_pow, Complex.I_sq, sqrt3_sq]; push_cast; ring

theorem αp_ne : αp ≠ -αp := by
  intro h
  have : αp = 0 := by linear_combination h / 2
  rw [αp, div_eq_zero_iff] at this
  exact this.elim Complex.I_ne_zero sqrt3_ne

theorem three_αp : 3 * αp = Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [αp]; field_simp; rw [sqrt3_sq]

theorem αp_im : αp.im = 1 / Real.sqrt 3 := by
  rw [αp, show (Real.sqrt 3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) from rfl, Complex.div_ofReal_im]
  simp

theorem αp_re : αp.re = 0 := by
  rw [αp, show (Real.sqrt 3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) from rfl, Complex.div_ofReal_re]
  simp

/-- The chart points `cos(x/2) = 0`. -/
def Zc : Set ℝ := {x | Real.cos (x / 2) = 0}

theorem Zc_discrete : ∀ x ∈ (Set.univ : Set ℝ), ∀ᶠ t in 𝓝[≠] x, t ∉ Zc := by
  intro x _
  have hA : AnalyticAt ℝ (fun t : ℝ => Real.cos (t / 2)) x :=
    Real.analyticAt_cos.comp (analyticAt_id.div_const)
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hd : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (x / 2) * (1 / 2)) x :=
      ((Real.hasDerivAt_cos (x / 2)).comp x ((hasDerivAt_id x).div_const (2 : ℝ)) :)
    have h0 : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h
    have hs : Real.sin (x / 2) = 0 := by have := hd.unique h0; linarith
    have hc : Real.cos (x / 2) = 0 := h.self_of_nhds
    have := Real.sin_sq_add_cos_sq (x / 2)
    rw [hs, hc] at this; norm_num at this
  · exact h

theorem tau_one {t : ℝ} (ht : t ∉ Zc) : Real.cos (((1 : ℚ) : ℝ) * t / 2) ≠ 0 := by
  simpa [Zc, mul_comm] using ht

/-- The run's data with the trig family on `ℝ`. -/
theorem trig_data : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert) (o : RepOut)
    (h : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (_ : routeExpr3 pr0 pr20 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (_ : o.n = 0) (rs : RootSumX o.n),
    p.q = 1 ∧ p.et = etCos ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧ rootsC rs = {αp, -αp} ∧
    rs.S.natDegree = 1 ∧ rs.S.coeff 0 = Lvl.x o.n ∧ rs.S.coeff 1 = 3 := by
  have hok := ctlT_ok
  unfold ctlT at hok
  split at hok
  · simp at hok
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hq, het⟩, hok⟩ := hok
    split at hok
    · rename_i rc o h c hc hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨ho, hv⟩, hl⟩, hok⟩ := hok
      split at hok
      · rename_i rs hrs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨hd, h0⟩, h1⟩, h2⟩, hSd⟩, hS0⟩, hS1⟩ := hok
        have hR := rootsC_quad rs (1/3) hd h0 h1 h2 αp (-αp) αp_ne αp_sq (by rw [neg_sq]; exact αp_sq)
        exact ⟨p, hp, rc, o, h, c, hc, hr, ho, rs, hq, het, hv, List.isEmpty_iff.1 hl, hrs, hR,
          hSd, hS0, hS1⟩
      · simp at hok
    · simp at hok


/-! ## The real form: the closed form `(2/√3)·arctan(tan(t/2)/√3)` -/

/-- The root-sum representatives `tan(t/2) + 3α` and their principal arguments. -/
noncomputable def Sf {n : ℕ} (_ : RootSumX n) (α : ℂ) (s : ℝ) : ℂ := (Real.tan (s / 2) : ℂ) + 3 * α

noncomputable def θf {n : ℕ} (rs : RootSumX n) (α : ℂ) (s : ℝ) : ℝ := Complex.arg (Sf rs α s)

/-- The closed form. -/
noncomputable def Gc (t : ℝ) : ℝ := 2 / Real.sqrt 3 * Real.arctan (Real.tan (t / 2) / Real.sqrt 3)

theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem arg_add_I (t : ℝ) : Complex.arg ((t : ℂ) + Complex.I) = Real.pi / 2 - Real.arctan t := by
  have hn : ‖(t : ℂ) + Complex.I‖ = √(1 + t ^ 2) := by
    have := Complex.norm_add_mul_I t 1
    simp only [Complex.ofReal_one, one_mul, one_pow] at this
    rw [this, add_comm]
  rw [Complex.arg_of_im_pos (by simp), Real.arccos_eq_pi_div_two_sub_arcsin, Real.arctan_eq_arcsin]
  simp [hn]

theorem arg_add_s3 (T : ℝ) :
    Complex.arg ((T : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) = Real.pi / 2 - Real.arctan (T / Real.sqrt 3) := by
  have h : (T : ℂ) + Complex.I * (Real.sqrt 3 : ℂ) =
      ((Real.sqrt 3 : ℝ) : ℂ) * (((T / Real.sqrt 3 : ℝ) : ℂ) + Complex.I) := by
    push_cast; field_simp
  rw [h, Complex.arg_real_mul _ sqrt3_pos, arg_add_I]

theorem arg_sub_s3 (T : ℝ) :
    Complex.arg ((T : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) =
      -Complex.arg ((T : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) := by
  have hc : (starRingEnd ℂ) ((T : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) =
      (T : ℂ) - Complex.I * (Real.sqrt 3 : ℂ) := by
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  have hpi : Complex.arg ((T : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) ≠ Real.pi := by
    rw [arg_add_s3]
    have := Real.neg_pi_div_two_lt_arctan (T / Real.sqrt 3)
    intro h; linarith [Real.pi_pos]
  rw [← hc, Complex.arg_conj]
  simp only [hpi, ↓reduceIte]

theorem Sf_p {n : ℕ} (rs : RootSumX n) (s : ℝ) :
    Sf rs αp s = (Real.tan (s / 2) : ℂ) + Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [Sf, three_αp]

theorem Sf_m {n : ℕ} (rs : RootSumX n) (s : ℝ) :
    Sf rs (-αp) s = (Real.tan (s / 2) : ℂ) - Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [Sf, mul_neg, three_αp, sub_eq_add_neg]

/-- The real form with the principal arguments is `Gc − π/√3` (both slots' `−Im α·θ` combine). -/
theorem trig_form {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (rs : RootSumX n)
    (hl : c.logs = []) (hr : c.roots = [rs]) (hR : rootsC rs = {αp, -αp}) (t : ℝ) :
    realForm c (fun _ => 0) (fun _ _ => 0) Sf θf t = Gc t - Real.pi / Real.sqrt 3 := by
  simp only [realForm, hl, hr, hR, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    add_zero, Complex.zero_re, zero_add]
  rw [Finset.sum_pair αp_ne]
  simp only [θf, Complex.neg_re, Complex.neg_im, αp_re, αp_im, neg_zero, zero_mul, zero_sub]
  rw [Sf_p, Sf_m, arg_sub_s3, arg_add_s3, Gc]
  field_simp
  ring

/-! ## The pullback identity, read off: `Gc′ = 1/(2 + cos)` off the chart points -/

theorem etCos_val (T : ℝ) : realValAt T etCos = 2 / (T ^ 2 + 3) := by
  simp only [etCos, realValAt]; push_cast; ring

theorem etCos_cond (T : ℝ) : ∀ cd ∈ etCos.conditions, cd.RealHoldsAt T := by
  intro cd hcd
  simp [etCos, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  push_cast
  nlinarith [sq_nonneg T]

/-- `Gc` has derivative `e_t(tan(t/2))·(1/2)(1 + tan²(t/2))` off the chart points. -/
theorem Gc_deriv {t : ℝ} (ht : t ∉ Zc) :
    HasDerivAt Gc (2 / (Real.tan (t / 2) ^ 2 + 3) * (1 / 2 * (1 + Real.tan (t / 2) ^ 2))) t := by
  have hc : Real.cos (t / 2) ≠ 0 := ht
  have h1 : HasDerivAt (fun s : ℝ => Real.tan (s / 2)) (1 / Real.cos (t / 2) ^ 2 * (1 / 2)) t :=
    ((Real.hasDerivAt_tan hc).comp t ((hasDerivAt_id t).div_const (2 : ℝ)) :)
  have h2 := ((h1.div_const (Real.sqrt 3)).arctan).const_mul (2 / Real.sqrt 3)
  refine h2.congr_deriv ?_
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs0 := sqrt3_pos.ne'
  rw [Real.tan_eq_sin_div_cos]
  have hsc := Real.sin_sq_add_cos_sq (t / 2)
  field_simp
  rw [hs]
  nlinarith [hsc]

/-! ## The data at every point, and the path theorem -/

theorem tauq_one (s : ℝ) (hs : Real.cos (s / 2) ≠ 0) : tauq 1 s = (Real.tan (s / 2) : ℂ) := by
  have := (tauq_real 1 (x := s) (by simpa using hs)).2.1
  simpa using this

theorem nhds_notZc {t : ℝ} (ht : t ∉ Zc) : ∀ᶠ s in 𝓝 t, Real.cos (s / 2) ≠ 0 :=
  ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt (x := t)).eventually_ne ht

theorem Sf_ne {n : ℕ} (rs : RootSumX n) {α : ℂ} (hα : α = αp ∨ α = -αp) (s : ℝ) : Sf rs α s ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  rcases hα with rfl | rfl
  · rw [Sf_p] at this; generalize Real.tan (s / 2) = T at this; simp at this
  · rw [Sf_m] at this; generalize Real.tan (s / 2) = T at this; simp at this

theorem Sf_slit {n : ℕ} (rs : RootSumX n) {α : ℂ} (hα : α = αp ∨ α = -αp) (s : ℝ) :
    Sf rs α s ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inr ?_)
  rcases hα with rfl | rfl
  · rw [Sf_p]; generalize Real.tan (s / 2) = T; simp
  · rw [Sf_m]; generalize Real.tan (s / 2) = T; simp

theorem contArg_θf {n : ℕ} (rs : RootSumX n) {α : ℂ} (hα : α = αp ∨ α = -αp) :
    ContArg (Set.univ \ Zc) (Sf rs α) (θf rs α) := by
  refine ⟨fun s hs => ?_, fun s _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hc : Real.cos (s / 2) ≠ 0 := hs.2
  have htan : ContinuousAt (fun s : ℝ => Real.tan (s / 2)) s :=
    ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.2 hc)
      (continuous_id.div_const 2).continuousAt
  have hS : ContinuousAt (Sf rs α) s :=
    (Complex.continuous_ofReal.continuousAt.comp htan).add continuousAt_const
  exact (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Sf_slit rs hα s)) hS
    ).continuousWithinAt

theorem mem_pm {α : ℂ} (hα : α ∈ ({αp, -αp} : Finset ℂ)) : α = αp ∨ α = -αp := by
  simpa using hα

/-- **Path test (A6d-1a; the lead's `1/(2 + cos x)`).** On `routeTrig3`'s run on `1/(2 + cos x)`
(`q = 1`, `e_t = 2/(t² + 3)`, the run's own certificate `Σ_{α² = −1/3} α·log(x + 3α)` on `ℚ(x)`):
A6d-F's family exists on `J = ℝ` (chart points included); the real form with principal arguments
is `(2/√3)·arctan(tan(t/2)/√3) − π/√3`; the pullback identity gives `Gc′ = 1/(2 + cos)` off the chart
points; A6d-R∀ gives one antiderivative `F` of `1/(2 + cos)` on all of `ℝ` with `F − G_ℝ` locally
constant off the chart points and its changes in `jumpLattice c`; and A6d-R∃ gives continuous
arguments `θ'` with `F = G_ℝ(θ')` off the chart points. -/
theorem path_trig : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert) (o : RepOut)
    (h : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (_ : routeExpr3 pr0 pr20 p.et = .base (.base (.direct (.ran rc o h (.integral c hc))))),
    (∀ t, realForm c (fun _ => 0) (fun _ _ => 0) Sf θf t = Gc t - Real.pi / Real.sqrt 3) ∧
    (∀ t ∉ Zc, (2 + Real.cos t)⁻¹ =
      realValAt (Real.tan (t / 2)) p.et * (1 / 2 * (1 + Real.tan (t / 2) ^ 2))) ∧
    (∀ t ∉ Zc, HasDerivAt Gc (2 + Real.cos t)⁻¹ t) ∧
    (∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (2 + Real.cos t)⁻¹ t) ∧
      (∀ t ∉ Zc, ∀ᶠ y in 𝓝 t, F y - realForm c (fun _ => 0) (fun _ _ => 0) Sf θf y =
        F t - realForm c (fun _ => 0) (fun _ _ => 0) Sf θf t) ∧
      ∀ t₁ ∉ Zc, ∀ t₂ ∉ Zc,
        (F t₂ - realForm c (fun _ => 0) (fun _ _ => 0) Sf θf t₂) -
          (F t₁ - realForm c (fun _ => 0) (fun _ _ => 0) Sf θf t₁) ∈ jumpLattice c) ∧
    (∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (Set.univ \ Zc) (Sf rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (2 + Real.cos t)⁻¹ t) ∧
        ∀ t ∉ Zc, F t = realForm c (fun _ => 0) (fun _ _ => 0) Sf θ' t) := by
  obtain ⟨p, hp, rc, o, h, c, hc, hr, ho, rs, hq, het, hv, hl, hrs, hR, hSd, hS0, hS1⟩ := trig_data
  obtain ⟨hF, φ, hx, hid⟩ := trig_family_exists pr0 pr20 eCos p hp rc o h c hc hr Set.univ Lprin
    cSDom fun s _ => eCos_hyps s
  have hre : ∀ t : ℝ, (cvalL Lprin eCos t).re = (2 + Real.cos t)⁻¹ := fun t => by
    rw [cval_cos_real]; exact Complex.ofReal_re _
  -- the pullback identity at the non-chart points
  have hpb : ∀ t ∉ Zc, (2 + Real.cos t)⁻¹ =
      realValAt (Real.tan (t / 2)) p.et * (1 / 2 * (1 + Real.tan (t / 2) ^ 2)) := by
    intro t ht
    have := trig_pullback pr0 pr20 eCos p hp rc o h c hc hr ho Lprin (cSDom t) (eCos_hyps t)
      (by rw [hq]; exact tau_one ht) (by rw [het, hq]; exact etCos_cond _)
    rw [cval_cos_real, hq] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.ofReal_re] at h2
    rw [h2]; push_cast; ring_nf
  -- the representatives
  have hV : RealRep (Set.univ \ Zc) (fun s hs => φ s hs.1 c.v) (fun _ => 0) := fun t ht =>
    ⟨fun _ => 0, analyticAt_const, by show φ t ht.1 c.v = _; rw [hv, map_zero]; rfl,
      Eventually.of_forall fun _ => rfl⟩
  have hU : ∀ cu ∈ c.logs, RealRep (Set.univ \ Zc) (fun s hs => φ s hs.1 cu.2)
      ((fun _ _ => 0 : Lvl o.n → ℝ → ℂ) cu.2) := by simp [hl]
  have hS : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs', RealRep (Set.univ \ Zc)
      (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs' α) (Sf rs' α) := by
    intro rs' hrs' α _ t ht
    simp only [hrs, List.mem_singleton] at hrs'
    subst rs'
    have hτ := (tauq_real 1 (x := t) (tau_one ht.2)).1
    refine ⟨fun z => tauq 1 z + 3 * α, hτ.add analyticAt_const, ?_, ?_⟩
    · show rootArg (t : ℂ) (φ t ht.1) rs α = _
      rw [rootArg_lin1 _ hSd, hS0, hS1, hx t ht.1, hq, map_ofNat]
      show mk _ (tauq 1) _ + mk _ (fun _ => 3) (MeromorphicAt.const 3 _) *
        mk _ (fun _ => α) (MeromorphicAt.const α _) = _
      rw [mk_mul, mk_add]; rfl
    · filter_upwards [nhds_notZc ht.2] with s hs
      rw [Sf, tauq_one s hs]
  have hS0' : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs', ∀ s ∈ Set.univ \ Zc, Sf rs' α s ≠ 0 := by
    intro rs' hrs' α hα s _
    simp only [hrs, List.mem_singleton] at hrs'
    subst rs'
    rw [hR] at hα
    exact Sf_ne rs (mem_pm hα) s
  have hθ : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs', α.im ≠ 0 →
      ContArg (Set.univ \ Zc) (Sf rs' α) (θf rs' α) := by
    intro rs' hrs' α hα _
    simp only [hrs, List.mem_singleton] at hrs'
    subst rs'
    rw [hR] at hα
    exact contArg_θf rs (mem_pm hα)
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ Set.univ \ Zc, (fun _ _ => 0 : Lvl o.n → ℝ → ℂ) cu.2 s ≠ 0 := by
    simp [hl]
  refine ⟨p, hp, rc, o, h, c, hc, hr, trig_form c rs hl hrs hR, hpb, fun t ht => ?_, ?_, ?_⟩
  · rw [hpb t ht, het, etCos_val]
    convert Gc_deriv ht using 1
  · obtain ⟨F, hF', hloc, hlat⟩ := trig_cross pr0 pr20 eCos p hp rc o h c hc hr ho Set.univ
      isOpen_univ isPreconnected_univ Lprin hF φ hx hid Zc Zc_discrete (fun _ => 0) (fun _ _ => 0)
      Sf θf hV hU hS hU0 hS0' hθ
    refine ⟨F, fun t => (hre t) ▸ hF' t trivial, fun t ht => hloc t ⟨trivial, ht⟩,
      fun t₁ h₁ t₂ h₂ => hlat t₁ ⟨trivial, h₁⟩ t₂ ⟨trivial, h₂⟩⟩
  · obtain ⟨θ', hθ', F, hF', hFR⟩ := trig_cross_exists pr0 pr20 eCos p hp rc o h c hc hr ho
      Set.univ isOpen_univ isPreconnected_univ Lprin hF φ hx hid Zc Zc_discrete (fun _ => 0)
      (fun _ _ => 0) Sf θf hV hU hS hU0 hS0' hθ
    exact ⟨θ', hθ', F, fun t => (hre t) ▸ hF' t trivial, fun t ht => hFR t ⟨trivial, ht⟩⟩


/-! ## The crossing at `π` jumps by `2π/√3`, a lattice element (non-vacuity of the lattice clause) -/

theorem const_on {F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (2 + Real.cos t)⁻¹ t) {a b : ℝ}
    (hab : ∀ t ∈ Set.Ioo a b, t ∉ Zc) {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    F x - Gc x = F y - Gc y := by
  have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => F s - Gc s) 0 t := fun t ht => by
    have h1 := (hF t).sub (Gc_deriv (hab t ht))
    have hpb : (2 + Real.cos t)⁻¹ =
        2 / (Real.tan (t / 2) ^ 2 + 3) * (1 / 2 * (1 + Real.tan (t / 2) ^ 2)) := by
      have hc : Real.cos (t / 2) ≠ 0 := hab t ht
      have hcos : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (t / 2)
        rwa [show 2 * (t / 2) = t by ring] at this
      rw [Real.tan_eq_sin_div_cos, hcos]
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have h2 : 0 < 2 + (2 * Real.cos (t / 2) ^ 2 - 1) := by nlinarith [sq_nonneg (Real.cos (t / 2))]
      field_simp
      nlinarith [hsc]
    rw [← hpb, sub_self] at h1
    exact h1
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

theorem cos_half_pos {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) : t ∉ Zc := by
  have : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact this.ne'

theorem cos_half_neg {t : ℝ} (ht : t ∈ Set.Ioo Real.pi (3 * Real.pi)) : t ∉ Zc := by
  have : Real.cos (t / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])
  exact this.ne

theorem Gc_left : Tendsto Gc (𝓝[<] Real.pi) (𝓝 (Real.pi / Real.sqrt 3)) := by
  have h1 : Tendsto (fun t : ℝ => t / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_id.div_const 2).tendsto' Real.pi (Real.pi / 2) rfl).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact show t / 2 < Real.pi / 2 by linarith [show t < Real.pi from ht]
  have h2 := ((Real.tendsto_tan_pi_div_two.comp h1).atTop_div_const sqrt3_pos)
  have h3 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2).const_mul
    (2 / Real.sqrt 3)
  rw [show 2 / Real.sqrt 3 * (Real.pi / 2) = Real.pi / Real.sqrt 3 by ring] at h3
  exact h3

theorem Gc_right : Tendsto Gc (𝓝[>] Real.pi) (𝓝 (-(Real.pi / Real.sqrt 3))) := by
  have h1 : Tendsto (fun t : ℝ => t / 2 - Real.pi) (𝓝[>] Real.pi) (𝓝[>] (-(Real.pi / 2))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (((continuous_id.div_const 2).sub continuous_const).tendsto' Real.pi (-(Real.pi / 2))
        (by simp; ring)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact show -(Real.pi / 2) < t / 2 - Real.pi by linarith [show Real.pi < t from ht]
  have h2 := ((Real.tendsto_tan_neg_pi_div_two.comp h1).atBot_div_const sqrt3_pos)
  have h3 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2).const_mul
    (2 / Real.sqrt 3)
  have he : Gc = fun t => 2 / Real.sqrt 3 *
      Real.arctan (Real.tan (t / 2 - Real.pi) / Real.sqrt 3) := by
    funext t; rw [Gc, Real.tan_periodic.sub_eq (t / 2)]
  rw [he]
  rw [show 2 / Real.sqrt 3 * -(Real.pi / 2) = -(Real.pi / Real.sqrt 3) by ring] at h3
  exact h3

/-- **The jump.** For any antiderivative `F` of `1/(2 + cos)` on `ℝ`, `F − Gc` changes by `2π/√3`
across the chart point `π`: the closed form (and so `G_ℝ` with principal arguments) is not the
restriction of one antiderivative, and the jump is nonzero. -/
theorem jump_trig {F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (2 + Real.cos t)⁻¹ t) :
    (F (3 * Real.pi / 2) - Gc (3 * Real.pi / 2)) - (F (Real.pi / 2) - Gc (Real.pi / 2)) =
      2 * Real.pi / Real.sqrt 3 := by
  have hpi := Real.pi_pos
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hm1 : Real.pi / 2 ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hm2 : 3 * Real.pi / 2 ∈ Set.Ioo Real.pi (3 * Real.pi) := ⟨by linarith, by linarith⟩
  -- left of `π`
  have hL : Tendsto (fun t => F t - Gc t) (𝓝[<] Real.pi) (𝓝 (F Real.pi - Real.pi / Real.sqrt 3)) :=
    ((hFc.tendsto _).mono_left nhdsWithin_le_nhds).sub Gc_left
  have hL' : (fun t => F t - Gc t) =ᶠ[𝓝[<] Real.pi]
      fun _ => F (Real.pi / 2) - Gc (Real.pi / 2) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi by linarith)] with t ht
    exact const_on hF (fun s hs => cos_half_pos hs) ⟨by linarith [ht.1], ht.2⟩ hm1
  have e1 := tendsto_nhds_unique (hL.congr' hL') tendsto_const_nhds
  -- right of `π`
  have hR : Tendsto (fun t => F t - Gc t) (𝓝[>] Real.pi)
      (𝓝 (F Real.pi - -(Real.pi / Real.sqrt 3))) :=
    ((hFc.tendsto _).mono_left nhdsWithin_le_nhds).sub Gc_right
  have hR' : (fun t => F t - Gc t) =ᶠ[𝓝[>] Real.pi]
      fun _ => F (3 * Real.pi / 2) - Gc (3 * Real.pi / 2) := by
    filter_upwards [Ioo_mem_nhdsGT (show Real.pi < 3 * Real.pi by linarith)] with t ht
    exact const_on hF (fun s hs => cos_half_neg hs) ht hm2
  have e2 := tendsto_nhds_unique (hR.congr' hR') tendsto_const_nhds
  rw [← e1, ← e2]
  ring

/-- `2π/√3 ∈ jumpLattice c` for the run's certificate (`k = −1` on the slot `i/√3`). -/
theorem jump_mem {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (rs : RootSumX n)
    (hr : c.roots = [rs]) (hR : rootsC rs = {αp, -αp}) :
    2 * Real.pi / Real.sqrt 3 ∈ jumpLattice c := by
  refine ⟨fun _ α => if α = αp then -1 else 0, ?_⟩
  show -(2 * Real.pi) * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
    ((if α = αp then -1 else 0 : ℤ) : ℝ) * α.im).sum = _
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hR, Finset.sum_pair αp_ne]
  simp only [↓reduceIte, Ne.symm αp_ne, Complex.neg_im, αp_im]
  push_cast
  field_simp
  ring

/-- **The lattice clause is met non-vacuously.** On the run's certificate, every antiderivative `F` of
`1/(2 + cos)` has `F − G_ℝ` change by `2π/√3 ≠ 0` between `π/2` and `3π/2`, an element of
`jumpLattice c`, as A6d-R∀'s third clause says. -/
theorem path_trig_jump : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert) (o : RepOut)
    (h : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (_ : routeExpr3 pr0 pr20 p.et = .base (.base (.direct (.ran rc o h (.integral c hc))))),
    2 * Real.pi / Real.sqrt 3 ≠ 0 ∧ 2 * Real.pi / Real.sqrt 3 ∈ jumpLattice c ∧
    ∀ F : ℝ → ℝ, (∀ t, HasDerivAt F (2 + Real.cos t)⁻¹ t) →
      (F (3 * Real.pi / 2) - realForm c (fun _ => 0) (fun _ _ => 0) Sf θf (3 * Real.pi / 2)) -
        (F (Real.pi / 2) - realForm c (fun _ => 0) (fun _ _ => 0) Sf θf (Real.pi / 2)) =
          2 * Real.pi / Real.sqrt 3 := by
  obtain ⟨p, hp, rc, o, h, c, hc, hr, -, rs, -, -, -, hl, hrs, hR, -⟩ := trig_data
  refine ⟨p, hp, rc, o, h, c, hc, hr, by positivity, jump_mem c rs hrs hR, fun F hF => ?_⟩
  rw [trig_form c rs hl hrs hR, trig_form c rs hl hrs hR]
  have := jump_trig hF
  linarith

/-- **A6d-C on the path test (review M-2).** From `KHypsK` at every real point alone
(`trig_cross_of_hyps`): the excluded set of the family is closed and discrete in `ℝ`, and
representatives, continuous arguments and one antiderivative `F` of `1/(2 + cos)` on `ℝ` exist with
`F = G_ℝ` off the excluded set. -/
theorem path_trig_unconditional : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert)
    (o : RepOut) (h : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (_ : routeExpr3 pr0 pr20 p.et = .base (.base (.direct (.ran rc o h (.integral c hc))))),
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ x ∈ (Set.univ : Set ℝ), ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet Set.univ φ c) ∧
      ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
        (θ : RootSumX o.n → ℂ → ℝ → ℝ) (F : ℝ → ℝ),
        (∀ t, HasDerivAt F (2 + Real.cos t)⁻¹ t) ∧
        ∀ t ∉ exclSet Set.univ φ c, F t = realForm c V U S θ t := by
  obtain ⟨p, hp, rc, o, h, c, hc, hr, ho, -⟩ := trig_data
  obtain ⟨-, φ, -, -, hZ, V, U, S, θ, -, -, -, -, F, hF', hFR⟩ := trig_cross_of_hyps pr0 pr20 eCos p
    hp rc o h c hc hr ho Set.univ isOpen_univ isPreconnected_univ Lprin cSDom fun s _ => eCos_hyps s
  refine ⟨p, hp, rc, o, h, c, hc, hr, φ, hZ, V, U, S, θ, F, fun t => ?_,
    fun t ht => hFR t ⟨trivial, ht⟩⟩
  have := hF' t trivial
  rwa [cval_cos_real, Complex.ofReal_re] at this

/-! ## Refutations of the mutated statements on the path test's data (review M-1)

Each theorem states the negation of a mutant's claim at a point of the path test where every hypothesis of
the unmutated statement holds. -/

theorem run_p {p : TrigProblem} (hp : toTrig eCos = some p) : p.q = 1 ∧ p.et = etCos := by
  obtain ⟨p0, hp0, -, -, -, -, -, -, -, -, hq, het, -⟩ := trig_data
  rw [hp0] at hp
  cases hp
  exact ⟨hq, het⟩

/-- **P2** (`trig_pullback` without the factor `q/2`) is false: at `x = 0`, `1/3 ≠ e_t(0)·1 = 2/3`. -/
theorem P2_false {p : TrigProblem} (hp : toTrig eCos = some p) :
    Real.cos (p.q * 0 / 2) ≠ 0 ∧ (∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * 0 / 2))) ∧
    cvalL Lprin eCos ((0 : ℝ) : ℂ) ≠
      ((realValAt (Real.tan (p.q * 0 / 2)) p.et * (1 + Real.tan (p.q * 0 / 2) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨hq, het⟩ := run_p hp
  rw [hq, het]
  refine ⟨by simp, etCos_cond _, ?_⟩
  rw [cval_cos_real, etCos_val]
  simp only [mul_zero, zero_div, Real.tan_zero, Real.cos_zero]
  norm_num

/-- **P3** (`e_t` read at `tan(qx)`) is false: at `x = π/2`, `1/2 ≠ e_t(tan(π/2))·(1/2)(1 + 1) = 2/3`
(Lean's `tan(π/2) = 0`). -/
theorem P3_false {p : TrigProblem} (hp : toTrig eCos = some p) :
    Real.cos (p.q * (Real.pi / 2) / 2) ≠ 0 ∧
    (∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * (Real.pi / 2) / 2))) ∧
    cvalL Lprin eCos ((Real.pi / 2 : ℝ) : ℂ) ≠
      ((realValAt (Real.tan (p.q * (Real.pi / 2))) p.et *
        (p.q / 2 * (1 + Real.tan (p.q * (Real.pi / 2) / 2) ^ 2)) : ℝ) : ℂ) := by
  obtain ⟨hq, het⟩ := run_p hp
  rw [hq, het]
  have h4 : ((1 : ℚ) : ℝ) * (Real.pi / 2) / 2 = Real.pi / 4 := by push_cast; ring
  refine ⟨?_, etCos_cond _, ?_⟩
  · rw [h4]; exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  · rw [cval_cos_real, etCos_val, h4, Real.tan_pi_div_four]
    simp only [Rat.cast_one, one_mul, Real.tan_pi_div_two, Real.cos_pi_div_two]
    norm_num

/-- **D1** (`τ_q′ = q·(1 + tan²)`) is false: at `0`, `τ_1′(0) = 1/2`, not `1`. -/
theorem D1_false : Real.cos (((1 : ℚ) : ℝ) * 0 / 2) ≠ 0 ∧
    ¬ HasDerivAt (tauq 1) (((((1 : ℚ) : ℝ) * (1 + Real.tan (((1 : ℚ) : ℝ) * 0 / 2) ^ 2)) : ℝ) : ℂ)
      ((0 : ℝ) : ℂ) := by
  have hc : Real.cos (((1 : ℚ) : ℝ) * 0 / 2) ≠ 0 := by simp
  refine ⟨hc, fun hd => ?_⟩
  have h2 := (tauq_real 1 hc).2.2
  have := h2.unique hd
  simp only [mul_zero, zero_div, Real.tan_zero] at this
  norm_num at this

/-- **R1** (`F − G_ℝ` locally constant on all of `J`) is false: on the run's certificate, for every
antiderivative `F` of `1/(2 + cos)`, `F − G_ℝ` is not locally constant at the chart point `π`. -/
theorem R1_false {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (rs : RootSumX n)
    (hl : c.logs = []) (hr : c.roots = [rs]) (hR : rootsC rs = {αp, -αp}) {F : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (2 + Real.cos t)⁻¹ t) :
    ¬ ∀ᶠ y in 𝓝 Real.pi, F y - realForm c (fun _ => 0) (fun _ _ => 0) Sf θf y =
      F Real.pi - realForm c (fun _ => 0) (fun _ _ => 0) Sf θf Real.pi := by
  intro hev
  simp only [trig_form c rs hl hr hR] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hpi := Real.pi_pos
  set δ := min (ε / 2) (Real.pi / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδπ : δ ≤ Real.pi / 2 := min_le_right _ _
  have ha := hball (y := Real.pi - δ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hb := hball (y := Real.pi + δ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hm1 : Real.pi / 2 ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hm2 : 3 * Real.pi / 2 ∈ Set.Ioo Real.pi (3 * Real.pi) := ⟨by linarith, by linarith⟩
  have e1 := const_on hF (fun s hs => cos_half_pos hs)
    (show Real.pi - δ ∈ Set.Ioo (-Real.pi) Real.pi from ⟨by linarith, by linarith⟩) hm1
  have e2 := const_on hF (fun s hs => cos_half_neg hs)
    (show Real.pi + δ ∈ Set.Ioo Real.pi (3 * Real.pi) from ⟨by linarith, by linarith⟩) hm2
  have hj := jump_trig hF
  have h3 : (0 : ℝ) < 2 * Real.pi / Real.sqrt 3 := by have := sqrt3_pos; positivity
  linarith

/-- **Control (A6d-P's `cos(qx/2) ≠ 0` is needed).** At the chart point `π`, Lean's `tan(π/2) = 0`
(junk value), and the pullback formula would read `1/(2 + cos π) = 1` as `e_t(0)·(1/2) = 1/3`:
false. So the hypothesis is not removable. -/
theorem pullback_fails_at_chart :
    (2 + Real.cos Real.pi)⁻¹ ≠ realValAt (Real.tan (Real.pi / 2)) etCos *
      (1 / 2 * (1 + Real.tan (Real.pi / 2) ^ 2)) := by
  rw [etCos_val, Real.tan_pi_div_two, Real.cos_pi]
  norm_num

/-- **Degenerate `q = 0`.** `τ_0 ≡ 0`: its germ has derivative `0`, so A5b's scale `w = (τ′)⁻¹` would
vanish; `trig_pullback` derives `q ≠ 0` from `w ≠ 0`. -/
theorem tauq_zero : tauq 0 = fun _ => 0 := by
  funext z; simp [tauq]

/-- …and the chart point is in `J = ℝ` with every hypothesis of A6d-F met there. -/
theorem chart_point_covered : Real.pi ∈ Zc ∧ KHypsK eCos Real.pi Lprin (cSDom Real.pi) :=
  ⟨by show Real.cos (Real.pi / 2) = 0; exact Real.cos_pi_div_two, eCos_hyps Real.pi⟩


/-! ## ADR 0069 stage A6d-1b: the floor-and-period formula on this run

A6d-1b-T (`trig_floor`) and A6d-1b-P (`trig_period_rioboo`) on the run's own certificate, with `H` the run's real form
with Rioboo's arguments (R1's chain for `S(α) = t + 3α`: one `div` step). The period `Lp − Lm` read off the chains is
`π·Σ Im α·oddSign Pₖ = 2π/√3`, and it is the integral over a period. -/

section A6d1b

open Risch.Analytic.A6r Polynomial

/-- Rioboo's data for `S(α) = t + 3α`: `A = X + 3 Re α`, `B = 3 Im α`, `P = A/B`. -/
noncomputable def Ar (n : ℕ) : RootSumX n → ℂ → ℝ[X] := fun _ α => Polynomial.X + Polynomial.C (3 * α.re)
noncomputable def Br (n : ℕ) : RootSumX n → ℂ → ℝ[X] := fun _ α => Polynomial.C (3 * α.im)
noncomputable def Psr (n : ℕ) : RootSumX n → ℂ → List ℝ[X] :=
  fun _ α => [Polynomial.C (1 / (3 * α.im)) * (Polynomial.X + Polynomial.C (3 * α.re))]
noncomputable def Sr (n : ℕ) : RootSumX n → ℂ → ℝ → ℂ := fun _ α t => (t : ℂ) + 3 * α

theorem chain_r {n : ℕ} (rs : RootSumX n) {α : ℂ} (h : α.im ≠ 0) :
    RiobooChain (Ar n rs α) (Br n rs α) (Psr n rs α) := by
  have h3 : 3 * α.im ≠ 0 := mul_ne_zero three_ne_zero h
  refine RiobooChain.div (Polynomial.C_ne_zero.2 h3) ?_
  simp only [Ar, Br]
  rw [mul_comm _ (Polynomial.C (3 * α.im)), ← mul_assoc, ← Polynomial.C_mul,
    show 3 * α.im * (1 / (3 * α.im)) = 1 by field_simp, Polynomial.C_1, one_mul]

theorem Sr_eq {n : ℕ} (rs : RootSumX n) (α : ℂ) (s : ℝ) :
    Sr n rs α s = (((Ar n rs α).eval s : ℝ) : ℂ) + (((Br n rs α).eval s : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Sr, Ar, Br]

theorem oddSign_lin {a b : ℝ} (ha : a ≠ 0) :
    oddSign (Polynomial.C a * (Polynomial.X + Polynomial.C b)) = SignType.sign a := by
  have hd : (Polynomial.C a * (Polynomial.X + Polynomial.C b)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X_add_C]
  have hl : (Polynomial.C a * (Polynomial.X + Polynomial.C b)).leadingCoeff = a := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_add_C, mul_one]
  simp [oddSign, hd, hl]

/-- The period read off the chains: `π·(Im αp·1 + Im(−αp)·(−1)) = 2π/√3`. -/
theorem period_val {n : ℕ} (rs : RootSumX n) (hR : rootsC rs = {αp, -αp}) :
    Real.pi * ∑ α ∈ rootsC rs, α.im * ((Psr n rs α).map oddSign).sum = 2 * Real.pi / Real.sqrt 3 := by
  have h3 : 0 < Real.sqrt 3 := sqrt3_pos
  rw [hR, Finset.sum_pair αp_ne]
  simp only [Psr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Complex.neg_im, αp_im]
  rw [oddSign_lin (by positivity), oddSign_lin (by
    have : 0 < 3 * (1 / Real.sqrt 3) := by positivity
    intro h; field_simp at h; linarith)]
  rw [sign_pos (by positivity : (0 : ℝ) < 1 / (3 * (1 / Real.sqrt 3))),
    sign_neg (by
      have : 0 < 3 * (1 / Real.sqrt 3) := by positivity
      rw [mul_neg, div_neg]; exact neg_neg_of_pos (by positivity))]
  push_cast
  field_simp
  norm_num

/-- **Path test (A6d-1b-T and A6d-1b-P composed, on the run).** On `routeTrig3`'s certificate for
`1/(2 + cos x)`: the run's real form `G_ℝ` with Rioboo's arguments has limits `Lm`, `Lp` at `±∞` with
`Lp − Lm = π·Σ Im α·Σ oddSign Pₖ = 2π/√3` (A6d-1b-P); `floorForm G_ℝ Lm (Lp − Lm) 1` is an antiderivative of
`1/(2 + cos x)` on all of `ℝ` (A6d-1b-T); and every period integral is `2π/√3`. -/
theorem path_floor_period : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert) (o : RepOut)
    (_ : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)
    (Lm Lp : ℝ),
    Lp - Lm = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        α.im * ((Psr o.n rs α).map oddSign).sum).sum ∧
    Lp - Lm = 2 * Real.pi / Real.sqrt 3 ∧
    (∀ x : ℝ, HasDerivAt (floorForm (realForm c (fun _ => 0) (fun _ _ => 0) (Sr o.n)
      (fun rs α x => -atanSum (Psr o.n rs α) x)) Lm (Lp - Lm) 1) (2 + Real.cos x)⁻¹ x) ∧
    ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi, (2 + Real.cos x)⁻¹ = 2 * Real.pi / Real.sqrt 3 := by
  obtain ⟨p, hp, rc, o, h, c, hc, hr3, ho, rs, hq, het, hv, hl, hroots, hR, hSd, hS0', hS1⟩ := trig_data
  have hr : integrateExpr p.et = .ran rc o h (.integral c hc) := by
    have h2 := routeExpr3_base_eq _ _ _ _ hr3
    have h1 := routeExpr2_base_eq _ _ _ _ h2.symm
    exact (routeExpr_direct _ _ _ h1.symm).symm
  have hcond : ∀ s : ℝ, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt s := by rw [het]; exact etCos_cond
  choose φ hφ using fun s (_ : s ∈ (Set.univ : Set ℝ)) => (integral_germ_real p.et rc o h c hc hr s (hcond s)).2.1
  have hmem : ∀ α ∈ rootsC rs, α = αp ∨ α = -αp := fun α hα => by rw [hR] at hα; simpa using hα
  have him : ∀ α ∈ rootsC rs, α.im ≠ 0 := fun α hα => by
    rcases hmem α hα with rfl | rfl
    · rw [αp_im]; exact (one_div_pos.2 sqrt3_pos).ne'
    · rw [Complex.neg_im, αp_im]; exact neg_ne_zero.2 (one_div_pos.2 sqrt3_pos).ne'
  -- the representatives
  have hV : RealRep (Set.univ \ ∅) (fun s hs => φ s hs.1 c.v) (fun _ => 0) := by
    rw [hv]; intro t ht
    exact ⟨fun _ => 0, analyticAt_const, by show φ t ht.1 0 = _; rw [map_zero]; rfl,
      Eventually.of_forall fun _ => rfl⟩
  have hS : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs',
      RealRep (Set.univ \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs' α) (Sr o.n rs' α) := by
    intro rs' hrs' α _ t ht
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    have hx : φ t ht.1 (Lvl.x o.n) = X (t : ℂ) := (hφ t ht.1).1.2.1
    have hA : AnalyticAt ℂ (fun z => z + 3 * α) (t : ℂ) := by fun_prop
    refine ⟨_, hA, ?_, Eventually.of_forall fun s => by simp [Sr]⟩
    show rootArg (t : ℂ) (φ t ht.1) rs' α = _
    rw [rootArg_lin1 rs' hSd, hS0', hS1, hx, map_ofNat]
    rw [show (3 : M (t : ℂ)) = algebraMap ℂ (M (t : ℂ)) 3 from (map_ofNat _ 3).symm]
    rfl
  have hS0 : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs', ∀ s : ℝ, Sr o.n rs' α s ≠ 0 := by
    intro rs' hrs' α hα s h0
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    have := congrArg Complex.im h0
    simp [Sr] at this
    exact him α hα this
  have hch : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs', α.im ≠ 0 →
      RiobooChain (Ar o.n rs' α) (Br o.n rs' α) (Psr o.n rs' α) ∧
        ∀ s, Sr o.n rs' α s = (((Ar o.n rs' α).eval s : ℝ) : ℂ) + (((Br o.n rs' α).eval s : ℝ) : ℂ) * Complex.I :=
    fun rs' _ α _ hα => ⟨chain_r rs' hα, Sr_eq rs' α⟩
  have hbound : ∃ M, ∀ t, |realValAt t p.et| ≤ M / (1 + t ^ 2) := ⟨2, fun t => by
    rw [het, etCos_val, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)⟩
  -- A6d-1b-P on the run
  obtain ⟨Lm, Lp, hm, hpl, hdiff⟩ := trig_period_rioboo p.et rc o h c hc hr ho hcond hbound φ
    (fun s hs => (hφ s hs).1) (fun s hs => (hφ s hs).2) (fun _ => 0) (fun _ _ => 0) (Sr o.n) hV (by simp [hl]) hS
    (by simp [hl]) hS0 (Ar o.n) (Br o.n) (Psr o.n) hch
  -- `G_ℝ` is an antiderivative of `e_t` on `ℝ` (R-F with `Z = ∅`, and the fundamental theorem)
  set R := realForm c (fun _ => 0) (fun _ _ => 0) (Sr o.n) (fun rs α x => -atanSum (Psr o.n rs α) x) with hRdef
  have hFTC : ∀ b : ℝ, ∫ x in (0 : ℝ)..b, realValAt x p.et = R b - R 0 := fun b =>
    realForm_rioboo_integral p.et rc o h c hc hr Set.univ isOpen_univ isPreconnected_univ (fun s _ => hcond s)
      φ (fun s hs => (hφ s hs).1) (fun s hs => (hφ s hs).2) ∅ (fun _ _ => Eventually.of_forall fun _ h => h)
      (fun _ => 0) (fun _ _ => 0) (Sr o.n) hV (by simp [hl]) hS (by simp [hl])
      (fun rs' hrs' α hα s _ => hS0 rs' hrs' α hα s) (Ar o.n) (Br o.n) (Psr o.n)
      (fun rs' hrs' α hα h' => ⟨(hch rs' hrs' α hα h').1, fun s _ => (hch rs' hrs' α hα h').2 s⟩)
      ⟨trivial, Set.notMem_empty 0⟩ ⟨trivial, Set.notMem_empty b⟩ (Set.inter_empty _)
  have hgc : Continuous fun t => realValAt t p.et :=
    continuousOn_univ.1 (integrand_continuousOn p.et isOpen_univ fun s _ => hcond s)
  have hH : ∀ t, HasDerivAt R (realValAt t p.et) t := fun t => by
    have hR' : R = fun b => R 0 + ∫ x in (0 : ℝ)..b, realValAt x p.et := by
      funext b; rw [hFTC]; ring
    rw [hR']
    exact (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt).const_add _
  -- A6d-1b-T on the run, with `H = G_ℝ`
  have hq1 : (0 : ℚ) < p.q := by rw [hq]; norm_num
  obtain ⟨Lm', Lp', hm', hp', hd, -, hper⟩ := trig_floor pr0 pr20 eCos p hp rc o h c hc hr3 ho hq1 Lprin cSDom
    eCos_hyps hcond hH
  have e1 : Lm' = Lm := tendsto_nhds_unique hm' hm
  have e2 : Lp' = Lp := tendsto_nhds_unique hp' hpl
  subst e1 e2
  have hval : Lp' - Lm' = 2 * Real.pi / Real.sqrt 3 := by
    rw [hdiff, hroots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact period_val rs hR
  refine ⟨p, hp, rc, o, h, c, hc, Lm', Lp', hdiff, hval, fun x => ?_, fun x₀ => ?_⟩
  · have := hd x
    rw [cval_cos_real, Complex.ofReal_re, hq] at this
    exact this
  · have := hper x₀
    simp only [cval_cos_real, Complex.ofReal_re, hq, Rat.cast_one, div_one] at this
    rw [this, hval]


/-- **Path test (ADR 0069 item 1: I-R and I-T composed, on the run).** On `routeTrig3`'s certificate for
`1/(2 + cos x)`: `∫_ℝ e_t = π·Σ Im α·Σ oddSign Pₖ = 2π/√3` (I-R, with R1's chains), and every period integral of
`1/(2 + cos x)` is `∫_ℝ e_t` (I-T). -/
theorem path_improper : ∃ (p : TrigProblem) (_ : toTrig eCos = some p),
    p.et = etCos ∧ ∫ t, realValAt t p.et = 2 * Real.pi / Real.sqrt 3 ∧
    ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi, (2 + Real.cos x)⁻¹ = ∫ t, realValAt t p.et := by
  obtain ⟨p, hp, rc, o, h, c, hc, hr3, ho, rs, hq, het, hv, hl, hroots, hR, hSd, hS0', hS1⟩ := trig_data
  have hr : integrateExpr p.et = .ran rc o h (.integral c hc) := by
    have h2 := routeExpr3_base_eq _ _ _ _ hr3
    have h1 := routeExpr2_base_eq _ _ _ _ h2.symm
    exact (routeExpr_direct _ _ _ h1.symm).symm
  have hcond : ∀ s : ℝ, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt s := by rw [het]; exact etCos_cond
  choose φ hφ using fun s (_ : s ∈ (Set.univ : Set ℝ)) => (integral_germ_real p.et rc o h c hc hr s (hcond s)).2.1
  have hmem : ∀ α ∈ rootsC rs, α = αp ∨ α = -αp := fun α hα => by rw [hR] at hα; simpa using hα
  have him : ∀ α ∈ rootsC rs, α.im ≠ 0 := fun α hα => by
    rcases hmem α hα with rfl | rfl
    · rw [αp_im]; exact (one_div_pos.2 sqrt3_pos).ne'
    · rw [Complex.neg_im, αp_im]; exact neg_ne_zero.2 (one_div_pos.2 sqrt3_pos).ne'
  -- the representatives
  have hV : RealRep (Set.univ \ ∅) (fun s hs => φ s hs.1 c.v) (fun _ => 0) := by
    rw [hv]; intro t ht
    exact ⟨fun _ => 0, analyticAt_const, by show φ t ht.1 0 = _; rw [map_zero]; rfl,
      Eventually.of_forall fun _ => rfl⟩
  have hS : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs',
      RealRep (Set.univ \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs' α) (Sr o.n rs' α) := by
    intro rs' hrs' α _ t ht
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    have hx : φ t ht.1 (Lvl.x o.n) = X (t : ℂ) := (hφ t ht.1).1.2.1
    have hA : AnalyticAt ℂ (fun z => z + 3 * α) (t : ℂ) := by fun_prop
    refine ⟨_, hA, ?_, Eventually.of_forall fun s => by simp [Sr]⟩
    show rootArg (t : ℂ) (φ t ht.1) rs' α = _
    rw [rootArg_lin1 rs' hSd, hS0', hS1, hx, map_ofNat]
    rw [show (3 : M (t : ℂ)) = algebraMap ℂ (M (t : ℂ)) 3 from (map_ofNat _ 3).symm]
    rfl
  have hS0 : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs', ∀ s : ℝ, Sr o.n rs' α s ≠ 0 := by
    intro rs' hrs' α hα s h0
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    have := congrArg Complex.im h0
    simp [Sr] at this
    exact him α hα this
  have hch : ∀ rs' ∈ c.roots, ∀ α ∈ rootsC rs', α.im ≠ 0 →
      RiobooChain (Ar o.n rs' α) (Br o.n rs' α) (Psr o.n rs' α) ∧
        ∀ s, Sr o.n rs' α s = (((Ar o.n rs' α).eval s : ℝ) : ℂ) + (((Br o.n rs' α).eval s : ℝ) : ℂ) * Complex.I :=
    fun rs' _ α _ hα => ⟨chain_r rs' hα, Sr_eq rs' α⟩
  have hbound : ∃ M, ∀ t, |realValAt t p.et| ≤ M / (1 + t ^ 2) := ⟨2, fun t => by
    rw [het, etCos_val, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)⟩
  obtain ⟨-, hI⟩ := integral_rioboo p.et rc o h c hc hr ho hcond hbound φ
    (fun s hs => (hφ s hs).1) (fun s hs => (hφ s hs).2) (fun _ => 0) (fun _ _ => 0) (Sr o.n) hV (by simp [hl]) hS
    (by simp [hl]) hS0 (Ar o.n) (Br o.n) (Psr o.n) hch
  have hq1 : (0 : ℚ) < p.q := by rw [hq]; norm_num
  obtain ⟨-, hT⟩ := trig_period_integral pr0 pr20 eCos p hp rc o h c hc hr3 ho hq1 Lprin cSDom eCos_hyps hcond
  refine ⟨p, hp, het, ?_, fun x₀ => ?_⟩
  · rw [hI, hroots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact period_val rs hR
  · have := hT x₀
    simp only [cval_cos_real, Complex.ofReal_re, hq, Rat.cast_one, div_one] at this
    exact this


/-! ## ADR 0069 R2-Q: the flagship, checked (R2Q-T on the run, with a whole-line certificate)

The certificate (witnesses only): `d = 3`; `R = z² + 1/3`'s roots `±i/√3` as `(0, ±1/3)` (`a + b√3·i`); `S = x + 3z`'s
coefficients `[x, 3]`; one chain step per root, `A = x = P·(√3·B′)` with `B′ = ±1`, `P = ±x/3·√3` (as the pair
`(0, ±x/3)`); positivity on `ℝ` of `v`'s denominator `1` and of `A² + 3B′² = x² + 3` (`3 + 1·x²`), and of `e_t`'s
condition `x² + 3 ≠ 0`. The checker recomputes `A`, `B′`, the polynomials and the condition from the run. -/

/-- The root sum's witnesses: `S`'s coefficients, the roots `±i/√3` and one division chain per root. -/
def rwCos : RootWQ := ⟨[CompPoly.CPolynomial.X, CompPoly.CPolynomial.C 3], [(0, 1/3), (0, -1/3)],
    [.div (0, CompPoly.CPolynomial.C (1/3) * CompPoly.CPolynomial.X),
     .div (0, CompPoly.CPolynomial.C (-1/3) * CompPoly.CPolynomial.X)]⟩

/-- The flagship's whole-line certificate. -/
def certCos : RiobooCertQL where
  d := 3
  v := (0, 1)
  logs := []
  rootW := [rwCos]
  nzW := [⟨false, ⟨1, []⟩⟩, ⟨false, ⟨3, [(1, CompPoly.CPolynomial.X)]⟩⟩,
    ⟨false, ⟨3, [(1, CompPoly.CPolynomial.X)]⟩⟩]
  condW := [⟨false, ⟨3, [(1, CompPoly.CPolynomial.X)]⟩⟩]

/-- The checker on the run's answer (the run as `ctlT` computes it). -/
def chkQL : Bool :=
  match toTrig eCos with
  | none => false
  | some p => decide (p.q = 1) &&
    match routeExpr3 pr0 pr20 p.et with
    | Routed3.base (Routed2.base (Routed.direct (ExprResult.ran _ o _ (RischResult.integral c _)))) =>
      decide (o.n = 0) && checkRiobooQL p.et c certCos
    | _ => false

#guard chkQL

theorem chkQL_ok : chkQL = true := by decide +kernel

theorem trig_dataQL : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert) (o : RepOut)
    (h : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (_ : routeExpr3 pr0 pr20 p.et = .base (.base (.direct (.ran rc o h (.integral c hc))))),
    o.n = 0 ∧ p.q = 1 ∧ checkRiobooQL p.et c certCos = true := by
  have hok := chkQL_ok
  unfold chkQL at hok
  split at hok
  · simp at hok
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hq, hok⟩ := hok
    split at hok
    · rename_i rc o h c hc hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨p, hp, rc, o, h, c, hc, hr, hok.1, hq, hok.2⟩
    · simp at hok

/-- `toCd 3 (0, b)`'s imaginary part. -/
theorem toCd_im (b : ℚ) : (toCd 3 (0, b)).im = b * Real.sqrt 3 := by
  simp [toCd]

theorem toCd_ne : toCd 3 (0, 1/3) ≠ toCd 3 (0, -1/3) := by
  intro h
  have := congrArg Complex.im h
  rw [toCd_im, toCd_im] at this
  have := sqrt3_pos
  push_cast at *
  nlinarith

/-- The chain's argument `±(√3/3)·x`, read in `ℝ`, has odd degree and the sign of `b`. -/
theorem oddSign_toRd (b : ℚ) (hb : b ≠ 0) :
    oddSign (toRd 3 (0, CompPoly.CPolynomial.C b * CompPoly.CPolynomial.X)) = SignType.sign (b : ℝ) := by
  have hs := sqrt3_pos
  have hrw : toRd 3 (0, CompPoly.CPolynomial.C b * CompPoly.CPolynomial.X) =
      Polynomial.C (Real.sqrt 3 * b) * Polynomial.X := by
    simp only [toRd, map_zero, map_mul, toR_C, toR_X, zero_add, Rat.cast_ofNat]
    ring
  have hc : Real.sqrt 3 * (b : ℝ) ≠ 0 := mul_ne_zero hs.ne' (by exact_mod_cast hb)
  rw [hrw, oddSign, Polynomial.natDegree_C_mul_X _ hc, Polynomial.leadingCoeff_C_mul_X]
  simp only [odd_one, ite_true]
  rcases lt_or_gt_of_ne (show (b : ℝ) ≠ 0 by exact_mod_cast hb) with h | h
  · rw [sign_neg h, sign_neg (by nlinarith)]
  · rw [sign_pos h, sign_pos (by positivity)]

theorem chain1 : checkChainQ 3 (partAQ 3 rwCos.qs (0, 1/3), 0)
    (0, partBQ 3 rwCos.qs (0, 1/3))
    (.div (0, CompPoly.CPolynomial.C (1/3) * CompPoly.CPolynomial.X)) =
      some [(0, CompPoly.CPolynomial.C (1/3) * CompPoly.CPolynomial.X)] := by decide +kernel

theorem chain2 : checkChainQ 3 (partAQ 3 rwCos.qs (0, -1/3), 0)
    (0, partBQ 3 rwCos.qs (0, -1/3))
    (.div (0, CompPoly.CPolynomial.C (-1/3) * CompPoly.CPolynomial.X)) =
      some [(0, CompPoly.CPolynomial.C (-1/3) * CompPoly.CPolynomial.X)] := by decide +kernel

/-- **The period's value, from the certificate.** For any answer `c` the whole-line checker accepts with `certCos`,
R2Q-T's `π·Σ Im α·Σ oddSign` (over `c`'s root sums, with the chains read off `certCos`) is `2π/√3`. -/
theorem period_valQ {e : Expr} {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hk : checkRiobooQL e c certCos = true) :
    Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
      α.im * ((psOfQ c certCos.toQ rs α).map oddSign).sum).sum = 2 * Real.pi / Real.sqrt 3 := by
  classical
  obtain ⟨-, -, -, hlen, hrw, -, -⟩ := checkRiobooQL_spec hk
  obtain ⟨rs, hrs⟩ : ∃ rs, c.roots = [rs] := by
    rcases h : c.roots with _ | ⟨rs, _ | ⟨_, _⟩⟩ <;> simp_all [certCos]
  have hw := hrw (rs, rwCos) (by simp [hrs, certCos])
  simp only [checkRootWQ, Bool.and_eq_true] at hw
  obtain ⟨-, hR⟩ := checkRootsQ_sound rs hw.1.1.2
  simp only [certCos, rwCos, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq] at hR
  have hW : rootWOfQ c certCos.toQ rs = some rwCos := by
    simp [rootWOfQ, hrs, certCos, RiobooCertQL.toQ]
  have hzip : rwCos.roots.zip rwCos.chains =
      [((0, 1/3), .div (0, CompPoly.CPolynomial.C (1/3) * CompPoly.CPolynomial.X)),
       ((0, -1/3), .div (0, CompPoly.CPolynomial.C (-1/3) * CompPoly.CPolynomial.X))] := rfl
  have hP1 : psOfQ c certCos.toQ rs (toCd 3 (0, 1/3)) =
      [toRd 3 (0, CompPoly.CPolynomial.C (1/3) * CompPoly.CPolynomial.X)] := by
    simp only [psOfQ, hW]
    rw [show certCos.toQ.d = 3 from rfl, hzip, List.find?_cons_of_pos (by simp)]
    simp only [chain1, Option.getD_some, List.map_cons, List.map_nil]
  have hP2 : psOfQ c certCos.toQ rs (toCd 3 (0, -1/3)) =
      [toRd 3 (0, CompPoly.CPolynomial.C (-1/3) * CompPoly.CPolynomial.X)] := by
    simp only [psOfQ, hW]
    rw [show certCos.toQ.d = 3 from rfl, hzip, List.find?_cons_of_neg (by simpa using toCd_ne),
      List.find?_cons_of_pos (by simp)]
    simp only [chain2, Option.getD_some, List.map_cons, List.map_nil]
  rw [hrs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hR, Finset.sum_pair toCd_ne, hP1, hP2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, toCd_im]
  rw [oddSign_toRd _ (by norm_num), oddSign_toRd _ (by norm_num), sign_pos (by norm_num),
    sign_neg (by norm_num)]
  have hs := sqrt3_pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [SignType.coe_one, SignType.coe_neg_one]
  push_cast
  rw [eq_div_iff hs.ne']
  linear_combination (2 / 3 * Real.pi) * h3

/-- **Path test (R2Q-T on the flagship).** On `routeTrig3`'s answer for `1/(2 + cos x)`, the whole-line certificate
`certCos` is accepted (kernel), and with `H` the real form **read off the certificate**: `H` has limits `Lm`, `Lp` with
`Lp − Lm = 2π/√3`; `floorForm H Lm (Lp − Lm) 1` is an antiderivative of `1/(2 + cos x)` on all of `ℝ`; every
definite integral is its difference; every period integral is `2π/√3`. No hand-supplied chain or condition proof
(cf. `path_floor_period`, whose chain `Psr` and conditions `etCos_cond` were supplied by hand); the value `2π/√3` comes from the certificate's roots and chains (`period_valQ`). -/
theorem path_floor_checked : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert) (o : RepOut)
    (h : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (_ : routeExpr3 pr0 pr20 p.et = .base (.base (.direct (.ran rc o h (.integral c hc))))),
    checkRiobooQL p.et c certCos = true ∧
    let H := realForm c (vFnQ certCos.toQ id) (uFnQ c certCos.toQ id) (sFnQ c certCos.toQ id)
      (fun rs α x => -atanSum (psOfQ c certCos.toQ rs α) x)
    ∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp) ∧ Lp - Lm = 2 * Real.pi / Real.sqrt 3 ∧
      (∀ x : ℝ, HasDerivAt (floorForm H Lm (Lp - Lm) 1) (2 + Real.cos x)⁻¹ x) ∧
      (∀ a b : ℝ, ∫ x in a..b, (2 + Real.cos x)⁻¹ = floorForm H Lm (Lp - Lm) 1 b - floorForm H Lm (Lp - Lm) 1 a) ∧
      ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi, (2 + Real.cos x)⁻¹ = 2 * Real.pi / Real.sqrt 3 := by
  obtain ⟨p, hp, rc, o, h, c, hc, hr3, ho, hq, hk⟩ := trig_dataQL
  have hq1 : (0 : ℚ) < p.q := by rw [hq]; norm_num
  obtain ⟨Lm, Lp, hm, hpl, hdiff, hd, hab, hper⟩ :=
    trig_floor_checked pr0 pr20 eCos p hp rc o h c hc hr3 ho hq1 Lprin cSDom eCos_hyps certCos hk
  have hval : Lp - Lm = 2 * Real.pi / Real.sqrt 3 := by rw [hdiff]; exact period_valQ c hk
  refine ⟨p, hp, rc, o, h, c, hc, hr3, hk, Lm, Lp, hm, hpl, hval, fun x => ?_, fun a b => ?_, fun x₀ => ?_⟩
  · have := hd x
    rw [cval_cos_real, Complex.ofReal_re, hq] at this
    exact this
  · have := hab a b
    simp only [cval_cos_real, Complex.ofReal_re, hq] at this
    exact this
  · have := hper x₀
    simp only [cval_cos_real, Complex.ofReal_re, hq, Rat.cast_one, div_one] at this
    rw [this, hval]

end A6d1b

end Risch.Analytic.KernelA6dT

#print axioms Risch.Analytic.KernelA6dT.ctlT_ok
#print axioms Risch.Analytic.KernelA6dT.path_trig
#print axioms Risch.Analytic.KernelA6dT.path_trig_jump
#print axioms Risch.Analytic.KernelA6dT.path_trig_unconditional
#print axioms Risch.Analytic.KernelA6dT.pullback_fails_at_chart
#print axioms Risch.Analytic.KernelA6dT.tauq_zero
#print axioms Risch.Analytic.KernelA6dT.P2_false
#print axioms Risch.Analytic.KernelA6dT.P3_false
#print axioms Risch.Analytic.KernelA6dT.D1_false
#print axioms Risch.Analytic.KernelA6dT.R1_false
#print axioms Risch.Analytic.KernelA6dT.path_floor_period
#print axioms Risch.Analytic.KernelA6dT.path_improper
#print axioms Risch.Analytic.KernelA6dT.period_valQ
#print axioms Risch.Analytic.KernelA6dT.path_floor_checked

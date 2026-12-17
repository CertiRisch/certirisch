import Risch.Analytic.G0Cross

/-! # ADR 0069 §24 (A6e-2): the A6e-2-T path test (kernel)

**Non-vacuity of A6e-2-T** (§24.6 item 10): `Cos[x]*Sqrt[1 + Csc[x]]` (Rubi 4.7.7 m:1336, the smallest of the 5; A7's
`path_trig_g0` entry) on `J = (0, π)`, a whole real domain component (`1 + csc x > 0`) between the chart points `±π`.
`trig_g0_cross` applies with every hypothesis discharged for the principal branch: `KHypsK` and `hbr` at every point
(`khyps_prin`), `cos(x/2) ≠ 0`, and `e_t`'s real conditions at `t = tan(x/2) > 0`.

**Kernel and stand-ins (checklist 6, as A6d-2's).** `toTrig`'s output (`q = 1`, the literal `e_t`) is checked in the
kernel (`ctl_ok`; probe 2026-12-16: 13.8 s, 6.7 GB). The route's output (`hr`) is a recorded stand-in: the corpus
producers' compiled run gives `base g0 integral` (`Test/RouteTrig01.lean`), and `toXY` on the literal `e_t` gives the
`.g0` kind in the kernel (`litK_ok`).

The helpers are copied from `Test/Kernel/Adr69A6d2Hyp.lean` (test files do not import each other).
-/

namespace Risch.Analytic.A6e2.KernelT

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Analytic.A6e Risch.Analytic.A6d2 Risch.Analytic.A6e2
open Risch.Build Risch.Trig Risch.Route Risch.M2I Risch.Interval Risch.Analytic.Alg Risch.Analytic.A5b
open Risch.G0
open Filter Topology

abbrev EK := ExprK QI
def xK : EK := .x
def iK : EK := .cst ι
def qK (r : ℚ) : EK := .cst ((r : ℚ) : QI)

/-! ## Shared helpers -/

/-- A polynomial in `x` as `polyExpr` spells it (Horner, coefficients from the top). -/
def polyH (cs : List ℚ) : Expr := cs.foldl (fun acc c => .add (.mul acc .x) (.rat c)) (.rat 0)

/-- `num/den` as `lvlExpr` spells it. -/
def lvlE (n d : List ℚ) : Expr := .mul (polyH n) (.inv (polyH d))

/-- `e_t` with one radical term, as `etOf` spells it. -/
def etE (n d : List ℚ) (γ : ℚ) (an ad : List ℚ) : Expr :=
  .add (.rat 0) (.mul (lvlE n d) (.exp (.mul (.rat γ) (.log (lvlE an ad)))))

theorem realValAt_polyH_foldl (t : ℝ) : ∀ (cs : List ℚ) (acc : Expr),
    realValAt t (cs.foldl (fun acc c => .add (.mul acc .x) (.rat c)) acc) =
      cs.foldl (fun a c => a * t + c) (realValAt t acc) := by
  intro cs
  induction cs with
  | nil => intro acc; rfl
  | cons c cs ih => intro acc; rw [List.foldl_cons, ih]; rfl

theorem realValAt_polyH (t : ℝ) (cs : List ℚ) :
    realValAt t (polyH cs) = cs.foldl (fun a c => a * t + c) 0 := by
  rw [polyH, realValAt_polyH_foldl]; simp [realValAt]

/-- The conditions of `etE` (decided per entry in the kernel): only `D ≠ 0`, `A > 0` and the `exp` argument. -/
def condsOK (n d : List ℚ) (γ : ℚ) (an ad : List ℚ) : Bool :=
  (etE n d γ an ad).conditions.all fun c => match c with
    | .nonzero a => decide (a = polyH d) || decide (a = polyH ad)
    | .logArg a => decide (a = lvlE an ad)
    | .expArg _ => true

theorem etE_cond {n d : List ℚ} {γ : ℚ} {an ad : List ℚ} (hok : condsOK n d γ an ad = true) {t : ℝ}
    (hd : realValAt t (polyH d) ≠ 0) (had : realValAt t (polyH ad) ≠ 0)
    (hA : 0 < realValAt t (lvlE an ad)) : ∀ cd ∈ (etE n d γ an ad).conditions, cd.RealHoldsAt t := by
  intro cd hcd
  have := List.all_eq_true.1 hok cd hcd
  cases cd with
  | nonzero a =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with rfl | rfl
    · exact hd
    · exact had
  | logArg a => simp only [decide_eq_true_eq] at this; subst this; exact hA
  | expArg a => trivial

/-- `cval` of `(e^{ix} − e^{−ix})·(2i)⁻¹` is `sin`, of `(e^{ix} + e^{−ix})·2⁻¹` is `cos`. -/
def sinE : EK := .mul (.add (.exp (.mul iK xK)) (.neg (.exp (.neg (.mul iK xK))))) (.inv (.mul (qK 2) iK))
def cosE : EK := .mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK 2))

theorem σC_q (r : ℚ) : σC ((r : ℚ) : QI) = (r : ℂ) := map_ratCast σC r

theorem cval_sinE (z : ℂ) : cval sinE z = Complex.sin z := by
  simp only [sinE, iK, xK, qK, cval, σC_q, σC_ι, Complex.sin]
  rw [show -(Complex.I * z) = -z * Complex.I by ring, mul_comm Complex.I z]
  push_cast
  field_simp
  rw [Complex.I_sq]; ring

theorem cval_cosE (z : ℂ) : cval cosE z = Complex.cos z := by
  simp only [cosE, iK, xK, qK, cval, σC_q, σC_ι, Complex.cos]
  rw [show -(Complex.I * z) = -z * Complex.I by ring, mul_comm Complex.I z]
  push_cast
  field_simp

theorem cval_iK (z : ℂ) : cval (.mul iK xK) z = Complex.I * (((1 : ℚ) : ℂ) * z) := by
  simp [cval, iK, xK, σC_ι]

theorem cval_niK (z : ℂ) : cval (.neg (.mul iK xK)) z = Complex.I * (((-1 : ℚ) : ℂ) * z) := by
  simp [cval, iK, xK, σC_ι]

theorem analytic_sinE (x : ℂ) : AnalyticAt ℂ (cval sinE) x := by
  rw [show cval sinE = Complex.sin from funext cval_sinE]; exact Complex.analyticAt_sin

theorem analytic_cosE (x : ℂ) : AnalyticAt ℂ (cval cosE) x := by
  rw [show cval cosE = Complex.cos from funext cval_cosE]; exact Complex.analyticAt_cos

/-- The structure of an integrand's subterms (decided per entry): `exp` of `±ix` or `γ·log A`, `log` of `A`. -/
def subOK (e A : EK) (γ : ℚ) : Bool := e.subterms.all fun s => match s with
  | .exp a => decide (a = .mul iK xK) || decide (a = .neg (.mul iK xK)) || decide (a = .mul (qK γ) (.log A))
  | .log a => decide (a = A)
  | _ => true

/-- `khyps_prin`'s hypotheses from `subOK`, for a radicand real and positive near `x`, and the nonzero conditions. -/
theorem khyps_of_subOK {e A : EK} {γ : ℚ} (hok : subOK e A γ = true) (x : ℝ)
    (hA : AnalyticAt ℂ (cval A) x) (hpos : 0 < (cval A x).re) (hre : ∀ᶠ t : ℝ in 𝓝 x, (cval A t).im = 0)
    (hlogA : ExprK.log A ∈ e.subterms)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a x ≠ 0) :
    KHypsK e x Lprin (cSDom x) ∧ ∀ a, ExprK.log a ∈ e.subterms → (Lprin a x).im = 0 := by
  refine khyps_prin e x (fun a ha => ?_) (fun a ha => ?_) hnz
  · have := List.all_eq_true.1 hok _ ha
    simp only [decide_eq_true_eq] at this
    subst this
    exact ⟨hA, hpos, hre⟩
  · have := List.all_eq_true.1 hok _ ha
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (rfl | rfl) | rfl
    · exact .inl ⟨1, cval_iK⟩
    · exact .inl ⟨-1, cval_niK⟩
    · exact .inr ⟨γ, A, hlogA, fun z => by simp [cval, qK, σC_q]⟩

/-! ## `Cos[x]*Sqrt[1 + Csc[x]]` on `(0, π)` -/

def AE : EK := .add (qK 1) (.inv sinE)
def eC : EK := .mul (.exp (.mul (qK (1/2)) (.log AE))) cosE

theorem eC_corpus : eC = (.mul (.exp (.mul (qK (1/2)) (.log (.add (qK (1)) (.inv (.mul (.add (.exp (.mul iK xK))
    (.neg (.exp (.neg (.mul iK xK))))) (.inv (.mul (qK (2)) iK)))))))) (.mul (.add (.exp (.mul iK xK))
    (.exp (.neg (.mul iK xK)))) (.inv (qK (2))))) := rfl

def etC : Expr := etE [-2, 0, 2] [1, 0, 2, 0, 1] (1/2) [1/2, 1, 1/2] [1, 0]

def ctl : Bool := match toTrig eC with
  | none => false
  | some p => decide (p.q = 1) && decide (p.et = etC)

theorem ctl_ok : ctl = true := by decide +kernel
theorem litK_ok : ((toXY etC).map fun pE => decide (pE.kind = .g0)) = some true := by decide +kernel
theorem conds_ok : condsOK [-2, 0, 2] [1, 0, 2, 0, 1] (1/2) [1/2, 1, 1/2] [1, 0] = true := by decide +kernel
theorem sub_ok : subOK eC AE (1/2) = true := by decide +kernel
theorem nz_ok : eC.conditions.all (fun c => match c with
    | .nonzero a => decide (a = sinE) || decide (a = .mul (qK 2) iK) || decide (a = qK 2) | _ => true) = true := by
  decide +kernel
theorem logA_mem : ExprK.log AE ∈ eC.subterms := by decide +kernel

theorem toTrig_eC : ∃ p, toTrig eC = some p ∧ p.q = 1 ∧ p.et = etC := by
  have h := ctl_ok
  unfold ctl at h
  split at h
  · exact absurd h (by simp)
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨p, hp, h.1, h.2⟩

theorem cval_AE (z : ℂ) : cval AE z = 1 + (Complex.sin z)⁻¹ := by
  simp only [AE, cval, qK, σC_q, cval_sinE]; push_cast; ring

theorem hyps_eC {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    KHypsK eC x Lprin (cSDom x) ∧ ∀ a, ExprK.log a ∈ eC.subterms → (Lprin a x).im = 0 := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hsC : Complex.sin (x : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hs.ne'
  refine khyps_of_subOK sub_ok x ?_ ?_ ?_ logA_mem ?_
  · rw [show cval AE = fun z => 1 + (Complex.sin z)⁻¹ from funext cval_AE]
    exact analyticAt_const.add (Complex.analyticAt_sin.inv hsC)
  · rw [cval_AE, ← Complex.ofReal_sin, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_re]
    have := inv_pos.2 hs
    linarith
  · refine Eventually.of_forall fun t => ?_
    rw [cval_AE, ← Complex.ofReal_sin, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_im]
  · intro a ha
    have := List.all_eq_true.1 nz_ok _ ha
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (rfl | rfl) | rfl
    · rw [cval_sinE]; exact hsC
    · simp [cval, qK, iK, σC_q, σC_ι]
    · simp [cval, qK, σC_q]

theorem hcos_eC {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : Real.cos (((1 : ℚ) : ℝ) * x / 2) ≠ 0 := by
  refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> push_cast <;> linarith [hx.1, hx.2, Real.pi_pos]

theorem tan_pos_eC {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < Real.tan (((1 : ℚ) : ℝ) * x / 2) := by
  push_cast
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2])

theorem hcond_eC {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    ∀ cd ∈ etC.conditions, cd.RealHoldsAt (Real.tan (((1 : ℚ) : ℝ) * x / 2)) := by
  have ht := tan_pos_eC hx
  set t := Real.tan (((1 : ℚ) : ℝ) * x / 2)
  refine etE_cond conds_ok ?_ ?_ ?_
  · rw [realValAt_polyH]; simp; positivity
  · rw [realValAt_polyH]; simp; exact ht.ne'
  · simp only [lvlE, realValAt, realValAt_polyH]
    simp
    positivity

/-- **Path test (A6e-2-T, non-vacuity).** For the trig route's `.g0` `integral` answer on `Cos[x]*Sqrt[1 + Csc[x]]`
(the dispatch `hr` a recorded stand-in), on `(0, π)` with the principal branches: every hypothesis of
`trig_g0_cross` holds, and its conclusion follows. -/
theorem path_trig_g0_cross (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eC = some p)
    (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (s : G0Stored) (c : ParamCert) (hc : checkParam (pE.toG0 s) c = true)
    (hs : checkSrc (pE.toG0 s) c = true) (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))
    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 p.et =
      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))
    (J : Set ℝ) (hJ : J = Set.Ioo 0 Real.pi) (L : ExprK QI → ℂ → ℂ) (hL : L = Lprin) (e : ExprK QI) (he : e = eC) :
    ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L e) x,
    ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (pE.toG0 s).m →+* M (x : ℂ)),
      (∀ a, CohF J fun x hx => φ x hx a) ∧
      (∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L e) (hF x hx).meromorphicAt = certRHS ic (φ x hx)) ∧
      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ ic) ∧
      ∃ (V : ℝ → ℂ) (U : Lvl (pE.toG0 s).m → ℝ → ℂ) (S : RootSumX (pE.toG0 s).m → ℂ → ℝ → ℂ)
        (θ : RootSumX (pE.toG0 s).m → ℂ → ℝ → ℝ),
        RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 ic.v) V ∧
        (∀ cu ∈ ic.logs, RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ ic)
          (fun x hx => rootArg (x : ℂ) (φ x hx.1) rs α) (S rs α)) ∧
        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ exclSet J φ ic) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
          ∀ t ∈ J \ exclSet J φ ic, F t = realForm ic V U S θ t  := by
  subst hJ hL he
  obtain ⟨p', hp', hq, het⟩ := toTrig_eC
  rw [hp] at hp'
  cases hp'
  refine trig_g0_cross pr pr2 eC p hp pE hpE hk' s c hc hs ic hic hr _ isOpen_Ioo isPreconnected_Ioo Lprin
    (fun x => cSDom x) (fun x hx => (hyps_eC hx).1) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => (hyps_eC hx).2)
  · rw [hq]; exact hcos_eC hx
  · rw [hq, het]; exact hcond_eC hx

end Risch.Analytic.A6e2.KernelT

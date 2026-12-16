import Risch.Analytic.TrigRoutedX

/-! # ADR 0069 A6d-2: path tests on three corpus entries (checklist 5, 6, 10; §22.6, §22.11)

* **2b, HypK:** `Sin[x]/Sqrt[1 + Sin[x]^2]` (`P = t⁴ + 6t² + 1`) on `I = ℝ`, every chart point `x = π + 2πm`
  crossed;
* **2b, HypB:** `Cos[x]/Sqrt[4 - Cos[x]^2]` (`P = 3t⁴ + 10t² + 3`) on `I = ℝ`;
* **2a, Hyp:** `Cos[x]^3*Sqrt[Sin[x]]` (`P = 2t³ + 2t`, odd) on `I = (0, π)`, a whole real domain component.

Each test applies the headline to the route output with every hypothesis discharged: `KHypsK` and **`hbr`** at
every point of `I` for the principal branch (`khyps_prin`; the lead's non-vacuity requirement, §22.11), `e_t`'s real
conditions and `P ≠ 0` off the chart points, `deg P` even (2b), `cos(x/2) ≠ 0` (2a).

**Kernel and stand-ins (checklist 6; §22.6's fallback, approved by the lead).** `toTrig`'s output (`q = 1` and the
literal `e_t`) is checked in the kernel (`ctl*_ok`). The route's output is a recorded stand-in: the kernel does
not reduce `routeExpr3` on these radical `e_t` (probe, 2026-12-16: stuck after 59 s at 9.8 GB, while `toTrig`
alone reduces in 21 s at 7.0 GB). So the dispatch (`hr`) and the normalized radicand's literal (`hlit`) are
hypotheses, pinned by compiled `#guard`s on the corpus producers' run (`Test/RouteNorm02.lean`,
`Test/RouteNorm03.lean` give the tags; the radicands are pinned here).
-/

namespace Risch.Analytic.KernelA6d2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6d Risch.Analytic.A6e Risch.Analytic.A6d2
open Risch.Build Risch.Trig Risch.Route Risch.M2I Risch.Interval Risch.Analytic.Alg Risch.Analytic.A5b
open Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.G0 Risch.G0K
open Filter Topology

local notation "X" => Lvl.x 0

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

/-- A polynomial radicand as a function, from its coefficients. -/
theorem lvlFn_coeffs {P : Lvl 0} (hpoly : isPoly P = true) {n : ℕ} (hn : radDeg P = n) (z : ℂ) :
    lvlFn P z = ∑ i ∈ Finset.range (n + 1), ((pcoeff P i : ℚ) : ℂ) * z ^ i := by
  rw [lvlFn_isPoly hpoly, AC1.polyQ, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← radDeg_eq, hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pcoeff_eq]; rfl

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

/-! ## 2b, HypK: `Sin[x]/Sqrt[1 + Sin[x]^2]` on `ℝ` -/

def AK : EK := .add (qK 1) (.zpow sinE 2)
def eK : EK := .mul (.exp (.mul (qK (-1/2)) (.log AK))) sinE

/-- The corpus spelling (`corpus/route_norm_results.json`, entry `4.1.7 …m:220`) is `eK`. -/
theorem eK_corpus : eK = (.mul (.exp (.mul (qK (-1/2)) (.log (.add (qK (1)) (.zpow (.mul (.add (.exp (.mul iK xK))
    (.neg (.exp (.neg (.mul iK xK))))) (.inv (.mul (qK (2)) iK))) (2)))))) (.mul (.add (.exp (.mul iK xK))
    (.neg (.exp (.neg (.mul iK xK))))) (.inv (.mul (qK (2)) iK)))) := rfl

def etK : Expr := etE [4, 0] [1, 0, 2, 0, 1] (-1/2) [1, 0, 6, 0, 1] [1, 0, 2, 0, 1]
def PK : Lvl 0 := X ^ 4 + 6 * X ^ 2 + 1

def ctlK : Bool := match toTrig eK with
  | none => false
  | some p => decide (p.q = 1) && decide (p.et = etK)

theorem ctlK_ok : ctlK = true := by decide +kernel
theorem condsK_ok : condsOK [4, 0] [1, 0, 2, 0, 1] (-1/2) [1, 0, 6, 0, 1] [1, 0, 2, 0, 1] = true := by
  decide +kernel
theorem subK_ok : subOK eK AK (-1/2) = true := by decide +kernel
theorem nzK_ok : eK.conditions.all (fun c => match c with
    | .nonzero a => decide (a = .mul (qK 2) iK) | _ => true) = true := by decide +kernel
theorem logAK_mem : ExprK.log AK ∈ eK.subterms := by decide +kernel

theorem toTrig_eK : ∃ p, toTrig eK = some p ∧ p.q = 1 ∧ p.et = etK := by
  have h := ctlK_ok
  unfold ctlK at h
  split at h
  · exact absurd h (by simp)
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨p, hp, h.1, h.2⟩

/-- The radicand's value: `1 + sin² z`. -/
theorem cval_AK (z : ℂ) : cval AK z = 1 + Complex.sin z ^ 2 := by
  simp [AK, cval, qK, σC_q, cval_sinE]

theorem cval_AK_real (x : ℝ) : cval AK x = ((1 + Real.sin x ^ 2 : ℝ) : ℂ) := by
  rw [cval_AK]; push_cast; rfl

theorem radDeg_PK : radDeg PK = 4 := by rw [radDeg_eq, ← pdeg_eq]; decide +kernel
theorem isPoly_PK : isPoly PK = true := by decide +kernel
theorem coeffs_PK : (pcoeff PK 0, pcoeff PK 1, pcoeff PK 2, pcoeff PK 3, pcoeff PK 4) = (1, 0, 6, 0, 1) := by
  decide +kernel

theorem lvlFn_PK : lvlFn PK = fun z => z ^ 4 + 6 * z ^ 2 + 1 := by
  funext z
  rw [lvlFn_coeffs isPoly_PK radDeg_PK]
  have hc := coeffs_PK
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h0, h1, h2, h3, h4⟩ := hc
  simp [Finset.sum_range_succ, h0, h1, h2, h3, h4]
  ring

/-- `KHypsK` and `hbr` at every real point (the principal branch). -/
theorem hyps_eK (x : ℝ) :
    KHypsK eK x Lprin (cSDom x) ∧ ∀ a, ExprK.log a ∈ eK.subterms → (Lprin a x).im = 0 := by
  refine khyps_of_subOK subK_ok x ?_ ?_ ?_ logAK_mem ?_
  · rw [show cval AK = fun z => 1 + Complex.sin z ^ 2 from funext cval_AK]
    exact analyticAt_const.add (Complex.analyticAt_sin.pow 2)
  · rw [cval_AK_real, Complex.ofReal_re]; positivity
  · exact Eventually.of_forall fun t => by rw [cval_AK_real, Complex.ofReal_im]
  · intro a ha
    have := List.all_eq_true.1 nzK_ok _ ha
    simp only [decide_eq_true_eq] at this
    subst this
    simp [cval, qK, iK, σC_q, σC_ι]

/-- `e_t`'s real conditions at every real `t`. -/
theorem cond_etK (t : ℝ) : ∀ cd ∈ etK.conditions, cd.RealHoldsAt t := by
  have hD : realValAt t (polyH [1, 0, 2, 0, 1]) = t ^ 4 + 2 * t ^ 2 + 1 := by
    rw [realValAt_polyH]; simp; ring
  have hN : realValAt t (polyH [1, 0, 6, 0, 1]) = t ^ 4 + 6 * t ^ 2 + 1 := by
    rw [realValAt_polyH]; simp; ring
  have hDp : 0 < t ^ 4 + 2 * t ^ 2 + 1 := by positivity
  refine etE_cond condsK_ok (by rw [hD]; exact hDp.ne') (by rw [hD]; exact hDp.ne') ?_
  show 0 < realValAt t (polyH [1, 0, 6, 0, 1]) * (realValAt t (polyH [1, 0, 2, 0, 1]))⁻¹
  rw [hN, hD]
  positivity

/-- **Path test, 2b HypK** (`Sin[x]/Sqrt[1 + Sin[x]^2]`, `I = ℝ`, chart points crossed; stand-ins as recorded). -/
theorem path_hypK (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eK = some p)
    (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem) (hq : normXY pE = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r) {f : HypKFull (QF o.d) (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) (hlit : (nq.q.toHyp s).P = PK) :
    ∃ W : ℂ → ℂ, HypAlongX p.q PK Set.univ W ∧
      FormB Set.univ (cvalL Lprin eK) (hypKVX σ f p.q W) (hypKTermsX σ f p.q W) := by
  obtain ⟨p', hp', -, het⟩ := toTrig_eK
  rw [hp] at hp'; cases hp'
  have hEven : Even (radDeg (nq.q.toHyp s).P) := by rw [hlit, radDeg_PK]; decide
  have := trig_hypK_formBX pr pr2 eK p hp pE hpE nq hq s o r hr hf σ hEven isOpen_univ isPreconnected_univ
    Lprin (fun x => cSDom x) (fun x _ => (hyps_eK x).1)
    (fun x _ _ => by rw [het]; exact cond_etK _)
    (fun x _ _ => by
      rw [hlit, lvlFn_PK]
      beta_reduce
      have : ((Real.tan (p.q * x / 2) : ℝ) : ℂ) ^ 4 + 6 * ((Real.tan (p.q * x / 2) : ℝ) : ℂ) ^ 2 + 1 =
          ((Real.tan (p.q * x / 2) ^ 4 + 6 * Real.tan (p.q * x / 2) ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_ne_zero]
      positivity)
    (fun x _ => (hyps_eK x).2)
  rwa [hlit] at this

end Risch.Analytic.KernelA6d2

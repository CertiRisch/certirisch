import Risch.Analytic.TrigRoutedX

/-! # ADR 0069 A6d-2: the 2a path test (Hyp), split from `Test/Kernel/Adr69A6d2.lean` for memory

The helpers are copied from that file (test files do not import each other).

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
alone reduces in 21 s at 7.0 GB). So the dispatch (`hr`) is a hypothesis; the corpus
producers' compiled run gives the tags (`Test/RouteNorm02.lean`, `Test/RouteNorm03.lean`). The normalized radicand
(`toXY`, `normXY` on the literal `e_t`) is checked in the kernel (`lit*_ok`), so it is not a stand-in.
-/

namespace Risch.Analytic.KernelA6d2Hyp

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

/-! ## 2a, Hyp: `Sqrt[Cos[x]]*Sin[x]` on `(−π/2, π/2)`

§22.6 named `Cos[x]^3*Sqrt[Sin[x]]` on `(0, π)`; its `toTrig` in the kernel (degree-8 denominator) takes the file
to 10.1 GB, at the suite's default cap (11,008 MB) once the container's ~1 GB is added. This entry is the same
class for A6d-2a (Hyp, normalized; `P = 1 − t⁴`, even degree, leading coefficient `< 0`: `x = π` is outside the
real domain), and `(−π/2, π/2)` is a whole real domain component between the chart points `±π`. -/

def eS : EK := .mul (.exp (.mul (qK (1/2)) (.log cosE))) sinE

theorem eS_corpus : eS = (.mul (.exp (.mul (qK (1/2)) (.log (.mul (.add (.exp (.mul iK xK)) (.exp (.neg
    (.mul iK xK)))) (.inv (qK (2))))))) (.mul (.add (.exp (.mul iK xK)) (.neg (.exp (.neg (.mul iK xK)))))
    (.inv (.mul (qK (2)) iK)))) := rfl

def etS : Expr := etE [4, 0] [1, 0, 2, 0, 1] (1/2) [-1, 0, 1] [1, 0, 1]
def PS : Lvl 0 := -X ^ 4 + 1

def ctlS : Bool := match toTrig eS with
  | none => false
  | some p => decide (p.q = 1) && decide (p.et = etS)

theorem ctlS_ok : ctlS = true := by decide +kernel
/-- The normalized radicand, in the kernel (`toXY`, `normXY` on the literal `e_t`). -/
theorem litS_ok : ((toXY etS).bind normXY).map (fun nq => decide (nq.q.a = PS)) = some true := by
  decide +kernel
theorem condsS_ok : condsOK [4, 0] [1, 0, 2, 0, 1] (1/2) [-1, 0, 1] [1, 0, 1] = true := by decide +kernel
theorem subS_ok : subOK eS cosE (1/2) = true := by decide +kernel
theorem nzS_ok : eS.conditions.all (fun c => match c with
    | .nonzero a => decide (a = qK 2) || decide (a = .mul (qK 2) iK) | _ => true) = true := by decide +kernel
theorem logAS_mem : ExprK.log cosE ∈ eS.subterms := by decide +kernel
theorem radDeg_PS : radDeg PS = 4 := by rw [radDeg_eq, ← pdeg_eq]; decide +kernel
theorem isPoly_PS : isPoly PS = true := by decide +kernel
theorem coeffs_PS : (pcoeff PS 0, pcoeff PS 1, pcoeff PS 2, pcoeff PS 3, pcoeff PS 4) = (1, 0, 0, 0, -1) := by
  decide +kernel

theorem toTrig_eS : ∃ p, toTrig eS = some p ∧ p.q = 1 ∧ p.et = etS := by
  have h := ctlS_ok
  unfold ctlS at h
  split at h
  · exact absurd h (by simp)
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨p, hp, h.1, h.2⟩

theorem lvlFn_PS : lvlFn PS = fun z => 1 - z ^ 4 := by
  funext z
  rw [lvlFn_coeffs isPoly_PS radDeg_PS]
  have hc := coeffs_PS
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h0, h1, h2, h3, h4⟩ := hc
  simp [Finset.sum_range_succ, h0, h1, h2, h3, h4]
  ring

theorem hyps_eS {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    KHypsK eS x Lprin (cSDom x) ∧ ∀ a, ExprK.log a ∈ eS.subterms → (Lprin a x).im = 0 := by
  have hc : ∀ t : ℝ, cval cosE t = (Real.cos t : ℂ) := fun t => by rw [cval_cosE, Complex.ofReal_cos]
  refine khyps_of_subOK subS_ok x (analytic_cosE _) ?_ ?_ logAS_mem ?_
  · rw [hc, Complex.ofReal_re]; exact Real.cos_pos_of_mem_Ioo hx
  · exact Eventually.of_forall fun t => by rw [hc, Complex.ofReal_im]
  · intro a ha
    have := List.all_eq_true.1 nzS_ok _ ha
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with rfl | rfl
    · simp [cval, qK, σC_q]
    · simp [cval, qK, iK, σC_q, σC_ι]

theorem cond_etS {t : ℝ} (ht : t ^ 2 < 1) : ∀ cd ∈ etS.conditions, cd.RealHoldsAt t := by
  have hD : realValAt t (polyH [1, 0, 2, 0, 1]) = (t ^ 2 + 1) ^ 2 := by
    rw [realValAt_polyH]; simp; ring
  have hd : realValAt t (polyH [1, 0, 1]) = t ^ 2 + 1 := by
    rw [realValAt_polyH]; simp; ring
  have hN : realValAt t (polyH [-1, 0, 1]) = 1 - t ^ 2 := by
    rw [realValAt_polyH]; simp; ring
  refine etE_cond condsS_ok (by rw [hD]; positivity) (by rw [hd]; positivity) ?_
  show 0 < realValAt t (polyH [-1, 0, 1]) * (realValAt t (polyH [1, 0, 1]))⁻¹
  rw [hN, hd]
  have : 0 < 1 - t ^ 2 := by linarith
  positivity

/-- **Path test, 2a Hyp** (`Sqrt[Cos[x]]*Sin[x]`, `I = (−π/2, π/2)`: a whole real domain component; stand-ins as
recorded). -/
theorem path_hyp (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eS = some p)
    (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem) (hq : normXY pE = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r)
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) :
    ∃ Y : ℂ → ℂ, HypAlong PS ((fun x => Real.tan (p.q * x / 2)) '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Y ∧
      FormB (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (cvalL Lprin eS) (hypV f Y ∘ tauq p.q)
        (termsX p.q (hypTerms f)) := by
  obtain ⟨p', hp', hq1, het⟩ := toTrig_eS
  rw [hp] at hp'; cases hp'
  have hlit : (nq.q.toHyp s).P = PS := by
    have h := litS_ok
    rw [← het, hpE] at h
    simp [hq] at h
    exact h
  have hhalf : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      (p.q : ℝ) * x / 2 ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
    intro x hx; rw [hq1]; push_cast
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htan : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), Real.tan (p.q * x / 2) ^ 2 < 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hhalf x hx
    have hπ := Real.pi_pos
    have hu : Real.tan (p.q * x / 2) < 1 := by
      rw [← Real.tan_pi_div_four]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h2
    have hl : -1 < Real.tan (p.q * x / 2) := by
      rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h1
    nlinarith
  have := trig_hyp_formB pr pr2 eS p hp pE hpE nq hq s r hr hf isOpen_Ioo isPreconnected_Ioo
    Lprin (fun x => cSDom x) (fun x hx => (hyps_eS hx).1)
    (fun x hx => (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hhalf x hx).1, Real.pi_pos],
      by linarith [(hhalf x hx).2, Real.pi_pos]⟩).ne')
    (fun x hx => by rw [het]; exact cond_etS (htan x hx))
    (fun x hx => by
      rw [hlit, lvlFn_PS]
      beta_reduce
      have : 1 - ((Real.tan (p.q * x / 2) : ℝ) : ℂ) ^ 4 = ((1 - Real.tan (p.q * x / 2) ^ 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_ne_zero]
      have h := htan x hx
      have : Real.tan (p.q * x / 2) ^ 4 < 1 := by nlinarith [sq_nonneg (Real.tan (p.q * x / 2))]
      linarith)
    (fun x hx => (hyps_eS hx).2)
  rwa [hlit] at this

end Risch.Analytic.KernelA6d2Hyp

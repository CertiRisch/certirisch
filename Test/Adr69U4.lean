import Risch.Analytic.RiobooProduceB
import Risch.Analytic.TrigCellQ
import Risch.Analytic.TrigRoutedX

/-!
# ADR 0069 §25 (U4): tests (R2-B, T-I, T-X)

* The untrusted producers' certificates, checked, for the three integrands of §25.1 on every kind of cell:
  - `tan x`, `sec x`: `(−π/2, π/2)` ↔ `t ∈ (−1, 1)` (R2-B, poles at both ends); `(π/2, 3π/2)`, across the chart
    point `π` ↔ `t ∈ (1, ∞)` and `(−∞, −1)` (two R2-H certificates, T-X);
  - `1/(1 + sin x)`: `(−π/2, 3π/2)`, across `π` ↔ `t ∈ (−1, ∞)` and `(−∞, −1)`.
* Controls: an interval containing a pole is refused.
* R2-B's forgeries (§25.5): `b₁ ≥ b₂`; an interior zero (the identity holds, the signs refuse it); a pole at the
  endpoint with `m = 0`; `logArg` by a witness for `−p`.
* Non-vacuity of T-I (`path_tan_cell`): `tan x` on `(−π/2, π/2)` with the principal branch, every geometric hypothesis
  discharged; the route's output and the certificate's acceptance are the recorded stand-ins (`#guard`s here).
-/

open Risch Risch.Build Risch.Analytic Risch.Analytic.A6r Risch.Interval Risch.Trig Risch.Route Risch.M2I
open Risch.Analytic.A5b Risch.Analytic.A6d Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Filter Topology

namespace Risch.Analytic.A6r.TestsU4

abbrev Q := Poly ℚ
def X' : Q := CompPoly.CPolynomial.X
def c' (q : ℚ) : Q := CompPoly.CPolynomial.C q
abbrev EK := ExprK QI
def xK : EK := .x
def iK : EK := .cst ι
def qK (r : ℚ) : EK := .cst ((r : ℚ) : QI)
def sinE : EK := .mul (.add (.exp (.mul iK xK)) (.neg (.exp (.neg (.mul iK xK))))) (.inv (.mul (qK 2) iK))
def cosE : EK := .mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK 2))
def eTan : EK := .mul sinE (.inv cosE)
def eSec : EK := .inv cosE
def eS1 : EK := .inv (.add (qK 1) sinE)
def etOf' (e : EK) : Expr := ((toTrig e).map (·.et)).getD (.rat 0)

def prodQB (e : Expr) (b1 b2 : ℚ) : Option RiobooCertQB :=
  match integrateExpr e with
  | .ran _ _ _ (.integral c _) => checkedQB e c b1 b2
  | _ => none

def prodQH (e : Expr) (b : ℚ) (up : Bool) : Option RiobooCertQH :=
  match integrateExpr e with
  | .ran _ _ _ (.integral c _) => checkedQH e c b up
  | _ => none

/-! ## The certificates, cell by cell -/

#guard ((toTrig eTan).map (·.q)) == some 1 && ((toTrig eSec).map (·.q)) == some 1 &&
  ((toTrig eS1).map (·.q)) == some 1
-- `tan x`
#guard (prodQB (etOf' eTan) (-1) 1).isSome
#guard (prodQH (etOf' eTan) 1 true).isSome && (prodQH (etOf' eTan) (-1) false).isSome
-- `sec x`
#guard (prodQB (etOf' eSec) (-1) 1).isSome
#guard (prodQH (etOf' eSec) 1 true).isSome && (prodQH (etOf' eSec) (-1) false).isSome
-- `1/(1 + sin x)`
#guard (prodQH (etOf' eS1) (-1) true).isSome && (prodQH (etOf' eS1) (-1) false).isSome

/-! ## Controls -/

-- `(−2, 1)` contains the pole `t = −1` of `tan x`'s `e_t`
#guard (prodQB (etOf' eTan) (-2) 1).isNone
-- `(0, ∞)` contains the pole `t = 1`
#guard (prodQH (etOf' eTan) 0 true).isNone

/-! ## R2-B's forgeries (§25.5) -/

-- `b₁ ≥ b₂`: the Möbius part passes for the constant `1`, only `b₁ < b₂` refuses
def w1 : PosWH := ⟨0, ⟨1, []⟩, []⟩
#guard checkPosH (moebP (c' 1) 1 1) 0 true w1
#guard !checkPosB (c' 1) 1 1 w1
#guard checkPosB (c' 1) 0 1 w1

-- an interior zero: `x − 1/2` on `(0, 1)`, `p̃(u) = −1/2 + u/2`: the identity holds with `c = −1/2`, refused by `0 < c`
def wZ : PosWH := ⟨0, ⟨-1/2, []⟩, [(1/2, 1)]⟩
#guard decide (moebP (X' - c' (1/2)) 0 1 =
  X' ^ wZ.m * (c' wZ.w0.c + wsos wZ.w0.sq + X' * wsos wZ.w1))
#guard !checkPosB (X' - c' (1/2)) 0 1 wZ

-- a pole at the endpoint: `x` on `(0, 1)` is `p̃(u) = u` (`m = 1`); with `m = 0` refused
#guard checkPosB X' 0 1 ⟨1, ⟨1, []⟩, []⟩
#guard !checkPosB X' 0 1 ⟨0, ⟨1, []⟩, []⟩

-- `logArg` by a witness for `−p`: `log(−1)` on `(0, 1)` with `neg` and a witness for `1`, refused (`logArg` takes `p`
-- itself); the honest `log 1` is accepted
#guard checkPosB (c' 1) 0 1 w1
#guard !checkCondB (.logArg (.rat (-1))) 0 1 ⟨true, w1⟩
#guard checkCondB (.logArg (.rat 1)) 0 1 ⟨false, w1⟩

/-! ## Non-vacuity of T-I: `tan x` on `(−π/2, π/2)` -/

theorem σC_q (r : ℚ) : σC ((r : ℚ) : QI) = (r : ℂ) := map_ratCast σC r

theorem cval_cosE (z : ℂ) : cval cosE z = Complex.cos z := by
  simp only [cosE, iK, xK, qK, cval, σC_q, σC_ι, Complex.cos]
  rw [show -(Complex.I * z) = -z * Complex.I by ring, mul_comm Complex.I z]
  push_cast
  field_simp

def nzList : List EK := [cosE, qK 2, .mul (qK 2) iK]
theorem sub_ok : eTan.subterms.all (fun s => match s with
    | .exp a => decide (a = .mul iK xK) || decide (a = .neg (.mul iK xK))
    | .log _ => false
    | _ => true) = true := by decide +kernel
theorem nz_ok : eTan.conditions.all (fun c => match c with
    | .nonzero a => decide (a ∈ nzList) | _ => true) = true := by decide +kernel

theorem hyps_tan' {x : ℝ} (hx : Real.cos x ≠ 0) : KHypsK eTan x Lprin (cSDom x) := by
  refine (Risch.Analytic.A6d2.khyps_prin eTan x (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)).1
  · have := List.all_eq_true.1 sub_ok _ ha; simp at this
  · have := List.all_eq_true.1 sub_ok _ ha
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with rfl | rfl
    · exact .inl ⟨1, fun z => by simp [cval, iK, xK, σC_ι]⟩
    · exact .inl ⟨-1, fun z => by simp [cval, iK, xK, σC_ι]⟩
  · have := List.all_eq_true.1 nz_ok _ ha
    simp only [decide_eq_true_eq, nzList, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl
    · rw [cval_cosE, ← Complex.ofReal_cos]; exact_mod_cast hx
    · simp [cval, qK, σC_q]
    · simp [cval, qK, iK, σC_q, σC_ι]

theorem hyps_tan {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    KHypsK eTan x Lprin (cSDom x) := hyps_tan' (Real.cos_pos_of_mem_Ioo hx).ne'

/-- **Path test (T-I, non-vacuity).** For `tan x`'s route output (stand-ins: the dispatch `hr`, `o.n = 0`, `q = 1`,
and the certificate's acceptance, pinned by the `#guard`s above) on `(−π/2, π/2)` with the principal branch: the
cell statement's every geometric hypothesis holds, and its conclusion follows. -/
theorem path_tan_cell (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eTan = some p)
    (hq1 : p.q = 1) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (cert : RiobooCertQB) (hkc : checkRiobooQB p.et c cert = true)
    (hb1 : cert.b1 = -1) (hb2 : cert.b2 = 1) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    (∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL Lprin eTan x).re x) ∧
      ∀ a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ∫ x in a..b, (cvalL Lprin eTan x).re = H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) := by
  have hπ := Real.pi_pos
  have hhalf : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), (p.q : ℝ) * x / 2 ∈ Set.Ioo (-(Real.pi / 4))
      (Real.pi / 4) := fun x hx => by
    rw [hq1]; push_cast; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact trig_cell_boundedQ pr pr2 eTan p hp rc o h c hc hr ho (by rw [hq1]; norm_num) Lprin (fun x => cSDom x)
    isOpen_Ioo Set.ordConnected_Ioo (fun x hx => hyps_tan hx)
    (fun x hx => (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hhalf x hx).1], by linarith [(hhalf x hx).2]⟩).ne')
    cert hkc (fun x hx => by
      rw [hb1, hb2]
      obtain ⟨h1, h2⟩ := hhalf x hx
      constructor
      · push_cast
        rw [← Real.tan_pi_div_four, ← Real.tan_neg]
        exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h1
      · push_cast
        rw [← Real.tan_pi_div_four]
        exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h2)

/-- **Path test (T-X, non-vacuity).** `tan x` on `(π/2, 3π/2)` across the chart point `π` (stand-ins as
`path_tan_cell`, with the half-line certificates on `(1, ∞)` and `(−∞, −1)`): every hypothesis of `trig_chart_cross`
holds, and its conclusion follows. -/
theorem path_tan_cross (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eTan = some p)
    (hq1 : p.q = 1) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (cp cm : RiobooCertQH) (hkp : checkRiobooQH p.et c cp = true)
    (hkm : checkRiobooQH p.et c cm = true) (hup : cp.up = true) (hdn : cm.up = false)
    (hbp : cp.b = 1) (hbm : cm.b = -1) :
    let Hp := realForm c (vFnQ cp.toQ id) (uFnQ c cp.toQ id) (sFnQ c cp.toQ id)
      (fun rs α x => -atanSum (psOfQ c cp.toQ rs α) x)
    let Hm := realForm c (vFnQ cm.toQ id) (uFnQ c cm.toQ id) (sFnQ c cm.toQ id)
      (fun rs α x => -atanSum (psOfQ c cm.toQ rs α) x)
    ∃ Lp Lm, Tendsto Hp atTop (𝓝 Lp) ∧ Tendsto Hm atBot (𝓝 Lm) ∧
      let F := fun x => if x < Real.pi then Hp (Real.tan (p.q * x / 2)) - Lp
        else if x = Real.pi then 0 else Hm (Real.tan (p.q * x / 2)) - Lm
      (∀ x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), HasDerivAt F (cvalL Lprin eTan x).re x) ∧
        ∀ a ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), ∀ b ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2),
          ∫ x in a..b, (cvalL Lprin eTan x).re = F b - F a := by
  have hπ := Real.pi_pos
  have hq : ∀ x : ℝ, (p.q : ℝ) * x / 2 = x / 2 := fun x => by rw [hq1]; push_cast; ring
  refine trig_chart_cross pr pr2 eTan p hp rc o h c hc hr ho (by rw [hq1]; norm_num) Lprin (fun x => cSDom x)
    (by linarith : Real.pi / 2 < Real.pi) (by linarith : Real.pi < 3 * Real.pi / 2)
    (by rw [hq]; exact Real.cos_pi_div_two) (fun x hx hne => ?_) (fun x hx => hyps_tan' ?_)
    cp cm hkp hkm hup hdn (fun x hx => ?_) (fun x hx => ?_)
  · rw [hq]
    intro h0
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h0
    have h1 : (k : ℝ) < 1 / 2 := by nlinarith [hx.2]
    have h2 : (-1 / 2 : ℝ) < k := by nlinarith [hx.1]
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      have : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
      omega
    subst hk0
    apply hne; push_cast at hk; linarith
  · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2])).ne
  · rw [hq, hbp, hup]
    simp only [halfLine, ite_true, Set.mem_Ioi, Rat.cast_one]
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith [hx.2]) (by linarith [hx.1])
  · rw [hq, hbm, hdn]
    simp only [halfLine, Bool.false_eq_true, ite_false, Set.mem_Iio]
    rw [← Real.tan_periodic.sub_eq (x / 2)]
    have : ((-1 : ℚ) : ℝ) = Real.tan (-(Real.pi / 4)) := by rw [Real.tan_neg, Real.tan_pi_div_four]; norm_num
    rw [this]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hx.1]) (by linarith) (by linarith [hx.2])

end Risch.Analytic.A6r.TestsU4

import Risch.Analytic.G0KAlong

/-!
# ADR 0069 §31: tests for the g0k stage

§31.5's controls (each perturbed statement shown false on a concrete instance whose checks pass), §31.11's
counterexample to the unamended G0K-X, and §31.6's probes. The path tests and the `d > 0` headline's false control are
in `Test/Kernel/Adr69G0K.lean`.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e.G0KTest

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Hyp Risch.Build Risch.G0 Risch.G0K Risch.Route Risch.Interval
  Risch.Analytic.A6e Risch.Analytic.Tau Risch.Analytic.Alg Risch.Trig

abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

instance : Fact (¬ IsSquare (2 : ℚ)) := Risch.QF.fact_not_isSquare (by decide +kernel)

/-- With no log terms, `FormB` pins `g` to `V`'s derivative wherever `V` is analytic (as `Test/Adr69Sq.lean`'s). -/
theorem formB_nil_deriv {J : Set ℝ} {g V : ℂ → ℂ} (hB : FormB J g V []) {t : ℝ} (ht : t ∈ J)
    (hVa : AnalyticAt ℂ V t) {d : ℂ} (hd : HasDerivAt (fun s : ℝ => V s) d t) : g t = d := by
  obtain ⟨-, F, hF, hrest⟩ := hB
  have hℓ : ContLogLF [] J (exclLF V [] J) (fun _ _ => 0) := fun i hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨h1, -⟩ := hrest _ hℓ
  have htZ : t ∈ J \ exclLF V [] J := ⟨ht, fun h => by
    rcases h.2 with h | ⟨cu, hcu, -⟩
    · exact h hVa
    · simp at hcu⟩
  have hev := h1 t htZ
  have hanti : ∀ y, antiLF V [] (fun _ _ => 0) y = V y := fun y => by simp [antiLF]
  simp only [hanti] at hev
  have h2 : HasDerivAt (fun y => F y - V y) (g t - d) t := (hF t ht).sub hd
  have h3 : HasDerivAt (fun y => F y - V y) 0 t := (hasDerivAt_const t (F t - V t)).congr_of_eventuallyEq hev
  exact sub_eq_zero.1 (h2.unique h3)

theorem half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem lvlKFn_one' {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (z : ℂ) :
    lvlKFn σ (1 : LvlK k 0) z = 1 := by
  show (CompPoly.CPolynomial.toPoly (1 : Poly k)).eval₂ σ z / (CompPoly.CPolynomial.toPoly (1 : Poly k)).eval₂ σ z = 1
  simp

theorem lvlKFn_zero' {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (z : ℂ) :
    lvlKFn σ (0 : LvlK k 0) z = 0 := by
  show (CompPoly.CPolynomial.toPoly (0 : Poly k)).eval₂ σ z / (CompPoly.CPolynomial.toPoly (1 : Poly k)).eval₂ σ z = 0
  simp

/-- An embedding of `ℚ(√2)`. -/
def σ2 : QF 2 →+* ℂ := (IsAlgClosed.lift : QF 2 →ₐ[ℚ] ℂ).toRingHom

/-! ## Control: G0K-H without `PowAlong`'s radicand clause (false) -/

/-- `y² = x` over `ℚ(√2)`: `X = t²`, `Y = t`, `t = y` (`coord = [0, 1]`), source `y`, `f = t`, `∫ 2t² = (2/3)t³`. -/
def inpY : G0KInput (QF 2) := ⟨2, Lvl.x 0, [0, 1], ⟨[], .y⟩, tt⟩

def vY : RatFn (QF 2) := (show Frac (QF 2) from (cc (⟨2 / 3, 0⟩ : QF 2) * tt ^ 3)).1

def wY : G0KWitness (QF 2) := ⟨tt ^ 2, tt, some ⟨vY, []⟩⟩

def icY : IntegralCert (QF 2) := ⟨vY, []⟩

theorem hcY : checkParamK inpY wY = true := by decide +kernel
theorem hsY : checkSrcK inpY wY = true := by decide +kernel
theorem hiY : checkIntegral (show Frac (QF 2) from gOfK inpY wY).1 icY = true := by decide +kernel

/-- **Control (G0K-H without the radicand clause): false.** With the analytic non-branch `Y = 1` on `(0, 1)` the
source is `1`, `τ = 1`, the log form `V` constant with no log terms, and `FormB` would need `1 = 0`. -/
theorem ctl_g0k_along_without_radicand : ¬ ∀ (inp : G0KInput (QF 2)) (w : G0KWitness (QF 2))
    (_ : checkParamK inp w = true) (_ : checkSrcK inp w = true) (ic : IntegralCert (QF 2))
    (_ : checkIntegral (show Frac (QF 2) from gOfK inp w).1 ic = true) (σ : QF 2 →+* ℂ) (J : Set ℝ),
    IsOpen J → IsPreconnected J → ∀ Y : ℂ → ℂ, (∀ t ∈ J, AnalyticAt ℂ Y t) →
      (∀ t ∈ J, AnalyticAt ℂ (g0kSrcFn inp Y) t) → FormB J (g0kSrcFn inp Y) (g0kV σ inp ic Y) (g0kTerms σ inp ic Y) := by
  intro H
  have hsrc : g0kSrcFn inpY (fun _ => 1) = fun _ => 1 := funext fun z => by simp [g0kSrcFn, inpY, XYExpr.eval]
  have htau : g0kTau σ2 inpY (fun _ => 1) = fun _ => 1 := funext fun z => by
    simp [g0kTau, inpY, lvlKFn_zero', lvlKFn_one']
  have hV : g0kV σ2 inpY icY (fun _ => 1) = fun _ => lvlKFn σ2 (ofRatFnK icY.v) 1 := funext fun z => by
    simp only [g0kV, htau]
  have hT : g0kTerms σ2 inpY icY (fun _ => 1) = [] := by simp [g0kTerms, icY]
  have hB := H inpY wY hcY hsY icY hiY σ2 _ isOpen_Ioo (convex_Ioo (0 : ℝ) 1).isPreconnected (fun _ => 1)
    (fun _ _ => analyticAt_const) (fun t _ => by rw [hsrc]; exact analyticAt_const)
  rw [hsrc, hV, hT] at hB
  have := formB_nil_deriv hB half_mem analyticAt_const (d := 0) (hasDerivAt_const _ _)
  norm_num at this

/-! ## Control: G0K-Z without `checkParamK` (false) -/

theorem lvlFn_x' (z : ℂ) : lvlFn (Lvl.x 0) z = z := by
  rw [Tau.lvlFn_eq, Tau.eRF_x, RatFunc.num_X, RatFunc.denom_X]; simp

/-- `τ ≡ 0` (`coord = [0]`), `X = t`, `f = 1/t`, the certificate `log t` (`checkIntegral` passes; `checkParamK` does
not run). -/
def inpZ : G0KInput (QF 2) := ⟨1, Lvl.x 0, [0], ⟨[], .y⟩, 1 / tt⟩

def wZ : G0KWitness (QF 2) := ⟨tt, tt, none⟩

def icZ : IntegralCert (QF 2) := ⟨(show Frac (QF 2) from (0 : LvlK (QF 2) 0)).1, [(1, CompPoly.CPolynomial.X)]⟩

theorem hiZ : checkIntegral (show Frac (QF 2) from gOfK inpZ wZ).1 icZ = true := by decide +kernel

theorem hcZ_false : checkParamK inpZ wZ = false := by decide +kernel

/-- **Control (G0K-Z without `checkParamK`): false.** Along `Y = id` (a branch of `y¹ = x`) the term `G(τ) = τ = 0` is
identically zero. -/
theorem ctl_g0k_hnz_without_param : ¬ ∀ (inp : G0KInput (QF 2)) (w : G0KWitness (QF 2)) (ic : IntegralCert (QF 2))
    (_ : checkIntegral (show Frac (QF 2) from gOfK inp w).1 ic = true) (σ : QF 2 →+* ℂ) (t : ℂ) (Y : ℂ → ℂ),
    (AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 t, Y z ^ inp.n = lvlFn inp.a z) →
    ∀ cu ∈ g0kTerms σ inp ic Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 := by
  intro H
  have hY : AnalyticAt ℂ (fun z : ℂ => z) 1 ∧ ∀ᶠ z in 𝓝 (1 : ℂ), (fun z : ℂ => z) z ^ inpZ.n = lvlFn inpZ.a z :=
    ⟨analyticAt_id, Eventually.of_forall fun z => by simp [inpZ, lvlFn_x']⟩
  have hmem : ((σ2 1), fun z => lvlKFn σ2 (ofPolyK CompPoly.CPolynomial.X) (g0kTau σ2 inpZ (fun z => z) z)) ∈
      g0kTerms σ2 inpZ icZ (fun z => z) := by simp [g0kTerms, icZ]
  apply (H inpZ wZ icZ hiZ σ2 1 _ hY _ hmem).2
  refine Eventually.of_forall fun z => ?_
  have htau : g0kTau σ2 inpZ (fun z => z) z = 0 := by simp [g0kTau, inpZ, lvlKFn_zero']
  simp only [htau, not_not]
  show (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.X : Poly (QF 2))).eval₂ σ2 0 /
    (CompPoly.CPolynomial.toPoly (1 : Poly (QF 2))).eval₂ σ2 0 = 0
  simp

/-! ## §31.11: the unamended G0K-X is false (`log(x)/√x`) -/

/-- A source expression that is `0` when the generators are read as `0`: a generator, or a product with such a
factor. -/
def zeroAtGen0 : XYExpr → Bool
  | .gen _ => true
  | .mul a b => zeroAtGen0 a || zeroAtGen0 b
  | .neg a => zeroAtGen0 a
  | .pow a k => zeroAtGen0 a && decide (1 ≤ k)
  | _ => false

theorem zeroAtGen0_eval {L : Type*} [Field L] (x y : L) : ∀ v : XYExpr, zeroAtGen0 v = true →
    v.eval x y (fun _ => 0) = 0
  | .gen _, _ => rfl
  | .mul a b, h => by
    simp only [zeroAtGen0, Bool.or_eq_true] at h
    simp only [XYExpr.eval]
    rcases h with h | h
    · rw [zeroAtGen0_eval x y a h, zero_mul]
    · rw [zeroAtGen0_eval x y b h, mul_zero]
  | .neg a, h => by simp only [zeroAtGen0] at h; simp only [XYExpr.eval, zeroAtGen0_eval x y a h, neg_zero]
  | .pow a k, h => by
    simp only [zeroAtGen0, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [XYExpr.eval, zeroAtGen0_eval x y a h.1]
    exact zero_pow (by omega)
  | .x, h | .y, h | .rat _, h | .add _ _, h | .inv _, h => by simp [zeroAtGen0] at h

/-- `log(x)/√x`, as the corpus spells it (`Test/Adr69A6e2.lean`'s `R-log-434`). -/
def eL : Expr := (Expr.mul (Expr.log Expr.x) (Expr.zpow (Expr.exp (Expr.mul (Expr.rat ((1 : ℚ) / 2))
  (Expr.log Expr.x))) (-1 : ℤ)))

/-- `toXY` gives the `.g0` kind, `y² = x`, and a source that is `0` with the generator read as `0` (kernel). -/
theorem toXY_eL : (toXY eL).map (fun p => decide (p.kind = .g0) && decide (p.n = 2) && decide (p.a = Lvl.x 0) &&
    zeroAtGen0 p.src.f) = some true := by decide +kernel

theorem conds_eL : eL.conditions = [.logArg .x, .expArg (.mul (.rat ((1 : ℚ) / 2)) (.log .x)),
    .nonzero (.exp (.mul (.rat ((1 : ℚ) / 2)) (.log .x)))] := by decide +kernel

/-- The offer: `y² = x` over `ℚ(√2)`, `X = t²`, `Y = t`, `t = y` (its `checkParamK` passes; no certificate). -/
def oL : G0KOffer := { d := 2, s := ⟨[0, 1], tt⟩, w := ⟨tt ^ 2, tt, none⟩ }

/-- **§31.11's counterexample: G0K-X without `checkSrcK` is false.** -/
theorem ctl_bridge_without_src : ¬ ∀ (e : Expr) (p : XYProblem) (_ : toXY e = some p) (_ : p.kind = .g0)
    (o : G0KOffer) {w : G0KWitness (QF o.d)} (_ : checkParamK (p.toG0K o.s) w = true) (σ : QF o.d →+* ℂ),
    SibG0K σ (p.toG0K o.s) e := by
  intro H
  obtain ⟨p, hp⟩ : ∃ p, toXY eL = some p := by
    rcases h : toXY eL with _ | p
    · have h0 := toXY_eL; rw [h] at h0; simp at h0
    · exact ⟨p, rfl⟩
  have hfacts := toXY_eL
  rw [hp] at hfacts
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hfacts
  obtain ⟨⟨⟨hk, hn⟩, ha⟩, hz⟩ := hfacts
  have hc : checkParamK (p.toG0K oL.s) oL.w = true := by
    have h1 : p.toG0K oL.s = { inpY with src := ⟨[], p.src.f⟩ } := by
      simp only [XYProblem.toG0K, inpY, oL, hn, ha]
    rw [h1]; exact hcY
  have hsib : SibG0K σ2 (p.toG0K oL.s) eL := H eL p hp hk oL hc σ2
  -- read it at the real point `2`
  have hcond : ∀ cd ∈ eL.conditions, cd.RealHoldsAt (2 : ℝ) := by
    rw [conds_eL]
    intro cd hcd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl | rfl
    · simp [Expr.Cond.RealHoldsAt, realValAt]
    · trivial
    · simp only [Expr.Cond.RealHoldsAt, realValAt]; exact (Real.exp_pos _).ne'
  obtain ⟨hA, hval, hdef, hge⟩ := real_facts eL hcond
  obtain ⟨hFs, hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := valField_germ eL (2 : ℝ) (cSDom 2).toExpLog hdef
  let _ := restrictDifferential (valField ℂ (cSDom 2).toExpLog (Analytic.X ((2 : ℝ) : ℂ)) eL) hFs
  obtain ⟨K', hK', R, -, hsrcv, -⟩ := hsib hcF hCF _ _ hXF hgenF hdefF
  let _ := restrictDifferential K' hK'
  -- the source's value is `0` (the generator read as `0`), so `e`'s germ is `0`
  have h0 : R.srcVal (p.toG0K oL.s).src.f = 0 := zeroAtGen0_eval _ _ _ hz
  have he0 : eL.eval (cSDom 2).toExpLog (Analytic.X ((2 : ℝ) : ℂ)) = 0 := by
    rw [← (congrArg Subtype.val hsrcv).trans hevF]
    have h0' : ((R.srcVal (p.toG0K oL.s).src.f : K') : valField ℂ (cSDom 2).toExpLog (Analytic.X ((2 : ℝ) : ℂ)) eL) = 0 := by
      rw [h0]; rfl
    exact (congrArg Subtype.val h0').trans rfl
  rw [he0] at hge
  have hev := hge.eventuallyEq GermOf.zero
  have h1 : Tendsto (cval (toK eL)) (𝓝[≠] ((2 : ℝ) : ℂ)) (𝓝 (cval (toK eL) ((2 : ℝ) : ℂ))) :=
    hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (cval (toK eL)) (𝓝[≠] ((2 : ℝ) : ℂ)) (𝓝 0) := tendsto_const_nhds.congr' hev.symm
  have h3 := tendsto_nhds_unique h1 h2
  rw [hval] at h3
  have h4 : realValAt 2 eL = 0 := by exact_mod_cast h3
  simp only [eL, realValAt] at h4
  rcases mul_eq_zero.1 h4 with h | h
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' h
  · exact zpow_ne_zero _ (Real.exp_ne_zero _) h

/-! ## Probes (§31.6) -/

/-- A radicand identically zero (`y² = 0`), with the nearest parametrization data: refused (`coord(X, Y) = Y = 0`, not
`t`). -/
theorem probe_zero_radicand : checkParamK (⟨2, 0, [0, 1], ⟨[], .y⟩, tt⟩ : G0KInput (QF 2)) ⟨tt ^ 2, 0, none⟩ = false := by
  decide +kernel

/-- A perfect square (`y² = x²`): `X = t`, `Y = t` has degree `1 ≠ n`; `X = t²`, `Y = t²` has `coord(X, Y) = t² ≠ t`.
Both refused. -/
theorem probe_square_radicand :
    checkParamK (⟨2, Lvl.x 0 ^ 2, [0, 1], ⟨[], .y⟩, tt⟩ : G0KInput (QF 2)) ⟨tt, tt, none⟩ = false ∧
      checkParamK (⟨2, Lvl.x 0 ^ 2, [0, 1], ⟨[], .y⟩, tt⟩ : G0KInput (QF 2)) ⟨tt ^ 2, tt ^ 2, none⟩ = false := by
  constructor <;> decide +kernel

/-- **Repeated roots.** The nodal cubic `y² = (x − 1)²(x + 1)`: `X = t² − 1`, `Y = t(t² − 2)`, `t = y/(x − 1)`; accepted
(genus 0), with `∫ y dx = (2/5)t⁵ − (4/3)t³`. -/
def aN : Lvl 0 := (Lvl.x 0 - 1) ^ 2 * (Lvl.x 0 + 1)

def inpN : G0KInput (QF 2) := ⟨2, aN, [0, 1 / (tt - 1)], ⟨[], .y⟩, tt ^ 3 - 2 * tt⟩

def icN : IntegralCert (QF 2) :=
  ⟨(show Frac (QF 2) from (cc (⟨2 / 5, 0⟩ : QF 2) * tt ^ 5 - cc (⟨4 / 3, 0⟩ : QF 2) * tt ^ 3)).1, []⟩

def wN : G0KWitness (QF 2) := ⟨tt ^ 2 - 1, tt ^ 3 - 2 * tt, some icN⟩

theorem hcN : checkParamK inpN wN = true := by decide +kernel
theorem hsN : checkSrcK inpN wN = true := by decide +kernel
theorem hiN : checkIntegral (show Frac (QF 2) from gOfK inpN wN).1 icN = true := by decide +kernel

theorem lvlFn_aN (z : ℂ) : lvlFn aN z = (z - 1) ^ 2 * (z + 1) := by
  have h : Tau.eRF aN = algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1)) := by
    simp [aN, Tau.eRF_x]
  rw [Tau.lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

/-- The principal branch of `√((x − 1)²(x + 1))` on `(−1, 1)` (where the radicand is positive). -/
def YN : ℂ → ℂ := fun z => Complex.exp (Complex.log ((z - 1) ^ 2 * (z + 1)) / 2)

theorem slitN {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ((t : ℂ) - 1) ^ 2 * ((t : ℂ) + 1) ∈ Complex.slitPlane := by
  have : ((t : ℂ) - 1) ^ 2 * ((t : ℂ) + 1) = (((t - 1) ^ 2 * (t + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  refine Complex.ofReal_mem_slitPlane.2 (mul_pos (by nlinarith [ht.2]) (by linarith [ht.1]))

theorem powAlong_N : PowAlong 2 aN (Set.Ioo (-1) 1) YN := by
  intro t ht
  have hW : AnalyticAt ℂ (fun z : ℂ => (z - 1) ^ 2 * (z + 1)) t := by fun_prop
  refine ⟨((hW.clog (slitN ht)).div_const).cexp, ?_⟩
  filter_upwards [hW.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (slitN ht))] with z hz
  rw [lvlFn_aN, YN, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log ((z - 1) ^ 2 * (z + 1)) / 2) =
    Complex.log ((z - 1) ^ 2 * (z + 1)) by push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

/-- **Probe (repeated roots).** G0K-H on `(−1, 1)` for the nodal cubic, every hypothesis discharged. (On `(1, ∞)` too;
the radicand hypothesis of the e-level headlines excludes `x = 1` although the branch `(x − 1)√(x + 1)` is analytic
there: known debt 54's companion.) -/
theorem probe_nodal : FormB (Set.Ioo (-1) 1) (g0kSrcFn inpN YN) (g0kV σ2 inpN icN YN) (g0kTerms σ2 inpN icN YN) :=
  g0k_along hcN hsN hiN σ2 isOpen_Ioo (convex_Ioo _ _).isPreconnected powAlong_N fun t ht => by
    have hs : g0kSrcFn inpN YN = YN := funext fun z => by simp [g0kSrcFn, inpN, XYExpr.eval]
    rw [hs]; exact (powAlong_N t ht).1

/-- **Zero-length interval.** -/
theorem g0kEAlong_empty {k : Type} [Field k] [DecidableEq k] [CharZero k] (inp : G0KInput k) (e : Expr) :
    G0KEAlong inp e ∅ :=
  ⟨0, fun _ ht => ht.elim, fun _ ht => ht.elim⟩

/-! ## Trivial-witness controls -/

def isRefusedK {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : G0KInput K} : G0KResult i → Bool
  | .refused _ => true
  | _ => false

-- No certificate, and the all-zero certificate for a nonzero `g`: refused.
#guard isRefusedK (rischG0K (fun _ => some ⟨tt ^ 2, tt, none⟩) inpY)
#guard isRefusedK (rischG0K (fun _ => some ⟨tt ^ 2, tt, some ⟨(show Frac (QF 2) from (0 : LvlK (QF 2) 0)).1, []⟩⟩) inpY)
-- The honest certificate is accepted.
#guard !isRefusedK (rischG0K (fun _ => some wY) inpY)
-- **The mutation `checkIntegral := true`**: the parametrization and source checks alone pass the all-zero certificate;
-- `checkIntegral` is what refuses it (so the refusal `#guard` above fails under the mutation).
#guard checkParamK inpY ⟨tt ^ 2, tt, none⟩ && checkSrcK inpY ⟨tt ^ 2, tt, none⟩
#guard !checkIntegral (show Frac (QF 2) from gOfK inpY ⟨tt ^ 2, tt, none⟩).1 ⟨(show Frac (QF 2) from (0 : LvlK (QF 2) 0)).1, []⟩

/-! ## The overlap probe (§31.6): G0K and `.g0` agree on `1/√(1 − x²)`

`.g0` answers `1/√(1−x²)` with the ℚ-parametrization (A6e-2; its side is `probe_k1_g0` in
`Test/Kernel/Adr69SqK1.lean`). G0K is run on the same integrand directly over `ℚ(i)`, with the route producer's
parametrization `x = −2t/(t² + 1)`, `y = (1 − t²)/(1 + t²)`, `t = (y − 1)/x`, `g = −2/(1 + t²)`, and the log part
`i·log(t − i) − i·log(t + i)`. The two answers' real parts differ by a constant on `(−1, 1)`. -/

instance : Fact (¬ IsSquare ((-1) : ℚ)) := Risch.QF.fact_not_isSquare (by decide +kernel)

def iK : QF (-1) := ⟨0, 1⟩

def ttI : LvlK (QF (-1)) 0 := LvlK.x 0
def ccI (q : QF (-1)) : LvlK (QF (-1)) 0 := LvlK.const q

def P1 : Lvl 0 := (-1 : Lvl 0) * Lvl.x 0 ^ 2 + 1

def inpK : G0KInput (QF (-1)) :=
  ⟨2, P1, [-1 / ttI, 1 / ttI], ⟨[], .inv .y⟩, (1 + ttI ^ 2) / (1 - ttI ^ 2)⟩

def icK : IntegralCert (QF (-1)) :=
  ⟨(show Frac (QF (-1)) from (0 : LvlK (QF (-1)) 0)).1,
    [(iK, CompPoly.CPolynomial.C 1 * CompPoly.CPolynomial.X + CompPoly.CPolynomial.C (-iK)),
     (-iK, CompPoly.CPolynomial.C 1 * CompPoly.CPolynomial.X + CompPoly.CPolynomial.C iK)]⟩

def wK : G0KWitness (QF (-1)) := ⟨-2 * ttI / (ttI ^ 2 + 1), (1 - ttI ^ 2) / (1 + ttI ^ 2), some icK⟩

theorem hcK : checkParamK inpK wK = true := by decide +kernel
theorem hsK : checkSrcK inpK wK = true := by decide +kernel
theorem hiK : checkIntegral (show Frac (QF (-1)) from gOfK inpK wK).1 icK = true := by decide +kernel

/-- An embedding of `ℚ(i)` (G0K-H holds for every one). -/
noncomputable def σI : QF (-1) →+* ℂ := (IsAlgClosed.lift : QF (-1) →ₐ[ℚ] ℂ).toRingHom

theorem lvlFn_P1 (z : ℂ) : lvlFn P1 z = 1 - z ^ 2 := by
  have h : Tau.eRF P1 = algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - Polynomial.X ^ 2) := by
    simp only [P1, map_add, map_mul, map_neg, map_one, map_pow, Tau.eRF_x, map_sub, RatFunc.algebraMap_X]
    ring
  rw [Tau.lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

/-- The principal branch of `√(1 − z²)`. -/
def Y1 : ℂ → ℂ := fun z => Complex.exp (Complex.log (1 - z ^ 2) / 2)

theorem slit1 {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : (1 - (t : ℂ) ^ 2) ∈ Complex.slitPlane := by
  have : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  exact Complex.ofReal_mem_slitPlane.2 (by nlinarith [ht.1, ht.2])

theorem powAlong_Y1 : PowAlong 2 P1 (Set.Ioo (-1) 1) Y1 := by
  intro t ht
  have hW : AnalyticAt ℂ (fun z : ℂ => 1 - z ^ 2) t := by fun_prop
  refine ⟨((hW.clog (slit1 ht)).div_const).cexp, ?_⟩
  filter_upwards [hW.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (slit1 ht))] with z hz
  rw [lvlFn_P1, Y1, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (1 - z ^ 2) / 2) =
    Complex.log (1 - z ^ 2) by push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

theorem src_K : g0kSrcFn inpK Y1 = fun z => (Y1 z)⁻¹ := funext fun z => by simp [g0kSrcFn, inpK, XYExpr.eval]

/-- **The G0K side** (G0K-H on `(−1, 1)`, every hypothesis discharged). -/
theorem probe_overlap_g0k :
    FormB (Set.Ioo (-1) 1) (g0kSrcFn inpK Y1) (g0kV σI inpK icK Y1) (g0kTerms σI inpK icK Y1) :=
  g0k_along hcK hsK hiK σI isOpen_Ioo (convex_Ioo _ _).isPreconnected powAlong_Y1 fun t ht => by
    rw [src_K]; exact (powAlong_Y1 t ht).1.inv (Complex.exp_ne_zero _)

/-- `1/√(1−x²)`, as `expcorpus xy` spells it (`Test/Kernel/Adr69SqK1.lean`'s `e1`). -/
def e1 : Expr := (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 2))
  (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.rat ((1 : ℚ) / 1))
    (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) (Risch.Build.Expr.zpow Risch.Build.Expr.x (2 : ℤ)))))))

theorem conds_e1 : e1.conditions = [.logArg (.add (.rat ((1 : ℚ) / 1))
    (.mul (.rat ((-1 : ℚ) / 1)) (.zpow .x 2))), .expArg (.mul (.rat ((-1 : ℚ) / 2)) (.log (.add (.rat ((1 : ℚ) / 1))
    (.mul (.rat ((-1 : ℚ) / 1)) (.zpow .x 2)))))] := by decide +kernel

theorem hcond_e1 {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ∀ cd ∈ e1.conditions, cd.RealHoldsAt t := by
  rw [conds_e1]
  intro cd hcd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl
  · simp only [Expr.Cond.RealHoldsAt, realValAt]
    push_cast
    norm_num
    exact abs_lt.2 ⟨ht.1, ht.2⟩
  · trivial

theorem src_eq_cval {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (g0kSrcFn inpK Y1 t).re = (cval (toK e1) t).re := by
  rw [(real_facts e1 (hcond_e1 ht)).2.1, src_K]
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  simp only [Y1, h1, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, ← Complex.ofReal_inv, Complex.ofReal_re]
  simp only [e1, realValAt]
  rw [← Real.exp_neg]
  congr 1
  push_cast
  norm_num
  rw [← sub_eq_add_neg]
  ring

/-- **The probe.** For any antiderivative `F` of G0K's integrand and any real antiderivative `G` of `.g0`'s real
integrand on `(−1, 1)` (`probe_k1_g0` gives one), `Re F − G` is constant there. -/
theorem probe_overlap_agree (F : ℝ → ℂ) (hF : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (g0kSrcFn inpK Y1 t) t)
    (G : ℝ → ℝ) (hG : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G (cval (toK e1) t).re t) :
    ∃ C, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (F t).re - G t = C := by
  refine isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (f := fun t => (F t).re - G t) (fun t ht => ?_) (fun t ht => ?_)
  all_goals
    have h := (Complex.reCLM.hasFDerivAt (x := F t)).comp_hasDerivAt t (hF t ht)
    rw [show Complex.reCLM (g0kSrcFn inpK Y1 t) = (cval (toK e1) t).re from src_eq_cval ht] at h
    have h' := h.sub (hG t ht)
  · exact h'.differentiableAt.differentiableWithinAt
  · exact h'.deriv.trans (sub_self _)

/-- The probe is not vacuous: G0K's form gives an antiderivative `F`. -/
theorem probe_overlap_nonvac : ∃ F : ℝ → ℂ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (g0kSrcFn inpK Y1 t) t :=
  let ⟨_, F, hF, _⟩ := probe_overlap_g0k
  ⟨F, hF⟩

end Risch.Analytic.A6e.G0KTest

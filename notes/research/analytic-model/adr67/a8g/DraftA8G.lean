import Risch.AlgC.M2.RB.Answer
import Risch.Analytic.Elementary
import Risch.Analytic.Antideriv
import Risch.AlgC.M1.RunNEMain
import Risch.AlgC.M2.RB.Run2Total
import Risch.AlgC.M3.CompleteM3
import Risch.AlgC.M4.P8.CompleteM4

/-!
# ADR 0067, stage A8-R (draft): a concrete realization of the curve in the germ field

For an algebraic input `inp` (a curve `f(x, y) = 0`, monic in `y`) and a germ `Y ∈ M z₀` with
`f(z, Y) = 0` (a **branch** of `y` at `z₀`, D-Br), the intermediate field `K = ℂ(z, Y) ⊆ M z₀` is closed
under `d/dz`, its constants are `ℂ`, and `(z, Y)` is an `AlgReal inp ℂ K` (D-GR `germReal`). No validity
hypothesis is needed: `Y′ ∈ K` comes from `Y`'s minimal polynomial over `ℂ(z)`, separable in
characteristic 0.
-/

open Polynomial
open scoped Differential

noncomputable section

namespace Risch.Analytic.A8

open Risch Risch.Analytic Risch.AlgC Risch.GC

variable (z₀ : ℂ)

/-! ## D-Br: branches of `y` at `z₀` -/

/-- `f(z, Y)` in the germ field: the curve's polynomial with `x ↦ z`, `y ↦ Y` (the expression of
`AlgReal.curve`, read in `M z₀`). -/
def curveEval (C : Curve) (Y : M z₀) : M z₀ :=
  C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (M z₀)) (X z₀)) Y

/-- **D-Br (for sign-off).** `Y` is a **branch** of `y` at `z₀`: a meromorphic germ with `f(z, Y) = 0`. -/
def CurveBranch (inp : AlgInput) (Y : M z₀) : Prop := curveEval z₀ inp.C Y = 0

/-- `ℂ(z, Y)` inside the germ field. -/
def branchField (Y : M z₀) : IntermediateField ℂ (M z₀) :=
  IntermediateField.adjoin ℂ (Set.range ![X z₀, Y])

theorem X_mem_branch (Y : M z₀) : X z₀ ∈ branchField z₀ Y :=
  IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩

theorem Y_mem_branch (Y : M z₀) : Y ∈ branchField z₀ Y :=
  IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩

/-! ## `ℂ(z)` is closed under `′`, and `Y` is integral over it -/

theorem X_mem_ratZ : X z₀ ∈ ratZ z₀ := IntermediateField.subset_adjoin _ _ rfl

theorem ratZ_closed : ∀ x ∈ ratZ z₀, x′ ∈ ratZ z₀ :=
  adjoin_closed_C (z₀ := z₀) {X z₀} (by
    rintro s rfl
    rw [X_deriv]
    exact one_mem _)

theorem ratZ_le_branch (Y : M z₀) : ratZ z₀ ≤ branchField z₀ Y :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ rfl; exact X_mem_branch z₀ Y)

/-- The curve's polynomial over `ℂ(z)`. -/
def curveZ (C : Curve) : (ratZ z₀)[X] :=
  C.toPoly.map (Polynomial.eval₂RingHom (algebraMap ℚ (ratZ z₀)) ⟨X z₀, X_mem_ratZ z₀⟩)

theorem curveZ_monic (C : Curve) : (curveZ z₀ C).Monic :=
  (Risch.GC.toPoly_monic C).map _

theorem comp_eval₂RingHom :
    (algebraMap (ratZ z₀) (M z₀)).comp
        (Polynomial.eval₂RingHom (algebraMap ℚ (ratZ z₀)) ⟨X z₀, X_mem_ratZ z₀⟩) =
      Polynomial.eval₂RingHom (algebraMap ℚ (M z₀)) (X z₀) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    exact congrFun (congrArg DFunLike.coe (Subsingleton.elim ((algebraMap (ratZ z₀) (M z₀)).comp
      (algebraMap ℚ (ratZ z₀))) (algebraMap ℚ (M z₀)))) a
  · simp

theorem aeval_curveZ (C : Curve) (Y : M z₀) : aeval Y (curveZ z₀ C) = curveEval z₀ C Y := by
  rw [aeval_def, curveZ, eval₂_map, comp_eval₂RingHom, curveEval]

theorem isIntegral_branch {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    IsIntegral (ratZ z₀) Y :=
  ⟨curveZ z₀ inp.C, curveZ_monic z₀ inp.C, by rw [← aeval_def, aeval_curveZ]; exact hY⟩

/-! ## `Y′ ∈ ℂ(z, Y)` -/

theorem eval_mem {K : IntermediateField ℂ (M z₀)} (q : (M z₀)[X]) (hq : ∀ i, q.coeff i ∈ K)
    {y : M z₀} (hy : y ∈ K) : q.eval y ∈ K := by
  rw [eval_eq_sum, Polynomial.sum_def]
  exact sum_mem fun i _ => mul_mem (hq i) (pow_mem hy i)

theorem deriv_branch_mem {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    Y′ ∈ branchField z₀ Y := by
  set F := ratZ z₀
  set K := branchField z₀ Y
  have hint := isIntegral_branch z₀ hY
  have hsep : (minpoly F Y).Separable := (minpoly.irreducible hint).separable
  set mM : (M z₀)[X] := (minpoly F Y).map (algebraMap F (M z₀))
  have h0 : mM.eval Y = 0 := by
    rw [eval_map, ← aeval_def]; exact minpoly.aeval F Y
  have hd := Differential.deriv_aeval_eq (A := M z₀) (R := M z₀) Y mM
  simp only [coe_aeval_eq_eval, h0, Derivation.map_zero] at hd
  have hne : (derivative mM).eval Y ≠ 0 := by
    rw [derivative_map, eval_map, ← aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F Y)
  have hY' : Y′ = -(Differential.mapCoeffs mM).eval Y / (derivative mM).eval Y := by
    rw [eq_div_iff hne]
    linear_combination -hd
  have hYK : Y ∈ K := Y_mem_branch z₀ Y
  have hFK : ∀ a : F, (a : M z₀) ∈ K := fun a => ratZ_le_branch z₀ Y a.2
  rw [hY']
  refine div_mem (neg_mem (eval_mem z₀ _ (fun i => ?_) hYK)) (eval_mem z₀ _ (fun i => ?_) hYK)
  · rw [Differential.coeff_mapCoeffs, coeff_map]
    exact ratZ_le_branch z₀ Y (ratZ_closed z₀ _ (minpoly F Y |>.coeff i).2)
  · rw [coeff_derivative, coeff_map]
    exact mul_mem (hFK _) (add_mem (natCast_mem K i) (one_mem K))

/-- **`ℂ(z, Y)` is closed under `′`.** -/
theorem branch_closed {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    ∀ x ∈ branchField z₀ Y, x′ ∈ branchField z₀ Y :=
  adjoin_closed_C (z₀ := z₀) _ (by
    rintro s ⟨i, rfl⟩
    fin_cases i
    · show (X z₀)′ ∈ _
      rw [X_deriv]; exact one_mem _
    · exact deriv_branch_mem z₀ hY)

/-! ## D-GR: the realization -/

/-- The restricted derivation on `ℂ(z, Y)`. -/
@[instance_reducible] def branchDiff {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    Differential (branchField z₀ Y) :=
  restrictDifferential _ (branch_closed z₀ hY)

theorem eval₂_coe (K : IntermediateField ℂ (M z₀)) (C : Curve) (x y : K) :
    ((C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y : K) : M z₀) =
      C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (M z₀)) (x : M z₀)) (y : M z₀) := by
  have h := Polynomial.hom_eval₂ C.toPoly (Polynomial.eval₂RingHom (algebraMap ℚ K) x)
    (K.val : K →+* M z₀) y
  refine h.trans ?_
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    exact congrFun (congrArg DFunLike.coe (Subsingleton.elim ((K.val : K →+* M z₀).comp
      (algebraMap ℚ K)) (algebraMap ℚ (M z₀)))) a
  · simp

/-- **D-GR (for sign-off): the realization `ℂ(z, Y)`.** For any algebraic input and any branch `Y`
of `y` at `z₀`: `x = z`, `y = Y` in `K = ℂ(z, Y) ⊆ M z₀` with the restricted derivation is an
`AlgReal inp ℂ K`. -/
def germReal (inp : AlgInput) (Y : M z₀) (hY : CurveBranch z₀ inp Y) :
    letI := branchDiff z₀ hY
    AlgReal inp ℂ (branchField z₀ Y) :=
  letI := branchDiff z₀ hY
  { x := ⟨X z₀, X_mem_branch z₀ Y⟩
    y := ⟨Y, Y_mem_branch z₀ Y⟩
    x_deriv := Subtype.ext (X_deriv z₀)
    curve := Subtype.ext (by rw [eval₂_coe]; exact hY)
    const := fun c => Subtype.ext (const_deriv z₀ c)
    constants := fun y hy => by
      obtain ⟨c, hc⟩ := constants z₀ (y : M z₀) (congrArg Subtype.val hy)
      exact ⟨c, Subtype.ext hc⟩
    gen := by
      have h := adjoin_range_eq_top (F := ℂ) ![X z₀, Y]
        ![⟨X z₀, X_mem_branch z₀ Y⟩, ⟨Y, Y_mem_branch z₀ Y⟩] (fun i => by fin_cases i <;> rfl)
      refine Eq.trans (congrArg (IntermediateField.adjoin ℂ) ?_) h
      simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
      rfl }


/-- `germReal`'s constants are exactly `ℂ`. -/
theorem germReal_constants (inp : AlgInput) (Y : M z₀) (hY : CurveBranch z₀ inp Y) :
    letI := branchDiff z₀ hY
    ∀ w : branchField z₀ Y, w′ = 0 → w ∈ (algebraMap ℂ (branchField z₀ Y)).range :=
  letI := branchDiff z₀ hY
  (germReal z₀ inp Y hY).constants

/-- `germReal`'s field is generated by `x = z` and `y = Y`. -/
theorem germReal_gen (inp : AlgInput) (Y : M z₀) (hY : CurveBranch z₀ inp Y) :
    letI := branchDiff z₀ hY
    IntermediateField.adjoin ℂ {(germReal z₀ inp Y hY).x, (germReal z₀ inp Y hY).y} = ⊤ :=
  letI := branchDiff z₀ hY
  (germReal z₀ inp Y hY).gen

/-! ## Every germ is the germ of a function -/

theorem exists_mk (a : M z₀) : ∃ (f : ℂ → ℂ) (hf : MeromorphicAt f z₀), a = mk z₀ f hf := by
  obtain ⟨g, hg⟩ := a
  induction g using Filter.Germ.inductionOn with
  | h f => exact ⟨f, hg, rfl⟩

/-! ## A8-NV-R: a concrete branch, and the realization on milestones 1–4 -/

theorem toPoly_ofList (cs : List ℚ) : CompPoly.CPolynomial.toPoly (ofList cs) =
    ∑ i ∈ Finset.range cs.length, Polynomial.C (cs.getD i 0) * Polynomial.X ^ i := by
  rw [← CompPoly.CPolynomial.ringEquiv_apply, ofList, map_list_sum, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, map_mul, map_pow, CompPoly.CPolynomial.ringEquiv_apply,
    Risch.NumField.toPoly_pC, Risch.AlgC.M1.toPoly_pX]

/-- `y² = x³ + 1` (milestone 1's statement check's `C3`). -/
def C3 : Curve := ⟨2, [ofList [-1, 0, 0, -1], 0]⟩

/-- `∫ dx/y` on `C3` (`notElementary` in every milestone's run). -/
def inpN : AlgInput := ⟨C3, [0, 1], ofList [1, 0, 0, 1]⟩

/-- `(y)′ = 3x²y/(2(x³ + 1))` on `C3` (an `integral`). -/
def inpI : AlgInput := ⟨C3, [0, ofList [0, 0, 3]], ofList [2, 0, 0, 2]⟩

theorem curveEval_C3 (z₀ : ℂ) (Y : M z₀) : curveEval z₀ C3 Y = Y ^ 2 - (1 + X z₀ ^ 3) := by
  simp only [curveEval, C3, Curve.toPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_cons_zero, List.getD_cons_succ, toPoly_ofList, List.length_cons, List.length_nil,
    eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, pow_zero, mul_one, pow_one]
  simp
  ring

/-- The branch `Y = exp(½ log(1 + z³))` at `0`. -/
theorem y3_analytic : AnalyticAt ℂ (fun z : ℂ => Complex.exp (Complex.log (1 + z ^ 3) / 2)) 0 := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => 1 + z ^ 3) 0 := by fun_prop
  have hs : (fun z : ℂ => 1 + z ^ 3) 0 ∈ Complex.slitPlane := by simp
  exact ((h1.clog hs).div_const (c := (2 : ℂ))).cexp

def Y3 : M (0 : ℂ) := mk (0 : ℂ) _ y3_analytic.meromorphicAt

theorem Y3_branch (inp : AlgInput) (hC : inp.C = C3) : CurveBranch (0 : ℂ) inp Y3 := by
  rw [CurveBranch, hC, curveEval_C3, Y3, X, mk_pow, mk_pow, sub_eq_zero]
  have h1 : (1 : M (0 : ℂ)) = mk (0 : ℂ) (fun _ => 1) (MeromorphicAt.const 1 0) := rfl
  rw [h1, mk_add, mk_eq_mk]
  filter_upwards [((show AnalyticAt ℂ (fun z : ℂ => 1 + z ^ 3) 0 by fun_prop).continuousAt.eventually_ne
    (by simp : (1 : ℂ) + 0 ^ 3 ≠ 0)).filter_mono nhdsWithin_le_nhds] with z hz
  simp only [Pi.pow_apply, Pi.add_apply, id]
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (1 + z ^ 3) / 2) =
    Complex.log (1 + z ^ 3) by push_cast; ring, Complex.exp_log hz]

/-- **A8-NV-R (non-vacuity of the realization).** `C3` has a realization over `ℂ` (with `L` a field of
germs), for each of the two inputs. -/
theorem realization_exists (inp : AlgInput) (hC : inp.C = C3) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) :=
  letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
  ⟨branchField (0 : ℂ) Y3, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)⟩⟩

/-- **A8-NV-M1..M4: each milestone's soundness, at the concrete realization.** -/
theorem sound_M1 (inp : AlgInput) (hC : inp.C = C3) :
    letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
    (Risch.AlgC.M1.integrateM1 inp).Holds (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)) :=
  letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
  Risch.AlgC.M1.completeOn_M1.sound inp ℂ _ (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC))

theorem sound_M2 (inp : AlgInput) (hC : inp.C = C3) :
    letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
    (Risch.AlgC.M2.integrateM2 inp).Holds (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)) :=
  letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
  Risch.AlgC.M2.completeOn_M2.sound inp ℂ _ (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC))

theorem sound_M3 (inp : AlgInput) (hC : inp.C = C3) :
    letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
    (Risch.AlgC.M3.integrateM3 inp).Holds (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)) :=
  letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
  Risch.AlgC.M3.completeOn_M3.sound inp ℂ _ (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC))

theorem sound_M4 (inp : AlgInput) (hC : inp.C = C3) :
    letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
    (Risch.AlgC.M4.P8.integrateM4 inp).Holds (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)) :=
  letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
  Risch.AlgC.M4.P8.completeOn_M4.sound inp ℂ _ (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC))

/-! ## Control: no branch at a ramified point -/

/-- `y² = x`. -/
def Csq : Curve := ⟨2, [ofList [0, -1], 0]⟩

/-- **A8-B⁻ (control).** `y² = x` has no branch at `0`: a germ with `Y² = z` would have order
`1/2`. -/
theorem no_branch_sq (inp : AlgInput) (hC : inp.C = Csq) (Y : M (0 : ℂ)) : ¬ CurveBranch (0 : ℂ) inp Y := by
  intro hY
  have hE : curveEval (0 : ℂ) Csq Y = Y ^ 2 - X (0 : ℂ) := by
    simp only [curveEval, Csq, Curve.toPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      List.getD_cons_zero, List.getD_cons_succ, toPoly_ofList, List.length_cons, List.length_nil,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, pow_zero, mul_one, pow_one]
    simp
    ring
  rw [CurveBranch, hC, hE, sub_eq_zero] at hY
  obtain ⟨f, hf, rfl⟩ := exists_mk (0 : ℂ) Y
  rw [X, mk_pow, mk_eq_mk] at hY
  have h1 : meromorphicOrderAt (f ^ 2) (0 : ℂ) = meromorphicOrderAt (id : ℂ → ℂ) (0 : ℂ) :=
    meromorphicOrderAt_congr hY
  rw [meromorphicOrderAt_pow hf] at h1
  have hid : meromorphicOrderAt (id : ℂ → ℂ) (0 : ℂ) = ((1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (MeromorphicAt.id (0 : ℂ))]
    exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun z => by simp⟩
  rw [hid] at h1
  cases h : meromorphicOrderAt f (0 : ℂ) with
  | top => rw [h] at h1; exact absurd h1 (by decide)
  | coe k =>
    rw [h] at h1
    have h2 : (((2 : ℤ) * k : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) := by push_cast; exact h1
    have : (2 : ℤ) * k = 1 := WithTop.coe_eq_coe.1 h2
    omega

end Risch.Analytic.A8

/-! # ADR 0067, stage A8-G (draft): the germ reading of `AlgResult2` -/

namespace Risch.Analytic.A8

open Risch Risch.Analytic Risch.AlgC Risch.AlgC.M2 Risch.GC Risch.GCInt
open scoped Differential

section Reading

variable {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y)

/-- An answer's element `e` at a root `ρ` of its constant field, as a germ: `e(ρ)(z, Y)`. -/
def germOf (ρ : ℂ) (e : AElt) : M z₀ :=
  letI := branchDiff z₀ hY
  ((germReal z₀ inp Y hY).eval ρ e : M z₀)

/-- The integrand as a germ: `g(z, Y) = (Σ numᵢ(z) Yⁱ)/den(z)`. -/
def gGerm : M z₀ :=
  letI := branchDiff z₀ hY
  ((germReal z₀ inp Y hY).gVal : M z₀)

/-- **D-LB (for sign-off).** Local logarithms of an `integral` answer's log arguments: for every block `b`,
root `ρ` of `μ_b` and term `(c, u)` of `b`, an analytic germ `ℓ b ρ cu` with `exp (ℓ b ρ cu) = u(ρ)(z, Y)`. -/
def AlgLogBranches (a : AlgAntider2) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → M z₀) : Prop :=
  ∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ ℂ b.1, ∀ cu ∈ b.2,
    ℓ b ρ cu ∈ AnG z₀ ∧ expAn z₀ (ℓ b ρ cu) = germOf hY ρ cu.2

/-- The antiderivative germ `v(z, Y) + Σ_b Σ_{μ_b(ρ) = 0} Σ_{(c, u) ∈ b} c(ρ)·ℓ b ρ (c, u)`. -/
def algAntiGerm (a : AlgAntider2) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → M z₀) : M z₀ :=
  germOf hY 0 a.v + (a.blocks.map fun b => ∑ ρ ∈ rootsZ ℂ b.1,
    (b.2.map fun cu => algebraMap ℂ (M z₀) (Risch.AlgC.cval ρ cu.1) * ℓ b ρ cu).sum).sum

/-- **D-GH (for sign-off).** What an `AlgResult2` answer says as germs at the branch `Y`:
`integral`: for every choice of local logarithms, the antiderivative germ's derivative is the integrand's
germ; `notElementary`: no elementary germ at `z₀` (ADR 0040's `IsElementaryGerm`) has the integrand's
germ as derivative; `refused`: nothing. -/
def GermHolds : AlgResult2 inp → Prop
  | .integral a => ∀ ℓ, AlgLogBranches hY a ℓ → (algAntiGerm hY a ℓ)′ = gGerm hY
  | .notElementary => ¬ ∃ G : M z₀, IsElementaryGerm z₀ G ∧ G′ = gGerm hY
  | .refused _ => True

/-- **A8-G (the germ reading).** An `AlgResult2` answer that holds in every realization (what
`CompleteOn2.sound` gives) holds as germs at every branch of `y` at every point. -/
theorem germ_holds (r : AlgResult2 inp)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), r.Holds R) :
    GermHolds hY r := by
  let _ := branchDiff z₀ hY
  have hR := h ℂ (branchField z₀ Y) (germReal z₀ inp Y hY)
  cases r with
  | refused w => trivial
  | notElementary =>
    rintro ⟨G, hG, hG'⟩
    exact hR (hasElemAny_of_elemOver (branchField z₀ Y) (branch_closed z₀ hY) _
      ⟨G, elemOver_mono (ratZ_le_branch z₀ Y) hG, hG'⟩)
  | integral a =>
    intro ℓ hℓ
    obtain ⟨-, -, -, hg⟩ := hR
    let φ : branchField z₀ Y →+* M z₀ := (branchField z₀ Y).val
    have hφd : ∀ w : branchField z₀ Y, φ (w′) = (φ w)′ := fun w => rfl
    have hφc : ∀ c : ℂ, φ (algebraMap ℂ _ c) = algebraMap ℂ (M z₀) c := fun c => rfl
    show _ = φ (germReal z₀ inp Y hY).gVal
    rw [hg, map_add, hφd, map_list_sum, List.map_map, algAntiGerm, map_add, map_list_sum, List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    simp only [Function.comp_apply, blockVal, map_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun cu hcu => ?_)
    obtain ⟨hA, hE⟩ := hℓ b hb ρ hρ cu hcu
    have hl : (ℓ b ρ cu)′ = (φ ((germReal z₀ inp Y hY).eval ρ cu.2))′ /
        φ ((germReal z₀ inp Y hY).eval ρ cu.2) := by
      rw [← logDeriv_expAn z₀ hA, hE]; rfl
    simp only [Function.comp_apply, Derivation.leibniz, const_deriv, smul_eq_mul, mul_zero, add_zero,
      map_div₀, map_mul, hφc, hφd, hl]
    ring

end Reading

/-! ## A8-G for milestones 1–4 -/

/-- Milestone 1's `integral` answers have `μ = z` (from `solveRest_mu`, `resBranch_mu`). -/
theorem integrateM1_mu {inp : AlgInput} {a : AlgAntider}
    (h : Risch.AlgC.M1.integrateM1 inp = .integral a) : a.μ = pX := by
  unfold Risch.AlgC.M1.integrateM1 at h
  split_ifs at h
  · exact solveRest_mu h
  · exact resBranch_mu h

theorem germ_M1 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (toR2 (Risch.AlgC.M1.integrateM1 inp)) :=
  germ_holds hY _ fun Ck L _ _ _ _ _ _ _ R =>
    (toR2_holds R _ fun _ ha => integrateM1_mu ha).2 (Risch.AlgC.M1.completeOn_M1.sound inp Ck L R)

theorem germ_M2 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (integrateM2 inp) :=
  germ_holds hY _ fun Ck L _ _ _ _ _ _ _ R => completeOn_M2.sound inp Ck L R

theorem germ_M3 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (Risch.AlgC.M3.integrateM3 inp) :=
  germ_holds hY _ fun Ck L _ _ _ _ _ _ _ R => Risch.AlgC.M3.completeOn_M3.sound inp Ck L R

theorem germ_M4 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (Risch.AlgC.M4.P8.integrateM4 inp) :=
  germ_holds hY _ fun Ck L _ _ _ _ _ _ _ R => Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R

end Risch.Analytic.A8

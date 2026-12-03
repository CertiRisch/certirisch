import Risch.Const.Span
import Risch.Const.Lawful
import Risch.Exp.PolyStages
import Risch.Rde.Basic
import Risch.Const.StatementsK
import Risch.Const.CheckSpanK
import Risch.Exp.ExpStep
import Risch.TB.Instance
import Risch.QLog.Headline
import Risch.Const.TotalK
import Risch.Const.ModelK
import Risch.ParamFront.Sound
import Risch.B1.Run
import Risch.Structure.Switch
import Risch.S2b.Rel
import Risch.S2b.RelSound
import Risch.S2b.Kummer
import Risch.S2b.Meaning
import Risch.S2b.IntegrateE

/-!
# ADR 0051 v1, Part A: integrality over a `ConstSpan` field `K₀` (draft)

The S2b integrality spike's items N1–N3 (`notes/decisions/0055-draft/s2b-int/SPIKE.md`):
- **A-D1/A-S1 (N1)** a lawful rational reader `spanToRat` over any `ConstSpan` field (replaces
  `dumToRat` on the exp path; known-debt §11);
- **A-S2 (N2, Lemma II)** the frame splits "`g(q) = 0`" for rational `q` (proved; the spike's proof);
- **A-D2/A-S3 (N2)** the executable `noPosIntRootK` and its `iff`;
- **A-D3/A-S4 (N3, Lemma IV)** the weak-normality witness with `r₀ ∈ K₀[z]` along `ι` (proved).
N4 (completeness of the witness over `K₀`) is stated in Part B's `TotalE`.
-/

open Polynomial

namespace Risch.S2b

open Risch Risch.S2

set_option linter.unusedSectionVars false

section Reader

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- **A-D1 (N1). The rational reader from the frame:** frame `[1, c]`, read `q` at the first
coordinate where `frame 1 ≠ 0`, accept iff `frame c = q • frame 1`. -/
def spanToRat (c : K₀) : Option ℚ :=
  let F : List K₀ := [1, c]
  let v1 := ConstSpan.frame F 1
  let vc := ConstSpan.frame F c
  match (List.finRange (ConstSpan.width F)).find? (fun j => v1 j ≠ 0) with
  | none => none
  | some j =>
    let q := vc j / v1 j
    if (List.finRange (ConstSpan.width F)).all (fun i => vc i = q * v1 i) then some q else none

/-- **A-D1.** The reader as a `ToRat` instance (a local instance on the exp path over `K₀`). -/
@[instance_reducible] def spanToRatInst (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] : Risch.Run.ToRat K₀ := ⟨spanToRat⟩

/-- **A-S1 (goal, N1). The reader is lawful:** sound by `frame_inj` on `c − q·1`, complete by
`frame_lin` (and `frame [1,c] 1 ≠ 0` by `frame_inj` on the indicator of `1`). -/
theorem spanToRat_lawful : @ToRatLawful K₀ _ _ (spanToRatInst K₀) := by
  sorry

end Reader

/-! ## A-S2 (N2, Lemma II; proved in the spike, `0055-draft/s2b-int/IntK.lean`) -/

section LemmaII

variable {K : Type} [Field K] [CharZero K] [ConstSpan K]

/-- The family of `g`'s coefficients. -/
noncomputable def fam (g : K[X]) : List K := (List.range (g.natDegree + 1)).map g.coeff

/-- The `j`-th coordinate polynomial of `g` in the frame of its coefficients. -/
noncomputable def coordPoly (g : K[X]) (j : Fin (ConstSpan.width (fam g))) : ℚ[X] :=
  ∑ i ∈ Finset.range (g.natDegree + 1), C (ConstSpan.frame (fam g) (g.coeff i) j) * X ^ i

lemma get_map_range {α : Type*} (f : ℕ → α) (n : ℕ) (i : Fin ((List.range n).map f).length) :
    ((List.range n).map f).get i = f i := by
  simp

lemma fam_length (g : K[X]) : (fam g).length = g.natDegree + 1 := by simp [fam]

lemma fam_get (g : K[X]) (i : Fin (fam g).length) : (fam g).get i = g.coeff i := by
  exact get_map_range g.coeff _ i

/-- Summing over the family's indices is summing over `range (natDegree + 1)`. -/
lemma sum_fam {M : Type*} [AddCommMonoid M] (g : K[X]) (f : ℕ → M) :
    ∑ i : Fin (fam g).length, f i = ∑ i ∈ Finset.range (g.natDegree + 1), f i := by
  rw [Fin.sum_univ_eq_sum_range f, fam_length]

lemma frame_zero (F : List K) : ConstSpan.frame F 0 = 0 := by
  have h := ConstSpan.frame_lin F (fun _ => 0)
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_smul] at h
  exact h

/-- **The frame of a rational evaluation is the coordinate polynomials' evaluation.** -/
lemma frame_eval (g : K[X]) (q : ℚ) (j : Fin (ConstSpan.width (fam g))) :
    ConstSpan.frame (fam g) (g.eval (q : K)) j = (coordPoly g j).eval q := by
  have hcomb : g.eval (q : K) = ∑ i : Fin (fam g).length, (((q ^ (i : ℕ) : ℚ)) : K) * (fam g).get i := by
    simp only [fam_get]
    rw [sum_fam g (fun i => ((q ^ i : ℚ) : K) * g.coeff i), eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hcomb, ConstSpan.frame_lin, Finset.sum_apply]
  simp only [fam_get, Pi.smul_apply, smul_eq_mul]
  rw [sum_fam g (fun i => q ^ i * ConstSpan.frame (fam g) (g.coeff i) j), coordPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

/-- **Lemma II (the integrality lemma's new part).** A rational `q` is a root of `g ∈ K[X]` iff it
is a common root of `g`'s coordinate polynomials over `ℚ`. -/
theorem eval_eq_zero_iff (g : K[X]) (q : ℚ) :
    g.eval (q : K) = 0 ↔ ∀ j, (coordPoly g j).eval q = 0 := by
  constructor
  · intro h j
    rw [← frame_eval, h, frame_zero]; rfl
  · intro h
    have hcomb : g.eval (q : K) = ∑ i : Fin (fam g).length, (((q ^ (i : ℕ) : ℚ)) : K) * (fam g).get i := by
      simp only [fam_get]
      rw [sum_fam g (fun i => ((q ^ i : ℚ) : K) * g.coeff i), eval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [hcomb]
    apply ConstSpan.frame_inj
    rw [← hcomb]
    funext j
    rw [frame_eval, h j]; rfl

/-- **Non-vanishing transfers:** `g ≠ 0` iff some coordinate polynomial is nonzero. -/
theorem ne_zero_iff (g : K[X]) : g ≠ 0 ↔ ∃ j, coordPoly g j ≠ 0 := by
  constructor
  · intro hg
    by_contra hall
    push Not at hall
    apply hg
    ext i
    rw [coeff_zero]
    by_cases hi : i ≤ g.natDegree
    · -- the indicator combination of the family is `g.coeff i`
      have hlt : i < (fam g).length := by rw [fam_length]; omega
      have hsum : ∑ l : Fin (fam g).length, ((if (l : ℕ) = i then 1 else 0 : ℚ) : K) * (fam g).get l
          = g.coeff i := by
        rw [Finset.sum_eq_single ⟨i, hlt⟩]
        · simp [fam, List.getElem_map, List.getElem_range]
        · intro b _ hb
          have : (b : ℕ) ≠ i := fun h => hb (Fin.ext h)
          simp [this]
        · simp
      rw [← hsum]
      apply ConstSpan.frame_inj
      rw [hsum]
      funext j
      have hc := congrArg (fun p => p.coeff i) (hall j)
      simp only [coordPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa using hc
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨j, hj⟩ rfl
    apply hj
    simp [coordPoly, frame_zero]

/-- **Corollary (no positive integer root over `K`):** decided by the coordinate polynomials. -/
theorem noPosIntRoot_iff (g : K[X]) :
    (g ≠ 0 ∧ ∀ n : ℕ, 0 < n → g.eval (n : K) ≠ 0) ↔
      ((∃ j, coordPoly g j ≠ 0) ∧ ∀ n : ℕ, 0 < n → ∃ j, (coordPoly g j).eval (n : ℚ) ≠ 0) := by
  rw [ne_zero_iff]
  refine and_congr Iff.rfl (forall_congr' fun n => imp_congr_right fun _ => ?_)
  have := eval_eq_zero_iff g (n : ℚ)
  push_cast at this
  rw [Ne, this]; push Not; rfl

end LemmaII

/-! ## A-D2, A-S3 (N2): the executable test -/

section Exec

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- The coefficient family of an executable polynomial. -/
def coeffFam (g : Poly K₀) : List K₀ := (List.range (g.natDegree + 1)).map g.coeff

/-- **A-D2.** The coordinate polynomials, executable. -/
def coordPolys (g : Poly K₀) : List (Poly ℚ) :=
  (List.finRange (ConstSpan.width (coeffFam g))).map fun j =>
    CompPoly.CPolynomial.ofArray
      ((List.range (g.natDegree + 1)).map fun i => ConstSpan.frame (coeffFam g) (g.coeff i) j).toArray

/-- **A-D2. No positive integer root over `K₀`**: some coordinate polynomial `g₀ ≠ 0`, and below its
Cauchy bound every `n ≥ 1` has a coordinate polynomial nonzero at `n`. At `K₀ = ℚ` the frame is the
identity coordinate and this is `noPosIntRootX` (A-S3b). -/
def noPosIntRootK (g : Poly K₀) : Bool :=
  match (coordPolys g).find? (· ≠ 0) with
  | none => false
  | some g₀ => (List.range (Risch.Exp.cauchyBoundX g₀)).all fun i =>
      (coordPolys g).any fun gj => gj.eval ((i + 1 : ℕ) : ℚ) ≠ 0

/-- **A-S3 (goal, N2).** The test decides "nonzero, no positive integer root". -/
theorem noPosIntRootK_iff (g : Poly K₀) :
    noPosIntRootK g = true ↔
      CompPoly.CPolynomial.toPoly g ≠ 0 ∧
        ∀ n : ℕ, 0 < n → (CompPoly.CPolynomial.toPoly g).eval (n : K₀) ≠ 0 := by
  sorry

/-- **A-S3b (goal). Conservativity at `ℚ`.** -/
theorem noPosIntRootK_ofQ (r : Poly ℚ) : noPosIntRootK r = Risch.Exp.noPosIntRootX r := by
  sorry

end Exec

/-! ## A-D3, A-S4 (N3, Lemma IV): the witness with `r₀ ∈ K₀[z]` -/

section Witness

variable {K₀ : Type} [Field K₀] [CharZero K₀]
variable {k : Type} [Field k] [Differential k]

/-- **A-D3 (re-types P8 S26's `NoPosIntRootEv`, `ℚ ↦ K₀` along `ι`).** -/
structure NoPosIntRootEvK (K₀ k : Type) [Field K₀] [Field k] where
  r₀ : K₀[X]
  A : k[X]
  B : k[X]

/-- **A-D3.** Its check. -/
def NoPosIntRootEvK.Check (ι : K₀ →+* k) (r : k[X]) (e : NoPosIntRootEvK K₀ k) : Prop :=
  e.r₀.map ι = e.A * r + e.B * Differential.mapCoeffs r ∧ e.r₀ ≠ 0 ∧
    ∀ n : ℕ, 0 < n → e.r₀.eval (n : K₀) ≠ 0

/-- **A-S4 (proved; Lemma IV). Sound for any witness**, no hypothesis on the constants: a positive
integer root of `r` is a root of `κ_D r`, so of `ι(r₀)`, and `ι` is injective. -/
theorem NoPosIntRootEvK.sound (ι : K₀ →+* k) {r : k[X]} (e : NoPosIntRootEvK K₀ k)
    (h : e.Check ι r) (n : ℕ) (hn : 0 < n) : r.eval (n : k) ≠ 0 := by
  intro h0
  obtain ⟨hid, _, hroots⟩ := h
  have hD : (Differential.mapCoeffs r).eval (n : k) = 0 := by
    have := Differential.deriv_aeval_eq (A := k) (R := k) (n : k) r
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_eq_eval_map, Polynomial.map_id, h0,
      map_zero, Derivation.map_natCast, mul_zero, add_zero] at this
    exact this.symm
  have h1 : (e.r₀.map ι).eval (n : k) = 0 := by
    rw [hid, eval_add, eval_mul, eval_mul, h0, hD, mul_zero, mul_zero, add_zero]
  rw [eval_map, eval₂_at_natCast] at h1
  exact hroots n hn (ι.injective (by rw [h1, map_zero]))

/-- **A-S4b (proved). Conservativity:** today's ℚ witness is one along `algebraMap ℚ k`. -/
theorem NoPosIntRootEvK.ofQ [CharZero k] {r : k[X]} (e : Risch.Rde.NoPosIntRootEv k)
    (h : e.Check r) : NoPosIntRootEvK.Check (K₀ := ℚ) (algebraMap ℚ k) r ⟨e.r₀, e.A, e.B⟩ :=
  ⟨h.1, ((Risch.Rde.noPosIntRootQ_iff _).mp h.2).1, ((Risch.Rde.noPosIntRootQ_iff _).mp h.2).2⟩

end Witness

end Risch.S2b

/-! # ADR 0051 v1, Part B: the exp step over `K₀` (draft; appended to DraftA)

ADR 0039's template (D6d): the per-level components are parameters of the run, a stage's `ok` is
**checked by the run** (`checkOkEK`, `rdeCheckK`), never trusted, and the obligations are concrete
propositions (`SoundE`, `TotalE`) that the `K₀` instance discharges. The `ℚ` instance's components
are today's bodies re-typed in place (decision 1): their re-typed `ℚ` instance is pinned `rfl`-equal
to today's text by the statement check (B-S5).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run
open scoped Differential

universe u

-- Section `ExpStep` (B-D1–B-D4: `ExpResC`, `RdeAnsK`, `remEK`, `checkOkEK`, `rdeCheckK`, `stepExpK`): moved verbatim to `Risch/S2b/Run.lean` (S2b-F); the draft's copy is removed at S2b-C2, so that the draft can import `Risch/S2b/IntegrateE.lean`.

section Tower

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

-- B-D5 `RunParamsE`, B-D6 `runXE`, B-D7 `rischK₀E`, B-S1 `RunParamsE.SoundE`: moved verbatim to `Risch/S2b/Run.lean` (S2b-F); the draft's copy is removed at S2b-C2, so that the draft can import `Risch/S2b/IntegrateE.lean`.

/-- **B-S2 (goal). Soundness over `K₀`, every tower:** every answer of `rischK₀E` holds in every
realization over `K₀` (S10a extended: the exp level's `no` by Liouville at an exp level, Bronstein
Thm 5.1.2 / §6.1, from `stageE_no` and `rdeE_no` on the model realization). -/
theorem rischK₀E_sound (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.SoundE.{u} check) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} (T : TowerK K₀ n)
    (f : LvlK K₀ n) (ρ : RealizationK T C L) : (rischK₀E P check T f).Holds ρ := by
  sorry

-- B-S1′ `RunParamsE.TotalE`: moved verbatim to `Risch/S2b/Run.lean` (S2b-F); the draft's copy is removed at S2b-C2, so that the draft can import `Risch/S2b/IntegrateE.lean`.

/-- **B-S3 (goal). Totality over `K₀`, every tower:** never `unknown` (S10b extended). -/
theorem rischK₀E_total (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.TotalE check) (hreg : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T)
    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) : rischK₀E P check T f ≠ .unknown := by
  sorry

-- B-D5′ `AgreeOnLog`: moved verbatim to `Risch/S2b/Run.lean` (S2b-F); the draft's copy is removed at S2b-C2, so that the draft can import `Risch/S2b/IntegrateE.lean`.

/-- **B-S4 (goal; v2, H-1; conservativity over ADR 0039).** On log towers `runXE` is `runXK`, for
any `Q` the log components agree with there. -/
theorem runXE_log (P : RunParamsE K₀) (Q : RunParamsK K₀) (hag : AgreeOnLog P Q) {n : ℕ}
    (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) : runXE P T f = runXK Q T f := by
  sorry

/-- **B-S4′ (proved from B-S4).** -/
theorem rischK₀E_log (P : RunParamsE K₀) (Q : RunParamsK K₀) (hag : AgreeOnLog P Q)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) :
    rischK₀E P check T f = rischK₀ Q check T f := by
  unfold rischK₀E rischK₀
  rw [runXE_log P Q hag T hT f]
  rfl

end Tower

/-! ## B-D8 (v2, H-1): `dyn`'s components, explicit -/

section Dyn

open Risch.PF

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- **B-D8a (v2, H-1). Limited integration on a non-log tower over `K₀`**: P11b's `drvs`'s `li`
re-typed (`Tower ↦ TowerK K₀`; at an exp top `limIntExpX` through `paramExpLI`, at a log top over a
non-log tower `liFromParam` through `paramPrimX`), its readers `spanToRat`-based (A-D1), its linear
solves `solveArr` (as `LIK`). A component: body written at S2b-E (v3: its `TotalE` field needs
B1/K1 over `K₀`); its `ℚ` pin is B-S5d (`liNonLogK_ofQ`; v2's "by `rfl`" was wrong, re-review H-2). -/
def liNonLogK {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  sorry

/-- **B-D8b (v2, H-1). `dyn`'s limited integration, explicit:** ADR 0039's `limitedIntegrateXK`
on log towers (so `AgreeOnLog dyn PD` holds by construction), `liNonLogK` elsewhere: on an exp
level, and on a log level anywhere above an exp level (`paramAnsK` answers `none` there). -/
def liDyn {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  if logTowerB T then limitedIntegrateXK T lc w else liNonLogK T lc w

/-- **B-D8c. The exp stage over `K₀`** (`expLogStage` re-typed: `logPartT`'s `readMonic` into
`Poly ℚ` becomes `readMonicK` into `Poly K₀`, its root sums `RootSumC K₀`, the factor source a
`FactorProducer`). Body at S2b-4; `ℚ` pin B-S5b. -/
def expLogStageK {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K) : ExpResC K₀ K :=
  sorry

/-- **B-D8d. The coefficient RDE over `K₀`** (`rdeFromParam (drvs combFam T).param` re-typed, its
weak normalizer's witness `r₀ ∈ K₀[z]` checked by `noPosIntRootK`, B1 with `b1TargetK`); a
`PLDQ`-free answer: where today's would be `undecided`, `TotalE.rdeE_ok` says it never is (K1 over
`K₀`). Body at S2b-4. -/
def rdeDynK {n : ℕ} (T : TowerK K₀ n) (b fc g : LvlK K₀ n) : RdeAnsK (LvlK K₀ n) :=
  sorry

/-- **B-D8 (v2). The `K₀` instance, explicit:** ADR 0044's `PD` on log components where they are
total, `liDyn` for limited integration, the exp components above. -/
def RunParamsE.dyn (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] :
    RunParamsE K₀ where
  stage0 := (PD : RunParamsK K₀).stage0
  stage := (PD : RunParamsK K₀).stage
  LI := liDyn
  stageE T b f :=
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    expLogStageK (LvlK.cst _) (FactorProducer.dyn K₀ (LvlK K₀ _)) (T.D b) f
  rdeE T b fc g := rdeDynK T b fc g

/-- **(proved; v2, H-1)** `dyn` agrees with ADR 0044's `PD` on log towers. -/
theorem dyn_agree : AgreeOnLog (RunParamsE.dyn K₀) (PD : RunParamsK K₀) := by
  refine ⟨rfl, fun T hT => ⟨fun _ _ => rfl, fun lc w => ?_⟩⟩
  show liDyn T lc w = limitedIntegrateXK T lc w
  unfold liDyn
  rw [ite_eq_left_iff.mpr (fun h => absurd ((logTowerB_iff T).mpr hT) h)]

/-- **B-S6 (goal).** -/
theorem RunParamsE.dyn_sound : (RunParamsE.dyn K₀).SoundE.{u} checkTowerS := by
  sorry

/-- **B-S7 (goal; v2: needs S2b-M, the mixed-tower generalization of ADR 0039's
`IsLogTower`-only component lemmas, and S2b-4).** -/
theorem RunParamsE.dyn_total : (RunParamsE.dyn K₀).TotalE checkTowerS := by
  sorry

end Dyn

-- Section `Real` (B-S9 `realizationK_exists_exp`): moved verbatim to `Risch/S2b/Run.lean` (S2b-F); the draft's copy is removed at S2b-C2, so that the draft can import `Risch/S2b/IntegrateE.lean`.

/-! ## B-D9, B-S5 (v2, H-2): the concrete `ℚ` instance and the pins -/

/-- Today's exp-stage answer as an `ExpResC` (the run recomputes the Laurent remainder). -/
def _root_.Risch.Exp.LogResE.toC {K : Type} [Field K] [DecidableEq K] :
    Risch.Exp.LogResE K → ExpResC ℚ K
  | .ok v₀ logs roots _ _ => .ok v₀ logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .err => .err

/-- **B-D9 (v2, H-2). The `ℚ` instance, concrete:** today's bodies. ADR 0039's `ofQ` log
components; limited integration today's `(drvs combFam T).li` (which is `limitedIntegrateX` on log
towers: `AgreeOnLog ofQ RunParamsK.ofQ`), a cited question read as `fail`; the exp stage today's
`expLogStage` (fast path `fun R => [R]`, as `stepExpR`); the coefficient RDE today's
`rdeFromParam (drvs combFam T).param`, `undecided` read as `err`. -/
def RunParamsE.ofQ : RunParamsE ℚ := { RunParamsK.ofQ with
  LI := fun T lc w => match (Risch.P11b.drvs Risch.B1.combFam T).li lc w with
    | some (a, []) => a
    | _ => .fail,
  stageE := fun T b f => letI : Differential (Lvl _) := ⟨T.D⟩
    (Risch.Exp.expLogStage (T.D b) (fun R => [R]) f).toC,
  rdeE := fun T _ fc g => match Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param fc g with
    | .sol y => .sol y
    | .no => .no
    | _ => .err }

/-- **(goal; v2, H-1/H-2)** today's limited integration is `limitedIntegrateX` on log towers. -/
theorem ofQ_agree : AgreeOnLog RunParamsE.ofQ RunParamsK.ofQ := by
  sorry

/-- **B-S5a, B-S5b (goals; v2, H-2). Today's `ℚ` instance meets the obligations** (from today's
specs: `drvs_spec`, `paramExpLI_spec`, `stepExpR_sound`, `exp_step_no`, `rdeFromParam_spec`,
`weakNorm_total_exp`, and `risch_ne_unknown`'s chain for `rdeE_ok`). -/
theorem RunParamsE.ofQ_sound : RunParamsE.ofQ.SoundE.{0} checkQ := by
  sorry

theorem RunParamsE.ofQ_total : RunParamsE.ofQ.TotalE checkQ := by
  sorry

/-- Kinds of answers. -/
def kindK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral"
  | .notElementary => "notElementary"
  | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def kindQ {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral .. => "integral"
  | .notElementary => "notElementary"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

/-- **B-S5 (goal; v2, H-2; decision 5). Conservativity at `ℚ` by answer kind, for the concrete
`RunParamsE.ofQ`** (no hypothesis: v1's were contradictory, review CE4): on every `ℚ` tower
`rischK₀E` answers the kind today's `risch` answers. Guarded on mixed and exp towers (TestsC). -/
theorem rischK₀E_ofQ {n : ℕ} (T : Tower n) (f : Lvl n) :
    kindK (rischK₀E RunParamsE.ofQ checkQ T f) = kindQ (Risch.risch T f) := by
  sorry

/-- **B-S5d (goal; v3, re-review H-2). `liNonLogK`'s pin at `ℚ`** (it is not `rfl`: `liNonLogK`
returns an `LIAnswer`, today's `li` an `Option (LIAnswer × List (PLDQ T))`). On every `ℚ` tower that
is not a log tower, wherever today's `(drvs combFam T).li` answers **without a cited question**,
`liNonLogK` gives the same answer (the conversion `RunParamsE.ofQ` reads). Where today's cites a
question, the `K₀` body may decide instead (B1/K1 over `K₀`; `TotalE.LI_ne_fail`). -/
theorem liNonLogK_ofQ {n : ℕ} (T : Tower n) (hT : Risch.PF.logTowerB T = false) (lc w : Lvl n)
    (a : LIAnswer (Lvl n)) (h : (Risch.P11b.drvs Risch.B1.combFam T).li lc w = some (a, [])) :
    liNonLogK T lc w = a := by
  sorry

/-- **B-S5e (goal; v3, re-review H-2). `rdeDynK`'s pin at `ℚ`, through the conversion `ofQ`
reads** (`RdeAnsK` has no `undecided`): wherever today's `rdeFromParam (drvs combFam T).param`
answers `sol y` or `no`, `rdeDynK` answers the same. Where today's is `undecided`, `rdeDynK`
decides (K1 over `K₀`; `TotalE.rdeE_ok`). (v3.3, re-review R-6) Stated at the call shape only,
`fc = i·Db` with `i ≠ 0` (`stepExpK`'s, as in `SoundE.rdeE_no` and `TotalE.rdeE_ok`): `ofQ` ignores
`b`, but `dyn` passes the exp argument, so a pin over every `b` would forbid `rdeDynK`'s body from
reading `b` (checklist item 2, call-site generality). -/
theorem rdeDynK_ofQ {n : ℕ} (T : Tower n) (b g : Lvl n) (i : ℤ) (hi : i ≠ 0) :
    (∀ y, Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param ((i : Lvl n) * T.D b) g =
        .sol y → rdeDynK T b ((i : Lvl n) * T.D b) g = .sol y) ∧
    (Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param ((i : Lvl n) * T.D b) g =
        .no → rdeDynK T b ((i : Lvl n) * T.D b) g = .no) := by
  sorry

/-! ## B-D10, B-S5c (v2, H-2): the constant operations of the re-typed bodies, and their `ℚ` pins

The exp path's bodies re-typed in place (decision 1) take their constant readers from one record,
`ExpOps`. Their `ℚ` instance `ExpOps.ofQ` is today's readers, so each re-typed body at `ℚ` is
today's text, **by `rfl`** where its result type is unchanged (the drivers: `Tower n` is
`TowerK ℚ n` by `abbrev`; the weak normalizer's witness with `r₀ : Poly K₀`, `WeakNormEvX K` becoming
`WeakNormEvXG ℚ K`), and by a proved equality through `.toC` where a result type gains `K₀`
(`logPartT`, `expLogStage`: residues in `K₀`, `RootSumC`). The full list, each with its pin's Lean
text, is the ADR's table v2.6; the one below is written and its pin proved (`rfl`). -/

-- Section `Ops` (B-D10 `ExpOps`, `ExpOps.ofQ`, `ExpOps.span`, `WeakNormEvXG`, its check and the pin B-S5c `WeakNormEvXG.check_ofQ`): moved to `Risch/S2b/OpsCore.lean` and `Risch/S2b/Ops.lean` (S2b-F, S2b-E; `ExpOps` with the v3.10 B-D10 amendment's `posIntRoots`); the draft's copy is removed at S2b-C2, so that the draft can import `Risch/S2b/IntegrateE.lean`.

end Risch.S2b


-- The `Risch.TB` block (`export FQOps (outSpanAt)`, `last_zero_of_not_span`, C-S9a′ `outSpanAt_sound`, `indep_of_prefixes`): moved verbatim to `Risch/S2b/PointSound.lean` (S2b-C2).

/-! # ADR 0051 v3, Part C: the front end over the tower builder's interface, route (a), the
headline on its re-derived scope (the lead's split, 2026-11-30) -/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe v

variable {k : ℕ}

-- C-D9–C-D12, C-D16 (section `Rel`: `spMentions`, `freeOfVar`, `denFreeOfVar`, `towerFreeOfVar`, `RelCert`, `RelCert.beta`, `RelCert.check`, `SplitCert`, `denCoeffs`, `SplitCert.check`, `natRootExact`, `isPowQ`, `irrCheck`, `RelProp`): moved verbatim to `Risch/S2b/Rel.lean` (S2b-R).

-- C-D15 `zeroLogs`, C-D15′ `ZeroRebuild`, `zrNone`: moved verbatim to `Risch/S2b/IntegrateE.lean` (S2b-C2).

-- C-D17a `PtProp`, `ptNone`, the export of `zz`, `ptComp`, `ptEnum`, `decEntry`: moved verbatim to `Risch/S2b/IntegrateE.lean` (S2b-C2).

-- C-D17 `ptFuel`: moved verbatim to `Risch/S2b/IntegrateE.lean` (S2b-C2).

/-! **C-S9c (goal; S2b-P; v3.3, R-2: per entry; v3.4: stated in ADR 0055 amendment S′,
`Risch/TB/PointExists.lean`, below `searchPt`, whose second stage is `Nat.find` over it).** The search
terminates: for every `bs` and `κ` whose entries are nonzero with checked representatives, some
enumerated integer point decides `κ` against `bs`, whatever `bs`'s own dependence. Its proof is still
S2b-P's (P4–P6, Schur); amendment S′ lands on `main` with it. -/
export Risch.TB.FQOps (exists_decPt)

/-- **C-S9c, the lead's form (v3.3, R-2; proved from C-S9c)**: for a lawful representative, nonzero
entries suffice. -/
theorem exists_decPt_lawful (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {m : ℕ} (bs : List (FQ m)) (κ : FQ m) (h0 : ∀ b ∈ bs ++ [κ], b ≠ 0) :
    ∃ n, decEntry rep (ptEnum n) bs κ = true :=
  exists_decPt rep bs κ fun b hb => ⟨h0 b hb, by simp [FQOps.rep?, hrep]⟩

/-- **C-D17d (v3.3: per entry). The headline's proposer**: for each entry, the first enumerated
point that decides it against the entries before it (`Nat.find` over C-S9c, defined at every
entry with C-S9c's hypotheses; nothing elsewhere). -/
noncomputable def ptDyn : PtProp := fun rep _ bs =>
  (List.range bs.length).filterMap fun i =>
    if h : ∀ b ∈ bs.take i ++ [bs.getD i 0], b ≠ 0 ∧ (FQOps.rep? rep b).isSome then
      some (ptEnum (Nat.find (exists_decPt rep (bs.take i) (bs.getD i 0) h)))
    else none

-- C-D17e `ledgerFreeAt`, C-D17f `freeE`, C-S9b `ledgerFreeAt_sound`, C-S9b′ `freeE_sound`: moved verbatim to `Risch/S2b/IntegrateE.lean` (S2b-C2).

/-- **C-S9d (goal; S2b-P). The specialization lemma, completeness direction**: a ledger that is
free (`LedgerFree`), with nonzero log arguments and checked representatives, is certified free
by `freeE` with the headline's proposer. With C-S9b′ (the soundness direction, independence at a
point implies generic independence), `freeE rep ptDyn` decides `LedgerFree`'s log half. -/
theorem freeE_complete (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (hb : ∀ b ∈ logBs Lg, b ≠ 0 ∧ (FQOps.rep? rep b).isSome)
    (hf : LedgerFree (symsFQ k J) Lg) : freeE rep ptDyn k J Lg = true := by
  sorry

/-- **C-S6 (proved; v2).** In an exp/log structure, `E(a) = 1` with `a ∈ A` forces `a = 0`: so a
log entry `E(c·σᵢ) = 1` reads `c·σᵢ = 0`. -/
theorem expLog_eq_one {L : Type v} [Field L] [Differential L] (S : ExpLog L) {a : L} (ha : a ∈ S.A)
    (h1 : S.E a = 1) : a = 0 := by
  have h0 : (0 : L) ∈ S.A := S.A.zero_mem
  have hE0 : S.E 0 = 1 := by
    have h := S.E_add 0 h0 0 h0
    rw [add_zero] at h
    have hne : S.E 0 ≠ 0 := S.P_ne_zero _ (S.E_mem 0 h0)
    have : S.E 0 * (S.E 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact sub_eq_zero.mp h'
  rw [← S.Lg_E a ha, h1, ← hE0, S.Lg_E 0 h0]

/-! ## C-D1–C-D3 (v2): the answers and the run -/

-- C-D1 `RefuseE`, C-D2 `ResultE`: moved verbatim to `Risch/S2b/Meaning.lean` (S2b-C1).

-- C-D3 `symVar`: moved verbatim to `Risch/S2b/Rel.lean` (S2b-R).

-- C-D3 `integrateE` (with `relRoute`'s and `runCert`'s `c.hasW` refusals), the guards `relRoute_hasW`, `runCert_hasW`: moved verbatim to `Risch/S2b/IntegrateE.lean` (S2b-C2).

/-! ## C-D4 (v2): meaning, hypotheses (C-S1's fix), decided -/

-- C-D4 (section `Meaning`: `LedgerInAψ`, `LedgerInA`, `InSpec`, `WitExt`, `ResultE.Holds`, `isIntegral`, `ResultE.Hyp`): moved verbatim to `Risch/S2b/Meaning.lean` (S2b-C1).

/-- **C-D5 (v2). Decided.** -/
def ResultE.Decided {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Prop
  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r | .ranAbsW _ _ _ _ _ _ r
  | .ranGenW _ _ _ _ r =>
    match r with
    | .integral _ _ | .notElementary => True
    | _ => False
  | .ranRel _ _ _ _ _ _ parts =>
    parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true ∨
    parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true
  | .refused _ => False

-- C-D6 `S2bIn`: moved verbatim to `Risch/S2b/IntegrateE.lean` (S2b-C2).

/-- **C-D7.** -/
def RefuseE.Meaning (S : ExprK (FQ k) → Prop) (e₀ : ExprK (FQ k)) : RefuseE → Prop
  | .builder w => w.Meaning e₀
  | _ => ¬ (ValidC e₀ ∧ S e₀)

-- C-D8a `ExpSound`: moved verbatim to `Risch/S2b/IntegrateE.lean` (S2b-C2).

/-- **C-D8 (v3). ADR 0052's `CompleteOn` (A-D6) for exp towers over `FQ k`.** No
`refused_of_invalid` field (decision 3, the lead). `sound` is on every input (`ExpSound`). -/
structure ExpCompleteOn {rep : FQRep} (S : ExprK (FQ k) → Prop)
    (run : (e₀ : ExprK (FQ k)) → ResultE rep e₀) : Prop where
  sound : ExpSound run
  total : ∀ e₀, ValidC e₀ → S e₀ → (run e₀).Decided
  refused_meaning : ∀ e₀ why, run e₀ = .refused why → why.Meaning S e₀

/-- **C-D13. The relation proposer of the headline** (untrusted, computable; body in the `notFree`
ADR, the lead's split: the ledger's exponents' `ℚ`-relations by `spanQS`, the split by reduction
modulo `σ_j^p − β`). In v3 it only has to be sound (any proposer is): the headline's scope has no
non-free ledger. -/
def relDyn : RelProp := sorry

/-- **C-D15″ (v3). The zero-log rebuild of the headline** (untrusted; body at S2b-W: the builder
re-run with `σᵢ ↦ 0` for the zero log entries, its certificate re-checked by the run). -/
def zrDyn : ZeroRebuild k := sorry

/-- **C-D3′ (v3).** The headline's run. -/
noncomputable abbrev runE (B : TowerBuilderFQ k) (rep : FQRep) (kummer : Bool := true) :
    (e₀ : ExprK (FQ k)) → ResultE rep e₀ :=
  integrateE (fun m => RunParamsE.dyn (FQ m)) relDyn zrDyn ptDyn kummer B rep

/-! ## C-S1–C-S8 (v3) -/

open Risch.Analytic in
/-- **C-S1 (goal; v2, the fix; S2b-C, the lead 2026-12-03).** At real parameter values the
hypotheses of every `viaP`, `ranAbs` and `ranAbsW` answer hold on in-scope inputs. (Every
`ranGen`/`ranGenW`/`ranRel` answer needs the symbols' values independent: the Schanuel boundary,
stated in `Hyp`; v1's C-S1 was false there, the spike W-3: `x·log 2` at `κ(c₀) = log 2`. v2 also
claimed every `integral` answer's hypothesis at real values; S2b-C's spike found that unjustified
(`1/((x − σ₀)(x − c₀))`, `σ₀ = log 2`, at `κ c₀ = log 2`), so `integral` answers carry `κ'` too, and
C-S1 no longer covers them; a follow-up ADR's transfer theorem would restore it.) **(S2b-C2, the lead
2026-12-03, decision (2))** Restated for any run parameters `P`, proposers `rel`, `zr`, `pp` and
builder (with `kummer := true`), strictly stronger than v3's statement over `runE` (whose `relDyn`,
`zrDyn` are S2b-W's and `ptDyn` S2b-P's): the hypotheses it claims depend only on the certificate. **(v3)** M19/M20
(the witness certificates rerouted to `ranAbs`/`ranGen`) are listed against this statement: a
rerouted witness certificate's `CertInA` in `L` itself is false (multi-piece splits are unrealizable
in `L`, ADR 0055 v2 H3). -/
theorem hyp_real (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k)
    (pp : PtProp) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hcase : match integrateE P rel zr pp true B rep e₀ with
      | .viaP .. | .ranAbs .. | .ranAbsW .. => True
      | .ranGen .. | .ranGenW .. | .ranRel .. => False
      | .refused _ => True) :
    (integrateE P rel zr pp true B rep e₀).Hyp κ (cS r) := by
  sorry

/-- **C-S7 (goal; v3, re-review N-6, rule 9c). The run is sound for any run parameters meeting
B-S1, any relation proposer, any zero-log rebuild and either `kummer`**, every builder and
representative (as ADR 0039's `rischK₀_sound` for any `P`): every witness and proposal that passes
the run's checks gives a true answer. C-S2's `sound` is this at `dyn` (B-S6). -/
theorem integrateE_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (B : TowerBuilderFQ k) (rep : FQRep) : ExpSound (integrateE P rel zr pp kummer B rep) := by
  sorry

/-- An exp argument mentions a log (`exp(… log u …)`). -/
def expArgHasLog (e₀ : ExprK (FQ k)) : Bool :=
  e₀.subterms.any fun s => match s with
    | .exp a => a.subterms.any fun t => match t with | .log _ => true | _ => false
    | _ => false

/-- **C-D14 (v3, the lead's split; re-derived per re-review N-3). The headline's scope**
(input-only, R1): `S2bIn`, and no exp's argument mentions a log. Measured against the builder
(v3.3): on every family and guard, no in-scope input gives a non-free ledger without a descent, or
a witness certificate. -/
def S2bInR (e₀ : ExprK (FQ k)) : Prop := S2bIn e₀ ∧ expArgHasLog e₀ = false

/-- **(v3.3, R-3; proved) A lawful representative exists**, so C-S2's hypothesis is satisfiable
(noncomputably: `Quotient.out`; the compiled `repT` is lawful in fact but opaque). -/
theorem exists_lawfulRep : ∃ rep : FQRep, ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x :=
  ⟨fun x => Quotient.out x, fun x => Quotient.out_eq x⟩

/-- **C-S2 (goal; v3; v3.3: R-3). The headline: S2b is `CompleteOn` the re-derived scope** `S2bInR`,
over **ADR 0055's builder** `towerBuilderFQ k` (TB-S9), for every **lawful** representative (v3.3,
re-review R-3: a representative that does not check certifies no log entry, so every in-scope
input with a log is refused; a lawful one exists, `Quot.out`). v2 quantified over every
builder meeting the interface; v3's proof obligation is a property of the instance, not of the
interface (a builder that never re-bases gives non-free ledgers in scope), so the headline names
it. Its proof obligation (v3.3): on `S2bInR` every certificate the instance gives has a descent or
a certified-free ledger (`freeE`, v3.1), and no witness generator. **(v3.4) Offered for sign-off
over the builder with ADR 0055 amendments F (merged: `expVecs`' fuel from the size) and S′ (form
(a), on `adr55-amendSp`: amendment S's fuel-64 search, then `Nat.find` over the per-entry C-S9c), with
C-S9c (`exists_decPt`, stated in ADR 0055's `Risch/TB/PointExists.lean`; S2b-P's proof) its named
dependency.** Against S′ the fuel-64 gap's inputs `gE` and `gF` are answered without a proposer. Soundness
is C-S7, for every builder. The `notFree` half (`ranRel` complete on `S2bIn`) is its own ADR, built last (the
lead's split). -/
theorem integrateE_completeOn (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn S2bInR (runE (towerBuilderFQ k) rep) := by
  sorry

/-- **C-S8 (goal; v3, checklist item 10, re-review N-2; S2b-C, the lead 2026-12-03). Non-vacuity of
the conditional answers:** for every `ranGen`/`ranGenW`/`ranRel` answer (since S2b-C `integral` ones
are conditional too), some structure satisfies the sound premises and the answer's hypothesis. (v2
failed this on `e6`, `e23`: the remaining ledger forced `κ'(σ₃² − 3) = 0`; v3's run requires the
remaining ledger certified free.) -/
theorem hyp_nonvacuous (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp)
    (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hv : ValidC e₀)
    (hne : match integrateE P rel zr pp kummer B rep e₀ with
      | .ranGen .. | .ranGenW .. | .ranRel .. => True
      | _ => False) :
    ∃ (C L : Type) (_ : Field C) (_ : IsAlgClosed C) (_ : CharZero C) (_ : Field L)
      (_ : Differential L) (_ : Algebra C L) (κ : FQ k →+* C) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ X′ = 1 ∧
      e₀.Defined ((algebraMap C L).comp κ) S X ∧ (integrateE P rel zr pp kummer B rep e₀).Hyp κ S := by
  sorry

/-- **C-S3 (goal; v2, H-1: agreement on log towers).** Where ADR 0044's checked producer gives a
log tower, S2b's answer is ADR 0044's, for any run parameters agreeing with `PD` on log towers. -/
theorem integrateE_conservative (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (hag : AgreeOnLog (P k) PD) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true)
    (hb : buildS e₀ = some c) :
    integrateE P rel zr pp kummer B rep e₀ = .viaP c o h (rischK₀ PD checkTowerS o.T o.top) := by
  sorry

/-- An answer's kind (`none`: claims nothing). -/
def kindN {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → ℕ
  | .integral .. => 0 | .notElementary => 1 | .unknown => 2 | .invalidTower _ => 3

def ResultE.kind {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Option ℕ
  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r | .ranAbsW _ _ _ _ _ _ r
  | .ranGenW _ _ _ _ r => some (kindN r)
  | _ => none

/-- **C-S3b (goal; v3, re-review N-7, checklist item 11). Conservativity over ADR 0055's builder
route:** where `integrateC` (over the instance builder) answers `ranAbs` or `ranGen` (S2's run with
`PD` on a log tower), S2b answers with the same kind, for any run parameters agreeing with `PD` on
log towers at every `FQ m`, any proposers and either `kummer` (the zero-log hook runs only where
`integrateC` answers `notFree`). -/
theorem integrateE_conservative_builder (P : (m : ℕ) → RunParamsE (FQ m))
    (hag : ∀ m, AgreeOnLog (P m) PD) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (rep : FQRep) (e₀ : ExprK (FQ k)) (n : ℕ) :
    (match integrateC (⟨cfFQ rep k (nEL e₀)⟩ : RunC (FQ k) (FQ (k + nEL e₀))) e₀ with
      | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r => some (kindN r)
      | _ => none) = some n →
    (integrateE P rel zr pp kummer (towerBuilderFQ k) rep e₀).kind = some n := by
  sorry

-- C-S4 `relCert_sound`: moved verbatim to `Risch/S2b/RelSound.lean`, proved (S2b-R).

-- C-S5 `kummer_elem_iff`: moved verbatim to `Risch/S2b/Kummer.lean`, proved (S2b-R).

/-! ## M-2 (v2, v3): K1 over `K₀`, `IsK₀LogForm` (approved in principle; for sign-off) -/

section K1

variable {K₀ : Type} [Field K₀] {k' : Type} [Field k'] [Differential k']

/-- **K1-D1 over `K₀` (v2, M-2).** `α = Dc + Σ cᵢ·Dhᵢ/hᵢ` with `cᵢ ∈ K₀` (through `ι`), `hᵢ ≠ 0`. -/
def IsK₀LogForm (ι : K₀ →+* k') (α : k') : Prop :=
  ∃ (c : k') (hs : List (K₀ × k')), (∀ p ∈ hs, p.2 ≠ 0) ∧
    α = c′ + (hs.map fun p => ι p.1 * (p.2′ / p.2)).sum

/-- **(proved; the pin at `ℚ`)** at `K₀ = ℚ` it is K1-D1. -/
theorem isK₀LogForm_ofQ [CharZero k'] (α : k') :
    IsK₀LogForm (algebraMap ℚ k') α ↔ Risch.QLog.IsQLogForm α := by
  constructor
  · rintro ⟨c, hs, h0, rfl⟩
    exact ⟨c, hs, h0, by simp⟩
  · rintro ⟨c, hs, h0, rfl⟩
    exact ⟨c, hs, h0, by simp⟩

/-- **(proved; sanity, M-2)** `c·Dx/x` with a `K₀` coefficient is in `K₀`-log form (with
`c = c₀ ∈ FQ k` transcendental it is not in ℚ-log form: `x^{c₀}`, ADR 0039 M-1). -/
theorem isK₀LogForm_logDeriv (ι : K₀ →+* k') (c₀ : K₀) (x : k') (hx : x ≠ 0) :
    IsK₀LogForm ι (ι c₀ * (x′ / x)) :=
  ⟨0, [(c₀, x)], by simpa using hx, by simp⟩

/-- **(proved; sanity)** a derivative is in `K₀`-log form (`hs = []`). -/
theorem isK₀LogForm_deriv (ι : K₀ →+* k') (c : k') : IsK₀LogForm ι c′ :=
  ⟨c, [], by simp, by simp⟩

end K1

open scoped Risch in
/-- **(goal; v3, re-review M-2) The separating non-membership fact** at `K₀ = FQ 0 = ℚ(c₀)`,
`k' = ℚ(c₀, c₁)(x)` (the project's derivation `d/dx`, constants `FQ 1`), `ι` the inclusion:
`c₁/x` is **not** in `K₀`-log form (its residue at `0` is `c₁ ∉ ι(K₀)`, while `Dc` has residue `0`
and `Dh/h` an integer residue: `residue_deriv_eq_zero`, `residue_eq_zero_of_eval_ne_zero`,
`residue_div_X_sub_C` in `Risch/Rational/Residue.lean`; additivity and the log-derivative residue
are the proof's new lemmas). With `isK₀LogForm_logDeriv` (`c₀/x` is in the form) it separates the
definition from the permissive one at a `K₀ ≠ ℚ` and a nonzero derivation. -/
theorem isK₀LogForm_not_c1 [Differential (FQ 1)] [Fact (∀ c : FQ 1, c′ = 0)] :
    ¬ IsK₀LogForm ((algebraMap (FQ 1) (RatFunc (FQ 1))).comp (Risch.TB.liftHom 0 1))
      (algebraMap (FQ 1) (RatFunc (FQ 1)) (FQ.fvar 1 1) / RatFunc.X) := by
  sorry

end Risch.S2b

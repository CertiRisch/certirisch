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

section ExpStep

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **B-D1. The exp level's stage answer over `K₀`** (`LogResE` with `ℚ ↦ K₀`; as ADR 0039 v2 H-1,
`ok` carries no remainder: the run recomputes it). -/
inductive ExpResC (K₀ K : Type) [Field K₀] [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
  | no
  | err

/-- **B-D3. A coefficient RDE's answer** `Dy + fc·y = g` over a level (`RdeOutX` without
`undecided`: over `K₀` the component must decide; B1 over `K₀` is its `TotalE` obligation). -/
inductive RdeAnsK (K : Type) where
  | sol (y : K)
  | no
  | err

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **B-D2. The remainder after the exp stage** (`Dt = η₀·t`), computed by the run from `f`. -/
def remEK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Frac K :=
  letI : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -
    (roots.map (contribK (Frac.C.comp ι))).sum

/-- **B-D2. The run's check of an exp stage's `ok`:** every root sum passes `rootOkC`, and the
recomputed remainder is a Laurent polynomial in `t` (`laurentEntryX`), whose support and
coefficients the run then uses. -/
def checkOkEK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Option (Finset ℤ × (ℤ → K)) :=
  letI : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  if roots.all (rootOkC (Frac.C.comp ι)) then Risch.Exp.laurentEntryX (remEK ι η₀ f v₀ logs roots)
  else none

/-- **B-D3. The run's check of a `sol`.** -/
def rdeCheckK (fc g y : K) : Bool := decide (y′ + fc * y = g)

/-- **B-D4. One exp level** `K(t)`, `Dt = η₀·t` (`stepExpR` with `ℚ ↦ K₀` and its components as
parameters): the stage, checked; for each `i` in the support (`laurentEntryX`'s `s` excludes `0`), the coefficient RDE
`Dy + i·η₀·y = aᵢ`, each `sol` checked; then `down` on `a₀`. A failed check is an internal error,
never a `no`. -/
def stepExpK (ι : K₀ →+* K) (stage : ExpResC K₀ K) (η₀ : K) (f : Frac K)
    (rde : K → K → RdeAnsK K) (down : K → RunResC K₀ K) : RunResC K₀ (Frac K) :=
  match stage with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots =>
    match checkOkEK ι η₀ f v₀ logs roots with
    | none => .internalError
    | some (s, a) =>
      let rs : List (ℤ × RdeAnsK K) :=
        (s.sort (· ≤ ·)).map fun i => (i, rde ((i : K) * η₀) (a i))
      let bad := rs.any fun r => match r.2 with
        | .err => true
        | .sol y => !rdeCheckK ((r.1 : K) * η₀) (a r.1) y
        | .no => false
      if bad then .internalError else
      match down (a 0) with
      | .int v' logs' roots' =>
        if rs.any (fun r => match r.2 with | .no => true | _ => false) then .no else
        .int (v₀ + (rs.map fun r => match r.2 with
              | .sol y => Frac.C y * Frac.X ^ r.1
              | _ => 0).sum + Frac.C v')
          (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumC.map Frac.C))
      | .no => .no
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

end ExpStep

section Tower

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **B-D5. The run's parameters with exp steps:** ADR 0039's (`RunParamsK`, unchanged) plus the
exp level's stage and its coefficient RDE. -/
structure RunParamsE (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] extends RunParamsK K₀ where
  /-- the exp level's stage at `T.snoc (exp b)`, `Dt = Db·t` (Hermite, residues, log part) -/
  stageE : {n : ℕ} → (T : TowerK K₀ n) → (b : LvlK K₀ n) → LvlK K₀ (n + 1) →
    ExpResC K₀ (LvlK K₀ n)
  /-- the coefficient RDE `Dy + fc·y = g` on level `T` below an exp step `b` -/
  rdeE : {n : ℕ} → (T : TowerK K₀ n) → (b : LvlK K₀ n) → LvlK K₀ n → LvlK K₀ n →
    RdeAnsK (LvlK K₀ n)

/-- **B-D6. The run on every tower over `K₀`** (`runXK` with the exp case `stepExpK`). -/
def runXE (P : RunParamsE K₀) : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → RunResC K₀ (LvlK K₀ n)
  | 0, .base, f => baseRunK P.stage0 f
  | _, .snoc T (.log u _), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f (fun lc => P.LI T lc (T.D u / u))
      (runXE P T)
  | _, .snoc T (.exp b), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepExpK (LvlK.cst _) (P.stageE T b f) (T.D b) f (P.rdeE T b) (runXE P T)

/-- **B-D7. `rischK₀E`:** `rischK₀` with `runXE` (the tower check, the run, the `int` certificate
checked by `checkTowerIntegralK`). -/
def rischK₀E (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) : RischResultK T f :=
  match check T with
  | .relation w => .invalidTower w
  | .failed => .unknown
  | .regular =>
    match runXE P T f with
    | .int v logs roots =>
      if h : checkTowerIntegralK T f ⟨v, logs, roots⟩ = true then .integral ⟨v, logs, roots⟩ h
      else .unknown
    | .no => .notElementary
    | _ => .unknown

/-- **B-S1 (the obligations, soundness).** As `RunParamsK.Sound`, on **every** regular tower (not
only log towers), plus the exp components: a stage's `no` at an exp level, and a coefficient RDE's
`no` at the run's call shape (`fc = i·Db`, `i ≠ 0`: checklist item 2, call-site generality), are true
in every realization over `K₀`. -/
structure RunParamsE.SoundE (P : RunParamsE K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_no : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.log u hu)) → P.stage T u f = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.log u hu)) C L),
      ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  LI_no : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), IsRegularTowerK T →
    P.LI T lc w = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w
  stageE_no : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.exp b)) → P.stageE T b f = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.exp b)) C L),
      ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  rdeE_no : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
    IsRegularTowerK (T.snoc (.exp b)) → P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ y : L, y′ + ρ.ρ ((i : LvlK K₀ n) * T.D b) * y = ρ.ρ g
  check_relation : ∀ {n} (T : TowerK K₀ n) (w : TowerRelationK T), check T = .relation w →
    ¬ IsRegularTowerK T
  check_regular : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T

/-- **B-S2 (goal). Soundness over `K₀`, every tower:** every answer of `rischK₀E` holds in every
realization over `K₀` (S10a extended: the exp level's `no` by Liouville at an exp level, Bronstein
Thm 5.1.2 / §6.1, from `stageE_no` and `rdeE_no` on the model realization). -/
theorem rischK₀E_sound (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.SoundE.{u} check) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} (T : TowerK K₀ n)
    (f : LvlK K₀ n) (ρ : RealizationK T C L) : (rischK₀E P check T f).Holds ρ := by
  sorry

/-- **B-S1′ (the obligations, totality).** As `RunParamsK.Total` on every regular tower, plus: the
exp stage never errs and its `ok` passes the run's check with nonzero log data; the coefficient RDE
never errs at the run's call shape and its `sol` passes `rdeCheckK`. **This is where S2b's
mathematics sits** for the `K₀` instance: integrality (Part A, N4 inside `stageE_ok`), the weak
normalizer over `K₀` (`rdeE_ok`), and B1/K1 over `K₀` (`rdeE_ok` never `err` where today's run
would be `undecided`). -/
structure RunParamsE.TotalE (P : RunParamsE K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.log u hu)) →
    P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  stage0_ok : ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
    (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  LI_ne_fail : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (lc : LvlK K₀ n),
    IsRegularTowerK (T.snoc (.log u hu)) → P.LI T lc (T.D u / u) ≠ .fail
  LI_sol_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
    (b c : LvlK K₀ n), IsRegularTowerK (T.snoc (.log u hu)) →
    P.LI T p.leadingCoeff (T.D u / u) = .sol b c →
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true
  stageE_ok : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.exp b)) →
    P.stageE T b f = .no ∨ ∃ v₀ logs roots sa, P.stageE T b f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots) = some sa ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  rdeE_ok : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
    IsRegularTowerK (T.snoc (.exp b)) →
    P.rdeE T b ((i : LvlK K₀ n) * T.D b) g ≠ .err ∧
      ∀ y, P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .sol y →
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; rdeCheckK ((i : LvlK K₀ n) * T.D b) g y) = true
  check_ne_failed : ∀ {n} (T : TowerK K₀ n), check T ≠ .failed

/-- **B-S3 (goal). Totality over `K₀`, every tower:** never `unknown` (S10b extended). -/
theorem rischK₀E_total (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.TotalE check) (hreg : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T)
    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) : rischK₀E P check T f ≠ .unknown := by
  sorry

/-- **B-D5′ (v2, H-1). Agreement on log towers** (replaces v1's `toRunParamsK = PD`): the log
components of `P` are `Q`'s on log towers. Off log towers `P`'s may differ (they must, at a log
level above an exp level: `PD.LI` fails on every exp level, review CE1). -/
def AgreeOnLog (P : RunParamsE K₀) (Q : RunParamsK K₀) : Prop :=
  P.stage0 = Q.stage0 ∧
  ∀ {n} (T : TowerK K₀ n), T.IsLogTower →
    (∀ u f, P.stage T u f = Q.stage T u f) ∧ ∀ lc w, P.LI T lc w = Q.LI T lc w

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
solves `solveArr` (as `LIK`). A component: body written at S2b-M; its `ℚ` instance is today's
`(drvs combFam T).li` by `rfl` (B-S5a). -/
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

section Real
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **B-S9 (proved; checklist item 10, non-vacuity).** B-S2 quantifies over realizations over
`K₀`: every regular tower over `K₀`, **exp steps included**, has one over any embedding `κ` of `K₀`
(ADR 0039 M4's `exists_realizationK`, whose model `MO C n` covers exp steps). -/
theorem realizationK_exists_exp {n : ℕ} (T : TowerK K₀ n) (hT : IsRegularTowerK T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),
      ρ.κ = κ :=
  exists_realizationK T hT C κ

end Real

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

/-! ## B-D10, B-S5c (v2, H-2): the constant operations of the re-typed bodies, and their `ℚ` pins

The exp path's bodies re-typed in place (decision 1) take their constant readers from one record,
`ExpOps`. Their `ℚ` instance `ExpOps.ofQ` is today's readers, so each re-typed body at `ℚ` is
today's text, **by `rfl`** where its result type is unchanged (the drivers: `Tower n` is
`TowerK ℚ n` by `abbrev`; the weak normalizer's witness with `r₀ : Poly K₀`, `WeakNormEvX K` becoming
`WeakNormEvXG ℚ K`), and by a proved equality through `.toC` where a result type gains `K₀`
(`logPartT`, `expLogStage`: residues in `K₀`, `RootSumC`). The full list, each with its pin's Lean
text, is the ADR's table v2.6; the one below is written and its pin proved (`rfl`). -/

section Ops

/-- **B-D10. The constant operations** a re-typed exp-path body takes. -/
structure ExpOps (K₀ K : Type) [Field K₀] [Field K] where
  /-- rational reader (integer tests: `intOfG`, `intLimFrom`, `stripG`'s residues) -/
  toRat? : K → Option ℚ
  /-- the monic resultant's coefficients read into `K₀` (`logPartT`, the weak normalizer) -/
  readMonic : Poly K → Option (Poly K₀)
  /-- "nonzero, no positive integer root" over `K₀` (the weak normalizer's check) -/
  posInt : Poly K₀ → Bool
  /-- `K₀[z] → K[z]` -/
  liftP : Poly K₀ → Poly K

/-- **B-D10. Today's readers** (`ℚ`). -/
def ExpOps.ofQ (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.Run.ToRat K] :
    ExpOps ℚ K :=
  ⟨Risch.Run.ToRat.toRat?, Risch.Run.readMonic, Risch.Exp.noPosIntRootX, toK K⟩

/-- **B-D10. The readers over a `ConstSpan` field** (Part A), along a lawful `ToConst` (ADR 0039's
`lvlToConst` on levels). -/
def ExpOps.span (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ToConst K₀ K] (ι : K₀ →+* K) : ExpOps K₀ K :=
  ⟨fun x => (ToConst.toConst? x : Option K₀).bind spanToRat, readMonicK,
    noPosIntRootK, CompPoly.CPolynomial.mapRingHom ι⟩

/-- **B-D10 (re-types `WeakNormEvX`, `r₀ : Poly ℚ ↦ Poly K₀`).** -/
structure WeakNormEvXG (K₀ K : Type) [Field K₀] [Field K] where
  sp : SplitEvX K
  g1 : GcdEvX K
  g2 : GcdEvX K
  c : Poly K
  a : Poly K
  b : Poly K
  rs : GcdEvX K
  r₀ : Poly K₀
  A : Poly K
  B : Poly K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **B-D10 (re-types `WeakNormEvX.check` with the operations).** -/
def WeakNormEvXG.check {K₀ : Type} [Field K₀] [FastResultant K] (ops : ExpOps K₀ K) (η : Poly K)
    (f : Frac K) (e : WeakNormEvXG K₀ K) : Bool :=
  e.sp.check η f.1.den && e.g1.check e.sp.dn (Poly.polyDM η e.sp.dn) &&
    e.g2.check e.g1.qa e.g1.g && decide (f.1.den = e.g2.qa * e.c) &&
    decide (f.1.num = e.a * e.c + e.b * e.g2.qa) &&
    e.rs.check (rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa)
      (CompPoly.CPolynomial.derivative (rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa)) &&
    decide (ops.liftP e.r₀ = e.A * e.rs.qa + e.B * dz e.rs.qa) && ops.posInt e.r₀

/-- **B-S5c (proved, `rfl`; v2, H-2: a pin).** At `ℚ` with today's readers the re-typed check is
today's `WeakNormEvX.check`. -/
theorem WeakNormEvXG.check_ofQ [Risch.Run.ToRat K] [FastResultant K] (η : Poly K) (f : Frac K)
    (e : Risch.Exp.WeakNormEvX K) :
    WeakNormEvXG.check (ExpOps.ofQ K) η f ⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ =
      e.check η f :=
  rfl

end Ops

end Risch.S2b

/-! # ADR 0051 v2, Part C: the front end over the tower builder's interface, route (a), the
headline and its fallback -/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe v

variable {k : ℕ}

/-! ## C-D9–C-D12 (v2, H-3): the `notFree` route — the ledger relation, the split, irreducibility -/

section Rel

mutual
/-- `x` mentions the variable `v` (sparse polynomial). -/
def spMentions (v : ℕ) : SP → Bool
  | .c _ => false
  | .p w ts => w = v || spMentionsTs v ts
def spMentionsTs (v : ℕ) : List (ℕ × SP) → Bool
  | [] => false
  | (_, a) :: ts => spMentions v a || spMentionsTs v ts
end

/-- `x ∈ FQ m` is free of the variable `v` (a checked representative). -/
def freeOfVar (rep : FQRep) {m : ℕ} (v : ℕ) (x : FQ m) : Bool :=
  match FQOps.rep? rep x with
  | some r => !spMentions v r.n.val && !spMentions v r.d.val
  | none => false

/-- `x`'s denominator is free of `v` (its numerator may mention it). -/
def denFreeOfVar (rep : FQRep) {m : ℕ} (v : ℕ) (x : FQ m) : Bool :=
  match FQOps.rep? rep x with
  | some r => !spMentions v r.d.val
  | none => false

/-- **C-D9 (v2, H-3). A relation certificate** (a witness): the exp entry at ledger position `j`
(its symbol `σ_j = E(a_j)`), a prime `p`, and integers `ns` on the other entries with
`p·a_j = Σ nᵢ·aᵢ` (`aᵢ` the entries' exponents: `c·σᵢ` for a log entry, `a` for an exp entry). -/
structure RelCert where
  j : ℕ
  p : ℕ
  ns : List ℤ

/-- **C-D9. The relation's value side, computed by the run:** `β = Π bᵢ^{nᵢ}` over the other
entries (`b` the entry's value side: the log entry's `b`, the exp entry's symbol). -/
def RelCert.beta {K : Type} [Field K] (σ : List K) (Lg : List (LedgerE K)) (rc : RelCert) : K :=
  ((Lg.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j)).foldr
    (fun en acc => (en.1.b σ) ^ en.2 * acc) 1

/-- **C-D9. The run's check of a relation:** `p` prime, `j` an exp entry, the exponent identity
`p·a_j = Σ nᵢ·aᵢ` (`nⱼ` unused), and `β` free of `σ_j` (its variable `v`). Exponentiated in any
structure consistent with the ledger it gives `σ_j^p = β` (C-S4). -/
def RelCert.check (rep : FQRep) {m : ℕ} (v : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RelCert) : Bool :=
  decide rc.p.Prime && rc.ns.length == Lg.length &&
  -- an absolute log entry (`E(2a) = b²`) takes no part in a relation (v2: excluded, not squared)
  (Lg.zip rc.ns).all (fun en => en.2 == 0 || match en.1 with | .logK _ _ _ true => false | _ => true) &&
  (match Lg.find? (fun e => e.idx == rc.j) with
    | some (.expK _ aj) =>
      decide ((rc.p : FQ m) * aj = ((Lg.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j)).foldr
        (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0)
    | _ => false) &&
  freeOfVar rep v (rc.beta σ Lg)

/-- **C-D10 (v2, H-3). A split certificate** (a witness): `f = Σ_{i<p} σ_j^i·fᵢ + (σ_j^p − β)·g`,
the `fᵢ` free of `σ_j`, `g`'s denominators free of `σ_j` (so the specialization `σ_j ↦ s_j` is
defined on it). -/
structure SplitCert {m : ℕ} (n : ℕ) where
  fs : List (LvlK (FQ m) n)
  g : LvlK (FQ m) n

/-- The coefficients of a level element's denominators, through the levels (`coeffsF`'s denominator
half). -/
def denCoeffs {K : Type} [Field K] [DecidableEq K] [CharZero K] : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n) ++
      ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff).flatMap (denCoeffs n)

/-- **C-D10. The run's check of a split** (`top` and `β` computed by the run). -/
def SplitCert.check (rep : FQRep) {m n : ℕ} (v p : ℕ) (σj β : FQ m) (top : LvlK (FQ m) n)
    (sc : SplitCert (m := m) n) : Bool :=
  sc.fs.length == p &&
  sc.fs.all (fun fi => (coeffsF n fi).all (freeOfVar rep (m := m) v)) &&
  (denCoeffs n sc.g).all (freeOfVar rep (m := m) v) &&
  (coeffsF n sc.g).all (denFreeOfVar rep (m := m) v) &&
  decide (top = (sc.fs.zipIdx.map fun fi => LvlK.cst n σj ^ fi.2 * fi.1).sum +
    (LvlK.cst n σj ^ p - LvlK.cst n β) * sc.g)

/-- A natural `p`-th root, if exact (binary search). -/
def natRootExact (a p : ℕ) : Bool :=
  let rec go : ℕ → ℕ → ℕ → Bool
    | 0, _, _ => false
    | fuel + 1, lo, hi =>
      if lo > hi then false else
      let mid := (lo + hi) / 2
      let v := mid ^ p
      if v = a then true else if v < a then go fuel (mid + 1) hi else go fuel lo (mid - 1)
  go (Nat.log 2 a + 2) 0 a

/-- `q ∈ ℚ` is a `p`-th power in `ℚ` (numerator up to sign, and denominator, are exact powers; a
negative numerator needs `p` odd). -/
def isPowQ (q : ℚ) (p : ℕ) : Bool :=
  (q.num ≥ 0 || p % 2 = 1) && natRootExact q.num.natAbs p && natRootExact q.den p

/-- **C-D11 (v2, H-3). The irreducibility certificate** (a witness): a rational point where `β`'s
value is defined, nonzero, and not a `p`-th power in `ℚ`. Then `β` is no `p`-th power in `FQ m`
(evaluate a root `b = n/d`: `dᵖ ∼ den β` is nonzero there), so `X^p − C β` is irreducible
(`X_pow_sub_C_irreducible_of_prime`, C-S5). -/
def irrCheck (rep : FQRep) {m : ℕ} (pt : ℕ → ℚ) (p : ℕ) (β : FQ m) : Bool :=
  match FQOps.evalAt rep pt β with
  | some q => q ≠ 0 && !isPowQ q p
  | none => false

/-- **C-D12. The relation proposer** (untrusted): candidates, each checked by C-D9–C-D11; the run
takes the first that passes. -/
abbrev RelProp := ∀ {m n : ℕ}, List (FQ m) → List (LedgerE (FQ m)) → LvlK (FQ m) n →
  List (RelCert × SplitCert (m := m) n × (ℕ → ℚ))

end Rel

/-- **C-D15 (v2; the spike's whole-number relations, found on CE2 under the merged builder: a
witness certificate's ledger carries `log 1`).** The log entries whose value side is `1`: their
symbols are `0` in every reading consistent with the ledger (C-S6). The run substitutes `σᵢ ↦ 0`
before the witness and relation routes (executable substitution in `FQ(k+J)`: S2b-N). -/
def zeroLogs {K : Type} [Field K] [DecidableEq K] (Lg : List (LedgerE K)) : List ℕ :=
  Lg.filterMap fun e => match e with
    | .logK i _ b false => if b = 1 then some i else none
    | _ => none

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

/-- **C-D1 (v2). Why S2b's run claims nothing.** v2 (route (a)): a witness certificate is run
(`ranAbsW`, `ranGenW`); `notFree` remains only where no relation certificate passes, and in the
fallback run (`kummer := false`) for a radical relation. -/
inductive RefuseE where
  | builder (w : RefuseC)
  | unchecked (m : String)
  | notFree
  | undecided

/-- **C-D2 (v2). S2b's answer.** -/
inductive ResultE (rep : FQRep) (e₀ : ExprK (FQ k)) where
  | viaP (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (r : RischResultK o.T o.top)
  | ranAbs (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  | ranGen (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- **(v2, H-3, route (a))** a witness certificate with a descent, run; realized in an extension -/
  | ranAbsW (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  /-- **(v2, H-3, route (a))** a witness certificate without a descent, run -/
  | ranGenW (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- **(v2, H-3, route (a), the spike's W-2)** a non-free ledger with a checked radical relation
  `σ_j^p = β` and split `top = Σ σ_jⁱ·fᵢ + (σ_j^p − β)·g`: each `fᵢ` run (C-S4, C-S5) -/
  | ranRel (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (rc : RelCert) (sc : SplitCert (m := k + nEL e₀) o.n)
      (parts : List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f))
  | refused (why : RefuseE)

/-- The symbol `σ_j`'s variable in `FQ (k + J)` (`symsFQ`). -/
def symVar (k j : ℕ) : ℕ := k + 1 + j

/-- **C-D3 (v2, M-1, H-3). S2b's run**, over its run parameters `P` (`RunParamsE.dyn` in the
headline; stubs in the tests, M-1), a relation proposer `rel` (untrusted), and `kummer` (route (a)'s
`notFree` half; `false` is the fallback's run, C-S2F). Consumes any `TowerBuilderFQ` through its
interface. -/
def integrateE (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (kummer : Bool)
    (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) : ResultE rep e₀ :=
  match buildS e₀ with
  | some c =>
    match h : repOfS e₀ c with
    | .ok o => .viaP c o h (rischK₀E (P k) checkTowerS o.T o.top)
    | .error _ => fromBuilder
  | none => fromBuilder
where
  fromBuilder : ResultE rep e₀ :=
    let cf := cfFQ rep k (nEL e₀)
    match B.build rep e₀ with
    | .error w => .refused (.builder w)
    | .ok c =>
      match h : repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
      | .error m => .refused (.unchecked m)
      | .ok o =>
        match hd : o.descent with
        | some (T₀, top₀) =>
          let r := rischK₀E (P k) checkTowerS T₀ top₀
          if c.hasW then .ranAbsW c o h T₀ top₀ hd r else .ranAbs c o h T₀ top₀ hd r
        | none =>
          if ledgerFreeB cf o.ledger then
            let r := rischK₀E (P (k + nEL e₀)) checkTowerS o.T o.top
            if c.hasW then .ranGenW c o h hd r else .ranGen c o h hd r
          else if !kummer then .refused .notFree
          else
            let ok := fun (cand : RelCert × SplitCert (m := k + nEL e₀) o.n × (ℕ → ℚ)) =>
              let rc := cand.1
              let v := symVar k rc.j
              let β := rc.beta cf.σ o.ledger
              rc.check rep v cf.σ o.ledger && irrCheck rep cand.2.2 rc.p β &&
                cand.2.1.check rep v rc.p (cf.σ.getD rc.j 0) β o.top
            match (rel cf.σ o.ledger o.top).find? ok with
            | none => .refused .notFree
            | some (rc, sc, _) =>
              .ranRel c o h hd rc sc (sc.fs.map fun fi =>
                ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)

/-! ## C-D4 (v2): meaning, hypotheses (C-S1's fix), decided -/

section Meaning

variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]

/-- The subring `ι(K₀)[σ]` (ADR 0055's `CertInA` domain). -/
abbrev SubR {K₀ K : Type} [Field K] (ι : K₀ → K) (σ : List K) : Subring K :=
  Subring.closure (Set.range ι ∪ {y | y ∈ σ})

/-- **C-D4a (v2, C-S1's fix). The ledger, read through a specialization `ψ` of `ι(K₀)[σ]`** (a
polynomial evaluation: it exists for any values `s`, unlike TB-D7's `κ'` on the whole field). -/
def LedgerInA {K₀ K : Type} [Field K₀] [Field K] (ι : K₀ → K) (σ : List K) (Lg : List (LedgerE K))
    (κ : K₀ →+* C) (s : List C) (S : ExpLog L) : Prop :=
  ∃ ψ : SubR ι σ →+* C,
    (∀ c₀ (h : ι c₀ ∈ SubR ι σ), ψ ⟨ι c₀, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∀ h : σ.getD i 0 ∈ SubR ι σ, ψ ⟨σ.getD i 0, h⟩ = s.getD i 0) ∧
    ∀ ent ∈ Lg, ∃ (ha : ent.a σ ∈ SubR ι σ) (hb : ent.b σ ∈ SubR ι σ),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true =>
            S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩)

/-- **C-D4b (v2, H-3).** An element specializes under `ψ`: a multiple by an element of the subring
with nonzero image lies in the subring (so `ψ` extends to it). -/
def InSpec {K₀ K : Type} [Field K] (ι : K₀ → K) (σ : List K) (ψ : SubR ι σ →+* C) (x : K) : Prop :=
  ∃ (y : K) (hy : y ∈ SubR ι σ) (_ : y * x ∈ SubR ι σ), ψ ⟨y, hy⟩ ≠ 0

/-- **C-D4c (v2, H-3, route (a)). A log-closed extension of the structure** in which a hypothesis
`hyp` holds (the witness generators' logs are realized there; the review of ADR 0055 v2's H3
route). -/
def WitExt (S : ExpLog L) (hyp : (L' : Type v) → [Field L'] → [Differential L'] → [Algebra L L'] →
    ExpLog L' → Prop) : Prop :=
  ∃ (L' : Type v) (_ : Field L') (_ : Differential L') (_ : Algebra L L') (S' : ExpLog L'),
    (∀ y : L, (algebraMap L L' y)′ = algebraMap L L' y′) ∧
    (∀ a ∈ S.A, algebraMap L L' a ∈ S'.A ∧ S'.E (algebraMap L L' a) = algebraMap L L' (S.E a)) ∧
    hyp L' S'

/-- **C-D4 (v2). What an answer means** (claims about `L`; for `ranRel`, integral iff every part
is, not elementary if some part is not). -/
def ResultE.Holds {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* C) (S : ExpLog L) (X : L) :
    ResultE rep e₀ → Prop
  | .viaP _ o _ r | .ranGen _ o _ _ r | .ranGenW _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .ranAbs _ _ _ T₀ _ _ r | .ranAbsW _ _ _ T₀ _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK T₀
    | .unknown => True
  | .ranRel _ _ _ _ _ _ parts =>
    (parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true →
      HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)) ∧
    (parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true →
      ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X))
  | .refused _ => True

/-- An answer's `integral`-ness. -/
def isIntegral {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → Bool
  | .integral .. => true
  | _ => false

/-- **C-D4 (v2; C-S1's fix, the lead's decision on the spike). The hypotheses an answer needs.**
- `viaP`, `ranAbs`: as v1 (`viaP` none: ADR 0044's `repOfS_sound` realizes any checked tower,
  exp steps included, L-4; `ranAbs` TB-D7's).
- `ranGen`: **`integral` needs only the subring specialization** (`CertInA` and `LedgerInA`: any
  values, unconditional); **`notElementary` needs TB-D7's `κ'` on the whole field `FQ(k+J)`**: the
  symbols' values algebraically independent over `κ(FQ k)` (the Schanuel boundary; narrowing it to
  the zero set of the polynomial that witnessed non-elementarity is a later ADR's).
- `ranAbsW`, `ranGenW`: the same, in a log-closed extension `L' ⊇ L` (`WitExt`).
- `ranRel`: the subring specialization with the split's data specializing (`InSpec`); for a
  `notElementary`, also `κ'` on `FQ(k+J)` consistent with the ledger **without** `σ_j`'s entry
  (the parts do not mention `σ_j`). -/
def ResultE.Hyp {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* C) (S : ExpLog L) :
    ResultE rep e₀ → Prop
  | .ranAbs c o _ _ _ _ _ => LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ S ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ S s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S
  | .ranGen c o _ _ r =>
      if isIntegral r then
        ∃ s, CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S ∧
          LedgerInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ o.ledger κ s S
      else ∃ κ' : FQ (k + nEL e₀) →+* C, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ
          ((cfFQ rep k (nEL e₀)).σ.map κ') S
  | .ranAbsW c o _ _ _ _ _ => WitExt S fun L' _ _ _ S' =>
      letI : Algebra C L' := ((algebraMap L L').comp (algebraMap C L)).toAlgebra
      LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ S' ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ S' s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S'
  | .ranGenW c o _ _ r => WitExt S fun L' _ _ _ S' =>
      letI : Algebra C L' := ((algebraMap L L').comp (algebraMap C L)).toAlgebra
      if isIntegral r then
        ∃ s, CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S' ∧
          LedgerInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ o.ledger κ s S'
      else ∃ κ' : FQ (k + nEL e₀) →+* C, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S' ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ
          ((cfFQ rep k (nEL e₀)).σ.map κ') S'
  | .ranRel c o _ _ rc sc parts =>
      (∃ s, CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S ∧
        LedgerInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ o.ledger κ s S ∧
        ∃ ψ : SubR (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ →+* C,
          ∀ x ∈ (sc.fs.flatMap (coeffsF o.n)) ++ coeffsF o.n sc.g,
            InSpec (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ ψ x) ∧
      (parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true →
        ∃ κ' : FQ (k + nEL e₀) →+* C, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
          LedgerConsistent (cfFQ rep k (nEL e₀)).σ
            (o.ledger.filter fun ent => ent.idx ≠ rc.j) κ' S)
  | _ => True

end Meaning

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

/-- **C-D6. The scope** (R1; decision 4: `sfIn` only). -/
def S2bIn (e₀ : ExprK (FQ k)) : Prop := InTransClass e₀ ∧ sfIn e₀ = true

/-- **C-D7.** -/
def RefuseE.Meaning (S : ExprK (FQ k) → Prop) (e₀ : ExprK (FQ k)) : RefuseE → Prop
  | .builder w => w.Meaning e₀
  | _ => ¬ (ValidC e₀ ∧ S e₀)

open Risch.Analytic in
/-- **C-D8 (v2). ADR 0052's `CompleteOn` (A-D6) for exp towers over `FQ k`.** No
`refused_of_invalid` field (decision 3, the lead: an input defined in no `cS r` at real parameter
values is outside `InTransClass`, so outside every scope here; `sound` assumes `Defined`). -/
structure ExpCompleteOn {rep : FQRep} (S : ExprK (FQ k) → Prop)
    (run : (e₀ : ExprK (FQ k)) → ResultE rep e₀) : Prop where
  sound : ∀ (e₀ : ExprK (FQ k)) (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (κ : FQ k →+* C), (∀ c : C, (algebraMap C L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
    e₀.Defined ((algebraMap C L).comp κ) S X → (run e₀).Hyp κ S → (run e₀).Holds κ S X
  total : ∀ e₀, ValidC e₀ → S e₀ → (run e₀).Decided
  refused_meaning : ∀ e₀ why, run e₀ = .refused why → why.Meaning S e₀

/-- **C-D13. The relation proposer of the headline** (untrusted, computable; body at S2b-N: the
ledger's exponents' `ℚ`-relations by `spanQS`, the split by reduction modulo `σ_j^p − β` and
norms). -/
def relDyn : RelProp := sorry

/-! ## C-S1–C-S5 (v2) -/

open Risch.Analytic in
/-- **C-S1 (goal; v2, the fix).** At real parameter values the hypotheses of every `viaP` and
`ranAbs` answer, and of **every `integral` answer**, hold on in-scope inputs. (`notElementary` on
`ranGen`/`ranGenW`/`ranRel` needs the symbols' values independent: the Schanuel boundary, stated
in `Hyp`; v1's C-S1 was false there, the spike W-3: `x·log 2` at `κ(c₀) = log 2`.) -/
theorem hyp_real (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hcase : match integrateE (fun m => RunParamsE.dyn (FQ m)) relDyn true B rep e₀ with
      | .viaP .. | .ranAbs .. | .ranAbsW .. => True
      | .ranGen _ _ _ _ r | .ranGenW _ _ _ _ r => isIntegral r = true
      | .ranRel _ _ _ _ _ _ parts => parts.all (fun pr => isIntegral pr.2) = true
      | .refused _ => True) :
    (integrateE (fun m => RunParamsE.dyn (FQ m)) relDyn true B rep e₀).Hyp κ (cS r) := by
  sorry

/-- **C-S2 (goal). The headline (route (a)): S2b is `CompleteOn` its scope**, for every tower
builder meeting the interface (so `towerBuilderFQ k`, TB-S9), every representative. -/
theorem integrateE_completeOn (B : TowerBuilderFQ k) (rep : FQRep) :
    ExpCompleteOn S2bIn (integrateE (fun m => RunParamsE.dyn (FQ m)) relDyn true B rep) := by
  sorry

/-- **C-D14 (v2, the lead's instruction on H-3). The fallback's sub-scope** (input-only, R1): every
exp's argument carries its logs with integer coefficients only (`n·log u`, `n ∈ ℤ`, or a log-free
term), so no ledger symbol can meet a radical relation (`E(q·log b)` with `q ∉ ℤ`). -/
def intLogArg : ExprK (FQ k) → Bool
  | .add a b => intLogArg a && intLogArg b
  | .neg a => intLogArg a
  | .mul (.cst c) (.log _) => (spanToRat c).any (·.den = 1)
  | .mul (.log _) (.cst c) => (spanToRat c).any (·.den = 1)
  | .log _ => true
  | e => !(e.subterms.any fun s => match s with | .log _ => true | _ => false)

def expLogInt (e₀ : ExprK (FQ k)) : Bool :=
  e₀.subterms.all fun s => match s with | .exp a => intLogArg a | _ => true

def S2bInF (e₀ : ExprK (FQ k)) : Prop := S2bIn e₀ ∧ expLogInt e₀ = true

/-- **C-S2F (goal; the fallback headline).** **Signed off only if route (a)'s `notFree` half
(S2b-N) fails at build**: the run without the radical split (`kummer := false`; integer relations
are still the builder's re-basing) is `CompleteOn` the sub-scope `S2bInF`. Its proof obligation
beyond C-S2's: on `S2bInF` no certificate's ledger is non-free (a radical relation needs a
non-integer coefficient on a log in an exp's argument). If route (a)'s **witness** half fails, no
input-only sub-scope excluding witness generators is known (they come from multi-piece log splits,
in pure log inputs too); that case would come back to the lead. -/
theorem integrateE_completeOn_fallback (B : TowerBuilderFQ k) (rep : FQRep) :
    ExpCompleteOn S2bInF (integrateE (fun m => RunParamsE.dyn (FQ m)) relDyn false B rep) := by
  sorry

/-- **C-S3 (goal; v2, H-1: agreement on log towers).** Where ADR 0044's checked producer gives a
log tower, S2b's answer is ADR 0044's, for any run parameters agreeing with `PD` on log towers. -/
theorem integrateE_conservative (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (kummer : Bool)
    (hag : AgreeOnLog (P k) PD) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true)
    (hb : buildS e₀ = some c) :
    integrateE P rel kummer B rep e₀ = .viaP c o h (rischK₀ PD checkTowerS o.T o.top) := by
  sorry

/-- **C-S4 (goal; v2, H-3). A checked relation holds under every specialization consistent with
the ledger:** `ψ(σ_j)^p = Π_{i ≠ j} ψ(bᵢ)^{nᵢ}` (exponentiate `p·a_j = Σ nᵢ·aᵢ` with `E_add`;
`ψ(σ_j) = E(ψ a_j)` since `j` is an exp entry; no absolute log entry takes part, by the check). -/
theorem relCert_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RelCert) (hc : rc.check rep (symVar k rc.j) σ Lg = true) {K₀ : Type} [Field K₀]
    {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L] (ι : K₀ → FQ m)
    (S : ExpLog L) (ψ : SubR ι σ →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ SubR ι σ) (hb : ∀ ent ∈ Lg, ent.b σ ∈ SubR ι σ)
    (hE : ∀ ent (h : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent h⟩) ∈ S.A ∧
      S.E (algebraMap C L (ψ ⟨_, ha ent h⟩)) = algebraMap C L (ψ ⟨_, hb ent h⟩))
    (hj : σ.getD rc.j 0 ∈ SubR ι σ) :
    algebraMap C L (ψ ⟨_, hj⟩) ^ rc.p =
      ((Lg.attach.zip rc.ns).filter (fun en => en.1.1.idx ≠ rc.j)).foldr
        (fun en acc => algebraMap C L (ψ ⟨en.1.1.b σ, hb _ en.1.2⟩) ^ en.2 * acc) 1 := by
  sorry

/-- **C-S5 (goal; v2, H-3; the spike's W-2). The Kummer descent:** with `X^p − β` irreducible
(`irrCheck`, `X_pow_sub_C_irreducible_of_prime`) and `f = Σ αⁱ fᵢ` over a differential field `F₀`
with `α^p = β`, `α′ = 0`: `f` has an elementary integral (new constants allowed) iff every `fᵢ`
does (⇐ by linearity; ⇒ by the conjugates `α ↦ ζᵏα` and `isLiouville_of_finiteDimensional`).
Stated on Mathlib's `AdjoinRoot`; the run computes over `FQ(k+J)` only. -/
theorem kummer_elem_iff {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀] (p : ℕ)
    (hp : p.Prime) (β : F₀) (hβ : β′ = 0) (hirr : ∀ b : F₀, b ^ p ≠ β)
    {F : Type} [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (α : F) (hα : α ^ p = algebraMap F₀ F β) (hα' : α′ = 0)
    (fs : Fin p → F₀) :
    HasElementaryIntegralAnyConstants F (∑ i : Fin p, α ^ (i : ℕ) * algebraMap F₀ F (fs i)) ↔
      ∀ i, HasElementaryIntegralAnyConstants F₀ (fs i) := by
  sorry

/-! ## M-2 (v2): K1 over `K₀`, `IsK₀LogForm` (approved in principle; for sign-off with v2) -/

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

end Risch.S2b

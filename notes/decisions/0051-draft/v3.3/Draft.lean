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


namespace Risch.TB

open Risch Risch.FF LocalSpecF

/-- **C-D17c′ (v3.3, R-2). `κ` outside the span of `bs` at a point**: every value defined and
nonzero, the exponent vectors exist, and `κ`'s vector is outside the `ℚ`-span of `bs`'s. Unlike
`indepAt`, it says nothing about `bs` itself, so a dependent prefix does not block it. -/
def outSpanAt (rep : FQRep) (pt : ℕ → ℚ) {m : ℕ} (bs : List (FQ m)) (κ : FQ m) : Bool :=
  match (bs ++ [κ]).mapM (FQOps.evalAt rep pt) with
  | none => false
  | some qs =>
    if qs.any (· = 0) then false else
    match FQOps.expVecs qs with
    | none => false
    | some vs =>
      let pre := vs.take bs.length
      (Risch.S2.spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)).isNone

section LastSpan
variable {V : Type} [Field V] [CharZero V]

/-- A vector outside the span of the earlier ones has coefficient `0` in every vanishing
combination. -/
theorem last_zero_of_not_span (n : ℕ) (g : Fin (n + 1) → V)
    (hg : ∀ r : Fin n → ℚ, (∑ j, (r j : V) * g j.castSucc) ≠ g (Fin.last n))
    (m : Fin (n + 1) → ℚ) (hm : ∑ i, (m i : V) * g i = 0) : m (Fin.last n) = 0 := by
  by_contra hl
  rw [Fin.sum_univ_castSucc] at hm
  apply hg (fun j => - m j.castSucc / m (Fin.last n))
  have hl' : ((m (Fin.last n) : ℚ) : V) ≠ 0 := by exact_mod_cast hl
  have e : g (Fin.last n) = - (∑ i : Fin n, (m i.castSucc : V) * g i.castSucc) /
      (m (Fin.last n) : V) := by
    field_simp
    linear_combination hm
  rw [e, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; field_simp

end LastSpan

/-- **C-S9a′ (v3.3, R-2; proved).** `outSpanAt` is sound for every representative and point: in every
multiplicative relation modulo `±1` among `bs ++ [κ]`, `κ`'s exponent is `0`. -/
theorem outSpanAt_sound (rep : FQRep) (k J : ℕ) (pt : ℕ → ℚ) (bs : List (FQ (k + J)))
    (κ : FQ (k + J)) (hpt : outSpanAt rep pt bs κ = true) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0 := by
  intro m hm
  unfold outSpanAt at hpt
  split at hpt
  · cases hpt
  rename_i qs hqs
  split_ifs at hpt with hz
  split at hpt
  · cases hpt
  rename_i vs hvs
  obtain ⟨hl, hev⟩ := mapM_some _ (bs ++ [κ]) qs hqs
  have hq0 : ∀ q ∈ qs, q ≠ 0 := fun q hq h0 => hz (List.any_eq_true.mpr ⟨q, hq, by simp [h0]⟩)
  -- the point's specialization of the fraction field
  obtain ⟨P, hP⟩ := exists_evalSpec (R := MvPolynomial (Fin (k + J + 1)) ℤ) (Fr := FQpair.Fk (k + J))
    (evPt pt)
  have hval : ∀ i : Fin (bs ++ [κ]).length, FQ.toFrac ((bs ++ [κ]).get i) ∈ P.A ∧
      F P (FQ.toFrac ((bs ++ [κ]).get i)) = qs.get (Fin.cast hl.symm i) :=
    fun i => evalAt_spec rep pt FQ.toFrac (fun r => rfl) P hP (hev i)
  -- the relation survives: `(Π qᵢ^{mᵢ})² = 1`
  have hrelq : (∏ i : Fin (bs ++ [κ]).length, qs.get (Fin.cast hl.symm i) ^ m i) ^ 2 = 1 := by
    have hzp : ∀ i : Fin (bs ++ [κ]).length, FQ.toFrac ((bs ++ [κ]).get i) ^ m i ∈ P.A ∧
        F P (FQ.toFrac ((bs ++ [κ]).get i) ^ m i) = qs.get (Fin.cast hl.symm i) ^ m i := fun i => by
      obtain ⟨h1, h2⟩ := hval i
      obtain ⟨h3, h4⟩ := zpow_mem h1 (m i) (fun _ => by rw [h2]; exact hq0 _ (List.get_mem _ _))
      exact ⟨h3, by rw [h4, h2]⟩
    obtain ⟨hpA, hpF⟩ := prod_mem (P := P) (fun i => (hzp i).1)
    have e1 : (∏ i, FQ.toFrac ((bs ++ [κ]).get i) ^ m i) ^ 2 = 1 := by
      have := congrArg FQ.toFracHom hm
      rw [map_one, map_pow, map_prod] at this
      have h' : ∀ i, FQ.toFracHom ((bs ++ [κ]).get i ^ m i) = FQ.toFrac ((bs ++ [κ]).get i) ^ m i :=
        fun i => FQ.toFrac_zpow _ _
      simp only [h'] at this
      exact this
    have e2 := congrArg (F P) e1
    rw [(LocalSpecF.pow_mem hpA 2).2, hpF, F_one, Finset.prod_congr rfl (fun i _ => (hzp i).2)] at e2
    exact e2
  -- absolute values, then the coprime base
  have habs : ∏ i : Fin (bs ++ [κ]).length, |qs.get (Fin.cast hl.symm i)| ^ m i = 1 := by
    have h1 : |∏ i : Fin (bs ++ [κ]).length, qs.get (Fin.cast hl.symm i) ^ m i| ^ 2 = 1 := by
      rw [sq_abs]; exact hrelq
    rw [pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, Finset.abs_prod] at h1
    simpa [abs_zpow] using h1
  obtain ⟨ps, hcop, hgt, E, hE, hvsEq⟩ := expVecs_spec hvs
  have hpos : ∀ j : Fin ps.length, ((ps.get j : ℕ) : ℚ) ≠ 0 := fun j => by
    have := hgt (ps.get j) (List.get_mem ps j); exact_mod_cast (by omega : ps.get j ≠ 0)
  have hsum0 : ∀ (a : ℚ) (ha : a ≠ 0) (c : Fin (bs ++ [κ]).length → ℤ),
      ∏ i, a ^ c i = a ^ (∑ i, c i) := by
    intro a ha c
    induction (Finset.univ : Finset (Fin (bs ++ [κ]).length)) using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]
  set c : Fin ps.length → ℤ := fun j => ∑ i : Fin (bs ++ [κ]).length, E (qs.get (Fin.cast hl.symm i)) j * m i
  have hc : c = 0 := by
    refine coprime_zpow_eq_one hcop hgt c ?_
    rw [← habs]
    simp_rw [fun i : Fin (bs ++ [κ]).length => hE _ (List.get_mem qs (Fin.cast hl.symm i)), ← Finset.prod_zpow,
      ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => (hsum0 _ (hpos j) _).symm
  -- the vectors' combination vanishes
  have hlv : vs.length = (bs ++ [κ]).length := by rw [hvsEq, List.length_map, hl]
  have hget : ∀ i : Fin vs.length, vs.get i = ∑ j : Fin ps.length,
      LvlK.cst 0 ((E (qs.get (Fin.cast (hlv.trans hl.symm) i)) j : ℤ) : ℚ) * LvlK.x 0 ^ (j : ℕ) := by
    intro i
    simp only [List.get_eq_getElem]
    rw [List.getElem_of_eq hvsEq, List.getElem_map]
    rfl
  have hcomb : ∑ i : Fin vs.length, ((m (Fin.cast hlv i) : ℚ) : LvlK ℚ 0) * vs.get i = 0 := by
    simp_rw [hget, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have hcj := congrFun hc j
    simp only [c, Pi.zero_apply] at hcj
    have : ∑ i : Fin vs.length, ((m (Fin.cast hlv i) : ℚ) : LvlK ℚ 0) *
        LvlK.cst 0 ((E (qs.get (Fin.cast (hlv.trans hl.symm) i)) j : ℤ) : ℚ) =
        LvlK.cst 0 ((∑ i : Fin (bs ++ [κ]).length, E (qs.get (Fin.cast hl.symm i)) j * m i : ℤ) : ℚ) := by
      rw [← Fin.sum_congr' _ hlv]
      push_cast
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, show Fin.cast (hlv.trans hl.symm) i = Fin.cast hl.symm (Fin.cast hlv i) from
        Fin.ext rfl, map_intCast, map_intCast]
      ring
    rw [this, hcj]; simp
  -- the last vector is outside the span of the earlier ones
  have hn : vs.length = bs.length + 1 := by rw [hlv]; simp
  have hlt : (vs.take bs.length).length = bs.length := by simp only [List.length_take]; omega
  have hz := last_zero_of_not_span bs.length (fun i => vs.get (Fin.cast hn.symm i)) (fun r hr => by
    rw [Option.isNone_iff_eq_none] at hpt
    apply (Risch.S2.spanQS_spec _ _).2 hpt (fun j => r (Fin.cast hlt j))
    rw [List.getD_eq_getElem _ _ (by omega)]
    show _ = vs.get (Fin.cast hn.symm (Fin.last bs.length))
    rw [← hr, combQK, ← Fin.sum_congr' _ hlt.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [List.get_eq_getElem, List.getElem_take]
    rfl)
    (fun i => (m (Fin.cast (hn.symm.trans hlv) i) : ℚ)) (by
      rw [← hcomb, ← Fin.sum_congr' _ hn.symm]
      rfl)
  have he : (Fin.cast (hn.symm.trans hlv) (Fin.last bs.length)) = ⟨bs.length, by simp⟩ := Fin.ext rfl
  rw [he] at hz
  exact_mod_cast hz

/-- **(v3.3, R-2; proved) Induction over prefixes**: if in every relation among `bs`'s first `i + 1`
entries the `i`-th exponent is `0`, for every `i`, then `bs` is multiplicatively independent modulo
`±1`. -/
theorem indep_of_prefixes {K : Type*} [Field K] (bs : List K)
    (h : ∀ i (hi : i < bs.length), ∀ m : Fin (bs.take i ++ [bs.getD i 0]).length → ℤ,
      (∏ j, (bs.take i ++ [bs.getD i 0]).get j ^ m j) ^ 2 = 1 → m ⟨i, by simp; omega⟩ = 0) :
    ∀ m : Fin bs.length → ℤ, (∏ j, bs.get j ^ m j) ^ 2 = 1 → m = 0 := by
  intro m hm
  let M : ℕ → ℤ := fun j => if hj : j < bs.length then m ⟨j, hj⟩ else 0
  let f : ℕ → K := fun j => bs.getD j 0 ^ M j
  have hprod : ∏ j : Fin bs.length, bs.get j ^ m j = ∏ j ∈ Finset.range bs.length, f j := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [f, M, j.isLt]
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  have key : ∀ t, ∀ i (hi : i < bs.length), bs.length - 1 - i < t → m ⟨i, hi⟩ = 0 := by
    intro t
    induction t with
    | zero => intro i hi h0; omega
    | succ t ih =>
      intro i hi hit
      have hup : ∀ j, i < j → (hjn : j < bs.length) → M j = 0 := fun j hij hjn => by
        simp only [M, hjn]; exact ih j hjn (by omega)
      have hlen : (bs.take i ++ [bs.getD i 0]).length = i + 1 := by simp; omega
      have hget : ∀ j : Fin (bs.take i ++ [bs.getD i 0]).length,
          (bs.take i ++ [bs.getD i 0]).get j = bs.getD j 0 := by
        intro j
        have hj : (j : ℕ) < i + 1 := by have := j.isLt; omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · rw [List.get_eq_getElem, List.getElem_append_left (by simp; omega), List.getElem_take]
          exact (List.getD_eq_getElem _ _ (by omega)).symm
        · simp [hj, show (bs.take i).length = i by simp; omega]
      have hsub : Finset.range (i + 1) ⊆ Finset.range bs.length := fun x hx =>
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))
      have hrel := h i hi (fun j => M j) (by
        have e : ∏ j : Fin (bs.take i ++ [bs.getD i 0]).length,
            (bs.take i ++ [bs.getD i 0]).get j ^ M j = ∏ j ∈ Finset.range (i + 1), f j := by
          rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_congr' _ hlen.symm]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hget]; rfl
        rw [e, Finset.prod_subset hsub, ← hprod]
        · exact hm
        · intro j hj hj'
          simp only [Finset.mem_range] at hj hj'
          simp [f, hup j (by omega) hj])
      simpa [M, hi] using hrel
  funext i
  exact key bs.length i i.isLt (by omega)

end Risch.TB

/-! # ADR 0051 v3, Part C: the front end over the tower builder's interface, route (a), the
headline on its re-derived scope (the lead's split, 2026-11-30) -/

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

/-- **C-D16 (v3, re-review N-1). The tower is free of the variable `v`:** every step's datum (a
log's argument, an exp's argument) has coefficients free of `v`. The derivation of `FQ m` is zero
(the symbols are constants), so the generators' derivatives are then free of `v` too, and the parts
of a split run over a differential subfield not containing `σ_j` (C-S5's `DifferentialAlgebra F₀ F`;
the review's `eC = exp((σ² − 2)·x)/x` violates it). -/
def towerFreeOfVar (rep : FQRep) {m : ℕ} (v : ℕ) : {n : ℕ} → TowerK (FQ m) n → Bool
  | 0, .base => true
  | n + 1, .snoc T (.log u _) => towerFreeOfVar rep v T && (coeffsF n u).all (freeOfVar rep v)
  | n + 1, .snoc T (.exp b) => towerFreeOfVar rep v T && (coeffsF n b).all (freeOfVar rep v)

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

/-- **C-D15′ (v3, re-review "the two new findings": the hook in the run's body now). The zero-log
rebuild** (untrusted, like `rel`): given the input and the symbols `zeroLogs` found (`E(c·σᵢ) = 1`,
so `σᵢ = 0` by C-S6), propose a certificate for the **same input** in which those symbols are `0`
(no `log 1` entry). The run re-checks it with ADR 0055's checker (`repOfC`) and uses it only if it
passes and its ledger has no zero log entry, so soundness holds for any proposer (rule 9c). The
headline's instance `zrDyn` is S2b-W's (the builder re-run with the substitution). -/
abbrev ZeroRebuild (k : ℕ) :=
  FQRep → (e₀ : ExprK (FQ k)) → List ℕ → Option (RepCertC (FQ k) (FQ (k + nEL e₀)))

/-- The rebuild that proposes nothing (the guards' stand-in: the run is then v2's on `log 1`). -/
def zrNone : ZeroRebuild k := fun _ _ _ => none

/-! ## C-D17 (v3.1, the lead's decision on the scope failure: option A, made complete) -/

/-- **C-D17a. A point proposer** (untrusted, like `rel` and `zr`): given the log entries' arguments,
propose rational points. The run re-checks every point with `outSpanAt` (v3.3), so soundness holds
for any proposer (C-S9b; rule 9c). -/
abbrev PtProp := FQRep → ∀ {m : ℕ}, List (FQ m) → List (ℕ → ℚ)

/-- The proposer that proposes nothing (the run is then v3's: `ledgerFreeB` alone). -/
def ptNone : PtProp := fun _ _ _ => []

/-- `ℕ → ℤ`, onto: `0, −1, 1, −2, 2, …`. -/
def zz (n : ℕ) : ℚ := if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) else -(((n + 1) / 2 : ℕ) : ℚ)

/-- The `i`-th component of `n` under iterated `Nat.unpair`. -/
def ptComp : ℕ → ℕ → ℕ
  | n, 0 => n.unpair.1
  | n, i + 1 => ptComp n.unpair.2 i

/-- **C-D17b. The enumeration of integer points**: every finitely supported point of `ℤ^ℕ` is
`ptEnum n` for some `n` (as `Nat.unpair` is onto). -/
def ptEnum (n : ℕ) : ℕ → ℚ := fun i => zz (ptComp n i)

/-- **C-D17c (v3.3, R-2: per entry). A point decides an entry** `κ` against the entries before it,
`bs`, if at it `κ`'s exponent vector is outside the span of `bs`'s (`outSpanAt`, sound by itself:
C-S9a′), or `relAt` gives a relation that the builder's exact check accepts (`npowB` in `FQ m`, not
at the point). v3.1's `decAt` asked `indepAt` of the whole prefix, so after a dependent prefix no
later entry could be decided (re-review R-2: `[2, 4, 3]`, `[−1, 2]`). -/
def decEntry (rep : FQRep) (pt : ℕ → ℚ) {m : ℕ} (bs : List (FQ m)) (κ : FQ m) : Bool :=
  outSpanAt rep pt bs κ || (FQOps.relAt rep pt bs κ).isSome

/-- The search with fuel (the guards' instance): for each entry, the first of
`ptEnum 0, …, ptEnum (F − 1)` that decides it against the entries before it. -/
def ptFuel (F : ℕ) : PtProp := fun rep _ bs =>
  (List.range bs.length).filterMap fun i =>
    ((List.range F).find? fun n => decEntry rep (ptEnum n) (bs.take i) (bs.getD i 0)).map ptEnum

/-- **C-S9c (goal; S2b-P; v3.3, R-2: per entry). The search terminates**: for every `bs` and `κ`
whose entries are nonzero with checked representatives, some enumerated integer point decides `κ`
against `bs`, **whatever `bs`'s own dependence**. Proof plan (v3.8, v3.10): the subgroup that
`bs ++ [κ]` generates in `FQ m^× / ±1` is free of finite rank; at a point where the specialization
is defined and injective on it (P4–P6), and with `expVecs`' fuel from the size (ADR 0055
amendment F), either `κ`'s vector is outside the span of `bs`'s (if `κ` is generically
independent of `bs`), or any span coefficients at the point are a generic relation, which `relAt`'s
exact check accepts. Not "all but finitely many points on a line" (`[2, c₀ + 1]`, guarded). -/
theorem exists_decPt (rep : FQRep) {m : ℕ} (bs : List (FQ m)) (κ : FQ m)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (FQOps.rep? rep b).isSome) :
    ∃ n, decEntry rep (ptEnum n) bs κ = true := by
  sorry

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

/-- **C-D17e (v3.3: per entry). Ledger freedom at given points**: `ledgerFreeB`'s two halves, with
each log entry certified outside the span of the entries before it (`outSpanAt`) at some point of
`pts`. Whole-list independence follows by induction over prefixes (`indep_of_prefixes`). -/
def ledgerFreeAt (rep : FQRep) (k J : ℕ) (pts : List (ℕ → ℚ)) (L : List (LedgerE (FQ (k + J)))) :
    Bool :=
  let cf := cfFQ rep k J
  let bs := L.filterMap fun e => match e with | .logK _ _ bb _ => some bb | _ => none
  let as := L.map (·.a cf.σ)
  (List.range bs.length).all (fun i => pts.any fun pt => outSpanAt rep pt (bs.take i) (bs.getD i 0)) &&
    (List.range as.length).all fun i =>
      let pre := as.take i
      (spanQS (k := 0) (fun j : Fin pre.length => LvlK.cst 0 (pre.get j))
        (LvlK.cst 0 (as.getD i 0))).isNone

/-- **C-D17f. S2b's freedom check**: ADR 0055's, or the proposer's points. -/
def freeE (rep : FQRep) (pp : PtProp) (k J : ℕ) (L : List (LedgerE (FQ (k + J)))) : Bool :=
  ledgerFreeB (cfFQ rep k J) L || ledgerFreeAt rep k J (pp rep (logBs L)) L

/-- **C-S9b (proved; v3.3: per entry). `ledgerFreeAt` is sound** for every representative and every
point list (C-S9a′ for each entry, then `indep_of_prefixes`). -/
theorem ledgerFreeAt_sound (rep : FQRep) (k J : ℕ) (pts : List (ℕ → ℚ))
    (Lg : List (LedgerE (FQ (k + J)))) (h : ledgerFreeAt rep k J pts Lg = true) :
    LedgerFree (symsFQ k J) Lg := by
  unfold ledgerFreeAt at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.all_eq_true] at h1 h2
  refine ⟨?_, ?_⟩
  · generalize hb : List.filterMap _ Lg = bs at h1
    have hbs : logBs Lg = bs := by
      rw [← hb]; unfold logBs; apply List.filterMap_congr; intro e _; cases e <;> rfl
    rw [hbs]
    refine Risch.TB.indep_of_prefixes bs fun i hi m hm => ?_
    obtain ⟨pt, -, hpt⟩ := List.any_eq_true.mp (h1 i (List.mem_range.mpr hi))
    have := Risch.TB.outSpanAt_sound rep k J pt _ _ hpt m hm
    have he : (⟨(bs.take i).length, by simp⟩ : Fin (bs.take i ++ [bs.getD i 0]).length) =
        ⟨i, by simp; omega⟩ := Fin.ext (by simp; omega)
    rwa [he] at this
  · exact qindep_of_spanQS_none _ fun i hi => h2 i (List.mem_range.mpr (by simpa using hi))

/-- **C-S9b′ (proved). `freeE` is sound** for every representative and every proposer. -/
theorem freeE_sound (rep : FQRep) (pp : PtProp) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (h : freeE rep pp k J Lg = true) : LedgerFree (symsFQ k J) Lg := by
  unfold freeE at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact ledgerFreeB_sound rep k J Lg h
  · exact ledgerFreeAt_sound rep k J _ Lg h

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

/-- **C-D3 (v3; v2 M-1, H-3; re-review N-1, N-2, the CE2 hook). S2b's run**, over its run
parameters `P` (`RunParamsE.dyn` in the headline; stubs in the tests, M-1), a relation proposer
`rel` and a zero-log rebuild `zr` (both untrusted), and `kummer` (route (a)'s `notFree` half;
`false` refuses every non-free ledger). Consumes any `TowerBuilderFQ` through its interface.
- ADR 0044's producer first (`viaP`); then the builder's checked certificate (`runCert`): a descent
  gives `ranAbs`/`ranAbsW`, a certified-free ledger `ranGen`/`ranGenW`: **(v3.1)** certified by
  `freeE`, ADR 0055's check or `outSpanAt` per entry at the proposer `pp`'s points (C-D17).
- **(v3)** Otherwise, if the ledger has zero log entries (`log 1`, CE2), the rebuild `zr` is asked
  for a certificate without them; a checked one with none is run the same way.
- Otherwise the relation route (`relRoute`): a candidate is taken only if the relation, the
  irreducibility certificate and the split pass, **the tower is free of `σ_j`** (N-1), and **the
  ledger without `σ_j`'s entry is certified free** (N-2: the parts are run with the other symbols
  generic, so their relations must be absent; `e6`, `e23`). -/
def integrateE (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp)
    (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) : ResultE rep e₀ :=
  match buildS e₀ with
  | some c =>
    match h : repOfS e₀ c with
    | .ok o => .viaP c o h (rischK₀E (P k) checkTowerS o.T o.top)
    | .error _ => fromBuilder
  | none => fromBuilder
where
  /-- The relation route on a checked certificate without a descent (C-D9–C-D11, C-D16). -/
  relRoute (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) : ResultE rep e₀ :=
    let cf := cfFQ rep k (nEL e₀)
    if !kummer then .refused .notFree
    else
      let ok := fun (cand : RelCert × SplitCert (m := k + nEL e₀) o.n × (ℕ → ℚ)) =>
        let rc := cand.1
        let v := symVar k rc.j
        let β := rc.beta cf.σ o.ledger
        rc.check rep v cf.σ o.ledger && irrCheck rep cand.2.2 rc.p β &&
          cand.2.1.check rep v rc.p (cf.σ.getD rc.j 0) β o.top &&
          towerFreeOfVar rep v o.T &&
          freeE rep pp k (nEL e₀) (o.ledger.filter fun ent => ent.idx ≠ rc.j)
      match (rel cf.σ o.ledger o.top).find? ok with
      | none => .refused .notFree
      | some (rc, sc, _) =>
        .ranRel c o h hd rc sc (sc.fs.map fun fi =>
          ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)
  /-- A checked certificate, run; `onNotFree` is called without a descent and a free ledger. -/
  runCert (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (onNotFree : o.descent = none → ResultE rep e₀) : ResultE rep e₀ :=
    match hd : o.descent with
    | some (T₀, top₀) =>
      let r := rischK₀E (P k) checkTowerS T₀ top₀
      if c.hasW then .ranAbsW c o h T₀ top₀ hd r else .ranAbs c o h T₀ top₀ hd r
    | none =>
      if freeE rep pp k (nEL e₀) o.ledger then
        let r := rischK₀E (P (k + nEL e₀)) checkTowerS o.T o.top
        if c.hasW then .ranGenW c o h hd r else .ranGen c o h hd r
      else onNotFree hd
  fromBuilder : ResultE rep e₀ :=
    let cf := cfFQ rep k (nEL e₀)
    match B.build rep e₀ with
    | .error w => .refused (.builder w)
    | .ok c =>
      match h : repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
      | .error m => .refused (.unchecked m)
      | .ok o =>
        runCert c o h fun hd =>
          -- (v3) the zero-log hook (C-D15′): only where the certificate would otherwise end in
          -- the relation route, so every other answer is unchanged (conservativity, N-7)
          match zeroLogs o.ledger, zr rep e₀ (zeroLogs o.ledger) with
          | _ :: _, some c' =>
            match h' : repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c' with
            | .ok o' =>
              if (zeroLogs o'.ledger).isEmpty then runCert c' o' h' (relRoute c' o' h')
              else relRoute c o h hd
            | .error _ => relRoute c o h hd
          | _, _ => relRoute c o h hd

/-! ## C-D4 (v2): meaning, hypotheses (C-S1's fix), decided -/

section Meaning

variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]

/-- The subring `ι(K₀)[σ]` (ADR 0055's `CertInA` domain). -/
abbrev SubR {K₀ K : Type} [Field K] (ι : K₀ → K) (σ : List K) : Subring K :=
  Subring.closure (Set.range ι ∪ {y | y ∈ σ})

/-- **C-D4a (v2, C-S1's fix). The ledger, read through a specialization `ψ` of `ι(K₀)[σ]`** (a
polynomial evaluation: it exists for any values `s`, unlike TB-D7's `κ'` on the whole field). -/
def LedgerInAψ {K₀ K : Type} [Field K₀] [Field K] (ι : K₀ → K) (σ : List K) (Lg : List (LedgerE K))
    (κ : K₀ →+* C) (s : List C) (S : ExpLog L) (ψ : SubR ι σ →+* C) : Prop :=
    (∀ c₀ (h : ι c₀ ∈ SubR ι σ), ψ ⟨ι c₀, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∀ h : σ.getD i 0 ∈ SubR ι σ, ψ ⟨σ.getD i 0, h⟩ = s.getD i 0) ∧
    ∀ ent ∈ Lg, ∃ (ha : ent.a σ ∈ SubR ι σ) (hb : ent.b σ ∈ SubR ι σ),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true =>
            S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩)

/-- **C-D4a.** Some specialization `ψ` reads the ledger (`LedgerInAψ`; v3 names `ψ`, so that
`ranRel`'s `InSpec` uses the same one, re-review N-4). -/
def LedgerInA {K₀ K : Type} [Field K₀] [Field K] (ι : K₀ → K) (σ : List K) (Lg : List (LedgerE K))
    (κ : K₀ →+* C) (s : List C) (S : ExpLog L) : Prop :=
  ∃ ψ : SubR ι σ →+* C, LedgerInAψ ι σ Lg κ s S ψ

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
- `ranRel` (v3, re-review N-4: one reading throughout): values `s` and **one** specialization `ψ`
  that reads the certificate (`CertInA … s`), the ledger (`LedgerInAψ … s … ψ`) and the split's
  data (`InSpec … ψ`); for a `notElementary`, also `κ'` on `FQ(k+J)` consistent with the ledger
  without `σ_j`'s entry **and equal to `s` on every other symbol** (so `κ'` cannot read another
  branch, e.g. `σ₀ = log 2 + 2πi`, than the one `e₀.eval` uses). -/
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
      ∃ (s : List C) (ψ : SubR (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ →+* C),
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S ∧
        LedgerInAψ (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ o.ledger κ s S ψ ∧
        (∀ x ∈ (sc.fs.flatMap (coeffsF o.n)) ++ coeffsF o.n sc.g,
          InSpec (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ ψ x) ∧
        (parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true →
          ∃ κ' : FQ (k + nEL e₀) →+* C, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
            (∀ i < nEL e₀, i ≠ rc.j → κ' ((cfFQ rep k (nEL e₀)).σ.getD i 0) = s.getD i 0) ∧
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

/-- **C-D6. S2b's class** (R1; decision 4: `sfIn` only). v3's headline scope is `S2bInR`. -/
def S2bIn (e₀ : ExprK (FQ k)) : Prop := InTransClass e₀ ∧ sfIn e₀ = true

/-- **C-D7.** -/
def RefuseE.Meaning (S : ExprK (FQ k) → Prop) (e₀ : ExprK (FQ k)) : RefuseE → Prop
  | .builder w => w.Meaning e₀
  | _ => ¬ (ValidC e₀ ∧ S e₀)

open Risch.Analytic in
/-- **C-D8a (v3, re-review N-6). Soundness of a run on every input** (ADR 0052's A-D6 `sound`): in
every structure where `e₀` is defined, an answer's hypothesis gives its claim. -/
def ExpSound {rep : FQRep} (run : (e₀ : ExprK (FQ k)) → ResultE rep e₀) : Prop :=
  ∀ (e₀ : ExprK (FQ k)) (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (κ : FQ k →+* C), (∀ c : C, (algebraMap C L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
    e₀.Defined ((algebraMap C L).comp κ) S X → (run e₀).Hyp κ S → (run e₀).Holds κ S X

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
/-- **C-S1 (goal; v2, the fix).** At real parameter values the hypotheses of every `viaP` and
`ranAbs` answer, and of **every `integral` answer**, hold on in-scope inputs. (`notElementary` on
`ranGen`/`ranGenW`/`ranRel` needs the symbols' values independent: the Schanuel boundary, stated
in `Hyp`; v1's C-S1 was false there, the spike W-3: `x·log 2` at `κ(c₀) = log 2`.) **(v3)** M19/M20
(the witness certificates rerouted to `ranAbs`/`ranGen`) are listed against this statement: a
rerouted witness certificate's `CertInA` in `L` itself is false (multi-piece splits are unrealizable
in `L`, ADR 0055 v2 H3). -/
theorem hyp_real (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hcase : match runE B rep true e₀ with
      | .viaP .. | .ranAbs .. | .ranAbsW .. => True
      | .ranGen _ _ _ _ r | .ranGenW _ _ _ _ r => isIntegral r = true
      | .ranRel _ _ _ _ _ _ parts => parts.all (fun pr => isIntegral pr.2) = true
      | .refused _ => True) :
    (runE B rep true e₀).Hyp κ (cS r) := by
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
a certified-free ledger (`freeE`, v3.1), and no witness generator. **Not presented for sign-off
as is (v3.9 item 3, v3.10):** it needs ADR 0055 amendment F (`expVecs`' fuel from the size; R-1:
`log 2·log 6¹⁴⁰·e^{x²}` was refused at every point) and amendment S′ (the search by `Nat.find` over
the per-entry C-S9c; `gE` defeats the fuel 64). It is offered for sign-off together with S′, with
C-S9c its dependency. Soundness
is C-S7, for every builder. The `notFree` half (`ranRel` complete on `S2bIn`) is its own ADR, built last (the
lead's split). -/
theorem integrateE_completeOn (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn S2bInR (runE (towerBuilderFQ k) rep) := by
  sorry

/-- **C-S8 (goal; v3, checklist item 10, re-review N-2). Non-vacuity of the conditional answers:**
for every `ranGen`/`ranGenW` `notElementary` answer and every `ranRel` answer with a
`notElementary` part, some structure satisfies the sound premises and the answer's hypothesis. (v2
failed this on `e6`, `e23`: the remaining ledger forced `κ'(σ₃² − 3) = 0`; v3's run requires the
remaining ledger certified free.) -/
theorem hyp_nonvacuous (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp)
    (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hv : ValidC e₀)
    (hne : match integrateE P rel zr pp kummer B rep e₀ with
      | .ranGen _ _ _ _ r | .ranGenW _ _ _ _ r => isIntegral r = false
      | .ranRel _ _ _ _ _ _ parts => parts.all (fun pr => isIntegral pr.2) = false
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

/-- **C-S4 (goal; v3, re-review N-5). A checked relation holds under every specialization that
reads the entries it uses:** `ψ(σ_j)^p = Π_{i ≠ j} ψ(bᵢ)^{nᵢ}`. `hE` is assumed only on `j`'s entry
and the entries with `nᵢ ≠ 0` (no absolute log entry among them, by the check), in `LedgerInAψ`'s
form, so C-S2's proof discharges it from `LedgerInAψ` whatever absolute entries the ledger has. -/
theorem relCert_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RelCert) (hc : rc.check rep (symVar k rc.j) σ Lg = true) {K₀ : Type} [Field K₀]
    {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L] (ι : K₀ → FQ m)
    (S : ExpLog L) (ψ : SubR ι σ →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ SubR ι σ) (hb : ∀ ent ∈ Lg, ent.b σ ∈ SubR ι σ)
    (hE : ∀ en (hz : en ∈ Lg.zip rc.ns), (en.2 ≠ 0 ∨ en.1.idx = rc.j) →
      algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩) ∈ S.A ∧ match en.1 with
        | .logK _ _ _ true =>
          S.E (2 * algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩)) =
            algebraMap C L (ψ ⟨_, hb en.1 (List.of_mem_zip hz).1⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩)) =
            algebraMap C L (ψ ⟨_, hb en.1 (List.of_mem_zip hz).1⟩))
    (hj : σ.getD rc.j 0 ∈ SubR ι σ) :
    algebraMap C L (ψ ⟨_, hj⟩) ^ rc.p =
      ((Lg.attach.zip rc.ns).filter (fun en => en.1.1.idx ≠ rc.j)).foldr
        (fun en acc => algebraMap C L (ψ ⟨en.1.1.b σ, hb _ en.1.2⟩) ^ en.2 * acc) 1 := by
  sorry

/-- **C-S5 (goal; v2, H-3; the spike's W-2). The Kummer descent:** with `X^p − β` irreducible
(`irrCheck`, `X_pow_sub_C_irreducible_of_prime`) and `f = Σ αⁱ fᵢ` over a differential field `F₀`
with `α^p = β`, `α′ = 0`: `f` has an elementary integral (new constants allowed) iff every `fᵢ`
does. Its call site needs `F₀ ∌ σ_j` as a differential subfield: C-D16 (v3, N-1). -/
theorem kummer_elem_iff {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀] (p : ℕ)
    (hp : p.Prime) (β : F₀) (hβ : β′ = 0) (hirr : ∀ b : F₀, b ^ p ≠ β)
    {F : Type} [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (α : F) (hα : α ^ p = algebraMap F₀ F β) (hα' : α′ = 0)
    (fs : Fin p → F₀) :
    HasElementaryIntegralAnyConstants F (∑ i : Fin p, α ^ (i : ℕ) * algebraMap F₀ F (fs i)) ↔
      ∀ i, HasElementaryIntegralAnyConstants F₀ (fs i) := by
  sorry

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

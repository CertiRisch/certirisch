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

/-- **B-S4 (goal; conservativity over ADR 0039).** On log towers `runXE` is `runXK`. -/
theorem runXE_log (P : RunParamsE K₀) {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower)
    (f : LvlK K₀ n) : runXE P T f = runXK P.toRunParamsK T f := by
  sorry

/-- **B-S4′ (corollary of B-S4).** -/
theorem rischK₀E_log (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) :
    rischK₀E P check T f = rischK₀ P.toRunParamsK check T f := by
  unfold rischK₀E rischK₀
  rw [runXE_log P T hT f]
  rfl

/-- **B-D8. The `K₀` instance** (`dyn`, as ADR 0039 M5's `RunParamsK.ofFP dyn0 dyn`): ADR 0039's
log components, `stageE` = `expLogStage` re-typed with `FactorProducer.dyn` and the lawful reader
`spanToRat` (Part A), `rdeE` = `rdeFromParam` re-typed with B1 over `K₀` (`b1Target` solving with
`spanQS` in place of `spanQ`) and the weak normalizer's witness `r₀ ∈ K₀[z]` checked by
`noPosIntRootK`. Its body is written at build (stage S2b-2); here only its type. -/
def RunParamsE.dyn (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] :
    RunParamsE K₀ :=
  sorry

/-- **B-S6 (goal). The `K₀` instance is sound** with ADR 0039's tower check. -/
theorem RunParamsE.dyn_sound (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] :
    (RunParamsE.dyn K₀).SoundE.{u} checkTowerS := by
  sorry

/-- **B-S7 (goal). The `K₀` instance is total** (the integrality theorem over `K₀`, the weak
normalizer's completeness N4, B1 and K1 over `K₀`). -/
theorem RunParamsE.dyn_total (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] :
    (RunParamsE.dyn K₀).TotalE checkTowerS := by
  sorry

/-- **B-S9 (proved; checklist item 10, non-vacuity).** B-S2 quantifies over realizations over
`K₀`: every regular tower over `K₀`, **exp steps included**, has one over any embedding `κ` of `K₀`
(ADR 0039 M4's `exists_realizationK`, whose model `MO C n` covers exp steps). -/
theorem realizationK_exists_exp {n : ℕ} (T : TowerK K₀ n) (hT : IsRegularTowerK T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),
      ρ.κ = κ :=
  exists_realizationK T hT C κ

end Tower

/-- **B-S5 (goal; decision 1's pin; conservativity at `ℚ`).** With the `ℚ` instance built from
today's bodies re-typed in place (`RunParamsE.ofQ`, defined at build: `stageE` = today's
`expLogStage` through `.toC`, `rdeE` = today's `rdeFromParam (drvs combFam T).param`, `undecided`
read as `err`), `rischK₀E` answers the same kind as today's `risch` on every regular `ℚ` tower
(today's `risch` never answers `unknown`: `risch_ne_unknown`). Stated over the answers' kinds,
since `RischResultK` and `RischResult` carry different certificate types. -/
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

theorem rischK₀E_ofQ (PQ : RunParamsE ℚ) (hPQ : PQ.toRunParamsK = RunParamsK.ofQ)
    (hS : PQ.SoundE.{0} checkQ) (hT : PQ.TotalE checkQ)
    {n : ℕ} (T : Tower n) (f : Lvl n) :
    kindK (rischK₀E PQ checkQ T f) = kindQ (risch T f) := by
  sorry

end Risch.S2b

/-! # ADR 0051 v1, Part C: the front end over the tower builder's interface, and the headline -/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe v

variable {k : ℕ}

/-- **C-D1. Why S2b's run claims nothing** (a refusal, with a meaning: C-D4). -/
inductive RefuseE where
  /-- the tower builder refused (its reason: TB-S6) -/
  | builder (w : RefuseC)
  /-- the builder's certificate failed the checker (excluded by `TowerBuilderFQ.checked`) -/
  | unchecked (m : String)
  /-- **decision W (option (c) only):** a certificate with a witness generator -/
  | witness
  /-- **decision W (option (c) only):** no descent and a ledger not certified free -/
  | notFree
  /-- `rischK₀E` answered `unknown` or `invalidTower` (excluded by B-S3 and the checked tower) -/
  | undecided

/-- **C-D2. S2b's answer** (TB-D6's `ResultC` with `toS2b` answered and the claim-nothing exits made
refusals). `viaP`: ADR 0044's run, now with exp towers (`integratePE`); `ranAbs`/`ranGen`: as TB-D6,
by `rischK₀E`. -/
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
  | refused (why : RefuseE)

/-- **C-D3. S2b's run** over `FQ k`, consuming any `TowerBuilderFQ` (only its interface): ADR 0044's
checked producer first (`buildS`, now on every tower); on its refusal, the builder `B`; with a
descent, `rischK₀E` over `FQ k`; without, over `FQ (k + J)` when the ledger is certified free. A
witness certificate and a non-free ledger are refusals under decision W option (c); under option
(a) they run (the witness realized in an extension; `integral` only for a non-free ledger). -/
def integrateE (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) : ResultE rep e₀ :=
  match buildS e₀ with
  | some c =>
    match h : repOfS e₀ c with
    | .ok o => .viaP c o h (rischK₀E (RunParamsE.dyn (FQ k)) checkTowerS o.T o.top)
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
        if c.hasW then .refused .witness else
        match hd : o.descent with
        | some (T₀, top₀) =>
          .ranAbs c o h T₀ top₀ hd (rischK₀E (RunParamsE.dyn (FQ k)) checkTowerS T₀ top₀)
        | none =>
          if !ledgerFreeB cf o.ledger then .refused .notFree
          else .ranGen c o h hd (rischK₀E (RunParamsE.dyn (FQ (k + nEL e₀))) checkTowerS o.T o.top)

section Meaning

variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **C-D4. What an answer means** (TB-D7's `ResultC.Holds`, over `rischK₀E`'s answers). -/
def ResultE.Holds {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* C) (S : ExpLog L) (X : L) :
    ResultE rep e₀ → Prop
  | .viaP _ o _ r | .ranGen _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .ranAbs _ _ _ T₀ _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK T₀
    | .unknown => True
  | .refused _ => True

/-- **C-D4. The hypotheses an answer needs** (TB-D7's `ResultC.Hyp`, unchanged per kind). -/
def ResultE.Hyp {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* C) (S : ExpLog L) :
    ResultE rep e₀ → Prop
  | .ranAbs c o _ _ _ _ _ => LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ S ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ S s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S
  | .ranGen c o _ _ _ => ∃ κ' : FQ (k + nEL e₀) →+* C,
      (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
      LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S ∧
      CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ
        ((cfFQ rep k (nEL e₀)).σ.map κ') S
  | _ => True

end Meaning

/-- **C-D5. Decided:** `integral` or `notElementary`. -/
def ResultE.Decided {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Prop
  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r =>
    match r with
    | .integral _ _ | .notElementary => True
    | _ => False
  | .refused _ => False

/-- **C-D6. The scope** (rule R1: a predicate on the input alone): in ADR 0055's transcendental
class (`InTransClass`, post-order, in `cS r` at real parameter values) and `sfIn` (TB-D8). -/
def S2bIn (e₀ : ExprK (FQ k)) : Prop := InTransClass e₀ ∧ sfIn e₀ = true

/-- **C-D7. A refusal's meaning for the scope `S`:** the builder's reasons mean TB-S6's; every
other refusal claims that the input is not valid or not in scope. -/
def RefuseE.Meaning (S : ExprK (FQ k) → Prop) (e₀ : ExprK (FQ k)) : RefuseE → Prop
  | .builder w => w.Meaning e₀
  | _ => ¬ (ValidC e₀ ∧ S e₀)

open Risch.Analytic in
/-- **C-D8. ADR 0052's `CompleteOn` (A-D6) for exp towers over `FQ k`** (as TP's `TanCompleteOn`):
sound in every structure where the input is defined, given the answer's hypotheses; decided on every
valid in-scope input; every refusal's reason true for `S`. **Deviation from A-D6 (stated):** no
`refused_of_invalid` field. The builder refuses `undefined` only when it meets a `0` (TB-S6); an
input defined formally but in no `cS r` at real parameter values (`log(−1 − x²)`) builds, and its
answers are about no function (`sound` assumes `Defined`). Rules R1–R2 apply as in A-D6. -/
structure ExpCompleteOn (S : ExprK (FQ k) → Prop) (run : (e₀ : ExprK (FQ k)) → ResultE rep e₀) :
    Prop where
  sound : ∀ (e₀ : ExprK (FQ k)) (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (κ : FQ k →+* C), (∀ c : C, (algebraMap C L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
    e₀.Defined ((algebraMap C L).comp κ) S X → (run e₀).Hyp κ S → (run e₀).Holds κ S X
  total : ∀ e₀, ValidC e₀ → S e₀ → (run e₀).Decided
  refused_meaning : ∀ e₀ why, run e₀ = .refused why → why.Meaning S e₀

open Risch.Analytic in
/-- **C-S1 (goal). The hypotheses hold at real parameter values** on in-scope inputs (TB-S7 for
`rischK₀E`'s certificates): so in ADR 0040's model the answers are unconditional on `S2bIn`. -/
theorem hyp_real (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))) :
    (integrateE B rep e₀).Hyp κ (cS r) := by
  sorry

/-- **C-S2 (goal). The headline: S2b is `CompleteOn` its scope** for every tower builder meeting
the interface (so for `towerBuilderFQ k`, TB-S9), every representative. **True only under decision
W option (a)**: under option (c) CE2 (`exp(½·log x²)`, in scope) is refused `witness`, so `total`
fails; option (c)'s headline is C-S2c. -/
theorem integrateE_completeOn (B : TowerBuilderFQ k) (rep : FQRep) :
    ExpCompleteOn S2bIn (integrateE B rep) := by
  sorry

/-- **C-S2c (goal; decision W option (c)'s weaker headline).** As C-S2 with `total` allowing the two
named builder exits. Not `CompleteOn` (A-D6): its exceptions are defined through the builder. -/
theorem integrateE_total_except (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))
    (hv : ValidC e₀) (hs : S2bIn e₀) :
    (integrateE B rep e₀).Decided ∨ integrateE B rep e₀ = .refused .witness ∨
      integrateE B rep e₀ = .refused .notFree := by
  sorry

/-- **C-S3 (goal; conservativity over ADR 0044).** Where ADR 0044's checked producer gives a log
tower, S2b's answer is ADR 0044's (by B-S4′, given that `dyn`'s log components are `PD`). The same
holds on ADR 0055's `ranAbs`/`ranGen` exits (C-S3′, stated at build with the same shape). -/
theorem integrateE_conservative (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))
    (hPD : (RunParamsE.dyn (FQ k)).toRunParamsK = PD)
    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true)
    (hb : buildS e₀ = some c) :
    integrateE B rep e₀ = .viaP c o h (rischK₀ PD checkTowerS o.T o.top) := by
  sorry

end Risch.S2b

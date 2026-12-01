import Risch.Const.Span
import Risch.Const.Lawful
import Risch.Exp.PolyStages
import Risch.Rde.Basic
import Risch.Const.StatementsK

/-!
# ADR 0051 (S2b), stage S2b-A: integrality over a `ConstSpan` field `K₀` (Part A)

Moved from the signed-off draft (`notes/decisions/0051-draft/v3.4/Draft.lean`, Part A; the S2b
integrality spike's items N1–N3, `notes/decisions/0055-draft/s2b-int/SPIKE.md`):
- **A-D1/A-S1 (N1)** a lawful rational reader `spanToRat` over any `ConstSpan` field;
- **A-S2 (N2, Lemma II)** the frame splits "`g(q) = 0`" for rational `q`;
- **A-D2/A-S3 (N2)** the executable `noPosIntRootK` and its `iff`; A-S3b, it is today's at `ℚ`;
- **A-D3/A-S4 (N3, Lemma IV)** the weak-normality witness with `r₀ ∈ K₀[z]` along `ι`.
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

/-- The frame of `[1, c]` on `a + b·c` (`frame_lin` with two coefficients). -/
theorem frame_pair (c : K₀) (a b : ℚ) :
    ConstSpan.frame [1, c] ((a : K₀) + (b : K₀) * c) =
      a • ConstSpan.frame [1, c] 1 + b • ConstSpan.frame [1, c] c := by
  have h := ConstSpan.frame_lin [1, c] (fun i => if (i : ℕ) = 0 then a else b)
  erw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  simpa using h

/-- `frame [1, c]` is injective on `a + b·c` (`frame_inj` with two coefficients). -/
theorem frame_pair_inj (c : K₀) (a b : ℚ)
    (h : ConstSpan.frame [1, c] ((a : K₀) + (b : K₀) * c) = 0) : (a : K₀) + (b : K₀) * c = 0 := by
  have h' := ConstSpan.frame_inj [1, c] (fun i => if (i : ℕ) = 0 then a else b)
  erw [Fin.sum_univ_two] at h'
  simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, List.get_eq_getElem, List.getElem_cons_zero,
    mul_one, Fin.val_one, one_ne_zero, List.getElem_cons_succ] at h'
  exact h' h

/-- `frame [1, c] 1` is nonzero somewhere (else `1 = 0` by `frame_inj`). -/
theorem frame_one_ne (c : K₀) : ∃ j, ConstSpan.frame [1, c] 1 j ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ConstSpan.frame [1, c] (((1 : ℚ) : K₀) + ((0 : ℚ) : K₀) * c) = 0 := by
    rw [frame_pair]
    funext j
    simp [hall j]
  have := frame_pair_inj c 1 0 h0
  simp at this

/-- **A-S1 (N1). The reader is lawful:** sound by `frame_inj` on `c − q·1`, complete by
`frame_lin` (and `frame [1,c] 1 ≠ 0` by `frame_inj` on the indicator of `1`). -/
theorem spanToRat_lawful : @ToRatLawful K₀ _ _ (spanToRatInst K₀) := by
  letI := spanToRatInst K₀
  refine ⟨fun q => ?_, fun c q h => ?_⟩
  · -- complete: `(q : K₀)` reads as `q`
    have hc : ConstSpan.frame [1, (q : K₀)] (q : K₀) = q • ConstSpan.frame [1, (q : K₀)] 1 := by
      have e1 := frame_pair (q : K₀) q 0
      simpa using e1
    obtain ⟨j0, hj0⟩ := frame_one_ne (q : K₀)
    show spanToRat (q : K₀) = some q
    unfold spanToRat
    simp only
    cases hf : (List.finRange (ConstSpan.width [1, (q : K₀)])).find?
        (fun j => decide (ConstSpan.frame [1, (q : K₀)] 1 j ≠ 0)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf j0 (List.mem_finRange j0)
      simp [hj0] at this
    | some j =>
      have hj : ConstSpan.frame [1, (q : K₀)] 1 j ≠ 0 := by
        simpa using List.find?_some hf
      have hq : ConstSpan.frame [1, (q : K₀)] (q : K₀) j / ConstSpan.frame [1, (q : K₀)] 1 j = q := by
        rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hj, mul_one]
      have hall : (List.finRange (ConstSpan.width [1, (q : K₀)])).all (fun i =>
          decide (ConstSpan.frame [1, (q : K₀)] (q : K₀) i = q * ConstSpan.frame [1, (q : K₀)] 1 i)) =
          true := List.all_eq_true.mpr fun i _ => by rw [hc]; simp
      simp only [hq, hall, ↓reduceIte]
  · -- sound: an accepted `q` is `c`
    change spanToRat c = some q at h
    unfold spanToRat at h
    simp only at h
    split at h
    · exact nomatch h
    · rename_i j _
      split_ifs at h with hall
      injection h with hq
      subst hq
      have hall' := List.all_eq_true.mp hall
      have h0 : ConstSpan.frame [1, c] (((-(ConstSpan.frame [1, c] c j / ConstSpan.frame [1, c] 1 j) : ℚ) : K₀) +
          ((1 : ℚ) : K₀) * c) = 0 := by
        rw [frame_pair]
        funext i
        have := of_decide_eq_true (hall' i (List.mem_finRange i))
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, one_mul]
        rw [this]
        ring
      have := frame_pair_inj c _ _ h0
      simp only [Rat.cast_neg, Rat.cast_one, one_mul] at this
      linear_combination this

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

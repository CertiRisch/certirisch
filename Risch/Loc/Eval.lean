import Risch.FF.Span
import Risch.FF.Rebase
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Localization route, layer E: evaluation at a parameter value (ADR pending; draft)

`FQ k`'s elements regular at `a₀ ∈ ℂ^{k+1}` (the localization at the kernel of evaluation) and their values.
-/

set_option autoImplicit false

namespace Risch.Loc
open MvPolynomial Risch.FF

variable {k : ℕ}

abbrev R (k : ℕ) := MvPolynomial (Fin (k + 1)) ℤ

/-- LOC-D1. Evaluation of integer polynomials at a parameter value `a₀ ∈ ℂ^{k+1}`. -/
noncomputable def evPoly (a₀ : Fin (k + 1) → ℂ) : R k →+* ℂ := eval₂Hom (Int.castRingHom ℂ) a₀

/-- LOC-D2. The prime of polynomials vanishing at `a₀`. -/
noncomputable def P (a₀ : Fin (k + 1) → ℂ) : Ideal (R k) := RingHom.ker (evPoly a₀)
instance (a₀ : Fin (k + 1) → ℂ) : (P a₀).IsPrime := RingHom.ker_isPrime _

/-- LOC-D3. The local ring at `a₀`. -/
abbrev LocRing (a₀ : Fin (k + 1) → ℂ) := Localization.AtPrime (P a₀)

theorem evPoly_ne_zero {a₀ : Fin (k + 1) → ℂ} (y : (P a₀).primeCompl) : evPoly a₀ y ≠ 0 :=
  fun h => y.2 (RingHom.mem_ker.mpr h)

/-- LOC-D4. Evaluation on the local ring. -/
noncomputable def evLoc (a₀ : Fin (k + 1) → ℂ) : LocRing a₀ →+* ℂ :=
  IsLocalization.lift (M := (P a₀).primeCompl) (g := evPoly a₀)
    fun y => isUnit_iff_ne_zero.mpr (evPoly_ne_zero y)

theorem primeCompl_le (a₀ : Fin (k + 1) → ℂ) : (P a₀).primeCompl ≤ nonZeroDivisors (R k) := by
  intro y hy
  refine mem_nonZeroDivisors_of_ne_zero fun h => hy ?_
  rw [h]; exact (P a₀).zero_mem

/-- LOC-D5. The local ring inside the fraction field. -/
noncomputable def ι (a₀ : Fin (k + 1) → ℂ) : LocRing a₀ →+* FQpair.Fk k :=
  IsLocalization.lift (M := (P a₀).primeCompl) (g := algebraMap (R k) (FQpair.Fk k))
    fun y => IsLocalization.map_units (FQpair.Fk k) (⟨y, primeCompl_le a₀ y.2⟩ : nonZeroDivisors (R k))

theorem ι_injective (a₀ : Fin (k + 1) → ℂ) : Function.Injective (ι a₀) := by
  rw [ι, IsLocalization.lift_injective_iff]
  intro x y
  rw [(IsLocalization.injective (LocRing a₀) (primeCompl_le a₀)).eq_iff,
    (IsFractionRing.injective (R k) (FQpair.Fk k)).eq_iff]

/-- LOC-D6. `x` is regular at `a₀`: it lies in the local ring at `a₀`. -/
def RegAt (a₀ : Fin (k + 1) → ℂ) (x : FQ k) : Prop := ∃ y : LocRing a₀, ι a₀ y = FQ.toFrac x

open Classical in
/-- LOC-D7. Evaluation at `a₀`: total, `0` off `RegAt`. -/
noncomputable def evalAt (a₀ : Fin (k + 1) → ℂ) (x : FQ k) : ℂ :=
  if h : RegAt a₀ x then evLoc a₀ h.choose else 0

theorem evalAt_of (a₀ : Fin (k + 1) → ℂ) {x : FQ k} (y : LocRing a₀) (hy : ι a₀ y = FQ.toFrac x) :
    evalAt a₀ x = evLoc a₀ y := by
  have h : RegAt a₀ x := ⟨y, hy⟩
  simp only [evalAt, h, ↓reduceDIte]
  rw [ι_injective a₀ (h.choose_spec.trans hy.symm)]


theorem ι_algebraMap (a₀ : Fin (k + 1) → ℂ) (r : R k) :
    ι a₀ (algebraMap (R k) (LocRing a₀) r) = algebraMap (R k) (FQpair.Fk k) r :=
  IsLocalization.lift_eq _ r
theorem evLoc_algebraMap (a₀ : Fin (k + 1) → ℂ) (r : R k) :
    evLoc a₀ (algebraMap (R k) (LocRing a₀) r) = evPoly a₀ r :=
  IsLocalization.lift_eq _ r

/-- Every element of the local ring is `r / s` with `s(a₀) ≠ 0`, in both readings. -/
theorem rep (a₀ : Fin (k + 1) → ℂ) (u : LocRing a₀) : ∃ (r : R k) (s : (P a₀).primeCompl),
    ι a₀ u * algebraMap (R k) (FQpair.Fk k) s = algebraMap (R k) (FQpair.Fk k) r ∧
    evLoc a₀ u * evPoly a₀ s = evPoly a₀ r := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (P a₀).primeCompl u
  have h := IsLocalization.mk'_spec (LocRing a₀) r s
  refine ⟨r, s, ?_, ?_⟩
  · rw [← ι_algebraMap, ← ι_algebraMap, ← map_mul, h]
  · rw [← evLoc_algebraMap, ← evLoc_algebraMap, ← map_mul, h]

theorem algebraMap_ne_zero (a₀ : Fin (k + 1) → ℂ) (s : (P a₀).primeCompl) :
    algebraMap (R k) (FQpair.Fk k) s ≠ 0 := by
  intro h
  have := IsFractionRing.injective (R k) (FQpair.Fk k) (h.trans (map_zero _).symm)
  exact s.2 (this ▸ (P a₀).zero_mem)

/-! LOC-E: the ring laws on `RegAt`. -/

theorem regAt_fvar (a₀ : Fin (k + 1) → ℂ) (i : Fin (k + 1)) : RegAt a₀ (FQ.fvar k i) :=
  ⟨algebraMap _ _ (X i), by rw [ι_algebraMap, FQ.toFrac_fvar]⟩
theorem evalAt_fvar (a₀ : Fin (k + 1) → ℂ) (i : Fin (k + 1)) : evalAt a₀ (FQ.fvar k i) = a₀ i := by
  rw [evalAt_of a₀ (algebraMap _ _ (X i)) (by rw [ι_algebraMap, FQ.toFrac_fvar]), evLoc_algebraMap]
  simp [evPoly]
theorem regAt_intCast (a₀ : Fin (k + 1) → ℂ) (n : ℤ) : RegAt a₀ (n : FQ k) :=
  ⟨n, by rw [map_intCast, FQ.toFrac_intCast]⟩
theorem evalAt_intCast (a₀ : Fin (k + 1) → ℂ) (n : ℤ) : evalAt a₀ (n : FQ k) = n := by
  rw [evalAt_of a₀ (n : LocRing a₀) (by rw [map_intCast, FQ.toFrac_intCast]), map_intCast]

theorem RegAt.add {a₀ : Fin (k + 1) → ℂ} {x y : FQ k} (hx : RegAt a₀ x) (hy : RegAt a₀ y) :
    RegAt a₀ (x + y) := by
  obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
  exact ⟨u + v, by rw [map_add, hu, hv, FQ.toFrac_add]⟩
theorem RegAt.mul {a₀ : Fin (k + 1) → ℂ} {x y : FQ k} (hx : RegAt a₀ x) (hy : RegAt a₀ y) :
    RegAt a₀ (x * y) := by
  obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
  exact ⟨u * v, by rw [map_mul, hu, hv, FQ.toFrac_mul]⟩
theorem RegAt.neg {a₀ : Fin (k + 1) → ℂ} {x : FQ k} (hx : RegAt a₀ x) : RegAt a₀ (-x) := by
  obtain ⟨u, hu⟩ := hx
  exact ⟨-u, by rw [map_neg, hu, FQ.toFrac_neg]⟩
/-- Inversion needs a nonzero value at `a₀` (`1/c₀` is not regular at `c₀ = 0`). -/
theorem RegAt.inv {a₀ : Fin (k + 1) → ℂ} {x : FQ k} (hx : RegAt a₀ x) (h0 : evalAt a₀ x ≠ 0) :
    RegAt a₀ x⁻¹ := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨r, s, h1, h2⟩ := rep a₀ u
  rw [evalAt_of a₀ u hu] at h0
  have hr : r ∈ (P a₀).primeCompl := fun hr => by
    have : evPoly a₀ r = 0 := RingHom.mem_ker.mp hr
    rw [this] at h2
    exact h0 ((mul_eq_zero.mp h2).resolve_right (evPoly_ne_zero s))
  refine ⟨IsLocalization.mk' (LocRing a₀) (s : R k) ⟨r, hr⟩, ?_⟩
  have h3 := IsLocalization.mk'_spec (LocRing a₀) (s : R k) ⟨r, hr⟩
  have h4 := congrArg (ι a₀) h3
  rw [map_mul, ι_algebraMap, ι_algebraMap] at h4
  have hs := algebraMap_ne_zero a₀ s
  have hr' := algebraMap_ne_zero a₀ ⟨r, hr⟩
  rw [FQ.toFrac_inv, ← hu, eq_div_iff hs |>.mpr h1 |> fun h => h]
  field_simp
  simpa [mul_comm] using h4

theorem RegAt.sub {a₀ : Fin (k + 1) → ℂ} {x y : FQ k} (hx : RegAt a₀ x) (hy : RegAt a₀ y) :
    RegAt a₀ (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem RegAt.pow {a₀ : Fin (k + 1) → ℂ} {x : FQ k} (hx : RegAt a₀ x) (n : ℕ) : RegAt a₀ (x ^ n) := by
  obtain ⟨u, hu⟩ := hx
  exact ⟨u ^ n, by rw [map_pow, hu, FQ.toFrac_npow]⟩

theorem evalAt_add {a₀ : Fin (k + 1) → ℂ} {x y : FQ k} (hx : RegAt a₀ x) (hy : RegAt a₀ y) :
    evalAt a₀ (x + y) = evalAt a₀ x + evalAt a₀ y := by
  obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
  rw [evalAt_of a₀ u hu, evalAt_of a₀ v hv, evalAt_of a₀ (u + v) (by rw [map_add, hu, hv, FQ.toFrac_add]),
    map_add]
theorem evalAt_mul {a₀ : Fin (k + 1) → ℂ} {x y : FQ k} (hx : RegAt a₀ x) (hy : RegAt a₀ y) :
    evalAt a₀ (x * y) = evalAt a₀ x * evalAt a₀ y := by
  obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
  rw [evalAt_of a₀ u hu, evalAt_of a₀ v hv, evalAt_of a₀ (u * v) (by rw [map_mul, hu, hv, FQ.toFrac_mul]),
    map_mul]
theorem evalAt_neg {a₀ : Fin (k + 1) → ℂ} {x : FQ k} (hx : RegAt a₀ x) :
    evalAt a₀ (-x) = -evalAt a₀ x := by
  obtain ⟨u, hu⟩ := hx
  rw [evalAt_of a₀ u hu, evalAt_of a₀ (-u) (by rw [map_neg, hu, FQ.toFrac_neg]), map_neg]
theorem evalAt_sub {a₀ : Fin (k + 1) → ℂ} {x y : FQ k} (hx : RegAt a₀ x) (hy : RegAt a₀ y) :
    evalAt a₀ (x - y) = evalAt a₀ x - evalAt a₀ y := by
  rw [sub_eq_add_neg, evalAt_add hx hy.neg, evalAt_neg hy, ← sub_eq_add_neg]
theorem evalAt_pow {a₀ : Fin (k + 1) → ℂ} {x : FQ k} (hx : RegAt a₀ x) (n : ℕ) :
    evalAt a₀ (x ^ n) = evalAt a₀ x ^ n := by
  obtain ⟨u, hu⟩ := hx
  rw [evalAt_of a₀ u hu, evalAt_of a₀ (u ^ n) (by rw [map_pow, hu, FQ.toFrac_npow]), map_pow]
theorem evalAt_inv {a₀ : Fin (k + 1) → ℂ} {x : FQ k} (hx : RegAt a₀ x) (h0 : evalAt a₀ x ≠ 0) :
    evalAt a₀ x⁻¹ = (evalAt a₀ x)⁻¹ := by
  have hi := hx.inv h0
  have h1 := evalAt_mul hx hi
  have hx0 : x ≠ 0 := by
    rintro rfl; apply h0; simpa using evalAt_intCast a₀ 0
  have e1 : evalAt a₀ (1 : FQ k) = 1 := by simpa using evalAt_intCast a₀ 1
  rw [mul_inv_cancel₀ hx0, e1] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem regAt_ratCast (a₀ : Fin (k + 1) → ℂ) (q : ℚ) : RegAt a₀ (q : FQ k) := by
  have hd : evalAt a₀ ((q.den : ℤ) : FQ k) ≠ 0 := by
    rw [evalAt_intCast]; exact_mod_cast q.den_nz
  rw [Rat.cast_def, div_eq_mul_inv]
  have := (regAt_intCast a₀ q.num).mul ((regAt_intCast a₀ q.den).inv hd)
  simpa using this
theorem evalAt_ratCast (a₀ : Fin (k + 1) → ℂ) (q : ℚ) : evalAt a₀ (q : FQ k) = q := by
  have hd : evalAt a₀ ((q.den : ℤ) : FQ k) ≠ 0 := by
    rw [evalAt_intCast]; exact_mod_cast q.den_nz
  have e := evalAt_mul (regAt_intCast a₀ q.num) ((regAt_intCast a₀ q.den).inv hd)
  rw [evalAt_inv (regAt_intCast a₀ q.den) hd, evalAt_intCast, evalAt_intCast] at e
  rw [Rat.cast_def (K := FQ k), div_eq_mul_inv, Rat.cast_def (K := ℂ), div_eq_mul_inv]
  simpa using e

end Risch.Loc

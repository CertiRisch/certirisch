import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Algebraic.Basic
import Risch.Lint.DroppedHyp

/-!
# A logarithmic derivative over a primitive extension (ADR 0063 step 2)

`F` a differential subfield of `L` containing `L`'s constants, `w` transcendental over `F` with
`w′ ∈ F`: an element `g ∈ F(w)` with `g′/g ∈ F` lies in `F` (`mem_of_logDeriv_prim`).
-/

open Polynomial
open scoped Differential

namespace Risch.TB.NL

variable {L : Type*} [Field L] [Differential L] [CharZero L]
variable (F : Subfield L) (hF : ∀ a ∈ F, a′ ∈ F)

include hF in
/-- The derivation on `F`. -/
noncomputable def dF (a : F) : F := ⟨(a : L)′, hF a a.2⟩

/-- The induced derivation on `F[X]` for `X ↦ w` with `w′ = c`. -/
noncomputable def δP (c : F) (p : F[X]) : F[X] :=
  p.sum (fun n a => monomial n (dF F hF a)) + C c * derivative p

variable {F hF}

theorem dF_add (a b : F) : dF F hF (a + b) = dF F hF a + dF F hF b := by
  apply Subtype.ext; simp [dF, Derivation.map_add]

theorem dF_zero : dF F hF 0 = 0 := by apply Subtype.ext; simp [dF]

theorem dF_one : dF F hF 1 = 0 := by apply Subtype.ext; simp [dF]

theorem δP_add (c : F) (p q : F[X]) : δP F hF c (p + q) = δP F hF c p + δP F hF c q := by
  unfold δP
  rw [Polynomial.sum_add_index p q _ (by intro n; simp [dF_zero]) (by intro n a b; rw [dF_add, map_add]),
    map_add, mul_add]
  ring

theorem δP_monomial (c : F) (n : ℕ) (a : F) :
    δP F hF c (monomial n a) = monomial n (dF F hF a) + C c * derivative (monomial n a) := by
  unfold δP
  rw [Polynomial.sum_monomial_index a _ (by simp [dF_zero])]

variable {w : L}

/-- **The derivation of a polynomial value.** -/
theorem deriv_aeval (c : F) (hc : (c : L) = w′) (p : F[X]) : (aeval w p)′ = aeval w (δP F hF c p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Derivation.map_add, hp, hq, δP_add, map_add]
  | monomial n a =>
    have hal : ∀ x : F, algebraMap F L x = (x : L) := fun _ => rfl
    rw [δP_monomial, map_add, aeval_monomial, aeval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, derivative_monomial, map_mul (aeval w), aeval_C, aeval_monomial]
    simp only [hal, dF, smul_eq_mul, nsmul_eq_mul, hc]
    push_cast
    ring

theorem δP_C (c a : F) : δP F hF c (C a) = C (dF F hF a) := by
  rw [← monomial_zero_left, δP_monomial, derivative_monomial]; simp

theorem coeff_δP (c : F) (p : F[X]) (i : ℕ) :
    (δP F hF c p).coeff i = dF F hF (p.coeff i) + c * (derivative p).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [δP_add, coeff_add, hp, hq, coeff_add, dF_add, derivative_add, coeff_add]; ring
  | monomial n a =>
    rw [δP_monomial, coeff_add, coeff_C_mul, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rfl
    · rw [dF_zero, zero_add]

variable (hc : ∃ c : F, (c : L) = w′) (htr : Transcendental F w)
  (hcon : ∀ y : L, y′ = 0 → y ∈ F)

include htr in
theorem δP_mul (c : F) (hc : (c : L) = w′) (p q : F[X]) :
    δP F hF c (p * q) = δP F hF c p * q + p * δP F hF c q := by
  apply transcendental_iff_injective.mp htr
  rw [map_add, map_mul, map_mul, ← deriv_aeval c hc, ← deriv_aeval c hc, ← deriv_aeval c hc, map_mul,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

include htr hcon in
/-- **A monic polynomial of positive degree does not divide its derivation.** -/
theorem not_dvd_δP (c : F) (hc : (c : L) = w′) {m : F[X]} (hm : m.Monic) (hd : 1 ≤ m.natDegree)
    (hdv : m ∣ δP F hF c m) : False := by
  set d := m.natDegree with hdd
  have hlt : (δP F hF c m).degree < d := by
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_δP, coeff_derivative]
    rcases Nat.lt_or_ge d i with h | h
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (by omega), dF_zero]; simp
    · have hi' : i = d := by exact_mod_cast le_antisymm h hi
      subst hi'
      rw [show m.coeff m.natDegree = 1 from hm, dF_one, coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have h0 : δP F hF c m = 0 := by
    by_contra hne
    exact (hne (eq_zero_of_dvd_of_natDegree_lt hdv (natDegree_lt_natDegree hne
      (by rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast hlt))))
  have hco := congrArg (fun p => p.coeff (d - 1)) h0
  simp only [coeff_δP, coeff_derivative, coeff_zero] at hco
  rw [Nat.sub_add_cancel hd, show m.coeff d = 1 from hm, one_mul] at hco
  have hL := congrArg (fun x : F => (x : L)) hco
  simp only [dF, Subfield.coe_add, Subfield.coe_mul, Subfield.coe_zero, hc] at hL
  set a : L := (m.coeff (d - 1) : L)
  have hdL : ((d - 1 + 1 : ℕ) : L) = (d : L) := by rw [Nat.sub_add_cancel hd]
  have hd0 : (d : L) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hk : ((d : L)⁻¹)′ = 0 := by
    have h1 : ((d : L)⁻¹ * d)′ = 0 := by rw [inv_mul_cancel₀ hd0]; exact Derivation.map_one_eq_zero _
    rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hd0
  have hconst : (w + a * (d : L)⁻¹)′ = 0 := by
    rw [Derivation.map_add, Derivation.leibniz, hk, smul_zero, zero_add, smul_eq_mul]
    have e : (((d - 1 : ℕ) : F) : L) + ((1 : F) : L) = (d : L) := by
      push_cast [Nat.cast_sub hd]; ring
    rw [e] at hL
    field_simp
    linear_combination hL
  have hwF : w ∈ F := by
    have h1 := hcon _ hconst
    have h2 : a * (d : L)⁻¹ ∈ F := F.mul_mem (m.coeff (d - 1)).2 (F.inv_mem (natCast_mem F d))
    simpa using F.sub_mem h1 h2
  exact htr (isAlgebraic_algebraMap (⟨w, hwF⟩ : F))

include hF htr hcon in
/-- **`g ∈ F(w)` with `g′/g ∈ F` lies in `F`.** -/
theorem mem_of_logDeriv_prim (c : F) (hc : (c : L) = w′) {g : L}
    (hg : g ∈ IntermediateField.adjoin F {w}) (hg0 : g ≠ 0) (hlog : g′ / g ∈ F) : g ∈ F := by
  have hinj := transcendental_iff_injective.mp htr
  have hnz : nonZeroDivisors F[X] ≤ Submonoid.comap (aeval w : F[X] →ₐ[F] L) (nonZeroDivisors L) := by
    intro p hp
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    exact fun h => hp (hinj (by rw [h, map_zero]))
  set ρ := RatFunc.liftAlgHom (aeval w : F[X] →ₐ[F] L) hnz
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F g).mp hg
  set R : RatFunc F := algebraMap F[X] (RatFunc F) r / algebraMap F[X] (RatFunc F) s
  have hρR : ρ R = g := by rw [hrs]; exact RatFunc.liftAlgHom_apply_div _ _ r s
  set p := R.num
  set q := R.denom
  have hpq : g = aeval w p / aeval w q := by
    rw [← hρR, ← RatFunc.num_div_denom R]; exact RatFunc.liftAlgHom_apply_div _ _ _ _
  have hq0 : aeval w q ≠ 0 := fun h => R.denom_ne_zero (hinj (by rw [h, map_zero]))
  have hp0' : aeval w p ≠ 0 := fun h => hg0 (by rw [hpq, h, zero_div])
  have hp0 : p ≠ 0 := fun h => hp0' (by rw [h, map_zero])
  obtain ⟨h, hh⟩ : ∃ h : F, (h : L) = g′ / g := ⟨⟨_, hlog⟩, rfl⟩
  -- the polynomial identity `δp·q − p·δq = h·p·q`
  have hid : δP F hF c p * q - p * δP F hF c q = C h * p * q := by
    apply hinj
    simp only [map_sub, map_mul, aeval_C, ← deriv_aeval c hc]
    have e1 : g * aeval w q = aeval w p := by rw [hpq, div_mul_cancel₀ _ hq0]
    have e2 : (aeval w p)′ = g * (aeval w q)′ + aeval w q * g′ := by
      rw [← e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e3 : g′ = (h : L) * g := by rw [hh, div_mul_cancel₀ _ hg0]
    rw [show algebraMap F L h = (h : L) from rfl, e2, ← e1, e3]
    ring
  -- `q ∣ δq`, so `q = 1`
  have hcop : IsCoprime q p := (RatFunc.isCoprime_num_denom R).symm
  have hqm : q.Monic := RatFunc.monic_denom R
  have hdvq : q ∣ δP F hF c q := by
    refine hcop.dvd_of_dvd_mul_left ⟨δP F hF c p - C h * p, ?_⟩
    linear_combination (-1 : F[X]) * hid
  have hq1 : q = 1 := by
    by_contra hne
    have hd : 1 ≤ q.natDegree := by
      by_contra h0; exact hne (eq_one_of_monic_natDegree_zero hqm (by omega))
    exact not_dvd_δP htr hcon c hc hqm hd hdvq
  -- then `δp = h·p`, so `p` is a constant
  have hδ1 : δP F hF c 1 = 0 := by rw [← C_1, δP_C, dF_one, C_0]
  rw [hq1, hδ1, mul_one, mul_zero, sub_zero, mul_one] at hid
  set a := p.leadingCoeff
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  set m := C a⁻¹ * p
  have hmm : m.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ ha0)
  have hpm : p = C a * m := by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha0, C_1, one_mul]
  have hdm : m ∣ δP F hF c m := by
    refine ⟨C (a⁻¹ * (h * a - dF F hF a)), ?_⟩
    have e := hid
    rw [hpm, δP_mul htr c hc, δP_C] at e
    have e' : C a * δP F hF c m = C (h * a - dF F hF a) * m := by
      rw [C_sub, C_mul, sub_mul]; linear_combination e
    calc δP F hF c m = C a⁻¹ * (C a * δP F hF c m) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha0, C_1, one_mul]
      _ = _ := by rw [e', C_mul]; ring
  have hm1 : m = 1 := by
    by_contra hne
    have hd : 1 ≤ m.natDegree := by
      by_contra h0; exact hne (eq_one_of_monic_natDegree_zero hmm (by omega))
    exact not_dvd_δP htr hcon c hc hmm hd hdm
  rw [hpq, hq1, hpm, hm1, mul_one, map_one, div_one, aeval_C]
  exact a.2

end Risch.TB.NL

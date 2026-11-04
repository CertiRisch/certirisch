import Risch.Run.SideSpec
import Risch.Run.CallSite

/-!
# The resultant at the residue exit: `R(0) ≠ 0` and the `deg d = 0` branch (ADR 0005 P10c, M-2, M-4)
-/

namespace Risch.Run

open Polynomial CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

local notation "𝒟" η => Differential.implicitDeriv η

section Resultant

variable {k : Type*} [Field k] [DecidableEq k] [Differential k]

/-- `toPoly_rtResultantM` without its (unused) degree hypothesis. -/
theorem toPoly_rtResultantM' [CharZero k] (η : k[X]) (a B d : Poly k)
    (hB : CPolynomial.toPoly B = (𝒟 η) (CPolynomial.toPoly d)) :
    CPolynomial.toPoly (rtResultantM a B d) =
      monoRTResultant η (CPolynomial.toPoly a) (CPolynomial.toPoly d) := by
  set τa := CPolynomial.toPoly a
  set τd := CPolynomial.toPoly d
  set N := max a.natDegree B.natDegree
  have hda : a.natDegree = τa.natDegree := CPolynomial.natDegree_toPoly a
  have hdd : d.natDegree = τd.natDegree := CPolynomial.natDegree_toPoly d
  have hdB : B.natDegree = ((𝒟 η) τd).natDegree := by
    rw [← hB]; exact CPolynomial.natDegree_toPoly B
  have hN : (rtPoly η τa τd).natDegree = N := by
    rw [natDegree_rtPoly, ← hda, ← hdB]
  have hvals : ∀ i : ℕ, Poly.resultantMN d (a - CPolynomial.C (i : k) * B) d.natDegree N =
      (monoRTResultant η τa τd).eval (i : k) := by
    intro i
    have hdeg : (a - CPolynomial.C (i : k) * B : Poly k).natDegree ≤ N := by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
        CPolynomial.C_toPoly]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le_max ?_ ?_)
      · rw [← CPolynomial.natDegree_toPoly]
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [← CPolynomial.natDegree_toPoly])
    rw [eval_monoRTResultant, hN, Poly.toPoly_resultantMN _ _ le_rfl hdeg,
      CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hB, hdd]
  rw [rtResultantM, CPolynomial.CLagrange.cinterpolate_eq_interpolate]
  symm
  have hinj : Set.InjOn (fun i : ℕ => (i : k)) ↑(Finset.range (d.natDegree + N + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ fun i _ => (hvals i).symm
  rw [Finset.card_range]
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  have := natDegree_monoRTResultant_le η τa τd
  rw [hN, ← hdd] at this
  exact_mod_cast (show (monoRTResultant η τa τd).natDegree < d.natDegree + N + 1 by omega)

/-- The value at `0` of the RT resultant of a coprime pair with `d ≠ 0`. -/
theorem eval_zero_monoRTResultant_ne_zero (η : k[X]) {a d : k[X]} (hcop : IsCoprime a d)
    (hd0 : d ≠ 0) : (monoRTResultant η a d).eval 0 ≠ 0 := by
  intro h
  rw [eval_monoRTResultant, C_0, zero_mul, sub_zero] at h
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_le_natDegree_rtPoly η a d)
  rw [hj, resultant_add_right_deg (f := d) (g := a) (m := d.natDegree) (n := a.natDegree) j
    (le_refl _), coeff_natDegree] at h
  rcases mul_eq_zero.mp h with h | h
  · exact leadingCoeff_ne_zero.mpr hd0 (pow_eq_zero_iff'.mp h).1
  · exact resultant_ne_zero d a hcop.symm h

end Resultant

section Side

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [FastResultant K] [Differential K]

/-- The stage's `R` is `monoRTResultant` of its inputs, and `a`, `d` are coprime. -/
theorem logInputs_res (η₀ : K) (f : Frac K) :
    CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.2 =
      monoRTResultant (Polynomial.C η₀) (CompPoly.CPolynomial.toPoly (logInputs η₀ f).1)
        (CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.1) ∧
    IsCoprime (CompPoly.CPolynomial.toPoly (logInputs η₀ f).1)
      (CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.1) := by
  have hD : ∀ x : K, (RingHom.id K) x′ = ((RingHom.id K) x)′ := fun _ => rfl
  obtain ⟨-, -, hcop, -⟩ := residueInputsX_spec (RingHom.id K) hD (CPolynomial.C η₀) f.1
  simp only [pm, Polynomial.map_id] at hcop
  refine ⟨?_, hcop⟩
  have hB := Poly.toPoly_polyDM (CPolynomial.C η₀)
    (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.2
  rw [CPolynomial.C_toPoly] at hB
  refine (congrArg CompPoly.CPolynomial.toPoly (rtResultantF_eq _ _ _)).trans ?_
  exact toPoly_rtResultantM' (Polynomial.C η₀) _ _ _ hB

/-- **`R(0) ≠ 0`** (Appendix I v2 §5, signed off; M-4). -/
theorem logInputs_eval_zero (η₀ : K) (f : Frac K) (h1 : 1 ≤ (logInputs η₀ f).2.2.1.natDegree) :
    (logInputs η₀ f).2.2.2.eval 0 ≠ 0 := by
  obtain ⟨hR, hcop⟩ := logInputs_res η₀ f
  have hd0 : CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.1 ≠ 0 := fun h => by
    rw [CompPoly.CPolynomial.natDegree_toPoly, h, Polynomial.natDegree_zero] at h1; omega
  rw [CompPoly.CPolynomial.eval_toPoly, hR]
  exact eval_zero_monoRTResultant_ne_zero _ hcop hd0

/-- **The `deg d = 0` branch** (Appendix I v2 §5, signed off; M-2): `R` is a nonzero constant. -/
theorem rtResultantM_deg_zero (η₀ : K) (f : Frac K) (h0 : (logInputs η₀ f).2.2.1.natDegree = 0) :
    (logInputs η₀ f).2.2.2 ≠ 0 ∧ (logInputs η₀ f).2.2.2.natDegree = 0 := by
  obtain ⟨hR, hcop⟩ := logInputs_res η₀ f
  have hdm := logInputs_den_monic η₀ f
  set d := (logInputs η₀ f).2.2.1
  set a := (logInputs η₀ f).1
  have hd1 : CompPoly.CPolynomial.toPoly d = 1 := by
    have hm : (CompPoly.CPolynomial.toPoly d).Monic := by
      rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hdm
    exact Polynomial.eq_one_of_monic_natDegree_zero hm (by
      rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact h0)
  refine ⟨fun h => monoRTResultant_ne_zero _ hcop (by
    rw [← hR, h, CompPoly.CPolynomial.toPoly_zero]), ?_⟩
  -- `a` is a remainder modulo `1`, so `0`
  have ha0 : CompPoly.CPolynomial.toPoly a = 0 := by
    have hcop' := hcop
    rw [hd1] at hcop'
    show CompPoly.CPolynomial.toPoly (CPolynomial.modU _ _) = 0
    have hden : (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1.den ≠ 0 :=
      (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1.den_ne_zero
    rw [CPolynomial.modU_toPoly _ _ hden]
    have : CompPoly.CPolynomial.toPoly (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1.den = 1 :=
      hd1
    rw [this, EuclideanDomain.mod_one]
  have hle := natDegree_monoRTResultant_le (Polynomial.C η₀) (CompPoly.CPolynomial.toPoly a)
    (CompPoly.CPolynomial.toPoly d)
  rw [← hR, hd1, ha0] at hle
  have hrt : (rtPoly (Polynomial.C η₀) 0 1).natDegree = 0 := by
    simp [rtPoly, Derivation.map_one_eq_zero]
  rw [hrt, Polynomial.natDegree_one] at hle
  rw [CompPoly.CPolynomial.natDegree_toPoly]; omega

end Side

end Risch.Run

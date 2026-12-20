import Risch.GC.C6c3.Defs
import Risch.GC.C5c.Reduced

/-!
# ADR 0065 C6c-3, S2–S3: `Pic⁰` over a finite field is torsion (Riemann's inequality, no Weil)

* **S2 `finite_effective`.** A place `P` has `placeDeg P ≥ 1`. A finite place of degree `≤ d` contains the minimal
  polynomial (over `F`) of the residue of `x`, a nonzero polynomial of degree `≤ d`: finitely many such polynomials
  over a finite field, and finitely many height-one primes contain each (`finite_setOf_mem`). The places at infinity
  are finitely many (`finite_infPlace`). An effective divisor of degree `d` has `E P · deg P ≤ d`, so it lies in the
  finite interval `[0, U]`, `U = Σ_{deg P ≤ d} d·P`.
* **S3 `torsion_of_finite`.** With `g = genusC δ` and `A∞ = xInf C` (degree `n ≥ 2`), Riemann's inequality
  (`riemannC`) gives `φ_N ≠ 0` in `L(N·D + g·A∞)`, since that divisor has degree `g·n ≥ g`. Then
  `E_N = N·D + g·A∞ + div φ_N` is effective of degree `g·n` (`deg_divOf`), so by S2 and the pigeonhole principle
  `E_M = E_N` for some `M < N`, and `(N − M)·D = div φ_M − div φ_N`: `φ_M / φ_N` witnesses it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Ord

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)

/-! ## S2–S3 termination: `Pic⁰` over a finite field is torsion (Riemann's inequality, no Weil) -/

section Finite

variable {F : Type} [Field F] [DecidableEq F] [Finite F] [PerfectField F] (C : Curve F)
  [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)]

open IsDedekindDomain Risch.GC.C5c

/-- Polynomials of bounded degree over a finite field are finitely many. -/
lemma finite_natDegree_le (d : ℕ) : {q : Polynomial F | q.natDegree ≤ d}.Finite := by
  refine Set.Finite.of_finite_image (f := fun q : Polynomial F => fun i : Fin (d + 1) => q.coeff i)
    (Set.toFinite _) ?_
  intro p hp q hq h
  change p.natDegree ≤ d at hp
  change q.natDegree ≤ d at hq
  ext i
  by_cases hi : i ≤ d
  · exact congrFun h ⟨i, by omega⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- A finite place of degree `≤ d` contains a nonzero polynomial of degree `≤ d` (the minimal polynomial of the
residue of `x`). -/
lemma exists_poly_mem (v : HeightOneSpectrum (K.OC C)) {d : ℕ} (hv : placeDeg C (.inl v) ≤ d) :
    ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ d ∧ algebraMap (Polynomial F) (K.OC C) q ∈ v.asIdeal := by
  have h1 : 0 < Module.finrank F (K.OC C ⧸ v.asIdeal) := one_le_placeDeg (C := C) (.inl v)
  have : Module.Finite F (K.OC C ⧸ v.asIdeal) := Module.finite_of_finrank_pos h1
  have : Module.Free F (K.OC C ⧸ v.asIdeal) := Module.Free.of_divisionRing F _
  let f : Polynomial F →ₐ[F] K.OC C ⧸ v.asIdeal :=
    (Ideal.Quotient.mkₐ F v.asIdeal).comp (IsScalarTower.toAlgHom F (Polynomial F) (K.OC C))
  let xb : K.OC C ⧸ v.asIdeal := f Polynomial.X
  have hint : IsIntegral F xb := Algebra.IsIntegral.isIntegral xb
  refine ⟨minpoly F xb, minpoly.ne_zero hint, (minpoly.natDegree_le xb).trans hv, ?_⟩
  have hf : f (minpoly F xb) = 0 := by
    rw [← Polynomial.aeval_X_left_apply (minpoly F xb), ← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval F xb
  exact (Ideal.Quotient.eq_zero_iff_mem).1 hf

/-- The finite places of degree `≤ d` are finitely many. -/
lemma finite_fin_placeDeg_le (d : ℕ) : {v : HeightOneSpectrum (K.OC C) | placeDeg C (.inl v) ≤ d}.Finite := by
  refine ((finite_natDegree_le d).biUnion fun q _ =>
    (show {v : HeightOneSpectrum (K.OC C) | q ≠ 0 ∧ algebraMap (Polynomial F) (K.OC C) q ∈ v.asIdeal}.Finite from
      ?_)).subset ?_
  · by_cases hq : q = 0
    · simp [hq]
    · exact (K.finite_setOf_mem (algebraMap_OC_poly_ne_zero hq)).subset fun v hv => hv.2
  · intro v hv
    obtain ⟨q, hq, hqd, hqv⟩ := exists_poly_mem C v hv
    exact Set.mem_biUnion (x := q) hqd ⟨hq, hqv⟩

/-- The places of degree `≤ d` are finitely many. -/
lemma finite_placeDeg_le (d : ℕ) : {P : K.Place C | placeDeg C P ≤ d}.Finite := by
  refine (((finite_fin_placeDeg_le C d).image Sum.inl).union
    (Set.finite_range (Sum.inr : K.InfPlace C → K.Place C))).subset ?_
  rintro (v | w) h
  · exact Or.inl ⟨v, h, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

/-- On an effective divisor, one term of the degree is at most the degree. -/
lemma mul_placeDeg_le_deg {E : K.Divisor C} (hE : 0 ≤ E) (P : K.Place C) :
    E P * placeDeg C P ≤ Divisor.deg C E := by
  classical
  unfold Divisor.deg Finsupp.sum
  by_cases hP : P ∈ E.support
  · exact Finset.single_le_sum (f := fun Q => E Q * (placeDeg C Q : ℤ))
      (fun Q _ => mul_nonneg (hE Q) (Nat.cast_nonneg _)) hP
  · rw [Finsupp.notMem_support_iff.1 hP, zero_mul]
    exact Finset.sum_nonneg fun Q _ => mul_nonneg (hE Q) (Nat.cast_nonneg _)

/-- **C6c-3-S2 `finite_effective`.** Over a finite field, the effective divisors of a given degree are finitely
many (a place of degree `f` lies over an irreducible `π ∈ F[x]` of degree `≤ f`, or over `t`; finitely many such
`π`, finitely many places over each). -/
theorem finite_effective (d : ℤ) :
    {E : Risch.GC.K.Divisor C | 0 ≤ E ∧ Risch.GC.C5c.Divisor.deg C E = d}.Finite := by
  classical
  let S : Finset (K.Place C) := (finite_placeDeg_le C d.toNat).toFinset
  let U : K.Divisor C := ∑ P ∈ S, Finsupp.single P (d.toNat : ℤ)
  have hU : ∀ P, U P = if P ∈ S then (d.toNat : ℤ) else 0 := fun P => by
    simp only [U, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  refine (Set.finite_Icc 0 U).subset ?_
  rintro E ⟨hE, hd⟩
  refine ⟨hE, fun P => ?_⟩
  rw [hU]
  by_cases hP : E P = 0
  · rw [hP]; split_ifs <;> omega
  · have h1 : 1 ≤ E P := lt_of_le_of_ne (hE P) (Ne.symm hP)
    have h2 := mul_placeDeg_le_deg C hE P
    have h3 : (1 : ℤ) ≤ placeDeg C P := by exact_mod_cast one_le_placeDeg (C := C) P
    rw [hd] at h2
    have hpd : (placeDeg C P : ℤ) ≤ d := by nlinarith
    have hmem : P ∈ S := by
      simp only [S, Set.Finite.mem_toFinset]
      change placeDeg C P ≤ d.toNat
      omega
    simp only [hmem, ↓reduceIte]
    rw [Int.toNat_of_nonneg (by omega)]
    nlinarith

/-- An accepted curve has `n ≥ 2`. -/
lemma two_le_n {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) : 2 ≤ C.n := by
  have h := accept_checkMax hA
  simp only [checkMax, checkMaxAt, Bool.and_eq_true] at h
  have hv : C.Valid = true := h.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact hv.1

/-- **C6c-3-S3 `torsion_of_finite`** (`Pic⁰(C/F)` is torsion; §28.3's termination). Over a finite field, on an
accepted curve, every degree-0 divisor has a principal multiple. Proof: `A∞ = xInf C` has degree `n ≥ 1`; with
`t·n ≥ g`, Riemann's inequality (`riemannC`) gives `φ_N ≠ 0` in `L(N·D + t·A∞)`, so
`E_N = div φ_N + N·D + t·A∞` is effective of degree `t·n` (S2: finitely many); two agree, `E_N = E_M`, `N > M`, and
`(N − M)·D = div(φ_M/φ_N)`. (Departure from §28.3's `D′ − g·P₀`: `P₀` rational need not exist over `𝔽_p` without
Weil; `t·A∞` needs no point.) -/
theorem torsion_of_finite {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (D : Risch.GC.K.Divisor C)
    (hD : Risch.GC.C5c.Divisor.deg C D = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  classical
  set g := genusC δ
  have hn := two_le_n C hA
  have hex : ∀ N : ℕ, ∃ φ : FF C, φ ≠ 0 ∧ φ ∈ K.LSub C (N • D + g • xInf C) := by
    intro N
    have h := riemannC hA (N • D + g • xInf C)
    rw [deg_add, deg_nsmul, hD, deg_nsmul, deg_xInf] at h
    have h1 : 1 ≤ Module.finrank F (K.LSub C (N • D + g • xInf C)) := by
      have : (g : ℤ) ≤ g * C.n := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ C.n))
      have : (1 : ℤ) ≤ Module.finrank F (K.LSub C (N • D + g • xInf C)) := by linarith
      exact_mod_cast this
    obtain ⟨z, hz, hz0⟩ := exists_ne_zero_of_finrank h1
    exact ⟨z, hz0, hz⟩
  choose φ hφ0 hφ using hex
  let E : ℕ → K.Divisor C := fun N => N • D + g • xInf C + divOf C (φ N) (hφ0 N)
  have hEmem : ∀ N, E N ∈ {E : K.Divisor C | 0 ≤ E ∧ Divisor.deg C E = g * C.n} := by
    intro N
    refine ⟨fun P => ?_, ?_⟩
    · have h := hφ N P
      rw [val_divOf (hφ0 N) P, WithZero.exp_le_exp, Finsupp.add_apply] at h
      simp only [E, Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
      omega
    · simp only [E]
      rw [deg_add, deg_add, deg_nsmul, hD, deg_nsmul, deg_xInf, deg_divOf hA]
      ring
  obtain ⟨M, N, hMN, hE⟩ := (finite_effective C ((g : ℤ) * C.n)).exists_lt_map_eq_of_forall_mem hEmem
  refine ⟨N - M, by omega, φ M / φ N, div_ne_zero (hφ0 M) (hφ0 N), fun P => ?_⟩
  have hP := congrArg (fun X : K.Divisor C => X P) hE
  simp only [E, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hP
  rw [div_eq_mul_inv, K.Place.val_mul, val_inv, val_divOf (hφ0 M) P, val_divOf (hφ0 N) P, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, nsmul_eq_mul]
  push_cast [Nat.cast_sub hMN.le]
  linarith

end Finite

end Risch.GC.C6c.Ord

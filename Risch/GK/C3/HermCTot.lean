import Risch.GK.C3.HermC
import Risch.GK.C3.Lemma1b

/-!
# ADR 0065 GK group 3 (over a constant field `K`): C3-S6, Trager's Hermite reduction always passes `checkHerm`

Ported from `Risch/GC/C3/HermC.lean` (`checkHerm_hermC`; ADR 0065 §28.49–§28.52, route R), over `K` with
`ClassCBase K` and `PresComplete K` (C3-S2 and C3-S5 read C3-S3 through the generic `fibreC2`); same proof with the
generic twins. The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding checkHerm_hermC squarefree_derivC_E det_coprime_C derivC_matId checkHerm_of_valB deriv_vvalB loop_valB val_mul_dB vvalB vvalB_eq vvalB_ladd vvalB_nil vvalB_split

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.AlgCK.ClassCBase K] [Risch.AlgCK.PresComplete K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC.K CompPoly Risch.GK.GCInt Risch.GK.M4.P3
open Risch.GC hiding bE hk lget_ladd lget_lscale
open Risch.AlgC.M4.P3 hiding card_normalizedFactors_le colRepl colReplV cramer_row dvd_pow_of_primes fyMat fy_mulVec fy_mul_qP fy_mul_ymon hermLoop hermStep length_yreduce lget_map_mul lget_qP lget_solveModV lget_stepS lget_ymon mget_fyMat ne_of_tp normXgcd_inv normXgcd_one qP radP resP resP_ne solveModV solve_correct stepS sysMat toMat_colRepl toMat_colReplV toMat_sysMat toPoly_radP tp_ne trMat trMat_mulVec ymon yval_ymon
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3hc (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **C3-S6 (C3's totality).** On C1's basis, Trager's Hermite reduction always passes `checkHerm`. -/
theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt K) (hg : g.d ≠ 0) :
    checkHerm C B (derivC C B) g (hermC C B g) = true := by
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hS1 := checkDeriv_derivC hB
  set w := derivC C B with hw
  have hE0 : tp w.E ≠ 0 := tp_ne (checkDeriv_E hS1)
  have hEsq : Squarefree (tp w.E) := squarefree_derivC_E hB
  set M : Fin C.n → Fin C.n → K[X] := fun i j => tp (mget w.M i j)
  have hM : ∀ i : Fin C.n, ιA (tp w.E) * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k := fun i => by
    rw [derivC_matId hmax i.2, ← Fin.sum_univ_eq_sum_range (fun k => ιA (tp (mget w.M i k)) * bE C B k)]
  have hgd := tp_ne hg
  set F := tp g.d * tp w.E with hF
  have hF0 : F ≠ 0 := mul_ne_zero hgd hE0
  set R := radP (g.d * w.E) with hR
  have hRt : tp R = Risch.GK.M1.SqfPart.sq F := by rw [hR, toPoly_radP, CPolynomial.toPoly_mul]
  have hRsq : Squarefree (tp R) := hRt ▸ Risch.GK.M1.SqfPart.squarefree_sq hF0
  set V := hermVw w.E g.d with hVdef
  have hVt : tp V = Polynomial.C (tp R).leadingCoeff⁻¹ * tp R := by
    rw [hVdef, hermVw, tp_monicP]
  have hlc : (tp R).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hRsq.ne_zero
  have hVm : (tp V).Monic := hVt ▸ monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hV0 : tp V ≠ 0 := hVm.ne_zero
  have hVne : V ≠ 0 := ne_of_tp hV0
  have hVsq : Squarefree (tp V) := by
    rw [hVt, (associated_unit_mul_left _ _ (isUnit_C.2 (inv_ne_zero hlc).isUnit)).squarefree_iff]; exact hRsq
  have hVcop : IsCoprime (tp V) (derivative (tp V)) := PerfectField.separable_iff_squarefree.2 hVsq
  have hdvdV : ∀ p : K[X], p ∣ tp R → p ∣ tp V := fun p hp => hVt ▸ dvd_mul_of_dvd_right hp _
  have hEV : tp w.E ∣ tp V := hdvdV _ (hRt ▸ Risch.GK.M1.SqfPart.dvd_sq_of_squarefree hF0 hEsq (dvd_mul_left _ _))
  set T := V / w.E with hT
  have hTE : tp T * tp w.E = tp V := by
    rw [hT, Risch.Poly.toPoly_div', mul_comm]; exact EuclideanDomain.mul_div_cancel' hE0 hEV
  set Kd := g.d.natDegree with hK
  have hgV : tp g.d ∣ tp V ^ (Kd + 1) := dvd_pow_of_primes _ _ hgd hV0
    (fun p hp hpd => hdvdV p (hRt ▸ Risch.GK.M1.SqfPart.prime_dvd_sq hF0 hp (dvd_mul_of_dvd_left hpd _)))
    (Kd + 1) (by rw [hK, CPolynomial.natDegree_toPoly]; omega)
  set A0 := g.c.map fun c => c * (V ^ (Kd + 1) / g.d) with hA0
  have hsolve : ∀ (k : ℕ), 1 ≤ k → ∀ A : List (Poly K), ∀ i < C.n,
      tp V ∣ tp (lget A i) - tp (lget (stepS C.n V T w.M k (hermStep C.n V T w.M k A).1) i) := by
    intro k hk A i hi
    refine solve_correct C.n k V T w.M hVm ?_ A i hi
    have hmat : toMat (sysMat C.n k V T w.M) C.n = trMat 1 (tp V) (tp T) M k := by
      refine Matrix.ext fun a b => ?_
      rw [toMat_sysMat, trMat, mul_one]
      congr 1
      by_cases hab : (b : ℕ) = a
      · rw [ite_eq_left hab, ite_eq_left (Fin.ext hab)]
      · rw [ite_eq_right hab, ite_eq_right fun h => hab (congrArg Fin.val h)]
    rw [hmat]
    exact det_coprime_C hB 1 (tp V) (tp T) (tp w.E) hV0 hVcop isCoprime_one_left (by rw [hTE, one_mul]) M hM k hk
  have hloop := loop_valB (C := C) (B := B) hS1 V T hVne hTE hsolve Kd A0
  have hgA : g.val C B = vvalB (C := C) B V A0 (Kd + 1) := by
    obtain ⟨q, hq⟩ := hgV
    have hdiv : tp (V ^ (Kd + 1) / g.d) = q := by
      rw [Risch.Poly.toPoly_div', CPolynomial.toPoly_pow, hq, mul_div_cancel_left₀ _ hgd]
    have hgd0 : algebraMap K[X] (FF C) (tp g.d) ≠ 0 := ιA_ne hg
    have hV0' : algebraMap K[X] (FF C) (tp V) ≠ 0 := ιA_ne hVne
    rw [vvalB_eq, BElt.val]
    simp only [hA0, lget_map_mul, CPolynomial.toPoly_mul, hdiv]
    have hq' : algebraMap K[X] (FF C) q =
        algebraMap K[X] (FF C) (tp V) ^ (Kd + 1) * (algebraMap K[X] (FF C) (tp g.d))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hgd0, ← map_pow, ← map_mul, mul_comm, ← hq]
    simp only [map_mul, hq']
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hbz := normXgcd_inv (p := V) (q := CPolynomial.derivative V)
    (by rw [CPolynomial.derivative_toPoly]; exact hVcop)
  refine checkHerm_of_valB hmax hS1 g (hermC C B g) hg ?_ hVne ?_ ?_
  · change V ^ Kd ≠ 0
    exact ne_of_tp (by rw [CPolynomial.toPoly_pow]; exact pow_ne_zero _ hV0)
  · change _ * V + _ * CPolynomial.derivative V = 1
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_one]; exact hbz
  · change g.val C B = (BElt.val C B ⟨(hermLoop C.n V T w.M Kd A0).1, V ^ Kd⟩)′ +
      BElt.val C B ⟨(hermLoop C.n V T w.M Kd A0).2, V⟩
    rw [hgA, hloop]
    have hr : BElt.val C B ⟨(hermLoop C.n V T w.M Kd A0).2, V⟩ = vvalB (C := C) B V (hermLoop C.n V T w.M Kd A0).2 1 := by
      rw [vvalB, pow_one]
    rw [hr]; rfl

end Risch.GK.C3

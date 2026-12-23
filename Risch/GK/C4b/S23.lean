import Risch.GK.C4b.Inf
import Risch.GK.C4b.Sound
import Risch.GK.C4b.Iff
import Risch.GK.C4b.FinBound
import Risch.GK.C3.HermCTot

/-!
# ADR 0065 GK group 3 (over a constant field `K`): C4b-S2 and C4b-S3

Ported from `Risch/GC/C4b/{FinBound,Bound,Iff}.lean` (ADR 0065 §28.49–§28.52, route R), over `K` with `ClassCBase K`
and `PresComplete K` (C3-S3 and the places at infinity read the generic `fibreC2`); same proofs. The ℚ files are
unchanged.

* `mem_OC_of_deriv` (no finite poles), **`antideriv_bound`** (C4b-S2, abstract form);
* **`algPart_of_deriv`** (C4b-S2);
* **`sysC_iff`** (C4b-S3, the decision).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4b

open Risch.GC.C4b hiding coord_bound phiInf_eq accept_facts val_t_one val_sig_le bound_of_val inf_place_series
  val_poly_unit val_sig_eq val_r_le val_w_le adjoin_xy map_biv curve_biv ld_map coeff_order_ne coeff_ld_pred
  ld_ne_zero order_ld order_deriv_inf mem_OC_of_deriv antideriv_bound algPart_of_deriv sysC_iff val_V_ge kC sysC
  algPartC le_kC bE_eq_elemR val_eq algPartC_of_coeffs coord_eq_of_sum col_identity_C algPartC_eq deriv_algPart
  sysC_sound

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.AlgCK.ClassCBase K] [Risch.AlgCK.PresComplete K]
open scoped Differential Risch Matrix
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt IsDedekindDomain
open Risch.GK.C3 (derivC hermC checkDeriv_derivC derivC_E_facts)
open Risch.GK.C4 (hermC_V)
open Risch.GC (Curve OrderBasis MaxCert FF lget mget pXK pCK checkMax xF)

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC4b23 (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **No finite poles.** -/
theorem mem_OC_of_deriv (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {w A : FF C} (hA : A ∈ Risch.GC.K.OC C)
    {V : K[X]} (hV0 : V ≠ 0) (hsq : Squarefree V) (hw : w′ = A * (ιA V)⁻¹) : w ∈ Risch.GC.K.OC C := by
  have hval : ∀ P : HeightOneSpectrum (Risch.GC.K.OC C), P.valuation (FF C) w ≤ 1 := by
    intro P
    by_contra hgt
    rw [not_le] at hgt
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hgt; exact not_lt.2 zero_le' hgt
    set e := ((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ)
    have hd : P.valuation (FF C) (w′) = P.valuation (FF C) w * WithZero.exp e :=
      Risch.GK.C3.val_deriv hn hl P (ne_of_gt hgt) hw0
    have hAv : P.valuation (FF C) A ≤ 1 := HeightOneSpectrum.valuation_le_one (K := FF C) P ⟨A, hA⟩
    have hVv := val_V_ge P hV0 hsq
    have hexp0 : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-e) := WithZero.exp_pos
    have h1 : P.valuation (FF C) (w′) ≤ WithZero.exp e := by
      rw [hw, map_mul, map_inv₀]
      calc P.valuation (FF C) A * (P.valuation (FF C) (ιA V))⁻¹ ≤ 1 * (WithZero.exp (-e))⁻¹ :=
            mul_le_mul' hAv (inv_anti₀ hexp0 hVv)
        _ = WithZero.exp e := by rw [one_mul, WithZero.exp_neg, inv_inv]
    have h2 : WithZero.exp e < P.valuation (FF C) (w′) := by
      rw [hd]
      calc WithZero.exp e = 1 * WithZero.exp e := (one_mul _).symm
        _ < P.valuation (FF C) w * WithZero.exp e := mul_lt_mul_of_pos_right hgt WithZero.exp_pos
    exact not_lt.2 h1 h2
  obtain ⟨o, ho⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Risch.GC.K.OC C) (FF C) w hval
  rw [← ho]; exact o.2

/-- **C4b-S2, abstract form:** on C1's acceptance basis, if `w′ = (Σ A_j B_j)/V` (`V` squarefree) and
`deg A_j + δ_j − deg V + 1 ≤ K` for every `A_j ≠ 0`, then `w = Σ a_j B_j` with `deg a_j + δ_j ≤ K` for every
`a_j ≠ 0`. -/
theorem antideriv_bound {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (A : Fin C.n → K[X]) {V : K[X]} (hV0 : V ≠ 0) (hsq : Squarefree V) (Kb : ℕ)
    (hK : ∀ j : Fin C.n, A j ≠ 0 → ((A j).natDegree : ℤ) + δ.getD j 0 - V.natDegree + 1 ≤ Kb)
    {w : FF C} (hw : w′ = (∑ j : Fin C.n, A j • B.elemR C j) * (ιA V)⁻¹) :
    ∃ a : Fin C.n → K[X], w = ∑ j : Fin C.n, a j • B.elemR C j ∧
      ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ Kb := by
  classical
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf C hl (Fact.out)⟩
  have hB : checkMax C B mc = true := by
    have h := hA; unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1
  have hspan : B.span C = (Risch.GC.K.OC C).toSubmodule := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hel : B.elemR C = B.elem C := Risch.GC.KR.elemR_eq_elem C B
  have hAmem : (∑ j : Fin C.n, A j • B.elemR C j) ∈ Risch.GC.K.OC C := by
    rw [← Subalgebra.mem_toSubmodule, ← hspan, hel]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hwO := mem_OC_of_deriv hn hl hAmem hV0 hsq hw
  rw [← Subalgebra.mem_toSubmodule, ← hspan] at hwO
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 hwO
  have hwa : w = ∑ j : Fin C.n, a j • B.elemR C j := by rw [hel, ← ha]
  refine ⟨a, hwa, bound_of_val hA a Kb fun p => ?_⟩
  rw [← hwa]
  have hpow : Risch.GC.K.Place.val C (.inr p) (xF C ^ Kb) = Risch.GC.K.Place.val C (.inr p) (xF C) ^ Kb := by
    simp only [Risch.GC.K.Place.val, map_pow]
  rw [hpow]
  refine val_w_le hn hl p hw ((Kb : ℤ) - 1) ?_ Kb (by omega)
  -- `r`'s valuation
  have hr := val_r_le hA p.1 p.2 A hV0 ((Kb : ℤ) - 1) (fun j hj => by have := hK j hj; omega)
  have hx : Risch.GC.K.Place.val C (.inr p) (xF C) =
      (p.1.valuation (FF C.atInf) (algebraMap (RatFunc K) (FF C.atInf) (RatFunc.X : RatFunc K)))⁻¹ := by
    simp only [Risch.GC.K.Place.val, Risch.GC.K.phiInf_xF, map_inv₀]; rfl
  rw [hx, inv_zpow']
  exact hr


/-- **C4b-S2 (the bound).** Every `w` with `w′ = r` is in the span of the unknowns. -/
theorem algPart_of_deriv {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (g : BElt K) (hg : g.d ≠ 0) (w : FF C) (hw : w′ = BElt.val C B (hermC C B g).r) :
    ∃ cs : List K, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧
      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by
  classical
  have hB : checkMax C B mc = true := by
    have h := hA; unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1
  have hmax : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨hVm, hVc⟩ := hermC_V hB g hg
  set r := (hermC C B g).r
  set Kb := kC C.n r δ
  obtain ⟨a, hwa, hdeg⟩ := antideriv_bound hA hn hl (fun j => tp (lget r.c j)) hVm.ne_zero
    (Polynomial.Separable.squarefree hVc) Kb
    (fun j _ => by rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly]; exact le_kC C.n r δ j.2)
    (by rw [hw, val_eq hmax])
  refine ⟨(unkC C.n Kb δ).map fun ij => if h : ij.2 < C.n then (a ⟨ij.2, h⟩).coeff ij.1 else 0, by simp, ?_⟩
  rw [algPartC_of_coeffs hmax Kb δ a hdeg, hwa]


/-- **C4b-S3 (the decision).** -/
theorem sysC_iff {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (g : BElt K) (hg : g.d ≠ 0) :
    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) ↔
      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by
  classical
  have hB : checkMax C B mc = true := by
    have h := hA; unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1
  have hmaxK : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  constructor
  · rintro ⟨cs, hcs⟩; exact ⟨_, sysC_sound hB g hg cs hcs⟩
  rintro ⟨w, hw⟩
  obtain ⟨cs, hlen, rfl⟩ := algPart_of_deriv hA hn hl g hg w hw
  have hD := checkDeriv_derivC hB
  have hE0 : tp (derivC C B).E ≠ 0 := (derivC_E_facts hmaxK).1
  have hV0 : tp (hermC C B g).r.d ≠ 0 := (hermC_V hB g hg).1.ne_zero
  simp only [sysC]
  set r := (hermC C B g).r
  set D := derivC C B
  set us := unkC C.n (kC C.n r δ) δ
  set cols := us.map (Risch.GK.M4.P5.colP C.n r.d D)
  set rhs := (List.range C.n).map fun l => D.E * lget r.c l
  set M := Risch.GK.M1.linBound cols rhs
  have hcl : cols.length = us.length := List.length_map _
  obtain ⟨-, hinc⟩ := Risch.AlgC.M1.solveF_cases (C.n * M) cols.length (Risch.GK.M1.linMat C.n M cols)
    (Risch.GK.M1.linVec C.n M rhs)
  rcases hs : Risch.Linear.solveF (C.n * M) cols.length (Risch.GK.M1.linMat C.n M cols)
      (Risch.GK.M1.linVec C.n M rhs) with x | y
  · exact ⟨_, rfl⟩
  exfalso
  obtain ⟨hyA, hyu⟩ := hinc y hs
  -- the coefficients as functions
  set x' : Fin us.length → K := fun t => cs[t]'(by rw [hlen]; exact t.2)
  have hcs : cs = (List.finRange us.length).map x' := by
    refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_; simp [x']
  set c : Fin cols.length → K := fun t => x' (Fin.cast hcl t)
  -- the coordinate identities from `w′ = r`
  have hid := deriv_algPart hD r.d us (fun ij hij => Risch.GC.C4b.mem_unkC hij) x'
  rw [← hcs, hw, val_eq hmaxK] at hid
  have hrhs : ιA (tp D.E) * ιA (tp r.d) * ((∑ j : Fin C.n, tp (lget r.c j) • B.elemR C j) * (ιA (tp r.d))⁻¹) =
      ∑ l ∈ Finset.range C.n, ιA (tp D.E * tp (lget r.c l)) * Risch.GC.K.bE C B l := by
    have hinj := FaithfulSMul.algebraMap_injective K[X] (FF C)
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ((map_ne_zero_iff _ hinj).2 hV0), mul_one, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun l => ιA (tp D.E * tp (lget r.c l)) * Risch.GC.K.bE C B l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, ← bE_eq_elemR hmaxK l.2, map_mul]; ring
  rw [hrhs] at hid
  have hco := coord_eq_of_sum hmaxK _ _ hid
  have hsys : (Risch.GK.M1.linMat C.n M cols) *ᵥ c = Risch.GK.M1.linVec C.n M rhs := by
    have := (Risch.GK.M4.P5.sys_iff (F := K) C.n cols rhs c).2 (fun l hl => by
      simp only [Algebra.algebraMap_self, Polynomial.map_id]
      rw [Risch.GC.K.lget_map_range _ hl, CPolynomial.toPoly_mul]
      refine Eq.trans ?_ (hco l hl).symm
      refine Fintype.sum_equiv (finCongr hcl) _ _ fun t => ?_
      simp only [c, finCongr_apply, cols]
      rw [List.getD_eq_getElem _ _ (by have := t.2; simp only [cols, List.length_map] at this ⊢; exact this),
        List.getElem_map]
      rfl)
    simpa [Algebra.algebraMap_self] using this
  apply hyu
  rw [← hsys, Matrix.dotProduct_mulVec, hyA, zero_dotProduct]


end Risch.GK.C4b

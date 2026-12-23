import Risch.GC.C4b.InfVal
import Risch.GK.C4b.Chain
import Risch.GK.C4.ResZero

/-!
# ADR 0065 GK group 3 (over a constant field `K`): C4b-S2 at infinity (Trager, thesis pp. 49–50)

Ported from `Risch/GC/C4b/{InfBound,InfVal}.lean` (ADR 0065 §28.49–§28.52, route R), over `K` with `ClassCBase K` and
`PresComplete K`; same proofs. The places at infinity come from the generic `fibreC2` on `C.atInf` over `t` with the
run's services (`Risch.GK.C4.Fk`, `FDk`, `Sk`); `inf_place_series` also states that its `ψ = ε ∘ φ` fixes `K` (from
the expansion's `K`-part and `sigK_const`), which the chain rule over `K` needs. The ℚ files are unchanged.

* `coord_bound`, `phiInf_eq`, `accept_facts`, `val_t_one`, `val_sig_le`, **`bound_of_val`**;
* **`inf_place_series`**, `val_poly_unit`, `val_sig_eq`, `val_r_le`, **`val_w_le`** (Lemma [3] applied).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4b

open Risch.GC.C4b hiding coord_bound phiInf_eq accept_facts val_t_one val_sig_le bound_of_val inf_place_series
  val_poly_unit val_sig_eq val_r_le val_w_le adjoin_xy map_biv curve_biv ld_map coeff_order_ne coeff_ld_pred
  ld_ne_zero order_ld order_deriv_inf

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.AlgCK.ClassCBase K] [Risch.AlgCK.PresComplete K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial CompPoly Risch.GC Risch.GC.AC Risch.GC.K Risch.GC.KR IsDedekindDomain

local notation "κ" => algebraMap (Polynomial K) (RatFunc K)
local notation "tp" => CPolynomial.toPoly

/-- **The coordinate bound at infinity.** -/
theorem coord_bound {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : checkAccept C B mc Bi mci δ = true) (a : Fin C.n → Polynomial K) (Kb : ℕ)
    (hz : IsIntegral (Polynomial K) (algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ Kb) *
      Risch.GC.AC.phiInf C (∑ j : Fin C.n, a j • B.elemR C j))) :
    ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ Kb := by
  classical
  have h := hA
  unfold checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, hloc⟩, hp⟩, hlen⟩, hδ0⟩, hδi⟩, hone0⟩, hone⟩, hrel⟩ := h
  have hval : C.Valid = true := by
    have := hmax; simp only [checkMax, checkMaxAt, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  obtain ⟨hn2, hl⟩ := hval
  haveI : Nontrivial (FF C) := Risch.GC.KR.nontrivial_FF C hl (by omega)
  have hlI : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf, hl]
  haveI : Nontrivial (FF C.atInf) := Risch.GC.KR.nontrivial_FF C.atInf hlI (by show 1 ≤ C.n; omega)
  have hfB := Risch.GC.KR.checkMaxAt_basis (show checkMaxAt C B mc = true by
    simp only [checkMax, Bool.and_eq_true] at hmax; exact hmax.1.1)
  have hfI := Risch.GC.KR.checkMaxAt_basis hloc
  have hden : ∀ j : Fin C.n, lget B.den j ≠ 0 := fun j => hfB.order.den_ne j j.2
  have hdenI : ∀ j : Fin C.n, lget Bi.den j ≠ 0 := fun j => hfI.order.den_ne j j.2
  have hφB : ∀ j : Fin C.n, Risch.GC.AC.phiInf C (B.elemR C j) =
      algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j := by
    intro j
    rw [delta_elem C B Bi j _ (hrel j j.2) (hden j) (hdenI j), ← mul_assoc, ← map_mul, ← zpow_add₀ RatFunc.X_ne_zero,
      neg_add_cancel, zpow_zero, map_one, one_mul]
  have hsmulI : ∀ (c : Polynomial K) (x : FF C.atInf), c • x = algebraMap (RatFunc K) (FF C.atInf) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
  have hsmulF : ∀ (c : Polynomial K) (x : FF C), c • x = algebraMap (RatFunc K) (FF C) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C)]
  set z := algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ Kb) *
      Risch.GC.AC.phiInf C (∑ j : Fin C.n, a j • B.elemR C j)
  obtain ⟨hwmem, hw0⟩ := local_mem hloc hp z hz
  obtain ⟨cI, hcI⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 hwmem
  set r : Fin C.n → RatFunc K := fun j =>
    κ (tp mci.w) * Risch.GC.K.sigK (κ (a j)) * (RatFunc.X : RatFunc K) ^ (-(δ.getD j 0 - (Kb : ℤ)))
  have h1 : algebraMap (Polynomial K) (FF C.atInf) (tp mci.w) * z =
      ∑ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf) (r j) * Bi.elemR C.atInf j := by
    simp only [z, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmulF, map_mul, phiInf_of, hφB j, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
    have hX : (RatFunc.X : RatFunc K) ^ (-(δ.getD j 0 - (Kb : ℤ))) =
        (RatFunc.X : RatFunc K) ^ Kb * (RatFunc.X : RatFunc K) ^ (-(δ.getD j 0)) := by
      rw [← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]; ring_nf
    simp only [r, hX, map_mul]
    ring
  have h2 : (∑ j : Fin C.n, cI j • Bi.elemR C.atInf j) =
      ∑ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf) (κ (cI j)) * Bi.elemR C.atInf j :=
    Finset.sum_congr rfl fun j _ => hsmulI _ _
  have hexp : ∑ j : Fin C.n, (r j - κ (cI j)) • Bi.elemR C.atInf j = 0 := by
    simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← h1, ← h2]
    exact sub_eq_zero.2 hcI.symm
  have hli : LinearIndependent (RatFunc K) (fun j : Fin C.n => Bi.elemR C.atInf j) := by
    have := (Risch.GC.KR.bK hfI).linearIndependent
    rwa [show ⇑(Risch.GC.KR.bK hfI) = fun j => Bi.elemR C.atInf j from funext fun j => by
      rw [Risch.GC.KR.bK_apply, Risch.GC.KR.bv_eq_elem hfI]] at this
  have hcoef : ∀ j : Fin C.n, κ (cI j) = r j := fun j =>
    (sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ hexp j)).symm
  intro j hj
  have := deg_bound hj hw0 (hcoef j)
  linarith


/-- C1's `φ` (`AdjoinRoot.lift`) is G3's (`atInf_equiv`): both send `r ∈ ℚ(x)` to `σ(r)` and `y` to `t^{−E}·y`. -/
lemma phiInf_eq (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)] :
    Risch.GC.AC.phiInf C = (Risch.GC.K.phiInf C : FF C →+* FF C.atInf) := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext r
    simp only [RingHom.comp_apply]
    rw [← AdjoinRoot.algebraMap_eq, Risch.GC.AC.phiInf_of, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_algebraMap]
  · change Risch.GC.AC.phiInf C (yF C) = Risch.GC.K.phiInf C (yF C)
    rw [Risch.GC.AC.phiInf_y, Risch.GC.K.phiInf_yF, Risch.GC.AC.tInvE, mul_comm]
    congr 1
    rw [xF, ← AdjoinRoot.algebraMap_eq, ← map_pow, ← map_inv₀]



section Accept

variable {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}

/-- The pieces of C1's acceptance certificate used here. -/
lemma accept_facts (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    2 ≤ C.n ∧ checkMaxAt C.atInf Bi mci = true ∧
      (∀ j : Fin C.n, Risch.GC.AC.phiInf C (B.elemR C j) =
        algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j) ∧
      ∀ j : Fin C.n, IsIntegral (Polynomial K) (Bi.elemR C.atInf j) := by
  classical
  have h := hA
  unfold Risch.GC.AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, hloc⟩, hp⟩, hlen⟩, hδ0⟩, hδi⟩, hone0⟩, hone⟩, hrel⟩ := h
  have hval : C.Valid = true := by
    have := hmax; simp only [checkMax, checkMaxAt, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  obtain ⟨hn2, hl⟩ := hval
  haveI : Nontrivial (FF C) := Risch.GC.KR.nontrivial_FF C hl (by omega)
  have hlI : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf]
  haveI : Nontrivial (FF C.atInf) := Risch.GC.KR.nontrivial_FF C.atInf hlI (by show 1 ≤ C.n; omega)
  have hfB := Risch.GC.KR.checkMaxAt_basis (show checkMaxAt C B mc = true by
    simp only [checkMax, Bool.and_eq_true] at hmax; exact hmax.1.1)
  have hfI := Risch.GC.KR.checkMaxAt_basis hloc
  refine ⟨hn2, hloc, fun j => ?_, fun j => ?_⟩
  · rw [Risch.GC.AC.delta_elem C B Bi j _ (hrel j j.2) (hfB.order.den_ne j j.2) (hfI.order.den_ne j j.2), ← mul_assoc, ← map_mul,
      ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, map_one, one_mul]
  · have hm := Risch.GC.KR.bv_mem C.atInf hloc j
    rw [Risch.GC.KR.bv_eq_elem hfI] at hm
    haveI : Module.Finite (Polynomial K) (Risch.GC.KR.ord hfI) := Module.Finite.of_basis (Risch.GC.KR.bO hfI)
    exact (Algebra.IsIntegral.isIntegral (R := Polynomial K)
      (⟨_, hm⟩ : Risch.GC.KR.ord hfI)).map (Risch.GC.KR.ord hfI).val

end Accept

section ValBound

open IsDedekindDomain

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]

local notation "tI" => algebraMap (RatFunc K) (FF C.atInf) (RatFunc.X : RatFunc K)

/-- At a prime of `O_∞` not containing `t`, `t` is a unit. -/
lemma val_t_one (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∉ Q.asIdeal) :
    Q.valuation (FF C.atInf) tI = 1 := by
  have h : tI = algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf)
      (algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf),
      RatFunc.algebraMap_X]
  rw [h, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact hQ

/-- At such a prime, `σ(a) = a(1/t)` has no pole. -/
lemma val_sig_le (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∉ Q.asIdeal) (a : Polynomial K) :
    Q.valuation (FF C.atInf) (algebraMap (RatFunc K) (FF C.atInf)
      (Risch.GC.K.sigK (algebraMap (Polynomial K) (RatFunc K) a))) ≤ 1 := by
  have h := congrArg (algebraMap (RatFunc K) (FF C.atInf)) (Risch.GC.K.sigG_rev a a.natDegree le_rfl)
  rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at h
  have h1 := HeightOneSpectrum.valuation_le_one (K := FF C.atInf) Q
    (⟨_, (integralClosure (Polynomial K) (FF C.atInf)).algebraMap_mem (∑ j ∈ Finset.range (a.natDegree + 1),
      Polynomial.C (a.coeff (a.natDegree - j)) * X ^ j)⟩ : Risch.GC.K.OC C.atInf)
  change Q.valuation (FF C.atInf) (algebraMap (Polynomial K) (FF C.atInf) (∑ j ∈ Finset.range (a.natDegree + 1),
      Polynomial.C (a.coeff (a.natDegree - j)) * X ^ j)) ≤ 1 at h1
  rw [h, map_mul, map_pow, val_t_one Q hQ, one_pow, one_mul] at h1
  exact h1


/-- **The bound from the valuations at infinity:** if `v_p(Σ a_j B_j) ≤ v_p(x^K)` at every infinite place, then
`deg a_j + δ_j ≤ K` for every `a_j ≠ 0`. -/
theorem bound_of_val {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (a : Fin C.n → Polynomial K) (Kb : ℕ)
    (hv : ∀ p : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr p) (∑ j : Fin C.n, a j • B.elemR C j) ≤
      Risch.GC.K.Place.val C (.inr p) (xF C ^ Kb)) :
    ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ Kb := by
  classical
  obtain ⟨-, -, hφB, hBint⟩ := accept_facts hA
  refine coord_bound hA a Kb ?_
  set w := ∑ j : Fin C.n, a j • B.elemR C j
  set z := algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ Kb) * Risch.GC.AC.phiInf C w
  have htI : tI ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  have hval : ∀ Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf), Q.valuation (FF C.atInf) z ≤ 1 := by
    intro Q
    by_cases hX : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∈ Q.asIdeal
    · have h := hv ⟨Q, hX⟩
      simp only [Risch.GC.K.Place.val, map_pow, Risch.GC.K.phiInf_xF] at h
      have hxt : xF C.atInf = tI := rfl
      rw [hxt, map_inv₀, inv_pow] at h
      have hQt : Q.valuation (FF C.atInf) tI ≠ 0 := (Valuation.ne_zero_iff _).2 htI
      simp only [z, map_mul, map_pow, phiInf_eq]
      calc Q.valuation (FF C.atInf) tI ^ Kb * Q.valuation (FF C.atInf) (Risch.GC.K.phiInf C w)
          ≤ Q.valuation (FF C.atInf) tI ^ Kb * (Q.valuation (FF C.atInf) tI ^ Kb)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hQt)
    · have hsum : Risch.GC.AC.phiInf C w = ∑ j : Fin C.n,
          algebraMap (RatFunc K) (FF C.atInf) (Risch.GC.K.sigK (algebraMap (Polynomial K) (RatFunc K) (a j))) *
            (algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j) := by
        simp only [w, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C),
          Risch.GC.AC.phiInf_of, hφB j]
      simp only [z, map_mul, map_pow, val_t_one Q hX, one_pow, one_mul, hsum]
      refine Valuation.map_sum_le _ fun j _ => ?_
      rw [map_mul, map_mul, map_zpow₀, map_zpow₀, val_t_one Q hX, one_zpow, one_mul]
      exact mul_le_one' (val_sig_le Q hX _)
        (HeightOneSpectrum.valuation_le_one (K := FF C.atInf) Q (⟨_, hBint j⟩ : Risch.GC.K.OC C.atInf))
  obtain ⟨o, ho⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Risch.GC.K.OC C.atInf) (FF C.atInf) z hval
  rw [← ho]
  exact o.2

end ValBound


variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- **The places at infinity as Laurent maps.** -/
theorem inf_place_series (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (p : Risch.GC.K.InfPlace C) :
    ∃ (μ : Poly K) (_ : Fact (Irreducible (tp μ))) (e : ℕ) (ψ : FF C →+* LaurentSeries (AdjoinRoot (tp μ))),
      1 ≤ e ∧ (∀ a : K, ψ (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K (AdjoinRoot (tp μ)) a)) ∧
        (ψ (xF C)).order = -(e : ℤ) ∧
      ∀ z : FF C, z ≠ 0 → Risch.GC.K.Place.val C (.inr p) z = WithZero.exp (-(ψ z).order) := by
  classical
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf C hl (Fact.out)⟩
  obtain ⟨B, mc, -, hB⟩ := Risch.GC.R2.round2_total hn hl
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C (Fact.out) hn hl)
  obtain ⟨Bi, mci, -, hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf (Fact.out) hn (Risch.GC.R2.atInf_low_length C))
  have hmax : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  set fw := Risch.GK.C2.fibreC2 (Risch.GK.C4.Fk K) Risch.GK.C4.FDk (Risch.GK.C4.Sk K) C.atInf Bi mci pXK
  have hfw : Risch.GC.K.checkFibreK (Risch.GK.C4.Sk K) C.atInf Bi fw = true := Risch.GK.C2.checkFibre_fibreC2 (Risch.GK.C4.Fk K) Risch.GK.C4.FDk (Risch.GK.C4.Sk K) hBi hmaxI hspanI pXK
    (by simp [pXK])
    (by rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have hπ : fw.π = pXK := Risch.GK.C2.fibreC2_π (Risch.GK.C4.Fk K) Risch.GK.C4.FDk (Risch.GK.C4.Sk K) C.atInf Bi mci pXK
  have hs : Risch.GC.K.SuppFacts (Risch.GK.C4.Sk K) C B mc Bi mci ⟨[], fw⟩ :=
    ⟨hmax, Risch.GC.K.span_eq_integralClosure C B mc hB, hmaxI, fun _ h => absurd h (List.not_mem_nil),
      hfw, hπ, fun i j hi => absurd hi (by simp)⟩
  obtain ⟨i, hi, hPl⟩ := Risch.GC.K.inf_listed_of C hs p
  set wi := fw.places.get ⟨i, hi⟩ with hwi
  obtain ⟨w, ε, hε, hv, huniq, hbr⟩ := Risch.GC.K.val_bridge_inf_of C Bi mci hmaxI fw hπ hfw ⟨i, hi⟩
  have hpw : p = w := (huniq p).1 hPl
  subst hpw
  have pc : Risch.GC.K.PlaceCheck (Risch.GK.C4.Sk K) C.atInf Bi fw.π wi :=
    Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.get_mem _ _))
  have hirr : Irreducible (tp wi.μ) := (Risch.GK.C4.Sk K).sound _ _ pc.μIrr
  haveI : Fact (Irreducible (tp wi.μ)) := ⟨hirr⟩
  rw [hπ] at pc
  set ψ : FF C →+* LaurentSeries (AdjoinRoot (tp wi.μ)) := ε.comp (Risch.GC.K.phiInf C : FF C →+* FF C.atInf)
  have ht := Risch.GC.K.orderTop_t hε pc
  have hεt : ε (xF C.atInf) ≠ 0 := (map_ne_zero ε).2 (Risch.GC.K.xF_ne_zero C.atInf)
  have hord_t : (ε (xF C.atInf)).order = wi.e := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hεt
    rw [ht] at this; exact_mod_cast this
  refine ⟨wi.μ, ⟨hirr⟩, wi.e, ψ, pc.e_pos, fun a => ?_, ?_, fun z hz => ?_⟩
  · simp only [ψ, RingHom.comp_apply, RingEquiv.coe_toRingHom]
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), Risch.GC.K.phiInf_algebraMap, Risch.GC.K.sigK_const,
      ← IsScalarTower.algebraMap_apply]
    simpa only [RingEquiv.refl_apply] using hε.2.2.2 a
  · have hψx : ψ (xF C) = (ε (xF C.atInf))⁻¹ := by
      simp only [ψ, RingHom.comp_apply, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_xF, map_inv₀]
    have hinv : (ε (xF C.atInf))⁻¹ ≠ 0 := inv_ne_zero hεt
    have hmul := HahnSeries.order_mul hεt hinv
    rw [mul_inv_cancel₀ hεt, HahnSeries.order_one, hord_t] at hmul
    rw [hψx]; omega
  · have hψz : ψ z ≠ 0 := (map_ne_zero ψ).2 hz
    refine Risch.GC.K.val_eq_of_bridge fun k => ?_
    rw [hbr z k]
    have h1 : (ε (Risch.GC.K.phiInf C z)).orderTop = ((ψ z).order : WithTop ℤ) :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hψz).symm
    rw [h1]

section ValR

variable [Fact (Irreducible C.atInf.toPolyK)]

local notation "tI" => algebraMap (RatFunc K) (FF C.atInf) (RatFunc.X : RatFunc K)

/-- At a prime of `O_∞` containing `t`, a polynomial in `t` with nonzero constant term is a unit. -/
lemma val_poly_unit (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∈ Q.asIdeal) {q : Polynomial K}
    (hq : q.coeff 0 ≠ 0) : Q.valuation (FF C.atInf) (algebraMap (Polynomial K) (FF C.atInf) q) = 1 := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (Risch.GC.K.OC C.atInf) (FF C.atInf),
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  obtain ⟨q', hq'⟩ : Polynomial.X ∣ q - Polynomial.C (q.coeff 0) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
  have h0 : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) (Polynomial.C (q.coeff 0)) ∈ Q.asIdeal := by
    have : Polynomial.C (q.coeff 0) = q - Polynomial.X * q' := by rw [← hq']; ring
    rw [this, map_sub, map_mul]
    exact Q.asIdeal.sub_mem hmem (Q.asIdeal.mul_mem_right _ hQ)
  have hu : IsUnit (algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) (Polynomial.C (q.coeff 0))) :=
    (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hq)).map _
  exact Q.isPrime.ne_top ((Ideal.eq_top_of_isUnit_mem _ h0 hu))

/-- `v(σ(a)) = v(t)^{−deg a}` at a prime containing `t` (`a ≠ 0`), and `≤` that always. -/
lemma val_sig_eq (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∈ Q.asIdeal) {a : Polynomial K}
    (ha : a ≠ 0) :
    Q.valuation (FF C.atInf) (algebraMap (RatFunc K) (FF C.atInf)
      (Risch.GC.K.sigK (algebraMap (Polynomial K) (RatFunc K) a))) =
      (Q.valuation (FF C.atInf) tI ^ a.natDegree)⁻¹ := by
  have h := congrArg (algebraMap (RatFunc K) (FF C.atInf)) (Risch.GC.K.sigG_rev a a.natDegree le_rfl)
  rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at h
  have hc : (∑ j ∈ Finset.range (a.natDegree + 1), Polynomial.C (a.coeff (a.natDegree - j)) * X ^ j).coeff 0 ≠ 0 := by
    rw [Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hb),
      mul_zero]) (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h)]
    rw [Polynomial.coeff_C_mul, pow_zero, Polynomial.coeff_one_zero, mul_one, Nat.sub_zero]
    exact Polynomial.leadingCoeff_ne_zero.2 ha
  have hv := congrArg (Q.valuation (FF C.atInf)) h
  rw [val_poly_unit Q hQ hc, map_mul, map_pow] at hv
  exact eq_inv_of_mul_eq_one_right hv.symm


/-- **`r`'s valuation at an infinite place:** for `r = (Σ A_j B_j)/V` on C1's acceptance basis,
`v_p(φ r) ≤ v_p(t)^{−K_r}` whenever `deg A_j + δ_j − deg V ≤ K_r` for every `A_j ≠ 0`. -/
lemma val_r_le {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∈ Q.asIdeal)
    (A : Fin C.n → Polynomial K) {V : Polynomial K} (hV : V ≠ 0) (Kr : ℤ)
    (hK : ∀ j : Fin C.n, A j ≠ 0 → ((A j).natDegree : ℤ) + δ.getD j 0 - V.natDegree ≤ Kr) :
    Q.valuation (FF C.atInf) (Risch.GC.K.phiInf C ((∑ j : Fin C.n, A j • B.elemR C j) *
      (algebraMap (Polynomial K) (FF C) V)⁻¹)) ≤ Q.valuation (FF C.atInf) tI ^ (-Kr) := by
  classical
  obtain ⟨-, -, hφB, hBint⟩ := accept_facts hA
  set vt := Q.valuation (FF C.atInf) tI
  have hvt0 : 0 < vt := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 RatFunc.X_ne_zero)
  have hvt1 : vt ≤ 1 := by
    have : tI = algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf)
        (algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X) := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf),
        RatFunc.algebraMap_X]
    rw [show vt = Q.valuation (FF C.atInf) tI from rfl, this]
    exact HeightOneSpectrum.valuation_le_one _ _
  have hφ : ∀ q : Polynomial K, Risch.GC.K.phiInf C (algebraMap (Polynomial K) (FF C) q) =
      algebraMap (RatFunc K) (FF C.atInf) (Risch.GC.K.sigK (algebraMap (Polynomial K) (RatFunc K) q)) := fun q => by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C), Risch.GC.K.phiInf_algebraMap]
  have hVv : Q.valuation (FF C.atInf) (Risch.GC.K.phiInf C (algebraMap (Polynomial K) (FF C) V)) =
      (vt ^ V.natDegree)⁻¹ := by rw [hφ]; exact val_sig_eq Q hQ hV
  rw [map_mul, map_inv₀, map_mul, map_inv₀, hVv, inv_inv, map_sum]
  rw [show Q.valuation (FF C.atInf) (∑ j : Fin C.n, Risch.GC.K.phiInf C (A j • B.elemR C j)) * vt ^ V.natDegree =
    Q.valuation (FF C.atInf) ((∑ j : Fin C.n, Risch.GC.K.phiInf C (A j • B.elemR C j)) * tI ^ V.natDegree) by
      rw [map_mul, map_pow]]
  rw [Finset.sum_mul]
  refine Valuation.map_sum_le _ fun j _ => ?_
  by_cases hj : A j = 0
  · rw [hj, zero_smul, map_zero, zero_mul, map_zero]; exact zero_le'
  have hφB' : Risch.GC.K.phiInf C (B.elemR C j) = algebraMap (RatFunc K) (FF C.atInf)
      ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j := by
    rw [← hφB j, phiInf_eq]; rfl
  rw [Algebra.smul_def, (Risch.GC.K.phiInf C).map_mul, hφ, hφB']
  rw [map_mul, map_mul, map_mul, map_pow, val_sig_eq Q hQ hj, map_zpow₀, map_zpow₀]
  have hBv := HeightOneSpectrum.valuation_le_one (K := FF C.atInf) Q (⟨_, hBint j⟩ : Risch.GC.K.OC C.atInf)
  change Q.valuation (FF C.atInf) (Bi.elemR C.atInf j) ≤ 1 at hBv
  calc (vt ^ (A j).natDegree)⁻¹ * (vt ^ (-(δ.getD j 0)) * Q.valuation (FF C.atInf) (Bi.elemR C.atInf j)) *
        vt ^ V.natDegree
      ≤ (vt ^ (A j).natDegree)⁻¹ * (vt ^ (-(δ.getD j 0)) * 1) * vt ^ V.natDegree := by gcongr
    _ = vt ^ (-(((A j).natDegree : ℤ) + δ.getD j 0 - V.natDegree)) := by
      rw [mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hvt0.ne', ← zpow_add₀ hvt0.ne']
      ring_nf
    _ ≤ vt ^ (-Kr) := zpow_le_zpow_right_of_le_one₀ hvt0 hvt1 (by linarith [hK j hj])

end ValR

section Deriv

open scoped Differential Risch

local instance instFactMonicC4bvK (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-- **Trager's Lemma [3] in valuation form, applied:** if `w′ = r` and `v_p(r) ≤ v_p(x)^{K_r}`, then
`v_p(w) ≤ v_p(x)^K` for `K ≥ K_r + 1` (`K ≥ 0`). -/
theorem val_w_le (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (p : Risch.GC.K.InfPlace C) {w r : FF C} (hw : w′ = r)
    (Kr : ℤ) (hr : Risch.GC.K.Place.val C (.inr p) r ≤ Risch.GC.K.Place.val C (.inr p) (xF C) ^ Kr) (Kb : ℕ)
    (hK : Kr + 1 ≤ Kb) :
    Risch.GC.K.Place.val C (.inr p) w ≤ Risch.GC.K.Place.val C (.inr p) (xF C) ^ Kb := by
  obtain ⟨μ, hμ, e, ψ, he, hψK, hx, hval⟩ := inf_place_series hn hl p
  haveI : CharZero (AdjoinRoot (tp μ)) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hvx : Risch.GC.K.Place.val C (.inr p) (xF C) = WithZero.exp (e : ℤ) := by
    rw [hval _ (Risch.GC.K.xF_ne_zero C), hx, neg_neg]
  by_cases hw0 : w = 0
  · rw [hw0, show Risch.GC.K.Place.val C (.inr p) 0 = 0 from map_zero (p.1.valuation (FF C.atInf)) ▸ by
      simp [Risch.GC.K.Place.val]]
    exact zero_le'
  have hKe : Risch.GC.K.Place.val C (.inr p) (xF C) ^ Kb = WithZero.exp ((e : ℤ) * Kb) := by
    rw [hvx, ← WithZero.exp_nsmul]; congr 1; simp [mul_comm]
  rw [hKe, hval w hw0, WithZero.exp_le_exp]
  by_cases hk : (ψ w).order = 0
  · rw [hk]; positivity
  have hd := order_deriv_inf ψ hψK he hx hw0 hk
  have hr0 : r ≠ 0 := by
    intro h0
    have hm := ld_map ψ hψK w
    rw [hw, h0, map_zero, zero_mul] at hm
    exact ld_ne_zero ((map_ne_zero ψ).2 hw0) hk hm
  rw [hvx, hval r hr0, ← WithZero.exp_zsmul, WithZero.exp_le_exp, ← hw, hd] at hr
  simp only [smul_eq_mul] at hr
  nlinarith

end Deriv


end Risch.GK.C4b

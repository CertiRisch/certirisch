import Risch.GCInt5b.LdZ

/-!
# GI5b-S2 (ADR 0043): the trace bridge

`trZ R a = Σ_{i<d} pᵢ·(z·a mod R)ᵢ` with `pᵢ` the power sums of `R` (`Risch.Run.powerSumsC`). Read
in a realization it is `Σ_{α} α·a(α)` over the roots of `R` with multiplicity (`powerSumsC_eq`,
then `powerSumsQ_spec`), and over the distinct roots when the Bézout pair makes `R` squarefree
(`GReal.vx_trZ`). With GI5b-S1 at each root, `ldTrace` evaluates to the root sum
(`GReal.ldTrace_eval`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

local notation "tp" => CPolynomial.toPoly

/-- The canonical form has exactly `deg R` coefficients (ADR 0043's sanity lemma). -/
theorem rzRed_length (R : PQ) (a : ZX) : (rzRed R a).length = R.natDegree := by
  unfold rzRed
  dsimp only
  split <;> simp_all

lemma zP_cons_zero {A : Type*} [CommRing A] (φ : PQ →+* A) (a : ZX) :
    zP φ (0 :: a) = X * zP φ a := by
  ext k
  rw [zP_coeff]
  cases k with
  | zero => simp [rzGet]
  | succ k => rw [coeff_X_mul, zP_coeff]; simp [rzGet]

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **The trace at the distinct roots** (the Bézout pair makes `R` squarefree). -/
theorem GReal.vx_trZ (R : GReal inp Ck L) {P s t : PQ} (hbz : s * P + t * CPolynomial.derivative P = 1)
    (hP : P.natDegree ≠ 0) (a : ZX) :
    R.vx (trZ P a) = ∑ α ∈ rootsZ Ck P, algebraMap Ck L α * R.vz a α := by
  classical
  set Rq := tp P with hRq
  have hnq : Rq.natDegree = P.natDegree := (CPolynomial.natDegree_toPoly _).symm
  have hRq0 : Rq ≠ 0 := fun h0 => hP (by rw [← hnq, h0, natDegree_zero])
  have hsep : Rq.Separable := by
    refine ⟨tp s, tp t, ?_⟩
    have := congrArg CPolynomial.toPoly hbz
    rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
      CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this
  have hnodup := nodup_roots (hsep.map (f := algebraMap ℚ Ck))
  set b := rzRed P (0 :: a) with hb
  -- at each root: `α·a(α) = Σ_{i<d} bᵢ αⁱ`
  have hpt : ∀ α ∈ (Rq.map (algebraMap ℚ Ck)).roots, algebraMap Ck L α * R.vz a α =
      ∑ i ∈ Finset.range P.natDegree, R.vx (rzGet b i) * algebraMap Ck L α ^ i := by
    intro α hα
    have hαZ : α ∈ rootsZ Ck P := by
      unfold rootsZ; rw [Multiset.mem_toFinset]; exact hα
    rw [← R.vz_range b α (le_of_eq (rzRed_length P _)), R.vz_eq, R.vz_eq, hb,
      eval_zP_rzRed _ _ hP _ (R.rMonic_root hαZ), zP_cons_zero, eval_mul, eval_X]
  -- the distinct roots are all the roots
  have hroots : ∑ α ∈ rootsZ Ck P, algebraMap Ck L α * R.vz a α =
      ((Rq.map (algebraMap ℚ Ck)).roots.map fun α => algebraMap Ck L α * R.vz a α).sum := by
    unfold rootsZ
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup]
  rw [hroots, Multiset.map_congr rfl hpt, Multiset.sum_map_sum]
  -- `trZ` is `Σ_{i<d} pᵢ·bᵢ`
  rw [trZ, ← hb, ← R.vxH_apply, map_list_sum, List.map_map, list_sum_range_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hps := Risch.Run.powerSumsQ_spec (C := Ck) Rq hRq0 i (by rw [hnq]; exact hi)
  rw [hnq] at hps
  have hpi : ((Rq.map (algebraMap ℚ Ck)).roots.map fun α => algebraMap Ck L α ^ i).sum =
      algebraMap ℚ L ((Risch.Run.powerSumsC P).getD i 0) := by
    rw [Risch.Run.powerSumsC_eq, ← hRq, hnq, IsScalarTower.algebraMap_apply ℚ Ck L,
      show algebraMap ℚ Ck ((Risch.Run.powerSumsQ Rq P.natDegree).getD i 0) =
        (((Risch.Run.powerSumsQ Rq P.natDegree).getD i 0 : ℚ) : Ck) from (eq_ratCast _ _),
      hps, Risch.Run.mpsum, map_multiset_sum, Multiset.map_map]
    simp
  simp only [Function.comp_apply, R.vxH_apply]
  rw [Multiset.sum_map_mul_left, hpi, R.vx_mul, R.vx_pC]
  ring

/-- **GI5b-S2. The trace bridge:** the run's `ℚ`-coordinates of `(1/e)·Tr(z·u′/u)` evaluate to the
root sum. -/
theorem GReal.ldTrace_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {rt : RootTerm} (hp : checkRoot inp.C c rt = true) :
    R.eVal c.B (ldTrace inp.C.n c rt) = R.rootPart c rt := by
  have hp' := hp
  unfold checkRoot at hp'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hdeg⟩, -⟩, hbz⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  have hP : rt.R.natDegree ≠ 0 := by omega
  set nd := ldZ inp.C.n c rt with hnd
  -- the root part, by GI5b-S1 at each root
  have hroot : R.rootPart c rt = (algebraMap ℚ L rt.e)⁻¹ * ∑ α ∈ rootsZ Ck rt.R,
      algebraMap Ck L α * (R.sZ c.B nd.1 α / R.vx nd.2) := by
    rw [GReal.rootPart]
    congr 1
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← (R.ldZ_eval c hc hd hp hα).2, GReal.eValZ_eq]
  rw [hroot, GReal.eVal, ldTrace]
  simp only [← hnd]
  rw [Finset.mul_sum, Finset.sum_div]
  have hcoord : ∀ k ∈ Finset.range inp.C.n,
      R.vx (lget ((List.range inp.C.n).map fun k => pC (1 / rt.e) * trZ rt.R (rzL nd.1 k)) k) =
        (algebraMap ℚ L rt.e)⁻¹ * ∑ α ∈ rootsZ Ck rt.R, algebraMap Ck L α * R.vz (rzL nd.1 k) α := by
    intro k hk
    have : lget ((List.range inp.C.n).map fun k => pC (1 / rt.e) * trZ rt.R (rzL nd.1 k)) k =
        pC (1 / rt.e) * trZ rt.R (rzL nd.1 k) := by
      simp [lget, List.getD_eq_getElem?_getD, Finset.mem_range.1 hk]
    rw [this, R.vx_mul, R.vx_pC, R.vx_trZ hbz hP, one_div, map_inv₀]
  rw [Finset.sum_congr rfl fun k hk => by rw [hcoord k hk]]
  simp only [GReal.sZ, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end Risch.GCInt

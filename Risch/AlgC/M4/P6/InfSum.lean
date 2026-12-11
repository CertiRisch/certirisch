import Risch.AlgC.M4.P6.SpecP
import Risch.AlgC.M3.RiemInf3

/-!
# ADR 0062 P6 (C, item (d)): the orders at infinity sum to `−deg Res_y(F, b)`

Over an algebraically closed `E`, for `F` of class P's shape, monic of degree `n` in `y` with `F_n(1, ·)` separable, and
`b` with `R = Res_y(F, Σ bₖyᵏ) ≠ 0`: `Σ_u ordInf_u(b) = −deg R` (`inf_sum`). Over `L = E⸨s⸩`, `F(1/s, ·)` has the `n`
distinct roots `y_u = s⁻¹·U_u(s)` (`specP_infDatumP`), so it splits; Mathlib's `resultant_eq_prod_eval` gives
`R(1/s) = ∏_u b(1/s, y_u)`, and `R(1/s)` has order `−deg R`. Milestone 4's Lemma 2 is not used (it assumes
characteristic 0 and reads `Risch.GC.K`'s places).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

variable {E : Type} [Field E]

/-- `x ↦ 1/s`. -/
noncomputable abbrev ψInf : E[X] →+* LaurentSeries E := eval₂RingHom HahnSeries.C sInv

lemma orderTop_prod_finset {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries E) :
    (∏ i ∈ s, f i).orderTop = ∑ i ∈ s, (f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.orderTop_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, HahnSeries.orderTop_mul, ih]

/-- `R(1/s)` has order `−deg R`. -/
lemma orderTop_ψInf (R : E[X]) (hR : R ≠ 0) : (ψInf R).orderTop = ((-(R.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hr := eval₂_reflect_mul_pow (HahnSeries.C : E →+* LaurentSeries E) (sInv : LaurentSeries E) R.natDegree R le_rfl
  rw [invOf_sInv] at hr
  have hψ : ψInf R = sInv ^ R.natDegree * HahnSeries.ofPowerSeries ℤ E
      ((reflect R.natDegree R).eval₂ PowerSeries.C PowerSeries.X) := by
    rw [ofPS_eval₂_X, mul_comm, hr]; rfl
  have h0 : ((reflect R.natDegree R).eval₂ PowerSeries.C PowerSeries.X).order = 0 := by
    refine PowerSeries.order_zero_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_))
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eval₂_C_X_eq_coe, Polynomial.coeff_coe, coeff_reflect,
      revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.2 hR
  rw [hψ, HahnSeries.orderTop_mul, sInv_pow, HahnSeries.orderTop_single one_ne_zero, orderTop_ofPS_ofENat', h0]
  simp [Risch.G5.ofENat]; rfl

lemma eval_map_ψInf_biv {n : ℕ} (b : Fin n → E[X]) (Y : LaurentSeries E) :
    ((bivOfVec b).map ψInf).eval Y = evalBr b (sInv, Y) := by
  simp only [bivOfVec, Polynomial.map_sum, Polynomial.map_monomial, eval_finset_sum, eval_monomial, evalBr,
    coe_eval₂RingHom]

lemma eval_map_ψInf_F (n : ℕ) (F : E[X][X]) (hF : F.natDegree < n + 1) (Y : LaurentSeries E) :
    (F.map ψInf).eval Y = evalBr (fun j : Fin (n + 1) => F.coeff j) (sInv, Y) := by
  rw [eval_map, eval₂_eq_sum_range' _ hF, evalBr, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- **The sum at infinity.** -/
theorem inf_sum [IsAlgClosed E] [DecidableEq E] (n : ℕ) (F : E[X][X])
    (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hmon : F.Monic) (hdeg : F.natDegree = n)
    (hsep : (topF n F).Separable) (b : Fin n → E[X]) (hR : resultant F (bivOfVec b) ≠ 0) :
    ∑ u ∈ (topF n F).roots.toFinset, ordInfDatum (infDatumP n F) b u =
      ((-((resultant F (bivOfVec b)).natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  classical
  have hmonn : F.coeff n = 1 := by rw [← hdeg]; exact hmon
  set y : E → LaurentSeries E := fun u => sInv * HahnSeries.ofPowerSeries ℤ E (brInf n F u) with hydef
  set S := (topF n F).roots.toFinset
  have hT0 : topF n F ≠ 0 := hsep.ne_zero
  have hSroot : ∀ u ∈ S, (topF n F).IsRoot u := fun u hu => (mem_roots hT0).1 (Multiset.mem_toFinset.1 hu)
  have hcardS : S.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      topF_natDegree n F hmonn]
  have hspec := specP_infDatumP n F hsh hmonn hsep
  -- the roots of `F(1/s, ·)`
  have hroot : ∀ u ∈ S, (F.map ψInf).IsRoot (y u) := fun u hu => by
    rw [IsRoot, eval_map_ψInf_F n F (by omega)]
    exact (hspec.2.2.2 u (hSroot u hu)).1
  have hinj : Set.InjOn y S := by
    intro u hu v hv huv
    have h1 : HahnSeries.ofPowerSeries ℤ E (brInf n F u) = HahnSeries.ofPowerSeries ℤ E (brInf n F v) :=
      mul_left_cancel₀ (by rw [sInv]; exact HahnSeries.single_ne_zero one_ne_zero) huv
    have h2 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h1)
    have hs : ∀ w ∈ S, (derivative (topF n F)).eval w ≠ 0 := fun w hw =>
      Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id E) hsep (hSroot w hw)
    rwa [(brInf_spec n F u (hSroot u hu) (hs u hu)).2, (brInf_spec n F v (hSroot v hv) (hs v hv)).2] at h2
  have hFm : (F.map ψInf).Monic := hmon.map _
  have hFdeg : (F.map ψInf).natDegree = n := by rw [hmon.natDegree_map, hdeg]
  have hroots : (F.map ψInf).roots = S.val.map y := by
    symm
    refine Multiset.eq_of_le_of_card_le ?_ ?_
    · rw [Multiset.le_iff_subset (Multiset.Nodup.map_on hinj S.nodup)]
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      exact (mem_roots hFm.ne_zero).2 (hroot u hu)
    · rw [Multiset.card_map, ← Finset.card_def, hcardS, ← hFdeg]; exact card_roots' _
  have hsplit : (F.map ψInf).Splits := by
    rw [splits_iff_card_roots, hroots, Multiset.card_map, ← Finset.card_def, hcardS, hFdeg]
  -- `R(1/s) = ∏ b(1/s, y_u)`
  have hres : ψInf (resultant F (bivOfVec b)) = ∏ u ∈ S, evalBr b (sInv, y u) := by
    rw [← resultant_map_map, ← hmon.natDegree_map ψInf,
      resultant_eq_prod_eval _ _ _ natDegree_map_le hsplit, hFm.leadingCoeff, one_pow, one_mul, hroots,
      Multiset.map_map, Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun u _ => ?_
    simp only [Function.comp_apply]
    exact eval_map_ψInf_biv b (y u)
  have h := congrArg HahnSeries.orderTop hres
  rw [orderTop_ψInf _ hR, orderTop_prod_finset] at h
  rw [h]
  rfl

end Risch.AlgC.M4.P6

import Risch.Roots.TotalR
import Risch.QLog.Residue
import Risch.S2b.ExpStageK

/-!
# E1b-K2 (i): no root sum on a `K₀`-log-form input under a complete finder

If `f` is in `K₀`-log form, the monic Rothstein–Trager resultant splits over `ι(K₀)`
(`Risch.QLog.stage_resultant_k0`, the residue criterion over `K₀`). Its squarefree part then splits
over `K₀`, a complete finder lists all its (nonzero) roots, and nothing is left for root sums
(`rest_natDegree_zero`): `logStageK` with `dynR F` emits no root sum (`logStageK_dynR_roots_nil`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.S2b.K1

open Polynomial Risch.Roots Risch.S2 Risch.Run Risch.QLog
open CompPoly (CPolynomial)
open scoped Differential

section Rest
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **Nothing is left after a complete finder's roots** when the polynomial splits over `K₀`. -/
theorem rest_natDegree_zero (F : RootFinder K₀) (hF : F.Complete) (Rm Rq : Poly K₀)
    (hRm : ∃ rs : List K₀, CPolynomial.toPoly Rm = (rs.map fun q => (X - C q : K₀[X])).prod)
    (hdvd : Rq ∣ Rm) (hm : Rq.leadingCoeff = 1) (hsq : Squarefree (CPolynomial.toPoly Rq))
    (h0 : Rq.eval 0 ≠ 0) :
    (CPolynomial.divR Rq (linK ((F.roots Rq).filter (· ≠ 0)))).natDegree = 0 := by
  set rts := (F.roots Rq).filter (· ≠ 0)
  have hnd : rts.Nodup := (F.nodup Rq).filter _
  have hmem : ∀ r ∈ rts, (CPolynomial.toPoly Rq).eval r = 0 := fun r hr =>
    F.sound Rq r (List.mem_filter.1 hr).1
  obtain ⟨-, -, -, heq⟩ := restK_spec Rq hm hsq rts hnd hmem
  set rest := CPolynomial.divR Rq (linK rts)
  by_contra hdeg
  have hRq0 : Rq ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  have hP : CPolynomial.toPoly Rq = CPolynomial.toPoly (linK rts) * CPolynomial.toPoly rest := by
    rw [← CPolynomial.toPoly_mul, heq]
  have hrest0 : CPolynomial.toPoly rest ≠ 0 := fun h => by
    apply hRq0; apply CPolynomial.toPoly_injective; rw [hP, h, mul_zero, CPolynomial.toPoly_zero]
  have hnu : ¬ IsUnit (CPolynomial.toPoly rest) := by
    intro hu
    apply hdeg
    rw [CPolynomial.natDegree_toPoly]
    exact natDegree_eq_zero_of_isUnit hu
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hrest0
  -- `p` divides a product of linear factors over `K₀`
  obtain ⟨rs, hrs⟩ := hRm
  have hpRm : p ∣ (rs.map fun q => (X - C q : K₀[X])).prod := by
    rw [← hrs]
    refine hpd.trans ?_
    obtain ⟨w, hw⟩ := hdvd
    refine ⟨CPolynomial.toPoly (linK rts) * CPolynomial.toPoly w, ?_⟩
    rw [hw, CPolynomial.toPoly_mul, hP]; ring
  obtain ⟨l, hl, hpl⟩ := (Prime.dvd_prod_iff hp.prime).mp hpRm
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hl
  -- so `q` is a root of `p`, hence of `rest` and of `Rq`
  have hpq : p.eval q = 0 := by
    obtain ⟨u, hu⟩ := hpl
    have hdp : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact X_sub_C_ne_zero q hu
    have hdu : u.natDegree = 0 := by
      have := congrArg natDegree hu
      rw [natDegree_X_sub_C, natDegree_mul hp.ne_zero hu0] at this
      omega
    have := congrArg (eval q) hu
    rw [eval_sub, eval_X, eval_C, sub_self, eval_mul, eq_comm, mul_eq_zero] at this
    rcases this with h | h
    · exact h
    · exfalso
      rw [eq_C_of_natDegree_eq_zero hdu, eval_C] at h
      apply hu0
      rw [eq_C_of_natDegree_eq_zero hdu, h, map_zero]
  have hrq : (CPolynomial.toPoly rest).eval q = 0 := by
    obtain ⟨w, hw⟩ := hpd; rw [hw, eval_mul, hpq, zero_mul]
  have hRq : (CPolynomial.toPoly Rq).eval q = 0 := by rw [hP, eval_mul, hrq, mul_zero]
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply h0
    rw [CPolynomial.eval_toPoly]; exact hRq
  have hq : q ∈ rts := List.mem_filter.2 ⟨hF Rq q hRq0 hRq, decide_eq_true hq0⟩
  -- `(X − q)²` divides `Rq`
  have hl1 : (X - C q : K₀[X]) ∣ CPolynomial.toPoly (linK rts) := by
    rw [toPoly_linK]
    exact List.dvd_prod (List.mem_map.2 ⟨q, hq, rfl⟩)
  have hl2 : (X - C q : K₀[X]) ∣ CPolynomial.toPoly rest := dvd_iff_isRoot.2 hrq
  have := hsq (X - C q) (by rw [hP]; exact mul_dvd_mul hl1 hl2)
  exact not_isUnit_X_sub_C q this

end Rest

section Stage
attribute [local instance] dumToRat genFastRes
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToConst K₀ K]

/-- The read resultant's squarefree part leaves nothing after a complete finder, on a
`K₀`-log-form `f` (`Dt = η₀`). -/
theorem logPart_rest_nil {ι : K₀ →+* K} (hl : ToConstLawful K₀ K ι) (F : RootFinder K₀)
    (hF : F.Complete) (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      IsK₀LogForm (Frac.C.comp ι) f)
    (Rm : Poly K₀) (hRm : (FactorProducer.dynR K₀ K F).read (logInputs η₀ f).2.2.2 = some Rm) :
    let fp := FactorProducer.dynR K₀ K F
    (CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))).natDegree = 0 := by
  intro fp
  have h := dynLikeR_dynR hl F
  obtain ⟨hR0, -, hmap, hm, hsq, h0, -, -⟩ := logPart_dataR h η₀ f Rm hRm
  obtain ⟨rs, hrs⟩ := stage_resultant_k0 ι (CPolynomial.C η₀) f hf
  have hsplit : ∃ rs : List K₀, CPolynomial.toPoly Rm = (rs.map fun q => (X - C q : K₀[X])).prod := by
    refine ⟨rs, Polynomial.map_injective ι ι.injective ?_⟩
    rw [hmap, CompPoly.CPolynomial.leadingCoeff_toPoly]
    refine (show C (CPolynomial.toPoly (logInputs η₀ f).2.2.2).leadingCoeff⁻¹ *
        CPolynomial.toPoly (logInputs η₀ f).2.2.2 = _ from hrs).trans ?_
    rw [Polynomial.map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp
  have hdvd : fp.sqfree Rm ∣ Rm := by
    rw [h.sqfree]; exact (sqfreeK_spec Rm hR0).2.2.2.1
  exact rest_natDegree_zero F hF Rm (fp.sqfree Rm) hsplit hdvd hm hsq h0

/-- **E1b-K2 (i), the log stage.** `logStageK` with `dynR F` (complete `F`) emits no root sum on
a `K₀`-log-form `f`. -/
theorem logStageK_dynR_roots_nil {ι : K₀ →+* K} (hl : ToConstLawful K₀ K ι) (F : RootFinder K₀)
    (hF : F.Complete) (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      IsK₀LogForm (Frac.C.comp ι) f)
    {v₀ : Frac K} {logs : List (K₀ × Frac K)} {roots : List (RootSumC K₀ (Frac K))}
    (h : logStageK ι (FactorProducer.dynR K₀ K F) η₀ f = .ok v₀ logs roots) : roots = [] := by
  have hrest := logPart_rest_nil hl F hF η₀ f hf
  unfold logStageK at h
  simp only at h
  rw [logInputsK_hermite] at h
  split_ifs at h
  split at h
  · rename_i r hFr
    obtain ⟨logs', roots', p, hL, -, rfl⟩ := logStageFastK_some η₀ f _ _ r hFr
    cases h
    unfold logPartFK at hL
    obtain ⟨Rm, hRm, hb⟩ := Option.bind_eq_some_iff.mp hL
    unfold logPartBodyFK at hb
    simp only at hb
    rw [ite_eq_left_iff.mpr (fun h => absurd (hrest Rm hRm) h)] at hb
    cases hb; rfl
  · unfold logStageTailK at h
    split at h
    · cases h
    · rename_i logs' roots' hL
      split at h
      · cases h
      · cases h
        unfold logPartBK at hL
        obtain ⟨Rm, hRm, hb⟩ := Option.bind_eq_some_iff.mp hL
        unfold logPartBodyBK at hb
        simp only at hb
        rw [ite_eq_left_iff.mpr (fun h => absurd (hrest Rm hRm) h)] at hb
        cases hb; rfl

end Stage

section ExpStage
attribute [local instance] dumToRat genFastRes
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToConst K₀ K]

local notation "τ" => CPolynomial.toPoly

/-- The stage's resultant for any monomial `tp`: `monoRTResultant` of coprime inputs, so nonzero
and nonzero at `0`. -/
theorem stageR_ne (tp : Poly K) (f : Frac K) :
    let qad := residueInputsX (RatFn.hermiteReduceM tp f.1).2.1
    let R := rtResultantM qad.2.1 (Poly.polyDM tp qad.2.2) qad.2.2
    R ≠ 0 ∧ R.eval 0 ≠ 0 := by
  intro qad R
  have hD : ∀ x : K, (RingHom.id K) x′ = ((RingHom.id K) x)′ := fun _ => rfl
  obtain ⟨-, hn, hcop, -⟩ := residueInputsX_spec (RingHom.id K) hD tp f.1
  simp only [pm, Polynomial.map_id] at hn hcop
  have hB := Poly.toPoly_polyDM tp qad.2.2
  have hR : τ R = monoRTResultant (τ tp) (τ qad.2.1) (τ qad.2.2) :=
    toPoly_rtResultantM' (τ tp) _ _ _ hB
  refine ⟨fun h => monoRTResultant_ne_zero _ hcop (by rw [← hR, h, CPolynomial.toPoly_zero]),
    fun h => ?_⟩
  rw [CPolynomial.eval_toPoly, hR] at h
  exact eval_zero_monoRTResultant_ne_zero _ hcop hn.ne_zero h

/-- The read resultant's data (as `logPart_dataR`, for any monomial). -/
theorem read_data {ι : K₀ →+* K} {fp : FactorProducer K₀ K} (h : DynLikeR ι fp) (R : Poly K)
    (hR0 : R ≠ 0) (hR00 : R.eval 0 ≠ 0) (Rm : Poly K₀) (hRm : fp.read R = some Rm) :
    Rm ≠ 0 ∧ (τ Rm).map ι = C R.leadingCoeff⁻¹ * τ R ∧ (fp.sqfree Rm).leadingCoeff = 1 ∧
      Squarefree (τ (fp.sqfree Rm)) ∧ (fp.sqfree Rm).eval 0 ≠ 0 ∧ fp.sqfree Rm ∣ Rm := by
  have hspec := h.sound R Rm hRm
  have hRP : (τ Rm).map ι = C R.leadingCoeff⁻¹ * τ R := by
    rw [← CPolynomial.toPoly_mapRingHom, hspec, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
  have hRP0 : τ R ≠ 0 := (CPolynomial.toPoly_eq_zero_iff R).not.mpr hR0
  have hlc : R.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.mpr hRP0
  have hRmlc : Rm.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hRP
    rw [leadingCoeff_map_of_injective ι.injective, leadingCoeff_mul, leadingCoeff_C,
      ← CPolynomial.leadingCoeff_toPoly R, inv_mul_cancel₀ hlc,
      ← CPolynomial.leadingCoeff_toPoly Rm] at this
    exact ι.injective (this.trans (map_one _).symm)
  have hRm0 : Rm.eval 0 ≠ 0 := by
    intro h0
    apply hR00
    have hc := congrArg (fun p => p.coeff 0) hRP
    simp only [coeff_map, coeff_C_mul] at hc
    rw [CPolynomial.eval_toPoly, ← coeff_zero_eq_eval_zero] at h0 ⊢
    rw [h0, map_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (inv_ne_zero hlc)
  have hRm0' : Rm ≠ 0 := fun h0 => by
    rw [h0, CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero, leadingCoeff_zero] at hRmlc
    exact zero_ne_one hRmlc
  obtain ⟨hsq, hsqm, hsq0, hdv, -⟩ := sqfreeK_spec Rm hRm0'
  rw [← h.sqfree Rm] at hsq hsqm hsq0 hdv
  exact ⟨hRm0', hRP, hsqm hRmlc, hsq, hsq0 hRm0, hdv⟩

/-- **E1b-K2 (i), the exp stage.** `expLogStageK` with `dynR F` (complete `F`) emits no root sum
on a `K₀`-log-form `f` (`Dt = η₀·t`). -/
theorem expLogStageK_dynR_roots_nil {ι : K₀ →+* K} (hl : ToConstLawful K₀ K ι) (F : RootFinder K₀)
    (hF : F.Complete) (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) :=
        ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩
      IsK₀LogForm (Frac.C.comp ι) f)
    {v₀ : Frac K} {logs : List (K₀ × Frac K)} {roots : List (RootSumC K₀ (Frac K))}
    (h : expLogStageK ι (FactorProducer.dynR K₀ K F) η₀ f = .ok v₀ logs roots) : roots = [] := by
  set tp : Poly K := CPolynomial.C η₀ * CPolynomial.X
  set fp := FactorProducer.dynR K₀ K F
  have hdl := dynLikeR_dynR hl F
  set qad := residueInputsX (RatFn.hermiteReduceM tp f.1).2.1
  set R := rtResultantM qad.2.1 (Poly.polyDM tp qad.2.2) qad.2.2
  obtain ⟨hR0, hR00⟩ := stageR_ne tp f
  obtain ⟨rs, hrs⟩ := stage_resultant_k0 ι tp f hf
  have hrest : ∀ Rm, fp.read R = some Rm →
      (CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))).natDegree = 0 := by
    intro Rm hRm
    obtain ⟨hRm0, hmap, hm, hsq, h0, hdvd⟩ := read_data hdl R hR0 hR00 Rm hRm
    have hsplit : ∃ rs : List K₀, τ Rm = (rs.map fun q => (X - C q : K₀[X])).prod := by
      refine ⟨rs, Polynomial.map_injective ι ι.injective ?_⟩
      rw [hmap, CPolynomial.leadingCoeff_toPoly]
      have hrs' := hrs
      simp only [rtResultantF_eq] at hrs'
      refine hrs'.trans ?_
      rw [Polynomial.map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      simp
    exact rest_natDegree_zero F hF Rm (fp.sqfree Rm) hsplit hdvd hm hsq h0
  have hbody : ∀ {o : Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K)))},
      expLogTailK ι η₀ f (Frac.mk (RatFn.hermiteReduceM tp f.1).1) o = some (.ok v₀ logs roots) →
      (∀ l r, o = some (l, r) → r = []) → roots = [] := by
    intro o ho hr
    unfold expLogTailK at ho
    split at ho
    · cases ho
    · rename_i l r hlr
      split at ho
      · cases ho
      · cases ho; exact hr _ _ rfl
  unfold expLogStageK at h
  simp only at h
  split_ifs at h
  split at h
  · rename_i r hT
    rw [h] at hT
    refine hbody hT fun l r hlr => ?_
    unfold logPartFTK at hlr
    obtain ⟨Rm, hRm, hb⟩ := Option.bind_eq_some_iff.mp hlr
    unfold logPartBodyFTK at hb
    simp only at hb
    rw [if_pos (hrest Rm hRm)] at hb
    cases hb; rfl
  · split at h
    · rename_i r hT
      rw [h] at hT
      refine hbody hT fun l r hlr => ?_
      unfold logPartBTK at hlr
      obtain ⟨Rm, hRm, hb⟩ := Option.bind_eq_some_iff.mp hlr
      unfold logPartBodyBTK at hb
      simp only at hb
      rw [if_pos (hrest Rm hRm)] at hb
      cases hb; rfl
    · cases h

end ExpStage

end Risch.S2b.K1

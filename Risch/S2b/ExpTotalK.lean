import Risch.S2b.ExpStageK
import Risch.Roots.TotalR
import Risch.S2b.Sound

/-!
# ADR 0051 E1b-T1: the exp stage over `K₀` is total for any `DynLikeR` producer

`expLogStageK_ok_genR`: `expLogStageK` answers `no`, or an `ok` that passes the run's check
`checkOkEK` with nonzero logs, for any producer with explicit roots (`DynLikeR`, ADR 0059 R-D18)
and any `f`, given a differential model `φ : K → k` in which Hermite's reduced parts for
`Dt = η₀·t` have power-of-`t` denominators (`hX`). It is ADR 0059's `logStageK_ok_genR` with the
derivation `tp = C η₀ · X` (the `K₀` log-stage chain, generalized over `tp` in place:
`logPartBTK_isSomeR`, `logPartBTK_roots_okR`, `remTK_sub_mem_range_genR`) and the Laurent ending of
today's `expLogStage_ne_err_any` (`Exp/Spec/ExpStepSpec`).

`expLogStageK_ok_towerR` instantiates it on a regular exp step of a `K₀` tower (the model
`MO C n`, `C = AlgebraicClosure K₀`; `hX` from Thm 5.1.2, `sd_denom_eq_X_pow`, and
`not_isLogDerivRadical_embK`), for any `DynLikeR` producer reading with `dyn`'s reader:
`expLogStageK_dynR_ok` (`dynR`, any root finder) and `expLogStageK_dyn_ok` (`dyn`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Roots Risch.Run Risch.Exp Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

section Laurent

variable {K : Type} [Field K] [DecidableEq K] {k : Type*} [Field k]

/-- A fraction whose image times a power of `t` is a polynomial in the model is a Laurent
polynomial (`laurentEntryX`), as in `expLogStage_ne_err_any`. -/
theorem laurentEntryX_isSome_of_mul (φ : K →+* k) (g : Frac K) (j : ℕ)
    (hj : psiF φ g * algebraMap k[X] (RatFunc k) (X ^ j) ∈ (algebraMap k[X] (RatFunc k)).range) :
    (laurentEntryX g).isSome := by
  let _ : Differential K := ⟨0⟩
  obtain ⟨p, hp⟩ := hj
  have hXj : algebraMap k[X] (RatFunc k) (X ^ j) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (Polynomial.X_ne_zero (R := k)))
  have hdiv : psiF φ g = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) (X ^ j) := by
    rw [hp, mul_div_cancel_right₀ _ hXj]
  have hdvd : pm φ g.1.den ∣ X ^ j := by
    rw [← rm_denom_of_reduced, ← psiF_apply, hdiv]
    exact RatFunc.denom_div_dvd _ _
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X j).mp hdvd
  have hmon' : (pm φ g.1.den).Monic := by
    rw [Polynomial.Monic, leadingCoeff_pm]
    have := g.2.1
    simp only [CompPoly.CPolynomial.monic, beq_iff_eq] at this
    rw [this, map_one]
  have heq := Polynomial.eq_of_monic_of_associated hmon' (monic_X_pow i) hi
  have hden : g.1.den = CompPoly.CPolynomial.X ^ i := by
    apply pm_injective φ
    rw [heq, pm_pow, pm_X]
  exact laurentEntryX_isSome_of_den g i hden

end Laurent

section Gen

attribute [local instance] dumToRat genFastRes

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
variable {ι : K₀ →+* K} {fp : FactorProducer K₀ K}

/-- The exp stage's body with its inputs `xI (C η₀ · X) f` (its resultant is `rtResultantF_eq`). -/
theorem expLogStageK_xI (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K) :
    expLogStageK ι fp η₀ f =
      if 0 < (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.1.natDegree ∧
          monicConstB (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.2 = false
        then .no else
      match expLogTailK ι η₀ f
          (Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f.1).1)
          (logPartFTK ι fp (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)
            (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).1
            (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.1
            (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.1
            (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.2) with
      | some r => r
      | none =>
        match expLogTailK ι η₀ f
            (Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f.1).1)
            (logPartBTK ι fp (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)
              (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).1
              (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.1
              (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.1
              (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.2) with
        | some r => r
        | none => .err := by
  unfold expLogStageK xI
  simp only [rtResultantF_eq]
  rfl

/-- An `ok` of `expLogTailK` passed the run's check. -/
theorem expLogTailK_some (η₀ : K) (f v₀ : Frac K)
    (lr : Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K)))) (r : ExpResC K₀ K)
    (h : expLogTailK ι η₀ f v₀ lr = some r) :
    ∃ logs roots sa, r = .ok v₀ logs roots ∧ lr = some (logs, roots) ∧
      checkOkEK ι η₀ f v₀ logs roots = some sa := by
  unfold expLogTailK at h
  split at h
  · cases h
  · rename_i logs roots
    split at h
    · cases h
    · rename_i sa hsa
      cases h
      exact ⟨logs, roots, sa, rfl, rfl, hsa⟩

/-- **E1b-T1. The exp stage over `K₀` is total** for a producer with explicit roots
(`DynLikeR`), in a differential model `φ` with algebraically closed constants, `φ ∘ ι` constant,
and power-of-`t` denominators for Hermite's reduced parts (`hX`): `expLogStageK` answers `no`, or
an `ok` passing the run's check `checkOkEK`, whose logs have nonzero coefficients and arguments
(`logStageK_ok_genR` for `Dt = η₀·t`). -/
theorem expLogStageK_ok_genR (h : DynLikeR ι fp)
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom ι R → ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom ι Gq)
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (fp.read R).isSome)
    {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]
    (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k)
    (hιc : ∀ c, (φ (ι c))′ = 0) (η₀ : K)
    (hX : ∀ x : RatFunc k, IsReducedElt (Polynomial.C (φ η₀) * Polynomial.X) x →
      ∃ j : ℕ, x * algebraMap k[X] (RatFunc k) (Polynomial.X ^ j) ∈
        (algebraMap k[X] (RatFunc k)).range)
    (f : Frac K) :
    expLogStageK ι fp η₀ f = .no ∨
      ∃ v₀ logs roots sa, expLogStageK ι fp η₀ f = .ok v₀ logs roots ∧
        checkOkEK ι η₀ f v₀ logs roots = some sa ∧ ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  rw [expLogStageK_xI]
  set tp : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X with htp
  split_ifs with hres
  · exact Or.inl rfl
  right
  have hmon : 0 < (xI tp f).2.2.1.natDegree → monicConstB (xI tp f).2.2.2 = true := fun hd => by
    by_contra hm
    exact hres ⟨hd, by simpa using hm⟩
  split
  · rename_i r hF
    obtain ⟨logs, roots, sa, rfl, hL, hsa⟩ := expLogTailK_some η₀ f _ _ r hF
    exact ⟨_, logs, roots, sa, rfl, hsa, logPartFTK_logs_neR h tp f logs roots hL⟩
  · obtain ⟨⟨logs, roots⟩, hp⟩ := Option.isSome_iff_exists.mp
      (logPartBTK_isSomeR h hrat hreadM tp f (fun _ => polyDM_CX_natDegree_le η₀ _) hmon)
    obtain ⟨hlogs, hok⟩ := logPartBTK_roots_okR h tp f logs roots hp
    have hs := remTK_sub_mem_range_genR h φ hD hC hιc tp f logs roots hmon hp
    obtain ⟨-, -, hred⟩ := hermiteReduceM_map φ hD tp f.1
    have hpm : pm φ tp = Polynomial.C (φ η₀) * Polynomial.X := by
      rw [htp, pm_mul, pm_C, pm_X]
    rw [hpm] at hred
    obtain ⟨j, hj⟩ := hX _ hred
    have hL : (laurentEntryX (remEK ι η₀ f
        (Frac.mk (RatFn.hermiteReduceM tp f.1).1) logs roots)).isSome := by
      apply laurentEntryX_isSome_of_mul φ _ j
      have := add_mem (mul_mem hs ⟨Polynomial.X ^ j, rfl⟩) hj
      rw [← add_mul, sub_add_cancel] at this
      exact this
    obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp hL
    have hchk : checkOkEK ι η₀ f (Frac.mk (RatFn.hermiteReduceM tp f.1).1) logs roots = some sa := by
      unfold checkOkEK
      rw [ite_eq_left (by simpa [List.all_eq_true] using hok)]
      exact hsa
    rw [hp]
    simp only [expLogTailK, hchk]
    exact ⟨_, logs, roots, sa, rfl, hchk, hlogs⟩

end Gen

/-! ## On a regular exp step of a `K₀` tower -/

section Tower

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **E1b-T1 (`TotalE.stageE_ok`'s content). On a regular exp step `T.snoc (.exp b)`, the exp
stage is total for any `DynLikeR` producer with `dyn`'s reader** (so for `dynR` with any root
finder, and for `dyn`), and any `f`: it answers `no`, or an `ok` passing the run's check whose logs
are nonzero. The model is `MO C n`, `C = AlgebraicClosure K₀` (`ModelK`). -/
theorem expLogStageK_ok_towerR (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n)) {n : ℕ}
    (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1))
    (hreg : IsRegularTowerK (T.snoc (.exp b))) (fp : FactorProducer K₀ (LvlK K₀ n))
    (h : DynLikeR (LvlK.cst n) fp) (hrd : fp.read = (FactorProducer.dyn K₀ (LvlK K₀ n)).read) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    expLogStageK (LvlK.cst n) fp (T.D b) f = .no ∨
      ∃ v₀ logs roots sa, expLogStageK (LvlK.cst n) fp (T.D b) f = .ok v₀ logs roots ∧
        checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots = some sa ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  have hregT := hreg.of_snoc
  let C := AlgebraicClosure K₀
  let κ : K₀ →+* C := algebraMap K₀ C
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hreadM : ∀ R : Poly (LvlK K₀ n), R ≠ 0 → monicConstB R = true → (fp.read R).isSome :=
    fun R _ hm => by
      rw [hrd]
      unfold monicConstB at hm
      rw [List.all_eq_true] at hm
      exact readMonicK_isSome_of (hlaw n) R fun i hi =>
        hregT _ (of_decide_eq_true (hm i (List.mem_range.mpr hi)))
  have hιc : ∀ c, (embK C κ n (LvlK.cst n c))′ = 0 := fun c => by
    rw [embK_cst]
    exact MDK_algC C κ T (κ c)
  have hη := not_isLogDerivRadical_embK C κ T b hreg
  have hX : ∀ x : RatFunc (MO C n),
      IsReducedElt (Polynomial.C (embK C κ n (T.D b)) * Polynomial.X) x →
        ∃ j : ℕ, x * algebraMap (MO C n)[X] (RatFunc (MO C n)) (Polynomial.X ^ j) ∈
          (algebraMap (MO C n)[X] (RatFunc (MO C n))).range := by
    intro x hx
    have hd := sd_denom_eq_X_pow hη hx
    refine ⟨x.denom.natDegree, x.num, ?_⟩
    rw [← hd]
    have h0 := RatFunc.num_div_denom x
    rw [eq_comm, eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))] at h0
    exact h0.symm
  exact expLogStageK_ok_genR h (monic_dvd_cst n) hreadM (embK C κ n) (fun a => embK_D C κ T a)
    (constantsAlgClosed_MOK C κ hregT) hιc (T.D b) hX f

/-- **E1b-T1, `dynR`:** the exp stage with a root finder's producer is total on a regular exp
step (`TotalE.stageE_ok` for `RunParamsE.dynOrc`'s stage). -/
theorem expLogStageK_dynR_ok (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n))
    (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1))
    (hreg : IsRegularTowerK (T.snoc (.exp b))) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    expLogStageK (LvlK.cst n) (FactorProducer.dynR K₀ (LvlK K₀ n) F) (T.D b) f = .no ∨
      ∃ v₀ logs roots sa,
        expLogStageK (LvlK.cst n) (FactorProducer.dynR K₀ (LvlK K₀ n) F) (T.D b) f =
          .ok v₀ logs roots ∧
        checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots = some sa ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 :=
  expLogStageK_ok_towerR hlaw T b f hreg _ (dynLikeR_dynR (hlaw n) F) rfl

/-- **E1b-T1, `dyn`:** the exp stage with `dyn` is total on a regular exp step (`TotalE.stageE_ok`
for `RunParamsE.dyn`'s stage). -/
theorem expLogStageK_dyn_ok (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n)) {n : ℕ}
    (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1))
    (hreg : IsRegularTowerK (T.snoc (.exp b))) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    expLogStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D b) f = .no ∨
      ∃ v₀ logs roots sa,
        expLogStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D b) f = .ok v₀ logs roots ∧
        checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots = some sa ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 :=
  expLogStageK_ok_towerR hlaw T b f hreg _ (Risch.Roots.DynLike.toR (dynLike_dyn (hlaw n))) rfl

/-! ## The log-stage siblings on every regular tower

ADR 0039's `logStageK_dyn_ok` carries an unused `IsLogTower` hypothesis (pinned); its proof, through
ADR 0059's `logStageK_ok_genR`, holds on every regular tower. -/

/-- **E1b-T1 (`TotalE.stage_ok`'s content). On a regular log step `T.snoc (.log u hu)` of any
regular tower, the log stage is total for any `DynLikeR` producer with `dyn`'s reader**: `no`, or
an `ok` passing the run's check whose logs are nonzero (`logStageK_dyn_ok` without `IsLogTower`). -/
theorem logStageK_ok_towerR (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n)) {n : ℕ}
    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))
    (hreg : IsRegularTowerK (T.snoc (.log u hu))) (fp : FactorProducer K₀ (LvlK K₀ n))
    (h : DynLikeR (LvlK.cst n) fp) (hrd : fp.read = (FactorProducer.dyn K₀ (LvlK K₀ n)).read) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    logStageK (LvlK.cst n) fp (T.D u / u) f = .no ∨
      ∃ v₀ logs roots p, logStageK (LvlK.cst n) fp (T.D u / u) f = .ok v₀ logs roots ∧
        checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  have hregT := hreg.of_snoc
  let C := AlgebraicClosure K₀
  let κ : K₀ →+* C := algebraMap K₀ C
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hreadM : ∀ R : Poly (LvlK K₀ n), R ≠ 0 → monicConstB R = true → (fp.read R).isSome :=
    fun R _ hm => by
      rw [hrd]
      unfold monicConstB at hm
      rw [List.all_eq_true] at hm
      exact readMonicK_isSome_of (hlaw n) R fun i hi =>
        hregT _ (of_decide_eq_true (hm i (List.mem_range.mpr hi)))
  have hιc : ∀ c, (embK C κ n (LvlK.cst n c))′ = 0 := fun c => by
    rw [embK_cst]
    exact MDK_algC C κ T (κ c)
  exact logStageK_ok_genR h (monic_dvd_cst n) hreadM (embK C κ n) (fun a => embK_D C κ T a)
    (constantsAlgClosed_MOK C κ hregT) hιc (T.D u / u) (MOK_log_noNewConstants C κ hreg) f

/-- **E1b-T1, `dyn` on every regular tower** (`logStageK_dyn_ok` without its unused
`IsLogTower`; `TotalE.stage_ok` for `RunParamsE.dyn`'s stage, ADR 0044's `PD`). -/
theorem logStageK_dyn_ok_reg (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n)) {n : ℕ}
    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))
    (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    logStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D u / u) f = .no ∨
      ∃ v₀ logs roots p, logStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D u / u) f =
        .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 :=
  logStageK_ok_towerR hlaw T u hu f hreg _ (Risch.Roots.DynLike.toR (dynLike_dyn (hlaw n))) rfl

/-- **E1b-T1, `dynR` on every regular tower** (`TotalE.stage_ok` for `RunParamsE.dynOrc`'s
stage). -/
theorem logStageK_dynR_ok (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n))
    (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0)
    (f : LvlK K₀ (n + 1)) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    logStageK (LvlK.cst n) (FactorProducer.dynR K₀ (LvlK K₀ n) F) (T.D u / u) f = .no ∨
      ∃ v₀ logs roots p,
        logStageK (LvlK.cst n) (FactorProducer.dynR K₀ (LvlK K₀ n) F) (T.D u / u) f =
          .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 :=
  logStageK_ok_towerR hlaw T u hu f hreg _ (dynLikeR_dynR (hlaw n) F) rfl

/-- **E1b-T1, `dynR`'s base stage** (`TotalE.stage0_ok` for `RunParamsE.dynOrc`'s `stage0`;
`logStageK0_dyn_ok` with a root finder): never `no` or `err`, an `ok` passing the run's check,
nonzero logs. -/
theorem logStageK0_dynR_ok (F : RootFinder K₀) (f : Frac K₀) :
    letI : Differential K₀ := ⟨0⟩
    ∃ v₀ logs roots p,
      logStageK (RingHom.id K₀) (@FactorProducer.dynR K₀ _ _ K₀ _ _ (selfConst K₀) F) 1 f =
        .ok v₀ logs roots ∧
      checkOkK (RingHom.id K₀) 1 f v₀ logs roots = some p ∧ ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  classical
  let _ : Differential K₀ := ⟨0⟩
  have hmcAll : ∀ R : Poly K₀, monicConstB R = true := fun R =>
    (monicConstB_iff R).mpr fun i => Derivation.zero_apply _
  have hid : ∀ G : Poly K₀, CompPoly.CPolynomial.mapRingHom (RingHom.id K₀) G = G := fun G =>
    CompPoly.CPolynomial.toPoly_injective (by
      rw [CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.map_id])
  have hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K₀, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom (RingHom.id K₀) R →
        ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom (RingHom.id K₀) Gq :=
    fun _ _ G _ _ => ⟨G, (hid G).symm⟩
  have hreadM : ∀ R : Poly K₀, R ≠ 0 → monicConstB R = true →
      ((@FactorProducer.dynR K₀ _ _ K₀ _ _ (selfConst K₀) F).read R).isSome := fun R _ _ =>
    @readMonicK_isSome_of K₀ _ _ K₀ _ _ (selfConst K₀) (RingHom.id K₀) selfConst_lawful R
      fun i _ => ⟨_, rfl⟩
  have hR := @dynLikeR_dynR K₀ _ _ K₀ _ _ (selfConst K₀) (RingHom.id K₀) selfConst_lawful F
  let C := AlgebraicClosure K₀
  let _ : Differential C := ⟨0⟩
  have hD : ∀ x : K₀, algebraMap K₀ C x′ = (algebraMap K₀ C x)′ := fun x => by
    change algebraMap K₀ C ((0 : Derivation ℤ K₀ K₀) x) = (0 : Derivation ℤ C C) _
    rw [Derivation.zero_apply, Derivation.zero_apply, map_zero]
  have hιc : ∀ c : K₀, (algebraMap K₀ C (RingHom.id K₀ c))′ = 0 := fun _ =>
    Derivation.zero_apply (R := ℤ) _
  have hnc : ModelNoNewConstants (Polynomial.C (algebraMap K₀ C 1)) := by
    rw [map_one]
    exact modelNoNewConstants_of_primitive (K := C) (a := 1) fun v hv =>
      one_ne_zero (hv.symm.trans (Derivation.zero_apply (R := ℤ) v))
  rcases logStageK_ok_genR hR hrat hreadM (algebraMap K₀ C) hD (constantsAlgClosed_zero C)
      hιc (1 : K₀) hnc f with h | h
  · exfalso
    revert h
    unfold logStageK
    simp only [hmcAll, Bool.true_eq_false, and_false, ↓reduceIte]
    split
    · rename_i r hF
      obtain ⟨_, _, _, -, -, rfl⟩ := logStageFastK_some (ι := RingHom.id K₀)
        (fp := @FactorProducer.dynR K₀ _ _ K₀ _ _ (selfConst K₀) F) _ _ _ _ r hF
      exact fun h => by cases h
    · unfold logStageTailK
      split
      · exact fun h => by cases h
      · split <;> exact fun h => by cases h
  · exact h

end Tower

end Risch.S2b

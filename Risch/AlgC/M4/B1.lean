import Risch.AlgC.M4.Step1
import Risch.AlgC.M4.Bridge4

/-!
# ADR 0062 PK′, B1: valuations over `K` and orders along `ℂ_p`-parametrizations

`v` a finite place of `FF C`, `(ξ, η)` a `ℂ_p`-point over it (through `σ`), `(Xs, Ys)` a parametrization there.
`ε : B = K[x][y]/(F) → ℂ_p⟦u⟧`, `(x, y) ↦ (Xs, Ys)`; its constant term is evaluation at `(ξ, η)`, whose kernel is
`𝔪 = v ∩ B`. `B_𝔪` is a DVR with uniformizer `π` (Lemma 1's machinery; smoothness from `SmoothCp`), so every `b ≠ 0`
is `πⁿ·a/s` with `a, s ∉ 𝔪`: `v(b) = exp(−n)` and `ord ε(b) = n·ord ε(π)`. The minimal polynomial `m(x)` of `ξ`, or
`μ(y)` of `η`, lies in `𝔪` and has a simple root there, so its order is `ord(Xs − ξ)` or `ord(Ys − η)`; one of these is
`1` (`ParAt`), which forces `ord ε(π) = 1`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ### A simple root composed with a power series -/

theorem order_eval₂_simple {L : Type*} [Field L] (P : L[X]) (c : L) (hc : P.IsRoot c)
    (hd : (derivative P).eval c ≠ 0) (S : PowerSeries L) (hS : PowerSeries.constantCoeff S = c) :
    (P.eval₂ PowerSeries.C S).order = (S - PowerSeries.C c).order := by
  have hfac := (mul_divByMonic_eq_iff_isRoot (p := P)).2 hc
  set h := P /ₘ (X - Polynomial.C c)
  have hh : h.eval c ≠ 0 := by
    intro h0; apply hd
    rw [← hfac, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, h0]
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, PowerSeries.order_mul]
  have hu : (h.eval₂ PowerSeries.C S).order = 0 := by
    by_contra hne
    apply hh
    have h0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 hne
    rw [Polynomial.hom_eval₂] at h0
    have : (PowerSeries.constantCoeff : PowerSeries L →+* L).comp PowerSeries.C = RingHom.id L :=
      RingHom.ext fun r => by simp
    rw [this, hS] at h0
    exact h0
  rw [hu, add_zero]

/-! ### `B → OC C` for any curve -/

section PsiD

variable (D : Curve K) [Fact (Irreducible D.toPolyK)]

noncomputable def yOD : Risch.GC.K.OC D :=
  ⟨yF D, ⟨D.toPoly, Risch.GC.K.toPoly_monic _, by rw [← aeval_def]; exact aeval_yF_toPolyK D⟩⟩

theorem yOD_eval : eval₂ (algebraMap K[X] (Risch.GC.K.OC D)) (yOD D) D.toPoly = 0 := by
  apply IsFractionRing.injective (Risch.GC.K.OC D) (FF D)
  rw [map_zero, hom_eval₂, ← IsScalarTower.algebraMap_eq]
  change eval₂ _ (yF D) _ = 0
  rw [← aeval_def]; exact aeval_yF_toPolyK D

noncomputable def psiD : AdjoinRoot D.toPoly →+* Risch.GC.K.OC D :=
  AdjoinRoot.lift (algebraMap K[X] (Risch.GC.K.OC D)) (yOD D) (yOD_eval D)

theorem psiD_spec (b : AdjoinRoot D.toPoly) :
    algebraMap (Risch.GC.K.OC D) (FF D) (psiD D b) = toFFK D b := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [psiD, AdjoinRoot.lift_mk, hom_eval₂, ← IsScalarTower.algebraMap_eq, toFFK, AdjoinRoot.lift_mk]
  rfl

theorem psiD_integral : (psiD D).IsIntegral := by
  intro x
  refine RingHom.IsIntegralElem.of_comp (f := AdjoinRoot.of D.toPoly) ?_
  have h : (psiD D).comp (AdjoinRoot.of D.toPoly) = algebraMap K[X] (Risch.GC.K.OC D) :=
    RingHom.ext fun a => by rw [RingHom.comp_apply, psiD, AdjoinRoot.lift_of]
  rw [h]
  exact integralClosure.isIntegral x

theorem inRK_mod (Q : K[X][X]) :
    Risch.G5.K.InRK D (toFFK D (AdjoinRoot.mk D.toPoly Q)) fun k => (Q %ₘ D.toPoly).coeff k := by
  rw [Risch.G5.K.InRK, mk_eq_modK, toFFK, AdjoinRoot.lift_mk,
    ← sum_fin_eq_eval₂K D _ _ _ (natDegree_mod_lt D Q)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← IsScalarTower.algebraMap_apply]

end PsiD

/-! ### `ε : B → ℂ_p⟦u⟧` and evaluation at the point -/

section Eps

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- `a ↦ a(Xs, Ys)`, coefficients through `σ`. -/
noncomputable def εK (Xs Ys : PowerSeries ℂ_[p]) : K[X][X] →+* PowerSeries ℂ_[p] :=
  eval₂RingHom (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys

omit [DecidableEq K] [CharZero K] in
theorem evalSer_bivσ (Xs Ys : PowerSeries ℂ_[p]) (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    evalSer (bivσ σ a) Xs Ys = εK σ Xs Ys a := by
  rw [evalSer_eq_evalSerL, bivσ_map σ a ha, evalSerL, Polynomial.map_map, eval_map, εK, coe_eval₂RingHom]
  congr 1
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

omit [DecidableEq K] [CharZero K] in
theorem evalAt_map_eq (ξ η : ℂ_[p]) (a : K[X][X]) :
    evalAt (a.map (mapRingHom (embC σ))) ξ η = eval₂ (eval₂RingHom (embC σ) ξ) η a := by
  rw [evalAt, Polynomial.map_map, eval_map]
  congr 1
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

omit [DecidableEq K] [CharZero K] in
theorem cc_εK (ξ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) (hX : PowerSeries.constantCoeff Xs = ξ)
    (hY : PowerSeries.constantCoeff Ys = η) (a : K[X][X]) :
    PowerSeries.constantCoeff (εK σ Xs Ys a) = eval₂ (eval₂RingHom (embC σ) ξ) η a := by
  have h : (PowerSeries.constantCoeff : PowerSeries ℂ_[p] →+* ℂ_[p]).comp (εK σ Xs Ys) =
      eval₂RingHom (eval₂RingHom (embC σ) ξ) η := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp [εK]
    · simp [εK, hX]
    · simp [εK, hY]
  exact RingHom.congr_fun h a

variable (C : Curve K)

/-- `ε` on `B`. -/
noncomputable def εB (Xs Ys : PowerSeries ℂ_[p]) (hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys C.toPoly = 0) :
    AdjoinRoot C.toPoly →+* PowerSeries ℂ_[p] :=
  AdjoinRoot.lift (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys hF

omit [DecidableEq K] [CharZero K] in
theorem εB_mk (Xs Ys : PowerSeries ℂ_[p]) (hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys C.toPoly = 0) (g : K[X][X]) :
    εB σ C Xs Ys hF (AdjoinRoot.mk C.toPoly g) = εK σ Xs Ys g := by
  rw [εB, AdjoinRoot.lift_mk]; rfl

/-- Evaluation at `(ξ, η)` on `B`. -/
noncomputable def evB (ξ η : ℂ_[p]) (h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0) :
    AdjoinRoot C.toPoly →+* ℂ_[p] :=
  AdjoinRoot.lift (eval₂RingHom (embC σ) ξ) η h0

omit [DecidableEq K] [CharZero K] in
theorem evB_mk (ξ η : ℂ_[p]) (h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0) (g : K[X][X]) :
    evB σ C ξ η h0 (AdjoinRoot.mk C.toPoly g) = eval₂ (eval₂RingHom (embC σ) ξ) η g := by
  rw [evB, AdjoinRoot.lift_mk]

omit [DecidableEq K] [CharZero K] in
theorem cc_εB (ξ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) (hX : PowerSeries.constantCoeff Xs = ξ)
    (hY : PowerSeries.constantCoeff Ys = η) (hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys C.toPoly = 0)
    (h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0) (b : AdjoinRoot C.toPoly) :
    PowerSeries.constantCoeff (εB σ C Xs Ys hF b) = evB σ C ξ η h0 b := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [εB_mk, evB_mk, cc_εK σ ξ η Xs Ys hX hY]

end Eps

/-! ### B1 -/

section MainB1

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

omit [DecidableEq K] [CharZero K] in
theorem derivX_bivσ_map (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    (derivX (bivσ σ a)).map (mapRingHom jz) = (dXL a).map (mapRingHom (embC σ)) := by
  ext1 i
  have h := congrArg (fun q => q.coeff i) (bivσ_map σ a ha)
  simp only [coeff_map, coe_mapRingHom] at h ⊢
  rw [coeff_derivX, coeff_dXL', ← derivative_map, h, derivative_map]

omit [DecidableEq K] [CharZero K] in
theorem derivative_bivσ_map (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    (derivative (bivσ σ a)).map (mapRingHom jz) = (derivative a).map (mapRingHom (embC σ)) := by
  rw [← derivative_map, bivσ_map σ a ha, derivative_map]

omit [DecidableEq K] [CharZero K] in
theorem order_one_of_coeff (S : PowerSeries ℂ_[p]) (c : ℂ_[p]) (hS : PowerSeries.constantCoeff S = c)
    (h1 : PowerSeries.coeff 1 S ≠ 0) : (S - PowerSeries.C c).order = 1 := by
  have : (S - PowerSeries.C c).order = (1 : ℕ) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨by simpa using h1, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp [hS]
  exact_mod_cast this

/-- The facts at the place: `𝔪 = ker(evaluation)`, a uniformizer `π` with `v(π) = exp(−1)` and `ord ε(π) = 1`. -/
theorem place_facts (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsm : SmoothCp (bivσ σ C.toPoly))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η)
    (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys)
    (hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys C.toPoly = 0)
    (h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0) :
    ∃ (𝔪 : Ideal (AdjoinRoot C.toPoly)) (_ : 𝔪.IsMaximal) (π : AdjoinRoot C.toPoly),
      (∀ b, b ∈ 𝔪 ↔ evB σ C ξ η h0 b = 0) ∧
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
        Ideal.span {algebraMap (AdjoinRoot C.toPoly) (Localization.AtPrime 𝔪) π} ∧
      (∀ b, b ∉ 𝔪 → v.valuation (FF C) (toFFK C b) = 1) ∧
      v.valuation (FF C) (toFFK C π) = WithZero.exp (-1) ∧ π ∈ 𝔪 ∧
      ∃ g : AdjoinRoot C.toPoly, g ∈ 𝔪 ∧ (εB σ C Xs Ys hF g).order = 1 := by
  classical
  set F := C.toPoly
  have hFm : F.Monic := Risch.GC.K.toPoly_monic C
  have hFd : 0 < F.natDegree := by rw [Risch.G5.K.natDegree_toPolyK]; exact n_pos C
  have := v.isMaximal
  set 𝔪 := v.asIdeal.comap (psiD C)
  have h𝔪 : 𝔪.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (psiD_integral C) _
  set ev := evB σ C ξ η h0
  -- `𝔪 = ker ev`
  have hfwd : ∀ b ∈ 𝔪, ev b = 0 := by
    intro b hb
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective b
    have hlt : v.valuation (FF C) (toFFK C (AdjoinRoot.mk F Q)) < 1 := by
      rw [← psiD_spec]; exact (v.valuation_lt_one_iff_mem _).2 hb
    have h := hP.2 _ _ (inRK_mod C Q) hlt
    rw [mk_eq_modK]
    change evB σ C ξ η h0 (AdjoinRoot.mk F (Q %ₘ F)) = 0
    rw [evB_mk, ← sum_fin_eq_eval₂K C _ _ _ (natDegree_mod_lt C Q)]
    exact h
  have hker : 𝔪 = RingHom.ker ev :=
    h𝔪.eq_of_le (RingHom.ker_ne_top ev) fun b hb => hfwd b hb
  have hmem : ∀ b, b ∈ 𝔪 ↔ ev b = 0 := fun b => by rw [hker, RingHom.mem_ker]
  obtain ⟨D⟩ := exists_maxData F hFm 𝔪
  have hmemF : ∀ g : K[X][X], g ∈ 𝔪.comap (AdjoinRoot.mk F) ↔ eval₂ (eval₂RingHom (embC σ) ξ) η g = 0 :=
    fun g => by rw [Ideal.mem_comap, hmem, evB_mk]
  -- smoothness at `𝔪`
  have hFpt : evalPt (bivσ σ F) ξ η = 0 := by
    rw [evalPt_eq_evalAt, bivσ_map σ F hint]; exact hP.1
  have hsm' : dXL F ∉ 𝔪.comap (AdjoinRoot.mk F) ∨ derivative F ∉ 𝔪.comap (AdjoinRoot.mk F) := by
    rcases hsm ξ η hFpt with hx | hy
    · left; intro h; apply hx
      rw [evalPt_eq_evalAt, derivX_bivσ_map σ F hint, evalAt_map_eq]; exact (hmemF _).1 h
    · right; intro h; apply hy
      rw [evalPt_eq_evalAt, derivative_bivσ_map σ F hint, evalAt_map_eq]; exact (hmemF _).1 h
  have : IsDomain (AdjoinRoot F) := isDomain_B C
  obtain ⟨π, hπ𝔐, hπF, -, hmax⟩ := local_maximal F hFm hFd 𝔪 D hsm'
  -- `v(π) = exp(−1)`
  have hv1 : ∀ b ∉ 𝔪, v.valuation (FF C) (toFFK C b) = 1 := by
    intro b hb
    rw [← psiD_spec]
    exact le_antisymm (v.valuation_le_one _) (not_lt.1 fun h => hb ((v.valuation_lt_one_iff_mem _).1 h))
  have hfrac : ∀ z : FF C, ∃ b₁ b₂ : AdjoinRoot F, b₂ ≠ 0 ∧ z * toFFK C b₂ = toFFK C b₁ := by
    intro z
    let _ : Algebra (AdjoinRoot F) (FF C) := (toFFK C).toAlgebra
    have := isFractionRing_B C
    obtain ⟨x, y, hy0, hxy⟩ := IsFractionRing.div_surjective (A := AdjoinRoot F) z
    refine ⟨x, y, nonZeroDivisors.ne_zero hy0, ?_⟩
    have hy' : toFFK C y ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero hy0 (toFFK_injective C (by rw [h, map_zero]))
    rw [← hxy]; change toFFK C x / toFFK C y * toFFK C y = _
    rw [div_mul_cancel₀ _ hy']
  have hπv := val_pi_eq 𝔪 (AdjoinRoot.mk F π) hmax (toFFK C) (v.valuation (FF C)) hv1 (toFFK_injective C)
    (fun h => hπF (AdjoinRoot.mk_eq_zero.1 h))
    (by rw [← psiD_spec]; exact (v.valuation_lt_one_iff_mem _).2 hπ𝔐)
    hfrac (v.valuation_exists_uniformizer (FF C))
  refine ⟨𝔪, h𝔪, AdjoinRoot.mk F π, hmem, hmax, hv1, hπv, hπ𝔐, ?_⟩
  -- an element of `𝔪` of order `1`
  let _ : Algebra K ℂ_[p] := (embC σ).toAlgebra
  have haeval : ∀ (q : K[X]) (c : ℂ_[p]), aeval c q = q.eval₂ (embC σ) c := fun q c => rfl
  have hεC : ∀ q : K[X], εB σ C Xs Ys hF (AdjoinRoot.mk F (q.map Polynomial.C)) =
      (q.map (embC σ)).eval₂ PowerSeries.C Ys := fun q => by
    rw [εB_mk, εK, coe_eval₂RingHom, eval₂_map, eval₂_map]
    congr 1
    exact RingHom.ext fun c => by simp
  have hevC : ∀ q : K[X], eval₂ (eval₂RingHom (embC σ) ξ) η (q.map Polynomial.C) = q.eval₂ (embC σ) η :=
    fun q => by rw [eval₂_map]; congr 1; exact RingHom.ext fun c => by simp
  have hsimple : ∀ (q : K[X]) (c : ℂ_[p]), Irreducible q → q.eval₂ (embC σ) c = 0 →
      (q.map (embC σ)).IsRoot c ∧ (derivative (q.map (embC σ))).eval c ≠ 0 := by
    intro q c hq hc
    have hr : (q.map (embC σ)).IsRoot c := by rw [IsRoot, eval_map]; exact hc
    refine ⟨hr, ?_⟩
    have hs := (hq.separable).map (f := embC σ)
    have := hs.aeval_derivative_ne_zero (x := c) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hr)
    rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at this
  rcases hpar.2.2.2 with hX1 | hY1
  · -- `m(x)`, `ord = ord(Xs − ξ) = 1`
    refine ⟨AdjoinRoot.mk F (Polynomial.C D.m), D.C_m_mem, ?_⟩
    have hmξ : D.m.eval₂ (embC σ) ξ = 0 := by
      have := (hmemF _).1 D.C_m_mem
      rwa [eval₂_C, coe_eval₂RingHom] at this
    obtain ⟨hr, hd⟩ := hsimple D.m ξ D.hmirr hmξ
    rw [εB_mk, εK, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, ← eval₂_map]
    · rw [order_eval₂_simple _ ξ hr hd Xs hpar.1, order_one_of_coeff Xs ξ hpar.1 hX1]
  · -- `μ(y)`, the minimal polynomial of `η` over `K`; `ord = ord(Ys − η) = 1`
    have hmξ : D.m.eval₂ (embC σ) ξ = 0 := by
      have := (hmemF _).1 D.C_m_mem
      rwa [eval₂_C, coe_eval₂RingHom] at this
    have hξint : IsIntegral K ξ :=
      (show IsAlgebraic K ξ from ⟨D.m, D.hm0, by rw [haeval]; exact hmξ⟩).isIntegral
    set S := integralClosure K ℂ_[p]
    let ξS : S := ⟨ξ, hξint⟩
    set PS : S[X] := (F.map (mapRingHom (algebraMap K S))).map (evalRingHom ξS)
    have hPSm : PS.Monic := (hFm.map _).map _
    have hPS : aeval η PS = 0 := by
      rw [aeval_def, eval₂_map, eval₂_map, ← h0]
      congr 1
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, Polynomial.map_C, coe_evalRingHom,
          eval_C, coe_eval₂RingHom, eval₂_C]
        rfl
      · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, Polynomial.map_X, coe_evalRingHom,
          eval_X, coe_eval₂RingHom, eval₂_X]
        rfl
    have hηS : IsIntegral S η := ⟨PS, hPSm, hPS⟩
    have hηint : IsIntegral K η :=
      (IsAlgebraic.restrictScalars_of_isIntegral K hηS.isAlgebraic).isIntegral
    set μ := minpoly K η
    have hμη : μ.eval₂ (embC σ) η = 0 := by rw [← haeval]; exact minpoly.aeval K η
    obtain ⟨hr, hd⟩ := hsimple μ η (minpoly.irreducible hηint) hμη
    refine ⟨AdjoinRoot.mk F (μ.map Polynomial.C), (hmem _).2 (by rw [evB_mk, hevC]; exact hμη), ?_⟩
    rw [hεC, order_eval₂_simple _ η hr hd Ys hpar.2.1, order_one_of_coeff Ys η hpar.2.1 hY1]

end MainB1

section AssembleB1

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

omit [DecidableEq K] [CharZero K] in
theorem coeff_bivOfVec {n : ℕ} (b : Fin n → K[X]) (i : ℕ) :
    (bivOfVec b).coeff i = if h : i < n then b ⟨i, h⟩ else 0 := by
  classical
  rw [bivOfVec, finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · rw [coeff_monomial_same]
    · intro k _ hk; exact coeff_monomial_of_ne _ (fun h' => hk (Fin.ext h'.symm))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · exact Finset.sum_eq_zero fun k _ => coeff_monomial_of_ne _ (fun h' => h (h' ▸ k.2))

omit [DecidableEq K] [CharZero K] in
theorem int_bivOfVec {n : ℕ} (b : Fin n → K[X]) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) :
    ∀ i j, ‖σ (((bivOfVec b).coeff i).coeff j)‖ ≤ 1 := by
  intro i j
  rw [coeff_bivOfVec]
  split_ifs
  · exact hb _ _
  · simp

theorem toFFK_bivOfVec (C : Curve K) [Fact (Irreducible C.toPolyK)] (z : FF C) (b : Fin C.n → K[X])
    (hz : Risch.G5.K.InRK C z b) : toFFK C (AdjoinRoot.mk C.toPoly (bivOfVec b)) = z := by
  rw [hz, toFFK, AdjoinRoot.lift_mk, bivOfVec, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval₂_monomial, ← IsScalarTower.algebraMap_apply]

/-- **B1.** -/
theorem b1_main (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsm : SmoothCp (bivσ σ C.toPoly))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η)
    (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys)
    (z : FF C) (b : Fin C.n → K[X]) (hz : Risch.G5.K.InRK C z b) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1)
    (m : ℕ) :
    (evalSer (bivσ σ (bivOfVec b)) Xs Ys).order = m ↔ Place.val C (.inl v) z = WithZero.exp (-(m : ℤ)) := by
  classical
  set F := C.toPoly
  have hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys F = 0 := by
    have := hpar.2.2.1; rw [evalSer_bivσ σ Xs Ys F hint] at this; exact this
  have h0 : eval₂ (eval₂RingHom (embC σ) ξ) η F = 0 := by rw [← evalAt_map_eq]; exact hP.1
  obtain ⟨𝔪, h𝔪, π, hmem, hmax, hv1, hπv, hπ𝔪, g, hg𝔪, hg1⟩ :=
    place_facts σ C hint hsm v ξ η hP Xs Ys hpar hF h0
  have : IsDomain (AdjoinRoot F) := isDomain_B C
  set ε := εB σ C Xs Ys hF
  have hunit : ∀ b ∉ 𝔪, (ε b).order = 0 := by
    intro b hb
    by_contra hne
    apply hb
    rw [hmem, ← cc_εB σ C ξ η Xs Ys hpar.1 hpar.2.1 hF h0]
    exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 hne
  have hdec : ∀ b ≠ 0, ∃ n : ℕ, (ε b).order = n • (ε π).order ∧
      v.valuation (FF C) (toFFK C b) = WithZero.exp (-(n : ℤ)) := by
    intro b hb
    obtain ⟨n, a, s, ha, hs, heq⟩ := exists_pow_decomp 𝔪 π hmax b hb
    refine ⟨n, ?_, ?_⟩
    · have h := congrArg (fun x => (ε x).order) heq
      simp only [map_mul, map_pow, PowerSeries.order_mul, PowerSeries.order_pow, hunit _ ha, hunit _ hs,
        add_zero] at h
      exact h
    · have h := congrArg (fun x => v.valuation (FF C) (toFFK C x)) heq
      simp only [map_mul, map_pow, hv1 _ ha, hv1 _ hs, mul_one, hπv] at h
      rw [h, ← WithZero.exp_nsmul]; congr 1; simp
  -- `ord ε(π) = 1`
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero, PowerSeries.order_zero] at hg1; exact ENat.top_ne_one hg1
  have he : (ε π).order = 1 := by
    obtain ⟨n, hn, -⟩ := hdec g hg0
    rw [hg1] at hn
    have h1 : (n : ℕ∞) * (ε π).order = 1 := by rw [← nsmul_eq_mul]; exact hn.symm
    have hne : (ε π).order ≠ ⊤ := by
      intro htop
      rw [htop] at h1
      have hn0 : (n : ℕ∞) ≠ 0 := by rintro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
      rw [ENat.mul_top hn0] at h1; exact ENat.top_ne_one h1
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hk] at h1 ⊢
    have : n * k = 1 := by exact_mod_cast h1
    rw [Nat.eq_one_of_mul_eq_one_left this]; rfl
  -- the element `z`
  rw [evalSer_bivσ σ Xs Ys _ (int_bivOfVec σ b hb), ← εB_mk σ C Xs Ys hF, ← toFFK_bivOfVec C z b hz]
  change (ε _).order = _ ↔ v.valuation (FF C) _ = _
  by_cases hw : AdjoinRoot.mk F (bivOfVec b) = 0
  · rw [hw, map_zero, map_zero, map_zero, PowerSeries.order_zero]
    exact ⟨fun h => absurd h (ENat.top_ne_natCast m), fun h => absurd h.symm (WithZero.exp_ne_zero)⟩
  · obtain ⟨n, hn, hv⟩ := hdec _ hw
    rw [hn, he, hv, nsmul_eq_mul, mul_one, WithZero.exp_inj, neg_inj, Nat.cast_inj, Nat.cast_inj]

end AssembleB1

end Risch.AlgC.M4

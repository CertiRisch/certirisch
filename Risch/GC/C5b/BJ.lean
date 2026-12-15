import Risch.GC.C5b.InstA
import Risch.GC.C5b.Step1

/-!
# ADR 0065 C5b-2, amendment B, shared lemma B-J (B2.1–B2.4): the tubes other than A's

* `coordO`: coordinates in C1's basis, a ring homomorphism `O → TabAlg (tab1)`;
* `F`: the fibre at `t = 0` over `ℚ_p` (table `σ(c_{ijk}(x_A))`), and `κQ : O → F`;
* B2.1: `F` is reduced (its trace form has determinant `σ(D(x_A)) ≠ 0`, HC6);
* B2.2: for `g ∈ J`, `κQ(g)·(1 − ε₀(0)) = 0`;
* B2.3: `ψ ∈ J^{Nd}`; B2.4: `(1 − ε₀)ψ̂ ∈ t^{Nd}·Ô`.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b

local notation "tp" => CPolynomial.toPoly

section Coord

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)

include hA in
theorem InB_unique {z : FF C} {u v : Fin C.n → Polynomial ℚ} (hu : InB C B z u) (hv : InB C B z v) : u = v :=
  coord_unique hA (hu.symm.trans hv)

/-- **Coordinates in C1's basis**, a ring homomorphism. -/
noncomputable def coordO : Risch.GC.K.OC C →+* TabAlg (tab1 hA) where
  toFun z := TabAlg.ofCoord (Classical.choose (exists_InB C (checkMax_of_accept hA) z))
  map_one' := by
    have h := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) 1)
    exact TabAlg.ext fun m => congrFun (InB_unique hA h (InB_one hA (𝒯 := tab1 hA) rfl)) m
  map_mul' z z' := by
    have h := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) (z * z'))
    have h1 := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z)
    have h2 := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z')
    have h3 := InB_mul hA (𝒯 := tab1 hA) (fun _ _ _ => rfl) h1 h2
    exact TabAlg.ext fun m => congrFun (InB_unique hA h h3) m
  map_zero' := by
    have h := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) 0)
    have h0 : InB C B ((0 : Risch.GC.K.OC C) : FF C) (fun _ => 0) := by
      unfold InB; simp
    exact TabAlg.ext fun m => congrFun (InB_unique hA h h0) m
  map_add' z z' := by
    have h := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) (z + z'))
    have h1 := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z)
    have h2 := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z')
    set b1 := Classical.choose (exists_InB C (checkMax_of_accept hA) z)
    set b2 := Classical.choose (exists_InB C (checkMax_of_accept hA) z')
    have h3 : InB C B ((z + z' : Risch.GC.K.OC C) : FF C) (fun i => b1 i + b2 i) := by
      unfold InB at *
      conv_lhs => rw [Subalgebra.coe_add, h1, h2]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
    exact TabAlg.ext fun m => congrFun (InB_unique hA h h3) m

theorem coordO_eq {z : Risch.GC.K.OC C} {b : Fin C.n → Polynomial ℚ} (h : InB C B (z : FF C) b) :
    coordO hA z = TabAlg.ofCoord b :=
  TabAlg.ext fun m => congrFun (InB_unique hA
    (Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z)) h) m

theorem coordO_algebraMap (q : Polynomial ℚ) :
    coordO hA (algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) q) = algebraMap (Polynomial ℚ) (TabAlg (tab1 hA)) q := by
  have h : InB C B ((algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) q : Risch.GC.K.OC C) : FF C)
      (fun i => if (i : ℕ) = 0 then q else 0) := by
    unfold InB
    rw [Finset.sum_eq_single ⟨0, n_pos_of_accept hA⟩ (fun i _ hi => by
        beta_reduce; rw [if_neg (fun h => hi (Fin.ext h)), zero_smul]) (by simp)]
    beta_reduce
    rw [if_pos rfl, elemR_zero hA, Algebra.smul_def, mul_one]; rfl
  rw [coordO_eq hA h]
  refine TabAlg.ext fun m => ?_
  rw [Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul, TabAlg.coord_one, TabAlg.coord_ofCoord,
    show (tab1 hA).z = ⟨0, n_pos_of_accept hA⟩ from rfl]
  simp [Fin.ext_iff]

theorem coordO_sub_const {z : Risch.GC.K.OC C} (i : Fin C.n) (c : ℚ)
    (hz : (z : FF C) = B.elemR C i - algebraMap ℚ (FF C) c) :
    coordO hA z = TabAlg.basis i - algebraMap (Polynomial ℚ) (TabAlg (tab1 hA)) (Polynomial.C c) := by
  have h : InB C B (z : FF C) (fun j => (if j = i then 1 else 0) - if (j : ℕ) = 0 then Polynomial.C c else 0) := by
    unfold InB
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [Finset.sum_eq_single ⟨0, n_pos_of_accept hA⟩ (fun j _ hj => by rw [if_neg (fun h => hj (Fin.ext h))])
      (by simp), if_pos rfl, elemR_zero hA, hz, Algebra.smul_def, mul_one]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (FF C)]; rfl
  rw [coordO_eq hA h]
  refine TabAlg.ext fun m => ?_
  rw [TabAlg.coord_ofCoord, TabAlg.coord_sub, TabAlg.coord_basis, Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul,
    TabAlg.coord_one, show (tab1 hA).z = ⟨0, n_pos_of_accept hA⟩ from rfl]
  simp [Fin.ext_iff]

end Coord

section Fibre0

variable (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)
  (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1)

/-- `c ↦ σ(c(x_A))`. -/
noncomputable def evQ : Polynomial ℚ →+* ℚ_[R.p] := σ.comp (Polynomial.evalRingHom xA)

/-- The fibre at `t = 0`, over `ℚ_p`: table `σ(c_{ijk}(x_A))`. -/
noncomputable abbrev tabQ : Table ℚ_[R.p] C.n := (tab1 hA).map (evQ R σ xA)

/-- `κ_Q : O → F`, `g ↦ ĝ(0)`. -/
noncomputable def kappaQ : Risch.GC.K.OC C →+* TabAlg (tabQ R σ hA xA) :=
  (TabAlg.map (evQ R σ xA)).comp (coordO hA)

include hxA in
theorem zq_cc_shiftZp (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) :
    zq (PowerSeries.constantCoeff (shiftZp σ xA c)) = σ (c.eval xA) := by
  rw [shiftZp, Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
    ← eval₂_hom, ← eval_map, polyZp_map σ c hc, show zq (Risch.AlgC.M4.toZp (σ xA)) = σ xA from
      Risch.AlgC.M4.toZp_coe _ hxA, eval_map, eval₂_hom]

/-- `ζ : Ô → F`, `u ↦ u(0)` in `ℚ_p`. -/
noncomputable def zetaF : TabAlg (tabZp hA hgood σ xA hxA) →+* TabAlg (tabQ R σ hA xA) :=
  TabAlg.mapTo (zq.comp PowerSeries.constantCoeff) _ _
    (fun i j k => by
      show zq (PowerSeries.constantCoeff (shiftZp σ xA (tp (m3 mc i j k)))) = σ ((tp (m3 mc i j k)).eval xA)
      exact zq_cc_shiftZp R σ xA hxA _ fun l => norm_le_of_den σ _ (table_den R.p hgood i j k l)) rfl

theorem toMat_trM_apply (j k : Fin C.n) :
    Risch.GC.K.toMat (Risch.GC.C5.trM mc C.n) C.n j k =
      ∑ i : Fin C.n, tp (m3 mc j k i) * ∑ m : Fin C.n, tp (m3 mc i m m) := by
  rw [Risch.GC.K.toMat, Matrix.of_apply, mget, Risch.GC.C5.trM, getD_map_range _ _ j.2, getD_map_range _ _ k.2,
    Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, lget, getD_map_range _ _ i.2,
    Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
  rw [CPolynomial.toPoly_sum]

/-- **F's trace form has determinant `σ(D(x_A))`.** -/
theorem trMat_tabQ_det : (TabAlg.trMat (tabQ R σ hA xA)).det = σ ((discB C.n mc).eval xA) := by
  rw [CPolynomial.eval_toPoly, discB, Risch.GC.K.toPoly_mdet,
    show σ ((Risch.GC.K.toMat (Risch.GC.C5.trM mc C.n) C.n).det.eval xA) =
      evQ R σ xA (Risch.GC.K.toMat (Risch.GC.C5.trM mc C.n) C.n).det from rfl, RingHom.map_det]
  congr 1
  ext j k
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, toMat_trM_apply, map_sum, TabAlg.trMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_sum]; rfl

/-- `checkPtA` unpacked: `a₀ = 1` and `aᵢa_j = Σ_k c_{ijk}(x_A)a_k`. -/
theorem checkPtA_spec (a : List ℚ) (h : checkPtA C.n mc xA a = true) :
    a.getD 0 0 = 1 ∧ ∀ i j : Fin C.n, a.getD i 0 * a.getD j 0 =
      ∑ k : Fin C.n, (tp (m3 mc i j k)).eval xA * a.getD k 0 := by
  simp only [checkPtA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨-, h0⟩, hm⟩ := h
  refine ⟨h0, fun i j => ?_⟩
  rw [hm i i.2 j j.2, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [CPolynomial.eval_toPoly]

/-- **A's character on `F`**: `u ↦ Σ uᵢσ(aᵢ)`. -/
noncomputable def chiQ (a : List ℚ) (ha : checkPtA C.n mc xA a = true) : TabAlg (tabQ R σ hA xA) →+* ℚ_[R.p] where
  toFun u := ∑ i, TabAlg.coord u i * σ (a.getD i 0)
  map_one' := by
    simp only [TabAlg.coord_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    show σ (a.getD 0 0) = 1
    rw [(checkPtA_spec xA a ha).1, map_one]
  map_mul' u v := by
    simp only [TabAlg.coord_mul, Finset.sum_mul]
    have hab : ∀ i j : Fin C.n, ∑ m, (tabQ R σ hA xA).T i j m * σ (a.getD m 0) = σ (a.getD i 0) * σ (a.getD j 0) := by
      intro i j
      rw [← map_mul, (checkPtA_spec xA a ha).2 i j, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul]; rfl
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hab i j
    calc ∑ m, TabAlg.coord u i * TabAlg.coord v j * (tabQ R σ hA xA).T i j m * σ (a.getD m 0)
        = TabAlg.coord u i * TabAlg.coord v j * ∑ m, (tabQ R σ hA xA).T i j m * σ (a.getD m 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by rw [this]; ring
  map_zero' := by simp
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]

theorem kappaQ_algebraMap (q : Polynomial ℚ) :
    kappaQ R σ hA xA (algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) q) =
      algebraMap ℚ_[R.p] (TabAlg (tabQ R σ hA xA)) (evQ R σ xA q) := by
  rw [kappaQ, RingHom.comp_apply, coordO_algebraMap]
  refine TabAlg.ext fun m => ?_
  rw [TabAlg.coord_map, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul,
    TabAlg.coord_smul, map_mul, TabAlg.coord_one, TabAlg.coord_one, show (tabQ R σ hA xA).z = (tab1 hA).z from rfl]
  split_ifs <;> simp

theorem kappaQ_sub_const {z : Risch.GC.K.OC C} (i : Fin C.n) (c : ℚ)
    (hz : (z : FF C) = B.elemR C i - algebraMap ℚ (FF C) c) :
    kappaQ R σ hA xA z = TabAlg.basis i - algebraMap ℚ_[R.p] (TabAlg (tabQ R σ hA xA)) (σ c) := by
  rw [kappaQ, RingHom.comp_apply, coordO_sub_const hA i c hz, map_sub]
  congr 1
  · refine TabAlg.ext fun m => ?_
    rw [TabAlg.coord_map, TabAlg.coord_basis, TabAlg.coord_basis]; split_ifs <;> simp
  · refine TabAlg.ext fun m => ?_
    rw [TabAlg.coord_map, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul,
      TabAlg.coord_smul, map_mul, TabAlg.coord_one, TabAlg.coord_one, show (tabQ R σ hA xA).z = (tab1 hA).z from rfl]
    split_ifs <;> simp [evQ]

theorem sub_chiQ (a : List ℚ) (ha : checkPtA C.n mc xA a = true) (u : TabAlg (tabQ R σ hA xA)) :
    u - algebraMap ℚ_[R.p] _ (chiQ R σ hA xA a ha u) =
      ∑ i, TabAlg.coord u i • (TabAlg.basis i - algebraMap ℚ_[R.p] (TabAlg (tabQ R σ hA xA)) (σ (a.getD i 0))) := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact (TabAlg.basis.sum_repr u).symm
  · rw [show chiQ R σ hA xA a ha u = ∑ i, TabAlg.coord u i * σ (a.getD i 0) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← map_mul]

include hA in
theorem elemR_mem_OC (i : Fin C.n) : B.elemR C i ∈ Risch.GC.K.OC C := by
  have hmax := checkMax_of_accept hA
  have h : B.elemR C i ∈ B.span C := by
    rw [Risch.GC.KR.elemR_eq_elem]; exact Submodule.subset_span ⟨i, rfl⟩
  rw [span_eq_integralClosure C B mc hmax] at h
  exact h

/-- **B2.2**: for `g ∈ J`, `κ_Q(g)·(1 − ε₀(0)) = 0` (given `χ_A(ε₀(0)) = 1`, `chi_zeta_eps`). -/
theorem kappaQ_mul_sub_eps (a : List ℚ) (hPA : checkPtA C.n mc xA a = true)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a) (hD : (discB C.n mc).eval xA ≠ 0)
    (e : TabAlg (tabQ R σ hA xA)) (hchi : chiQ R σ hA xA a hPA e = 1) (g : Risch.GC.K.OC C)
    (hg : ∀ P : HeightOneSpectrum (Risch.GC.K.OC C),
      algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ P.asIdeal → P ≠ vA → g ∈ P.asIdeal) :
    kappaQ R σ hA xA g * (1 - e) = 0 := by
  classical
  have : IsArtinianRing (TabAlg (tabQ R σ hA xA)) := IsArtinianRing.of_finite ℚ_[R.p] _
  have hdet : (TabAlg.trMat (tabQ R σ hA xA)).det ≠ 0 := by
    rw [trMat_tabQ_det R σ hA xA]; exact (map_ne_zero σ).2 hD
  refine TabAlg.eq_zero_of_isNilpotent hdet _ ?_
  set z := kappaQ R σ hA xA g * (1 - e)
  have hx0 : algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (X - Polynomial.C xA) ≠ 0 := by
    intro h0
    have := congrArg (fun w : Risch.GC.K.OC C => (w : FF C)) h0
    simp only [ZeroMemClass.coe_zero] at this
    change algebraMap (Polynomial ℚ) (FF C) (X - Polynomial.C xA) = 0 at this
    exact X_sub_C_ne_zero xA ((map_eq_zero_iff _ (Risch.GC.KR.algebraMap_injective C)).1 this)
  have hjac : z ∈ (⊥ : Ideal (TabAlg (tabQ R σ hA xA))).jacobson := by
    rw [Ideal.jacobson, Submodule.mem_sInf]
    rintro M ⟨-, hM⟩
    set P := Ideal.comap (kappaQ R σ hA xA) M
    have hPp : P.IsPrime := by have := hM.isPrime; exact Ideal.comap_isPrime (kappaQ R σ hA xA) M
    have hxP : algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ P := by
      rw [Ideal.mem_comap, kappaQ_algebraMap]
      simp [evQ]
    have hP0 : P ≠ ⊥ := fun h => hx0 (by rw [h] at hxP; exact (Submodule.mem_bot _).1 hxP)
    set Pv : HeightOneSpectrum (Risch.GC.K.OC C) := ⟨P, hPp, hP0⟩
    by_cases hPv : Pv = vA
    · -- `1 − e ∈ M`
      have hbi : ∀ i, TabAlg.basis i - algebraMap ℚ_[R.p] (TabAlg (tabQ R σ hA xA)) (σ (a.getD i 0)) ∈ M := by
        intro i
        set zi : Risch.GC.K.OC C := ⟨B.elemR C i, elemR_mem_OC hA i⟩ -
          algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (Polynomial.C (a.getD i 0))
        have hzi : (zi : FF C) = B.elemR C i - algebraMap ℚ (FF C) (a.getD i 0) := by
          simp only [zi, Subalgebra.coe_sub]
          congr 1
          rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (FF C)]; rfl
        have hmem : zi ∈ P := by
          have := hvA.2 i zi hzi
          rw [← hPv] at this; exact this
        rw [Ideal.mem_comap, kappaQ_sub_const R σ hA xA i _ hzi] at hmem
        exact hmem
      have hsub := sub_chiQ R σ hA xA a hPA e
      rw [hchi, map_one] at hsub
      have he1 : e - 1 ∈ M := by
        rw [hsub]
        exact Submodule.sum_mem _ fun i _ => by
          rw [Algebra.smul_def]; exact Ideal.mul_mem_left M _ (hbi i)
      have : 1 - e ∈ M := by rw [← neg_sub]; exact M.neg_mem he1
      exact Ideal.mul_mem_left M _ this
    · have : g ∈ P := hg Pv hxP hPv
      exact Ideal.mul_mem_right _ M (Ideal.mem_comap.1 this)
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := TabAlg (tabQ R σ hA xA))
  refine ⟨k, ?_⟩
  have := Ideal.pow_mem_pow hjac k
  rw [hk] at this
  exact (Submodule.mem_bot _).1 this

include hR in
/-- **`χ_A(ε₀(0)) = 1`** (B1.5's argument): an idempotent of `ℚ_p` whose `ℤ_p`-form reduces to `Ā(ε̄) = 1`. -/
theorem chi_zeta_eps (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (ε : List (ZMod R.p)) (hT : checkTube R C.n mc xA a ε = true) (ε₀ : TabAlg (tabZp hA hgood σ xA hxA))
    (hidem : ε₀ * ε₀ = ε₀) (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hA hgood xA hxA ε) :
    chiQ R σ hA xA a hPA (zetaF R σ hA hgood xA hxA ε₀) = 1 := by
  set v := chiQ R σ hA xA a hPA (zetaF R σ hA hgood xA hxA ε₀)
  have hv : v * v = v := by simp only [v, ← map_mul, hidem]
  set w : ℤ_[R.p] := ∑ i, PowerSeries.constantCoeff (R := ℤ_[R.p]) (TabAlg.coord ε₀ i) * Risch.AlgC.M4.toZp (σ (a.getD i 0))
  have hvw : v = zq w := by
    rw [show v = ∑ i, zq (PowerSeries.constantCoeff (R := ℤ_[R.p]) (TabAlg.coord ε₀ i)) * σ (a.getD i 0) from rfl,
      map_sum zq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show zq (PowerSeries.constantCoeff (R := ℤ_[R.p]) (TabAlg.coord ε₀ i) *
        Risch.AlgC.M4.toZp (σ (a.getD i 0))) = zq (PowerSeries.constantCoeff (R := ℤ_[R.p]) (TabAlg.coord ε₀ i)) *
          zq (Risch.AlgC.M4.toZp (σ (a.getD i 0))) from map_mul zq _ _]
    rw [show zq (Risch.AlgC.M4.toZp (σ (a.getD i 0))) = σ (a.getD i 0) from Risch.AlgC.M4.toZp_coe _ (ha i)]
  -- `Ā(ε̄) = 1`
  obtain ⟨hε, hε0, hw⟩ := tube_of_check R σ hR hA hgood xA hxA a ε hT
  have hc := rank_one_of_basis R σ hA hgood xA hxA a _ hw (ofL R σ hA hgood xA hxA ε)
  rw [hε] at hc
  have hc1 : (∑ i, TabAlg.coord (ofL R σ hA hgood xA hxA ε) i * R.res (a.getD i 0)) = 1 := by
    have h0 : ((∑ i, TabAlg.coord (ofL R σ hA hgood xA hxA ε) i * R.res (a.getD i 0)) - 1) •
        ofL R σ hA hgood xA hxA ε = 0 := by
      rw [sub_smul, ← hc, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hε0)
  have hw1 : PadicInt.toZMod w = 1 := by
    rw [← hc1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hci := congrArg (fun u => TabAlg.coord u i) hred
    simp only [TabAlg.coord_map] at hci
    rw [map_mul, Risch.AlgC.M4.toZMod_toZp R σ hR _ (ha i)]
    exact congrArg (· * R.res (a.getD i 0)) hci
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 hv).resolve_left fun h0 => ?_
  have hw0 : w = 0 := PadicInt.ext (show zq w = zq 0 by rw [← hvw, h0, map_zero])
  rw [hw0, map_zero] at hw1
  exact zero_ne_one hw1

end Fibre0

end Risch.GC.C5b

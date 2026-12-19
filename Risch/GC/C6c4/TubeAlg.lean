import Risch.GC.C6c4.Defs
import Risch.GC.C5b.TabTr
import Risch.GC.C6.C5b.InstA
import Risch.GC.C6.C5b.BJ

/-!
# ADR 0065 C6c-4, helpers for S2–S3 (`epsC_tube`, `sepC_of_tube`): the trace-form argument

* Generic, over a table algebra `A` over a field `F`: if the trace form `T` is nondegenerate, `χ` a character of the
  table (`χ_z = 1`, `χᵢχⱼ = Σₖ Tᵢⱼₖχₖ`) and `T·e = χ`, then `e` is a nonzero idempotent with `wᵢe = χᵢe`
  (`tube_of_trace`); conversely, any such tube has `κ(e) = Σ eᵢχᵢ = 1` (`kap_eq_one_of_tube`).
* At a degree-one prime: `R.res` on `σ`-integral elements commutes with determinants (`res_det`), so
  `det trRed = res D(x_A)` (`det_trRed`), and `trRed` is the trace form of C5b's reduced fibre `tabFib`
  (`trMat_tabFib`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Risch.GC.C5b Risch.GC.C5b.TabAlg Matrix

namespace Risch.GC.C6c.Srch.Tube

/-! ## Generic: the trace-form argument in a table algebra over a field -/

section Generic

variable {F : Type*} [Field F] {n : ℕ} {𝒯 : Table F n}

/-- `κ(u) = Σᵢ uᵢχᵢ`, the linear extension of `χ`. -/
def kap (χ : Fin n → F) (u : TabAlg 𝒯) : F := ∑ i, coord u i * χ i

theorem kap_sub (χ : Fin n → F) (u v : TabAlg 𝒯) : kap χ (u - v) = kap χ u - kap χ v := by
  simp only [kap, coord_sub, sub_mul, Finset.sum_sub_distrib]

theorem kap_smul (χ : Fin n → F) (r : F) (u : TabAlg 𝒯) : kap χ (r • u) = r * kap χ u := by
  simp only [kap, coord_smul, Finset.mul_sum, mul_assoc]

theorem kap_zero (χ : Fin n → F) : kap χ (0 : TabAlg 𝒯) = 0 := by simp [kap]

theorem kap_basis (χ : Fin n → F) (i : Fin n) : kap χ (basis i : TabAlg 𝒯) = χ i := by
  classical
  simp [kap, coord_basis]

theorem kap_one (χ : Fin n → F) (hz : χ 𝒯.z = 1) : kap χ (1 : TabAlg 𝒯) = 1 := by
  classical
  simp [kap, coord_one, hz]

theorem kap_mul (χ : Fin n → F) (hχm : ∀ i j, χ i * χ j = ∑ k, 𝒯.T i j k * χ k) (u v : TabAlg 𝒯) :
    kap χ (u * v) = kap χ u * kap χ v := by
  simp only [kap, coord_mul, Finset.sum_mul, Finset.mul_sum]
  have h : ∀ i j, coord u i * χ i * (coord v j * χ j) = ∑ k, coord u i * coord v j * 𝒯.T i j k * χ k :=
    fun i j => by
      rw [show coord u i * χ i * (coord v j * χ j) = coord u i * coord v j * (χ i * χ j) by ring, hχm,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h]
  calc _ = ∑ k, ∑ j, ∑ i, coord u i * coord v j * 𝒯.T i j k * χ k :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, coord u i * coord v j * 𝒯.T i j k * χ k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- `Tr(u·w) = Σⱼ uⱼ·(T·w)ⱼ`. -/
theorem tr_mul_eq (u w : TabAlg 𝒯) : tr (u * w) = ∑ j, coord u j * (trMat 𝒯 *ᵥ coord w) j := by
  rw [tr_mul]
  simp only [tr, trace_mul_basis, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The tube from the trace form** (S2's linear algebra). -/
theorem tube_of_trace (χ : Fin n → F) (hχz : χ 𝒯.z = 1) (hχm : ∀ i j, χ i * χ j = ∑ k, 𝒯.T i j k * χ k)
    (e : Fin n → F) (hdet : (trMat 𝒯).det ≠ 0) (he : trMat 𝒯 *ᵥ e = χ) :
    (ofCoord e : TabAlg 𝒯) * ofCoord e = ofCoord e ∧ (ofCoord e : TabAlg 𝒯) ≠ 0 ∧
      ∀ i, basis i * (ofCoord e : TabAlg 𝒯) = χ i • ofCoord e := by
  classical
  set E : TabAlg 𝒯 := ofCoord e with hEdef
  have htrE : ∀ u, tr (u * E) = kap χ u := fun u => by
    rw [tr_mul_eq, hEdef, coord_ofCoord, he]; rfl
  have hnd : ∀ v : TabAlg 𝒯, (∀ j, tr (basis j * v) = 0) → v = 0 := by
    intro v hv
    have hz : trMat 𝒯 *ᵥ coord v = 0 := by
      funext j
      have := hv j
      rw [tr_mul_eq] at this
      simpa [coord_basis] using this
    exact TabAlg.ext fun m => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hz) m
  have hrk : ∀ u, u * E = kap χ u • E := by
    intro u
    refine sub_eq_zero.1 (hnd _ fun j => ?_)
    rw [mul_sub, tr_sub, ← mul_assoc, htrE, mul_smul_comm, tr_smul, htrE, kap_mul χ hχm, mul_comm (kap χ _)]
    ring
  have hκE : kap χ E = 1 := by
    have h1 : tr E = 1 := by rw [← one_mul E, htrE, kap_one χ hχz]
    have h2 : tr E = kap χ E := by
      rw [tr, Matrix.trace]
      simp only [Matrix.diag, ← coord_mul_basis, mul_comm E, hrk, coord_smul, kap_basis]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [← h2, h1]
  refine ⟨by rw [hrk, hκE, one_smul], fun h0 => ?_, fun i => by rw [hrk, kap_basis]⟩
  rw [h0, kap_zero] at hκE
  exact zero_ne_one hκE

/-- **Any rank-one tube has `κ(ε) = 1`** (S3: `θ̄(Ā) = −κ(ε̄) = −1`). -/
theorem kap_eq_one_of_tube (χ : Fin n → F) (E : TabAlg 𝒯) (hE : E * E = E) (hE0 : E ≠ 0)
    (hw : ∀ i, basis i * E = χ i • E) : kap χ E = 1 := by
  have hs : (∑ i, coord E i • (basis i : TabAlg 𝒯)) = E := by
    simpa only [basis_repr] using basis.sum_repr E
  have hEE : E * E = kap χ E • E := by
    calc E * E = (∑ i, coord E i • (basis i : TabAlg 𝒯)) * E := by rw [hs]
      _ = kap χ E • E := by
        rw [Finset.sum_mul, kap, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc, hw i, smul_smul]
  rw [hE] at hEE
  by_contra hne
  apply hE0
  refine TabAlg.ext fun m => ?_
  have := congrArg (fun v => coord v m) hEE
  simp only [coord_smul] at this
  have h' : (1 - kap χ E) * coord E m = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
  rcases mul_eq_zero.1 h' with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · simpa using h

end Generic

/-! ## Lists of a fixed length -/

theorem list_ext_fin {α : Type*} {n : ℕ} {l l' : List α} (d : α) (h1 : l.length = n) (h2 : l'.length = n)
    (h : ∀ k : Fin n, l.getD k d = l'.getD k d) : l = l' :=
  List.ext_getElem (h1.trans h2.symm) fun k hk hk' => by
    have := h ⟨k, h1 ▸ hk⟩
    rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at this

/-! ## Reduction at a degree-one prime -/

section Prime

open CompPoly Risch.GC Risch.GC.C5b.OverK

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
  (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)

include hR

theorem res_one' : R.res 1 = 1 := by
  rw [res_eq_resHom R σ hR 1 (by simp)]
  exact map_one (resHom R σ)

theorem res_mul' {x y : K} (hx : ‖σ x‖ ≤ 1) (hy : ‖σ y‖ ≤ 1) : R.res (x * y) = R.res x * R.res y := by
  have hxy : ‖σ (x * y)‖ ≤ 1 := (mem_zpSub R σ).1 ((zpSub R σ).mul_mem ((mem_zpSub R σ).2 hx) ((mem_zpSub R σ).2 hy))
  rw [res_eq_resHom R σ hR _ hxy, res_eq_resHom R σ hR _ hx, res_eq_resHom R σ hR _ hy, ← map_mul]; rfl

theorem res_sub' {x y : K} (hx : ‖σ x‖ ≤ 1) (hy : ‖σ y‖ ≤ 1) : R.res (x - y) = R.res x - R.res y := by
  have hxy : ‖σ (x - y)‖ ≤ 1 := (mem_zpSub R σ).1 ((zpSub R σ).sub_mem ((mem_zpSub R σ).2 hx) ((mem_zpSub R σ).2 hy))
  rw [res_eq_resHom R σ hR _ hxy, res_eq_resHom R σ hR _ hx, res_eq_resHom R σ hR _ hy, ← map_sub]; rfl

theorem res_neg' {x : K} (hx : ‖σ x‖ ≤ 1) : R.res (-x) = -R.res x := by
  have hx' : ‖σ (-x)‖ ≤ 1 := by rwa [map_neg, norm_neg]
  rw [res_eq_resHom R σ hR _ hx', res_eq_resHom R σ hR _ hx, ← map_neg]; rfl

theorem res_sum' {m : ℕ} (g : Fin m → K) (hg : ∀ i, ‖σ (g i)‖ ≤ 1) : R.res (∑ i, g i) = ∑ i, R.res (g i) := by
  have := res_sum_mul R σ hR (fun _ => (1 : K)) g (fun _ => by simp) hg
  simp only [one_mul, res_one' R σ hR] at this
  exact this

omit hR in
theorem norm_natCast_le (m : ℕ) : ‖σ (m : K)‖ ≤ 1 := (mem_zpSub R σ).1 (natCast_mem _ m)

omit hR in
theorem norm_liftZ (z : ZMod R.p) : ‖σ (liftZ R z)‖ ≤ 1 := norm_natCast_le R σ _

theorem res_liftZ (z : ZMod R.p) : R.res (liftZ R z) = z := by
  rw [res_eq_resHom R σ hR _ (norm_liftZ R σ z)]
  have : (⟨liftZ R z, (mem_zpSub R σ).2 (norm_liftZ R σ z)⟩ : zpSub R σ) = ((z.val : ℕ) : zpSub R σ) :=
    Subtype.ext (by show ((z.val : ℕ) : K) = (((z.val : ℕ) : zpSub R σ) : K); norm_cast)
  rw [this, map_natCast, ZMod.natCast_zmod_val]

/-- **`res` commutes with `det`** on `σ`-integral matrices. -/
theorem res_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, ‖σ (M i j)‖ ≤ 1) :
    ‖σ M.det‖ ≤ 1 ∧ R.res M.det = (M.map R.res).det := by
  set N : Matrix ι ι (zpSub R σ) := fun i j => ⟨M i j, (mem_zpSub R σ).2 (hM i j)⟩
  have hN : (zpSub R σ).subtype.mapMatrix N = M := by ext i j; rfl
  have hdet : M.det = ((N.det : zpSub R σ) : K) := by
    conv_lhs => rw [← hN]
    rw [← RingHom.map_det]; rfl
  have hn : ‖σ M.det‖ ≤ 1 := by rw [hdet]; exact (mem_zpSub R σ).1 (N.det).2
  refine ⟨hn, ?_⟩
  rw [res_eq_resHom R σ hR _ hn]
  have : (⟨M.det, (mem_zpSub R σ).2 hn⟩ : zpSub R σ) = N.det := Subtype.ext hdet
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, res_eq_resHom R σ hR _ (hM i j)]

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

omit [Fact (Irreducible C.toPolyK)] in
include hgood hxA in
theorem norm_m3_eval (i j k : ℕ) : ‖σ ((m3 mc i j k).eval xA)‖ ≤ 1 := by
  rw [CPolynomial.eval_toPoly]
  exact norm_eval_le R σ _ (fun l => table_norm R hR hgood i j k l) xA hxA

include hgood hxA in
theorem trRed_eq_sum (i j : Fin C.n) :
    ‖σ ((mget (trMK mc C.n) i j).eval xA)‖ ≤ 1 ∧
    trRed R C.n mc xA i j = ∑ k : Fin C.n, R.res ((m3 mc i j k).eval xA) *
      ∑ m : Fin C.n, R.res ((m3 mc k m m).eval xA) := by
  have hev : (mget (trMK mc C.n) i j).eval xA =
      ∑ k : Fin C.n, (m3 mc i j k).eval xA * ∑ m : Fin C.n, (m3 mc k m m).eval xA := by
    rw [CPolynomial.eval_toPoly, show tp (mget (trMK mc C.n) i j) = Risch.GC.K.toMat (trMK mc C.n) C.n i j from rfl,
      Risch.GC.C5b.OverK.toMat_trM_apply, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, CPolynomial.eval_toPoly]
  have hin : ∀ k : Fin C.n, ‖σ (∑ m : Fin C.n, (m3 mc k m m).eval xA)‖ ≤ 1 := fun k =>
    (mem_zpSub R σ).1 (Subring.sum_mem _ fun m _ => (mem_zpSub R σ).2 (norm_m3_eval R σ hR hgood xA hxA _ _ _))
  refine ⟨?_, ?_⟩
  · rw [hev]
    exact (mem_zpSub R σ).1 (Subring.sum_mem _ fun k _ => (zpSub R σ).mul_mem
      ((mem_zpSub R σ).2 (norm_m3_eval R σ hR hgood xA hxA _ _ _)) ((mem_zpSub R σ).2 (hin k)))
  · show R.res ((mget (trMK mc C.n) i j).eval xA) = _
    rw [hev, res_sum_mul R σ hR _ _ (fun k => norm_m3_eval R σ hR hgood xA hxA _ _ _) hin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [res_sum' R σ hR _ fun m => norm_m3_eval R σ hR hgood xA hxA _ _ _]

include hgood hxA in
/-- **`det T̄ = res D(x_A)`.** -/
theorem det_trRed : (trRed R C.n mc xA).det = R.res ((discBK C.n mc).eval xA) := by
  set Mk : Matrix (Fin C.n) (Fin C.n) K :=
    (Polynomial.evalRingHom xA).mapMatrix (Risch.GC.K.toMat (trMK mc C.n) C.n) with hMk
  have hMk' : ∀ i j, Mk i j = (mget (trMK mc C.n) i j).eval xA := fun i j => by
    rw [CPolynomial.eval_toPoly]; rfl
  have h1 : (discBK C.n mc).eval xA = Mk.det := by
    rw [CPolynomial.eval_toPoly, discBK, Risch.GC.K.toPoly_mdet, hMk, ← RingHom.map_det]; rfl
  obtain ⟨-, h2⟩ := res_det R σ hR Mk fun i j => by
    rw [hMk']; exact (trRed_eq_sum R σ hR hgood xA hxA i j).1
  rw [h1, h2]
  congr 1
  ext i j
  rw [Matrix.map_apply, hMk']; rfl

include hgood hxA in
/-- **`T̄` is the trace form of C5b's reduced fibre.** -/
theorem trMat_tabFib : TabAlg.trMat (tabFib R σ hR hA hgood xA hxA) = trRed R C.n mc xA := by
  ext j k
  rw [TabAlg.trMat, Matrix.of_apply, (trRed_eq_sum R σ hR hgood xA hxA j k).2]
  simp only [tabFib_T R σ hR hA hgood xA hxA]

include hA hgood hxA in
/-- **`checkTubeK` from the fibre** (the converse of C5b's `tube_of_check`). -/
theorem check_of_tube (a : List K) (ε : List (ZMod R.p)) (hlen : ε.length = C.n)
    (hsq : Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA ε * Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA ε = Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA ε)
    (h0 : Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA ε ≠ 0)
    (hw : ∀ i : Fin C.n, TabAlg.basis i * Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA ε =
      R.res (a.getD i 0) • Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA ε) :
    checkTubeK R C.n mc xA a ε = true := by
  simp only [checkTubeK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.any_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hlen, ?_⟩, ?_⟩, fun i hi => ?_⟩
  · by_contra hne
    push Not at hne
    apply h0
    refine TabAlg.ext fun k => ?_
    show ε.getD k 0 = 0
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hne _ (List.getElem_mem _)
  · refine list_ext_fin 0 (by simp [fibMulK]) hlen fun k => ?_
    rw [fibMul_getD R σ hR hA hgood xA hxA, hsq]; rfl
  · refine list_ext_fin (n := C.n) 0 (by simp [fibMulK]) (by simp [hlen]) fun k => ?_
    rw [fibMul_getD R σ hR hA hgood xA hxA, ofL_fibE R σ hR hA hgood xA hxA ⟨i, hi⟩, hw, TabAlg.coord_smul]
    have hk : k.1 < ε.length := by rw [hlen]; exact k.2
    show R.res (a.getD i 0) * ε.getD k 0 = (ε.map (R.res (a.getD i 0) * ·)).getD k 0
    rw [List.getD_eq_getElem (ε.map _) _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem ε _ hk]

end Prime

end Risch.GC.C6c.Srch.Tube

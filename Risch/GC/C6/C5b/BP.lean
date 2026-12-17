import Risch.GC.C6.C5b.BJ3
import Risch.AlgC.M4.TubeCount
import Risch.AlgC.M4.B2

/-!
# ADR 0065 C5b-2, amendment B, shared lemma B-P (B3.1–B3.4): the points of `E` lie in A's tube

For a ring homomorphism `χ : O → ℂ_p` (a geometric point) with `χ(x) = x_A + t₀`, `|t₀| < 1`:
* `χ̂ : Ô → ℂ_p`, `u ↦ Σᵢ uᵢ(t₀)·χ(wᵢ)`, is a ring homomorphism extending `χ` (B3.2);
* `|χ(wᵢ)| ≤ 1` (Cayley–Hamilton in `Ô`, `χ̂` of it), so `χ̂` maps `(p, t)`-multiples into the open disc;
* the separator forces `χ̂(ε₀) = 1`, so `χ(g) = ι₀(ĝ)(t₀)` (B3.3).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

section Ev

variable {p : ℕ} [Fact p.Prime]

/-- Evaluation of `ℤ_p⟦t⟧` at `t₀`, `|t₀| < 1`. -/
noncomputable def evAt (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) : PowerSeries ℤ_[p] →+* ℂ_[p] :=
  PowerSeries.constantCoeff.comp (Risch.AlgC.M4.recentreHom t₀ ht)

theorem evAt_coe (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (q : ℤ_[p][X]) :
    evAt t₀ ht (q : PowerSeries ℤ_[p]) = (q.map Risch.AlgC.M4.jz).eval t₀ := by
  rw [evAt, RingHom.comp_apply]
  change PowerSeries.constantCoeff (Risch.AlgC.M4.recentre t₀ _) = _
  rw [Risch.AlgC.M4.recentre_coe, Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add,
    eval_X, eval_C, zero_add]

theorem norm_evAt_le (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f : PowerSeries ℤ_[p]) : ‖evAt t₀ ht f‖ ≤ 1 :=
  Risch.AlgC.M4.norm_cc_recentre_le t₀ ht f

theorem norm_evAt_lt (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f : PowerSeries ℤ_[p]) (hf : Risch.AlgC.M4.redPS f = 0) :
    ‖evAt t₀ ht f‖ < 1 := by
  have h1 := Risch.AlgC.M4.norm_cc_recentre_sub_le t₀ ht f
  have h2 : ‖Risch.AlgC.M4.jz (PowerSeries.constantCoeff f)‖ < 1 := by
    rw [Risch.AlgC.M4.jz, RingHom.comp_apply, norm_algebraMap']
    have hm : PowerSeries.constantCoeff f ∈ RingHom.ker (PadicInt.toZMod (p := p)) := hf
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hm
    exact hm
  have : evAt t₀ ht f = (evAt t₀ ht f - Risch.AlgC.M4.jz (PowerSeries.constantCoeff f)) +
      Risch.AlgC.M4.jz (PowerSeries.constantCoeff f) := by ring
  rw [this]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h1.trans_lt ht) h2)

end Ev

section Point

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)
  (χ : Risch.GC.K.OC C →+* ℂ_[R.p]) [hχK : Fact (χ.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ)] (t₀ : ℂ_[R.p]) (ht : ‖t₀‖ < 1)
  (hχx : χ (algebraMap (Polynomial K) (Risch.GC.K.OC C) X) = Risch.AlgC.M4.embC σ xA + t₀)

/-- C1's basis vectors in `O`. -/
noncomputable def wO (i : Fin C.n) : Risch.GC.K.OC C := ⟨B.elemR C i, elemR_mem_OC hA i⟩

include hχx in
/-- `χ` on `K[x]` is evaluation at `χ(x) = x_A + t₀`. -/
theorem chi_algebraMap (c : Polynomial K) :
    χ (algebraMap (Polynomial K) (Risch.GC.K.OC C) c) = (c.map (Risch.AlgC.M4.embC σ)).eval
      (Risch.AlgC.M4.embC σ xA + t₀) := by
  have h : χ.comp (algebraMap (Polynomial K) (Risch.GC.K.OC C)) =
      (Polynomial.evalRingHom (Risch.AlgC.M4.embC σ xA + t₀)).comp
        (Polynomial.mapRingHom (Risch.AlgC.M4.embC σ)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · -- over `K`, `χ` restricted to `K` is `embC σ` by `hχK` (over `ℚ` this was `Subsingleton (ℚ →+* ℂ_p)`)
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.eval_C]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact congrFun (congrArg DFunLike.coe hχK.out) a
    · simp [hχx]
  exact congrFun (congrArg DFunLike.coe h) c

include hxA in
/-- `c(x_A + t)` at `t₀` is `c(x_A + t₀)`. -/
theorem evAt_shiftZp (c : Polynomial K) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) :
    evAt t₀ ht (shiftZp σ xA c) = (c.map (Risch.AlgC.M4.embC σ)).eval (Risch.AlgC.M4.embC σ xA + t₀) := by
  rw [shiftZp, evAt_coe, Polynomial.map_comp, eval_comp]
  have hmap : (polyZp σ c).map Risch.AlgC.M4.jz = c.map (Risch.AlgC.M4.embC σ) := by
    ext j
    rw [coeff_map, coeff_polyZp, coeff_map, Risch.AlgC.M4.jz_toZp σ _ (hc j)]
  rw [hmap]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C,
    Risch.AlgC.M4.jz_toZp σ _ hxA]
  ring_nf

theorem wO_mul (i j : Fin C.n) :
    wO hA i * wO hA j = ∑ m : Fin C.n, algebraMap (Polynomial K) (Risch.GC.K.OC C) (tp (m3 mc i j m)) * wO hA m := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
  change B.elemR C i * B.elemR C j = _
  rw [elemR_mul hA]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def]; rfl

theorem wO_zero : wO hA ⟨0, n_pos_of_accept hA⟩ = 1 := Subtype.ext (elemR_zero hA)

set_option synthInstance.maxHeartbeats 200000 in
include hR hχx hxA hgood in
theorem chi_table (i j : Fin C.n) :
    ∑ m, evAt t₀ ht ((tabZp hA hgood σ hR xA hxA).T i j m) * χ (wO hA m) = χ (wO hA i) * χ (wO hA j) := by
  rw [← RingHom.map_mul, wO_mul hA, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [RingHom.map_mul, chi_algebraMap R σ xA χ t₀ hχx]
  congr 1
  exact evAt_shiftZp R σ xA hxA t₀ ht _ fun l => (table_norm R hR hgood i j m l)

/-- **`χ̂ : Ô → ℂ_p`**, `u ↦ Σᵢ uᵢ(t₀)·χ(wᵢ)` (B3.2). -/
noncomputable def chiHat : TabAlg (tabZp hA hgood σ hR xA hxA) →+* ℂ_[R.p] where
  toFun u := ∑ i, evAt t₀ ht (TabAlg.coord u i) * χ (wO hA i)
  map_one' := by
    rw [Finset.sum_eq_single ⟨0, n_pos_of_accept hA⟩ (fun i _ hi => by
        rw [TabAlg.coord_one, show (tabZp hA hgood σ hR xA hxA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, if_neg hi,
          map_zero, zero_mul]) (by simp)]
    rw [TabAlg.coord_one, show (tabZp hA hgood σ hR xA hxA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, if_pos rfl, map_one,
      one_mul, wO_zero, map_one]
  map_mul' u v := by
    simp only [TabAlg.coord_mul, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := chi_table R σ hR hA hgood xA hxA χ t₀ ht hχx i j
    calc ∑ m, evAt t₀ ht (TabAlg.coord u i) * evAt t₀ ht (TabAlg.coord v j) *
          evAt t₀ ht ((tabZp hA hgood σ hR xA hxA).T i j m) * χ (wO hA m)
        = evAt t₀ ht (TabAlg.coord u i) * evAt t₀ ht (TabAlg.coord v j) *
            ∑ m, evAt t₀ ht ((tabZp hA hgood σ hR xA hxA).T i j m) * χ (wO hA m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by rw [this]; ring
  map_zero' := by simp
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]

theorem chiHat_smul (r : PowerSeries ℤ_[R.p]) (u : TabAlg (tabZp hA hgood σ hR xA hxA)) :
    chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx (r • u) = evAt t₀ ht r * chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx u := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  show ∑ i, evAt t₀ ht (TabAlg.coord (algebraMap _ (TabAlg (tabZp hA hgood σ hR xA hxA)) r) i) * χ (wO hA i) = _
  rw [Finset.sum_eq_single ⟨0, n_pos_of_accept hA⟩ (fun i _ hi => by
      rw [Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul, TabAlg.coord_one,
        show (tabZp hA hgood σ hR xA hxA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, if_neg hi, mul_zero, map_zero,
        zero_mul]) (by simp)]
  rw [Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul, TabAlg.coord_one,
    show (tabZp hA hgood σ hR xA hxA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, if_pos rfl, mul_one, wO_zero, map_one,
    mul_one]

theorem chiHat_basis (i : Fin C.n) : chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx (TabAlg.basis i) = χ (wO hA i) := by
  show ∑ j, evAt t₀ ht (TabAlg.coord (TabAlg.basis i : TabAlg (tabZp hA hgood σ hR xA hxA)) j) * χ (wO hA j) = _
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [TabAlg.coord_basis, if_neg hj, map_zero, zero_mul]) (by simp),
    TabAlg.coord_basis, if_pos rfl, map_one, one_mul]

set_option synthInstance.maxHeartbeats 200000 in
/-- `χ̂(ĝ) = χ(g)` for `g = Σ bᵢwᵢ` with `p`-integral `bᵢ`. -/
theorem chiHat_psiHat (g : Risch.GC.K.OC C) (b : Fin C.n → Polynomial K) (hb : InBK C B (g : FF C) b)
    (hbint : ∀ i j, ‖σ ((b i).coeff j)‖ ≤ 1) :
    chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx (psiHat hA hgood σ hR xA hxA b) = χ g := by
  have hg : g = ∑ i, algebraMap (Polynomial K) (Risch.GC.K.OC C) (b i) * wO hA i := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  show ∑ i, evAt t₀ ht (shiftZp σ xA (b i)) * χ (wO hA i) = χ g
  rw [hg, map_sum χ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul χ, chi_algebraMap R σ xA χ t₀ hχx]
  congr 1
  exact evAt_shiftZp R σ xA hxA t₀ ht _ (hbint i)

include hR hgood hxA ht hχx in
/-- **`|χ(wᵢ)| ≤ 1`**: `χ(wᵢ)` is a root of the monic `χ_{wᵢ}(t₀)` (Cayley–Hamilton in `Ô`). -/
theorem norm_chi_wO_le (i : Fin C.n) : ‖χ (wO hA i)‖ ≤ 1 := by
  set u : TabAlg (tabZp hA hgood σ hR xA hxA) := TabAlg.basis i
  set P := (TabAlg.mulMat u).charpoly
  have hCH := congrArg (chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx) (TabAlg.aeval_charpoly u)
  rw [map_zero, aeval_def, hom_eval₂] at hCH
  have hcomp : (chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx).comp (algebraMap _ (TabAlg (tabZp hA hgood σ hR xA hxA))) =
      evAt t₀ ht := by
    ext r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, chiHat_smul, map_one, mul_one]
  rw [hcomp, chiHat_basis, ← eval_map] at hCH
  refine Risch.AlgC.M4.norm_le_one_of_root_Cp _ ((Matrix.charpoly_monic _).map _) (fun k => ?_) _ hCH
  rw [coeff_map]; exact norm_evAt_le t₀ ht _

include hR hgood hxA ht hχx in
/-- `χ̂` maps elements `≡ 0 mod (p, t)` into the open disc. -/
theorem norm_chiHat_lt (u : TabAlg (tabZp hA hgood σ hR xA hxA))
    (hu : ∀ m, Risch.AlgC.M4.redPS (TabAlg.coord u m) = 0) : ‖chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx u‖ < 1 := by
  show ‖∑ i, evAt t₀ ht (TabAlg.coord u i) * χ (wO hA i)‖ < 1
  refine Finset.sum_induction _ (fun x : ℂ_[R.p] => ‖x‖ < 1)
    (fun a b ha hb => lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)) (by simp)
    fun i _ => ?_
  rw [norm_mul]
  calc ‖evAt t₀ ht (TabAlg.coord u i)‖ * ‖χ (wO hA i)‖ ≤ ‖evAt t₀ ht (TabAlg.coord u i)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_chi_wO_le R σ hR hA hgood xA hxA χ t₀ ht hχx i) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact norm_evAt_lt t₀ ht _ (hu i)

include hR hgood hxA ht hχx in
theorem norm_chiHat_le (u : TabAlg (tabZp hA hgood σ hR xA hxA)) : ‖chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx u‖ ≤ 1 := by
  show ‖∑ i, evAt t₀ ht (TabAlg.coord u i) * χ (wO hA i)‖ ≤ 1
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (norm_evAt_le t₀ ht _) (norm_nonneg _) (norm_chi_wO_le R σ hR hA hgood xA hxA χ t₀ ht hχx i)

theorem map_algebraMap_redPS (r : PowerSeries ℤ_[R.p]) :
    TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) (algebraMap _ (TabAlg (tabZp hA hgood σ hR xA hxA)) r) =
      algebraMap (ZMod R.p) _ (Risch.AlgC.M4.redPS r) := by
  refine TabAlg.ext fun m => ?_
  rw [TabAlg.coord_map, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul,
    TabAlg.coord_smul, map_mul, TabAlg.coord_one, TabAlg.coord_one,
    show ((tabZp hA hgood σ hR xA hxA).map (Risch.AlgC.M4.redPS (p := R.p))).z = (tabZp hA hgood σ hR xA hxA).z from rfl]
  split_ifs <;> simp

include hR hxA in
theorem norm_thetaA_le (a : List K) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1) (θ : List (Poly K))
    (hθ : ∀ i j, ‖σ ((tp (lget θ i)).coeff j)‖ ≤ 1) : ‖σ (thetaAK C.n xA θ a)‖ ≤ 1 := by
  rw [← mem_zpSub R σ, thetaAK, Risch.GC.list_sum_range]
  refine Subring.sum_mem _ fun i _ => (zpSub R σ).mul_mem ?_ ((mem_zpSub R σ).2 (ha i))
  rw [mem_zpSub, CPolynomial.eval_toPoly]
  exact norm_eval_le R σ _ (hθ i) xA hxA

include hR in
/-- **B3.3**: `χ̂(ε₀) = 1`, from the separator and `|χ(θ) − θ(A)| < 1`. -/
theorem chiHat_eps (a : List K) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1) (ε : List (ZMod R.p)) (θ : List (Poly K))
    (η : List (ZMod R.p)) (hS : checkSepK R C.n mc xA a ε θ η = true) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (hθχ : ‖χ θO - Risch.AlgC.M4.embC σ (thetaAK C.n xA θ a)‖ < 1) :
    chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx ε₀ = 1 := by
  have hθ := theta_int R σ hR (mc := mc) xA a ε θ η hS
  have hTA := norm_thetaA_le R σ hR (C := C) xA hxA a ha θ hθ
  set χh := chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx
  set etaL : TabAlg (tabZp hA hgood σ hR xA hxA) :=
    TabAlg.ofCoord fun i => PowerSeries.C ((η.getD i 0).val : ℤ_[R.p])
  set lamL : PowerSeries ℤ_[R.p] := PowerSeries.C (Risch.AlgC.M4.toZp (σ (thetaAK C.n xA θ a)))
  set u := (thetaHat R σ hR hA hgood xA hxA θ - algebraMap _ _ lamL) * etaL - (1 - ε₀)
  have hetaL : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) etaL = ofL R σ hR hA hgood xA hxA η :=
    TabAlg.ext fun m => redPS_lift _
  have hlam : Risch.AlgC.M4.redPS lamL = R.res (thetaAK C.n xA θ a) := by
    show PadicInt.toZMod (PowerSeries.constantCoeff (PowerSeries.C _)) = _
    rw [PowerSeries.constantCoeff_C, Risch.AlgC.M4.toZMod_toZp R σ hR _ hTA]
  have hu0 : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) u = 0 := by
    rw [map_sub, map_mul, map_sub, map_algebraMap_redPS, hlam, hetaL, map_sub, map_one, hred,
      sep_of_check R σ hR hA hgood xA hxA a ε θ η hS, sub_self]
  have hlt := norm_chiHat_lt R σ hR hA hgood xA hxA χ t₀ ht hχx u fun m => by
    have := congrArg (fun v => TabAlg.coord v m) hu0
    simpa [TabAlg.coord_map] using this
  have hθh : χh (thetaHat R σ hR hA hgood xA hxA θ) = χ θO :=
    chiHat_psiHat R σ hR hA hgood xA hxA χ t₀ ht hχx θO (fun i => tp (lget θ i))
      (by unfold InBK; rw [hθO]; exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm)
      (fun i j => hθ i j)
  have hlamh : χh (algebraMap _ _ lamL) = Risch.AlgC.M4.embC σ (thetaAK C.n xA θ a) := by
    rw [Algebra.algebraMap_eq_smul_one, chiHat_smul, map_one, mul_one,
      show lamL = ((Polynomial.C (Risch.AlgC.M4.toZp (σ (thetaAK C.n xA θ a))) : ℤ_[R.p][X]) : PowerSeries ℤ_[R.p])
        from (Polynomial.coe_C _).symm, evAt_coe, Polynomial.map_C, eval_C, Risch.AlgC.M4.jz_toZp σ _ hTA]
  have hval : χh u = (χ θO - Risch.AlgC.M4.embC σ (thetaAK C.n xA θ a)) * χh etaL - (1 - χh ε₀) := by
    simp only [u, map_sub, map_mul, map_one, hθh, hlamh]
  rw [hval] at hlt
  have hfirst : ‖(χ θO - Risch.AlgC.M4.embC σ (thetaAK C.n xA θ a)) * χh etaL‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (norm_chiHat_le R σ hR hA hgood xA hxA χ t₀ ht hχx etaL)) hθχ
  have h1 : ‖1 - χh ε₀‖ < 1 := by
    have : 1 - χh ε₀ = (χ θO - Risch.AlgC.M4.embC σ (thetaAK C.n xA θ a)) * χh etaL -
        ((χ θO - Risch.AlgC.M4.embC σ (thetaAK C.n xA θ a)) * χh etaL - (1 - χh ε₀)) := by ring
    rw [this, sub_eq_add_neg]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hfirst (by rwa [norm_neg]))
  have hid : IsIdempotentElem (χh ε₀) := by
    show χh ε₀ * χh ε₀ = χh ε₀; rw [← map_mul, hidem]
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 hid).resolve_left fun h0 => ?_
  rw [h0, sub_zero, norm_one] at h1
  exact lt_irrefl _ h1

end Point

end Risch.GC.C5b.OverK

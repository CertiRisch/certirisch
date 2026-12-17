import Risch.GC.C6.C5b.Step5
import Risch.GC.C6.C5b.TabTr

/-!
# ADR 0065 C5b-3: Lemma C9, U1 and HC9's differentials

* `ι₀(ε₀) = 1`, and **Lemma C9** with the denominator cleared: `ι₀(vᵢ) = D̂·ε₀ᵢ` (`vᵢ = Σⱼ adj(T)ᵢⱼ ŵⱼ`);
* **U1**: the branch `W` of `taylorCK` over `ℚ⟦s⟧` maps under `σ` to `ι₀(ŵᵢ)` (`χ_W(ε₀)` is an idempotent of
  `ℚ_p⟦s⟧` with constant term `χ_A(ε₀(0)) = 1`);
* so the `σ`-image of `taylorCK`'s row `(i, a)` is `ω_{i,a} = (x_A + s)ᵃ·ε₀ᵢ`, integral, and HC9's left inverse gives the
  rank condition.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

section C9

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

theorem iota_eps_one (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hε0 : ε₀ ≠ 0) (hidem : ε₀ * ε₀ = ε₀)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀) : ι₀ ε₀ = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, TabAlg.coord ε₀ k ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact hε0 (TabAlg.ext fun m => by rw [h m, TabAlg.coord_zero])
  have h := congrArg (fun w => TabAlg.coord w k) ((hι ε₀).symm.trans hidem)
  simp only [TabAlg.coord_smul] at h
  exact mul_right_cancel₀ hk (by rw [h, one_mul])

theorem map_table (i j k : Fin C.n) :
    PowerSeries.map zq ((tabZp hA hgood σ hR xA hxA).T i j k) = evL σ xA (tp (m3 mc i j k)) :=
  shiftZp_map σ xA hxA _ fun l => (table_norm R hR hgood i j k l)

/-- The trace matrix of `Ô`, mapped to `ℚ_p⟦t⟧`, is C1's trace matrix at `x_A + t`. -/
theorem map_trMat :
    (TabAlg.trMat (tabZp hA hgood σ hR xA hxA)).map (PowerSeries.map (zq (p := R.p))) =
      (Risch.GC.K.toMat (trMK mc C.n) C.n).map (evL σ xA) := by
  ext j k
  rw [Matrix.map_apply, Matrix.map_apply, toMat_trM_apply, TabAlg.trMat, Matrix.of_apply]
  simp only [map_sum, map_mul, map_table]

theorem map_det_trMat :
    PowerSeries.map zq (TabAlg.trMat (tabZp hA hgood σ hR xA hxA)).det = evL σ xA (tp (discBK C.n mc)) := by
  rw [discBK, Risch.GC.K.toPoly_mdet, RingHom.map_det, RingHom.map_det]
  congr 1
  exact map_trMat R σ hR hA hgood xA hxA

/-- **Lemma C9** (denominator cleared): `ι₀(vᵢ) = det(T̂)·ε₀ᵢ`. -/
theorem iota_vD (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hε0 : ε₀ ≠ 0) (hidem : ε₀ * ε₀ = ε₀)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀) (i : Fin C.n) :
    ι₀ (TabAlg.vD i) = (TabAlg.trMat (tabZp hA hgood σ hR xA hxA)).det * TabAlg.coord ε₀ i := by
  have h := TabAlg.tr_mul_rankOne ι₀ (fun r v => iota_smul ε₀ hε0 ι₀ hι r v) ε₀ hι (TabAlg.vD i)
  rw [iota_eps_one R σ hR hA hgood xA hxA ε₀ hε0 hidem ι₀ hι, mul_one, TabAlg.tr_vD_mul] at h
  exact h.symm

/-- `σ(c(x_A + s)) = evL c`. -/
theorem map_atA (c : Polynomial K) : PowerSeries.map σ (atAK xA c) = evL σ xA c := by
  have h : (PowerSeries.map σ).comp (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C xA + PowerSeries.X)) =
      evL σ xA := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp [evL]
    · simp [evL, add_comm]
  exact congrArg (fun f : Polynomial K →+* PowerSeries ℚ_[R.p] => f c) h

/-- `A`'s branch over `ℚ⟦s⟧` (the spec of D7's `branchCK`). -/
def BranchSpec (a : List K) (W : Fin C.n → PowerSeries K) : Prop :=
  (∀ i, PowerSeries.constantCoeff (W i) = a.getD i 0) ∧ (∀ h0 : 0 < C.n, W ⟨0, h0⟩ = 1) ∧
    ∀ i j : Fin C.n, W i * W j = ∑ k : Fin C.n, atAK xA (tp (m3 mc i j k)) * W k

/-- The character of `Ô` given by a branch: `u ↦ Σ uᵢ·σ(Wᵢ)`. -/
noncomputable def chiW (a : List K) (W : Fin C.n → PowerSeries K) (hW : BranchSpec xA (C := C) (mc := mc) a W) :
    TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℚ_[R.p] where
  toFun u := ∑ i, PowerSeries.map zq (TabAlg.coord u i) * PowerSeries.map σ (W i)
  map_one' := by
    rw [Finset.sum_eq_single ⟨0, n_pos_of_accept hA⟩ (fun i _ hi => by
        rw [TabAlg.coord_one, show (tabZp hA hgood σ hR xA hxA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, if_neg hi,
          map_zero, zero_mul]) (by simp)]
    rw [TabAlg.coord_one, show (tabZp hA hgood σ hR xA hxA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, if_pos rfl, map_one,
      one_mul, hW.2.1, map_one]
  map_mul' u v := by
    simp only [TabAlg.coord_mul, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have htab : ∑ m, PowerSeries.map zq ((tabZp hA hgood σ hR xA hxA).T i j m) * PowerSeries.map σ (W m) =
        PowerSeries.map σ (W i) * PowerSeries.map σ (W j) := by
      rw [← map_mul, hW.2.2 i j, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_table, map_atA]
    calc ∑ m, PowerSeries.map zq (TabAlg.coord u i) * PowerSeries.map zq (TabAlg.coord v j) *
          PowerSeries.map zq ((tabZp hA hgood σ hR xA hxA).T i j m) * PowerSeries.map σ (W m)
        = PowerSeries.map zq (TabAlg.coord u i) * PowerSeries.map zq (TabAlg.coord v j) *
            ∑ m, PowerSeries.map zq ((tabZp hA hgood σ hR xA hxA).T i j m) * PowerSeries.map σ (W m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by rw [htab]; ring
  map_zero' := by simp
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]

theorem chiW_smul (a : List K) (W : Fin C.n → PowerSeries K) (hW : BranchSpec xA (C := C) (mc := mc) a W)
    (r : PowerSeries ℤ_[R.p]) (u : TabAlg (tabZp hA hgood σ hR xA hxA)) :
    chiW R σ hR hA hgood xA hxA a W hW (r • u) = PowerSeries.map zq r * chiW R σ hR hA hgood xA hxA a W hW u := by
  change ∑ i, PowerSeries.map zq (TabAlg.coord (r • u) i) * PowerSeries.map σ (W i) =
    PowerSeries.map zq r * ∑ i, PowerSeries.map zq (TabAlg.coord u i) * PowerSeries.map σ (W i)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [TabAlg.coord_smul, map_mul, mul_assoc]

include hR in
/-- **U1**: `σ(Wᵢ) = ι₀(ŵᵢ)`. -/
theorem branch_eq_iota (a : List K) (hPA : checkPtAK C.n mc xA a = true) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true) (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA))
    (hidem : ε₀ * ε₀ = ε₀) (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (W : Fin C.n → PowerSeries K) (hW : BranchSpec xA (C := C) (mc := mc) a W) (i : Fin C.n) :
    PowerSeries.map σ (W i) = PowerSeries.map zq (ι₀ (TabAlg.basis i)) := by
  set χW := chiW R σ hR hA hgood xA hxA a W hW
  -- `χ_W(ε₀) = 1`
  have hcc : PowerSeries.constantCoeff (χW ε₀) = 1 := by
    have h1 := chi_zeta_eps R σ hR hA hgood xA hxA a hPA ha ε hT ε₀ hidem hred
    rw [← h1]
    show PowerSeries.constantCoeff (∑ i, PowerSeries.map zq (TabAlg.coord ε₀ i) * PowerSeries.map σ (W i)) =
      ∑ i, TabAlg.coord (zetaF R σ hR hA hgood xA hxA ε₀) i * σ (a.getD i 0)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hW.1 i]
    rfl
  have hχε : χW ε₀ = 1 := by
    have hid : IsIdempotentElem (χW ε₀) := by
      show χW ε₀ * χW ε₀ = χW ε₀; rw [← map_mul, hidem]
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hid with h | h
    · rw [h, map_zero] at hcc; exact absurd hcc zero_ne_one
    · exact h
  have h := congrArg χW (hι (TabAlg.basis i))
  rw [map_mul, hχε, mul_one, chiW_smul, hχε, mul_one] at h
  rw [← h]
  symm
  show ∑ m, PowerSeries.map zq (TabAlg.coord (TabAlg.basis i : TabAlg (tabZp hA hgood σ hR xA hxA)) m) *
    PowerSeries.map σ (W m) = _
  simp only [TabAlg.coord_basis]
  rw [Finset.sum_eq_single i (fun m _ hm => by rw [if_neg hm, map_zero, zero_mul]) (by simp), if_pos rfl, map_one,
    one_mul]

/-- `taylorCK`'s row series. -/
noncomputable def taylorSerK (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (ia : ℕ × ℕ) : PowerSeries K :=
  (PowerSeries.C xA + PowerSeries.X) ^ ia.2 *
    (∑ j : Fin n, if h : ia.1 < n then atAK xA ((Risch.GC.K.toMat (trMK mc n) n).adjugate ⟨ia.1, h⟩ j) *
      branchCK n mc xA a j else 0) * (atAK xA (tp (discBK n mc)))⁻¹

theorem taylorC_eq (n : ℕ) (mc : MaxCert K) (a : List K) (δ : List ℤ) (d : ℕ) :
    taylorCK n mc xA a δ d = (holoIdxC n δ).map fun ia => (List.range d).map fun k =>
      PowerSeries.coeff k (taylorSerK n mc xA a ia) := rfl

theorem mem_holoIdxC {n : ℕ} {δ : List ℤ} {ia : ℕ × ℕ} (h : ia ∈ holoIdxC n δ) :
    ia.1 < n ∧ ia.1 ≠ 0 ∧ ia.2 < (δ.getD ia.1 0 - 1).toNat := by
  simp only [holoIdxC, List.mem_flatMap, List.mem_range] at h
  obtain ⟨i, hi, hmem⟩ := h
  split_ifs at hmem with h0
  · simp at hmem
  · simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨a', ha', rfl⟩ := hmem
    exact ⟨hi, h0, ha'⟩

theorem cc_atA (c : Polynomial K) : PowerSeries.constantCoeff (atAK xA c) = c.eval xA := by
  have h : (PowerSeries.constantCoeff).comp
      (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C xA + PowerSeries.X)) = Polynomial.evalRingHom xA := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_ <;> simp
  exact congrArg (fun f : Polynomial K →+* K => f c) h

/-- `ω_{i,a} = (x_A + s)ᵃ·ε₀ᵢ(s)` on A's disc (Lemma C9). -/
noncomputable def omegaC (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (ia : ℕ × ℕ) : PowerSeries ℚ_[R.p] :=
  PowerSeries.map zq ((PowerSeries.C (Risch.AlgC.M4.toZp (σ xA)) + PowerSeries.X) ^ ia.2 *
    if h : ia.1 < C.n then TabAlg.coord ε₀ ⟨ia.1, h⟩ else 0)

include hR in
/-- **U1 and Lemma C9 together**: the `σ`-image of `taylorCK`'s row `(i, a)` is `ω_{i,a}`. -/
theorem map_taylorSer (a : List K) (hPA : checkPtAK C.n mc xA a = true) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true) (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA))
    (hidem : ε₀ * ε₀ = ε₀) (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (hex : ∃ W, BranchSpec xA (C := C) (mc := mc) a W) (ia : ℕ × ℕ) (hia : ia.1 < C.n) :
    PowerSeries.map σ (taylorSerK C.n mc xA a ia) = omegaC R σ hR hA hgood xA hxA ε₀ ia := by
  classical
  have hε0 := eps_ne_zero R σ hR hA hgood xA hxA a ε hT ε₀ hred
  set i : Fin C.n := ⟨ia.1, hia⟩
  set T := TabAlg.trMat (tabZp hA hgood σ hR xA hxA)
  have hbr : branchCK C.n mc xA a = hex.choose := by
    unfold branchCK; split_ifs with h
    · rfl
    · exact absurd hex h
  have hW := hex.choose_spec
  -- the adjugate
  have hadj : ∀ j, evL σ xA ((Risch.GC.K.toMat (trMK mc C.n) C.n).adjugate i j) =
      PowerSeries.map zq (T.adjugate i j) := fun j => by
    have h1 := RingHom.map_adjugate (evL σ xA) (Risch.GC.K.toMat (trMK mc C.n) C.n)
    have h2 := RingHom.map_adjugate (PowerSeries.map (zq (p := R.p))) T
    have h3 : (evL σ xA).mapMatrix (Risch.GC.K.toMat (trMK mc C.n) C.n) =
        (PowerSeries.map (zq (p := R.p))).mapMatrix T := (map_trMat R σ hR hA hgood xA hxA).symm
    have := congrFun (congrFun (h1.trans (h3 ▸ h2.symm)) i) j
    simpa using this
  -- the sum is `ι₀(vᵢ)`
  have hsum : PowerSeries.map σ (∑ j : Fin C.n, if h : ia.1 < C.n then
      atAK xA ((Risch.GC.K.toMat (trMK mc C.n) C.n).adjugate ⟨ia.1, h⟩ j) * branchCK C.n mc xA a j else 0) =
      evL σ xA (tp (discBK C.n mc)) * PowerSeries.map zq (TabAlg.coord ε₀ i) := by
    simp only [dif_pos hia, map_sum, map_mul, map_atA, hbr]
    rw [← map_det_trMat R σ hR hA hgood xA hxA, ← map_mul, ← iota_vD R σ hR hA hgood xA hxA ε₀ hε0 hidem ι₀ hι i,
      iota_eq_sum ε₀ hε0 ι₀ hι, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [branch_eq_iota R σ hR hA hgood xA hxA a hPA ha ε hT ε₀ hidem hred ι₀ hι _ hW j, map_mul, hadj j]
    rfl
  have hcc : PowerSeries.constantCoeff (atAK xA (tp (discBK C.n mc))) ≠ 0 := by
    rw [cc_atA, ← CPolynomial.eval_toPoly]; exact hD
  have hccL : PowerSeries.constantCoeff (evL σ xA (tp (discBK C.n mc))) ≠ 0 := by
    rw [← map_atA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero σ).2 hcc
  rw [taylorSerK, map_mul, map_mul, hsum, Risch.AlgC.M4.map_inv_of_cc σ _ hcc, map_atA, omegaC, dif_pos hia, map_mul,
    map_pow, map_pow, map_add, map_add, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, PowerSeries.map_X,
    show zq (Risch.AlgC.M4.toZp (σ xA)) = σ xA from Risch.AlgC.M4.toZp_coe _ hxA]
  have hinv := PowerSeries.mul_inv_cancel _ hccL
  linear_combination ((PowerSeries.C (σ xA) + PowerSeries.X) ^ ia.2 * PowerSeries.map zq (TabAlg.coord ε₀ i)) * hinv

include hR in
/-- **HC9 → the rank condition**: the left inverse of `taylorCK` mod `p` gives, for every primitive `x`, a row `ω`
with `‖Σ ωₖxₖ‖ = 1`. -/
theorem rank_omega (a : List K) (hPA : checkPtAK C.n mc xA a = true) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true) (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA))
    (hidem : ε₀ * ε₀ = ε₀) (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (d : ℕ) (hd : 1 ≤ d) (L : List (List K)) (hL : Risch.GC.K.leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)
    (x : Fin d → ℚ_[R.p]) (hx : ∀ k, ‖x k‖ ≤ 1) (hxu : ∃ k, ‖x k‖ = 1) :
    ∃ j : Fin (holoIdxC C.n δ).length,
      ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ) (omegaC R σ hR hA hgood xA hxA ε₀ (holoIdxC C.n δ)[j]) * x k‖ = 1 := by
  classical
  have hlen : (taylorCK C.n mc xA a δ d).length = (holoIdxC C.n δ).length := by rw [taylorC_eq, List.length_map]
  have hentry : ∀ (j : Fin (taylorCK C.n mc xA a δ d).length) (k : Fin d),
      Risch.GC.K.sgetK (taylorCK C.n mc xA a δ d)[j] k =
        PowerSeries.coeff (k : ℕ) (taylorSerK C.n mc xA a (holoIdxC C.n δ)[(Fin.cast hlen j : ℕ)]) := by
    intro j k
    have hrow : ∀ (m : ℕ) (hm : m < (taylorCK C.n mc xA a δ d).length), (taylorCK C.n mc xA a δ d)[m] =
        (List.range d).map fun k => PowerSeries.coeff k (taylorSerK C.n mc xA a ((holoIdxC C.n δ)[m]'(hlen ▸ hm))) :=
      fun m hm => by simp only [taylorC_eq, List.getElem_map]
    rw [Risch.GC.K.sgetK, Fin.getElem_fin, hrow, getD_map_range _ _ k.2]
    rfl
  by_cases hex : ∃ W, BranchSpec xA (C := C) (mc := mc) a W
  · obtain ⟨j, hj⟩ := Risch.G5.K.rank_of_leftInvPσ R hR L _ d hL x hx hxu
    refine ⟨Fin.cast hlen j, ?_⟩
    rw [← hj]
    refine congrArg norm (Finset.sum_congr rfl fun k _ => congrArg (· * x k) ?_)
    have hmem : (holoIdxC C.n δ)[(Fin.cast hlen j : ℕ)] ∈ holoIdxC C.n δ := List.getElem_mem _
    rw [hentry]
    simp only [Fin.getElem_fin]
    rw [← PowerSeries.coeff_map, map_taylorSer R σ hR hA hgood xA hxA a hPA ha hD ε hT ε₀ hidem hred ι₀ hι hex _
      (mem_holoIdxC hmem).1]
  · exfalso
    have hbr : branchCK C.n mc xA a = 0 := by
      unfold branchCK; split_ifs with h
      · exact absurd h hex
      · rfl
    have h0 : ∀ ia, taylorSerK C.n mc xA a ia = 0 := fun ia => by
      simp [taylorSerK, hbr]
    set x₀ : Fin d → ℚ_[R.p] := fun k => if (k : ℕ) = 0 then 1 else 0
    obtain ⟨j, hj⟩ := Risch.G5.K.rank_of_leftInvPσ R hR L _ d hL x₀ (fun k => by simp only [x₀]; split_ifs <;> simp)
      ⟨⟨0, hd⟩, by simp [x₀]⟩
    simp only [hentry, h0, map_zero, zero_mul, Finset.sum_const_zero, norm_zero] at hj
    exact zero_ne_one hj

end C9

end Risch.GC.C5b.OverK

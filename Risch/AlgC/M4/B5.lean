import Risch.AlgC.M4.Step56i
import Risch.AlgC.M4.B2

/-!
# ADR 0062 M4-B5: the Taylor matrix has a left inverse mod `p` for every `d ≤ g`

At a degree-one prime where `F` and `A` are integral and `F_y(A)`, `det M_g` are units: the Taylor entries are
`p`-integral (through the `ℤ_p` branch at `A`, as in step 6), so `M_g⁻¹ = det⁻¹ · adj M_g` is `p`-integral, and its
first `d` rows are a left inverse of the `g × d` Taylor matrix (`leftInvPK`).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

section B5Int

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime]

omit [CharZero K] in
/-- The Taylor entries are `p`-integral when `F`, `A` are and `F_y(A)` is a unit (the `ℤ_p` branch). -/
theorem norm_taylorEntry_le (σ : K →+* ℚ_[p]) (C : Curve K) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : ‖σ xA‖ ≤ 1) (hyA : ‖σ yA‖ ≤ 1)
    (hchart : ‖σ (evalAt (derivative C.toPoly) xA yA)‖ = 1) (i j k : ℕ) :
    ‖σ (taylorEntry C xA yA i j k)‖ ≤ 1 := by
  set x₀ := toZp (σ xA)
  set y₀ := toZp (σ yA)
  have hjz : Function.Injective (jz (p := p)) := jz_injective'
  have hder : derivative (bivσ σ C.toPoly) = bivσ σ (derivative C.toPoly) := by
    apply Polynomial.map_injective (mapRingHom jz) (Polynomial.map_injective _ jz_injective')
    rw [← derivative_map, bivσ_map σ _ hint, bivσ_map σ _ (int_derivative σ _ hint), derivative_map]
  have h0 : ((bivσ σ C.toPoly).map (evalRingHom x₀)).eval y₀ = 0 := by
    apply hjz
    rw [jz_eval_bivσ σ _ hint xA yA hxA hyA, hA, map_zero, map_zero]
  have h1 : IsUnit (((derivative (bivσ σ C.toPoly)).map (evalRingHom x₀)).eval y₀) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    have h := jz_eval_bivσ σ _ (int_derivative σ _ hint) xA yA hxA hyA
    rw [← hder] at h
    have h2 := congrArg norm h
    rw [norm_embC, hchart] at h2
    simp only [jz, RingHom.comp_apply, norm_algebraMap'] at h2
    exact h2
  obtain ⟨Y, hY, hY0⟩ := exists_branchZp (bivσ σ C.toPoly) x₀ y₀ h0 h1
  have hx₀ : jz x₀ = embC σ xA := jz_toZp σ xA hxA
  set Xs : PowerSeries ℂ_[p] := PowerSeries.C (embC σ xA) + PowerSeries.X
  set Ys := PowerSeries.map jz Y
  have hms : ∀ a', PowerSeries.map jz (sheetZ x₀ Y a') = evalSer a' Xs Ys := fun a' => by
    rw [map_sheetZ, hx₀]
  have hYs : evalSer (bivσ σ C.toPoly) Xs Ys = 0 := by rw [← hms, hY, map_zero]
  have hYs0 : PowerSeries.constantCoeff Ys = embC σ yA := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0, jz_toZp σ yA hyA]
  set GZ := sheetZ x₀ Y (bivσ σ (derivative C.toPoly))
  have hGcc : ‖PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) GZ)‖ = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_sheetZ, hY0]
    have h1' := jz_eval_bivσ σ _ (int_derivative σ _ hint) xA yA hxA hyA
    have h2 : ‖jz ((((bivσ σ (derivative C.toPoly)).map (evalRingHom x₀)).eval (toZp (σ yA))))‖ = 1 := by
      rw [h1', embC, RingHom.comp_apply, norm_algebraMap', hchart]
    simp only [jz, RingHom.comp_apply, norm_algebraMap'] at h2
    exact h2
  have hGcc0 : PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) GZ) ≠ 0 := fun h => by
    rw [h, norm_zero] at hGcc; exact zero_ne_one hGcc
  set ω : PowerSeries ℚ_[p] :=
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (sheetZ x₀ Y (bivσ σ (monomial j (monomial i 1)))) *
      (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) GZ)⁻¹
  have hωint : Risch.G5.IntPS ω :=
    Risch.G5.IntPS.mul (Risch.G5.intPS_map _) (Risch.G5.intPS_inv_of_unit _ _ (Risch.G5.intPS_map _) hGcc
      (PowerSeries.mul_inv_cancel _ hGcc0))
  have hωC : PowerSeries.map (algebraMap ℚ_[p] ℂ_[p]) ω =
      evalSer (bivσ σ (monomial j (monomial i 1))) Xs Ys * (evalSer (bivσ σ (derivative C.toPoly)) Xs Ys)⁻¹ := by
    simp only [ω]
    rw [map_mul, map_inv_of_cc _ _ hGcc0, map_map_ι, map_map_ι, hms, hms]
  have he := taylorEntry_embC' σ C hint xA yA hA hchart Ys hYs0 hYs i j k
  rw [← hωC, PowerSeries.coeff_map] at he
  rw [← norm_embC σ, he, norm_algebraMap']
  exact hωint k

end B5Int

/-- `holoIdxP n` has `g = (n − 1)(n − 2)/2` entries. -/
theorem length_holoIdxP (n : ℕ) : (holoIdxP n).length = (n - 1) * (n - 2) / 2 := by
  have key : ∀ m : ℕ, ((List.range m).map fun i => m - i).sum * 2 = (m + 1) * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have : ((List.range m).map ((fun i => m + 1 - i) ∘ Nat.succ)) = (List.range m).map fun i => m - i := by
        apply List.map_congr_left; intro i _; simp [Function.comp, Nat.succ_sub_succ]
      rw [this, add_mul, ih]; simp only [Nat.sub_zero]; ring
  rw [holoIdxP, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, ← key m]
    have : ((List.range m).map fun i => m - i).sum * 2 / 2 = ((List.range m).map fun i => m - i).sum :=
      Nat.mul_div_cancel _ two_pos
    rw [this]

section B5Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

omit [DecidableEq K] [CharZero K] in
theorem pZeroK_zero (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) :
    Risch.GC.K.pZeroK R 0 = true := by
  have h0 : ‖σ 0‖ ≤ 1 := by simp
  have hres : R.res 0 = 0 := by
    rw [← hR.res_eq 0 h0]
    have hz : (⟨σ 0, h0⟩ : ℤ_[R.p]) = 0 := PadicInt.ext (by simp)
    calc PadicInt.toZMod (⟨σ 0, h0⟩ : ℤ_[R.p]) = PadicInt.toZMod (0 : ℤ_[R.p]) := congrArg _ hz
      _ = 0 := map_zero _
  simp [Risch.GC.K.pZeroK, (hR.isInt_iff 0).2 h0, hres]

omit [DecidableEq K] [CharZero K] in
/-- The inverse of a matrix with `σ`-integral entries and `σ`-unit determinant has `σ`-integral entries. -/
theorem norm_inv_entry_le {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) {g : ℕ} (M : Matrix (Fin g) (Fin g) K)
    (hM : ∀ i j, ‖σ (M i j)‖ ≤ 1) (hdet : ‖σ M.det‖ = 1) (a r : Fin g) : ‖σ (M⁻¹ a r)‖ ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, map_mul, norm_mul, map_inv₀,
    norm_inv, hdet, inv_one, one_mul]
  set N : Matrix (Fin g) (Fin g) ℤ_[p] := Matrix.of fun i j => toZp (σ (M i j))
  have hN : M.map σ = N.map (PadicInt.Coe.ringHom (p := p)) := by
    ext i j
    simp [N, toZp_coe _ (hM i j)]
  have h := congrFun (congrFun (RingHom.map_adjugate σ M) a) r
  have h' := congrFun (congrFun (RingHom.map_adjugate (PadicInt.Coe.ringHom (p := p)) N) a) r
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h h'
  rw [h, hN, ← h', PadicInt.Coe.ringHom_apply, ← PadicInt.norm_def]
  exact PadicInt.norm_le_one _

/-- **M4-B5.** -/
theorem leftInv_of_det_unit_aux (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (C : Curve K) (hint : BivIntK R C.toPoly)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hdet : Risch.GC.K.pUnitK R (Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true) :
    ∀ d, 1 ≤ d → d ≤ (C.n - 1) * (C.n - 2) / 2 →
      ∃ L : List (List K), Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true := by
  classical
  intro d _ hdg
  set g := (C.n - 1) * (C.n - 2) / 2 with hgdef
  have hσF : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hint i j)
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have hyA' : ‖σ yA‖ ≤ 1 := (hR.isInt_iff _).1 hyA
  have hchart' : ‖σ (evalAt (derivative C.toPoly) xA yA)‖ = 1 := by
    have := Risch.G5.K.norm_eq_one_of_pUnitσ R hR _ hchart; rwa [norm_embσ] at this
  have hTe : ∀ i j k, ‖σ (taylorEntry C xA yA i j k)‖ ≤ 1 :=
    norm_taylorEntry_le σ C hσF xA yA hA hxA' hyA' hchart'
  have hlen : ∀ e, (taylorP C xA yA e).length = g := fun e => by
    simp [taylorP, length_holoIdxP, hgdef]
  set T := taylorP C xA yA g
  have hTrow : ∀ r ∈ T, r.length = g := by
    intro r hr
    simp only [T, taylorP, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  set M := Risch.G5.K.toMatK g T
  have hdetM : Risch.GC.K.detK T = M.det := Risch.G5.K.detK_eq_det_toMatK g T (hlen g) hTrow
  have hdet1 : ‖σ M.det‖ = 1 := by
    rw [← hdetM]; have := Risch.G5.K.norm_eq_one_of_pUnitσ R hR _ hdet; rwa [norm_embσ] at this
  have hdet0 : M.det ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at hdet1; exact zero_ne_one hdet1
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet0)
  -- the entries of `M` and of the `d`-column matrix
  have hMent : ∀ (r : Fin g) (c : Fin g), M r c = taylorEntry C xA yA
      ((holoIdxP C.n)[(r : ℕ)]'(by rw [← List.length_map (f := fun ij => (List.range g).map fun k =>
        taylorEntry C xA yA ij.1 ij.2 k)]; exact (hlen g).symm ▸ r.2)).1
      ((holoIdxP C.n)[(r : ℕ)]'(by rw [← List.length_map (f := fun ij => (List.range g).map fun k =>
        taylorEntry C xA yA ij.1 ij.2 k)]; exact (hlen g).symm ▸ r.2)).2 c := by
    intro r c
    show sgetK (T.getD r []) c = _
    rw [List.getD_eq_getElem _ _ (by rw [hlen g]; exact r.2)]
    exact taylorP_getElem C xA yA g r _ c c.2
  have hMint : ∀ r c, ‖σ (M r c)‖ ≤ 1 := fun r c => by rw [hMent]; exact hTe _ _ _
  set A := M⁻¹
  have hAint : ∀ a r, ‖σ (A a r)‖ ≤ 1 := norm_inv_entry_le σ M hMint hdet1
  set A' : ℕ → ℕ → K := fun a r => if h : a < g ∧ r < g then A ⟨a, h.1⟩ ⟨r, h.2⟩ else 0
  have hA'int : ∀ a r, ‖σ (A' a r)‖ ≤ 1 := fun a r => by
    simp only [A']; split_ifs
    · exact hAint _ _
    · simp
  refine ⟨(List.range d).map fun a => (List.range g).map fun r => A' a r, ?_⟩
  set M' := taylorP C xA yA d
  simp only [Risch.GC.K.leftInvPK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩
  · intro r hr
    simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨a, _, rfl⟩ := hr
    refine ⟨by simp [M', hlen d], fun q hq => ?_⟩
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨r, _, rfl⟩ := hq
    exact (hR.isInt_iff _).2 (hA'int a r)
  · intro r hr q hq
    simp only [M', taylorP, List.mem_map] at hr
    obtain ⟨ij, _, rfl⟩ := hr
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨k, _, rfl⟩ := hq
    exact (hR.isInt_iff _).2 (hTe _ _ _)
  · intro a ha b hb
    rw [List.mem_range] at ha hb
    set La := ((List.range d).map fun a => (List.range g).map fun r => A' a r).getD a []
    have hLa : La = (List.range g).map fun r => A' a r := by
      simp only [La]; rw [List.getD_eq_getElem _ _ (by simpa using ha)]; simp
    have hLalen : La.length = M'.length := by rw [hLa]; simp [M', hlen d]
    have hzip : ((La.zip M').map fun lr => lr.1 * sgetK lr.2 b).sum =
        ∑ j : Fin M'.length, sgetK La j * sgetK M'[j] b := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [hLalen]
      · intro i h1 h2
        simp only [List.length_map, List.length_zip] at h1
        simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
        congr 1
        unfold sgetK
        rw [List.getD_eq_getElem _ _ (by omega)]
    have hsum : ∑ j : Fin M'.length, sgetK La j * sgetK M'[j] b = (A * M) ⟨a, by omega⟩ ⟨b, by omega⟩ := by
      rw [Matrix.mul_apply]
      refine Fintype.sum_equiv (finCongr (hlen d)) _ _ fun j => ?_
      have hj : (j : ℕ) < g := (hlen d) ▸ j.2
      congr 1
      · rw [hLa]; unfold sgetK
        rw [List.getD_eq_getElem _ _ (by simpa using hj)]
        simp [A', ha.trans_le hdg, hj]
        rfl
      · rw [hMent]
        exact taylorP_getElem C xA yA d j j.2 b hb
    rw [hzip, hsum, hinv, Matrix.one_apply]
    simp only [Fin.mk.injEq, sub_self]
    exact pZeroK_zero R hR

end B5Main

end Risch.AlgC.M4

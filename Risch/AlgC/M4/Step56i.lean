import Risch.AlgC.M4.Step56h
import Risch.G5.Base.DiscKernel
import Risch.G5.Base.Kprime5
import Risch.G5.K.RankLeftInv

/-!
# ADR 0062 PK′, steps 5–6 (assembly): the discs for tiny Abel

Step 5 (`step5_main`) gives `ψ′ = u·Wᴺ ≡ s^{Nd}`; milestone 2's `unit_split` and `disc5` turn it into one disc per
`ω_h = h/F_y` (`h = xⁱyʲ`, `(i, j) ∈ holoIdxP n`). The residue condition is step 6 (`residue_zero`) read in `ℚ_p`;
the rank is H9 through B4 (`taylorEntry_embC'`) and `rank_of_leftInvPσ`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

theorem recentre_zero_eq (f : PowerSeries ℤ_[p]) : recentre 0 f = PowerSeries.map jz f := by
  ext k
  rw [recentre, PowerSeries.coeff_mk, PowerSeries.coeff_map, tsum_eq_single k]
  · simp
  · intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [zero_pow (by omega)]; simp

theorem map_sheetZ (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p]) (a : Biv p) :
    PowerSeries.map jz (sheetZ x₀ Y a) =
      evalSer a (PowerSeries.C (jz x₀) + PowerSeries.X) (PowerSeries.map jz Y) := by
  have := recentre_sheetZ 0 (by simp) x₀ Y a
  rw [recentre_zero_eq, add_zero] at this
  rw [this]
  congr 1
  exact recentre_zero_eq Y

theorem map_map_ι (f : PowerSeries ℤ_[p]) :
    PowerSeries.map (algebraMap ℚ_[p] ℂ_[p]) (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) f) =
      PowerSeries.map jz f := by
  ext k; simp only [PowerSeries.coeff_map]; rfl

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

theorem mem_holoIdxP {n : ℕ} {ij : ℕ × ℕ} (h : ij ∈ holoIdxP n) : ij.1 + ij.2 + 3 ≤ n := by
  simp only [holoIdxP, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, j, hj, rfl⟩ := h
  simp only
  omega

omit [DecidableEq K] [CharZero K] in
theorem jz_eval_bivσ (σ : K →+* ℚ_[p]) (G : K[X][X]) (hG : ∀ i j, ‖σ ((G.coeff i).coeff j)‖ ≤ 1) (xA yA : K)
    (hxA : ‖σ xA‖ ≤ 1) (hyA : ‖σ yA‖ ≤ 1) :
    jz ((((bivσ σ G).map (evalRingHom (toZp (σ xA)))).eval (toZp (σ yA)))) = embC σ (evalAt G xA yA) := by
  have hevR : evR (bivσ σ G) (toZp (σ xA)) (toZp (σ yA)) =
      (((bivσ σ G).map (evalRingHom (toZp (σ xA)))).eval (toZp (σ yA))) := by rw [evR, eval_map]
  rw [← hevR, evR_map, bivσ_map σ _ hG, jz_toZp σ xA hxA, jz_toZp σ yA hyA, evR_eq_evalAt, ← evalAt_map_hom]

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem taylorP_getElem (xA yA : K) (d j : ℕ) (hj : j < (taylorP C xA yA d).length) (k : ℕ) (hk : k < d) :
    sgetK (taylorP C xA yA d)[j] k = taylorEntry C xA yA ((holoIdxP C.n)[j]'(by simpa [taylorP] using hj)).1
      ((holoIdxP C.n)[j]'(by simpa [taylorP] using hj)).2 k := by
  simp only [taylorP, List.getElem_map]
  rw [sgetK, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

/-- **Steps 5–6.** -/
theorem step56_main (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true) (hsep : (fibre C xA).Separable)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (hix : CheckI R (normCoord C E (xOC C)) xA d)
    (L : List (List K)) (hL : Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true)
    (N : ℕ) (hN : 1 ≤ N) (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a)
    (c₀ : K) (b : Fin C.n → K[X]) (hc₀ : c₀ ≠ 0)
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hbint : ∀ k i, R.isInt ((b k).coeff i) = true)
    (cbar : ZMod R.p) (hcbar : cbar ≠ 0)
    (hred : ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0) :
    ∃ (W : ℤ_[R.p][X]) (δ : Fin (holoIdxP C.n).length → Risch.Jac.Padic.Disc R.p),
      Risch.Jac.Padic.Dist W ∧ W.natDegree = d ∧ (∀ j, (δ j).Hyp) ∧
      (∀ j, (δ j).F = Risch.Jac.Padic.integ (δ j).ω) ∧ (∀ j, (δ j).Z = W ^ N) ∧ (∀ j, (δ j).D = (X ^ d) ^ N) ∧
      (∀ j k, 1 ≤ k → Risch.Jac.Padic.res ((δ j).D ^ k) ((δ j).ω * (δ j).B ^ k) = 0) ∧
      (∀ x : Fin d → ℚ_[R.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
        ∃ j, ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ) (δ j).ω * x k‖ = 1) ∧
      (W = X ^ d → E = d • Finsupp.single (.inl vA) 1) := by
  classical
  have hn : 3 ≤ C.n := hC.1
  have hσF : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hint i j)
  have hbσ : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1 := fun k j => (hR.isInt_iff _).1 (hbint k j)
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have hyA' : ‖σ yA‖ ≤ 1 := (hR.isInt_iff _).1 hyA
  have hsm := smooth_of_goodRed' σ C hC hσF hgood
  have hsmCp := smoothCp_of_goodRed σ C hC hσF hgood
  obtain ⟨Y, W, S, hY, hY0, hWd, hWdeg, hCS, hdvd, hsmall, hEA⟩ := step5_main C hC R σ hR hint hgood xA yA hA hxA
    hyA hchart vA hvA E hE0 hEaff d hix N hN a ha c₀ b hc₀ hb hbint cbar hcbar hred
  obtain ⟨hU, hUinv, G₁, hUU, hSU, hG₁⟩ := Risch.G5.unit_split S W hWd N hdvd hsmall
  set x₀ := toZp (σ xA)
  have hx₀ : jz x₀ = embC σ xA := jz_toZp σ xA hxA'
  set Xs : PowerSeries ℂ_[R.p] := PowerSeries.C (embC σ xA) + PowerSeries.X
  set Ys := PowerSeries.map jz Y
  have hms : ∀ a', PowerSeries.map jz (sheetZ x₀ Y a') = evalSer a' Xs Ys := fun a' => by
    rw [map_sheetZ, hx₀]
  have hYs : evalSer (bivσ σ C.toPoly) Xs Ys = 0 := by rw [← hms, hY, map_zero]
  have hYs0 : PowerSeries.constantCoeff Ys = embC σ yA := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0, jz_toZp σ yA hyA']
  -- `F_y` along the branch
  set GZ := sheetZ x₀ Y (bivσ σ (derivative C.toPoly))
  have hchart' : ‖σ (evalAt (derivative C.toPoly) xA yA)‖ = 1 := by
    have := norm_eq_one_of_pUnitσ R hR _ hchart; rwa [norm_embσ] at this
  have hGcc : ‖PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℤ_[R.p] ℚ_[R.p]) GZ)‖ = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_sheetZ, hY0]
    have h1 := jz_eval_bivσ σ _ (int_derivative σ _ hσF) xA yA hxA' hyA'
    have h2 : ‖jz ((((bivσ σ (derivative C.toPoly)).map (evalRingHom x₀)).eval (toZp (σ yA))))‖ = 1 := by
      rw [h1, embC, RingHom.comp_apply, norm_algebraMap', hchart']
    simp only [jz, RingHom.comp_apply, norm_algebraMap'] at h2
    exact h2
  have hGcc0 : PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℤ_[R.p] ℚ_[R.p]) GZ) ≠ 0 := fun h => by
    rw [h, norm_zero] at hGcc; exact zero_ne_one hGcc
  -- the differentials
  set rows := holoIdxP C.n
  set hmon : Fin rows.length → K[X][X] := fun j => monomial rows[j].2 (monomial rows[j].1 1)
  set ω : Fin rows.length → PowerSeries ℚ_[R.p] := fun j =>
    PowerSeries.map (algebraMap ℤ_[R.p] ℚ_[R.p]) (sheetZ x₀ Y (bivσ σ (hmon j))) *
      (PowerSeries.map (algebraMap ℤ_[R.p] ℚ_[R.p]) GZ)⁻¹
  have hωint : ∀ j, Risch.G5.IntPS (ω j) := fun j =>
    Risch.G5.IntPS.mul (Risch.G5.intPS_map _) (Risch.G5.intPS_inv_of_unit _ _ (Risch.G5.intPS_map _) hGcc
      (PowerSeries.mul_inv_cancel _ hGcc0))
  have hωC : ∀ j, PowerSeries.map (algebraMap ℚ_[R.p] ℂ_[R.p]) (ω j) =
      evalSer (bivσ σ (hmon j)) Xs Ys * (evalSer (bivσ σ (derivative C.toPoly)) Xs Ys)⁻¹ := fun j => by
    simp only [ω]
    rw [map_mul, map_inv_of_cc _ _ hGcc0, map_map_ι, map_map_ι, hms, hms]
  set δ : Fin rows.length → Risch.Jac.Padic.Disc R.p := fun j => Risch.G5.disc5 (ω j) W N hU hUinv G₁
  refine ⟨W, δ, Risch.G5.dist_of_isDist hWd, hWdeg,
    fun j => Risch.G5.disc5_hyp (ω j) (hωint j) W hWd N S hU hUinv G₁ hUU hSU hG₁, fun j => rfl, fun j => rfl,
    fun j => by show (X ^ W.natDegree) ^ N = _; rw [hWdeg], ?_, ?_, hEA⟩
  · -- the residues (step 6)
    intro j k hk
    have hSint : Risch.G5.IntPS (PowerSeries.map (algebraMap ℤ_[R.p] ℚ_[R.p]) S) := Risch.G5.intPS_map S
    have hlift : Risch.G5.liftZ _ hSint = S := Risch.G5.map_ι_injective (by rw [Risch.G5.map_liftZ])
    refine Risch.G5.res5 (ω j) W N (N * d) (by rw [hWdeg]) (Nat.mul_pos hN hd) hU hUinv G₁ _ hSint
      (by rw [hlift]; exact hG₁) k hk ?_
    apply (algebraMap ℚ_[R.p] ℂ_[R.p]).injective
    rw [map_zero, ← PowerSeries.coeff_map, map_mul, map_pow, map_sub, map_pow, PowerSeries.map_X, hωC,
      map_map_ι]
    -- `S` in `ℂ_p`
    set cK : K := ((cbar.val : ℕ) : K)
    have hcK : cK ≠ 0 := by
      simp only [cK, ne_eq, Nat.cast_eq_zero]
      intro h; exact hcbar (by rw [← ZMod.natCast_zmod_val cbar, h, Nat.cast_zero])
    have hjc : jz ((cbar.val : ℕ) : ℤ_[R.p]) = embC σ cK := by simp only [cK, map_natCast]
    have hjS : PowerSeries.map jz S = PowerSeries.C (embC σ cK)⁻¹ * evalSer (bivσ σ (bivOfVec b)) Xs Ys := by
      rw [← hms, ← hCS, map_mul, PowerSeries.map_C, hjc, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ ((_root_.map_ne_zero _).2 hcK), map_one, one_mul]
    rw [hjS]
    have hmem : rows[j] ∈ holoIdxP C.n := List.getElem_mem j.2
    exact residue_zero C σ hC hsq hσF hsm hsmCp xA yA hxA' hA hsep vA hvA E hE0 hEaff d N
      (Nat.mul_pos hN hd) a ha c₀ hc₀ b hb hbσ cK hcK rows[j].1 rows[j].2 (mem_holoIdxP hmem) k hk Ys hYs hYs0
  · -- the rank (H9 through B4)
    intro x hx hxu
    obtain ⟨j, hj⟩ := rank_of_leftInvPσ R hR L (taylorP C xA yA d) d hL x hx hxu
    have hlen : (taylorP C xA yA d).length = rows.length := by simp [taylorP, rows]
    refine ⟨Fin.cast hlen j, ?_⟩
    rw [← hj]
    refine congrArg norm (Finset.sum_congr rfl fun k _ => congrArg (· * x k) ?_)
    apply (algebraMap ℚ_[R.p] ℂ_[R.p]).injective
    change algebraMap ℚ_[R.p] ℂ_[R.p] (PowerSeries.coeff (k : ℕ) (ω (Fin.cast hlen j))) = _
    rw [← PowerSeries.coeff_map, hωC]
    have hrow : sgetK (taylorP C xA yA d)[j] k = taylorEntry C xA yA rows[(Fin.cast hlen j : ℕ)].1
        rows[(Fin.cast hlen j : ℕ)].2 k := by
      exact taylorP_getElem C xA yA d j j.2 k k.2
    rw [hrow, ← RingHom.comp_apply, show (algebraMap ℚ_[R.p] ℂ_[R.p]).comp σ = embC σ from rfl,
      taylorEntry_embC' σ C hσF xA yA hA hchart' Ys hYs0 hYs]
    rfl

end Main

end Risch.AlgC.M4

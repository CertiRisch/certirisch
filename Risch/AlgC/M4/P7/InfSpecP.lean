import Risch.AlgC.M4.P7.InfOrdP
import Risch.AlgC.M4.P7.SpecAffP
import Risch.JacK.ResAlgClosed
import Risch.G5.Base.RedSpecBI

/-!
# ADR 0062 P7 (A3, step 8): `ord_{ū}(b̄) ≤ Σ_{P ↦ ū} ord_P(b)` at the points at infinity of `C̄`

At a simple root `ū` of `F̄_n(1, ·)`, the order at infinity is an affine order on the chart `F* = Fst n F` at `(0, ū)`
(`ordInf_eq_ordAff`), so the affine bound `ordAff_red_le_x` applies there. The `𝕂`-points of `F* = 0` near `(0, ū)`
are the one point at infinity `u` over `ū` (`exists_unique_inf_root`) and the affine points `(ξ, η)` with `‖ξ‖ > 1`,
`ηξ⁻¹ ↦ ū`, whose orders are read on the chart (`ordAff_chart`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.JacK Risch.G5 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M3

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- **One root over a simple root of the reduction.** -/
theorem exists_unique_inf_root (R : 𝕂[X]) (hR : R.Monic) (hint : IntPoly R) (ub : 𝓀[𝕂])
    (hroot : (redP R).IsRoot ub) (hsimple : (redP R).derivative.eval ub ≠ 0) :
    ∃ u, R.IsRoot u ∧ rd u = ub ∧ ∀ u', R.IsRoot u' → rd u' = ub → u' = u := by
  classical
  have h0 : redP R ≠ 0 := by
    intro h
    have := congrArg (fun Q => Q.coeff R.natDegree) h
    simp only [coeff_redP, hR.coeff_natDegree, coeff_zero, rd_one] at this
    exact one_ne_zero this
  have hm1 : (redP R).rootMultiplicity ub = 1 := by
    have hpos := (rootMultiplicity_pos h0).2 hroot
    have hle : ¬ 1 < (redP R).rootMultiplicity ub := fun h =>
      hsimple ((one_lt_rootMultiplicity_iff_isRoot h0).1 h).2
    omega
  rw [rootMultiplicity_redP R hint h0 ub] at hm1
  obtain ⟨u, hu⟩ := Multiset.card_eq_one.1 hm1
  have hmem : u ∈ (finRoots R).filter fun α => rd α = ub := by rw [hu]; exact Multiset.mem_singleton_self u
  obtain ⟨hur, hurd⟩ := Multiset.mem_filter.1 hmem
  obtain ⟨hurr, -⟩ := Multiset.mem_filter.1 hur
  have hR0 : R ≠ 0 := hR.ne_zero
  refine ⟨u, (mem_roots hR0).1 hurr, hurd, fun u' hu' hu'rd => ?_⟩
  have h' : u' ∈ (finRoots R).filter fun α => rd α = ub :=
    Multiset.mem_filter.2 ⟨Multiset.mem_filter.2 ⟨(mem_roots hR0).2 hu', norm_le_one_of_root_int hR hint hu'⟩,
      hu'rd⟩
  rw [hu] at h'
  exact Multiset.mem_singleton.1 h'

/-- The reduction of `F_n(1, ·)` is `F̄_n(1, ·)`. -/
lemma redP_topF (n : ℕ) (F : Biv p) :
    redP (topF n (F.map (mapRingHom ψ))) = topF n (F.map (mapRingHom (zmodK.comp red))) := by
  ext k
  rw [coeff_redP, topF, topF, finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_monomial, coeff_map, coe_mapRingHom, Finset.sum_ite_eq']
  split_ifs
  · exact Risch.JacK.Unram.rd_psi _
  · exact (rd_eq_zero_iff (by simp)).2 (by simp)

lemma sh_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (Q : R[X][X])
    (hQ : ∀ i j, (Q.coeff i).coeff j ≠ 0 → i + j ≤ m) :
    ∀ i j, ((Q.map (mapRingHom f)).coeff i).coeff j ≠ 0 → i + j ≤ m := fun i j h => hQ i j fun h0 => h (by
  rw [coeff_map, coe_mapRingHom, coeff_map, h0, map_zero])

lemma ofENat_mono {a b : ℕ∞} (h : a ≤ b) : ofENat a ≤ ofENat b := by
  cases b using ENat.recTopCoe with
  | top => exact le_top
  | coe b =>
    cases a using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a =>
      show ((a : ℤ) : WithTop ℤ) ≤ ((b : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.2 (by exact_mod_cast h)

lemma sub_natCast_eq (x : WithTop ℤ) (M : ℕ) : x - (M : ℤ) = x + ((-(M : ℤ) : ℤ) : WithTop ℤ) := by
  cases x with
  | top => rfl
  | coe x => rfl

/-- The chart point of a point of `PtK3`. -/
noncomputable def chartPt : PtK3 𝕂 → 𝕂 × 𝕂
  | .inl (ξ, η) => (ξ⁻¹, η * ξ⁻¹)
  | .inr u => (0, u)

/-- **The bound at a point at infinity.** -/
theorem ordInf_red_le (n M : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M + 1) (F B : Biv p) (hF : SmoothCp F)
    (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hFm : F.Monic) (hFd : F.natDegree = n)
    (hBsh : ∀ i j, (B.coeff i).coeff j ≠ 0 → i + j ≤ M) (hBn : B.natDegree < n)
    (hsmK : SmoothProjP n (F.map (mapRingHom ψ))) (hsepK : (topF n (F.map (mapRingHom ψ))).Separable)
    (ub : 𝓀[𝕂]) (hub : (topF n (F.map (mapRingHom (zmodK.comp red)))).IsRoot ub)
    (hub' : (topF n (F.map (mapRingHom (zmodK.comp red)))).derivative.eval ub ≠ 0)
    (hfin : ordP n (F.map (mapRingHom (zmodK.comp red))) (vecOf n (B.map (mapRingHom (zmodK.comp red))))
      (.inr ub) ≠ ⊤)
    (T : Finset (PtK3 𝕂))
    (hT1 : ∀ P ∈ T, onCurveP n (F.map (mapRingHom ψ)) P ∧ redPtP P = .inr ub)
    (hT2 : ∀ P, onCurveP n (F.map (mapRingHom ψ)) P → redPtP P = .inr ub →
      (∀ ξ η, P = .inl (ξ, η) → evalAt (B.map (mapRingHom ψ)) ξ η = 0) → P ∈ T) :
    ordP n (F.map (mapRingHom (zmodK.comp red))) (vecOf n (B.map (mapRingHom (zmodK.comp red)))) (.inr ub) ≤
      ∑ P ∈ T, ordP n (F.map (mapRingHom ψ)) (vecOf n (B.map (mapRingHom ψ))) P := by
  classical
  set φb : ℤ_[p] →+* 𝓀[𝕂] := zmodK.comp red
  set F' := F.map (mapRingHom ψ)
  set Fb := F.map (mapRingHom φb)
  set B' := B.map (mapRingHom ψ)
  set Bb := B.map (mapRingHom φb)
  have hB'n : B'.natDegree < n := lt_of_le_of_lt natDegree_map_le hBn
  have hBbn : Bb.natDegree < n := lt_of_le_of_lt natDegree_map_le hBn
  have hM : ∀ (E : Type) [Field E] (f : ℤ_[p] →+* E) (k : Fin n),
      (vecOf n (B.map (mapRingHom f)) k).natDegree + k ≤ M := fun E _ f k => by
    by_cases h0 : (B.map (mapRingHom f)).coeff k = 0
    · rw [vecOf, h0, natDegree_zero]; omega
    · exact natDeg_add_le_of_sh M _ (sh_map f M B hBsh) k h0
  -- the reduced side on the chart
  have hred : ordP n Fb (vecOf n Bb) (.inr ub) =
      ofENat (ordAff (Fst n Fb) (Fst M Bb) 0 ub) - (M : ℤ) := by
    show ordInfDatum (infDatumP n Fb) _ ub = _
    rw [ordInf_eq_ordAff n Fb ub hub' M _ (hM _ φb), bivOfVec_vecOf n Bb hBbn]
  have hsh' : ∀ i j, (F'.coeff i).coeff j ≠ 0 → i + j ≤ n := sh_map ψ n F hsh
  have hBsh' : ∀ i j, (B'.coeff i).coeff j ≠ 0 → i + j ≤ M := sh_map ψ M B hBsh
  have hsmFst : SmoothProjP n (Fst n F') := smoothProjP_Fst n F' hsh' hsmK hsepK
  -- `𝕂`-points over `.inr ub` are not integral affine points
  have hT_inl : ∀ ξ η, (.inl (ξ, η) : PtK3 𝕂) ∈ T → ¬ ‖ξ‖ ≤ 1 := fun ξ η hP h => by
    have := (hT1 _ hP).2
    rw [redPtP_int ξ η h] at this
    exact Sum.inl_ne_inr this
  have hξ0 : ∀ ξ η, (.inl (ξ, η) : PtK3 𝕂) ∈ T → ξ ≠ 0 := fun ξ η hP h0 =>
    hT_inl ξ η hP (by rw [h0, norm_zero]; exact zero_le_one)
  -- the chart's bound
  have hub_alg : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ub = 0 := by
    set g₀ := topF n (F.map (mapRingHom red))
    have hg₀ : g₀.map zmodK = topF n Fb := by
      rw [← topF_mapP, Polynomial.map_map, mapRingHom_comp]
    have hne : g₀ ≠ 0 := by
      intro h
      apply hub'
      rw [← hg₀, h, Polynomial.map_zero, derivative_zero, eval_zero]
    exact Risch.JacK.integral_of_root hne (by rw [hg₀]; exact hub)
  have hbound := ordAff_red_le_x (Fst n F) (Fst M B) (ξb := 0) (ηb := ub)
    ⟨X, monic_X, by simp⟩ hub_alg
    (by rw [Fst_map, evalAt_Fst_zero]; exact hub)
    (by rw [Fst_map, evalAt_derivative_Fst_zero]; exact hub')
    (by
      rw [Fst_map, Fst_map]
      intro h
      apply hfin
      rw [hred, h]
      rfl)
    (T.image chartPt) (fun s w h1 h2 h3 h4 h5 h6 => by
      rw [Fst_map] at h1 h2
      by_cases hs : s = 0
      · subst hs
        refine Finset.mem_image.2 ⟨.inr w, hT2 _ ?_ ?_ fun ξ η h => absurd h Sum.inr_ne_inl, rfl⟩
        · show (topF n F').IsRoot w
          rw [IsRoot, ← evalAt_Fst_zero]; exact h1
        · show redPt3 1 1 (.inr w) = .inr ub
          simp [redPt3, h6]
      · have hs1 : ‖s‖ < 1 := by
          exact (rd_eq_zero_iff h3).1 (by rw [← h4])
        have hξ : s⁻¹ ≠ 0 := inv_ne_zero hs
        have hcs : (s⁻¹)⁻¹ = s := inv_inv s
        have hcw : w * s⁻¹ * s = w := by rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]
        have hon : evalAt F' s⁻¹ (w * s⁻¹) = 0 := by
          rw [← Fst_eval n F' hsh' _ _ hξ, hcs, hcw, h1, zero_mul]
        have hvan : evalAt B' s⁻¹ (w * s⁻¹) = 0 := by
          rw [← Fst_eval M B' hBsh' _ _ hξ, hcs, hcw, h2, zero_mul]
        have hnint : ¬ ‖s⁻¹‖ ≤ 1 := by
          rw [norm_inv, not_le]
          exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hs, hs1⟩
        refine Finset.mem_image.2 ⟨.inl (s⁻¹, w * s⁻¹), hT2 _ hon ?_ ?_, ?_⟩
        · rw [redPtP_nonint _ _ hnint, mul_div_assoc, div_self hξ, mul_one, h6]
        · intro ξ η h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective h)
          exact hvan
        · show ((s⁻¹)⁻¹, w * s⁻¹ * (s⁻¹)⁻¹) = (s, w)
          rw [hcs, hcw])
  have hinj : Set.InjOn chartPt (T : Set (PtK3 𝕂)) := fun P hP Q hQ h => by
    have hP : P ∈ T := Finset.mem_coe.1 hP
    have hQ : Q ∈ T := Finset.mem_coe.1 hQ
    rcases P with ⟨ξ, η⟩ | u <;> rcases Q with ⟨ξ', η'⟩ | u'
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [chartPt] at h1 h2
      have hξ := inv_injective h1
      subst hξ
      rw [mul_right_cancel₀ (inv_ne_zero (hξ0 ξ η hP)) h2]
    · exact absurd (congrArg Prod.fst h) (by simp only [chartPt]; exact inv_ne_zero (hξ0 ξ η hP))
    · exact absurd (congrArg Prod.fst h).symm (by simp only [chartPt]; exact inv_ne_zero (hξ0 ξ' η' hQ))
    · simp only [chartPt, Prod.mk.injEq, true_and] at h
      rw [h]
  rw [Finset.sum_image hinj, Fst_map, Fst_map, Fst_map, Fst_map] at hbound
  -- the one point at infinity over `ub`
  have hcoeffT : ∀ k, (topF n F').coeff k = if k ≤ n then ψ ((F.coeff k).coeff (n - k)) else 0 := fun k => by
    rw [coeff_topF_le]; split_ifs <;> simp [F', coeff_map]
  have hmonT : (topF n F').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
    · refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [hcoeffT, if_neg (by exact_mod_cast hk.not_ge)]
    · rw [hcoeffT, if_pos le_rfl, Nat.sub_self, ← hFd, ← leadingCoeff, hFm.leadingCoeff]; simp
  have hintT : IntPoly (topF n F') := fun k => by
    rw [hcoeffT]; split_ifs
    · exact Risch.JacK.Unram.norm_psi_le _
    · simp
  obtain ⟨u, hu, hurd, huniq⟩ := exists_unique_inf_root (topF n F') hmonT hintT ub
    (by rw [redP_topF]; exact hub) (by rw [redP_topF]; exact hub')
  have hu_mem : (.inr u : PtK3 𝕂) ∈ T :=
    hT2 _ hu (by show redPt3 1 1 (.inr u) = _; simp [redPt3, hurd]) fun ξ η h => absurd h Sum.inr_ne_inl
  have hinr : ∀ u', (.inr u' : PtK3 𝕂) ∈ T → u' = u := fun u' h => by
    have h2 := (hT1 _ h).2
    simp only [redPtP, redPt3, Sum.inr.injEq] at h2
    exact huniq u' (hT1 _ h).1 h2
  -- each point's order on the chart
  set o : PtK3 𝕂 → ℕ∞ := fun P => ordAff (Fst n F') (Fst M B') (chartPt P).1 (chartPt P).2
  have hper : ∀ P ∈ T, ordP n F' (vecOf n B') P =
      ofENat (o P) + (((if P = .inr u then -(M : ℤ) else 0 : ℤ)) : WithTop ℤ) := by
    intro P hP
    rcases P with ⟨ξ, η⟩ | u'
    · have hon : evalAt F' ξ η = 0 := (hT1 _ hP).1
      have hξ := hξ0 ξ η hP
      have hon' : evalAt (Fst n F') ξ⁻¹ (η * ξ⁻¹) = 0 := by
        have := Fst_eval n F' hsh' ξ η hξ
        rw [hon] at this
        exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hξ)
      rw [if_neg Sum.inl_ne_inr, WithTop.coe_zero, add_zero]
      show ofENat (ordAff F' (bivOfVec (vecOf n B')) ξ η) = ofENat (o _)
      rw [bivOfVec_vecOf n B' hB'n, ordAff_chart n M F B hF hsh' (natDeg_add_le_of_sh M B' hBsh') ξ η hξ hon
        (hsmK.1 ξ η hon) (hsmFst.1 _ _ hon')]
      rfl
    · obtain rfl := hinr u' hP
      rw [if_pos rfl]
      show ordInfDatum (infDatumP n F') (vecOf n B') u' = _
      rw [ordInf_eq_ordAff n F' u' (hsepK.aeval_derivative_ne_zero (by rw [Polynomial.coe_aeval_eq_eval]; exact hu)) M _
        (hM _ ψ), bivOfVec_vecOf n B' hB'n, sub_natCast_eq]
      rfl
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, ← WithTop.coe_sum, Finset.sum_ite_eq' T, if_pos hu_mem,
    ← Risch.G5.ofENat_sum, hred, sub_natCast_eq]
  exact add_le_add (ofENat_mono hbound) le_rfl

end Risch.AlgC.M4.P7

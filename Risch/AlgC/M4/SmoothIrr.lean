import Risch.AlgC.M4.TopDefs
import Risch.AlgC.M4.Normality

/-!
# ADR 0062: a smooth projective plane curve of class P's shape is irreducible (§2.1, H4; review M6)

`F ∈ L[x][y]`, `L` algebraically closed, monic of degree `n` in `y`, every monomial `xⁱyʲ` with `i + j ≤ n`, smooth
in the sense of `SmoothProjP` (affine points and points at infinity). If `F = G·H` with `G`, `H` monic in `y`, one of
them is constant. Weights through `Θ : x ↦ t, y ↦ tY` (`Θ(xⁱyʲ) = t^{i+j}Yʲ`): `G` and `H` have top forms `G_top`,
`H_top` (monic of degrees `g`, `h`) with `F_n(1, ·) = G_top·H_top`.
* A common root `β` of the top forms is a singular point at infinity: `F_n(1, ·)` has a double root at `β` and
  `F_{n−1}(1, β) = G_top·H_sub + G_sub·H_top = 0`.
* Otherwise `Res_y(G, H) ∈ L[x]` is either a nonzero constant, which Bézout with degree bounds and the top weights
  exclude, or it vanishes at some `x₀`, where `G` and `H` have a common root: a singular affine point.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {L : Type} [Field L]

/-- `Θ : L[x][y] → L[Y][t]` (outer variable `t`), `x ↦ t`, `y ↦ tY`. -/
noncomputable def homT : L[X][X] →+* L[X][X] :=
  eval₂RingHom (eval₂RingHom ((Polynomial.C : L[X] →+* L[X][X]).comp Polynomial.C) X) (X * Polynomial.C X)

theorem coeff_homT (P : L[X][X]) (k : ℕ) :
    (homT P).coeff k = ∑ j ∈ Finset.range (k + 1), monomial j ((P.coeff j).coeff (k - j)) := by
  classical
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, Finset.sum_add_distrib, map_add]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [(monomial j).map_add, map_add, coeff_add, ha, hb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [coeff_add, coeff_add, map_add]
    | monomial i c =>
      have h1 : homT (monomial j (monomial i c)) = Polynomial.C (Polynomial.C c * X ^ j) * X ^ (i + j) := by
        simp only [homT, coe_eval₂RingHom, eval₂_monomial, RingHom.coe_comp, Function.comp_apply, mul_pow,
          ← C_pow, pow_add, C_mul]
        ring
      rw [h1, coeff_C_mul_X_pow]
      by_cases hjk : j ≤ k
      · rw [Finset.sum_eq_single j]
        · rw [coeff_monomial_same, coeff_monomial]
          by_cases hk : k = i + j
          · subst hk
            simp only [↓reduceIte, show i + j - j = i by omega, C_mul_X_pow_eq_monomial]
          · simp only [hk, ↓reduceIte, show ¬ (i = k - j) by omega, map_zero]
        · intro j' _ hj'; rw [coeff_monomial_of_ne _ hj', Polynomial.coeff_zero, map_zero]
        · intro hj; exact absurd (Finset.mem_range.2 (by omega)) hj
      · rw [Finset.sum_eq_zero fun j' hj' => by
          rw [coeff_monomial_of_ne _ (fun h => hjk (by have := Finset.mem_range.1 hj'; omega)),
            Polynomial.coeff_zero, map_zero]]
        simp only [show ¬ (k = i + j) by omega, ↓reduceIte]


theorem coeffY_homT (P : L[X][X]) (k m : ℕ) :
    ((homT P).coeff k).coeff m = if m ≤ k then (P.coeff m).coeff (k - m) else 0 := by
  classical
  rw [coeff_homT, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem natDegree_homT_le (P : L[X][X]) (w : ℕ) (h : ∀ i j, (P.coeff i).coeff j ≠ 0 → i + j ≤ w) :
    (homT P).natDegree ≤ w := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  ext m
  rw [coeffY_homT, Polynomial.coeff_zero]
  split_ifs with hm
  · by_contra hne
    have := h m (k - m) hne
    omega
  · rfl

theorem natDegreeY_homT_le (P : L[X][X]) (k : ℕ) : ((homT P).coeff k).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeffY_homT]
  have hm' : P.natDegree < m := by exact_mod_cast hm
  split_ifs
  · rw [coeff_eq_zero_of_natDegree_lt hm', Polynomial.coeff_zero]
  · rfl

/-- The second coefficient of a product. -/
theorem coeff_mul_sub_one (P Q : L[X][X]) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hPa : P.natDegree ≤ a)
    (hQb : Q.natDegree ≤ b) :
    (P * Q).coeff (a + b - 1) = P.coeff a * Q.coeff (b - 1) + P.coeff (a - 1) * Q.coeff b := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  rw [Finset.sum_eq_add (a - 1) a (by omega)]
  · rw [show a + b - 1 - a = b - 1 by omega, show a + b - 1 - (a - 1) = b by omega, add_comm]
  · intro i hi hne
    by_cases hia : a < i
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem topF_eq_homT (n : ℕ) (F : L[X][X]) : topF n F = (homT F).coeff n := by
  rw [topF, coeff_homT]

theorem subTopF_eq_homT (n : ℕ) (hn : 1 ≤ n) (F : L[X][X]) : subTopF n F = (homT F).coeff (n - 1) := by
  rw [subTopF, coeff_homT, show n - 1 + 1 = n by omega]

theorem coeffY_top (G : L[X][X]) (hG : G.Monic) : ((homT G).coeff G.natDegree).coeff G.natDegree = 1 := by
  rw [coeffY_homT]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, hG.coeff_natDegree, coeff_one_zero]

theorem homT_ne_zero (G : L[X][X]) (hG : G.Monic) : homT G ≠ 0 := fun h0 => by
  have := coeffY_top G hG
  rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at this
  exact zero_ne_one this

theorem le_natDegree_homT (G : L[X][X]) (hG : G.Monic) : G.natDegree ≤ (homT G).natDegree :=
  le_natDegree_of_ne_zero fun h0 => by
    have := coeffY_top G hG
    rw [h0, Polynomial.coeff_zero] at this
    exact zero_ne_one this

/-- The top form of a monic `G` whose weight is its `y`-degree: monic of degree `g`, and `Θ G` has degree `g`. -/
theorem top_monic (G : L[X][X]) (hG : G.Monic) (hw : (homT G).natDegree ≤ G.natDegree) :
    (homT G).natDegree = G.natDegree ∧ ((homT G).coeff G.natDegree).Monic ∧
      ((homT G).coeff G.natDegree).natDegree = G.natDegree := by
  have h1 : ((homT G).coeff G.natDegree).coeff G.natDegree = 1 := by
    rw [coeffY_homT]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, hG.coeff_natDegree, coeff_one_zero]
  have hne : (homT G).coeff G.natDegree ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at h1; exact zero_ne_one h1
  have hdeg : (homT G).natDegree = G.natDegree := le_antisymm hw (le_natDegree_of_ne_zero hne)
  have hle := natDegreeY_homT_le G G.natDegree
  have hm : ((homT G).coeff G.natDegree).Monic := monic_of_natDegree_le_of_coeff_eq_one _ hle h1
  exact ⟨hdeg, hm, le_antisymm hle (le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero))⟩

theorem homT_CC (c : L) : homT (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by
  simp [homT]

theorem exists_common_root [IsAlgClosed L] (a b : L[X]) (ha : a ≠ 0) (h : ¬ IsCoprime a b) :
    ∃ β, a.IsRoot β ∧ b.IsRoot β := by
  classical
  set d := EuclideanDomain.gcd a b
  have hdu : ¬ IsUnit d := fun hu => h (EuclideanDomain.gcd_isUnit_iff.1 hu)
  have hd0 : d ≠ 0 := fun h0 => ha (EuclideanDomain.gcd_eq_zero_iff.1 h0).1
  have hdeg : d.degree ≠ 0 := fun h0 => hdu (isUnit_iff_degree_eq_zero.2 h0)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root d hdeg
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨w, hw⟩ := EuclideanDomain.gcd_dvd_right a b
  refine ⟨β, ?_, ?_⟩
  · rw [IsRoot, hu, eval_mul, hβ.eq_zero, zero_mul]
  · rw [IsRoot, hw, eval_mul, hβ.eq_zero, zero_mul]

theorem evalAt_mul (P Q : L[X][X]) (x y : L) : evalAt (P * Q) x y = evalAt P x y * evalAt Q x y := by
  simp [evalAt, Polynomial.map_mul]

/-- **A smooth projective plane curve of class P's shape is irreducible.** -/
theorem factor_trivial_of_smooth [IsAlgClosed L] (F G H : L[X][X]) (n : ℕ) (hn : 1 ≤ n)
    (hshape : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hsm : SmoothProjP n F)
    (hG : G.Monic) (hH : H.Monic) (hGH : F = G * H) (hFn : F.natDegree = n) :
    G.natDegree = 0 ∨ H.natDegree = 0 := by
  classical
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨hg1, hh1⟩ := hc
  set g := G.natDegree
  set h := H.natDegree
  have hgh : g + h = n := by rw [← hFn, hGH, hG.natDegree_mul hH]
  have hΘ : homT F = homT G * homT H := by rw [hGH, map_mul]
  have hFd : (homT F).natDegree ≤ n := natDegree_homT_le F n hshape
  have hGne : homT G ≠ 0 := homT_ne_zero G hG
  have hHne : homT H ≠ 0 := homT_ne_zero H hH
  have hGlow : g ≤ (homT G).natDegree := le_natDegree_homT G hG
  have hHlow : h ≤ (homT H).natDegree := le_natDegree_homT H hH
  have hsum : (homT F).natDegree = (homT G).natDegree + (homT H).natDegree := by
    rw [hΘ, natDegree_mul hGne hHne]
  obtain ⟨hGd, hGm, hGtd⟩ := top_monic G hG (by omega)
  obtain ⟨hHd, hHm, hHtd⟩ := top_monic H hH (by omega)
  set Gt := (homT G).coeff g
  set Ht := (homT H).coeff h
  -- `F_n(1, ·) = G_top·H_top`, `F_{n−1}(1, ·) = G_top·H_sub + G_sub·H_top`
  have htop : topF n F = Gt * Ht := by
    have := coeff_mul_degree_add_degree (homT G) (homT H)
    rw [hGd, hHd] at this
    rw [topF_eq_homT, hΘ, ← hgh, this, leadingCoeff, leadingCoeff, hGd, hHd]
  have hsub : subTopF n F = Gt * (homT H).coeff (h - 1) + (homT G).coeff (g - 1) * Ht := by
    rw [subTopF_eq_homT n hn, hΘ, ← hgh]
    exact coeff_mul_sub_one _ _ g h (by omega) (by omega) hGd.le hHd.le
  by_cases hcop : IsCoprime Gt Ht
  · -- the resultant of `G` and `H` over `L[x]`
    set R := resultant G H
    by_cases hroot : ∃ x₀, R.eval x₀ = 0
    · obtain ⟨x₀, hx₀⟩ := hroot
      set Gs := G.map (evalRingHom x₀)
      set Hs := H.map (evalRingHom x₀)
      have hGs : Gs.natDegree = g := hG.natDegree_map _
      have hHs : Hs.natDegree = h := hH.natDegree_map _
      have hres : resultant Gs Hs = 0 := by
        have := resultant_map_map G H g h (evalRingHom x₀)
        show resultant Gs Hs Gs.natDegree Hs.natDegree = 0
        rw [hGs, hHs, this, coe_evalRingHom]; exact hx₀
      have hnc := ((resultant_eq_zero_iff).1 hres).2
      obtain ⟨y₀, hy1, hy2⟩ := exists_common_root Gs Hs (hG.map _).ne_zero hnc
      have hGv : evalAt G x₀ y₀ = 0 := hy1
      have hHv : evalAt H x₀ y₀ = 0 := hy2
      rcases hsm.1 x₀ y₀ (by rw [hGH, evalAt_mul, hGv, zero_mul]) with hx | hy
      · apply hx
        rw [hGH, dXL_mul, evalAt, Polynomial.map_add, eval_add, ← evalAt, ← evalAt, evalAt_mul, evalAt_mul,
          hGv, hHv, mul_zero, zero_mul, add_zero]
      · apply hy
        rw [hGH, derivative_mul, evalAt, Polynomial.map_add, eval_add, ← evalAt, ← evalAt, evalAt_mul, evalAt_mul,
          hGv, hHv, mul_zero, zero_mul, add_zero]
    · -- `R` is a nonzero constant: Bézout and the top weights
      simp only [not_exists] at hroot
      have hR0 : R ≠ 0 := fun h0 => hroot 0 (by rw [h0, eval_zero])
      have hRdeg : R.natDegree = 0 := by
        by_contra hne
        obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root R (fun h0 => hne (natDegree_eq_of_degree_eq_some h0))
        exact hroot x₀ hx₀
      obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_add_mul_eq_C_resultant G H (le_refl g) (le_refl h)
        (Or.inl (by omega))
      set c := R.coeff 0
      have hRc : R = Polynomial.C c := eq_C_of_natDegree_eq_zero hRdeg
      have hc0 : c ≠ 0 := fun h0 => hR0 (by rw [hRc, h0, map_zero])
      have hΘab : homT G * homT a + homT H * homT b = Polynomial.C (Polynomial.C c) := by
        rw [← map_mul, ← map_mul, ← map_add, hab]
        change homT (Polynomial.C R) = _
        rw [hRc, homT_CC]
      have hRHS0 : Polynomial.C (Polynomial.C c) ≠ (0 : L[X][X]) := by simpa using hc0
      have hadeg : a = 0 ∨ a.natDegree < h := by
        by_cases ha0 : a = 0
        · exact Or.inl ha0
        · right; exact (natDegree_lt_iff_degree_lt ha0).2 ha
      by_cases hA : homT a = 0
      · rw [hA, mul_zero, zero_add] at hΘab
        have hB : homT b ≠ 0 := fun hB => hRHS0 (by rw [← hΘab, hB, mul_zero])
        have := congrArg natDegree hΘab
        rw [natDegree_mul hHne hB, natDegree_C] at this
        omega
      · by_cases hB : homT b = 0
        · rw [hB, mul_zero, add_zero] at hΘab
          have := congrArg natDegree hΘab
          rw [natDegree_mul hGne hA, natDegree_C] at this
          omega
        · have hd1 : (homT G * homT a).natDegree = g + (homT a).natDegree := by
            rw [natDegree_mul hGne hA, hGd]
          have hd2 : (homT H * homT b).natDegree = h + (homT b).natDegree := by
            rw [natDegree_mul hHne hB, hHd]
          rcases lt_trichotomy (homT G * homT a).natDegree (homT H * homT b).natDegree with hlt | heq | hgt
          · have := congrArg natDegree hΘab
            rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_C] at this
            omega
          · -- equal top weights: `G_top·lc(Θa) + H_top·lc(Θb) = 0`
            set M := g + (homT a).natDegree
            have hcoef := congrArg (fun q => q.coeff M) hΘab
            simp only [coeff_add, coeff_C, show M ≠ 0 by omega, ↓reduceIte] at hcoef
            have e1 : (homT G * homT a).coeff M = Gt * (homT a).leadingCoeff := by
              rw [show M = (homT G).natDegree + (homT a).natDegree by omega, coeff_mul_degree_add_degree,
                leadingCoeff, hGd]
            have e2 : (homT H * homT b).coeff M = Ht * (homT b).leadingCoeff := by
              rw [show M = (homT H).natDegree + (homT b).natDegree by omega, coeff_mul_degree_add_degree,
                leadingCoeff, hHd]
            rw [e1, e2] at hcoef
            have hdvd : Ht ∣ Gt * (homT a).leadingCoeff :=
              ⟨-(homT b).leadingCoeff, by linear_combination hcoef⟩
            have hdvd' : Ht ∣ (homT a).leadingCoeff := hcop.symm.dvd_of_dvd_mul_left hdvd
            have hlc0 : (homT a).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hA
            have h1 := natDegree_le_of_dvd hdvd' hlc0
            have h2 : (homT a).leadingCoeff.natDegree ≤ a.natDegree := natDegreeY_homT_le a _
            have ha0 : a ≠ 0 := fun h0 => hA (by rw [h0, map_zero])
            rcases hadeg with h3 | h3
            · exact ha0 h3
            · omega
          · have := congrArg natDegree hΘab
            rw [natDegree_add_eq_left_of_natDegree_lt hgt, natDegree_C] at this
            omega
  · -- a common root of the top forms: a singular point at infinity
    obtain ⟨β, hβG, hβH⟩ := exists_common_root Gt Ht hGm.ne_zero hcop
    have hroot : (topF n F).IsRoot β := by rw [htop, IsRoot, eval_mul, hβG.eq_zero, zero_mul]
    rcases hsm.2 β hroot with hd | hs
    · apply hd
      refine eval_derivative_of_sq_dvd _ β ?_
      rw [htop, pow_two]
      exact mul_dvd_mul (dvd_iff_isRoot.2 hβG) (dvd_iff_isRoot.2 hβH)
    · apply hs
      rw [hsub, eval_add, eval_mul, eval_mul, hβG.eq_zero, hβH.eq_zero, zero_mul, mul_zero, add_zero]

end Risch.AlgC.M4

import Risch.GC.C5b.TabLin
import Risch.GC.C5b.FibSplit
import Risch.AlgC.M4.HenselZpT
import Risch.AlgC.M4.Recentre
import Mathlib.RingTheory.Nakayama

/-!
# ADR 0065 C5b-2, amendment B, shared lemma B-A (B1.2–B1.4): A's tube over `ℤ_p⟦t⟧`

For a table over `R = ℤ_p⟦t⟧` and `θ`, whose fibre mod `(p, t)` has a rank-one idempotent `ε̄` on which `θ̄ = λ̄`, with
`θ̄ − λ̄` invertible on `1 − ε̄` (B1.1's hypotheses, from `checkTube` and `checkSep`):
* `χ_θ = (X − λ)·G` with `G(λ) ∈ Rˣ` (M4's `hensel_zpt`, the lift of B1.1's factorization);
* `ε₀ := G(λ)⁻¹·G(θ)` is an idempotent with `θε₀ = λε₀` that reduces to `ε̄`.
-/

open Polynomial

namespace Risch.GC.C5b

/-- `θε = λε` gives `P(θ)ε = P(λ)ε`. -/
theorem aeval_mul_of_eigen {S A : Type*} [CommRing S] [CommRing A] [Algebra S A] (θ ε : A) (lam : S)
    (h : θ * ε = lam • ε) (P : S[X]) : aeval θ P * ε = P.eval lam • ε := by
  have hpow : ∀ k : ℕ, θ ^ k * ε = lam ^ k • ε := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ, mul_comm (lam ^ k)]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, add_mul, hP, hQ, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, mul_assoc, hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul]

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {𝒯 : Table (PowerSeries ℤ_[p]) n}

local notation "ρ" => Risch.AlgC.M4.redPS (p := p)

/-- Reduction commutes with evaluating a polynomial at an element. -/
theorem map_aeval (θ : TabAlg 𝒯) (P : (PowerSeries ℤ_[p])[X]) :
    TabAlg.map ρ (aeval θ P) = aeval (TabAlg.map ρ θ) (P.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext r m
  rw [RingHom.comp_apply, RingHom.comp_apply, TabAlg.coord_map, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul, TabAlg.coord_smul, map_mul, TabAlg.coord_one, TabAlg.coord_one]
  rw [show (𝒯.map ρ).z = 𝒯.z from rfl]
  split_ifs <;> simp

theorem map_smul' (r : PowerSeries ℤ_[p]) (u : TabAlg 𝒯) : TabAlg.map ρ (r • u) = ρ r • TabAlg.map ρ u := by
  ext m; simp only [TabAlg.coord_map, TabAlg.coord_smul, map_mul]

/-- **B1.2–B1.3**: the idempotent of A's tube. -/
theorem exists_tube_idem (θ : TabAlg 𝒯) (εb ηb : TabAlg (𝒯.map ρ)) (lamb : ZMod p)
    (hε : εb * εb = εb) (hε0 : εb ≠ 0) (hrk : ∀ u, ∃ c : ZMod p, u * εb = c • εb)
    (hθ : TabAlg.map ρ θ * εb = lamb • εb)
    (hsep : (TabAlg.map ρ θ - algebraMap (ZMod p) _ lamb) * ηb = 1 - εb) :
    ∃ (lam : PowerSeries ℤ_[p]) (ε₀ : TabAlg 𝒯), ρ lam = lamb ∧ ε₀ * ε₀ = ε₀ ∧ θ * ε₀ = lam • ε₀ ∧
      TabAlg.map ρ ε₀ = εb := by
  classical
  -- B1.1 in the fibre
  obtain ⟨Gb, hfac, hGb⟩ := charpoly_tube_split εb (TabAlg.map ρ θ) ηb lamb hε hε0 hrk hθ hsep
  rw [TabAlg.charpoly_lmul] at hfac
  set χ := (TabAlg.mulMat θ).charpoly
  have hχm : χ.Monic := Matrix.charpoly_monic _
  have hred : Risch.AlgC.M4.redPT χ = (X - C lamb) * Gb := by
    rw [Risch.AlgC.M4.redPT, ← TabAlg.charpoly_map', hfac]
  have hGbm : Gb.Monic := by
    have h1 : ((X - C lamb) * Gb).Monic := hred ▸ hχm.map _
    exact (monic_X_sub_C lamb).of_mul_monic_left h1
  -- B1.2: lift the factorization
  have hcop : IsCoprime (X - C lamb) Gb := by
    rw [(irreducible_X_sub_C lamb).coprime_iff_not_dvd, dvd_iff_isRoot]; exact hGb
  obtain ⟨Rf, hRm, hRred, hRprod⟩ := Risch.AlgC.M4.hensel_zpt χ hχm (ι := Bool)
    (fun b => if b then X - C lamb else Gb) (fun b => by cases b <;> simp [hGbm, monic_X_sub_C])
    (fun b c hbc => by
      cases b <;> cases c
      · exact absurd rfl hbc
      · simpa using hcop.symm
      · simpa using hcop
      · exact absurd rfl hbc)
    (by rw [Fintype.prod_bool]; simpa using hred)
  rw [Fintype.prod_bool] at hRprod
  have hRt : Risch.AlgC.M4.redPT (Rf true) = X - C lamb := by simpa using hRred true
  have hRf : Risch.AlgC.M4.redPT (Rf false) = Gb := by simpa using hRred false
  -- the linear factor is `X − λ`
  set c := (Rf true).coeff 0
  have hdeg1 : (Rf true).natDegree = 1 := by
    have h := (hRm true).natDegree_map ρ
    rw [← Risch.AlgC.M4.redPT, hRt, natDegree_X_sub_C] at h
    exact h.symm
  have hlin : Rf true = X - C (-c) := by
    rw [(hRm true).eq_X_add_C hdeg1, map_neg, sub_neg_eq_add]
  have hlam : ρ (-c) = lamb := by
    have h := congrArg (fun q : (ZMod p)[X] => q.coeff 0) hRt
    simp only [Risch.AlgC.M4.redPT, coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at h
    rw [map_neg, h, neg_neg]
  set lam := -c
  set G := Rf false
  have hχ : χ = (X - C lam) * G := by rw [hRprod, hlin]
  -- `G(λ)` is a unit
  have hGred : G.map ρ = Gb := hRf
  have hGu : IsUnit (G.eval lam) := by
    refine Risch.AlgC.M4.isUnit_of_redPS_ne_zero _ ?_
    rw [← eval₂_hom, ← eval_map, hGred, hlam]; exact hGb
  -- Cayley–Hamilton: `θ·G(θ) = λ·G(θ)`
  have hCH : aeval θ χ = 0 := TabAlg.aeval_charpoly θ
  rw [hχ, map_mul, map_sub, aeval_X, aeval_C] at hCH
  have hθG : θ * aeval θ G = lam • aeval θ G := by
    rw [Algebra.smul_def, ← sub_eq_zero, ← sub_mul]; exact hCH
  -- the idempotent
  obtain ⟨u, hu⟩ := hGu
  set ε₀ := ((↑u⁻¹ : PowerSeries ℤ_[p])) • aeval θ G
  have hidem : ε₀ * ε₀ = ε₀ := by
    obtain ⟨H, hH⟩ := X_sub_C_dvd_sub_C_eval (p := G) (a := lam)
    have hG : aeval θ G = algebraMap _ _ (G.eval lam) + (θ - algebraMap _ _ lam) * aeval θ H := by
      have := congrArg (aeval θ) hH
      rw [map_sub, aeval_C, map_mul, map_sub, aeval_X, aeval_C] at this
      rw [← this]; ring
    have hsq : aeval θ G * aeval θ G = G.eval lam • aeval θ G := by
      have h0 : (θ - algebraMap _ _ lam) * aeval θ G = 0 := by
        rw [sub_mul, hθG, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_self]
      calc aeval θ G * aeval θ G
          = aeval θ G * (algebraMap _ _ (G.eval lam) + (θ - algebraMap _ _ lam) * aeval θ H) := by
            rw [← hG]
        _ = G.eval lam • aeval θ G + ((θ - algebraMap _ _ lam) * aeval θ G) * aeval θ H := by
            rw [Algebra.smul_def, mul_add, mul_comm (aeval θ G) (algebraMap _ _ _),
              mul_left_comm (aeval θ G) (θ - _), ← mul_assoc]
        _ = G.eval lam • aeval θ G := by rw [h0, zero_mul, add_zero]
    simp only [ε₀]
    rw [smul_mul_smul_comm, hsq, smul_smul, mul_assoc, ← hu, Units.inv_mul, mul_one]
  have hθε : θ * ε₀ = lam • ε₀ := by
    simp only [ε₀]; rw [mul_smul_comm, hθG, smul_comm]
  refine ⟨lam, ε₀, hlam, hidem, hθε, ?_⟩
  -- the reduction is `ε̄`
  set e' := TabAlg.map ρ ε₀
  have he'2 : e' * e' = e' := by rw [← map_mul, hidem]
  have hθe : TabAlg.map ρ θ * e' = lamb • e' := by rw [← map_mul, hθε, map_smul', hlam]
  have he' : e' = ρ (↑u⁻¹ : PowerSeries ℤ_[p]) • aeval (TabAlg.map ρ θ) Gb := by
    show TabAlg.map ρ (((↑u⁻¹ : PowerSeries ℤ_[p])) • aeval θ G) = _
    rw [map_smul', map_aeval, hGred]
  -- `e' = ε̄ e'`: the separator kills `(1 − ε̄)e'`
  have h1 : e' = εb * e' := by
    have h := congrArg (· * e') hsep
    rw [mul_comm (TabAlg.map ρ θ - _) ηb, mul_assoc, sub_mul, hθe, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, sub_self, mul_zero, sub_mul, one_mul] at h
    exact (sub_eq_zero.1 h.symm)
  -- `ε̄ e' = ε̄`: on `ε̄`, `Ḡ(θ̄) = Ḡ(λ̄)`
  have h2 : εb * e' = εb := by
    rw [he', mul_smul_comm, mul_comm, aeval_mul_of_eigen _ _ _ (by rw [mul_comm] at hθ ⊢; exact hθ) Gb, smul_smul]
    have : ρ (↑u⁻¹ : PowerSeries ℤ_[p]) * Gb.eval lamb = 1 := by
      rw [← hGred, ← hlam, eval_map, eval₂_hom, ← map_mul, ← hu, Units.inv_mul, map_one]
    rw [this, one_smul]
  rw [h1, h2]

/-- The kernel of `ρ` lies in the Jacobson radical (`ℤ_p⟦t⟧` is local). -/
theorem ker_redPS_le_jacobson : RingHom.ker ρ ≤ (⊥ : Ideal (PowerSeries ℤ_[p])).jacobson := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  intro r hr
  rw [RingHom.mem_ker] at hr
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (hu.map ρ).ne_zero hr

/-- `ρ` is onto (constant lifts). -/
theorem redPS_lift (c : ZMod p) : ρ (PowerSeries.C (c.val : ℤ_[p])) = c := by
  simp [Risch.AlgC.M4.redPS]

/-- **B1.4**: A's tube has rank one: `uε₀ = ι₀(u)·ε₀`, with `ι₀` a ring homomorphism reducing to `Ā`. -/
theorem exists_iota (ε₀ : TabAlg 𝒯) (hidem : ε₀ * ε₀ = ε₀) (εb : TabAlg (𝒯.map ρ)) (hred : TabAlg.map ρ ε₀ = εb)
    (hε0 : εb ≠ 0) (hrk : ∀ u, ∃ c : ZMod p, u * εb = c • εb) :
    ∃ ι₀ : TabAlg 𝒯 →+* PowerSeries ℤ_[p], (∀ u, u * ε₀ = ι₀ u • ε₀) ∧
      ∀ u (c : ZMod p), TabAlg.map ρ u * εb = c • εb → ρ (ι₀ u) = c := by
  classical
  -- uniqueness: some coordinate of `ε₀` is a unit
  obtain ⟨k, hk⟩ : ∃ k, TabAlg.coord εb k ≠ 0 := by
    by_contra h; push Not at h; exact hε0 (TabAlg.ext fun m => by rw [h m]; rfl)
  have hku : IsUnit (TabAlg.coord ε₀ k) := by
    refine Risch.AlgC.M4.isUnit_of_redPS_ne_zero _ ?_
    rw [← TabAlg.coord_map, hred]; exact hk
  have huniq : ∀ r s : PowerSeries ℤ_[p], r • ε₀ = s • ε₀ → r = s := by
    intro r s h
    have := congrArg (fun v => TabAlg.coord v k) h
    simp only [TabAlg.coord_smul] at this
    exact hku.mul_right_cancel this
  -- Nakayama: `ε₀𝒜 = R·ε₀`
  set M := LinearMap.range (Algebra.lmul (PowerSeries ℤ_[p]) (TabAlg 𝒯) ε₀)
  have hMfg : M.FG := by
    change (LinearMap.range _).FG
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map _
  have hle : M ≤ (PowerSeries ℤ_[p] ∙ ε₀) ⊔ RingHom.ker ρ • M := by
    rintro _ ⟨u, rfl⟩
    change ε₀ * u ∈ _
    obtain ⟨c, hc⟩ := hrk (TabAlg.map ρ u)
    set r₀ := PowerSeries.C (c.val : ℤ_[p])
    have hw : TabAlg.map ρ (u * ε₀ - r₀ • ε₀) = 0 := by
      rw [map_sub, map_mul, map_smul', hred, redPS_lift, hc, sub_self]
    have hwε : ε₀ * (u * ε₀ - r₀ • ε₀) = u * ε₀ - r₀ • ε₀ := by
      rw [mul_sub, mul_smul_comm, hidem, mul_left_comm, hidem]
    have hsplit : ε₀ * u = r₀ • ε₀ + ε₀ * (u * ε₀ - r₀ • ε₀) := by
      rw [hwε, mul_comm ε₀ u]; abel
    rw [hsplit]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    -- `ε₀ * w` with every coordinate of `w` in `ker ρ`
    set w := u * ε₀ - r₀ • ε₀
    have hwc : ∀ m, TabAlg.coord w m ∈ RingHom.ker ρ := fun m => by
      rw [RingHom.mem_ker, ← TabAlg.coord_map, hw]; rfl
    have hwsum : w = ∑ m, TabAlg.coord w m • TabAlg.basis m := (TabAlg.basis.sum_repr w).symm
    rw [hwsum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem_smul (hwc m) ⟨TabAlg.basis m, rfl⟩
  have hM := Submodule.le_of_le_smul_of_le_jacobson_bot hMfg ker_redPS_le_jacobson hle
  have hex : ∀ u : TabAlg 𝒯, ∃ r : PowerSeries ℤ_[p], u * ε₀ = r • ε₀ := by
    intro u
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hM ⟨u, mul_comm ε₀ u⟩)
    exact ⟨r, hr.symm⟩
  choose ι hι using hex
  have hι1 : ι 1 = 1 := huniq _ _ (by rw [← hι, one_mul, one_smul])
  have hιmul : ∀ u v, ι (u * v) = ι u * ι v := fun u v => huniq _ _ (by
    rw [← hι, mul_assoc, hι, mul_smul_comm, hι, smul_smul, mul_comm (ι v)])
  have hιadd : ∀ u v, ι (u + v) = ι u + ι v := fun u v => huniq _ _ (by rw [← hι, add_mul, hι, hι, add_smul])
  have hι0 : ι 0 = 0 := huniq _ _ (by rw [← hι, zero_mul, zero_smul])
  refine ⟨⟨⟨⟨ι, hι1⟩, hιmul⟩, hι0, hιadd⟩, hι, fun u c hc => ?_⟩
  -- the reduction of `ι₀(u)`
  have h := congrArg (TabAlg.map ρ) (hι u)
  rw [map_mul, hred, map_smul', hred, hc] at h
  have : (ρ (ι u) - c) • εb = 0 := by rw [sub_smul, ← h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hε0)

end Risch.GC.C5b

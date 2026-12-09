import Risch.AlgC.M4.Step234d
import Risch.AlgC.M4.ReducedTube
import Risch.AlgC.M4.HenselZpT

/-!
# ADR 0062 PK′, steps 2–4: the tubes, Lemma 6, the CRT and step 4

* smoothness of `F̄` over `ZMod p`'s algebraic closure from H4 (over `𝓀[ℚ̄_p]`);
* the tubes: the reduced fibre `F̄(x̄_A, y)` is a product of powers of distinct monic irreducibles, lifted by Lemma 5;
  `y − yb_A` is one of them (A's tube);
* in each tube the reduced norm of `Ψ̄` has order `Nd·deg` (the zero count), so Lemma 6 gives `R̄_q ∣ ψ̄ − t^{Nd}·s_q`;
  the CRT gives `ψ̄ ≡ t^{Nd}·s (mod F̄(x̄_A + t, y))`, and step 4's degree argument gives the conclusion.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

/-- Smoothness descends along a field embedding. -/
theorem smoothProjP_of_map {L L' : Type} [Field L] [Field L'] (f : L →+* L') (n : ℕ) (P : L[X][X])
    (h : SmoothProjP n (P.map (mapRingHom f))) : SmoothProjP n P := by
  refine ⟨fun ξ η h0 => ?_, fun β hβ => ?_⟩
  · have h0' : evalAt (P.map (mapRingHom f)) (f ξ) (f η) = 0 := by rw [← evalAt_map_hom, h0, map_zero]
    rcases h.1 _ _ h0' with hx | hy
    · left; intro hz; apply hx; rw [dXL_map, ← evalAt_map_hom, hz, map_zero]
    · right; intro hz; apply hy; rw [derivative_map, ← evalAt_map_hom, hz, map_zero]
  · have hβ' : (topF n (P.map (mapRingHom f))).IsRoot (f β) := by
      rw [topF_map, IsRoot, eval_map, eval₂_at_apply, hβ.eq_zero, map_zero]
    rcases h.2 _ hβ' with hd | hs
    · left; intro hz; apply hd; rw [topF_map, derivative_map, eval_map, eval₂_at_apply, hz, map_zero]
    · right; intro hz; apply hs; rw [subTopF_map, eval_map, eval₂_at_apply, hz, map_zero]

variable {p : ℕ} [Fact p.Prime]

/-- **`F̄` is smooth over `ZMod p`'s algebraic closure.** -/
theorem smooth_redB_closure (Fb : (ZMod p)[X][X]) (n : ℕ)
    (h : SmoothProjP n (Fb.map (mapRingHom Risch.JacK.zmodK))) :
    SmoothProjP n (Fb.map (mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) := by
  let _ : Algebra (ZMod p) (Valued.ResidueField (PadicAlgCl p)) := (Risch.JacK.zmodK (p := p)).toAlgebra
  let φ : AlgebraicClosure (ZMod p) →ₐ[ZMod p] Valued.ResidueField (PadicAlgCl p) := IsAlgClosed.lift
  refine smoothProjP_of_map φ.toRingHom n _ ?_
  rw [Polynomial.map_map, mapRingHom_comp]
  have : φ.toRingHom.comp (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) = Risch.JacK.zmodK :=
    φ.comp_algebraMap
  rw [this]; exact h

/-- **The tubes.** -/
theorem exists_tubes (P : (PowerSeries ℤ_[p])[X]) (hP : P.Monic) (yb : ZMod p) (hroot : (redPT P).IsRoot yb) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), ∃ (Rf : ι → (PowerSeries ℤ_[p])[X]) (qf : ι → (ZMod p)[X])
      (e : ι → ℕ) (qA : ι),
      (∀ i, (Rf i).Monic) ∧ P = ∏ i, Rf i ∧ (∀ i, Irreducible (qf i) ∧ (qf i).Monic) ∧
      (∀ i, redPT (Rf i) = qf i ^ e i) ∧ (Pairwise fun i j => IsCoprime (redPT (Rf i)) (redPT (Rf j))) ∧
      (∀ q, q ≠ qA → IsCoprime (redPT (Rf q)) (X - Polynomial.C yb)) := by
  classical
  set P0 := redPT P
  have hP0 : P0.Monic := hP.map _
  set S := (UniqueFactorizationMonoid.normalizedFactors P0).toFinset
  obtain ⟨hfac, hmem⟩ := exists_primePow_factorization P0 hP0
  set cnt := fun q => (UniqueFactorizationMonoid.normalizedFactors P0).count q
  -- distinct members of `S` are coprime
  have hcopS : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → IsCoprime q q' := by
    intro q hq q' hq' hne
    refine ((hmem q hq).1.coprime_iff_not_dvd).2 fun hdvd => hne ?_
    exact eq_of_monic_of_associated (hmem q hq).2 (hmem q' hq').2
      ((hmem q hq).1.associated_of_dvd (hmem q' hq').1 hdvd)
  -- Lemma 5
  obtain ⟨Rf, hRm, hRred, hRprod⟩ := hensel_zpt P hP (fun q : S => q.1 ^ cnt q.1)
    (fun q => ((hmem q.1 q.2).2).pow _)
    (fun q q' hne => (hcopS q.1 q.2 q'.1 q'.2 (fun h => hne (Subtype.ext h))).pow)
    (by change P0 = _; rw [hfac]; exact (Finset.prod_coe_sort S fun q => q ^ cnt q).symm)
  -- A's tube
  have hlin : Irreducible (X - Polynomial.C yb) := irreducible_X_sub_C yb
  obtain ⟨qA, hqA, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hP0.ne_zero hlin
    (dvd_iff_isRoot.2 hroot)
  have hqAeq : qA = X - Polynomial.C yb :=
    (eq_of_monic_of_associated (monic_X_sub_C yb) (hmem qA (Multiset.mem_toFinset.2 hqA)).2 hassoc).symm
  refine ⟨S, inferInstance, inferInstance, Rf, fun q => q.1, fun q => cnt q.1, ⟨qA, Multiset.mem_toFinset.2 hqA⟩,
    hRm, hRprod, fun q => hmem q.1 q.2, hRred, fun q q' hne => ?_, fun q hq => ?_⟩
  · show IsCoprime (redPT (Rf q)) (redPT (Rf q'))
    rw [hRred, hRred]
    exact (hcopS q.1 q.2 q'.1 q'.2 (fun h => hne (Subtype.ext h))).pow
  · rw [hRred, ← hqAeq]
    exact (hcopS q.1 q.2 qA (Multiset.mem_toFinset.2 hqA) (fun h => hq (Subtype.ext h))).pow_left

end Risch.AlgC.M4

import Risch.GC.C6.C5b.BZ
import Risch.AlgC.M4.Step234b

/-!
# ADR 0065 C5b-2, amendment B, B3.6–B3.7: the count, and Weierstrass

* For each finite place `v`, the ring homomorphisms `O → ℂ_p` over `τ` killing `v`: `[O/v : K]` of them.
* Over `K`, at the points of `E` (`E(v) > 0`, these homomorphisms): the values `t₀ = χ(x) − x_A` are pairwise distinct
  and lie in the open disc, and `ord_{t₀} ι₀(ψ̂) ≥ N·E(v)`; summing, `ι₀(ψ̂)` has at least `N·d` zeros in the disc, so
  by Weierstrass `t^{Nd}` divides its reduction (B3.7).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime] (τ : K →+* ℂ_[p])
  (D : Curve K) [Fact (Irreducible D.toPolyK)]

/-- **The points over `v`**: a finite set of ring homomorphisms `O → ℂ_p` over `τ` killing `v`, of size `[O/v : K]`
(M4's `ncard_overPlC` count, without a plane model). -/
theorem exists_points (v : HeightOneSpectrum (Risch.GC.K.OC D)) :
    ∃ S : Finset (Risch.GC.K.OC D →+* ℂ_[p]), S.card = Module.finrank K (Risch.GC.K.OC D ⧸ v.asIdeal) ∧
      ∀ χ ∈ S, χ.comp (algebraMap K (Risch.GC.K.OC D)) = τ ∧ ∀ g ∈ v.asIdeal, χ g = 0 := by
  classical
  have := v.isMaximal
  let := Ideal.Quotient.field v.asIdeal
  have := Risch.AlgC.M4.kappa_finite D v
  let : Algebra K ℂ_[p] := τ.toAlgebra
  set φ : ((Risch.GC.K.OC D ⧸ v.asIdeal) →ₐ[K] ℂ_[p]) → (Risch.GC.K.OC D →+* ℂ_[p]) := fun h =>
    (h : (Risch.GC.K.OC D ⧸ v.asIdeal) →+* ℂ_[p]).comp (Ideal.Quotient.mk v.asIdeal)
  have hinj : Function.Injective φ := fun h h' e => by
    apply AlgHom.toRingHom_injective
    exact RingHom.ext fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (fun f => f y) e
  refine ⟨Finset.univ.image φ, ?_, fun χ hχ => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  · obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hχ
    refine ⟨RingHom.ext fun c => ?_, fun g hg => ?_⟩
    · show h (Ideal.Quotient.mk v.asIdeal (algebraMap K (Risch.GC.K.OC D) c)) = τ c
      rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply, h.commutes]; rfl
    · show h (Ideal.Quotient.mk v.asIdeal g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg, map_zero]

end Generic

/-- A finite partial sum of a nonnegative function bounds its `finsum`. -/
theorem sum_le_finsum {α : Type*} (g : α → ℕ∞) (hg : (Function.support g).Finite) (s : Finset α) :
    ∑ x ∈ s, g x ≤ ∑ᶠ x, g x := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := s ∪ hg.toFinset) (by
    intro x hx; rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr hx)]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_left

section Count

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

/-- `t₀ = χ(x) − x_A` at a point `(v, χ)`. -/
noncomputable def ptT (x : Σ _ : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.OC C →+* ℂ_[R.p]) : ℂ_[R.p] :=
  x.2 (Risch.AlgC.M4.xOC C) - Risch.AlgC.M4.embC σ xA

theorem ptT_spec (x : Σ _ : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.OC C →+* ℂ_[R.p]) :
    x.2 (algebraMap (Polynomial K) (Risch.GC.K.OC C) X) = Risch.AlgC.M4.embC σ xA + ptT R σ xA x := by
  simp only [ptT, Risch.AlgC.M4.xOC]; ring

include hR in
/-- **B3.4, B3.6's points.** The points `(v, χ)` of `E` (`[O/v : K]` per place): in A's disc, on `ε₀`, with distinct
`t₀`, and `Σ E(v) = d` over them. -/
theorem points_data (hxAi : R.isInt xA = true) (a : List K) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (ε : List (ZMod R.p)) (θ : List (Poly K)) (η : List (ZMod R.p)) (hS : checkSepK R C.n mc xA a ε θ η = true)
    (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (lget θ i)) * B.elemR C i)
    (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (d : ℕ)
    (hix : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C)) xA d)
    (hiθ : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E θO) (thetaAK C.n xA θ a) d) :
    ∃ P : Finset (Σ _ : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.OC C →+* ℂ_[R.p]),
      (∀ x ∈ P, E (.inl x.1) ≠ 0 ∧ ∀ g ∈ x.1.asIdeal, x.2 g = 0) ∧
      ∃ hPK : ∀ x ∈ P, x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ,
      ∃ hnorm : ∀ x ∈ P, ‖ptT R σ xA x‖ < 1,
      (∀ x (hx : x ∈ P), chiHat (hχK := ⟨hPK x hx⟩) R σ hR hA hgood xA hxA x.2 (ptT R σ xA x) (hnorm x hx) (ptT_spec R σ xA x) ε₀ = 1) ∧
      Set.InjOn (ptT R σ xA (C := C)) (P : Set _) ∧ ∑ x ∈ P, (E (.inl x.1)).toNat = d := by
  classical
  have hθ := theta_int R σ hR (mc := mc) xA a ε θ η hS
  have hTAi : R.isInt (thetaAK C.n xA θ a) = true :=
    (hR.isInt_iff _).2 (norm_thetaA_le R σ hR (C := C) xA hxA a ha θ hθ)
  set suppF := E.support.preimage Sum.inl Sum.inl_injective.injOn
  choose S hScard hSspec using fun v => exists_points (Risch.AlgC.M4.embC σ) C v
  set P := suppF.sigma S
  set F := ptT R σ xA (C := C)
  have hmemP : ∀ x ∈ P, E (.inl x.1) ≠ 0 ∧ ∀ g ∈ x.1.asIdeal, x.2 g = 0 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.1 hx
    exact ⟨Finsupp.mem_support_iff.1 (Finset.mem_preimage.1 hx1), (hSspec x.1 x.2 hx2).2⟩
  -- over `K` the points carry `χ|_K = embC σ` (`exists_points`); over `ℚ` it was automatic
  have hPK : ∀ x ∈ P, x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ := fun x hx =>
    (hSspec x.1 x.2 (Finset.mem_sigma.1 hx).2).1
  have hnorm : ∀ x ∈ P, ‖F x‖ < 1 := fun x hx => by
    haveI : Fact (x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ) := ⟨hPK x hx⟩
    exact disc_chi R σ hR E hE0 x.1 (hmemP x hx).1 x.2 (hmemP x hx).2 (Risch.AlgC.M4.xOC C) xA hxAi d hix
  have hεx : ∀ x (hx : x ∈ P), chiHat (hχK := ⟨hPK x hx⟩) R σ hR hA hgood xA hxA x.2 (F x) (hnorm x hx)
      (ptT_spec R σ xA x) ε₀ = 1 := fun x hx => by
    haveI : Fact (x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ) := ⟨hPK x hx⟩
    exact chiHat_eps R σ hR hA hgood xA hxA x.2 (F x) (hnorm x hx) (ptT_spec R σ xA x) a ha ε θ η hS θO hθO ε₀
      hidem hred (disc_chi R σ hR E hE0 x.1 (hmemP x hx).1 x.2 (hmemP x hx).2 θO _ hTAi d hiθ)
  have hval : ∀ x (hx : x ∈ P) (g : zpO R σ hR hA hgood),
      x.2 g = evAt (F x) (hnorm x hx) (ι₀ (hatS R σ hR hA hgood xA hxA g)) := fun x hx g => by
    haveI : Fact (x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ) := ⟨hPK x hx⟩
    rw [evAt_iota R σ hR hA hgood xA hxA x.2 (F x) (hnorm x hx) (ptT_spec R σ xA x) ι₀ ε₀ hι (hεx x hx), chiHat_hatS]
  refine ⟨P, hmemP, hPK, hnorm, hεx, ?_, ?_⟩
  · intro x hx y hy hxy
    have hzp : ∀ g : zpO R σ hR hA hgood, x.2 g = y.2 g := fun g => by
      rw [hval x hx, hval y hy]
      simp only [show F x = F y from hxy]
    have hfun : x.2 = y.2 := RingHom.ext fun g => by
      obtain ⟨m, hm, hmem⟩ := exists_nat_mul_mem_zpO R σ hR hA hgood g
      have := hzp ⟨_, hmem⟩
      simp only [map_mul, map_natCast] at this
      exact mul_left_cancel₀ (by exact_mod_cast hm) this
    have hker : ∀ z ∈ P, RingHom.ker z.2 = z.1.asIdeal := fun z hz => by
      have hle : z.1.asIdeal ≤ RingHom.ker z.2 := fun g hg => (hmemP z hz).2 g hg
      exact (z.1.isMaximal.eq_of_le (RingHom.ker_ne_top z.2) hle).symm
    have h1 : x.1 = y.1 := HeightOneSpectrum.ext (by rw [← hker x hx, ← hker y hy, hfun])
    exact Sigma.ext h1 (heq_of_eq hfun)
  · rw [show P = suppF.sigma S from rfl, Finset.sum_sigma, Risch.AlgC.M4.d_eq C R σ hR E xA d hix]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.sum_const, hScard, smul_eq_mul]; ring

include hR in
/-- **B3.6–B3.7**: `t^{Nd}` divides the reduction of `ι₀(ψ̂)`. -/
theorem dvd_red_iota_psi (hxAi : R.isInt xA = true) (a : List K) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (ε : List (ZMod R.p)) (θ : List (Poly K)) (η : List (ZMod R.p)) (hS : checkSepK R C.n mc xA a ε θ η = true)
    (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (lget θ i)) * B.elemR C i)
    (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (d : ℕ)
    (hix : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C)) xA d)
    (hiθ : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E θO) (thetaAK C.n xA θ a) d)
    (N : ℕ) (ψ : zpO R σ hR hA hgood)
    (hψv : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), (ψ : Risch.GC.K.OC C) ∈ v.asIdeal ^ (N * (E (.inl v)).toNat)) :
    (PowerSeries.X : PowerSeries (ZMod R.p)) ^ (N * d) ∣
      PowerSeries.map PadicInt.toZMod (ι₀ (hatS R σ hR hA hgood xA hxA ψ)) := by
  classical
  set f := ι₀ (hatS R σ hR hA hgood xA hxA ψ)
  by_cases hf0 : PowerSeries.map PadicInt.toZMod f = 0
  · rw [hf0]; exact dvd_zero _
  obtain ⟨P, hmemP, hPK, hnorm, hεx, hinj, hsum⟩ := points_data R σ hR hA hgood xA hxA hxAi a ha ε θ η hS θO hθO ε₀ hidem
    hred ι₀ hι E hE0 d hix hiθ
  set F := ptT R σ xA (C := C)
  have hord : ∀ x (hx : x ∈ P), ((N * (E (.inl x.1)).toNat : ℕ) : ℕ∞) ≤ Risch.AlgC.M4.orderAt (F x) f :=
    fun x hx => by
    haveI : Fact (x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ) := ⟨hPK x hx⟩
    exact le_orderAt_psi R σ hR hA hgood xA hxA x.2 (F x) (hnorm x hx) (ptT_spec R σ xA x) ι₀ ε₀ hι (hεx x hx) x.1
      (hmemP x hx).2 _ ψ (hψv x.1)
  have hsumP : (∑ x ∈ P, ((N * (E (.inl x.1)).toNat : ℕ) : ℕ∞)) = ((N * d : ℕ) : ℕ∞) := by
    rw [← Nat.cast_sum, ← Finset.mul_sum, hsum]
  have hfin := Risch.AlgC.M4.orderAt_support_finite f hf0
  have hle : ((N * d : ℕ) : ℕ∞) ≤ ∑ᶠ t₀ : {t : ℂ_[R.p] // ‖t‖ < 1}, Risch.AlgC.M4.orderAt t₀.1 f := by
    rw [← hsumP]
    calc ∑ x ∈ P, ((N * (E (.inl x.1)).toNat : ℕ) : ℕ∞)
        ≤ ∑ x ∈ P, Risch.AlgC.M4.orderAt (F x) f := Finset.sum_le_sum fun x hx => hord x hx
      _ = ∑ x ∈ P.attach, Risch.AlgC.M4.orderAt (⟨F x.1, hnorm x.1 x.2⟩ : {t : ℂ_[R.p] // ‖t‖ < 1}).1 f :=
          (Finset.sum_attach P _).symm
      _ = ∑ t ∈ P.attach.image (fun x => (⟨F x.1, hnorm x.1 x.2⟩ : {t : ℂ_[R.p] // ‖t‖ < 1})),
            Risch.AlgC.M4.orderAt t.1 f := by
          rw [Finset.sum_image]
          intro x _ y _ hxy
          exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
      _ ≤ _ := sum_le_finsum _ hfin _
  rw [← Risch.AlgC.M4.weierstrass_count' f hf0] at hle
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  exact PowerSeries.le_order_iff.1 hle m (by exact_mod_cast hm)

end Count

end Risch.GC.C5b.OverK

import Risch.GC.C6.C5b.BZ2
import Risch.GC.C6.C5b.BJ3

/-!
# ADR 0065 C5b-3: step 5 of Theorem CK′ (amendment B, B.4a (i) and (iii))

* `ι₀` is `ℤ_p⟦t⟧`-linear, and `ι₀(ŵᵢ)(0) = aᵢ` exactly (B1.5);
* the zero count with equality: at the points of `E`, `ord_{t₀} ι₀(ψ̂) = N·E(v)`, and `ι₀(ψ̂)` has no other zeros in
  the disc (B.4a (i));
* `W(s) = u_x(x_A + s)` vanishes to order `≥ E(v)` at each point, so `Wᴺ ∣ S` (M4's `dvd_of_orderAt_le`);
* `W = sᵈ ⇒ E = d·A` (B.4a (iii)).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- A finite count with lower bounds that sum to the total is exact, and vanishes off the points. -/
theorem eq_of_finsum_eq {α : Type*} (g : α → ℕ∞) (hg : (Function.support g).Finite) (s : Finset α) (lb : α → ℕ)
    (hlb : ∀ x ∈ s, (lb x : ℕ∞) ≤ g x) (hsum : ∑ᶠ x, g x = ((∑ x ∈ s, lb x : ℕ) : ℕ∞)) :
    (∀ x ∈ s, g x = lb x) ∧ ∀ x, x ∉ s → g x = 0 := by
  classical
  set T := s ∪ hg.toFinset
  have hT : ∑ᶠ x, g x = ∑ x ∈ T, g x := finsum_eq_sum_of_support_subset g (by
    intro x hx; rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr hx)
  have hfin : ∀ x ∈ T, g x ≠ ⊤ := fun x hx h => by
    have : g x ≤ ∑ x ∈ T, g x := Finset.single_le_sum (f := g) (fun _ _ => zero_le) hx
    rw [← hT, hsum, h] at this
    exact ENat.natCast_ne_top _ (top_le_iff.1 this)
  choose! m hm using fun x (hx : x ∈ T) => ENat.ne_top_iff_exists.1 (hfin x hx)
  have hsT : s ⊆ T := Finset.subset_union_left
  have hlbm : ∀ x ∈ s, lb x ≤ m x := fun x hx => by
    have := hlb x hx; rw [← hm x (hsT hx)] at this; exact_mod_cast this
  have hsumT : ∑ x ∈ T, m x = ∑ x ∈ s, lb x := by
    have h := hsum; rw [hT, ← Finset.sum_congr rfl fun x hx => hm x hx] at h; exact_mod_cast h
  have hsplit : ∑ x ∈ T, m x = ∑ x ∈ s, m x + ∑ x ∈ T \ s, m x := by
    rw [← Finset.sum_sdiff hsT, add_comm]
  have hle : ∑ x ∈ s, lb x ≤ ∑ x ∈ s, m x := Finset.sum_le_sum hlbm
  have hrest : ∑ x ∈ T \ s, m x = 0 := by omega
  have hseq : ∑ x ∈ s, m x = ∑ x ∈ s, lb x := by omega
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hm x (hsT hx)]
    congr 1
    exact ((Finset.sum_eq_sum_iff_of_le hlbm).1 hseq.symm x hx).symm
  · by_cases hxT : x ∈ T
    · rw [← hm x hxT]
      have := Finset.sum_eq_zero_iff.1 hrest x (Finset.mem_sdiff.2 ⟨hxT, hx⟩)
      rw [this]; rfl
    · by_contra h
      exact hxT (Finset.mem_union_right _ (hg.mem_toFinset.2 h))

/-- `eq_of_finsum_eq` along a map injective on the points. -/
theorem eq_of_finsum_eq' {α β : Type*} (g : α → ℕ∞) (hg : (Function.support g).Finite) (s : Finset β) (e : β → α)
    (he : Set.InjOn e s) (lb : β → ℕ) (hlb : ∀ x ∈ s, (lb x : ℕ∞) ≤ g (e x))
    (hsum : ∑ᶠ x, g x = ((∑ x ∈ s, lb x : ℕ) : ℕ∞)) :
    (∀ x ∈ s, g (e x) = lb x) ∧ ∀ y, (∀ x ∈ s, e x ≠ y) → g y = 0 := by
  classical
  set lb' : α → ℕ := fun y => if h : ∃ x ∈ s, e x = y then lb h.choose else 0
  have hlb' : ∀ x ∈ s, lb' (e x) = lb x := fun x hx => by
    have h : ∃ x' ∈ s, e x' = e x := ⟨x, hx, rfl⟩
    simp only [lb', h, ↓reduceDIte]
    rw [he h.choose_spec.1 hx h.choose_spec.2]
  have hsum' : ∑ y ∈ s.image e, lb' y = ∑ x ∈ s, lb x := by
    rw [Finset.sum_image he]; exact Finset.sum_congr rfl hlb'
  obtain ⟨h1, h2⟩ := eq_of_finsum_eq g hg (s.image e) lb'
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [hlb' x hx]; exact hlb x hx)
    (by rw [hsum, hsum'])
  refine ⟨fun x hx => by rw [h1 _ (Finset.mem_image_of_mem e hx), hlb' x hx], fun y hy => h2 y fun hmem => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hmem
  exact hy x hx rfl

section Iota

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {𝒯 : Table (PowerSeries ℤ_[p]) n}

/-- `ι₀` is `ℤ_p⟦t⟧`-linear (`ε₀ ≠ 0`). -/
theorem iota_smul (ε₀ : TabAlg 𝒯) (hε0 : ε₀ ≠ 0) (ι₀ : TabAlg 𝒯 →+* PowerSeries ℤ_[p])
    (hι : ∀ u, u * ε₀ = ι₀ u • ε₀) (r : PowerSeries ℤ_[p]) (u : TabAlg 𝒯) : ι₀ (r • u) = r * ι₀ u := by
  obtain ⟨k, hk⟩ : ∃ k, TabAlg.coord ε₀ k ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact hε0 (TabAlg.ext fun m => by rw [h m, TabAlg.coord_zero])
  have h1 := hι (r • u)
  rw [smul_mul_assoc, hι u, smul_smul] at h1
  have h2 := congrArg (fun w => TabAlg.coord w k) h1
  simp only [TabAlg.coord_smul] at h2
  exact (mul_right_cancel₀ hk h2).symm

/-- `ι₀(u) = Σᵢ uᵢ·ι₀(ŵᵢ)`. -/
theorem iota_eq_sum (ε₀ : TabAlg 𝒯) (hε0 : ε₀ ≠ 0) (ι₀ : TabAlg 𝒯 →+* PowerSeries ℤ_[p])
    (hι : ∀ u, u * ε₀ = ι₀ u • ε₀) (u : TabAlg 𝒯) :
    ι₀ u = ∑ i, TabAlg.coord u i * ι₀ (TabAlg.basis i) := by
  conv_lhs => rw [← TabAlg.basis.sum_repr u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [iota_smul ε₀ hε0 ι₀ hι, TabAlg.basis_repr]

end Iota

section A

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

local notation "ρ" => Risch.AlgC.M4.redPS (p := R.p)

theorem basis_zero_eq_one :
    (TabAlg.basis ⟨0, n_pos_of_accept hA⟩ : TabAlg (tabZp hA hgood σ hR xA hxA)) = 1 := by
  ext m; rw [TabAlg.coord_basis, TabAlg.coord_one]; rfl

theorem zetaF_smul (r : PowerSeries ℤ_[R.p]) (u : TabAlg (tabZp hA hgood σ hR xA hxA)) :
    zetaF R σ hR hA hgood xA hxA (r • u) = zq (PowerSeries.constantCoeff r) • zetaF R σ hR hA hgood xA hxA u := by
  ext m
  show zq (PowerSeries.constantCoeff (TabAlg.coord (r • u) m)) = _
  rw [TabAlg.coord_smul, TabAlg.coord_smul, map_mul, map_mul]; rfl

theorem zetaF_basis (i : Fin C.n) :
    zetaF R σ hR hA hgood xA hxA (TabAlg.basis i) = TabAlg.basis i := by
  ext m
  show zq (PowerSeries.constantCoeff (TabAlg.coord (TabAlg.basis i : TabAlg (tabZp hA hgood σ hR xA hxA)) m)) = _
  rw [TabAlg.coord_basis, TabAlg.coord_basis]
  split_ifs <;> simp

theorem chiQ_smul (a : List K) (hPA : checkPtAK C.n mc xA a = true) (c : ℚ_[R.p]) (w : TabAlg (tabQ R σ hA xA)) :
    chiQ R σ hA xA a hPA (c • w) = c * chiQ R σ hA xA a hPA w := by
  show ∑ i, TabAlg.coord (c • w) i * σ (a.getD i 0) = c * ∑ i, TabAlg.coord w i * σ (a.getD i 0)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [TabAlg.coord_smul, mul_assoc]

theorem chiQ_basis (a : List K) (hPA : checkPtAK C.n mc xA a = true) (i : Fin C.n) :
    chiQ R σ hA xA a hPA (TabAlg.basis i) = σ (a.getD i 0) := by
  show ∑ m, TabAlg.coord (TabAlg.basis i : TabAlg (tabQ R σ hA xA)) m * σ (a.getD m 0) = _
  simp only [TabAlg.coord_basis, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include hR in
/-- **B1.5 exactly**: `ι₀(ŵᵢ)(0) = aᵢ`. -/
theorem cc_iota_basis (a : List K) (hPA : checkPtAK C.n mc xA a = true) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true) (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA))
    (hidem : ε₀ * ε₀ = ε₀) (hred : TabAlg.map ρ ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (i : Fin C.n) : zq (PowerSeries.constantCoeff (ι₀ (TabAlg.basis i))) = σ (a.getD i 0) := by
  have h1 := chi_zeta_eps R σ hR hA hgood xA hxA a hPA ha ε hT ε₀ hidem hred
  have h := congrArg (fun u => chiQ R σ hA xA a hPA (zetaF R σ hR hA hgood xA hxA u)) (hι (TabAlg.basis i))
  simp only [map_mul, zetaF_smul, chiQ_smul, zetaF_basis, chiQ_basis, h1, mul_one] at h
  exact h.symm

include hR in
/-- `ε₀ ≠ 0`. -/
theorem eps_ne_zero (a : List K) (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true)
    (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hred : TabAlg.map ρ ε₀ = ofL R σ hR hA hgood xA hxA ε) : ε₀ ≠ 0 := by
  rintro rfl
  rw [map_zero] at hred
  exact (tube_of_check R σ hR hA hgood xA hxA a ε hT).2.1 hred.symm

include hR in
/-- (4C) on A's branch: `ι₀(ψ̂) ≡ c̄·t^M` mod `p`. -/
theorem red_iota_psiHat (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hε0 : ε₀ ≠ 0)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (b : Fin C.n → Polynomial K) (hbn : ∀ i j, ‖σ ((b i).coeff j)‖ ≤ 1) (cbar : ZMod R.p) (M : ℕ)
    (hred : ∀ i : Fin C.n, Risch.AlgC.M4.resPoly R (b i) =
      if (i : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ M else 0) :
    PowerSeries.map PadicInt.toZMod (ι₀ (psiHat hA hgood σ hR xA hxA b)) =
      PowerSeries.C cbar * PowerSeries.X ^ M := by
  set i0 : Fin C.n := ⟨0, n_pos_of_accept hA⟩
  rw [iota_eq_sum ε₀ hε0 ι₀ hι, map_sum, Finset.sum_eq_single i0]
  · rw [map_mul, show TabAlg.coord (psiHat hA hgood σ hR xA hxA b) i0 = shiftZp σ xA (b i0) from rfl,
      red_shiftZp R σ hR xA hxA _ (hbn i0), hred i0, if_pos rfl, basis_zero_eq_one, map_one, map_one, mul_one]
    simp [mul_comp, pow_comp, sub_comp]
  · intro i _ hi
    have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [map_mul, show TabAlg.coord (psiHat hA hgood σ hR xA hxA b) i = shiftZp σ xA (b i) from rfl,
      red_shiftZp R σ hR xA hxA _ (hbn i), hred i, if_neg hi']
    simp
  · simp

end A

section Points

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

/-- `W(s) = u_x(x_A + s)` over `ℤ_p`. -/
noncomputable def Wpoly (E : Risch.GC.K.Divisor C) : ℤ_[R.p][X] :=
  (Risch.AlgC.M4.polyσ σ (Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C))).comp
    (X + Polynomial.C (Risch.AlgC.M4.toZp (σ xA)))

include hR hxA in
/-- At a point `(v, χ)` of `E`, `W` vanishes to order `≥ E(v)` at `t₀ = χ(x) − x_A`. -/
theorem le_orderAt_W (E : Risch.GC.K.Divisor C) (d : ℕ)
    (hix : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C)) xA d)
    (x : Σ _ : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.OC C →+* ℂ_[R.p]) (hxE : E (.inl x.1) ≠ 0)
    (hχv : ∀ g ∈ x.1.asIdeal, x.2 g = 0)
    (hxK : x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ) :
    (((E (.inl x.1)).toNat : ℕ) : ℕ∞) ≤ Risch.AlgC.M4.orderAt (ptT R σ xA x) (Wpoly R σ xA E : PowerSeries ℤ_[R.p]) := by
  classical
  set u := Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C)
  have hu : ∀ j, ‖σ (u.coeff j)‖ ≤ 1 := fun j => (hR.isInt_iff _).1 (hix.1 j)
  obtain ⟨hWd, -⟩ := Risch.AlgC.M4.W_dist C R σ hR E xA hxA d hix
  have hW0 : Wpoly R σ xA E ≠ 0 := hWd.monic.ne_zero
  rw [Risch.AlgC.M4.orderAt_coe _ _ hW0]
  have hW0' : (Wpoly R σ xA E).map Risch.AlgC.M4.jz ≠ 0 := (Polynomial.map_ne_zero_iff Risch.AlgC.M4.jz_injective').2 hW0
  have hmap : (Wpoly R σ xA E).map Risch.AlgC.M4.jz =
      (u.map (Risch.AlgC.M4.embC σ)).comp (X + Polynomial.C (Risch.AlgC.M4.embC σ xA)) := by
    rw [Wpoly, Polynomial.map_comp, Risch.AlgC.M4.polyσ_map_jz σ u hu, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, Risch.AlgC.M4.jz_toZp σ xA hxA]
  set r := x.2 (Risch.AlgC.M4.xOC C)
  have hroot : (X - Polynomial.C r) ∣ (Risch.AlgC.M4.charpolyAt C x.1 (Risch.AlgC.M4.xOC C)).map (Risch.AlgC.M4.embC σ) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
    haveI : Fact (x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ) := ⟨hxK⟩
    exact charpolyAt_root_chi R σ x.1 x.2 hχv _
  have hdvd : (X - Polynomial.C r) ^ (E (.inl x.1)).toNat ∣ u.map (Risch.AlgC.M4.embC σ) := by
    rw [show u = Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C) from rfl, Risch.AlgC.M4.normCoord,
      Polynomial.map_prod]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 hxE)))
    rw [Polynomial.map_pow]
    exact pow_dvd_pow_of_dvd hroot _
  have hcomp := map_dvd (Polynomial.compRingHom (X + Polynomial.C (Risch.AlgC.M4.embC σ xA))) hdvd
  simp only [Polynomial.coe_compRingHom_apply, pow_comp, sub_comp, X_comp, C_comp] at hcomp
  rw [← hmap, show X + Polynomial.C (Risch.AlgC.M4.embC σ xA) - Polynomial.C r =
    X - Polynomial.C (ptT R σ xA x) by simp only [ptT, r, map_sub]; ring] at hcomp
  exact_mod_cast (Polynomial.le_rootMultiplicity_iff hW0').2 hcomp

/-- `evAt 0 = jz ∘ (·)(0)`. -/
theorem evAt_of_eq_zero (t₀ : ℂ_[R.p]) (ht : ‖t₀‖ < 1) (h0 : t₀ = 0) (f : PowerSeries ℤ_[R.p]) :
    evAt t₀ ht f = Risch.AlgC.M4.jz (PowerSeries.constantCoeff f) := by
  subst h0
  rw [evAt, RingHom.comp_apply]
  change PowerSeries.constantCoeff (Risch.AlgC.M4.recentre 0 f) = _
  rw [Risch.AlgC.M4.recentre_zero_eq, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `χ` on `K[x] ⊂ O`. -/
theorem chi_algebraMap_poly (χ : Risch.GC.K.OC C →+* ℂ_[R.p]) [hχK : Fact (χ.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ)] (b : Polynomial K) :
    χ (algebraMap (Polynomial K) (Risch.GC.K.OC C) b) = b.eval₂ (Risch.AlgC.M4.embC σ) (χ (Risch.AlgC.M4.xOC C)) := by
  have h : χ.comp (algebraMap (Polynomial K) (Risch.GC.K.OC C)) =
      Polynomial.eval₂RingHom (Risch.AlgC.M4.embC σ) (χ (Risch.AlgC.M4.xOC C)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · show (χ.comp ((algebraMap (Polynomial K) (Risch.GC.K.OC C)).comp Polynomial.C)) c = _
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      -- over `K` by `hχK` (over `ℚ`, `Subsingleton (ℚ →+* ℂ_p)`)
      rw [RingHom.comp_apply, RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact congrFun (congrArg DFunLike.coe hχK.out) c
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; rfl
  exact congrArg (fun f : Polynomial K →+* ℂ_[R.p] => f b) h

set_option synthInstance.maxHeartbeats 200000 in
include hA in
/-- **B.4a (iii)'s identification**: a place `v` with a character `χ` sending `x ↦ x_A`, `wᵢ ↦ aᵢ` is `A`. -/
theorem place_eq_A (a : List K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (χ : Risch.GC.K.OC C →+* ℂ_[R.p]) [hχK : Fact (χ.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ)] (hχv : ∀ g ∈ v.asIdeal, χ g = 0)
    (hx : χ (Risch.AlgC.M4.xOC C) = Risch.AlgC.M4.embC σ xA)
    (hw : ∀ i : Fin C.n, χ ⟨B.elemR C i, elemR_mem_OC hA i⟩ = Risch.AlgC.M4.embC σ (a.getD i 0)) : v = vA := by
  classical
  set w : Fin C.n → (Risch.GC.K.OC C) := fun i => ⟨B.elemR C i, elemR_mem_OC hA i⟩
  have hker : RingHom.ker χ = v.asIdeal :=
    (v.isMaximal.eq_of_le (RingHom.ker_ne_top χ) fun g hg => hχv g hg).symm
  have hle : vA.asIdeal ≤ v.asIdeal := by
    intro g hg
    rw [← hker, RingHom.mem_ker]
    set b : Fin C.n → Polynomial K := fun i => TabAlg.coord (coordO hA g) i
    have hg' : g = ∑ i, algebraMap (Polynomial K) (Risch.GC.K.OC C) (b i) * w i := by
      apply Subtype.ext
      rw [InB_coordO hA g, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]; rfl
    set q : K := ∑ i, (b i).eval xA * a.getD i 0
    have hχg : χ g = Risch.AlgC.M4.embC σ q := by
      rw [hg', map_sum χ, map_sum (Risch.AlgC.M4.embC σ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RingHom.map_mul, RingHom.map_mul, chi_algebraMap_poly R σ χ, hx, hw i, Polynomial.eval₂_at_apply]
    -- `q ∈ vA`
    have hdiff : ∀ i, ∃ s : Polynomial K, b i - Polynomial.C ((b i).eval xA) = (X - Polynomial.C xA) * s :=
      fun i => Polynomial.X_sub_C_dvd_sub_C_eval
    choose sQ hsQ using hdiff
    set zi : Fin C.n → (Risch.GC.K.OC C) := fun i => w i - algebraMap K (Risch.GC.K.OC C) (a.getD i 0)
    have hzi : ∀ i, zi i ∈ vA.asIdeal := fun i => hvA.2 i (zi i) (by
      show (B.elemR C i : FF C) - ((algebraMap K (Risch.GC.K.OC C) (a.getD i 0) : (Risch.GC.K.OC C)) : FF C) = _
      rfl)
    have hqmem : algebraMap K (Risch.GC.K.OC C) q ∈ vA.asIdeal := by
      have hdecomp : algebraMap K (Risch.GC.K.OC C) q = g - (∑ i, algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) *
          algebraMap (Polynomial K) (Risch.GC.K.OC C) (sQ i) * w i + ∑ i, algebraMap K (Risch.GC.K.OC C) ((b i).eval xA) * zi i) := by
        rw [hg']
        have : ∀ i, algebraMap (Polynomial K) (Risch.GC.K.OC C) (b i) = algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) *
            algebraMap (Polynomial K) (Risch.GC.K.OC C) (sQ i) + algebraMap K (Risch.GC.K.OC C) ((b i).eval xA) := fun i => by
          rw [← map_mul, ← hsQ i, map_sub, IsScalarTower.algebraMap_apply K (Polynomial K) (Risch.GC.K.OC C),
            Polynomial.algebraMap_eq]
          ring
        simp only [this, zi, q, map_sum, map_mul, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      refine vA.asIdeal.sub_mem hg (vA.asIdeal.add_mem (vA.asIdeal.sum_mem fun i _ => ?_)
        (vA.asIdeal.sum_mem fun i _ => vA.asIdeal.mul_mem_left _ (hzi i)))
      exact vA.asIdeal.mul_mem_right _ (vA.asIdeal.mul_mem_right _ hvA.1)
    have hq0 : q = 0 := by
      by_contra hq
      have hu : IsUnit (algebraMap K (Risch.GC.K.OC C) q) := (IsUnit.mk0 q hq).map _
      exact vA.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hqmem hu)
    rw [hχg, hq0, map_zero]
  exact (HeightOneSpectrum.ext (vA.isMaximal.eq_of_le v.isMaximal.ne_top hle)).symm

include hxA in
theorem shiftZp_eq_of_map (c : Polynomial K) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) (f : PowerSeries ℤ_[R.p])
    (h : PowerSeries.map zq f = evL σ xA c) : shiftZp σ xA c = f :=
  PowerSeries.map_injective (zq (p := R.p)) (fun a b h => Subtype.ext h) (by rw [shiftZp_map σ xA hxA c hc, h])

/-- An element of `O` with `p`-integral coordinates `b`, as an element of `O_(p)` with `ĝ = psiHat b`. -/
theorem exists_zpO (Z : FF C) (b : Fin C.n → Polynomial K) (hb : InBK C B Z b) (hbn : ∀ i j, ‖σ ((b i).coeff j)‖ ≤ 1) :
    ∃ ψ : zpO R σ hR hA hgood, (((ψ : Risch.GC.K.OC C)) : FF C) = Z ∧
      hatS R σ hR hA hgood xA hxA ψ = psiHat hA hgood σ hR xA hxA b := by
  set z : Risch.GC.K.OC C := ∑ i, algebraMap (Polynomial K) (Risch.GC.K.OC C) (b i) * wO hA i
  have hzFF : (z : FF C) = Z := by
    rw [hb, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hzB : InBK C B (z : FF C) b := by rw [hzFF]; exact hb
  have hzS : z ∈ zpO R σ hR hA hgood := fun m => by
    rw [coordO_eq hA hzB, TabAlg.coord_ofCoord]; exact hbn m
  refine ⟨⟨z, hzS⟩, hzFF, ?_⟩
  rw [hatS_eq_psiHat]
  congr 1
  funext m
  show TabAlg.coord (coordO hA z) m = b m
  rw [coordO_eq hA hzB, TabAlg.coord_ofCoord]

include hxA in
/-- `wᵢ ∈ O_(p)` with `ŵᵢ = basis i`. -/
theorem exists_wZ (i : Fin C.n) :
    ∃ w : zpO R σ hR hA hgood, (w : Risch.GC.K.OC C) = wO hA i ∧ hatS R σ hR hA hgood xA hxA w = TabAlg.basis i := by
  classical
  set b : Fin C.n → Polynomial K := fun m => if m = i then 1 else 0
  have hb : InBK C B (B.elemR C i) b := by
    simp only [InBK, b, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hbn : ∀ m j, ‖σ ((b m).coeff j)‖ ≤ 1 := fun m j => by
    simp only [b]; split_ifs
    · rw [Polynomial.coeff_one]; split_ifs <;> simp
    · simp
  obtain ⟨w, hw, hhat⟩ := exists_zpO R σ hR hA hgood xA hxA _ b hb hbn
  refine ⟨w, Subtype.ext hw, ?_⟩
  rw [hhat]
  refine TabAlg.ext fun m => ?_
  show shiftZp σ xA (b m) = TabAlg.coord (TabAlg.basis i : TabAlg (tabZp hA hgood σ hR xA hxA)) m
  rw [TabAlg.coord_basis]
  simp only [b]
  split_ifs
  · exact shiftZp_eq_of_map R σ xA hxA 1 (by intro j; rw [Polynomial.coeff_one]; split_ifs <;> simp) 1
      (by rw [map_one, map_one])
  · exact shiftZp_eq_of_map R σ xA hxA 0 (by simp) 0 (by rw [map_zero, map_zero])

end Points

section Degree

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K) [Fact (Irreducible D.toPolyK)]

/-- `Σ E(v)·[O/v : K] = d` and `E(v_A) ≥ d` force `E = d·A` (M4's `step5_main`, last part). -/
theorem E_eq_single (E : Risch.GC.K.Divisor D) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ)
    (vA : HeightOneSpectrum (Risch.GC.K.OC D))
    (hdsum : d = ∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      (E (.inl v)).toNat * Module.finrank K (Risch.GC.K.OC D ⧸ v.asIdeal))
    (hdE : d ≤ (E (.inl vA)).toNat) : E = d • Finsupp.single (.inl vA) 1 := by
  classical
  set Sp := E.support.preimage Sum.inl Sum.inl_injective.injOn
  have hpos : ∀ v : HeightOneSpectrum (Risch.GC.K.OC D), 0 < Module.finrank K (Risch.GC.K.OC D ⧸ v.asIdeal) :=
    fun v => Risch.AlgC.M4.finrank_pos_kappa D v
  have hEnn : ∀ P, (0 : ℤ) ≤ E P := fun P => hE0 P
  by_cases hd0 : d = 0
  · have hall : ∀ v ∈ Sp, (E (.inl v)).toNat = 0 := by
      intro v hv
      have := Finset.sum_eq_zero_iff.1 (hdsum.symm.trans hd0) v hv
      rcases Nat.mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (hpos v).ne'
    ext P
    rcases P with v | w
    · rw [hd0, zero_smul, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hv : v ∈ Sp
      · have := hall v hv; have := hEnn (.inl v); omega
      · by_contra h; exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
    · rw [hEaff, hd0, zero_smul]; rfl
  have hvA' : vA ∈ Sp := Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 (by omega))
  rw [← Finset.add_sum_erase _ _ hvA'] at hdsum
  have hf1 := hpos vA
  have hmul : (E (.inl vA)).toNat ≤ (E (.inl vA)).toNat * Module.finrank K (Risch.GC.K.OC D ⧸ vA.asIdeal) :=
    Nat.le_mul_of_pos_right _ hf1
  have hrest : ∑ v ∈ Sp.erase vA, (E (.inl v)).toNat * Module.finrank K (Risch.GC.K.OC D ⧸ v.asIdeal) = 0 := by
    omega
  have hEA : (E (.inl vA)).toNat = d := by omega
  ext Q
  rcases Q with v | w
  · rw [Finsupp.smul_apply, nsmul_eq_mul]
    rcases eq_or_ne v vA with rfl | hne
    · rw [Finsupp.single_eq_same, mul_one]
      have := hEnn (.inl v); omega
    · rw [Finsupp.single_eq_of_ne (fun h => hne (Sum.inl_injective h)), mul_zero]
      by_cases hv : v ∈ Sp
      · have := Finset.sum_eq_zero_iff.1 hrest v (Finset.mem_erase.2 ⟨hne, hv⟩)
        rcases Nat.mul_eq_zero.1 this with h | h
        · have := hEnn (.inl v); omega
        · exact absurd h (hpos v).ne'
      · by_contra h; exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
  · rw [hEaff, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by simp), smul_zero]

end Degree

section Main

local notation "𝔪" => IsLocalRing.maximalIdeal

/-- **C5b-I3, step 5 (B.4a (i), (iii)).** -/
theorem step5_C (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    (xA : K) (hxAi : R.isInt xA = true) (hxA : ‖σ xA‖ ≤ 1) (a : List K) (hPA : checkPtAK C.n mc xA a = true)
    (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hS : checkSepK R C.n mc xA a ε θ η = true)
    (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (hix : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C)) xA d)
    (hiθ : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E θO) (thetaAK C.n xA θ a) d)
    (N : ℕ) (hN : 1 ≤ N) (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ)
    (c₀ : K) (hc₀ : c₀ ≠ 0) (b : Fin C.n → Polynomial K)
    (hb : InBK C B ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) b)
    (hbn : ∀ i j, ‖σ ((b i).coeff j)‖ ≤ 1) (cbar : ZMod R.p) (hcbar : cbar ≠ 0)
    (hredb : ∀ i : Fin C.n, Risch.AlgC.M4.resPoly R (b i) =
      if (i : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0) :
    ∃ (W : ℤ_[R.p][X]) (S : PowerSeries ℤ_[R.p]), W.IsDistinguishedAt (𝔪 ℤ_[R.p]) ∧ W.natDegree = d ∧
      PowerSeries.C ((cbar.val : ℕ) : ℤ_[R.p]) * S = ι₀ (psiHat hA hgood σ hR xA hxA b) ∧
      ((W ^ N : ℤ_[R.p][X]) : PowerSeries ℤ_[R.p]) ∣ S ∧
      (∀ k, PowerSeries.coeff k (S - PowerSeries.X ^ (N * W.natDegree)) ∈ 𝔪 ℤ_[R.p]) ∧
      (W = X ^ d → E = d • Finsupp.single (.inl vA) 1) := by
  classical
  have hε0 := eps_ne_zero R σ hR hA hgood xA hxA a ε hT ε₀ hred
  obtain ⟨hWd, hWdeg⟩ := Risch.AlgC.M4.W_dist C R σ hR E xA hxA d hix
  change (Wpoly R σ xA E).IsDistinguishedAt _ at hWd
  change (Wpoly R σ xA E).natDegree = d at hWdeg
  set W := Wpoly R σ xA E
  -- `ψ`
  obtain ⟨ψ, hψFF, hhat⟩ := exists_zpO R σ hR hA hgood xA hxA _ b hb hbn
  have hψv := fun v => psi_mem_vpow xA vA hvA.1 E hE0 d N φ hφ c₀ hc₀ (ψ : Risch.GC.K.OC C) hψFF v
  set f := ι₀ (psiHat hA hgood σ hR xA hxA b)
  have hfred := red_iota_psiHat R σ hR hA hgood xA hxA ε₀ hε0 ι₀ hι b hbn cbar (N * d) hredb
  -- `S`
  have hcl := Risch.AlgC.M4.isUnit_natCast_val cbar hcbar
  set S := PowerSeries.C (↑hcl.unit⁻¹ : ℤ_[R.p]) * f
  have hCS : PowerSeries.C ((cbar.val : ℕ) : ℤ_[R.p]) * S = f := by
    simp only [S, ← mul_assoc, ← map_mul]
    rw [show ((cbar.val : ℕ) : ℤ_[R.p]) * ↑hcl.unit⁻¹ = 1 from hcl.mul_val_inv, map_one, one_mul]
  have hSred : PowerSeries.map PadicInt.toZMod S = PowerSeries.X ^ (N * d) := by
    have hcu : PadicInt.toZMod (↑hcl.unit⁻¹ : ℤ_[R.p]) * cbar = 1 := by
      have key : PadicInt.toZMod ((↑hcl.unit⁻¹ : ℤ_[R.p]) * ((cbar.val : ℕ) : ℤ_[R.p])) = 1 := by
        rw [show (↑hcl.unit⁻¹ : ℤ_[R.p]) * ((cbar.val : ℕ) : ℤ_[R.p]) = 1 from hcl.val_inv_mul, map_one]
      rw [map_mul, Risch.AlgC.M4.toZMod_natCast_val] at key
      exact key
    rw [map_mul, hfred, PowerSeries.map_C, ← mul_assoc, ← map_mul, hcu, map_one, one_mul]
  have hordS : ∀ t₀ : ℂ_[R.p], ‖t₀‖ < 1 → Risch.AlgC.M4.orderAt t₀ S = Risch.AlgC.M4.orderAt t₀ f :=
    fun t₀ ht => by
      rw [Risch.AlgC.M4.orderAt_mul _ ht, Risch.AlgC.M4.orderAt_unit _ ht _ (by
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; exact Units.isUnit _), zero_add]
  -- the points (B.4a (i))
  obtain ⟨P, hmemP, hPK, hnorm, hεx, hinj, hsum⟩ := points_data R σ hR hA hgood xA hxA hxAi a ha ε θ η hS θO hθO ε₀ hidem
    hred ι₀ hι E hE0 d hix hiθ
  have hord : ∀ x (hx : x ∈ P), ((N * (E (.inl x.1)).toNat : ℕ) : ℕ∞) ≤ Risch.AlgC.M4.orderAt (ptT R σ xA x) f := by
    intro x hx
    haveI : Fact (x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ) := ⟨hPK x hx⟩
    have := le_orderAt_psi R σ hR hA hgood xA hxA x.2 (ptT R σ xA x) (hnorm x hx) (ptT_spec R σ xA x) ι₀ ε₀ hι (hεx x hx)
      x.1 (hmemP x hx).2 _ ψ (hψv x.1)
    rwa [hhat] at this
  have hf0 : PowerSeries.map PadicInt.toZMod f ≠ 0 := by
    rw [hfred]; intro h
    have := congrArg (PowerSeries.coeff (N * d)) h
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one, map_zero] at this
    exact hcbar this
  have hfo : (PowerSeries.map PadicInt.toZMod f).order = ((N * d : ℕ) : ℕ∞) := by
    rw [hfred, PowerSeries.order_eq_nat]
    refine ⟨by simp [PowerSeries.coeff_C_mul, hcbar], fun i hi => ?_⟩
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hi.ne]
  obtain ⟨heq, hzero⟩ := eq_of_finsum_eq' (fun t : {t : ℂ_[R.p] // ‖t‖ < 1} => Risch.AlgC.M4.orderAt t.1 f)
    (Risch.AlgC.M4.orderAt_support_finite f hf0) P.attach (fun x => ⟨ptT R σ xA x.1, hnorm x.1 x.2⟩)
    (fun x _ y _ h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)))
    (fun x => N * (E (.inl x.1.1)).toNat) (fun x _ => hord x.1 x.2)
    (by
      rw [← Risch.AlgC.M4.weierstrass_count' f hf0, hfo, Finset.sum_attach P (fun x => N * (E (.inl x.1)).toNat),
        ← Finset.mul_sum, hsum])
  have hle : ∀ t₀ : ℂ_[R.p], ‖t₀‖ < 1 →
      Risch.AlgC.M4.orderAt t₀ S ≤ N * Risch.AlgC.M4.orderAt t₀ (W : PowerSeries ℤ_[R.p]) := by
    intro t₀ ht
    rw [hordS t₀ ht]
    by_cases hex : ∃ x ∈ P, ptT R σ xA x = t₀
    · obtain ⟨x, hx, rfl⟩ := hex
      have h1 := heq ⟨x, hx⟩ (Finset.mem_attach _ _)
      simp only at h1
      rw [h1, Nat.cast_mul]
      have := le_orderAt_W R σ hR xA hxA E d hix x (hmemP x hx).1 (hmemP x hx).2 (hPK x hx)
      gcongr
    · have h0 := hzero ⟨t₀, ht⟩ (fun x _ h => hex ⟨x.1, x.2, congrArg Subtype.val h⟩)
      simp only at h0
      rw [h0]; exact zero_le
  have hdvd : ((W ^ N : ℤ_[R.p][X]) : PowerSeries ℤ_[R.p]) ∣ S :=
    Risch.AlgC.M4.dvd_of_orderAt_le S W hWd N (by rw [hSred]; exact pow_ne_zero _ PowerSeries.X_ne_zero)
      (by rw [hSred, PowerSeries.order_X_pow, hWdeg]) hle
  refine ⟨W, S, hWd, hWdeg, hCS, hdvd, fun k => Risch.AlgC.M4.mem_max_of_toZMod _ ?_, fun hWX => ?_⟩
  · rw [← PowerSeries.coeff_map, map_sub, hSred, map_pow, PowerSeries.map_X, hWdeg, sub_self, map_zero]
  -- (iii): `W = sᵈ`
  obtain ⟨h, hh⟩ := hdvd
  have h0lt : ‖(0 : ℂ_[R.p])‖ < 1 := by simp
  have hge : ((N * d : ℕ) : ℕ∞) ≤ Risch.AlgC.M4.orderAt 0 S := by
    rw [hh, Risch.AlgC.M4.orderAt_mul _ h0lt, hWX, ← pow_mul, Risch.AlgC.M4.orderAt_coe _ _ (pow_ne_zero _ X_ne_zero)]
    refine le_trans ?_ le_self_add
    rw [Polynomial.map_pow, map_X, ← sub_zero (X : ℂ_[R.p][X]), ← map_zero Polynomial.C,
      rootMultiplicity_X_sub_C_pow, mul_comm]
  rw [hordS 0 h0lt] at hge
  have hNd : 1 ≤ N * d := Nat.mul_le_mul hN hd
  by_cases hex : ∃ x ∈ P, ptT R σ xA x = 0
  swap
  · have h0 := hzero ⟨0, h0lt⟩ (fun x _ h => hex ⟨x.1, x.2, congrArg Subtype.val h⟩)
    simp only at h0
    rw [h0] at hge
    have : N * d ≤ 0 := by exact_mod_cast hge
    omega
  obtain ⟨x, hx, hx0⟩ := hex
  haveI : Fact (x.2.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ) := ⟨hPK x hx⟩
  have h1 := heq ⟨x, hx⟩ (Finset.mem_attach _ _)
  simp only at h1
  rw [← hx0, h1] at hge
  have hdE : d ≤ (E (.inl x.1)).toNat := by
    have h3 : N * d ≤ N * (E (.inl x.1)).toNat := by exact_mod_cast hge
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  -- the point is `A`
  have hxv : x.1 = vA := by
    refine place_eq_A R σ hA xA a vA hvA x.1 x.2 (hmemP x hx).2 ?_ fun i => ?_
    · have := hx0; simp only [ptT, sub_eq_zero] at this; exact this
    · obtain ⟨w, hw, hwhat⟩ := exists_wZ R σ hR hA hgood xA hxA i
      have hval := evAt_iota R σ hR hA hgood xA hxA x.2 (ptT R σ xA x) (hnorm x hx) (ptT_spec R σ xA x) ι₀ ε₀ hι
        (hεx x hx) (hatS R σ hR hA hgood xA hxA w)
      rw [chiHat_hatS, hwhat, evAt_of_eq_zero R _ _ hx0] at hval
      rw [show (⟨B.elemR C i, elemR_mem_OC hA i⟩ : Risch.GC.K.OC C) = (w : Risch.GC.K.OC C) from hw.symm, ← hval]
      show algebraMap ℚ_[R.p] ℂ_[R.p] (zq (PowerSeries.constantCoeff (ι₀ (TabAlg.basis i)))) = _
      rw [cc_iota_basis R σ hR hA hgood xA hxA a hPA ha ε hT ε₀ hidem hred ι₀ hι i]; rfl
  rw [hxv] at hdE
  exact E_eq_single C E hE0 hEaff d vA (Risch.AlgC.M4.d_eq C R σ hR E xA d hix) hdE

end Main

end Risch.GC.C5b.OverK

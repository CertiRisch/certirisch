import Risch.GC.C6c3.Defs
import Risch.AlgC.M2.ValPow

/-!
# ADR 0065 C6c-3, S9: `𝔽_p ⊂ 𝔽̄_p` is unramified (`exists_ffRed`)

For a curve `C₀` over `𝔽_p` and `C̄₀ = CM.mapC (algebraMap (ZMod p) (Kbar p)) C₀`:

* `bcMap`: the coefficient map `FF C₀ → FF C̄₀` (`x ↦ x`, `y ↦ y`, `c ↦ c`), for any field hom and any target curve
  whose polynomial is the mapped one (no `CharZero`: M2's `bcMapK` carries it through its section);
* `exists_under`: a height-one prime `v′` of `OC C̄₀` contracts to a height-one prime `P` of `OC C₀`, with
  `v′ ∘ ψ = v_P^e`, `e ≥ 1` (`𝔽̄_p[x]` is integral over `𝔽_p[x]`);
* `e = 1` (`ramIdx_eq_one`): the coefficient maps `Θ_j` (`c ↦ c^{p^j}`, `iterateFrobenius`) on `FF C̄₀` fix `ψ(FF C₀)`
  and preserve `OC C̄₀`. Take `t ∈ OC C̄₀` of `v′`-order `1` lying in every other height-one prime that contains a fixed
  nonzero `ψ(a)`, `a ∈ P`. `FF C̄₀` is spanned over `𝔽̄_p` by `ψ(FF C₀)` (`exists_span`), so
  `t = Σ_m b_m ψ(g_m)` for an `𝔽_p`-basis `b` of a finite field `L ⊂ 𝔽̄_p`. The `k = [L : 𝔽_p]` Frobenius conjugates
  `Θ_j t = Σ_m b_m^{p^j} ψ(g_m)` all lie in `v′`, and the matrix `(b_m^{p^j})` is invertible (Dedekind's
  independence of the characters `c ↦ c^{p^j}`, distinct on `L`), so every `ψ(g_m) ∈ v′`, hence `g_m ∈ P` and
  `v′(t) ≤ exp(−e)`: `e = 1`;
* the places at infinity by the same on the charts at infinity (`phiInf` commutes with `ψ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Ord.FFRed

open Polynomial CompPoly Risch.GC IsDedekindDomain
open Risch.GC.C5c (Kbar)

/-! ## The coefficient map -/

section Rat

variable {F F' : Type} [Field F] [Field F'] (ι : F →+* F')

lemma le_comap :
    nonZeroDivisors F[X] ≤ Submonoid.comap ((algebraMap F'[X] (RatFunc F')).comp (Polynomial.mapRingHom ι))
      (nonZeroDivisors (RatFunc F')) := by
  intro q hq
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hq
  refine (map_ne_zero_iff _ (IsFractionRing.injective F'[X] (RatFunc F'))).2 ?_
  rw [Polynomial.coe_mapRingHom]
  exact (Polynomial.map_ne_zero_iff ι.injective).2 hq

/-- `F(x) → F'(x)`, `x ↦ x`, `c ↦ ι c`. -/
noncomputable def ratBC : RatFunc F →+* RatFunc F' :=
  RatFunc.liftRingHom ((algebraMap F'[X] (RatFunc F')).comp (Polynomial.mapRingHom ι)) (le_comap ι)

lemma ratBC_algebraMap (q : F[X]) :
    ratBC ι (algebraMap F[X] (RatFunc F) q) = algebraMap F'[X] (RatFunc F') (q.map ι) := by
  have h := RatFunc.liftRingHom_apply_div
    ((algebraMap F'[X] (RatFunc F')).comp (Polynomial.mapRingHom ι)) (le_comap ι) q 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

lemma ratBC_X : ratBC ι RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratBC_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

lemma ratBC_C (c : F) : ratBC ι (RatFunc.C c) = RatFunc.C (ι c) := by
  rw [← RatFunc.algebraMap_C, ratBC_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

lemma ratBC_comp {F'' : Type} [Field F''] (ι' : F' →+* F'') : (ratBC ι').comp (ratBC ι) = ratBC (ι'.comp ι) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors F[X]) (RingHom.ext fun q => ?_)
  simp only [RingHom.comp_apply, ratBC_algebraMap, Polynomial.map_map]

end Rat

section MapC

variable {F F' : Type} [Field F] [DecidableEq F] [Field F'] [DecidableEq F'] (ι : F →+* F')

lemma toPolyK_mapC (C : Curve F) : C.toPolyK.map (ratBC ι) = (CM.mapC ι C).toPolyK := by
  unfold Curve.toPolyK
  rw [Polynomial.map_map, Risch.GC.R2.toPoly_mapC, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => by simp only [RingHom.comp_apply, ratBC_algebraMap, Polynomial.coe_mapRingHom]

/-- A ring hom out of `FF C` is fixed by the images of `x`, `y` and the constants. -/
theorem ffHom_ext (C : Curve F) {T : Type*} [Semiring T] (ψ₁ ψ₂ : FF C →+* T) (hx : ψ₁ (xF C) = ψ₂ (xF C))
    (hy : ψ₁ (yF C) = ψ₂ (yF C))
    (hc : ∀ c : F, ψ₁ (algebraMap F (FF C) c) = ψ₂ (algebraMap F (FF C) c)) : ψ₁ = ψ₂ := by
  refine AdjoinRoot.ringHom_ext ?_ hy
  have hpoly : (ψ₁.comp (AdjoinRoot.of C.toPolyK)).comp (algebraMap F[X] (RatFunc F)) =
      (ψ₂.comp (AdjoinRoot.of C.toPolyK)).comp (algebraMap F[X] (RatFunc F)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have e : (AdjoinRoot.of C.toPolyK) (algebraMap F[X] (RatFunc F) (Polynomial.C a)) =
          algebraMap F (FF C) a := by
        rw [IsScalarTower.algebraMap_apply F (RatFunc F) (FF C),
          IsScalarTower.algebraMap_apply F F[X] (RatFunc F), Polynomial.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
        rfl
      simp only [RingHom.comp_apply, e, hc a]
    · have hX : (AdjoinRoot.of C.toPolyK) (algebraMap F[X] (RatFunc F) X) = xF C := by
        rw [RatFunc.algebraMap_X]; rfl
      simp only [RingHom.comp_apply, hX, hx]
  exact IsLocalization.ringHom_ext (nonZeroDivisors F[X]) hpoly

variable (D : Curve F) (D' : Curve F') (hD : D.toPolyK.map (ratBC ι) = D'.toPolyK)

/-- **The coefficient map** `FF D → FF D'` (`x ↦ x`, `y ↦ y`, `c ↦ ι c`), for `D'` with the mapped polynomial. -/
noncomputable def bcMap : FF D →+* FF D' :=
  AdjoinRoot.lift ((algebraMap (RatFunc F') (FF D')).comp (ratBC ι)) (yF D') (by
    rw [← Polynomial.eval₂_map, hD]; exact AdjoinRoot.eval₂_root _)

lemma bcMap_algebraMap (r : RatFunc F) :
    bcMap ι D D' hD (algebraMap (RatFunc F) (FF D) r) = algebraMap (RatFunc F') (FF D') (ratBC ι r) :=
  AdjoinRoot.lift_of _

lemma bcMap_y : bcMap ι D D' hD (yF D) = yF D' := AdjoinRoot.lift_root _

lemma bcMap_x : bcMap ι D D' hD (xF D) = xF D' := by
  unfold xF; rw [bcMap_algebraMap, ratBC_X]

lemma bcMap_const (c : F) : bcMap ι D D' hD (algebraMap F (FF D) c) = algebraMap F' (FF D') (ι c) := by
  rw [IsScalarTower.algebraMap_apply F (RatFunc F) (FF D), bcMap_algebraMap,
    IsScalarTower.algebraMap_apply F' (RatFunc F') (FF D')]
  congr 1
  rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C, ratBC_C]

lemma bcMap_comp :
    (algebraMap F'[X] (FF D')).comp (mapRingHom ι) = (bcMap ι D D' hD).comp (algebraMap F[X] (FF D)) := by
  refine RingHom.ext fun q => ?_
  simp only [RingHom.comp_apply, coe_mapRingHom]
  rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF D), bcMap_algebraMap, ratBC_algebraMap,
    ← IsScalarTower.algebraMap_apply]

lemma bcMap_mem (a : K.OC D) : bcMap ι D D' hD (a : FF D) ∈ K.OC D' :=
  (mem_integralClosure_iff _ _).2
    (IsIntegral.map_of_comp_eq (mapRingHom ι) (bcMap ι D D' hD) (bcMap_comp ι D D' hD)
      ((mem_integralClosure_iff _ _).1 a.2))

/-- The coefficient map on the integral closures. -/
noncomputable def bcO : K.OC D →+* K.OC D' :=
  ((bcMap ι D D' hD).comp (algebraMap (K.OC D) (FF D))).codRestrict _ (bcMap_mem ι D D' hD)

lemma bcO_coe (a : K.OC D) : ((bcO ι D D' hD a : K.OC D') : FF D') = bcMap ι D D' hD a := rfl

end MapC

/-! ## Over `𝔽_p`: contraction of places, and the coefficient Frobenius -/

section Fp

variable (p : ℕ) [Fact p.Prime]


variable (D : Curve (ZMod p)) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod p)) (FF D)]
  (D' : Curve (Kbar p)) [Fact (Irreducible D'.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF D')]
  (hD : D.toPolyK.map (ratBC (algebraMap (ZMod p) (Kbar p))) = D'.toPolyK)

lemma comp_zmod (τ : (Kbar p) →+* (Kbar p)) : τ.comp (algebraMap (ZMod p) (Kbar p)) = (algebraMap (ZMod p) (Kbar p)) := RingHom.ext_zmod _ _

include hD in
lemma hfix (τ : (Kbar p) →+* (Kbar p)) : D'.toPolyK.map (ratBC τ) = D'.toPolyK := by
  rw [← hD, Polynomial.map_map, ratBC_comp, comp_zmod]

/-- A coefficient map `τ` of `FF D'` fixes `ψ(FF D)`. -/
lemma bcMap_fix (τ : (Kbar p) →+* (Kbar p)) (z : FF D) :
    bcMap τ D' D' (hfix p D D' hD τ) (bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD z) = bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD z := by
  have h : (bcMap τ D' D' (hfix p D D' hD τ)).comp (bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD) = bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD := by
    refine ffHom_ext D _ _ ?_ ?_ ?_
    · simp only [RingHom.comp_apply, bcMap_x]
    · simp only [RingHom.comp_apply, bcMap_y]
    · intro c
      simp only [RingHom.comp_apply, bcMap_const]
      rw [← RingHom.comp_apply τ (algebraMap (ZMod p) (Kbar p)), comp_zmod]
  exact RingHom.congr_fun h z

/-- Every nonzero ideal of `OC D'` meets `𝔽_p[x]`: `𝔽̄_p` is algebraic over `𝔽_p`. -/
lemma exists_c (I : Ideal (K.OC D')) (hI : I ≠ ⊥) :
    ∃ c : (ZMod p)[X], c ≠ 0 ∧ algebraMap (Kbar p)[X] (K.OC D') (c.map (algebraMap (ZMod p) (Kbar p))) ∈ I := by
  let _ : Algebra (ZMod p)[X] (Kbar p)[X] := (mapRingHom (algebraMap (ZMod p) (Kbar p))).toAlgebra
  let _ : Algebra (ZMod p)[X] (K.OC D') := ((algebraMap (Kbar p)[X] (K.OC D')).comp (mapRingHom (algebraMap (ZMod p) (Kbar p)))).toAlgebra
  have : IsScalarTower (ZMod p)[X] (Kbar p)[X] (K.OC D') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hC : ∀ k : (Kbar p), IsIntegral (ZMod p)[X] (Polynomial.C k) := by
    intro k
    have hk : IsIntegral (ZMod p) k := Algebra.IsIntegral.isIntegral k
    exact IsIntegral.map_of_comp_eq (Polynomial.C : ZMod p →+* (ZMod p)[X]) (Polynomial.C : (Kbar p) →+* (Kbar p)[X])
      (RingHom.ext_zmod _ _) hk
  have hX : IsIntegral (ZMod p)[X] (X : (Kbar p)[X]) := by
    have h := isIntegral_algebraMap (R := (ZMod p)[X]) (A := (Kbar p)[X]) (x := X)
    rwa [RingHom.algebraMap_toAlgebra, coe_mapRingHom, Polynomial.map_X] at h
  have : Algebra.IsIntegral (ZMod p)[X] (Kbar p)[X] := ⟨fun q => by
    induction q using Polynomial.induction_on with
    | C a => exact hC a
    | add q r hq hr => exact hq.add hr
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact h.mul hX⟩
  obtain ⟨r, hr, hr0⟩ := I.ne_bot_iff.mp hI
  have hint : IsIntegral (ZMod p)[X] r := isIntegral_trans r (Algebra.IsIntegral.isIntegral (R := (Kbar p)[X]) r)
  obtain ⟨c, hc, hc0⟩ := (Ideal.under (ZMod p)[X] I).ne_bot_iff.mp (Ideal.under_ne_bot_of_integral_mem hr0 hr hint)
  exact ⟨c, hc0, hc⟩

/-- A height-one prime of `OC D'` contracts to a height-one prime `P` of `OC D`, with `v ∘ ψ = v_P^e`. -/
theorem exists_under (v : HeightOneSpectrum (K.OC D')) :
    ∃ (P : HeightOneSpectrum (K.OC D)) (e : ℕ), 1 ≤ e ∧
      (∀ a : K.OC D, a ∈ P.asIdeal ↔ a ∈ v.asIdeal.comap (bcO (algebraMap (ZMod p) (Kbar p)) D D' hD)) ∧
      ∀ z : FF D, v.valuation (FF D') (bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD z) = P.valuation (FF D) z ^ e := by
  let ψO := bcO (algebraMap (ZMod p) (Kbar p)) D D' hD
  let P₀ : Ideal (K.OC D) := v.asIdeal.comap ψO
  have hP₀ : P₀ ≠ ⊥ := by
    obtain ⟨c, hc0, hc⟩ := exists_c p D' v.asIdeal v.ne_bot
    rw [Ne, Submodule.eq_bot_iff]
    intro h
    have hmem : algebraMap (ZMod p)[X] (K.OC D) c ∈ P₀ := by
      rw [Ideal.mem_comap]
      convert hc using 1
      apply Subtype.ext
      have := congrArg (fun f => f c) (bcMap_comp (algebraMap (ZMod p) (Kbar p)) D D' hD)
      simp only [RingHom.comp_apply, coe_mapRingHom] at this
      exact this.symm
    have h0 := congrArg (fun x : K.OC D => (x : FF D)) (h _ hmem)
    simp only [ZeroMemClass.coe_zero] at h0
    change algebraMap (ZMod p)[X] (FF D) c = 0 at h0
    rw [IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) (FF D),
      map_eq_zero_iff _ (algebraMap (RatFunc (ZMod p)) (FF D)).injective,
      map_eq_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))] at h0
    exact hc0 h0
  let P : HeightOneSpectrum (K.OC D) := ⟨P₀, Ideal.IsPrime.comap ψO, hP₀⟩
  let w := (v.valuation (FF D')).comap (bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD)
  have hwa : ∀ a : K.OC D, w (algebraMap (K.OC D) (FF D) a) =
      v.valuation (FF D') (algebraMap (K.OC D') (FF D') (ψO a)) := fun _ => rfl
  have hle : ∀ a : K.OC D, w (algebraMap (K.OC D) (FF D) a) ≤ 1 := fun a => by
    rw [hwa]; exact v.valuation_le_one (ψO a)
  have hlt : ∀ a : K.OC D, w (algebraMap (K.OC D) (FF D) a) < 1 ↔ a ∈ P.asIdeal := fun a => by
    rw [hwa]; exact v.valuation_lt_one_iff_mem (ψO a)
  obtain ⟨e, he, hw⟩ := Risch.AlgC.M2.valuation_eq_pow_of_le_one P w hle hlt
  exact ⟨P, e, he, fun a => Iff.rfl, fun z => hw z⟩

/-! ## `FF D'` is spanned by `ψ(FF D)` over `𝔽̄_p`; a finite field of coefficients -/

/-- **`FF D'` is spanned over `𝔽̄_p` by `ψ(FF D)`**: the subalgebra generated over `ψ(FF D)` by the constants is
algebraic, hence a field, and contains `x` and `y`. -/
theorem exists_span (z : FF D') : ∃ (n : ℕ) (c : Fin n → Kbar p) (f : Fin n → FF D),
    z = ∑ i, bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD (f i) * algebraMap (Kbar p) (FF D') (c i) := by
  let ψ := bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD
  let _ : Algebra (FF D) (FF D') := ψ.toAlgebra
  have hψ : ∀ f, algebraMap (FF D) (FF D') f = ψ f := fun _ => rfl
  let S : Set (FF D') := Set.range (algebraMap (Kbar p) (FF D'))
  let R : Subalgebra (FF D) (FF D') := Algebra.adjoin (FF D) S
  have hint : ∀ x ∈ S, IsIntegral (FF D) x := by
    rintro _ ⟨c, rfl⟩
    have hc : IsIntegral (ZMod p) c := Algebra.IsIntegral.isIntegral c
    exact IsIntegral.map_of_comp_eq (algebraMap (ZMod p) (FF D)) (algebraMap (Kbar p) (FF D'))
      (RingHom.ext_zmod _ _) hc
  have hRint : Algebra.IsIntegral (FF D) R := Algebra.IsIntegral.adjoin hint
  have hinv : ∀ x ∈ R, x⁻¹ ∈ R := fun x hx => by
    have h1 : IsIntegral (FF D) x := by
      simpa using (hRint.isIntegral (⟨x, hx⟩ : R)).map R.val
    exact Subalgebra.inv_mem_of_algebraic R (x := ⟨x, hx⟩) h1.isAlgebraic
  have hconst : ∀ c, algebraMap (Kbar p) (FF D') c ∈ R := fun c => Algebra.subset_adjoin ⟨c, rfl⟩
  have hpsi : ∀ f, ψ f ∈ R := fun f => by rw [← hψ]; exact R.algebraMap_mem f
  have hX : algebraMap (Kbar p)[X] (FF D') X ∈ R := by
    have : algebraMap (Kbar p)[X] (FF D') X = xF D' := by
      rw [IsScalarTower.algebraMap_apply (Kbar p)[X] (RatFunc (Kbar p)) (FF D'), RatFunc.algebraMap_X]; rfl
    rw [this, ← bcMap_x (algebraMap (ZMod p) (Kbar p)) D D' hD]
    exact hpsi _
  have hpoly : ∀ q : (Kbar p)[X], algebraMap (Kbar p)[X] (FF D') q ∈ R := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact hconst a
    | add q r hq hr => rw [map_add]; exact R.add_mem hq hr
    | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact R.mul_mem h hX
  have hrat : ∀ r : RatFunc (Kbar p), algebraMap (RatFunc (Kbar p)) (FF D') r ∈ R := by
    intro r
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := (Kbar p)[X]) r
    rw [map_div₀, div_eq_mul_inv, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact R.mul_mem (hpoly a) (hinv _ (hpoly b))
  have htop : ∀ w : FF D', w ∈ R := by
    intro w
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective w
    induction g using Polynomial.induction_on with
    | C a => rw [AdjoinRoot.mk_C]; exact hrat a
    | add q r hq hr => rw [map_add]; exact R.add_mem hq hr
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      refine R.mul_mem h ?_
      change yF D' ∈ R
      rw [← bcMap_y (algebraMap (ZMod p) (Kbar p)) D D' hD]
      exact hpsi _
  have hz : z ∈ Submodule.span (FF D) S := by
    have h1 := htop z
    have h2 : z ∈ Subalgebra.toSubmodule R := h1
    rw [Algebra.adjoin_eq_span] at h2
    refine Submodule.span_mono ?_ h2
    have : Submonoid.closure S ≤ MonoidHom.mrange (RingHom.toMonoidHom (algebraMap (Kbar p) (FF D'))) :=
      Submonoid.closure_le.2 fun _ ⟨c, hc⟩ => ⟨c, hc⟩
    intro w hw
    obtain ⟨c, rfl⟩ := this hw
    exact ⟨c, rfl⟩
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hz
  refine ⟨n, fun i => (g i).2.choose, f, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, hψ, (g i).2.choose_spec]

/-- The characters `c ↦ c^{p^j}`, `j < [L : 𝔽_p]`, are distinct on a finite subfield `L` of `𝔽̄_p`. -/
lemma pow_inj_on (L : IntermediateField (ZMod p) (Kbar p)) [FiniteDimensional (ZMod p) L] {i j : ℕ}
    (hij : i < j) (hj : j < Module.finrank (ZMod p) L) :
    ∃ c : L, (c : Kbar p) ^ (p ^ i) ≠ (c : Kbar p) ^ (p ^ j) := by
  by_contra hall
  push Not at hall
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set d := j - i
  have hfix : ∀ c : L, (c : Kbar p) ^ (p ^ d) = c := by
    intro c
    have h := hall c
    have hinj : Function.Injective (iterateFrobenius (Kbar p) p i) := (iterateFrobenius (Kbar p) p i).injective
    apply hinj
    simp only [iterateFrobenius_def]
    rw [h, ← pow_mul, ← pow_add, show d + i = j by omega]
  have : Finite L := Module.finite_of_finite (ZMod p)
  have : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = p ^ Module.finrank (ZMod p) L := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card]
  let q : (Kbar p)[X] := X ^ (p ^ d) - X
  have hd1 : 1 < p ^ d := Nat.one_lt_pow (by omega) hp
  have hsub : Finset.univ.image (fun c : L => (c : Kbar p)) ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero (Kbar p) hd1)]
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, hfix c, sub_self]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hcard] at h1
  have h2 := (Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq (Kbar p) hd1] at h2
  have h3 : p ^ Module.finrank (ZMod p) L ≤ p ^ d := h1.trans h2
  have h4 : p ^ d < p ^ Module.finrank (ZMod p) L := Nat.pow_lt_pow_right hp (by omega)
  omega

/-- **A finite field of coefficients**: `t = Σ_m b_m ψ(g_m)` with `(b_m^{p^j})_{j,m}` invertible. -/
theorem exists_rep (t : FF D') : ∃ (k : ℕ) (b : Fin k → Kbar p) (g : Fin k → FF D),
    t = ∑ m, bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD (g m) * algebraMap (Kbar p) (FF D') (b m) ∧
      (Matrix.of fun (j m : Fin k) => b m ^ (p ^ (j : ℕ))).det ≠ 0 := by
  classical
  let ψ := bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD
  obtain ⟨n, c, f, hz⟩ := exists_span p D D' hD t
  let L := IntermediateField.adjoin (ZMod p) (Set.range c)
  have : FiniteDimensional (ZMod p) L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let k := Module.finrank (ZMod p) L
  let bL := Module.finBasis (ZMod p) L
  have hcL : ∀ i, c i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let r : Fin n → Fin k → ZMod p := fun i m => bL.repr ⟨c i, hcL i⟩ m
  have hc : ∀ i, c i = ∑ m, algebraMap (ZMod p) (Kbar p) (r i m) * (bL m : Kbar p) := by
    intro i
    have h := congrArg (fun x : L => (x : Kbar p)) (bL.sum_repr ⟨c i, hcL i⟩)
    simp only [IntermediateField.coe_sum, Algebra.smul_def] at h
    exact h.symm
  refine ⟨k, fun m => bL m, fun m => ∑ i, algebraMap (ZMod p) (FF D) (r i m) * f i, ?_, ?_⟩
  · rw [hz]
    simp only [hc, map_sum, map_mul, bcMap_const, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← IsScalarTower.algebraMap_apply]
    ring
  · intro hdet
    obtain ⟨μ, hμ0, hμ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    have hcol : ∀ m, ∑ j, μ j * (bL m : Kbar p) ^ (p ^ (j : ℕ)) = 0 := fun m => by
      have := congrFun hμ m
      simpa [Matrix.vecMul, dotProduct] using this
    let χ : Fin k → (L →* Kbar p) := fun j => (powMonoidHom (p ^ (j : ℕ))).comp L.val.toMonoidHom
    have hχ : Function.Injective χ := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · obtain ⟨x, hx⟩ := pow_inj_on p L h j.2
        exact hx (DFunLike.congr_fun hij x)
      · obtain ⟨x, hx⟩ := pow_inj_on p L h i.2
        exact hx (DFunLike.congr_fun hij x).symm
    have hli := (linearIndependent_monoidHom L (Kbar p)).comp χ hχ
    have hsum : ∑ j, μ j • (fun x => (χ j) x) = (0 : L → Kbar p) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, χ, MonoidHom.coe_comp,
        Function.comp_apply, powMonoidHom_apply]
      have hx := bL.sum_repr x
      have hxK : (x : Kbar p) = ∑ m, algebraMap (ZMod p) (Kbar p) (bL.repr x m) * (bL m : Kbar p) := by
        have h := congrArg (fun y : L => (y : Kbar p)) hx
        simp only [IntermediateField.coe_sum, Algebra.smul_def] at h
        exact h.symm
      have hpow : ∀ j : Fin k, (x : Kbar p) ^ (p ^ (j : ℕ)) =
          ∑ m, algebraMap (ZMod p) (Kbar p) (bL.repr x m) * (bL m : Kbar p) ^ (p ^ (j : ℕ)) := by
        intro j
        have h := congrArg (iterateFrobenius (Kbar p) p j) hxK
        simp only [map_sum, map_mul, iterateFrobenius_def] at h
        rw [h]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        rw [← iterateFrobenius_def (R := Kbar p) (p := p), ← RingHom.comp_apply, comp_zmod]
      change ∑ j, μ j * ((x : Kbar p) ^ (p ^ (j : ℕ))) = 0
      simp only [hpow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      have := hcol m
      calc ∑ j, μ j * (algebraMap (ZMod p) (Kbar p) (bL.repr x m) * (bL m : Kbar p) ^ (p ^ (j : ℕ)))
          = algebraMap (ZMod p) (Kbar p) (bL.repr x m) * ∑ j, μ j * (bL m : Kbar p) ^ (p ^ (j : ℕ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
        _ = 0 := by rw [this, mul_zero]
    exact hμ0 (funext fun j => Fintype.linearIndependent_iff.1 hli μ hsum j)

/-! ## The index is `1` -/

lemma val_const_le (v : HeightOneSpectrum (K.OC D')) (c : Kbar p) :
    v.valuation (FF D') (algebraMap (Kbar p) (FF D') c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply (Kbar p) (K.OC D') (FF D')]
  exact v.valuation_le_one _

/-- **Every height-one prime of `OC D'` lies over one of `OC D` with index `1`.** -/
theorem exists_under_one (v : HeightOneSpectrum (K.OC D')) :
    ∃ P : HeightOneSpectrum (K.OC D),
      (∀ a : K.OC D, a ∈ P.asIdeal ↔ a ∈ v.asIdeal.comap (bcO (algebraMap (ZMod p) (Kbar p)) D D' hD)) ∧
      ∀ z : FF D, v.valuation (FF D') (bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD z) = P.valuation (FF D) z := by
  classical
  obtain ⟨P, e, he, hmem, hval⟩ := exists_under p D D' hD v
  refine ⟨P, hmem, fun z => ?_⟩
  suffices h1 : e = 1 by rw [hval, h1, pow_one]
  let ψ := bcMap (algebraMap (ZMod p) (Kbar p)) D D' hD
  let ψO := bcO (algebraMap (ZMod p) (Kbar p)) D D' hD
  -- a nonzero `a ∈ P` and the finitely many primes containing `ψ a`
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  have hψa : ψO a ≠ 0 := by
    intro h0
    apply ha0
    have := congrArg (fun x : K.OC D' => (x : FF D')) h0
    simp only [ZeroMemClass.coe_zero] at this
    exact Subtype.ext ((map_eq_zero_iff _ ψ.injective).1 this)
  have hav : ψO a ∈ v.asIdeal := (hmem a).1 haP
  have hfin := K.finite_setOf_mem hψa
  let T : Finset (HeightOneSpectrum (K.OC D')) := hfin.toFinset.erase v
  -- `s` in every prime of `T`, not in `v`
  have hnle : ¬ (∏ w ∈ T, w.asIdeal) ≤ v.asIdeal := by
    rw [v.isPrime.prod_le]
    rintro ⟨w, hwT, hle⟩
    have hwv : w ≠ v := (Finset.mem_erase.1 hwT).1
    have : w.asIdeal = v.asIdeal := w.isMaximal.eq_of_le v.isPrime.ne_top hle
    exact hwv (HeightOneSpectrum.ext this)
  obtain ⟨s, hsT, hsv⟩ := IsConcreteLE.not_le_iff_exists.1 hnle
  obtain ⟨u, hu⟩ := v.intValuation_exists_uniformizer
  let t₀ : K.OC D' := u * s
  have huv : u ∈ v.asIdeal := (v.intValuation_lt_one_iff_mem u).1 (by rw [hu, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hs1 : v.intValuation s = 1 :=
    le_antisymm (v.intValuation_le_one s) (not_lt.1 fun h => hsv ((v.intValuation_lt_one_iff_mem s).1 h))
  have ht₀ : v.valuation (FF D') (t₀ : FF D') = WithZero.exp (-1) := by
    rw [show ((t₀ : K.OC D') : FF D') = algebraMap (K.OC D') (FF D') t₀ from rfl, v.valuation_of_algebraMap,
      map_mul, hu, hs1, mul_one]
  have ht₀T : ∀ w ∈ T, t₀ ∈ w.asIdeal := fun w hw =>
    Ideal.mul_mem_left _ _ ((Ideal.prod_le_inf.trans (Finset.inf_le hw)) hsT)
  -- the conjugates `Θ_j t` lie in `v`
  let τ : ℕ → (Kbar p →+* Kbar p) := fun j => iterateFrobenius (Kbar p) p j
  let Θ : ℕ → (FF D' →+* FF D') := fun j => bcMap (τ j) D' D' (hfix p D D' hD (τ j))
  let ΘO : ℕ → (K.OC D' →+* K.OC D') := fun j => bcO (τ j) D' D' (hfix p D D' hD (τ j))
  have hΘv : ∀ j, v.valuation (FF D') (Θ j (t₀ : FF D')) < 1 := by
    intro j
    let wj : Ideal (K.OC D') := v.asIdeal.comap (ΘO j)
    have hfixa : ΘO j (ψO a) = ψO a := Subtype.ext (by
      rw [bcO_coe, bcO_coe]
      exact bcMap_fix p D D' hD (τ j) _)
    have hwa : ψO a ∈ wj := by rw [Ideal.mem_comap, hfixa]; exact hav
    have hw0 : wj ≠ ⊥ := fun h => hψa (by rw [h] at hwa; exact (Submodule.mem_bot _).1 hwa)
    let W : HeightOneSpectrum (K.OC D') := ⟨wj, Ideal.IsPrime.comap _, hw0⟩
    have ht : t₀ ∈ wj := by
      by_cases hWv : W = v
      · have : wj = v.asIdeal := congrArg HeightOneSpectrum.asIdeal hWv
        rw [this]; exact Ideal.mul_mem_right _ _ huv
      · exact ht₀T W (Finset.mem_erase.2 ⟨hWv, hfin.mem_toFinset.2 hwa⟩)
    have : Θ j (t₀ : FF D') = algebraMap (K.OC D') (FF D') (ΘO j t₀) := rfl
    rw [this]
    exact (v.valuation_lt_one_iff_mem _).2 ht
  -- a finite field of coefficients
  obtain ⟨k, b, g, ht, hdet⟩ := exists_rep p D D' hD (t₀ : FF D')
  have hΘt : ∀ j : ℕ, Θ j (t₀ : FF D') = ∑ m, ψ (g m) * algebraMap (Kbar p) (FF D') (b m ^ (p ^ j)) := by
    intro j
    rw [ht, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, bcMap_fix p D D' hD (τ j), bcMap_const]
    rfl
  let M : Matrix (Fin k) (Fin k) (Kbar p) := Matrix.of fun (j m : Fin k) => b m ^ (p ^ (j : ℕ))
  have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet)
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).1 hMu)
  have hg : ∀ m, ψ (g m) = ∑ j : Fin k, algebraMap (Kbar p) (FF D') (M⁻¹ m j) * Θ j (t₀ : FF D') := by
    intro m
    simp only [hΘt, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow : ∀ m', ∑ j : Fin k, M⁻¹ m j * M j m' = if m = m' then 1 else 0 := fun m' => by
      have := congrFun (congrFun hNM m) m'
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    have : ∀ m', ∑ j : Fin k, algebraMap (Kbar p) (FF D') (M⁻¹ m j) *
        (ψ (g m') * algebraMap (Kbar p) (FF D') (b m' ^ (p ^ (j : ℕ)))) =
        ψ (g m') * algebraMap (Kbar p) (FF D') (if m = m' then 1 else 0) := fun m' => by
      rw [← hrow m', map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M, Matrix.of_apply, map_mul]
      ring
    simp only [this]
    rw [Finset.sum_eq_single m (fun m' _ hm' => by simp [Ne.symm hm'])
      (fun h => absurd (Finset.mem_univ m) h)]
    simp
  have hgv : ∀ m, v.valuation (FF D') (ψ (g m)) < 1 := by
    intro m
    rw [hg m]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_const_le p D' v _)) (hΘv j)
  have hgP : ∀ m, P.valuation (FF D) (g m) ^ e ≤ WithZero.exp (-(e : ℤ)) := by
    intro m
    have h := hgv m
    rw [hval] at h
    have hlt : P.valuation (FF D) (g m) < 1 := by
      by_contra hge
      push Not at hge
      exact absurd h (not_lt.2 (one_le_pow₀ hge))
    have hle : P.valuation (FF D) (g m) ≤ WithZero.exp (-1) :=
      Risch.GC.C5c.le_exp_of_lt_exp_add_one (by simpa using hlt)
    calc P.valuation (FF D) (g m) ^ e ≤ WithZero.exp (-1) ^ e := pow_le_pow_left₀ zero_le hle e
      _ = WithZero.exp (-(e : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
  have htle : v.valuation (FF D') (t₀ : FF D') ≤ WithZero.exp (-(e : ℤ)) := by
    rw [ht]
    refine Valuation.map_sum_le _ fun m _ => ?_
    rw [map_mul, hval]
    exact (mul_le_of_le_one_right' (val_const_le p D' v _)).trans (hgP m)
  rw [ht₀, WithZero.exp_le_exp] at htle
  omega

end Fp

end Risch.GC.C6c.Ord.FFRed

/-! ## S9 -/

namespace Risch.GC.C6c.Ord

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)

section L9

variable {F F' : Type} [Field F] [DecidableEq F] [PerfectField F] [Field F'] [DecidableEq F'] [PerfectField F']

/-- **C6c-3-S9 `exists_ffRed`** (the constant-field extension `𝔽_p ⊂ 𝔽̄_p` is unramified): the map
`FF C₀ → FF C̄₀` extending `algebraMap` exists, and every place of `C̄₀` lies over a place of `C₀` with index 1. -/
theorem exists_ffRed (p : ℕ) [Fact p.Prime] (C0 : Curve (ZMod p)) [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod p)) (FF C0)]
    [Fact (Irreducible (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0))] :
    ∃ ιF : FF C0 →+* FF (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0),
      RelMap0 (algebraMap (ZMod p) (Kbar p)) C0 (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0) ιF ∧
      ∀ Q' : Risch.GC.K.Place (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0), ∃ Q : Risch.GC.K.Place C0,
        ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z := by
  have hD : C0.toPolyK.map (FFRed.ratBC (algebraMap (ZMod p) (Kbar p))) =
      (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0).toPolyK := FFRed.toPolyK_mapC _ C0
  have hDi : C0.atInf.toPolyK.map (FFRed.ratBC (algebraMap (ZMod p) (Kbar p))) =
      (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0).atInf.toPolyK := by
    rw [CM.atInf_map]; exact FFRed.toPolyK_mapC _ C0.atInf
  let ψ := FFRed.bcMap (algebraMap (ZMod p) (Kbar p)) C0 _ hD
  let ψi := FFRed.bcMap (algebraMap (ZMod p) (Kbar p)) C0.atInf _ hDi
  have hphi : ∀ z, Risch.GC.K.phiInf (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0) (ψ z) =
      ψi (Risch.GC.K.phiInf C0 z) := by
    have h : (Risch.GC.K.phiInf (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0)).toRingHom.comp ψ =
        ψi.comp (Risch.GC.K.phiInf C0).toRingHom := by
      refine FFRed.ffHom_ext C0 _ _ ?_ ?_ ?_
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ψ, ψi,
          FFRed.bcMap_x, Risch.GC.K.phiInf_xF, map_inv₀]
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ψ, ψi,
          FFRed.bcMap_y, Risch.GC.K.phiInf_yF, map_mul, map_inv₀, map_pow, FFRed.bcMap_x, CM.infExp_map]
      · intro c
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ψ, ψi,
          FFRed.bcMap_const, Risch.GC.K.phiInf_const]
    exact fun z => RingHom.congr_fun h z
  refine ⟨ψ, ⟨FFRed.bcMap_x _ _ _ hD, FFRed.bcMap_y _ _ _ hD, fun c => FFRed.bcMap_const _ _ _ hD c⟩, ?_⟩
  rintro (v | w)
  · obtain ⟨P, -, hP⟩ := FFRed.exists_under_one p C0 _ hD v
    exact ⟨.inl P, fun z => hP z⟩
  · obtain ⟨P, hmem, hP⟩ := FFRed.exists_under_one p C0.atInf _ hDi w.1
    have hX : algebraMap (ZMod p)[X] (Risch.GC.K.OC C0.atInf) X ∈ P.asIdeal := by
      rw [hmem, Ideal.mem_comap]
      have : FFRed.bcO (algebraMap (ZMod p) (Kbar p)) C0.atInf _ hDi
          (algebraMap (ZMod p)[X] (Risch.GC.K.OC C0.atInf) X) =
          algebraMap (Kbar p)[X] (Risch.GC.K.OC (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0).atInf) X := by
        apply Subtype.ext
        rw [FFRed.bcO_coe]
        have h := RingHom.congr_fun (FFRed.bcMap_comp (algebraMap (ZMod p) (Kbar p)) C0.atInf _ hDi) X
        simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X] at h
        exact h.symm
      rw [this]
      exact w.2
    refine ⟨.inr ⟨P, hX⟩, fun z => ?_⟩
    change w.1.valuation _ (Risch.GC.K.phiInf _ (ψ z)) = P.valuation _ (Risch.GC.K.phiInf C0 z)
    rw [hphi]
    exact hP _

end L9

end Risch.GC.C6c.Ord

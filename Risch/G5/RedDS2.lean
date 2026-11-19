import Risch.G5.RedInfVal

/-!
# G5c milestone 2 (C2-br): D-S2 (signed off, ADR 0038 amendment D)

The three statements, verbatim from the ADR's Appendix A (v2c):
* `ordK_bridge`: at a `𝕂`-point over a place `v`, `ordK = ord_v` (`ordK_bridge_fin`,
  `ordK_bridge_inf`);
* `ordK_transc`: at an affine point with `x` transcendental over `ℚ`, every nonzero element has
  order `0` (the norm over `ℚ` is nonzero, by the irreducibility of `yⁿ − f`, and does not vanish
  at a transcendental point);
* `overPl_unique`: a point with some nonzero order lies over exactly one place (an algebraic affine
  point: the kernel of evaluation on `OC C` is a height-one prime; `∞`: the one infinite place).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section EvIdeal

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

/-- Coordinates of an element of `OC C` (Bézout). -/
noncomputable def coOC (a : OC C) : Fin C.n → ℚ[X] := Classical.choose (exists_inR_OC C hf gw hgw a)

lemma coOC_spec (a : OC C) : InR C (a : FF C) (coOC C hf gw hgw a) :=
  Classical.choose_spec (exists_inR_OC C hf gw hgw a)

lemma coOC_poly (q : ℚ[X]) : coOC C hf gw hgw (algebraMap ℚ[X] (OC C) q) = polyB C.n q :=
  inR_unique C hf (coOC_spec C hf gw hgw _) (inR_polyB C q)

variable (ξ η : PadicAlgCl p) (hon : η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ)
include hon

/-- The elements of `OC C` vanishing at `(ξ, η)`. -/
noncomputable def evIdeal : Ideal (OC C) where
  carrier := {a | evK (p := p) (coOC C hf gw hgw a) ξ η = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [inR_unique C hf (coOC_spec C hf gw hgw (a + b))
      (by rw [Subalgebra.coe_add]; exact inR_add C (coOC_spec C hf gw hgw a) (coOC_spec C hf gw hgw b)),
      evK_add, ha, hb, add_zero]
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [inR_unique C hf (coOC_spec C hf gw hgw 0) (by rw [ZeroMemClass.coe_zero]; exact inR_zero C)]
    simp [evK, toKK]
  smul_mem' := fun c a ha => by
    simp only [Set.mem_setOf_eq, smul_eq_mul] at *
    rw [evK_prod (isProdRep_of_inR C hf (coOC_spec C hf gw hgw c) (coOC_spec C hf gw hgw a)
      (by rw [← Subalgebra.coe_mul]; exact coOC_spec C hf gw hgw (c * a))) ξ η hon, ha, mul_zero]

lemma mem_evIdeal (a : OC C) :
    a ∈ evIdeal C hf gw hgw ξ η hon ↔ evK (p := p) (coOC C hf gw hgw a) ξ η = 0 := Iff.rfl

lemma evIdeal_ne_top : evIdeal C hf gw hgw ξ η hon ≠ ⊤ := by
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  intro h
  have h1 : (1 : OC C) ∈ evIdeal C hf gw hgw ξ η hon := h ▸ Submodule.mem_top
  rw [mem_evIdeal, show (1 : OC C) = algebraMap ℚ[X] (OC C) 1 from (map_one _).symm, coOC_poly,
    evK_polyB (p := p) hn] at h1
  unfold toKK at h1
  rw [Polynomial.map_one, eval_one] at h1
  exact one_ne_zero h1

lemma evIdeal_isPrime : (evIdeal C hf gw hgw ξ η hon).IsPrime := by
  refine ⟨evIdeal_ne_top C hf gw hgw ξ η hon, fun {a b} hab => ?_⟩
  rw [mem_evIdeal, evK_prod (isProdRep_of_inR C hf (coOC_spec C hf gw hgw a) (coOC_spec C hf gw hgw b)
    (by rw [← Subalgebra.coe_mul]; exact coOC_spec C hf gw hgw (a * b))) ξ η hon] at hab
  rcases mul_eq_zero.1 hab with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma le_evIdeal (v : HeightOneSpectrum (OC C)) (hP : OverPl (p := p) C f (.inl v) (some (ξ, η))) :
    v.asIdeal ≤ evIdeal C hf gw hgw ξ η hon := by
  intro a ha
  rw [mem_evIdeal]
  refine hP.2 (a : FF C) _ (coOC_spec C hf gw hgw a) ?_
  show v.valuation (FF C) (algebraMap (OC C) (FF C) a) < 1
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ha

lemma overPl_of_eq (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal = evIdeal C hf gw hgw ξ η hon) :
    OverPl (p := p) C f (.inl v) (some (ξ, η)) := by
  refine ⟨hon, fun z b hz hval => ?_⟩
  set a : OC C := ⟨z, mem_OC_of_inR C hz⟩
  have ha : a ∈ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap
      (K := FF C)]
    exact hval
  rw [hv, mem_evIdeal, inR_unique C hf (coOC_spec C hf gw hgw a) hz] at ha
  exact ha

end EvIdeal

/-- **D-S2 (the bridge; v2, review H-1, option (b)).** At a `𝕂`-point over a place `v`, the recipe's
order of every nonzero `z = Σ bₖ yᵏ` is `v`'s order. -/
theorem ordK_bridge (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (v : Place C) (P : PtK 𝕂) (hP : OverPl (p := p) C f v P)
    (z : FF C) (b : Fin C.n → Polynomial ℚ) (hz : InR C z b) (hz0 : z ≠ 0) :
    ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P =
      ((-(WithZero.log (Risch.GC.Place.val C v z)) : ℤ) : WithTop ℤ) := by
  rcases v with v | w <;> rcases P with _ | ⟨ξ, η⟩
  · exact absurd hP (by simp [OverPl])
  · exact ordK_bridge_fin C f hf gw hgw hgcd v ξ η hP z b hz hz0
  · exact ordK_bridge_inf C f hf gw hgw hgcd w z b hz hz0
  · exact absurd hP (by simp [OverPl])

/-- **D-S2 (v2, review H-1).** At an affine point of `C` whose `x` is transcendental over `ℚ`, every
nonzero `Σ bₖ yᵏ` has order `0` (its norm does not vanish there). -/
theorem ordK_transc (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (ξ η : 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (some (ξ, η)))
    (hξ : Transcendental ℚ ξ) (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0) :
    ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k))
      (some (ξ, η)) = 0 := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  set fP := CPolynomial.toPoly f
  -- `Yⁿ − f` is prime over `ℚ[x]`
  have hprime : Prime ((X : (ℚ[X])[X]) ^ C.n - Polynomial.C fP) := by
    have hirr : Irreducible C.toPoly :=
      (Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ) (toPoly_monic C)).2
        (Fact.out : Irreducible C.toPolyK)
    rw [toPoly_of_superF C hf] at hirr
    exact hirr.prime
  have hb0 : b ≠ 0 := fun h => by obtain ⟨k, hk⟩ := hb; exact hk (congrFun h k)
  have hNQ := nrmK_ne_zero_of_prime C.n fP hprime b hb0
  have hNK : nrmK C.n (toKK (p := p) fP) (fun k => toKK (p := p) (b k)) = toKK (p := p) (nrmK C.n fP b) := by
    rw [nrmK, nrmK, mulMatK_eq, mulMatK_eq]
    conv_rhs => rw [toKK, ← coe_mapRingHom, RingHom.map_det, map_mulMatG]
    rfl
  have hinj := (algebraMap ℚ (PadicAlgCl p)).injective
  have hNK0 : nrmK C.n (toKK (p := p) fP) (fun k => toKK (p := p) (b k)) ≠ 0 := by
    rw [hNK]; exact (Polynomial.map_ne_zero_iff hinj).2 hNQ
  have hev : (nrmK C.n (toKK (p := p) fP) (fun k => toKK (p := p) (b k))).eval ξ ≠ 0 := by
    rw [hNK, toKK, eval_map, ← aeval_def]
    intro h0
    exact hξ ⟨_, hNQ, h0⟩
  exact ordK_eq_zero_of_not_root C.n (Nat.cast_ne_zero.2 (by omega)) _ _ hNK0 ξ η hP hev

/-- **D-S2 (v2, review H-1).** A point of `C` over `𝕂` at which some nonzero `Σ bₖ yᵏ` has nonzero
order lies over exactly one place. -/
theorem overPl_unique (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (P : PtK 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P)
    (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0)
    (h0 : ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P ≠ 0) :
    ∃! v : Place C, OverPl (p := p) C f v P := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  rcases P with _ | ⟨ξ, η⟩
  · obtain ⟨w₀⟩ := exists_infPlace' C
    refine ⟨.inr w₀, trivial, fun v hv => ?_⟩
    rcases v with v | w
    · exact absurd hv (by simp [OverPl])
    · rw [infPlace_unique C f hf hgcd gw hgw w w₀]
  · have hon : η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ := hP
    have halg : IsAlgebraic ℚ ξ := by
      by_contra h
      exact h0 (ordK_transc C f hf ξ η hP h b hb)
    set I := evIdeal C hf gw hgw ξ η hon
    have hπint : IsIntegral ℚ ξ := halg.isIntegral
    have hI0 : I ≠ ⊥ := by
      intro hbot
      have hu : algebraMap ℚ[X] (OC C) (minpoly ℚ ξ) ∈ I := by
        rw [mem_evIdeal, coOC_poly, evK_polyB (p := p) (by omega)]
        unfold toKK
        rw [eval_map, ← aeval_def]
        exact minpoly.aeval ℚ ξ
      rw [hbot, Ideal.mem_bot] at hu
      exact minpoly.ne_zero hπint ((algebraMap_OC_injective C) (hu.trans (map_zero _).symm))
    set v₀ : HeightOneSpectrum (OC C) := ⟨I, evIdeal_isPrime C hf gw hgw ξ η hon, hI0⟩
    refine ⟨.inl v₀, overPl_of_eq C hf gw hgw ξ η hon v₀ rfl, fun v hv => ?_⟩
    rcases v with v | w
    · congr 1
      apply HeightOneSpectrum.ext
      exact v.isMaximal.eq_of_le (evIdeal_ne_top C hf gw hgw ξ η hon) (le_evIdeal C hf gw hgw ξ η hon v hv)
    · exact absurd hv (by simp [OverPl])

end Risch.G5

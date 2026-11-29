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
  Risch.G5.K.inR_uniqueK C hf (coOC_spec C hf gw hgw _) (Risch.G5.K.inR_polyBK C q)

/-- `coOC` is the generic `coOCK` (coordinates are unique). -/
theorem coOCK_eq (a : OC C) : Risch.G5.K.coOCK C hf ⟨gw.s, gw.t⟩ hgw a = coOC C hf gw hgw a :=
  Risch.G5.K.inR_uniqueK C hf (Risch.G5.K.coOC_specK C hf ⟨gw.s, gw.t⟩ hgw a) (coOC_spec C hf gw hgw a)

omit [Fact (Irreducible C.toPolyK)] in
/-- `evK` is the generic `evKσ` at `σ = algebraMap ℚ 𝕂`. -/
theorem evKσ_eq {n : ℕ} (b : Fin n → ℚ[X]) (ξ η : 𝕂) :
    Risch.G5.K.evKσ (algebraMap ℚ 𝕂) b ξ η = evK (p := p) b ξ η := by
  simp only [Risch.G5.K.evKσ, evK, toKK, eval_map]

omit [Fact (Irreducible C.toPolyK)] in
theorem evKσ_embσ_eq {n : ℕ} (b : Fin n → ℚ[X]) (ξ η : 𝕂) :
    Risch.G5.K.evKσ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) b ξ η = evK (p := p) b ξ η := by
  rw [Risch.K0.G5C.embσ_alg]; exact evKσ_eq b ξ η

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

/-- `evIdeal` is the generic `evIdealσ` at `σ = algebraMap ℚ 𝕂`. -/
theorem evIdealσ_eq :
    Risch.G5.K.evIdealσ C hf ⟨gw.s, gw.t⟩ hgw (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) ξ η
      (by rw [Risch.K0.G5C.toKKσ_eq]; exact hon) = evIdeal C hf gw hgw ξ η hon := by
  ext a
  refine (Risch.G5.K.mem_evIdealσ C hf ⟨gw.s, gw.t⟩ hgw _ ξ η _ a).trans ?_
  rw [coOCK_eq, evKσ_embσ_eq]
  exact (mem_evIdeal C hf gw hgw ξ η hon a).symm

lemma evIdeal_isPrime : (evIdeal C hf gw hgw ξ η hon).IsPrime :=
 by
  exact evIdealσ_eq C hf gw hgw ξ η hon ▸
    Risch.G5.K.evIdeal_isPrimeσ C hf ⟨gw.s, gw.t⟩ hgw (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) ξ η _

lemma overPl_of_eq (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal = evIdeal C hf gw hgw ξ η hon) :
    OverPl (p := p) C f (.inl v) (some (ξ, η)) :=
 by
  exact (Risch.K0.G5C.overPlσ_iff C f (.inl v) (some (ξ, η))).1
    (Risch.G5.K.overPl_of_eqσ C hf ⟨gw.s, gw.t⟩ hgw _ ξ η _ v (hv.trans (evIdealσ_eq C hf gw hgw ξ η hon).symm))

end EvIdeal

/-- **D-S2 (the bridge; v2, review H-1, option (b)).** At a `𝕂`-point over a place `v`, the recipe's
order of every nonzero `z = Σ bₖ yᵏ` is `v`'s order. -/
theorem ordK_bridge (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (v : Place C) (P : PtK 𝕂) (hP : OverPl (p := p) C f v P)
    (z : FF C) (b : Fin C.n → Polynomial ℚ) (hz : InR C z b) (hz0 : z ≠ 0) :
    ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P =
      ((-(WithZero.log (Risch.GC.Place.val C v z)) : ℤ) : WithTop ℤ) :=
 by
  have := Risch.G5.K.ordK_bridgeσ C (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) f hf ⟨gw.s, gw.t⟩ hgw hgcd v P
    ((Risch.K0.G5C.overPlσ_iff C f v P).2 hP) z b hz hz0
  simpa only [Risch.K0.G5C.toKKσ_eq, Risch.K0.Wrap.placeVal_eq] using this

/-- **D-S2 (v2, review H-1).** At an affine point of `C` whose `x` is transcendental over `ℚ`, every
nonzero `Σ bₖ yᵏ` has order `0` (its norm does not vanish there). -/
theorem ordK_transc (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (ξ η : 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (some (ξ, η)))
    (hξ : Transcendental ℚ ξ) (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0) :
    ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k))
      (some (ξ, η)) = 0 :=
 by
  have hξ' : ∀ q : ℚ[X], q ≠ 0 → (Risch.G5.K.toKKσ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) q).eval ξ ≠ 0 := by
    intro q hq h
    rw [Risch.K0.G5C.toKKσ_eq, toKK, eval_map, ← aeval_def] at h
    exact hξ ⟨q, hq, h⟩
  have := Risch.G5.K.ordK_transcσ C (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) f hf ξ η
    (by rwa [Risch.K0.G5C.toKKσ_eq]) hξ' b hb
  simpa only [Risch.K0.G5C.toKKσ_eq] using this

/-- **D-S2 (v2, review H-1).** A point of `C` over `𝕂` at which some nonzero `Σ bₖ yᵏ` has nonzero
order lies over exactly one place. -/
theorem overPl_unique (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (P : PtK 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P)
    (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0)
    (h0 : ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P ≠ 0) :
    ∃! v : Place C, OverPl (p := p) C f v P :=
 by
  obtain ⟨v, hv, hu⟩ := Risch.G5.K.overPl_uniqueσ C (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) f hf
    ⟨gw.s, gw.t⟩ hgw hgcd P (by rwa [Risch.K0.G5C.toKKσ_eq]) b hb (by simpa only [Risch.K0.G5C.toKKσ_eq] using h0)
  exact ⟨v, (Risch.K0.G5C.overPlσ_iff C f v P).1 hv,
    fun w hw => hu w ((Risch.K0.G5C.overPlσ_iff C f w P).2 hw)⟩

end Risch.G5

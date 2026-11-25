import Risch.G5.K.RedInfVal

/-!
# K0-3 step 4: G5c milestone 2 (C2-br) over `K`: D-S2 (ADR 0038 amendment D's statements)

`main`'s texts with `algebraMap ℚ 𝕂` replaced by `embσ σ₀` (`toKK` → `toKKσ σ₀`, `OverPl` →
`OverPlσ (embσ σ₀)`; class σ (kind 1), for every `σ₀`). `Transcendental ℚ ξ` (`aeval` through the
canonical map) is read through `σ₀`: no nonzero `q ∈ K[x]` has `(q.map (embσ σ₀))(ξ) = 0`; so
`overPl_uniqueσ` takes such a `q` where `main` takes `minpoly ℚ ξ` (no `K`-algebra on `𝕂`, D-3).
* `ordK_bridgeσ`: at a `𝕂`-point over a place `v`, `ordK = ord_v` (`ordK_bridge_finσ`,
  `ordK_bridge_infσ`);
* `ordK_transcσ`: at an affine point with `x` transcendental over `K`, every nonzero element has
  order `0` (the norm over `K` is nonzero, by the irreducibility of `yⁿ − f`, and does not vanish
  at a transcendental point);
* `overPl_uniqueσ`: a point with some nonzero order lies over exactly one place (an algebraic affine
  point: the kernel of evaluation on `Risch.GC.K.OC C` is a height-one prime; `∞`: the one infinite place).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section EvIdeal

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : (Poly K)} (hf : Risch.GC.K.superF C = some f)
  (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

/-- Coordinates of an element of `Risch.GC.K.OC C` (Bézout). -/
noncomputable def coOCK (a : Risch.GC.K.OC C) : Fin C.n → K[X] := Classical.choose (exists_inR_OCK C hf gw hgw a)

lemma coOC_specK (a : Risch.GC.K.OC C) : InRK C (a : FF C) (coOCK C hf gw hgw a) :=
  Classical.choose_spec (exists_inR_OCK C hf gw hgw a)

lemma coOC_polyK (q : K[X]) : coOCK C hf gw hgw (algebraMap K[X] (Risch.GC.K.OC C) q) = polyB C.n q :=
  inR_uniqueK C hf (coOC_specK C hf gw hgw _) (inR_polyBK C q)

variable (σ₀ : K →+* ℚ_[p]) (ξ η : PadicAlgCl p) (hon : η ^ C.n = (toKKσ σ₀ (CPolynomial.toPoly f)).eval ξ)
include hon

/-- The elements of `Risch.GC.K.OC C` vanishing at `(ξ, η)`. -/
noncomputable def evIdealσ : Ideal (Risch.GC.K.OC C) where
  carrier := {a | evKσ (embσ σ₀) (coOCK C hf gw hgw a) ξ η = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [inR_uniqueK C hf (coOC_specK C hf gw hgw (a + b))
      (by rw [Subalgebra.coe_add]; exact inR_addK C (coOC_specK C hf gw hgw a) (coOC_specK C hf gw hgw b)),
      evKσ_add σ₀, ha, hb, add_zero]
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [inR_uniqueK C hf (coOC_specK C hf gw hgw 0) (by rw [ZeroMemClass.coe_zero]; exact inR_zeroK C)]
    simp [evKσ, toKKσ]
  smul_mem' := fun c a ha => by
    simp only [Set.mem_setOf_eq, smul_eq_mul] at *
    rw [evKσ_prod σ₀ (isProdRep_of_inRK C hf (coOC_specK C hf gw hgw c) (coOC_specK C hf gw hgw a)
      (by rw [← Subalgebra.coe_mul]; exact coOC_specK C hf gw hgw (c * a))) ξ η hon, ha, mul_zero]

lemma mem_evIdealσ (a : Risch.GC.K.OC C) :
    a ∈ evIdealσ C hf gw hgw σ₀ ξ η hon ↔ evKσ (embσ σ₀) (coOCK C hf gw hgw a) ξ η = 0 := Iff.rfl

lemma evIdeal_ne_topσ : evIdealσ C hf gw hgw σ₀ ξ η hon ≠ ⊤ := by
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  intro h
  have h1 : (1 : Risch.GC.K.OC C) ∈ evIdealσ C hf gw hgw σ₀ ξ η hon := h ▸ Submodule.mem_top
  rw [mem_evIdealσ, show (1 : Risch.GC.K.OC C) = algebraMap K[X] (Risch.GC.K.OC C) 1 from (map_one _).symm, coOC_polyK,
    evKσ_polyB σ₀ hn] at h1
  unfold toKKσ at h1
  rw [Polynomial.map_one, eval_one] at h1
  exact one_ne_zero h1

lemma evIdeal_isPrimeσ : (evIdealσ C hf gw hgw σ₀ ξ η hon).IsPrime := by
  refine ⟨evIdeal_ne_topσ C hf gw hgw σ₀ ξ η hon, fun {a b} hab => ?_⟩
  rw [mem_evIdealσ, evKσ_prod σ₀ (isProdRep_of_inRK C hf (coOC_specK C hf gw hgw a) (coOC_specK C hf gw hgw b)
    (by rw [← Subalgebra.coe_mul]; exact coOC_specK C hf gw hgw (a * b))) ξ η hon] at hab
  rcases mul_eq_zero.1 hab with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma le_evIdealσ (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hP : OverPlσ (embσ σ₀) C f (.inl v) (some (ξ, η))) :
    v.asIdeal ≤ evIdealσ C hf gw hgw σ₀ ξ η hon := by
  intro a ha
  rw [mem_evIdealσ]
  refine hP.2 (a : FF C) _ (coOC_specK C hf gw hgw a) ?_
  show v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) a) < 1
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ha

lemma overPl_of_eqσ (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hv : v.asIdeal = evIdealσ C hf gw hgw σ₀ ξ η hon) :
    OverPlσ (embσ σ₀) C f (.inl v) (some (ξ, η)) := by
  refine ⟨by rw [hon, toKKσ, eval_map], fun z b hz hval => ?_⟩
  set a : Risch.GC.K.OC C := ⟨z, mem_OC_of_inRK C hz⟩
  have ha : a ∈ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap
      (K := FF C)]
    exact hval
  rw [hv, mem_evIdealσ, inR_uniqueK C hf (coOC_specK C hf gw hgw a) hz] at ha
  exact ha

end EvIdeal

/-- **D-S2 (the bridge; v2, review H-1, option (b)).** At a `𝕂`-point over a place `v`, the recipe's
order of every nonzero `z = Σ bₖ yᵏ` is `v`'s order. -/
theorem ordK_bridgeσ (C : Curve K) [Fact (Irreducible C.toPolyK)] (σ₀ : K →+* ℚ_[p]) (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (v : Risch.GC.K.Place C) (P : PtK 𝕂) (hP : OverPlσ (embσ σ₀) C f v P)
    (z : FF C) (b : Fin C.n → Polynomial K) (hz : InRK C z b) (hz0 : z ≠ 0) :
    ordK C.n (toKKσ σ₀ (CompPoly.CPolynomial.toPoly f)) (fun k => toKKσ σ₀ (b k)) P =
      ((-(WithZero.log (Risch.GC.K.Place.val C v z)) : ℤ) : WithTop ℤ) := by
  rcases v with v | w <;> rcases P with _ | ⟨ξ, η⟩
  · exact absurd hP (by simp [OverPlσ])
  · exact ordK_bridge_finσ C σ₀ f hf gw hgw hgcd v ξ η hP z b hz hz0
  · exact ordK_bridge_infσ C σ₀ f hf gw hgw hgcd w z b hz hz0
  · exact absurd hP (by simp [OverPlσ])

/-- **D-S2 (v2, review H-1).** At an affine point of `C` whose `x` is transcendental over `K`, every
nonzero `Σ bₖ yᵏ` has order `0` (its norm does not vanish there). -/
theorem ordK_transcσ (C : Curve K) [Fact (Irreducible C.toPolyK)] (σ₀ : K →+* ℚ_[p]) (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
    (ξ η : 𝕂) (hP : onCurveK C.n (toKKσ σ₀ (CompPoly.CPolynomial.toPoly f)) (some (ξ, η)))
    (hξ : ∀ q : K[X], q ≠ 0 → (toKKσ σ₀ q).eval ξ ≠ 0) (b : Fin C.n → Polynomial K) (hb : ∃ k, b k ≠ 0) :
    ordK C.n (toKKσ σ₀ (CompPoly.CPolynomial.toPoly f)) (fun k => toKKσ σ₀ (b k))
      (some (ξ, η)) = 0 := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  set fP := CPolynomial.toPoly f
  -- `Yⁿ − f` is prime over `K[x]`
  have hprime : Prime ((X : (K[X])[X]) ^ C.n - Polynomial.C fP) := by
    have hirr : Irreducible C.toPoly :=
      (Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K) (Risch.GC.K.toPoly_monic C)).2
        (Fact.out : Irreducible C.toPolyK)
    rw [toPoly_of_superFK C hf] at hirr
    exact hirr.prime
  have hb0 : b ≠ 0 := fun h => by obtain ⟨k, hk⟩ := hb; exact hk (congrFun h k)
  have hNQ := nrmK_ne_zero_of_prime C.n fP hprime b hb0
  have hNK : nrmK C.n (toKKσ σ₀ fP) (fun k => toKKσ σ₀ (b k)) = toKKσ σ₀ (nrmK C.n fP b) := by
    rw [nrmK, nrmK, mulMatK_eq, mulMatK_eq]
    conv_rhs => rw [toKKσ, ← coe_mapRingHom, RingHom.map_det, map_mulMatG]
    rfl
  have hinj := (embσ σ₀).injective
  have hNK0 : nrmK C.n (toKKσ σ₀ fP) (fun k => toKKσ σ₀ (b k)) ≠ 0 := by
    rw [hNK]; exact (Polynomial.map_ne_zero_iff hinj).2 hNQ
  have hev : (nrmK C.n (toKKσ σ₀ fP) (fun k => toKKσ σ₀ (b k))).eval ξ ≠ 0 := by
    rw [hNK]
    exact hξ _ hNQ
  exact ordK_eq_zero_of_not_root C.n (Nat.cast_ne_zero.2 (by omega)) _ _ hNK0 ξ η hP hev

/-- **D-S2 (v2, review H-1).** A point of `C` over `𝕂` at which some nonzero `Σ bₖ yᵏ` has nonzero
order lies over exactly one place. -/
theorem overPl_uniqueσ (C : Curve K) [Fact (Irreducible C.toPolyK)] (σ₀ : K →+* ℚ_[p]) (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (P : PtK 𝕂) (hP : onCurveK C.n (toKKσ σ₀ (CompPoly.CPolynomial.toPoly f)) P)
    (b : Fin C.n → Polynomial K) (hb : ∃ k, b k ≠ 0)
    (h0 : ordK C.n (toKKσ σ₀ (CompPoly.CPolynomial.toPoly f)) (fun k => toKKσ σ₀ (b k)) P ≠ 0) :
    ∃! v : Risch.GC.K.Place C, OverPlσ (embσ σ₀) C f v P := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  rcases P with _ | ⟨ξ, η⟩
  · obtain ⟨w₀⟩ := exists_infPlace'K C
    refine ⟨.inr w₀, trivial, fun v hv => ?_⟩
    rcases v with v | w
    · exact absurd hv (by simp [OverPlσ])
    · rw [infPlace_uniqueK C f hf hgcd gw hgw w w₀]
  · have hon : η ^ C.n = (toKKσ σ₀ (CPolynomial.toPoly f)).eval ξ := hP
    obtain ⟨q, hq0, hqξ⟩ : ∃ q : K[X], q ≠ 0 ∧ (toKKσ σ₀ q).eval ξ = 0 := by
      by_contra h
      push_neg at h
      exact h0 (ordK_transcσ C σ₀ f hf ξ η hP h b hb)
    set I := evIdealσ C hf gw hgw σ₀ ξ η hon
    have hI0 : I ≠ ⊥ := by
      intro hbot
      have hu : algebraMap K[X] (Risch.GC.K.OC C) q ∈ I := by
        rw [mem_evIdealσ, coOC_polyK, evKσ_polyB σ₀ (by omega)]
        exact hqξ
      rw [hbot, Ideal.mem_bot] at hu
      exact hq0 ((Risch.GC.K.algebraMap_OC_injective C) (hu.trans (map_zero _).symm))
    set v₀ : HeightOneSpectrum (Risch.GC.K.OC C) := ⟨I, evIdeal_isPrimeσ C hf gw hgw σ₀ ξ η hon, hI0⟩
    refine ⟨.inl v₀, overPl_of_eqσ C hf gw hgw σ₀ ξ η hon v₀ rfl, fun v hv => ?_⟩
    rcases v with v | w
    · congr 1
      apply HeightOneSpectrum.ext
      exact v.isMaximal.eq_of_le (evIdeal_ne_topσ C hf gw hgw σ₀ ξ η hon) (le_evIdealσ C hf gw hgw σ₀ ξ η hon v hv)
    · exact absurd hv (by simp [OverPlσ])

end Risch.G5.K

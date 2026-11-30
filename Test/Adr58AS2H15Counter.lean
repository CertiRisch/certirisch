import Risch.G5.K.PlaceWitDisc
import Risch.AlgC.M1.P1

/-!
# ADR 0057 amendment H15 (2026-11-29): the unamended K0-H15 is false

ADR 0057 Appendix D's K0-H15 `exists_resMap_piK` was first signed without `main`'s hypothesis
`hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1` (`p ∤ n`). ADR 0058 part A's S2 found it false (trigger T7); the lead signed
off the amendment adding `hpn` (2026-11-29). This file is the permanent guard: the unamended text
(`UnamendedH15`, the signed text with `hpn` removed) is refuted.

The counterexample: `K = ℚ`, `p = 3`, `σ₀ = algebraMap ℚ ℚ_[3]`, the curve `y³ = x + 1`
(`n = 3`, `f = x + 1`, `gw = (0, 1)`), `(x_A, y_A) = (0, 1)`, `π = X`. With `ζ` a root of `X² + X + 1` in
`𝕂 = ℚ̄_3`, `v` is the kernel of evaluation at `(0, ζ)`: it lies over `(x)`; every point over it has
`x = 0` and `1 + y + y² = 0`, so `y ≡ 1` (`(y − 1)² = −3y`, `‖3‖ < 1`) and it reduces to `(0, 1)`. But
`y² + y + 1 ∈ v`, so a surjection `Risch.GC.K.OC → ℚ[z]/(z) ≅ ℚ` with kernel `v` would give a rational root of
`t² + t + 1`.
-/

open Polynomial Risch Risch.GC Risch.GC.K Risch.G5.K CompPoly IsDedekindDomain Valued

namespace Adr58AS2H15Counter

/-- ADR 0057's K0-H15 as first signed (without `hpn`), quantified over its parameters. -/
def UnamendedH15 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (_hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (_hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (_hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (xA yA : K) (_hx : ‖σ₀ xA‖ ≤ 1) (_hy : ‖σ₀ yA‖ = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C))
    (_hV : ∀ P, OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ yA))))
    (π : Poly K) (_hπm : (CPolynomial.toPoly π).Monic) (_hπ : Irreducible (CPolynomial.toPoly π))
    (_hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})),
    ∃ φ : Risch.GC.K.OC C →+* Risch.GC.K.Kμ π, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
      φ (algebraMap (Polynomial K) (Risch.GC.K.OC C) Polynomial.X) = AdjoinRoot.root (CPolynomial.toPoly π) ∧
      ∀ a : K, φ (algebraMap (Polynomial K) (Risch.GC.K.OC C) (Polynomial.C a)) = algebraMap K (Risch.GC.K.Kμ π) a

/-- `y³ = x + 1`. -/
def C3 : Curve ℚ := ⟨3, [-(CPolynomial.X + 1), 0, 0]⟩

/-- `f = x + 1`. -/
def f3 : Poly ℚ := CPolynomial.X + 1

/-- Eisenstein at `x + 1` (`low₀ = (x + 1)·(−1)`). -/
def w3 : Risch.GCInt.EisW := ⟨CPolynomial.X + 1, -1, [], 0, 1, 0, -1⟩

lemma checkEis_C3 : Risch.GCInt.checkEis C3 w3 = true := by native_decide

instance : Fact (Irreducible C3.toPolyK) := ⟨Risch.AlgC.M1.irreducible_of_checkEis' C3 w3 checkEis_C3⟩

lemma superF_C3 : Risch.GC.K.superF C3 = some f3 := by native_decide

def gw3 : GoodWK ℚ := ⟨0, 1⟩

lemma hgw3 : gw3.s * f3 + gw3.t * CPolynomial.derivative f3 = 1 := by native_decide

lemma toPoly_f3 : CPolynomial.toPoly f3 = Polynomial.X + 1 := by
  rw [f3, CPolynomial.toPoly_add, CPolynomial.X_toPoly, CPolynomial.toPoly_one]

local notation "𝕂" => PadicAlgCl 3

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `σ₀ = ℚ → ℚ_3` and `σ = ℚ → ℚ_3 → 𝕂`. -/
noncomputable abbrev σ₀ : ℚ →+* ℚ_[3] := algebraMap ℚ ℚ_[3]

noncomputable abbrev σ : ℚ →+* 𝕂 := (algebraMap ℚ_[3] 𝕂).comp σ₀

lemma norm_three : ‖(3 : 𝕂)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[3] 𝕂 3)‖ = ‖(3 : ℚ_[3])‖ := norm_algebraMap' 𝕂 (3 : ℚ_[3])
  rw [map_ofNat] at h
  rw [h]
  have := Padic.norm_p (p := 3)
  push_cast at this
  rw [this]; norm_num

/-- A root of `1 + y + y²` is `≡ 1`: `(y − 1)² = −3y` and `‖y‖ = 1`. -/
lemma norm_sub_one_lt {η : 𝕂} (h : 1 + η + η ^ 2 = 0) : ‖η‖ = 1 ∧ ‖η - 1‖ < 1 := by
  have h3 : η ^ 3 = 1 := by linear_combination (η - 1) * h
  have hη : ‖η‖ = 1 := by
    have : ‖η‖ ^ 3 = 1 := by rw [← norm_pow, h3, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  refine ⟨hη, ?_⟩
  have hsq : (η - 1) ^ 2 = -(3 * η) := by linear_combination h
  have : ‖η - 1‖ ^ 2 < 1 := by
    rw [← norm_pow, hsq, norm_neg, norm_mul, hη, mul_one]; exact norm_three
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

/-- `1 + y + y²`'s coordinates: `1` in every degree. -/
noncomputable def b1 : Fin C3.n → ℚ[X] := fun _ => 1

lemma inR_b1 : InRK C3 (∑ k : Fin C3.n, yF C3 ^ (k : ℕ)) b1 := by
  unfold InRK b1; simp

lemma sum3 {R : Type*} [CommSemiring R] (η : R) : ∑ k : Fin C3.n, η ^ (k : ℕ) = 1 + η + η ^ 2 := by
  show ∑ k : Fin 3, η ^ (k : ℕ) = _
  simp [Fin.sum_univ_three]

-- `map_add` on maps out of `OC C3` (instance search at a general `K`, as in the K chain)
set_option synthInstance.maxHeartbeats 200000 in
theorem unamended_false : ¬ UnamendedH15 := by
  intro H
  classical
  have hf := superF_C3
  have hn : C3.n = 3 := rfl
  -- `ζ`, a root of `X² + X + 1` in `𝕂`
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root ((X ^ 2 + X + 1 : 𝕂[X])) (by
    have : (X ^ 2 + X + 1 : 𝕂[X]).degree = 2 := by compute_degree!
    rw [this]; decide)
  have hζ' : 1 + ζ + ζ ^ 2 = 0 := by
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hζ; linear_combination hζ
  obtain ⟨hζ1, -⟩ := norm_sub_one_lt hζ'
  have hon : ζ ^ C3.n = (toKKσ σ (CPolynomial.toPoly f3)).eval 0 := by
    rw [hn, toKKσ, toPoly_f3]; simp
    linear_combination (ζ - 1) * hζ'
  set I := evIdealσ C3 hf gw3 hgw3 σ 0 ζ hon
  have hxI : algebraMap ℚ[X] (Risch.GC.K.OC C3) X ∈ I := by
    rw [mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by rw [hn]; norm_num)]
    simp [toKKσ]
  have hI0 : I ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.mem_bot] at hxI
    exact X_ne_zero ((Risch.GC.K.algebraMap_OC_injective C3) (hxI.trans (map_zero _).symm))
  set v : HeightOneSpectrum (Risch.GC.K.OC C3) := ⟨I, evIdeal_isPrimeσ C3 hf gw3 hgw3 σ 0 ζ hon, hI0⟩
  -- `1 + y + y² ∈ v`
  set yy : Risch.GC.K.OC C3 := ⟨_, mem_OC_of_inRK C3 inR_b1⟩
  have hco : coOCK C3 hf gw3 hgw3 yy = b1 := inR_uniqueK C3 hf (coOC_specK C3 hf gw3 hgw3 yy) inR_b1
  have hyy : yy ∈ v.asIdeal := by
    show yy ∈ I
    rw [mem_evIdealσ, hco]
    simp only [evKσ, b1, eval₂_one, one_mul]
    rw [sum3]; exact hζ'
  -- `v` lies over `(x)`
  have hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly (CPolynomial.X : Poly ℚ)}) := by
    rw [CPolynomial.X_toPoly]
    constructor
    have hmax : (Ideal.span {(X : ℚ[X])}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
    refine hmax.eq_of_le (Ideal.comap_ne_top _ v.isMaximal.ne_top) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hxI
  -- every point over `v` reduces to `(0, 1)`
  have hV : ∀ P, OverPlσ ((algebraMap ℚ_[3] 𝕂).comp σ₀) C3 f3 (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[3] 𝕂 (σ₀ 0)),
        Risch.JacK.rd (algebraMap ℚ_[3] 𝕂 (σ₀ 1))) := by
    intro P hP
    rcases P with _ | ⟨ξ, η⟩
    · exact absurd hP (by simp [OverPlσ])
    have hval : ∀ a : Risch.GC.K.OC C3, a ∈ v.asIdeal → Risch.GC.K.Place.val C3 (.inl v) (a : FF C3) < 1 := fun a ha => by
      show v.valuation (FF C3) (algebraMap (Risch.GC.K.OC C3) (FF C3) a) < 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact ha
    have hx0 := hP.2 _ _ (inR_polyBK C3 X) (by
      have := hval _ hxI; simpa using this)
    rw [evKσ_polyB _ (by rw [hn]; norm_num)] at hx0
    simp [toKKσ] at hx0
    have hy0 := hP.2 _ _ inR_b1 (hval yy hyy)
    simp only [evKσ, b1, eval₂_one, one_mul] at hy0
    rw [sum3] at hy0
    obtain ⟨hη1, hηc⟩ := norm_sub_one_lt hy0
    rw [G5.redPt, if_pos (by rw [hx0, norm_zero]; exact zero_le_one), hx0]
    simp only [map_zero, map_one]
    rw [(Risch.JacK.rd_eq_iff hη1.le (by rw [norm_one])).2 hηc]
  have hfi : ∀ i, ‖σ₀ (f3.coeff i)‖ ≤ 1 := fun i => by
    rw [CPolynomial.coeff_toPoly, toPoly_f3, coeff_add, coeff_X, coeff_one]
    rcases i with _ | _ | i <;> simp
  obtain ⟨φ, -, hker, -, -⟩ := H ℚ σ₀ C3 hf gw3 hgw3 hfi 0 1 (by simp) (by simp) v hV
    CPolynomial.X (by rw [CPolynomial.X_toPoly]; exact monic_X)
    (by rw [CPolynomial.X_toPoly]; exact irreducible_X) hv
  -- `φ(y)` would be a rational root of `t² + t + 1`
  have h0 : φ yy = 0 := by rw [← RingHom.mem_ker, hker]; exact hyy
  have hyyeq : yy = 1 + Risch.GC.K.yOC C3 + Risch.GC.K.yOC C3 ^ 2 := by
    apply Subtype.ext
    show ∑ k : Fin C3.n, yF C3 ^ (k : ℕ) = _
    rw [sum3]; rfl
  let e : Risch.GC.K.Kμ (CPolynomial.X : Poly ℚ) →+* ℚ := AdjoinRoot.lift (RingHom.id ℚ) 0 (by
    rw [CPolynomial.X_toPoly]; simp)
  have he := congrArg e h0
  simp only [hyyeq, map_add, map_one, map_pow, map_zero] at he
  set t := e (φ (Risch.GC.K.yOC C3))
  nlinarith [sq_nonneg (2 * t + 1)]

end Adr58AS2H15Counter

#print axioms Adr58AS2H15Counter.unamended_false

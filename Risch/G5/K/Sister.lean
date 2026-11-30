import Risch.G5.K.Unram

/-!
# K0-3: ADR 0038 P4, part 7 (step 3) over `K`: the place through a point of `A`'s fibre

For the fibre `fw` over `x − x_A` (checked) and a point `(σ₀ x_A, η)` of the curve over `ℚ_p`
(coefficients through `σ₀ : K →+* ℚ_p`) with `η ≠ 0`, the kernel of evaluation at the point is a prime
above `x − x_A`, hence one of `fw`'s places `w`; the residue map of `w` factors the evaluation, so `w`
has a root `z₀ ∈ ℚ_p` of `μ` (through `σ₀`) with `α(z₀) = σ₀ x_A`, `ys₀(z₀) = η`; and `e_w = 1`
(`e_eq_oneK`). These are P3b's hypotheses at the point (`exists_place_of_point_ofσ`; class σ
(kind 1): `main`'s text with `algebraMap ℚ ℚ_p` replaced by `σ₀`, for every `σ₀`). `main`'s
`exists_place_of_point` (the `checkMax` form) is not reached by scope (a) and is not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial IsDedekindDomain CompPoly

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

variable {p : ℕ} [Fact p.Prime]

/-- **The place through a point of the fibre over `x − x_A`.** -/
theorem exists_place_of_point_ofσ (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : OrderBasis K) (mc : MaxCert K)
    (hB : Risch.GC.K.BasisFacts C B mc) (fw : FibreWK K W) (hfw : checkFibreK S C B fw = true)
    (xA : K) (hπ : CPolynomial.toPoly fw.π = X - Polynomial.C xA) (σ₀ : K →+* ℚ_[p]) (η : ℚ_[p])
    (hη0 : η ≠ 0) (hη : η ^ C.n = (CPolynomial.toPoly f).eval₂ σ₀ (σ₀ xA)) :
    ∃ (i : Fin fw.places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (z₀ : ℚ_[p]),
      Risch.GC.K.PlaceIs C (fw.places.get i) v.asIdeal ∧ (fw.places.get i).e = 1 ∧
      (qpPolyσ σ₀ (fw.places.get i).μ).eval z₀ = 0 ∧
      (qpPolyσ σ₀ (fw.places.get i).α).eval z₀ = σ₀ xA ∧
      (qpPolyσ σ₀ (lget (fw.places.get i).ys 0)).eval z₀ = η ∧
      RingHom.ker (evPtσ C f hf gw hgw σ₀ (σ₀ xA) η hη) = v.asIdeal := by
  classical
  have hmax := hB
  set evp := evPtσ C f hf gw hgw σ₀ (σ₀ xA) η hη
  set Q := RingHom.ker evp
  have hQp : Q.IsPrime := RingHom.ker_isPrime evp
  -- `Q` lies over `(x − x_A)`
  have hxA : algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ Q := by
    rw [RingHom.mem_ker, evPtσ_algebraMap]
    simp
  have hlo : Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    rw [Ideal.liesOver_iff, hπ]
    have hmx := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C xA)
    refine hmx.eq_of_le (Ideal.IsPrime.under K[X] Q).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact hxA
  obtain ⟨P, -, hP, hfacts, hcomp⟩ := Risch.GC.K.fibre_complete_of_basis B mc hB fw hfw
  obtain ⟨i, hQi⟩ := hcomp Q hQp hlo
  obtain ⟨ε, hε, hv⟩ := hP i
  have pc : Risch.GC.K.PlaceCheck S C B fw.π (fw.places.get i) :=
    Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.get_mem _ i))
  have : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hys : 0 < (fw.places.get i).ys.length := by have := pc.unif.1; omega
  -- the residue map factors the evaluation
  have hPW : P i = Risch.GC.K.placeW hε := Risch.GC.K.eq_placeW hmax pc hε hv
  have hker : RingHom.ker (Risch.GC.K.resW hε) ≤ RingHom.ker evp := by
    rw [Risch.GC.K.ker_resW, ← hPW, ← hQi]
  set σ := (RingHom.liftOfSurjective (Risch.GC.K.resW hε)
    (Risch.GC.K.resW_surjective hε hmax pc)) ⟨evp, hker⟩
  have hσres : ∀ z, σ (Risch.GC.K.resW hε z) = evp z := fun z =>
    RingHom.liftOfSurjective_comp_apply _ _ ⟨evp, hker⟩ z
  have he1 : 1 ≤ (fw.places.get i).e := pc.e_pos
  -- `σ` restricts to `σ₀` on `K` (it factors the evaluation, whose coefficient map is `σ₀`)
  have hσK : σ.comp (algebraMap K (Risch.GC.K.Kμ (fw.places.get i).μ)) = σ₀ := by
    ext a
    have := hσres (algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C a))
    rw [resW_algebraMapK hε he1, evPtσ_algebraMap, eval₂_C, Risch.GC.K.ev2, eval₂_C] at this
    exact this
  have hσα : σ (Risch.GC.K.ev (fw.places.get i).μ (fw.places.get i).α) = σ₀ xA := by
    have := hσres (algebraMap K[X] (Risch.GC.K.OC C) X)
    rw [resW_algebraMapK hε he1, evPtσ_algebraMap, eval₂_X] at this
    rwa [Risch.GC.K.ev2, eval₂_X] at this
  have hσy : σ (Risch.GC.K.ev (fw.places.get i).μ (lget (fw.places.get i).ys 0)) = η := by
    have := hσres (Risch.GC.K.yOC C)
    rwa [resW_yOCK hε hys, evPtσ_yOC] at this
  -- `σ` is evaluation at `z₀ = σ(θ)`
  set z₀ := σ (AdjoinRoot.root _)
  have hσev : ∀ a : Poly K, σ (Risch.GC.K.ev (fw.places.get i).μ a) = (qpPolyσ σ₀ a).eval z₀ := by
    intro a
    rw [Risch.GC.K.ev_apply, ← AdjoinRoot.aeval_eq, aeval_def, Polynomial.hom_eval₂, qpPolyσ,
      eval_map, hσK]
  refine ⟨i, ⟨P i, hfacts i |>.1.isPrime, ?_⟩, z₀, ⟨ε, hε, hv⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := hxA
    rw [hQi, h, Ideal.mem_bot] at h1
    have : (X - Polynomial.C xA : K[X]) = 0 :=
      (FaithfulSMul.algebraMap_injective K[X] (Risch.GC.K.OC C)) (by rw [h1, map_zero])
    exact X_sub_C_ne_zero xA this
  · exact e_eq_oneK hε f hf gw hgw hmax pc hys σ (by rw [hσy]; exact hη0)
  · rw [← hσev, Risch.GC.K.ev_apply, AdjoinRoot.mk_self, map_zero]
  · rw [← hσev]; exact hσα
  · rw [← hσev]; exact hσy
  · exact hQi

end Risch.G5.K

import Risch.GK.BC.BCMap
import Risch.Algebraic.Generic.AlgC.M2.ValPow
/-!
# ADR 0058 part A, S3: places of the base change lie over places of `C` (for M2-S7a)

`exists_under`: for `K` algebraic over ℚ and `ψ : FF C → FF D` extending `ratBC`, every height-one
prime `v` of `Risch.GC.K.OC D` contracts to a height-one prime `P` of `Risch.GC.K.OC C` (nonzero since `Risch.GC.K.OC D` is integral over
`K₀[X]`: `K[X]` is, by `hK`), and `v`'s valuation along `ψ` is `P`'s to a power `e ≥ 1`
(`Risch.AlgC.M2.valuation_eq_pow_of_le_one`).
-/

/-!
# ADR 0058 part A, S3: places of the base change lie over places of the curve (M2-S7a helper)
-/

namespace Risch.GK.BC

open Polynomial IsDedekindDomain

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K)

/-- The two ring homs `K₀[X] → FF D` (through `FF C` by `ψ`, or through `K[X]`) agree. -/
lemma un_comp_eq (C : Risch.GC.Curve K₀) [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.Curve K) [Fact (Irreducible D.toPolyK)]
    (ψ : Risch.GC.FF C →+* Risch.GC.FF D)
    (hψ : ∀ r : RatFunc K₀, ψ (algebraMap (RatFunc K₀) (Risch.GC.FF C) r) =
      algebraMap (RatFunc K) (Risch.GC.FF D) (ratBC φ r)) :
    (algebraMap K[X] (Risch.GC.FF D)).comp (mapRingHom φ) =
      ψ.comp (algebraMap K₀[X] (Risch.GC.FF C)) := by
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, coe_mapRingHom]
  rw [IsScalarTower.algebraMap_apply K₀[X] (RatFunc K₀) (Risch.GC.FF C), hψ, ratBC_algebraMap,
    ← IsScalarTower.algebraMap_apply]

omit [DecidableEq K] in
/-- `ψ` maps `Risch.GC.K.OC C` into `Risch.GC.K.OC D`. -/
lemma un_mem (C : Risch.GC.Curve K₀) [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.Curve K) [Fact (Irreducible D.toPolyK)]
    (ψ : Risch.GC.FF C →+* Risch.GC.FF D)
    (hcomp : (algebraMap K[X] (Risch.GC.FF D)).comp (mapRingHom φ) =
      ψ.comp (algebraMap K₀[X] (Risch.GC.FF C))) (a : Risch.GC.K.OC C) :
    (ψ.comp (algebraMap (Risch.GC.K.OC C) (Risch.GC.FF C))) a ∈ Risch.GC.K.OC D :=
  (mem_integralClosure_iff _ _).2
    (IsIntegral.map_of_comp_eq (mapRingHom φ) ψ hcomp ((mem_integralClosure_iff _ _).1 a.2))

/-- `ψ` restricted to the integral closures. -/
noncomputable def un_psiO (C : Risch.GC.Curve K₀) [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.Curve K) [Fact (Irreducible D.toPolyK)]
    (ψ : Risch.GC.FF C →+* Risch.GC.FF D)
    (hcomp : (algebraMap K[X] (Risch.GC.FF D)).comp (mapRingHom φ) =
      ψ.comp (algebraMap K₀[X] (Risch.GC.FF C))) :
    Risch.GC.K.OC C →+* Risch.GC.K.OC D :=
  (ψ.comp (algebraMap (Risch.GC.K.OC C) (Risch.GC.FF C))).codRestrict _ (un_mem φ C D ψ hcomp)

omit [DecidableEq K] in
/-- Every nonzero ideal of `Risch.GC.K.OC D` meets `K₀[X]` (through `K[X]`) nontrivially: `K` is algebraic. -/
lemma un_exists_c (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) (D : Risch.GC.Curve K)
    [Fact (Irreducible D.toPolyK)] (I : Ideal (Risch.GC.K.OC D)) (hI : I ≠ ⊥) :
    ∃ c : K₀[X], c ≠ 0 ∧ algebraMap K[X] (Risch.GC.K.OC D) (c.map φ) ∈ I := by
  let _ : Algebra K₀[X] K[X] := (mapRingHom φ).toAlgebra
  let _ : Algebra K₀[X] (Risch.GC.K.OC D) :=
    ((algebraMap K[X] (Risch.GC.K.OC D)).comp (mapRingHom φ)).toAlgebra
  have : IsScalarTower K₀[X] K[X] (Risch.GC.K.OC D) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hC : ∀ k : K, IsIntegral K₀[X] (Polynomial.C k) := by
    intro k
    letI := φ.toAlgebra
    have hk : IsIntegral K₀ k := (hK.isAlgebraic k).isIntegral
    exact IsIntegral.map_of_comp_eq (Polynomial.C : K₀ →+* K₀[X]) (Polynomial.C : K →+* K[X])
      (RingHom.ext fun a => by simp [RingHom.algebraMap_toAlgebra]) hk
  have hX : IsIntegral K₀[X] (X : K[X]) := by
    have h := isIntegral_algebraMap (R := K₀[X]) (A := K[X]) (x := X)
    rwa [RingHom.algebraMap_toAlgebra, coe_mapRingHom, Polynomial.map_X] at h
  have : Algebra.IsIntegral K₀[X] K[X] := ⟨fun p => by
    induction p using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact hp.add hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact h.mul hX⟩
  obtain ⟨r, hr, hr0⟩ := I.ne_bot_iff.mp hI
  have hint : IsIntegral K₀[X] r := isIntegral_trans r (Algebra.IsIntegral.isIntegral (R := K[X]) r)
  obtain ⟨c, hc, hc0⟩ := (Ideal.under K₀[X] I).ne_bot_iff.mp
    (Ideal.under_ne_bot_of_integral_mem hr0 hr hint)
  exact ⟨c, hc0, hc⟩

/-- Under a ring hom `ψ : FF C → FF D` extending `ratBC` (ℚ(x) → K(x)), with `K` algebraic over ℚ,
every height-one prime `v` of `Risch.GC.K.OC D` contracts to a height-one prime `P` of `Risch.GC.K.OC C`, and `v`'s valuation
along `ψ` is `P`'s to a power `e ≥ 1`. -/
theorem exists_under (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) (C : Risch.GC.Curve K₀)
    [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.Curve K) [Fact (Irreducible D.toPolyK)]
    (ψ : Risch.GC.FF C →+* Risch.GC.FF D)
    (hψ : ∀ r : RatFunc K₀, ψ (algebraMap (RatFunc K₀) (Risch.GC.FF C) r) =
      algebraMap (RatFunc K) (Risch.GC.FF D) (ratBC φ r))
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) :
    ∃ (P : HeightOneSpectrum (Risch.GC.K.OC C)) (e : ℕ), 1 ≤ e ∧
      (∀ a : Risch.GC.K.OC C, a ∈ P.asIdeal ↔
        v.valuation (Risch.GC.FF D) (ψ (algebraMap (Risch.GC.K.OC C) (Risch.GC.FF C) a)) < 1) ∧
      ∀ z : Risch.GC.FF C, v.valuation (Risch.GC.FF D) (ψ z) = P.valuation (Risch.GC.FF C) z ^ e := by
  have hcomp := un_comp_eq φ C D ψ hψ
  let ψO := un_psiO φ C D ψ hcomp
  let P₀ : Ideal (Risch.GC.K.OC C) := v.asIdeal.comap ψO
  have hP₀ : P₀ ≠ ⊥ := by
    obtain ⟨c, hc0, hc⟩ := un_exists_c φ hK D v.asIdeal v.ne_bot
    rw [Ne, Submodule.eq_bot_iff]
    intro h
    have hmem : algebraMap K₀[X] (Risch.GC.K.OC C) c ∈ P₀ := by
      rw [Ideal.mem_comap]
      convert hc using 1
      apply Subtype.ext
      have := congrArg (fun f => f c) hcomp
      simp only [RingHom.comp_apply, coe_mapRingHom] at this
      exact this.symm
    have h0 := congrArg (fun x : Risch.GC.K.OC C => (x : Risch.GC.FF C)) (h _ hmem)
    simp only [ZeroMemClass.coe_zero] at h0
    change algebraMap K₀[X] (Risch.GC.FF C) c = 0 at h0
    rw [IsScalarTower.algebraMap_apply K₀[X] (RatFunc K₀) (Risch.GC.FF C),
      map_eq_zero_iff _ (algebraMap (RatFunc K₀) (Risch.GC.FF C)).injective,
      map_eq_zero_iff _ (IsFractionRing.injective K₀[X] (RatFunc K₀))] at h0
    exact hc0 h0
  let P : HeightOneSpectrum (Risch.GC.K.OC C) := ⟨P₀, Ideal.IsPrime.comap ψO, hP₀⟩
  let w := (v.valuation (Risch.GC.FF D)).comap ψ
  have hψO : ∀ a : Risch.GC.K.OC C, ψ (algebraMap (Risch.GC.K.OC C) (Risch.GC.FF C) a) =
      algebraMap (Risch.GC.K.OC D) (Risch.GC.FF D) (ψO a) := fun _ => rfl
  have hwa : ∀ a : Risch.GC.K.OC C, w (algebraMap (Risch.GC.K.OC C) (Risch.GC.FF C) a) =
      v.valuation (Risch.GC.FF D) (algebraMap (Risch.GC.K.OC D) (Risch.GC.FF D) (ψO a)) := by
    intro a
    rw [← hψO]
    rfl
  have hle : ∀ a : Risch.GC.K.OC C, w (algebraMap (Risch.GC.K.OC C) (Risch.GC.FF C) a) ≤ 1 := by
    intro a
    rw [hwa]
    exact v.valuation_le_one (ψO a)
  have hlt : ∀ a : Risch.GC.K.OC C,
      w (algebraMap (Risch.GC.K.OC C) (Risch.GC.FF C) a) < 1 ↔ a ∈ P.asIdeal := by
    intro a
    rw [hwa]
    exact v.valuation_lt_one_iff_mem (ψO a)
  obtain ⟨e, he, hw⟩ := Risch.AlgC.M2.valuation_eq_pow_of_le_one P w hle hlt
  exact ⟨P, e, he, fun a => (hlt a).symm, fun z => hw z⟩

end Risch.GK.BC

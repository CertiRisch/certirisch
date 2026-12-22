import Risch.AlgC.M2.BCMap
import Risch.AlgC.M2.ValPow
import Risch.GK.BC.Under

/-!
# ADR 0058 part A, S3: places of the base change lie over places of `C` (for M2-S7a)

`exists_under`: for `K` algebraic over ℚ and `ψ : FF C → FF D` extending `ratBC`, every height-one
prime `v` of `OC D` contracts to a height-one prime `P` of `OC C` (nonzero since `OC D` is integral over
`ℚ[X]`: `K[X]` is, by `hK`), and `v`'s valuation along `ψ` is `P`'s to a power `e ≥ 1`
(`valuation_eq_pow_of_le_one`).
-/

/-!
# ADR 0058 part A, S3: places of the base change lie over places of the curve (M2-S7a helper)
-/

namespace Risch.AlgC.M2

open Polynomial IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The two ring homs `ℚ[X] → FF D` (through `FF C` by `ψ`, or through `K[X]`) agree. -/
lemma un_comp_eq (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.Curve K) [Fact (Irreducible D.toPolyK)]
    (ψ : Risch.GC.FF C →+* Risch.GC.FF D)
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (Risch.GC.FF C) r) =
      algebraMap (RatFunc K) (Risch.GC.FF D) (ratBC K r)) :
    (algebraMap K[X] (Risch.GC.FF D)).comp (mapRingHom (Rat.castHom K)) =
      ψ.comp (algebraMap ℚ[X] (Risch.GC.FF C)) :=
  Risch.GK.BC.un_comp_eq (Rat.castHom K) C D ψ hψ

omit [DecidableEq K] in
/-- `ψ` maps `OC C` into `OC D`. -/
lemma un_mem (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.Curve K) [Fact (Irreducible D.toPolyK)]
    (ψ : Risch.GC.FF C →+* Risch.GC.FF D)
    (hcomp : (algebraMap K[X] (Risch.GC.FF D)).comp (mapRingHom (Rat.castHom K)) =
      ψ.comp (algebraMap ℚ[X] (Risch.GC.FF C))) (a : Risch.GC.OC C) :
    (ψ.comp (algebraMap (Risch.GC.OC C) (Risch.GC.FF C))) a ∈ Risch.GC.K.OC D :=
  Risch.GK.BC.un_mem (Rat.castHom K) C D ψ hcomp a

/-- `ψ` restricted to the integral closures. -/
noncomputable def un_psiO (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.Curve K) [Fact (Irreducible D.toPolyK)]
    (ψ : Risch.GC.FF C →+* Risch.GC.FF D)
    (hcomp : (algebraMap K[X] (Risch.GC.FF D)).comp (mapRingHom (Rat.castHom K)) =
      ψ.comp (algebraMap ℚ[X] (Risch.GC.FF C))) :
    Risch.GC.OC C →+* Risch.GC.K.OC D :=
  (ψ.comp (algebraMap (Risch.GC.OC C) (Risch.GC.FF C))).codRestrict _ (un_mem C D ψ hcomp)

omit [DecidableEq K] in
/-- Every nonzero ideal of `OC D` meets `ℚ[X]` (through `K[X]`) nontrivially: `K` is algebraic. -/
lemma un_exists_c (hK : Algebra.IsAlgebraic ℚ K) (D : Risch.GC.Curve K)
    [Fact (Irreducible D.toPolyK)] (I : Ideal (Risch.GC.K.OC D)) (hI : I ≠ ⊥) :
    ∃ c : ℚ[X], c ≠ 0 ∧ algebraMap K[X] (Risch.GC.K.OC D) (c.map (Rat.castHom K)) ∈ I :=
  Risch.GK.BC.un_exists_c (Rat.castHom K) (by convert hK; exact Subsingleton.elim _ _) D I hI

/-- Under a ring hom `ψ : FF C → FF D` extending `ratBC` (ℚ(x) → K(x)), with `K` algebraic over ℚ,
every height-one prime `v` of `OC D` contracts to a height-one prime `P` of `OC C`, and `v`'s valuation
along `ψ` is `P`'s to a power `e ≥ 1`. -/
theorem exists_under (hK : Algebra.IsAlgebraic ℚ K) (C : Risch.GC.Curve)
    [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.Curve K) [Fact (Irreducible D.toPolyK)]
    (ψ : Risch.GC.FF C →+* Risch.GC.FF D)
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (Risch.GC.FF C) r) =
      algebraMap (RatFunc K) (Risch.GC.FF D) (ratBC K r))
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) :
    ∃ (P : HeightOneSpectrum (Risch.GC.OC C)) (e : ℕ), 1 ≤ e ∧
      (∀ a : Risch.GC.OC C, a ∈ P.asIdeal ↔
        v.valuation (Risch.GC.FF D) (ψ (algebraMap (Risch.GC.OC C) (Risch.GC.FF C) a)) < 1) ∧
      ∀ z : Risch.GC.FF C, v.valuation (Risch.GC.FF D) (ψ z) = P.valuation (Risch.GC.FF C) z ^ e :=
  Risch.GK.BC.exists_under (Rat.castHom K) (by convert hK; exact Subsingleton.elim _ _) C D ψ hψ v

end Risch.AlgC.M2

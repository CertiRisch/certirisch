import Risch.Tower.Level

/-!
# The noncomputable model of the levels (ADR 0005, S11)

`Model n` is iterated `RatFunc` over `ℚ`: `Model 0 = RatFunc ℚ` and
`Model (n+1) = RatFunc (Model n)`. As for `Lvl`, the type and its `Field` instance
are defined together by recursion (`ModelData`).

`toModel n : Lvl n ≃+* Model n` identifies the executable level with the model:
* at level 0, `Frac.toRFEquiv` (reduced fractions are `RatFunc`, by uniqueness of
  reduced representatives and `RatFunc.num_div_denom`);
* at level `n+1`, `Frac.toRFEquiv` followed by `ratFuncCongr (toModel n)`, the
  equivalence of fraction fields induced by `Polynomial.mapEquiv`.
-/

namespace Risch

open CompPoly CPolynomial

namespace Frac

variable {K : Type} [Field K] [DecidableEq K]

/-- Every rational function has a reduced representative. -/
theorem toRF_surjective : Function.Surjective (toRF (K := K)) := by
  intro r
  have hd : (CPolynomial.ringEquiv.symm r.denom : Poly K) ≠ 0 := by
    intro h
    apply r.denom_ne_zero
    simpa using congrArg CPolynomial.ringEquiv h
  refine ⟨mk ⟨CPolynomial.ringEquiv.symm r.num, CPolynomial.ringEquiv.symm r.denom, hd⟩, ?_⟩
  rw [toRF_mk, RatFn.toRatFunc_def]
  have h1 : ((CPolynomial.ringEquiv.symm r.num : Poly K) : Polynomial K) = r.num := by
    rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  have h2 : ((CPolynomial.ringEquiv.symm r.denom : Poly K) : Polynomial K) = r.denom := by
    rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  change algebraMap (Polynomial K) (RatFunc K) (CPolynomial.ringEquiv.symm r.num : Poly K) /
    algebraMap (Polynomial K) (RatFunc K) (CPolynomial.ringEquiv.symm r.denom : Poly K) = r
  rw [h1, h2, RatFunc.num_div_denom]

/-- Reduced fractions are rational functions. -/
noncomputable def toRFEquiv : Frac K ≃+* RatFunc K :=
  RingEquiv.ofBijective toRFHom ⟨toRF_injective, toRF_surjective⟩

@[simp] theorem toRFEquiv_apply (f : Frac K) : toRFEquiv f = toRF f := rfl

end Frac

/-- `RatFunc K ≃+* RatFunc L` from `K ≃+* L`. -/
noncomputable def ratFuncCongr {K L : Type} [Field K] [Field L] (e : K ≃+* L) :
    RatFunc K ≃+* RatFunc L :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)

/-- The model, bundled with its `Field` instance. -/
structure ModelData where
  carrier : Type
  [field : Field carrier]

/-- Level `0` is `RatFunc ℚ`; level `n+1` is `RatFunc` of level `n`. -/
noncomputable def modelData : ℕ → ModelData
  | 0 => ⟨RatFunc ℚ⟩
  | n + 1 =>
    letI := (modelData n).field
    ⟨RatFunc (modelData n).carrier⟩

/-- **S11.** The noncomputable model of level `n`. -/
abbrev Model (n : ℕ) : Type := (modelData n).carrier

noncomputable instance (n : ℕ) : Field (Model n) := (modelData n).field

/-- **S11.** The executable level is the model, as a ring. -/
noncomputable def toModel : (n : ℕ) → Lvl n ≃+* Model n
  | 0 => Frac.toRFEquiv
  | n + 1 => (Frac.toRFEquiv (K := Lvl n)).trans (ratFuncCongr (toModel n))

end Risch

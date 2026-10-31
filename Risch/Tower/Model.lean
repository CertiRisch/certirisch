import Risch.Tower.ModelOver

/-!
# The noncomputable model of the levels (ADR 0005, S11)

`Model n` is iterated `RatFunc` over `ℚ`: `Model 0 = RatFunc ℚ` and
`Model (n+1) = RatFunc (Model n)`.

`Model n` is `MO ℚ n` (`Risch/Tower/ModelOver.lean`), and
`toModel n : Lvl n ≃+* Model n` is `emb ℚ n`, which is bijective: reduced fractions
are `RatFunc` (`Frac.toRF_surjective`, by `RatFunc.num_div_denom`), level by level.
`toModel_D`: it carries `T.D` to the model derivation `Model.D T`.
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

/-- **S11.** The noncomputable model of level `n`: iterated `RatFunc` over `ℚ`
(`MO ℚ n`, `Risch/Tower/ModelOver.lean`). -/
abbrev Model (n : ℕ) : Type := MO ℚ n

theorem emb_rat_surjective : (n : ℕ) → Function.Surjective (emb ℚ n)
  | 0 => by
    have h : Function.Surjective (algebraMap ℚ ℚ) := fun q => ⟨q, rfl⟩
    exact (ratFuncMap_surjective _ h).comp Frac.toRF_surjective
  | n + 1 => (ratFuncMap_surjective _ (emb_rat_surjective n)).comp
      (Frac.toRF_surjective (K := Lvl n))

/-- **S11.** The executable level is the model, as a ring. -/
noncomputable def toModel (n : ℕ) : Lvl n ≃+* Model n :=
  RingEquiv.ofBijective (emb ℚ n) ⟨(emb ℚ n).injective, emb_rat_surjective n⟩

@[simp] theorem toModel_apply (n : ℕ) (a : Lvl n) : toModel n a = emb ℚ n a := rfl

/-- The model derivation of a tower (`MD ℚ T`). -/
noncomputable abbrev Model.D {n : ℕ} (T : Tower n) : Derivation ℤ (Model n) (Model n) := MD ℚ T

/-- **`toModel` commutes with `D`** (the S11 test deferred from P2 to P3's exit).
The model derivation is defined independently, as Phase 2's monomial derivation at
each step; this is `emb_D` over `ℚ`. -/
theorem toModel_D {n : ℕ} (T : Tower n) (a : Lvl n) : toModel n (T.D a) = Model.D T (toModel n a) :=
  emb_D ℚ T a

end Risch

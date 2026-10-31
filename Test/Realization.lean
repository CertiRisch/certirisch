import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness

/-!
# S12 sanity tests for realizations (ADR 0005, P3)

Positive controls: `ℚ(x)` and `log x` are regular, and `log x` has a realization over
`Q̄` (`exists_realization`); any two realizations of `log x` are isomorphic over `C`,
compatibly with `ρ` and the derivations (`Realization.equiv`). Negative controls: no
realization of `log x` sends `t` to a constant; the irregular `log x, log(x²)` (a new
constant `t₂ − 2t₁`) has no realization over `Q̄` (`isRegularTower_of_realization`,
review H-1), but over `C = \overline{ℚ(c)}` it has realizations `t₂ ↦ 2t + c` and
`t₂ ↦ 2t + c + 1` that no `C`-algebra map matches (`irr_not_equiv`): the permanent control
for the regularity hypothesis of `risch_sound`.
-/

namespace Risch.RealizationTest

open Risch
open scoped Differential

/-- `ℚ(x)(log x)`. -/
def logX : Tower 1 := .snoc .base (.log (Lvl.x 0) (Lvl.x_ne_zero 0))

theorem logX_D_t : logX.D (Lvl.t 0) = Lvl.up (1 / Lvl.x 0) := by
  simp [logX]

/-! Positive controls. -/
example : IsRegularTower Tower.base := IsRegularTower.base

theorem logX_regular : IsRegularTower logX :=
  IsRegularTower.base.snoc_log (Lvl.x_ne_zero 0) fun v => by
    rw [Tower.D_base_x]; exact Tower.base_D_ne_inv_x v

/-- The generators of any realization of `log x` are independent over `C`
(`Realization.algebraicIndependent`; review P2–P3 L-1). -/
example {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization logX C L) : AlgebraicIndependent C (fun i => ρ.ρ (Lvl.gens 1 i)) :=
  ρ.algebraicIndependent logX_regular

example : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L),
    Nonempty (Realization logX (AlgebraicClosure ℚ) L) :=
  exists_realization logX logX_regular _

/-! Negative control: no realization of `log x` sends `t` to a constant. -/
example {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization logX C L) (c : C) : ρ.ρ (Lvl.t 0) ≠ algebraMap C L c := by
  intro h
  have hd := ρ.deriv (Lvl.t 0)
  rw [logX_D_t, h, ρ.const c, ← map_zero ρ.ρ] at hd
  have h0 := ρ.ρ.injective hd
  rw [← map_zero (Lvl.up (n := 0))] at h0
  exact one_div_ne_zero (Lvl.x_ne_zero 0) (Lvl.up_injective h0)

/-! `log x, log(x²)` is not regular: `t₂ − 2t₁` is a new constant. -/
theorem x_sq_ne_zero : Lvl.up (Lvl.x 0 ^ 2) ≠ 0 := by
  rw [map_pow]; exact pow_ne_zero 2 (by simpa using Lvl.x_ne_zero 1)

def logXlogX2 : Tower 2 := .snoc logX (.log (Lvl.up (Lvl.x 0 ^ 2)) x_sq_ne_zero)

theorem base_D_x_sq : Tower.base.D (Lvl.x 0 ^ 2) = 2 * Lvl.x 0 := by
  rw [Derivation.leibniz_pow, Tower.D_base_x]
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

theorem D_t2 : logXlogX2.D (Lvl.t 1) =
    Lvl.up (Lvl.up (2 * Lvl.x 0) / Lvl.up (Lvl.x 0 ^ 2)) := by
  rw [logXlogX2, Tower.D_log_t, logX, Tower.D_up, base_D_x_sq]

theorem D_up_t1 : logXlogX2.D (Lvl.up (Lvl.t 0)) = Lvl.up (Lvl.up (1 / Lvl.x 0)) := by
  rw [logXlogX2, Tower.D_up, logX_D_t]

/-- `t₂ − t₁ − t₁` is a constant of `log x, log x²`. -/
theorem D_newConstant :
    logXlogX2.D (Lvl.t 1 - Lvl.up (Lvl.t 0) - Lvl.up (Lvl.t 0)) = 0 := by
  have hx : Lvl.x 0 ≠ 0 := Lvl.x_ne_zero 0
  have hin : 2 * Lvl.x 0 / Lvl.x 0 ^ 2 - 1 / Lvl.x 0 - 1 / Lvl.x 0 = 0 := by
    field_simp
    ring
  rw [map_sub, map_sub, D_t2, D_up_t1]
  simp only [← map_div₀, ← map_sub, hin, map_zero]

theorem not_regular_logXlogX2 : ¬ IsRegularTower logXlogX2 := by
  intro hreg
  obtain ⟨q, hq⟩ := hreg _ D_newConstant
  have ht : Lvl.t 1 = Lvl.up (Lvl.t 0 + Lvl.t 0 + (q : Lvl 1)) := by
    rw [map_add, map_add, map_ratCast, ← hq]
    ring
  exact Lvl.t_ne_up _ ht

/-! Over `Q̄` the irregular tower has no realization (review H-1). -/
example (L : Type) [Field L] [Differential L] [Algebra (AlgebraicClosure ℚ) L] :
    IsEmpty (Realization logXlogX2 (AlgebraicClosure ℚ) L) :=
  ⟨fun ρ => not_regular_logXlogX2 (isRegularTower_of_realization ρ)⟩

/-! ## Uniqueness (S12): two realizations of the regular `log x` are isomorphic -/

example {C L₁ L₂ : Type} [Field C] [CharZero C] [Field L₁] [Differential L₁] [Algebra C L₁]
    [Field L₂] [Differential L₂] [Algebra C L₂]
    (ρ₁ : Realization logX C L₁) (ρ₂ : Realization logX C L₂) :
    ∃ e : L₁ ≃ₐ[C] L₂, (∀ a, e (ρ₁.ρ a) = ρ₂.ρ a) ∧ ∀ y, e y′ = (e y)′ :=
  ⟨ρ₁.equiv logX_regular ρ₂, ρ₁.equiv_ρ logX_regular ρ₂, ρ₁.equiv_deriv logX_regular ρ₂⟩

/-! ## The irregular `log x, log x²` has realizations once `C` is not algebraic over `ℚ`

In the model `C(x)(t)` of `log x` send `t₁ ↦ t` and `t₂ ↦ 2t + c` for a constant `c`
transcendental over `ℚ`. Different `c` give realizations no `C`-isomorphism matches, so
uniqueness (and the transfer of negative claims through `Realization.equivModel`) fails
without `IsRegularTower`. This is the permanent control for the regularity hypothesis
of `risch_sound`. -/

section Irregular

variable {C : Type} [Field C] [CharZero C]

instance : CharZero (MO C 1) := charZero_of_injective_algebraMap (algebraMap C (MO C 1)).injective

/-- The images of `x, t₁, t₂`. -/
noncomputable def irrVals (c : C) : Fin 3 → MO C 1 :=
  ![emb C 1 (Lvl.gens 1 0), emb C 1 (Lvl.gens 1 1),
    2 * emb C 1 (Lvl.gens 1 1) + algebraMap C (MO C 1) c]

theorem irrVals_indep {c : C} (hc : Transcendental ℚ c) : AlgebraicIndependent ℚ (irrVals c) := by
  have : IsScalarTower ℚ C (MO C 1) :=
    IsScalarTower.of_algebraMap_eq fun q => by rw [eq_ratCast, eq_ratCast, map_ratCast]
  have hx : AlgebraicIndependent ℚ (fun _ : Unit => c) :=
    algebraicIndependent_unique_type_iff.mpr hc
  have hy : AlgebraicIndependent C (fun i => emb C 1 (Lvl.gens 1 i)) :=
    model_algebraicIndependent logX_regular
  have hsum := hx.sumElim_comp hy
  -- `x, t, c` are independent
  let f : Fin 3 → Fin 2 ⊕ Unit := ![.inl 0, .inl 1, .inr ()]
  have hf : Function.Injective f := by decide
  have hw := hsum.comp f hf
  let w : Fin 3 → MO C 1 := ![emb C 1 (Lvl.gens 1 0), emb C 1 (Lvl.gens 1 1),
    algebraMap C (MO C 1) c]
  have hw' : AlgebraicIndependent ℚ w := by
    convert hw using 1
    funext i; fin_cases i <;> rfl
  -- the triangular substitution `X₂ ↦ 2X₁ + X₂` is invertible
  let s : Fin 3 → MvPolynomial (Fin 3) ℚ := ![.X 0, .X 1, 2 * .X 1 + .X 2]
  let s' : Fin 3 → MvPolynomial (Fin 3) ℚ := ![.X 0, .X 1, .X 2 - 2 * .X 1]
  have hinv : (MvPolynomial.aeval s').comp (MvPolynomial.aeval s) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> simp [s, s', map_ofNat]
  have hsinj : Function.Injective (MvPolynomial.aeval (R := ℚ) s) := by
    intro p q h
    have hp : MvPolynomial.aeval s' (MvPolynomial.aeval s p) = p := by
      rw [← AlgHom.comp_apply, hinv, AlgHom.id_apply]
    have hq : MvPolynomial.aeval s' (MvPolynomial.aeval s q) = q := by
      rw [← AlgHom.comp_apply, hinv, AlgHom.id_apply]
    rw [← hp, ← hq, h]
  have hcomp : MvPolynomial.aeval (irrVals c) = (MvPolynomial.aeval w).comp (MvPolynomial.aeval s) := by
    rw [MvPolynomial.comp_aeval]
    congr 1; funext i
    fin_cases i <;> simp [s, w, irrVals]
  rw [algebraicIndependent_iff_injective_aeval, hcomp]
  exact (algebraicIndependent_iff_injective_aeval.mp hw').comp hsinj

/-- `log x, log x²` in the model of `log x`: `t₁ ↦ t`, `t₂ ↦ 2t + c`. -/
noncomputable def irrHom (c : C) (hc : Transcendental ℚ c) : Lvl 2 →+* MO C 1 :=
  (algHomOfIndep (Lvl.algebraicIndependent_gens 2) (irrVals_indep hc) (Lvl.adjoin_gens 2)).toRingHom

variable {c : C} (hc : Transcendental ℚ c)

theorem irrHom_gens (i : Fin 3) : irrHom c hc (Lvl.gens 2 i) = irrVals c i :=
  algHomOfIndep_apply _ _ _ i

theorem irrHom_up (a : Lvl 1) : irrHom c hc (Lvl.up a) = emb C 1 a := by
  have h := ringHom_eq_of_adjoin (Lvl.adjoin_gens 1) ((irrHom c hc).comp Lvl.up) (emb C 1)
    (fun q => by rw [eq_ratCast, map_ratCast, map_ratCast]) (by
      rintro _ ⟨i, rfl⟩
      change irrHom c hc (Lvl.up (Lvl.gens 1 i)) = _
      rw [← Lvl.gens_castSucc, irrHom_gens]
      fin_cases i <;> rfl)
  exact RingHom.congr_fun h a

theorem irrHom_t : irrHom c hc (Lvl.t 1) =
    2 * emb C 1 (Lvl.t 0) + algebraMap C (MO C 1) c := by
  rw [← Lvl.gens_last, irrHom_gens, ← Lvl.gens_last]
  rfl

theorem irrHom_deriv (a : Lvl 2) :
    letI : Differential (MO C 1) := ⟨MD C logX⟩
    irrHom c hc (logXlogX2.D a) = (irrHom c hc a)′ := by
  let _ : Differential (MO C 1) := ⟨MD C logX⟩
  have hup : ∀ b : Lvl 1,
      irrHom c hc (logXlogX2.D (Lvl.up b)) = (irrHom c hc (Lvl.up b))′ := fun b => by
    rw [logXlogX2, Tower.D_up, irrHom_up, irrHom_up, emb_D]
    rfl
  have h := deriv_eq_of_adjoin (Lvl.adjoin_gens 2) (irrHom c hc)
    (fun a => irrHom c hc (logXlogX2.D a)) (fun a => (irrHom c hc a)′)
    (fun a b => by simp only [map_add])
    (fun a b => by simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul])
    (fun a b => by simp only [map_add])
    (fun a b => by simp only [map_mul, Derivation.leibniz, smul_eq_mul])
    (fun q => by simp only [eq_ratCast, derivation_ratCast, map_zero])
    (fun q => by simp only [eq_ratCast, map_ratCast]; exact derivation_ratCast _ q) (by
      rintro _ ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | cast i => rw [Lvl.gens_castSucc]; exact hup _
      | last =>
        show irrHom c hc (logXlogX2.D (Lvl.gens 2 (Fin.last 2))) =
          (irrHom c hc (Lvl.gens 2 (Fin.last 2)))′
        have hx : Lvl.x 0 ≠ 0 := Lvl.x_ne_zero 0
        have h0 : (2 * Lvl.x 0 / Lvl.x 0 ^ 2 : Lvl 0) = 1 / Lvl.x 0 + 1 / Lvl.x 0 := by
          field_simp
          ring
        have hin : Lvl.up (2 * Lvl.x 0) / Lvl.up (Lvl.x 0 ^ 2) =
            Lvl.up (1 / Lvl.x 0) + Lvl.up (1 / Lvl.x 0) := by
          rw [← map_div₀, h0, map_add]
        have h1 : (emb C 1 (Lvl.t 0))′ = emb C 1 (Lvl.up (1 / Lvl.x 0)) := by
          rw [← logX_D_t]; exact (emb_D C logX _).symm
        have h2 : (algebraMap C (MO C 1) c)′ = 0 := MD_algC C logX c
        rw [Lvl.gens_last, D_t2, irrHom_up, irrHom_t, hin, map_add, Derivation.map_add,
          two_mul, Derivation.map_add, h1, h2, add_zero])
  exact congrFun h a

/-- **The irregular tower is realized** over any `C` containing a constant transcendental
over `ℚ`. -/
noncomputable def irrRealization :
    letI : Differential (MO C 1) := ⟨MD C logX⟩
    Realization logXlogX2 C (MO C 1) :=
  letI : Differential (MO C 1) := ⟨MD C logX⟩
  { ρ := irrHom c hc
    deriv := irrHom_deriv hc
    const := MD_algC C logX
    constants := fun y hy => MO_constants C logX logX_regular y hy
    gen := by
      refine eq_top_iff.2 ?_
      rw [← emb_gen C 1]
      refine IntermediateField.adjoin.mono C _ _ ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨Lvl.up a, irrHom_up hc a⟩ }

/-- The new constant `t₂ − 2t₁` goes to `c`. -/
theorem irrHom_newConstant :
    irrHom c hc (Lvl.t 1 - Lvl.up (Lvl.t 0) - Lvl.up (Lvl.t 0)) = algebraMap C (MO C 1) c := by
  rw [map_sub, map_sub, irrHom_t, irrHom_up]
  ring

/-- **Negative control for uniqueness**: realizations with different `c` are not matched
by any `C`-algebra map, so `Realization.equiv` needs `IsRegularTower`. -/
theorem irr_not_equiv {c₂ : C} (hc₂ : Transcendental ℚ c₂) (hne : c ≠ c₂) :
    ¬ ∃ e : MO C 1 →ₐ[C] MO C 1, ∀ a, e (irrHom c hc a) = irrHom c₂ hc₂ a := by
  rintro ⟨e, he⟩
  have h := he (Lvl.t 1 - Lvl.up (Lvl.t 0) - Lvl.up (Lvl.t 0))
  rw [irrHom_newConstant, irrHom_newConstant, AlgHom.commutes] at h
  exact hne ((algebraMap C (MO C 1)).injective h)

/-! Negative controls for the regularity hypotheses (review P2–P3 L-1). -/

/-- Without regularity the model has a constant outside `C`: `MO_constants` needs
`IsRegularTower`. -/
theorem MO_constants_needs_regular :
    ¬ ∀ y : MO C 2, MD C logXlogX2 y = 0 → y ∈ (algebraMap C (MO C 2)).range := by
  intro h
  have hD : MD C logXlogX2 (emb C 2 (Lvl.t 1 - Lvl.up (Lvl.t 0) - Lvl.up (Lvl.t 0))) = 0 := by
    rw [← emb_D, D_newConstant, map_zero]
  obtain ⟨k, hk⟩ := h _ hD
  rw [map_sub, map_sub, emb_t, emb_up, algebraMap_MO] at hk
  -- `X = C (k + 2 t)` in `RatFunc (MO C 1)`: `X` would be algebraic
  have hX : (RatFunc.X : RatFunc (MO C 1)) =
      algebraMap (MO C 1) (RatFunc (MO C 1))
        (algC C 1 k + emb C 1 (Lvl.t 0) + emb C 1 (Lvl.t 0)) := by
    rw [RatFunc.algebraMap_eq_C, map_add, map_add]
    have : (RatFunc.C (algC C 1 k) : RatFunc (MO C 1)) =
        RatFunc.X - RatFunc.C (emb C 1 (Lvl.t 0)) - RatFunc.C (emb C 1 (Lvl.t 0)) := hk
    rw [this]
    ring
  exact RatFunc.transcendental_X (K := MO C 1) (hX ▸ isAlgebraic_algebraMap _)

/-- Without regularity the generators of a realization are dependent over `C`
(`t₂ − 2t₁ − c = 0`): `Realization.algebraicIndependent` needs `IsRegularTower`. -/
theorem algebraicIndependent_needs_regular :
    ¬ AlgebraicIndependent C (fun i => irrHom c hc (Lvl.gens 2 i)) := by
  intro hind
  let p : MvPolynomial (Fin 3) C := .X 2 - 2 * .X 1 - .C c
  have hp : p ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.eval ![0, 0, c + 1]) h
    simp [p] at this
  apply hp
  apply (algebraicIndependent_iff_injective_aeval.mp hind)
  rw [map_zero]
  have h2 := irrHom_gens hc 2
  have h1 := irrHom_gens hc 1
  simp only [p, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h1, h2, map_ofNat]
  simp only [irrVals, Matrix.cons_val]
  ring

end Irregular

/-! Concretely over the algebraically closed `C = \overline{ℚ(c)}`, where `exists_realization`
also applies: unlike over `Q̄`, the irregular tower has realizations there, and they are not
unique. -/

abbrev Cbig := AlgebraicClosure (RatFunc ℚ)

noncomputable def c0 : Cbig := algebraMap (RatFunc ℚ) Cbig RatFunc.X

theorem c0_transcendental : Transcendental ℚ c0 := by
  rintro ⟨p, hp, h⟩
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨p, hp, (algebraMap (RatFunc ℚ) Cbig).injective ?_⟩
  rw [map_zero, ← h]
  change algebraMap (RatFunc ℚ) Cbig (Polynomial.eval₂ _ RatFunc.X p) =
    Polynomial.eval₂ _ c0 p
  rw [Polynomial.hom_eval₂]
  exact congrArg (fun φ => Polynomial.eval₂ φ c0 p) (RingHom.ext_rat _ _)

theorem c1_transcendental : Transcendental ℚ (c0 + 1) := fun h =>
  c0_transcendental (by simpa using h.sub (isAlgebraic_one (R := ℚ)))

example : letI : Differential (MO Cbig 1) := ⟨MD Cbig logX⟩
    Nonempty (Realization logXlogX2 Cbig (MO Cbig 1)) :=
  ⟨irrRealization c0_transcendental⟩

example : ¬ ∃ e : MO Cbig 1 →ₐ[Cbig] MO Cbig 1,
    ∀ a, e (irrHom c0 c0_transcendental a) = irrHom (c0 + 1) c1_transcendental a :=
  irr_not_equiv c0_transcendental c1_transcendental (add_ne_left.mpr one_ne_zero).symm

end Risch.RealizationTest

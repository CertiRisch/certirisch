import Risch.Const.F5K
import Risch.Const.CheckSpanK

/-!
# ADR 0039 M4: `QT k` end to end; F5's model, transfer and bridge (tests)

* **Appendix D's permanent negative controls** (verbatim, ADR 0039 Part 2 v3, re-review H-1): the
  degenerate model `degen` satisfies every field of v2's `F5Model` (`degen_v2_fields`, so the
  control is non-vacuous) and fails `gen_indep`; no `F5Model` with `L = C0` exists.
* **`hreg` is necessary** (§14.11, L-3; M4's corollary): on the irregular log tower
  `ℚ(c)(x)(log x)(log x)` no `F5Model` exists at all (`F5Model_irregular_empty`, through
  `F5Model.exists_realizationK`: `t₂ − t₁` is a new constant, so its image is in `C`, against
  `gen_indep`); at the algebraically closed `C0` with independent `γ0` the conclusion of
  `exists_F5Model` therefore fails (`exists_F5Model_needs_hreg`), so its `hreg` cannot be dropped.
* **S7 positive control** beside S8–S8c: the map `QT 0 →+* C0` with `c ↦ γ0`.
* **The run over `QT 1 = ℚ(c₁, c₂)`** with `dyn`'s stages, `limitedIntegrateXK` and `checkTowerS`:
  `integral` at the base (a `log` with a constant coefficient, a polynomial, a root sum over
  `ℚ(c₁, c₂)`) and the tower check on regular log and exp towers. Log-level and irregular runs over
  `QT 1` cost 130 s to over 240 s each, interpreted, and are tested over `QT 0` instead
  (`Test/Adr39M2.lean`). No `notElementary` answer over `K₀ ≠ ℚ` is reported (the lead,
  2026-11-19; ADR 0039 §16.3).
-/

namespace Risch.S2.T2

open Risch Risch.Run Risch.S2

/-! ## v3 (re-review H-1): the degenerate model `degen` is not an `F5Model` (permanent negative control)

The reviewer's `degen` (`cex/Cex2.lean`): `C0 = \overline{ℚ(X₀)}`, `γ0 = X₀`, `L := C0` with the zero
derivation, over `ℚ(c)(x)(log x)`, and `gen := 0`. It satisfies every field of v2's `F5Model`
(`degen_v2_fields`: `eqns` holds vacuously, no ring map sends `x ↦ 0`), and made S11 forbid every
sound `notElementary` there. v3's `gen_indep` excludes it, and every other model with `L = C0`
(`F5Model_C0_empty`). -/

abbrev C0 := AlgebraicClosure (FractionRing (MvPolynomial (Fin 1) ℚ))

noncomputable def γ0 : Fin 1 → C0 := fun i =>
  algebraMap (FractionRing (MvPolynomial (Fin 1) ℚ)) C0
    (algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ))
      (MvPolynomial.X i))

theorem γ0_indep : AlgebraicIndependent ℚ γ0 := by
  have h := MvPolynomial.algebraicIndependent_X (Fin 1) ℚ
  have hf : Function.Injective (algebraMap (MvPolynomial (Fin 1) ℚ) C0) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin 1) ℚ)
      (FractionRing (MvPolynomial (Fin 1) ℚ)) C0]
    exact (algebraMap (FractionRing (MvPolynomial (Fin 1) ℚ)) C0).injective.comp
      (IsFractionRing.injective (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ)))
  have := h.map' (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 1) ℚ) C0) hf
  convert this using 1
  funext i
  simp only [γ0, Function.comp_apply, IsScalarTower.toAlgHom_apply]
  rw [← IsScalarTower.algebraMap_apply]

theorem xQ_ne : (LvlK.x 0 : LvlK (QT 0) 0) ≠ 0 := LvlK.x_ne_zero 0
/-- `ℚ(c)(x)(log x)`. -/
abbrev TlogQ : TowerK (QT 0) 1 := TowerK.base.snoc (.log (LvlK.x 0) xQ_ne)

theorem gens_ne : (LvlK.gens 1 0 : LvlK (QT 0) 1) ≠ 0 := by
  show LvlK.up (LvlK.x 0) ≠ 0
  exact (map_ne_zero _).mpr xQ_ne

open scoped Differential in
/-- **The control is non-vacuous:** `degen`'s data satisfies every field of v2's `F5Model` (`indep`,
`eqns`, `const`, `constants`, `top`), so `gen_indep` is what excludes it. -/
theorem degen_v2_fields :
    letI : Differential C0 := ⟨0⟩
    AlgebraicIndependent ℚ γ0 ∧
    (∀ σ : LvlK (QT 0) 1 →+* C0, (∀ i, σ (LvlK.cst 1 (cvar 0 i)) = algebraMap C0 C0 (γ0 i)) →
      (∀ j, σ (LvlK.gens 1 j) = (0 : Fin 2 → C0) j) →
      ∀ j, σ (TlogQ.D (LvlK.gens 1 j)) = ((0 : Fin 2 → C0) j)′) ∧
    (∀ c : C0, (algebraMap C0 C0 c)′ = 0) ∧ (∀ y : C0, y′ = 0 → y ∈ (algebraMap C0 C0).range) ∧
    IntermediateField.adjoin C0 (Set.range (0 : Fin 2 → C0)) = ⊤ := by
  letI : Differential C0 := ⟨0⟩
  refine ⟨γ0_indep, fun σ _ hg => ?_, fun _ => rfl, fun y _ => ⟨y, rfl⟩, ?_⟩
  · exact absurd (hg 0) ((map_ne_zero σ).mpr gens_ne)
  · rw [eq_top_iff]
    intro y _
    exact IntermediateField.algebraMap_mem _ y

/-- `degen`'s `gen := 0` fails `gen_indep`. -/
theorem degen_not_gen_indep : ¬ AlgebraicIndependent C0 (0 : Fin 2 → C0) :=
  fun h => h.ne_zero 0 rfl

/-- **(permanent negative control, re-review H-1)** no `F5Model` over `C0` with `L = C0` exists
(whatever the derivation): every element of `C0` is algebraic over `C0`, so no `gen` is
algebraically independent. In particular `degen` is not an `F5Model`. -/
theorem F5Model_C0_empty [Differential C0] : IsEmpty (F5Model 0 TlogQ C0 C0 γ0) :=
  ⟨fun M => M.gen_indep.transcendental 0 (by
    simpa using isAlgebraic_algebraMap (R := C0) (A := C0) (M.gen 0))⟩

/-! ## `hreg` is necessary (§14.11 L-3): the irregular tower `ℚ(c)(x)(log x)(log x)` -/

theorem ux_ne : (LvlK.up (LvlK.x 0) : LvlK (QT 0) 1) ≠ 0 := (map_ne_zero _).mpr xQ_ne
/-- `ℚ(c)(x)(log x)(log x)`: `t₂ − t₁` is a new constant (irregular). -/
abbrev TllQ : TowerK (QT 0) 2 := TlogQ.snoc (.log (LvlK.up (LvlK.x 0)) ux_ne)

theorem TllQ_log : TllQ.IsLogTower := trivial

/-- `D(t₂ − t₁) = 0` on `TllQ`. -/
theorem TllQ_D_diff : TllQ.D (LvlK.t 1 - LvlK.up (LvlK.t 0)) = 0 := by
  rw [map_sub, TowerK.D_log_t, TowerK.D_up, TowerK.D_up, TowerK.D_log_t]
  simp only [map_div₀, sub_self]

open scoped Differential in
/-- **(proved; `hreg` is necessary)** no `F5Model` of the irregular log tower `TllQ` exists, over
any `C` and `L`: its substitution is a realization (`F5Model.exists_realizationK`), so the image of
the new constant `t₂ − t₁` is in `C`, and `gen₂ − gen₁ − c = 0` contradicts `gen_indep`. -/
theorem F5Model_irregular_empty {C L : Type} [Field C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (γ : Fin 1 → C) : IsEmpty (F5Model 0 TllQ C L γ) := by
  refine ⟨fun M => ?_⟩
  obtain ⟨R, -, hg⟩ := M.exists_realizationK
  have hd : (R.ρ (LvlK.t 1 - LvlK.up (LvlK.t 0)))′ = 0 := by
    rw [← R.deriv, TllQ_D_diff, map_zero]
  obtain ⟨c, hc⟩ := R.constants _ hd
  have h2 : R.ρ (LvlK.t 1) = M.gen 2 := hg 2
  have h1 : R.ρ (LvlK.up (LvlK.t 0)) = M.gen 1 := hg 1
  rw [map_sub, h2, h1] at hc
  have hinj := (algebraicIndependent_iff_injective_aeval).mp M.gen_indep
  have hp : MvPolynomial.aeval M.gen
      (MvPolynomial.X 2 - MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 3) C) =
      MvPolynomial.aeval M.gen (0 : MvPolynomial (Fin 3) C) := by
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_zero, hc, sub_self]
  have e := hinj hp
  have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : C))) e
  have e1 := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 2 then (1 : C) else 0)) e
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at e0 e1
  have hc0 : c = 0 := by linear_combination -e0
  rw [hc0] at e1
  norm_num at e1

/-- **`exists_F5Model`'s `hreg` cannot be dropped:** at `C0` (algebraically closed, characteristic
`0`) with the independent `γ0`, the log tower `TllQ` has no `F5Model` over any `L`; every other
hypothesis of `exists_F5Model` holds there (`TllQ_log`, `γ0_indep`). -/
theorem exists_F5Model_needs_hreg :
    ¬ ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C0 L),
      Nonempty (F5Model 0 TllQ C0 L γ0) := by
  rintro ⟨L, _, _, _, ⟨M⟩⟩
  exact (F5Model_irregular_empty γ0).false M

/-! ## S7: positive control beside S8–S8c -/

example : ∃ ρ : QT 0 →+* C0, ρ (cvar 0 0) = γ0 0 := by
  obtain ⟨ρ, h⟩ := evalQT_exists 0 γ0 γ0_indep
  exact ⟨ρ, h 0⟩

end Risch.S2.T2

/-! ## The run over `QT 1 = ℚ(c₁, c₂)` -/

namespace Risch.S2.T4

open Risch Risch.Run Risch.S2

def kindK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def kindCk {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n} :
    TowerCheckK T → String
  | .regular => "regular" | .relation _ => "relation" | .failed => "failed"

abbrev c1 : QT 1 := cvar 1 0
abbrev c2 : QT 1 := cvar 1 1
abbrev B : TowerK (QT 1) 0 := TowerK.base
abbrev X : LvlK (QT 1) 0 := LvlK.x 0
abbrev cc (a : QT 1) : LvlK (QT 1) 0 := LvlK.cst 0 a
abbrev up (a : LvlK (QT 1) 0) : LvlK (QT 1) 1 := LvlK.up a

/-- `dyn`'s stages, `LI` over `K₀`. -/
def P1 : RunParamsK (QT 1) :=
  RunParamsK.ofFP (FactorProducer.dyn0 (QT 1)) (fun n => FactorProducer.dyn (QT 1) (LvlK (QT 1) n))
    (fun T lc w => limitedIntegrateXK T lc w)

-- the two indeterminates are distinct, non-rational, and their product is neither
#guard c1 != c2
#guard ToRat.toRat? c1 == none
#guard ToRat.toRat? (c1 * c2 / (c2 * c1)) == some 1

theorem X_ne : X ≠ 0 := LvlK.x_ne_zero 0
theorem c1X_ne : cc c1 * X ≠ 0 := by
  refine mul_ne_zero ((map_ne_zero _).mpr ?_) X_ne
  change (LvlK.up (LvlK.x 0) : LvlK ℚ 1) ≠ 0
  exact (map_ne_zero _).mpr (LvlK.x_ne_zero 0)
theorem Xc1_ne : X + cc c1 ≠ 0 := by
  intro h
  have := congrArg B.D h
  rw [map_add, StructureK.D_cst, add_zero, StructureK.D_x, map_zero] at this
  exact one_ne_zero this

/-- `log(c₁x)`: regular. -/
abbrev T1 : TowerK (QT 1) 1 := B.snoc (.log (cc c1 * X) c1X_ne)
/-- `log(c₁x)`, then `log(x + c₁)`: regular. -/
abbrev Tgood2 : TowerK (QT 1) 2 :=
  T1.snoc (.log (up (X + cc c1)) ((map_ne_zero _).mpr Xc1_ne))
/-- `exp(c₁c₂x)`: regular. -/
abbrev Texp : TowerK (QT 1) 1 := B.snoc (.exp (cc (c1 * c2) * X))

#guard kindCk (checkTowerS B) == "regular"
#guard kindCk (checkTowerS T1) == "regular"
#guard kindCk (checkTowerS Tgood2) == "regular"
#guard kindCk (checkTowerS Texp) == "regular"

-- base: `∫ c₁/(x + c₂) = c₁ log(x + c₂)`, `∫ c₁c₂ x`, `∫ 1/(x² − c₁c₂)` (a root sum over `ℚ(c₁, c₂)`)
#guard kindK (rischK₀ P1 checkTowerS B (cc c1 / (X + cc c2))) == "integral"
#guard kindK (rischK₀ P1 checkTowerS B (cc (c1 * c2) * X)) == "integral"
#guard kindK (rischK₀ P1 checkTowerS B (1 / (X ^ 2 - cc (c1 * c2)))) == "integral"
-- Runs at a log level and on irregular towers over `QT 1` are not here: interpreted `ℚ(c₁)(c₂)`
-- arithmetic makes each cost 130 s to over 240 s (measured 2026-11-19, ADR 0039 §17); they are
-- tested over `QT 0` in `Test/Adr39M2.lean` (the same code at `K₀ = QT k`).

end Risch.S2.T4

import Risch.Const.EvalQT
import Risch.Const.StatementsK

/-!
# ADR 0039 M4: F5's model and transfer (S11)

* `F5Model` (signed off, ADR 0039 Appendix C, Part 2 v3.2): a differential field `L ⊇ C` with
  algebraically independent constants `γ` and independent images `gen` of the tower's generators
  satisfying the tower's equations under `cᵢ ↦ γᵢ`.
* **S11** `notElem_transfer_indep` (proved): over an `F5Model`, the substitution `σ` (`cᵢ ↦ γᵢ`,
  generators to `gen`) exists and is unique, it is a `RealizationK`, and S10a makes a
  `notElementary` of `rischK₀` hold for `σ f`. The substitution is the model `MO C n` (through
  `embK` at `κ` from S7) followed by `algHomOfIndep` into `L`: the model's generators are the
  `RatFunc.X`s, independent over `C` with no regularity assumed (`MO_gens_indep`), and `L`'s are
  independent by `gen_indep`.

The no-`notElementary`-reported rule over `K₀ ≠ ℚ` (the lead, 2026-11-19; ADR 0039 §16.3) is
untouched: S11 assumes `RunParamsK.Sound`, which `dyn`'s stage is not yet proved to satisfy.
-/

noncomputable section

namespace Risch.S2

open Risch Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## The model's generators are independent over `C` (no regularity) -/

section MOIndep

variable (C : Type) [Field C] [CharZero C]

/-- The model's generators: the `RatFunc.X` of each level. -/
noncomputable def MOgens : (n : ℕ) → Fin (n + 1) → MO C n
  | 0 => fun _ => (RatFunc.X : RatFunc C)
  | n + 1 => Fin.lastCases (motive := fun _ => MO C (n + 1)) (RatFunc.X : RatFunc (MO C n))
      (fun i => (RatFunc.C (MOgens n i) : RatFunc (MO C n)))

theorem MOgens_last (n : ℕ) :
    MOgens C (n + 1) (Fin.last (n + 1)) = (RatFunc.X : RatFunc (MO C n)) := by
  unfold MOgens; exact Fin.lastCases_last (motive := fun _ => MO C (n + 1)) ..

theorem MOgens_castSucc (n : ℕ) (i : Fin (n + 1)) :
    MOgens C (n + 1) i.castSucc = (RatFunc.C (MOgens C n i) : RatFunc (MO C n)) := by
  conv_lhs => unfold MOgens
  exact Fin.lastCases_castSucc (motive := fun _ => MO C (n + 1)) ..

/-- `embK` sends the level's generators to the model's. -/
theorem embK_gens {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (κ : K₀ →+* C) :
    (n : ℕ) → (i : Fin (n + 1)) → embK C κ n (LvlK.gens n i) = MOgens C n i
  | 0, _ => embK_x0 C κ
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      simp only [LvlK.gens, Fin.lastCases_last]
      rw [MOgens_last]
      exact embK_t C κ n
    | cast j =>
      simp only [LvlK.gens, Fin.lastCases_castSucc]
      rw [MOgens_castSucc, embK_up, embK_gens κ n j]

/-- **The model's generators are algebraically independent over `C`**, with no regularity
assumption (they are the variables of the iterated rational function fields). -/
theorem MO_gens_indep : (n : ℕ) → AlgebraicIndependent C (MOgens C n)
  | 0 => by
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [algebraicIndependent_unique_type_iff]
    have e : (inferInstance : Algebra C (MO C 0)) = inferInstanceAs (Algebra C (RatFunc C)) :=
      Algebra.algebra_ext _ _ fun c => by
        show algC C 0 c = algebraMap C (RatFunc C) c
        rw [RatFunc.algebraMap_eq_C]; rfl
    change @Transcendental C (RatFunc C) _ _ (inferInstance : Algebra C (MO C 0)) RatFunc.X
    rw [e]
    exact RatFunc.transcendental_X
  | n + 1 => by
    let _ : Algebra (MO C n) (MO C (n + 1)) := inferInstanceAs (Algebra (MO C n) (RatFunc (MO C n)))
    have : IsScalarTower C (MO C n) (MO C (n + 1)) :=
      IsScalarTower.of_algebraMap_eq fun c => by
        change algC C (n + 1) c = algebraMap (MO C n) (RatFunc (MO C n)) (algC C n c)
        rw [RatFunc.algebraMap_eq_C]; rfl
    have hy : AlgebraicIndependent (MO C n) (fun _ : Unit => (RatFunc.X : RatFunc (MO C n))) := by
      rw [algebraicIndependent_unique_type_iff]
      exact RatFunc.transcendental_X
    have hsum := (MO_gens_indep n).sumElim_comp hy
    let f : Fin (n + 2) → Unit ⊕ Fin (n + 1) := Fin.lastCases (Sum.inl ()) Sum.inr
    have hf : Function.Injective f := by
      intro i j hij
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp_all [f, Fin.lastCases_last, Fin.lastCases_castSucc]
    have heq : Sum.elim (fun _ : Unit => (RatFunc.X : RatFunc (MO C n)))
        (algebraMap (MO C n) (MO C (n + 1)) ∘ MOgens C n) ∘ f = MOgens C (n + 1) := by
      funext i
      induction i using Fin.lastCases with
      | last => rw [MOgens_last]; simp [f]
      | cast i =>
        simp only [f, Fin.lastCases_castSucc, Function.comp_apply, Sum.elim_inr, MOgens_castSucc]
        exact congrFun (congrArg DFunLike.coe RatFunc.algebraMap_eq_C) _
    rw [← heq]
    exact hsum.comp f hf

end MOIndep

/-! ## Ring maps out of `QT k` and out of a level over `QT k` -/

/-- Ring maps out of `QT k` agreeing on the indeterminates are equal. -/
theorem QT.ringHom_ext {k : ℕ} {L : Type*} [Field L] (f g : QT k →+* L)
    (h : ∀ i, f (cvar k i) = g (cvar k i)) : f = g :=
  LvlK.ringHom_ext (K₀ := ℚ) f g
    (fun c => (eq_ratCast (f.comp (LvlK.cst k)) c).trans (eq_ratCast (g.comp (LvlK.cst k)) c).symm)
    (fun i => by rw [← cvar_eq_gens]; exact h i)

/-- **v2 (M-3). F5's structure:** a differential field `L ⊇ C` and algebraically independent
constants `γ`, with images `gen` of the tower's generators `x, t₁, …, tₙ` satisfying the tower's
equations **under `cᵢ ↦ γᵢ`**: any ring map sending `cᵢ ↦ γᵢ` and the generators to `gen` sends
`D(genⱼ)` to `gen ⱼ′`. No map on `QT k` is given (that is what S11 builds): with dependent `γ` there
may be none (`evalQT_none`). **v3 (re-review H-1):** `gen` is algebraically independent over `C`
(`gen_indep`), so with `indep` the family `γ ∪ gen` is algebraically independent over `ℚ` and the
substitution exists (S7 and the universal property of the purely transcendental levels), so `eqns`
is not vacuous. Without it, `gen := 0` satisfied every v2 field vacuously (the reviewer's `degen`,
a permanent negative control in Appendix D: `F5Model_C0_empty`). -/
structure F5Model (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (C L : Type) [Field C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (γ : Fin (k + 1) → C) where
  indep : AlgebraicIndependent ℚ γ
  gen : Fin (n + 1) → L
  gen_indep : AlgebraicIndependent C gen
  eqns : ∀ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) →
    (∀ j, σ (LvlK.gens n j) = gen j) → ∀ j, σ (T.D (LvlK.gens n j)) = (gen j)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range
  top : IntermediateField.adjoin C (Set.range gen) = ⊤

section F5Subst

variable {k n : ℕ} {T : TowerK (QT k) n} {C L : Type} [Field C] [CharZero C] [Field L]
  [Differential L] [Algebra C L] {γ : Fin (k + 1) → C}

/-- **The substitution of an `F5Model` exists and is a realization** (S11's first step): S7's
`κ : QT k →+* C` (`cᵢ ↦ γᵢ`), the model `MO C n` through `embK`, then `algHomOfIndep` into `L`
(the model's generators are independent over `C` with no regularity, `MO_gens_indep`; `L`'s by
`gen_indep`); `eqns` makes it commute with `D`. -/
theorem F5Model.exists_realizationK (M : F5Model k T C L γ) :
    ∃ R : RealizationK T C L, (∀ i, R.ρ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) ∧
      ∀ j, R.ρ (LvlK.gens n j) = M.gen j := by
  -- S7: `κ : QT k →+* C` with `cᵢ ↦ γᵢ`
  obtain ⟨κ, hκ⟩ := evalQT_exists k γ M.indep
  -- the substitution: the model, then `algHomOfIndep` into `L`
  have hx : AlgebraicIndependent C (fun j => embK C κ n (LvlK.gens n j)) := by
    simp only [embK_gens]; exact MO_gens_indep C n
  let Φ : MO C n →ₐ[C] L := algHomOfIndep hx M.gen_indep (modelK_adjoin_gens κ)
  have hΦ : ∀ j, Φ (embK C κ n (LvlK.gens n j)) = M.gen j := algHomOfIndep_apply hx M.gen_indep _
  let σ₀ : LvlK (QT k) n →+* L := Φ.toRingHom.comp (embK C κ n)
  have hcst : ∀ c, σ₀ (LvlK.cst n c) = algebraMap C L (κ c) := fun c => by
    change Φ (embK C κ n (LvlK.cst n c)) = _
    rw [embK_cst, AlgHom.commutes]
  have hc : ∀ i, σ₀ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i) := fun i => by
    rw [hcst, hκ]
  have hg : ∀ j, σ₀ (LvlK.gens n j) = M.gen j := hΦ
  -- `Φ` carries the model derivation to `L`'s
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  have hD : ∀ y, Φ (MDK C κ T y) = (Φ y)′ := fun y => by
    have h := deriv_eq_of_adjoin (modelK_adjoin_gens κ)
      Φ.toRingHom (fun y => Φ (MDK C κ T y)) (fun y => (Φ y)′)
      (fun a b => by simp only [map_add])
      (fun a b => by
        show Φ (MDK C κ T (a * b)) = Φ a * Φ (MDK C κ T b) + Φ b * Φ (MDK C κ T a)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul])
      (fun a b => by simp only [map_add])
      (fun a b => by
        show (Φ (a * b))′ = Φ a * (Φ b)′ + Φ b * (Φ a)′
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul])
      (fun c => by rw [algebraMap_MO, MDK_algC, map_zero])
      (fun c => by rw [AlgHom.commutes]; exact M.const c)
      (by
        rintro _ ⟨j, rfl⟩
        simp only
        rw [← embK_D, hΦ]
        exact M.eqns σ₀ hc hg j)
    exact congrFun h y
  -- `σ₀` is a realization over `QT k`
  let R : RealizationK T C L :=
    { ρ := σ₀, κ := κ, cst := hcst
      deriv := fun a => by
        change Φ (embK C κ n (T.D a)) = (Φ (embK C κ n a))′
        rw [embK_D, hD]
      const := M.const, constants := M.constants
      gen := by
        refine eq_top_iff.2 (M.top ▸ IntermediateField.adjoin_le_iff.mpr ?_)
        rintro _ ⟨j, rfl⟩
        exact IntermediateField.subset_adjoin C _ ⟨LvlK.gens n j, hg j⟩ }
  exact ⟨R, hc, hg⟩

/-- **The substitution is unique:** ring maps out of a level over `QT k` agreeing on the `cᵢ` and
on the generators are equal. -/
theorem F5Model.subst_unique (_M : F5Model k T C L γ) (σ τ : LvlK (QT k) n →+* L)
    (hσc : ∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i))
    (hσg : ∀ j, σ (LvlK.gens n j) = _M.gen j)
    (hτc : ∀ i, τ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i))
    (hτg : ∀ j, τ (LvlK.gens n j) = _M.gen j) : σ = τ :=
  LvlK.ringHom_ext σ τ
    (fun c => RingHom.congr_fun (QT.ringHom_ext (σ.comp (LvlK.cst n)) (τ.comp (LvlK.cst n))
      (fun i => (hσc i).trans (hτc i).symm)) c)
    (fun j => (hσg j).trans (hτg j).symm)

end F5Subst

/-- **S11 (goal, M4; v2 M-3: F5's transfer, log towers).** Over a model `M` of the tower with
algebraically independent constants `γ`, a `notElementary` over `QT k` holds: the substitution
`σ` (`cᵢ ↦ γᵢ`, generators to `M.gen`) **exists** (S7's `evalQT_exists`, extended through the
tower), and for it `σ f` has no elementary integral. **Proof (v3, re-review H-1):** S7
(`evalQT_exists`, `M.indep`) gives `κ : QT k →+* C` with `cᵢ ↦ γᵢ`; since `M.gen` is algebraically
independent over `C` (`M.gen_indep`), hence over `κ(QT k)`, the universal property of the purely
transcendental levels `QT k(x)(t₁)…(tₙ)` extends `algebraMap C L ∘ κ` to `σ` with generators to
`M.gen`, level by level (each level is a rational function field in one variable over the previous;
its generator is transcendental over the image of the previous level); `M.eqns` makes `σ`
commute with `D` on the generators, hence everywhere, and `M.const`, `M.constants`, `M.top` make
it a `RealizationK T C L`; S10a applies to it (`hP` quantifies over all `(C, L)`, H-2), and to any
other such `σ` likewise (the second conjunct). -/
theorem notElem_transfer_indep (k : ℕ) (P : RunParamsK (QT k))
    (check : {n : ℕ} → (T : TowerK (QT k) n) → TowerCheckK T)
    (hP : RunParamsK.Sound.{0} P check) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (f : LvlK (QT k) n) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (γ : Fin (k + 1) → C) (M : F5Model k T C L γ)
    (h : rischK₀ P check T f = .notElementary) :
    (∃ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) ∧
        ∀ j, σ (LvlK.gens n j) = M.gen j) ∧
      ∀ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) →
        (∀ j, σ (LvlK.gens n j) = M.gen j) → ¬ HasElementaryIntegralAnyConstants L (σ f) := by
  obtain ⟨R, hRc, hRg⟩ := M.exists_realizationK
  have hR : ¬ HasElementaryIntegralAnyConstants L (R.ρ f) := by
    have := rischK₀_sound P check hP T hT f R
    rw [h] at this
    exact this
  refine ⟨⟨R.ρ, hRc, hRg⟩, fun σ hσc hσg => ?_⟩
  rw [M.subst_unique σ R.ρ hσc hσg hRc hRg]
  exact hR

-- `hT` is kept as signed off; the proof does not need it (`RealizationK.algebraicIndependent`
-- holds on every regular tower over `K₀`).
set_option linter.unusedVariables false in
/-- **F5's bridge (goal, M4; v3.2, targeted check L-1, the lead 2026-11-18).** Every realization
`ρ` over `QT k` of a regular log tower, at algebraically independent constants (`ρ.κ (cvar k i) =
γ i`), gives an `F5Model` with `gen := ρ ∘ gens`. So S11 applies to **every** realization over
independent constants (F5's transfer as ADR 0026 states it: the consumer discharges only
`AlgebraicIndependent ℚ γ`). **Proof sketch (M4):** `indep := hγ`; `gen j := ρ.ρ (gens j)`.
`gen_indep` is the substantive step (to be named `RealizationK.gens_indep` at M4): regular `T` ⇒
`ρ ∘ gens` algebraically independent over `C`. A log generator algebraic over a differential field
with the same constants lies in it; that would give a new constant of `T` after the **descent**
from `C` to `QT k`: (1) the constants of `Frac (C ⊗_{QT k} K)` are `C`; (2) a `v` in that field
with `Dv ∈ K` can be replaced by one in `K` (trace for the algebraic part of `C`, specialization
for the transcendental part). `eqns`: a ring map out of `LvlK (QT k) n` is fixed by its values on
the `cᵢ` and the generators, so every such `σ` is `ρ.ρ`, which commutes with `D` (`ρ.deriv`).
`const`, `constants` are `ρ`'s; `top` from `ρ.gen` (`ρ`'s image is generated over `C` by the
images of the `cᵢ`, in `C`, and of the generators). `hT` (log) is used only by `gen_indep`'s
sketch, which is the log case; the exp case is S2b's. `IsAlgClosed C` is S11's own hypothesis. -/
theorem F5Model.ofRealizationK (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (ρ : RealizationK T C L) (γ : Fin (k + 1) → C)
    (hκ : ∀ i, ρ.κ (cvar k i) = γ i) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ M : F5Model k T C L γ, ∀ j, M.gen j = ρ.ρ (LvlK.gens n j) := by
  let M : F5Model k T C L γ :=
    { indep := hγ
      gen := fun j => ρ.ρ (LvlK.gens n j)
      gen_indep := ρ.algebraicIndependent hreg
      eqns := by
        intro σ hσc hσg j
        -- a ring map out of the level is fixed by the `cᵢ` and the generators: `σ = ρ.ρ`
        have hσ : σ = ρ.ρ := LvlK.ringHom_ext σ ρ.ρ
          (fun c => RingHom.congr_fun (QT.ringHom_ext (σ.comp (LvlK.cst n)) (ρ.ρ.comp (LvlK.cst n))
            (fun i => by
              change σ (LvlK.cst n (cvar k i)) = ρ.ρ (LvlK.cst n (cvar k i))
              rw [hσc, ρ.cst, hκ])) c)
          hσg
        rw [hσ]
        exact ρ.deriv _
      const := ρ.const
      constants := ρ.constants
      top := adjoin_range_comp_gensK ρ.ρ (fun c => ⟨ρ.κ c, (ρ.cst c).symm⟩) ρ.gen }
  exact ⟨M, fun _ => rfl⟩

/-- **(proved from S7, `exists_realizationK` and `F5Model.ofRealizationK`; v3.1 goal, v3.2 proved,
the lead 2026-11-18: S11's non-vacuity, item 10)** over every algebraically closed `C` of
characteristic `0` with `k + 1` algebraically independent elements `γ`, every regular log tower
over `QT k` has an `F5Model` over some `L`. S11's hypotheses are therefore satisfiable on every
regular log tower, at the same `(C, γ)` as `exists_realizationK_QT`. Over `C = ℚ̄` there is no
such `γ` (S8's `evalQT_none`), so none is claimed there. `hreg` is necessary (targeted check L-3):
on `ℚ(c)(x)(log x)(log x)` every model gives `σ` (S11's first conjunct), `σ (t₂ − t₁)` is a
constant, so in `C`, contradicting `gen_indep`. `hT` is used only through the bridge. -/
theorem exists_F5Model (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (F5Model k T C L γ) := by
  obtain ⟨κ, hκ⟩ := evalQT_exists k γ hγ
  obtain ⟨L, i1, i2, i3, ρ, hρ⟩ := exists_realizationK T hreg C κ
  obtain ⟨M, -⟩ := F5Model.ofRealizationK k T hT hreg ρ γ (fun i => hρ ▸ hκ i) hγ
  exact ⟨L, i1, i2, i3, ⟨M⟩⟩


end Risch.S2

end

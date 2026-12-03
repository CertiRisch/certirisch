import Risch.S2b.DynK
import Risch.P11b.Spec.Drvs
import Risch.P11b.Spec.DrvsTotal
import Risch.P11b.Spec.RdeFromParam
import Risch.B1.Recursion
import Risch.Const.OfQSoundK

/-!
# ADR 0051 (S2b), stage E1b-ii′: B-S5d and B-S5e, the pins at `ℚ` by kind (decision (i))

Moved verbatim from `notes/decisions/0051-draft/e1b/Draft.lean` (signed off by the lead,
2026-12-02; `hS` added by the lead's decision (i), 2026-12-03): `LIKind` and `liKind` (E1b-D13),
B-S5d `liNonLogK_ofQ` and B-S5e `rdeDynK_ofQ`, now proved.

The semantic route (no pin of `drvsOrcK` against `drvs`): with the oracle `combFamK rootFinderQ`
(correct by `b1FamK_correct` on `hS`, deciding at every level by `b1AtK_k0log`), the `K₀` side
answers (`drvsK_total_k0`, `rdeDynOrcK_ok`) and its `no` is sound (`hS`'s `LI_no` and `rdeE_no`, in a
realization from `exists_realizationK`); today's side answers and is sound in the model
(`drvs_li_total`, `drvs_li_spec`, `rdeFromParam_spec` with `b1Fam_correct`); a `sol` of either side
solves in `Lvl n`. So the kinds agree, and the RDE's solutions are equal by uniqueness at a regular exp
step (`rde_unique_of_regular_exp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open scoped Differential

/-- **E1b-D13 (review L-1). The kind of a limited-integration answer.** -/
inductive LIKind where
  | sol
  | no
  | fail
  deriving DecidableEq

/-- The kind of an `LIAnswer`. -/
def liKind {k : Type*} : LIAnswer k → LIKind
  | .sol .. => .sol
  | .no => .no
  | .fail => .fail

section Gen

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **Uniqueness of the coefficient RDE's solution at a regular exp step:** for `i ≠ 0`, two
solutions of `Dy + i·Db·y = g` are equal (else `z = y − y'` gives `i·Db = D(z⁻¹)/z⁻¹`, and `Db`
would be a radical's log-derivative, `not_radical_of_regular_expK`). -/
theorem rde_unique_of_regular_exp {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n)
    (hreg : IsRegularTowerK (T.snoc (.exp b))) (i : ℤ) (hi : i ≠ 0) (g y y' : LvlK K₀ n)
    (hy : T.D y + (i : LvlK K₀ n) * T.D b * y = g)
    (hy' : T.D y' + (i : LvlK K₀ n) * T.D b * y' = g) : y = y' := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  by_contra hne
  have hz : y - y' ≠ 0 := sub_ne_zero.mpr hne
  have hz' : T.D (y - y') = -((i : LvlK K₀ n) * T.D b * (y - y')) := by
    rw [map_sub, mul_sub]
    linear_combination hy - hy'
  apply K1.not_radical_of_regular_expK T b hreg
  refine ⟨i, (y - y')⁻¹, hi, inv_ne_zero hz, ?_⟩
  rw [Risch.Exp.OracleSpec.logDeriv_inv']
  unfold Differential.logDeriv
  change _ = -(T.D (y - y') / (y - y'))
  rw [hz', neg_div, neg_neg, mul_div_assoc, div_self hz, mul_one]

/-- A `sol` of the drivers' LimitedIntegrate over `K₀` solves (`K1.drvsK_li_sol` at `drvsOrcK`). -/
theorem drvsOrcK_li_sol (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n)
    (hreg : IsRegularTowerK T) (lc w b c : LvlK K₀ n) (qs : List (PLDQ T))
    (h : (drvsOrcK orc T).li lc w = some (.sol b c, qs)) :
    T.D c = 0 ∧ lc = T.D b + c * w :=
  K1.drvsK_li_sol (ExpOps.span K₀ K₀ (RingHom.id K₀))
    (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (fun T => Risch.PF.logTowerB T)
    (fun T lc w => limitedIntegrateXK T lc w) orc
    (fun f w b c h => limitedIntegrateXK_sol TowerK.base
      ((Risch.PF.logTowerB_iff TowerK.base).mp rfl) IsRegularTowerK.base f w b c h)
    (fun T' u hu hL hr f w b c h =>
      limitedIntegrateXK_sol (T'.snoc (.log u hu)) ((Risch.PF.logTowerB_iff T').mp hL) hr
        f w b c h)
    T hreg lc w b c qs h

end Gen

attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **B-S5d (weakened, decision 3; Q-E1b-1 (a)). `liNonLogK`'s pin at `ℚ` by kind**, on regular
non-log towers: wherever today's drivers **with B1 alone** (`drvs b1Fam`, not `combFam`, whose
`expFam` may decide where B1 does not) answer without a cited question, `liNonLogK` (with `ℚ`'s
finder) answers the same kind (`sol`, `no` or `fail`). `hS`: the run at `ℚ` is sound for every correct
oracle (the lead's decision (i), 2026-12-03; E2 discharges it). -/
theorem liNonLogK_ofQ
    (hS : ∀ orc : ElemOracleFamK ℚ, OracleCorrectAllK orc →
      (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS)
    {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (hT : Risch.PF.logTowerB T = false) (lc w : Lvl n) (a : LIAnswer (Lvl n))
    (h : (Risch.P11b.drvs Risch.B1.b1Fam T).li lc w = some (a, [])) :
    liKind (liNonLogK (K₀ := ℚ) rootFinderQ T lc w) = liKind a := by
  have hregK : IsRegularTowerK T := (isRegularTowerK_rat_iff T).mpr hreg
  have hc : OracleCorrectAllK (combFamK rootFinderQ) := b1FamK_correct rootFinderQ hS
  have hdec : ∀ j, DecidesBelowK (combFamK rootFinderQ) j := fun _ _ _ T' hreg' b α hα =>
    b1AtK_k0log rootFinderQ rootFinderQ_complete hS T' hreg' b α hα
  -- the `K₀` side answers `r ≠ fail`, citing nothing
  obtain ⟨r, hr, hrf⟩ :=
    (drvsK_total_k0 (combFamK rootFinderQ) hc n (hdec n) le_rfl T hregK).2 lc w
  have hK : liNonLogK (K₀ := ℚ) rootFinderQ T lc w = r := by
    unfold liNonLogK liNonLogOrcK
    unfold drvsOrcK at hr
    rw [hr]
  -- its `no` holds in every realization (`hS`'s `LI_no`)
  have hLIno : r = .no → ∀ (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w := by
    intro hrn
    refine (hS _ hc).LI_no T lc w hregK ?_
    show liDynOrcK (combFamK rootFinderQ) T lc w = .no
    unfold liDynOrcK
    simp only [hT, Bool.false_eq_true, ↓reduceIte]
    exact hK.trans hrn
  -- today's side answers `a ≠ fail`
  obtain ⟨a', qs, ha', haf⟩ :=
    Risch.P11b.drvs_li_total Risch.B1.b1Fam Risch.B1.b1Fam_correct T hreg lc w
  rw [h] at ha'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha')
  have hsp := Risch.P11b.drvs_li_spec (AlgebraicClosure ℚ) Risch.B1.b1Fam
    Risch.B1.b1Fam_correct T hreg lc w
  rw [h] at hsp
  rw [hK]
  cases a with
  | fail => exact absurd rfl haf
  | sol b c =>
    obtain ⟨hc0, he⟩ := hsp
    have hc0' : T.D c = 0 := hc0
    have he' : lc = T.D b + c * w := he
    cases r with
    | fail => exact absurd rfl hrf
    | sol => rfl
    | no =>
      exfalso
      obtain ⟨L, _, _, _, ρ, -⟩ :=
        exists_realizationK T hregK (AlgebraicClosure ℚ) (algebraMap ℚ (AlgebraicClosure ℚ))
      refine hLIno rfl (AlgebraicClosure ℚ) L ρ ⟨ρ.ρ b, ρ.ρ c, ?_, ?_⟩
      · rw [← ρ.deriv, hc0', map_zero]
      · rw [← ρ.deriv, he', map_add, map_mul]
  | no =>
    cases r with
    | fail => exact absurd rfl hrf
    | no => rfl
    | sol b c =>
      exfalso
      obtain ⟨hc0', he'⟩ := drvsOrcK_li_sol (combFamK rootFinderQ) T hregK lc w b c [] hr
      let C := AlgebraicClosure ℚ
      refine hsp (fun q hq => nomatch hq) ⟨emb C n b, emb C n c, ?_, ?_⟩
      · show MD C T (emb C n c) = 0
        rw [← emb_D, hc0', map_zero]
      · show emb C n lc = MD C T (emb C n b) + emb C n c * emb C n w
        rw [← emb_D, he', map_add, map_mul]

/-- **B-S5e (amended: decision 2, with `ℚ`'s finder; review M-2, against today's drivers with B1
alone, `drvs b1Fam`; review L-2, the exp step `T.snoc (.exp b)` regular, as the call).** Text and body in E1b-i; its proof needs K1
over `K₀` at `ℚ` (`rdeDynK` decides where today's does) and lands in E1b-ii (Q-E1b-2). -/
theorem rdeDynK_ofQ
    (hS : ∀ orc : ElemOracleFamK ℚ, OracleCorrectAllK orc →
      (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS)
    {n : ℕ} (T : Tower n) (b g : Lvl n) (hreg : IsRegularTower (T.snoc (.exp b)))
    (i : ℤ) (hi : i ≠ 0) :
    (∀ y, Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.b1Fam T).param ((i : Lvl n) * T.D b) g =
        .sol y → rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .sol y) ∧
    (Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.b1Fam T).param ((i : Lvl n) * T.D b) g =
        .no → rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .no) := by
  have hregK : IsRegularTowerK (T.snoc (.exp b)) := (isRegularTowerK_rat_iff _).mpr hreg
  have hregT : IsRegularTower T := hreg.of_snoc
  have hc : OracleCorrectAllK (combFamK rootFinderQ) := b1FamK_correct rootFinderQ hS
  have hdec : ∀ j, DecidesBelowK (combFamK rootFinderQ) j := fun _ _ _ T' hreg' b α hα =>
    b1AtK_k0log rootFinderQ rootFinderQ_complete hS T' hreg' b α hα
  -- the `K₀` side: never `err`, and a `sol` solves
  obtain ⟨hne, hsol⟩ := rdeDynOrcK_ok (combFamK rootFinderQ) hc (n + 1) (hdec _)
    (Nat.lt_succ_self n) T b i g hregK
  have hsol' : ∀ y, rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .sol y →
      T.D y + (i : Lvl n) * T.D b * y = g := fun y hy => by
    have := hsol y hy
    simp only [rdeCheckK, decide_eq_true_eq] at this
    exact this
  -- its `no` holds in every realization (`hS`'s `rdeE_no`)
  have hKno : rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .no →
      ¬ ∃ y : Lvl n, T.D y + (i : Lvl n) * T.D b * y = g := by
    rintro hn ⟨y, hy⟩
    obtain ⟨L, _, _, _, ρ, -⟩ := exists_realizationK T hregK.of_snoc (AlgebraicClosure ℚ)
      (algebraMap ℚ (AlgebraicClosure ℚ))
    refine (hS _ hc).rdeE_no T b i g hi hregK hn (AlgebraicClosure ℚ) L ρ ⟨ρ.ρ y, ?_⟩
    rw [← ρ.deriv, ← map_mul, ← map_add, hy]
  -- today's side, in the model
  have hsp := Risch.P11b.rdeFromParam_spec T hregT (AlgebraicClosure ℚ) _
    (Risch.P11b.drvs_spec (AlgebraicClosure ℚ) Risch.B1.b1Fam Risch.B1.b1Fam_correct T hregT).1
    ((i : Lvl n) * T.D b) g
  refine ⟨fun y hy => ?_, fun hn => ?_⟩
  · rw [hy] at hsp
    rcases hk : rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g with y' | _ | _
    · rw [rde_unique_of_regular_exp T b hregK i hi g y' y (hsol' y' hk) hsp]
    · exact absurd ⟨y, hsp⟩ (hKno hk)
    · exact absurd hk hne
  · rw [hn] at hsp
    rcases hk : rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g with y' | _ | _
    · exfalso
      have hy' := hsol' y' hk
      let C := AlgebraicClosure ℚ
      refine hsp ⟨emb C n y', ?_⟩
      show MD C T (emb C n y') + emb C n ((i : Lvl n) * T.D b) * emb C n y' = emb C n g
      rw [← emb_D, ← map_mul, ← map_add, hy']
    · rfl
    · exact absurd hk hne

end Risch.S2b.E1b


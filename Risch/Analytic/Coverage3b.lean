import Risch.Analytic.Coverage3

/-!
# ADR 0068 AC-3b: the parametric `integral` answers as antiderivative germs

Signed off by the lead (2026-12-14) as ADR 0068 §13 (decision 1: no unit-scale condition).

* D-AGK `antiGermK` (with `rootsCK`, `rootArgK`, `LogBrK`, `RootBrK`), `RealizesK`, `CertGerm`, D-IG
  `ResultE.IntGerm` (signed off).
* `antiGermK_deriv`, `certGerm_of`: a checked `TowerIntegralCertK` with any differential realization in
  `M z₀` reading constants by `κ'` (S14′ over `K₀`, `checkTowerIntegralK_sound_gen`).
* **AC-3b-S** `integrateE_integral_germ`: the realization is TB-S1/S2's in `M z₀` itself
  (`repOfS_sound`, `repOfC_specialize_full`, `repOfC_sound_κ`), **AC-3b-U**, **AC-3b-I**.
-/

open Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace Risch.Analytic.AC3

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic Risch.S2b
open Risch.Build (ExpLog)
open Risch.Roots
open scoped Differential

variable {k : ℕ}

section AGK

variable (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
  {f : LvlK K₀ n}

/-- The roots of a root sum's `R`, read by `κ'`, in `ℂ` (distinct). -/
def rootsCK (κ' : K₀ →+* ℂ) (rs : RootSumC K₀ (LvlK K₀ n)) : Finset ℂ :=
  open Classical in ((CompPoly.CPolynomial.toPoly rs.R).map κ').roots.toFinset

/-- `S_rs(α)` read through `φ`. -/
def rootArgK (φ : LvlK K₀ n →+* M z₀) (rs : RootSumC K₀ (LvlK K₀ n)) (α : ℂ) : M z₀ :=
  ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) α)

/-- **D-AGK1.** Chosen local logarithms of the certificate's log arguments. -/
def LogBrK (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f) (ℓ : LvlK K₀ n → M z₀) : Prop :=
  ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = φ cu.2

/-- **D-AGK2.** Chosen local logarithms of the root-sum terms. -/
def RootBrK (κ' : K₀ →+* ℂ) (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f)
    (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) : Prop :=
  ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgK z₀ φ rs α

/-- **D-AGK (for sign-off).** A5a's `antiGerm` for `TowerIntegralCertK`, coefficients read by `κ'`:
`φ v + Σ κ'(cᵢ)·ℓ uᵢ + Σ_rs Σ_{α} α·ρ_rs(α)`. -/
def antiGermK (κ' : K₀ →+* ℂ) (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f)
    (ℓ : LvlK K₀ n → M z₀) (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) : M z₀ :=
  φ c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ' cu.1) * ℓ cu.2).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, algebraMap ℂ (M z₀) α * ρ rs α).sum

/-- A realization of `T` in `M z₀` over `κ'`, sending `top` to `g`. -/
def RealizesK (κ' : K₀ →+* ℂ) (T : TowerK K₀ n) (top : LvlK K₀ n) (g : M z₀)
    (φ : LvlK K₀ n →+* M z₀) : Prop :=
  (∀ a, φ (T.D a) = (φ a)′) ∧ (∀ c, φ (LvlK.cst n c) = algebraMap ℂ (M z₀) (κ' c)) ∧ φ top = g

/-- The certificate's germ claim: some realization sends `top` to `g`, and for every choice of local
branches the antiderivative germ differentiates to `g`. -/
def CertGerm (κ' : K₀ →+* ℂ) (T : TowerK K₀ n) (top : LvlK K₀ n) (c : TowerIntegralCertK T top)
    (g : M z₀) : Prop :=
  ∃ φ : LvlK K₀ n →+* M z₀, RealizesK z₀ κ' T top g φ ∧
    ∀ ℓ ρ, LogBrK z₀ φ c ℓ → RootBrK z₀ κ' φ c ρ → (antiGermK z₀ κ' φ c ℓ ρ)′ = g

end AGK

/-- **D-IG (for sign-off).** What an `integral` answer claims as germs at `z₀`: `viaP`, `ranAbs`
read by `κ`; `ranGen` by some `κ'` extending `κ`; every other answer claims nothing here. -/
def _root_.Risch.S2b.ResultE.IntGerm {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* ℂ) (z₀ : ℂ)
    (S : ExpLog (M z₀)) : ResultE rep e₀ → Prop
  | .viaP _ o _ (.integral c _) =>
    CertGerm z₀ κ o.T o.top c (e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
  | .ranAbs _ _ _ T₀ top₀ _ (.integral c _) =>
    CertGerm z₀ κ T₀ top₀ c (e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
  | .ranGen _ o _ _ (.integral c _) =>
    ∃ κ' : FQ (k + nEL e₀) →+* ℂ, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
      CertGerm z₀ κ' o.T o.top c (e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
  | _ => True


section AGKproofs

variable (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
  {f : LvlK K₀ n}

instance : CharZero (M z₀) := charZero_of_injective_algebraMap (algebraMap ℂ (M z₀)).injective

/-- **The derivative of the antiderivative germ**, for any `φ` and chosen branches. -/
theorem antiGermK_deriv (κ' : K₀ →+* ℂ) (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f)
    (ℓ : LvlK K₀ n → M z₀) (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) (hℓ : LogBrK z₀ φ c ℓ)
    (hρ : RootBrK z₀ κ' φ c ρ) :
    (antiGermK z₀ κ' φ c ℓ ρ)′ = (φ c.v)′ +
      (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ' cu.1) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
        algebraMap ℂ (M z₀) α * Differential.logDeriv (rootArgK z₀ φ rs α)).sum := by
  rw [antiGermK, map_add, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 2
  · congr 1
    refine List.map_congr_left fun cu hcu => ?_
    obtain ⟨hA, hE⟩ := hℓ cu hcu
    simp only [Function.comp_apply, Derivation.leibniz, const_deriv, smul_eq_mul, mul_zero, add_zero]
    rw [← hE, logDeriv_expAn z₀ hA, mul_comm]
  · refine List.map_congr_left fun rs hrs => ?_
    simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    obtain ⟨hA, hE⟩ := hρ rs hrs α hα
    rw [Derivation.leibniz, const_deriv, smul_zero, add_zero, smul_eq_mul, ← hE,
      logDeriv_expAn z₀ hA, mul_comm]

/-- A checked certificate and a realization sending `top` to `g` give the certificate's germ claim. -/
theorem certGerm_of (κ' : K₀ →+* ℂ) (top : LvlK K₀ n) (c : TowerIntegralCertK T top)
    (hc : checkTowerIntegralK T top c = true) (g : M z₀) (φ : LvlK K₀ n →+* M z₀)
    (hφ : RealizesK z₀ κ' T top g φ) : CertGerm z₀ κ' T top c g := by
  classical
  refine ⟨φ, hφ, fun ℓ ρ hℓ hρ => ?_⟩
  obtain ⟨hD, hcst, htop⟩ := hφ
  rw [antiGermK_deriv z₀ κ' φ c ℓ ρ hℓ hρ, ← htop,
    checkTowerIntegralK_sound_gen (C := ℂ) c hc κ' φ hD hcst (const_deriv z₀)]
  congr 2
  congr 1
  refine List.map_congr_left fun cu _ => ?_
  rw [hcst]

end AGKproofs

/-- **AC-3b-S.** Given its hypothesis in a structure on `M z₀`, an `integral` answer of `integrateE`
(any parameters) is an antiderivative germ for some realization sending the integrand to `e₀`'s germ
(TB-S1/S2's realization in `M z₀` itself: no values-field restriction, so no unit-scale condition). -/
theorem integrateE_integral_germ (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e₀.Defined ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
    (hyp : (integrateE P rel zr pp kummer B rep e₀).Hyp κ S) :
    (integrateE P rel zr pp kummer B rep e₀).IntGerm κ z₀ S := by
  have ho := integrateE_origin P rel zr pp kummer B rep e₀
  revert hyp ho
  generalize integrateE P rel zr pp kummer B rep e₀ = res
  intro hyp ho
  have hσc : ∀ c, (((algebraMap ℂ (M z₀)).comp κ) c)′ = 0 := fun c => const_deriv z₀ _
  set ι := (cfFQ rep k (nEL e₀)).ι
  cases res with
  | viaP c o h r =>
    cases r with
    | integral cert hc =>
      obtain ⟨-, -, hrep⟩ := repOfS_sound (L := M z₀) e₀ c o h
      obtain ⟨φ, hφ, htop⟩ := hrep _ hσc S (X z₀) (X_deriv z₀) hdef
      exact certGerm_of z₀ κ o.top cert hc _ φ ⟨hφ.1, hφ.2.2.1, htop⟩
    | _ => trivial
  | ranAbs c o h T₀ top₀ hd r =>
    cases r with
    | integral cert hc =>
      obtain ⟨hLD, s, hs, hA⟩ := hyp
      obtain ⟨-, ρ, hD, -, hcst, htop, -⟩ := repOfC_specialize_full ι (liftHom k (nEL e₀)) rfl (nEL e₀)
        (cfFQ rep k (nEL e₀)).σ e₀ c o h T₀ top₀ hd ho κ (const_deriv z₀) S (X z₀) (X_deriv z₀) hLD s hs
        hA hdef
      exact certGerm_of z₀ κ top₀ cert hc _ ρ ⟨hD, hcst, htop⟩
    | _ => trivial
  | ranGen c o h hd r =>
    cases r with
    | integral cert hc =>
      obtain ⟨κ', hκι, hLC, hA⟩ := hyp
      obtain ⟨-, -, hmain⟩ := repOfC_sound_κ (C := ℂ) (L := M z₀) ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC ι) c o h hd ho
      have hcomp : ((algebraMap ℂ (M z₀)).comp κ').comp (liftHom k (nEL e₀)) =
          (algebraMap ℂ (M z₀)).comp κ :=
        RingHom.ext fun c₀ => by
          simp only [RingHom.comp_apply]; rw [show liftHom k (nEL e₀) c₀ = ι c₀ from rfl, hκι]
      have hdef' : (e₀.mapC ι).Defined ((algebraMap ℂ (M z₀)).comp κ') S (X z₀) := by
        rw [show ι = ⇑(liftHom k (nEL e₀)) from rfl, Risch.TB.ExprK.defined_mapC, hcomp]; exact hdef
      obtain ⟨φ, hrep, htop⟩ := hmain κ' (fun c => const_deriv z₀ _) S (X z₀) (X_deriv z₀) hA hLC hdef'
      have hev : (e₀.mapC ι).eval ((algebraMap ℂ (M z₀)).comp κ') S (X z₀) =
          e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀) := by
        rw [show ι = ⇑(liftHom k (nEL e₀)) from rfl, Risch.TB.ExprK.eval_mapC, hcomp]
      exact ⟨κ', hκι, certGerm_of z₀ κ' o.top cert hc _ φ ⟨hrep.1, hrep.2.2.1, htop.trans hev⟩⟩
    | _ => trivial
  | ranAbsW => exact ho.elim
  | ranGenW => exact ho.elim
  | ranRel => trivial
  | refused => trivial

/-- **AC-3b-U.** Unconditional on `viaP`/`ranAbs` answers in scope at real parameter values. -/
theorem runE_integral_germ_U (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .viaP .. | .ranAbs .. => True
      | _ => False)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))) :
    (runE (towerBuilderFQ k) rep true e₀).IntGerm κ (r : ℂ) (cS r) := by
  have key : ∀ res : ResultE rep e₀, (match res with
      | .viaP .. | .ranAbs .. => True
      | _ => False) → (match res with
      | .viaP .. | .ranAbs .. | .ranAbsW .. => True
      | .ranGen .. | .ranGenW .. | .ranRel .. => False
      | .refused _ => True) := by
    intro res; cases res <;> simp
  exact integrateE_integral_germ _ _ _ _ _ _ rep e₀ κ _ (cS r) hdef
    (hyp_real _ relDyn zrDyn ptDyn (towerBuilderFQ k) rep e₀ hs κ r hκ hdef (key _ hcase))

/-- **AC-3b-I.** Under ledger independence, `ranGen` too. -/
theorem runE_integral_germ_I (rep : FQRep) (e₀ : ExprK (FQ k))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .ranRel .. => False
      | _ => True)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r) :
    (runE (towerBuilderFQ k) rep true e₀).IntGerm κ (r : ℂ) (cS r) := by
  exact integrateE_integral_germ _ _ _ _ _ _ rep e₀ κ _ (cS r) hdef
    (hyp_real_indep rep e₀ hw κ r hκ hdef hi hcase)

end Risch.Analytic.AC3

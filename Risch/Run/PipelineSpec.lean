import Risch.Run.Pipeline

/-!
# The pipeline is sound (ADR 0005 P10b; row 7 on `Lvl`, one level)

`pipeline_spec`: an answer the pipeline returns, mapped to any model `k(t)` along a differential
`φ : K →+* k` (then `ψ = ratFuncMap φ ∘ toRF` on `Frac K`), passes `Check` and **spans**, provided
the level-below oracle's answers (mapped) span. The proof goes as follows:
- `Check` comes from the executable `ansCheckX` and `check_map_iff` (A17);
- `Spans` comes from `chain_hsound` on the model chain built from the checked witnesses, through
  A1–A19.

`paramAns_spec` (the induction on the tower) instantiates it.
-/

namespace Risch.Run

open Polynomial Risch.Rde CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

section Helpers

variable {K : Type} [Field K] [DecidableEq K] {k : Type*} [Field k]

/-- The map `Frac K → k(t)`. -/
noncomputable def psiF (φ : K →+* k) : Frac K →+* RatFunc k := (ratFuncMap φ).comp Frac.toRFHom

theorem psiF_apply (φ : K →+* k) (a : Frac K) : psiF φ a = rm φ a.1 := rfl

theorem psiF_C (φ : K →+* k) (x : K) : psiF φ (Frac.C x) = algebraMap k (RatFunc k) (φ x) := by
  change ratFuncMap φ (Frac.toRF (Frac.C x)) = _
  rw [Frac.toRF_C, ratFuncMap_C, RatFunc.algebraMap_eq_C]

theorem psiF_mk (φ : K →+* k) (f : RatFn K) : psiF φ (Frac.mk f) = rm φ f := by
  change ratFuncMap φ (Frac.toRF (Frac.mk f)) = _
  rw [Frac.toRF_mk]; rfl

theorem psiF_deriv [Differential K] [Differential k] (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′)
    (η₀ : K) (a : Frac K) :
    psiF φ (Frac.derivation (CPolynomial.C η₀) a) =
      monomialDerivation (RatFunc.C (φ η₀)) (psiF φ a) := by
  change ratFuncMap φ (Frac.toRF (Frac.derivation _ a)) = _
  erw [Frac.toRF_derivation]
  rw [ratFuncMap_monomialDeriv _ hD, Frac.tpRF_C, ratFuncMap_C]
  rfl

variable [DecidableEq k]

theorem polyRowsX_map (φ : K →+* k) {m : ℕ} (v : Fin m → Poly K) :
    (polyRowsX v).map (fun w j => φ (w j)) = polyRows (fun i => pm φ (v i)) := by
  simp only [polyRowsX, polyRows, List.map_map, natDegree_pm]
  refine List.map_congr_left fun j _ => ?_
  funext i
  simp [coeff_pm]

end Helpers

section ChainCheck

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

/-- The model chain of a run (the quotients rescaled, review M-3). -/
noncomputable def PipeData.toModel (φ : K →+* k) {m : ℕ} (D : PipeData K m) (S : LStateX K m)
    (qe' qd' : Fin m → k[X]) : ChainEv k m :=
  ⟨{ D.nd.toModel φ with qe := qe' }, pm φ D.d, qd', fun i => pm φ (D.q i),
    fun i => pm φ (D.r i), D.steps.map (ChainStepX.toModel φ), D.μ, D.nB, (S.toModel φ).toOut⟩

/-- **The executable checks give the model chain's `Check`** (A1–A18′). -/
theorem pipe_chainCheck (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M))
    (horacle : ∀ M (y : Fin M → K) a, oracle M y = some a →
      (ParamRdeAns.map φ a).Spans 0 (fun l => φ (y l)))
    {m : ℕ} (gr : Fin m → RatFn K) (D : PipeData K m) (S : LStateX K m)
    (hS : liouRunX η₀ oracle (D.nB + 1) (liouInitX (D.fin η₀ gr).2.2 D.nB) = some S)
    (hc : pipeChecks η₀ gr D.nd D.d D.qd D.q D.r D.steps D.μ D.nB = true) :
    ∃ qe' qd', (D.toModel φ S qe' qd').Check (φ η₀) (fun i => rm φ (gr i)) (oracleL φ oracle) := by
  unfold pipeChecks at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hnd, hlc⟩, hμ⟩, hnB⟩, hsteps⟩, ha1⟩, hb0⟩ := hc
  obtain ⟨qe', hqe'⟩ := ParamNormalDenomEvX.checkLI_map φ hD _ gr D.nd hnd
  obtain ⟨qd', hd0, hqd, hdiv, hr⟩ := linConsCheckX_map φ D.d _ D.qd D.q D.r hlc
  obtain ⟨hnx1, hnx2, hnx3⟩ := ndNextX_agree φ hD (CPolynomial.C η₀) D.nd gr
  have hpmC : pm φ (CPolynomial.C η₀) = C (φ η₀) := pm_C φ η₀
  rw [hpmC] at hqe' hnx2
  have hg₁ : ∀ i, (D.toModel φ S qe' qd').g₁ (fun i => rm φ (gr i)) i =
      rm φ ((ndNextX (CPolynomial.C η₀) D.nd gr).2.2 i) := fun i => by
    rw [hnx3 i]; rfl
  have hfin := stepsEndX_agree φ (CPolynomial.C η₀) hD D.steps (ndNextX (CPolynomial.C η₀) D.nd gr).1
    (ndNextX (CPolynomial.C η₀) D.nd gr).2.1 D.q
  rw [hpmC, hnx1, hnx2] at hfin
  have hok := stepsOkX_map φ (CPolynomial.C η₀) hD D.steps _ _ D.q hsteps
  rw [hpmC, hnx1, hnx2] at hok
  have hdrop := stepsDropX_agree φ D.steps (ndNextX (CPolynomial.C η₀) D.nd gr).1
  rw [hnx1] at hdrop
  -- the Liouvillian stage
  have hinit := liouInitX_agree (L := k) φ hD (D.fin η₀ gr).2.2 D.nB
  have hrun := liouRunX_agree φ hD η₀ oracle (D.nB + 1) _ S hS
  have hq := liouQueriesX_agree φ hD η₀ oracle (D.nB + 1) _ S hS
  rw [hinit] at hrun hq
  have hqfin : (fun i => pm φ ((D.fin η₀ gr).2.2 i)) =
      (stepsEnd (C (φ η₀)) (D.steps.map (ChainStepX.toModel φ)) (pm φ D.nd.sd.dn * pm φ D.nd.h)
        (-(pm φ D.nd.sd.dn * Differential.implicitDeriv (C (φ η₀)) (pm φ D.nd.h)))
        fun i => pm φ (D.q i)).2.2 := by
    rw [hfin]; rfl
  rw [hqfin] at hrun hq
  refine ⟨qe', qd', ?_⟩
  unfold ChainEv.Check
  simp only [PipeData.toModel, ParamNormalDenomEvX.toModel, SplitEvX.toModel] at hg₁ ⊢
  refine ⟨hqe', hd0, fun i => by rw [hg₁]; exact hqd i, fun i => by rw [hg₁]; exact hdiv i,
    hr, ?_, ?_, hok, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hg₁] at hi ⊢
    rw [hμ]
    exact (limIntBoundX_agree φ D.nd.h _).1 i hi
  · rw [hdrop, hnB]
    exact congrArg (· + max 0 (1 - D.μ) - (stepsDropX D.steps _ : ℤ))
      (congrArg Nat.cast (natDegree_pm φ D.nd.h).symm)
  · rw [hfin]; exact (congrArg (pm φ) ha1).trans (pm_one φ)
  · rw [hfin]; exact (congrArg (pm φ) hb0).trans (pm_zero φ)
  · unfold paramLiouvillian
    rw [hrun]
  · intro x hx
    unfold paramLiouvillianQueries at hx
    rw [hq.1] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, ha, -⟩ := hq.2 y hy
    show (oracleL φ oracle y.1 fun l => φ (y.2 l)).Spans 0 fun l => φ (y.2 l)
    rw [oracleL_spec φ oracle y.2 a ha]
    exact horacle y.1 y.2 a ha

/-- **F-1 agreement:** the mapped executable `consRowsX` are the model's `consRows`
(`constantSystemArr_eq`, `constantSystem_map`). -/
theorem consRowsX_map (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ} (D : PipeData K m)
    (S : LStateX K m) (qe' qd' : Fin m → k[X]) :
    (consRowsX D.r D.steps).map (fun w j => φ (w j)) = (D.toModel φ S qe' qd').consRows := by
  set raw := (polyRowsX D.r) ++ (stepsConsX D.steps).flatMap polyRowsX
  have hrows : consRowsX D.r D.steps =
      (Risch.Linear.constantSystem (raw.map fun v => (v, (0 : K)))).map Prod.fst := by
    have := Risch.Linear.constantSystemArr_eq m (raw.map fun v => (Array.ofFn v, (0 : K)))
    rw [List.map_map] at this
    simp only [Function.comp_def, Risch.Linear.Arr.toVec_ofFn] at this
    unfold consRowsX
    rw [← this, List.map_map]
    rfl
  have hraw : (raw.map fun v => (v, (0 : K))).map (fun e => (fun j => φ (e.1 j), φ e.2)) =
      (D.toModel φ S qe' qd').rawConsRows.map fun v => (v, (0 : k)) := by
    simp only [raw, ChainEv.rawConsRows, PipeData.toModel, List.map_map, List.map_append,
      List.map_flatMap]
    rw [← polyRowsX_map, stepsConsX_agree, List.flatMap_map]
    simp only [List.map_map, Function.comp_def, map_zero]
    congr 1
    refine List.flatMap_congr fun v _ => ?_
    rw [← polyRowsX_map, List.map_map]
    rfl
  have hcs := @constantSystem_map K _ k _ _ _ _ (fun a b => Classical.propDecidable (a = b)) φ hD _
    (raw.map fun v => (v, (0 : K)))
  rw [hraw] at hcs
  rw [hrows, List.map_map]
  unfold ChainEv.consRows
  convert congrArg (List.map Prod.fst) hcs using 1
  rw [List.map_map]
  rfl

/-- Each mapped executable inner row is a row of the model chain. -/
theorem innerRowsX_mem (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ} (D : PipeData K m)
    (S : LStateX K m) (qe' qd' : Fin m → k[X]) (w : Fin (m + S.M) → K)
    (hw : w ∈ innerRowsX S D.r D.steps) :
    (fun j => φ (w j)) ∈ (D.toModel φ S qe' qd').rows := by
  have hpad : ∀ u : Fin m → K, (fun j => φ (Fin.append u (0 : Fin S.M → K) j)) =
      Fin.append (fun i => φ (u i)) (0 : Fin S.M → k) := fun u => by
    funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  unfold innerRowsX at hw
  have hcons := consRowsX_map φ hD D S qe' qd'
  simp only [ChainEv.rows, PipeData.toModel] at hcons ⊢
  refine List.mem_append.mpr ?_
  rcases List.mem_append.mp hw with hw | hw
  · left
    rw [← toOut_rows_agree]
    exact List.mem_map_of_mem hw
  · right
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    refine List.mem_map.mpr ⟨fun i => φ (u i), ?_, (hpad u).symm⟩
    rw [← hcons]
    exact List.mem_map_of_mem (f := fun w j => φ (w j)) hu

end ChainCheck

section Spec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

theorem pipeline_spec (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hη₀ : ∀ v : k, v′ ≠ φ η₀) (hnc : ModelNoNewConstants (C (φ η₀)))
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M))
    (horacle : ∀ M (y : Fin M → K) a, oracle M y = some a →
      (ParamRdeAns.map φ a).Spans 0 (fun l => φ (y l)))
    {m : ℕ} (g : Fin m → Frac K) (ans : ParamRdeAns (Frac K) m)
    (h : pipeline η₀ oracle g = some ans) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
    (ParamRdeAns.map (psiF φ) ans).Check 0 (fun i => psiF φ (g i)) ∧
      (ParamRdeAns.map (psiF φ) ans).Spans 0 (fun i => psiF φ (g i)) := by
  let : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  let : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  obtain ⟨S, hh, W, hS, hans_eq, hc, hans⟩ := pipeline_eq_some η₀ oracle g ans h
  have hψD : ∀ a : Frac K, psiF φ (a′) = (psiF φ a)′ := fun a => psiF_deriv φ hD η₀ a
  have hcheck : (ParamRdeAns.map (psiF φ) ans).Check 0 (fun i => psiF φ (g i)) := by
    have := (ParamRdeAns.check_map_iff (psiF φ) hψD 0 g ans).mpr ((ansCheckX_iff _ _ _).mp hans)
    rwa [map_zero] at this
  refine ⟨hcheck, ?_⟩
  subst hans_eq
  obtain ⟨qe', qd', hev⟩ := pipe_chainCheck φ hD η₀ oracle horacle _ _ S hS hc
  have HS := chain_hsound (φ η₀) hη₀ hnc (fun i => rm φ ((g i).1)) (oracleL φ oracle) _ hev
  rw [RatFunc.algebraMap_C] at HS
  intro c y hc hy
  have hy' : y′ + 0 * y = ∑ i, c i * rm φ (g i).1 := hy
  obtain ⟨⟨c', dd⟩, ⟨-, hdd, hrows⟩, hT⟩ := (HS (c, y)).mp ⟨hc, hy'⟩
  simp only [Prod.mk.injEq] at hT
  obtain ⟨rfl, rfl⟩ := hT
  let dd' : Fin S.M → RatFunc k := fun j => dd j
  have hdd' : ∀ j, (dd' j)′ = 0 := hdd
  refine ⟨Fin.append c' dd', fun j => ?_, fun l => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hc i
    · rw [Fin.append_right]; exact hdd' i
  · show ∑ j, psiF φ (Frac.C ((ansRowsX S _ _).get l j)) * _ = 0
    simp only [psiF_C]
    have hv := List.get_mem (ansRowsX S (pipeData η₀ fun i => (g i).1).r
      (pipeData η₀ fun i => (g i).1).steps) l
    generalize (ansRowsX S (pipeData η₀ fun i => (g i).1).r
      (pipeData η₀ fun i => (g i).1).steps).get l = v at hv ⊢
    unfold ansRowsX at hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, Pi.single_apply]
      erw [Fin.append_left, Fin.append_right, Fin.append_left]
      ring
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have := hrows _ (innerRowsX_mem φ hD _ S qe' qd' w hw)
      rw [Fin.sum_univ_add] at this
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right] at this ⊢
      refine Eq.trans ?_ this
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by erw [Fin.append_left]; rfl
      · simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
        exact Finset.sum_congr rfl fun x _ => by erw [Fin.append_right, Fin.append_right]; rfl
  · obtain ⟨hnx1, hnx2, -⟩ := ndNextX_agree φ hD (CPolynomial.C η₀) (pipeData η₀ fun i => (g i).1).nd
      (fun i => (g i).1)
    have hback := stepsBackX_agree φ (CPolynomial.C η₀) hD (pipeData η₀ fun i => (g i).1).steps
      (ndNextX (CPolynomial.C η₀) (pipeData η₀ fun i => (g i).1).nd fun i => (g i).1).1
      (ndNextX (CPolynomial.C η₀) (pipeData η₀ fun i => (g i).1).nd fun i => (g i).1).2.1
      (pipeData η₀ fun i => (g i).1).q
    rw [pm_C, hnx1, hnx2, pm_C] at hback
    show _ = ∑ j, Fin.append c' dd' j * psiF φ (basisX η₀ _ _ S hh j)
    unfold ChainEv.back
    simp only [PipeData.toModel, ParamNormalDenomEvX.toModel, SplitEvX.toModel]
    rw [hback, Fin.sum_univ_add]
    simp only [basisX, Fin.append_left, Fin.append_right, psiF_mk, rm_eq, add_div,
      Finset.sum_div, PipeData.back]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_div_assoc]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc, pm_mul]
      rfl

end Spec

end Risch.Run

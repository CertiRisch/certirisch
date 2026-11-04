import Risch.Run.PipeTotal
import Risch.Run.PipelineSpec
import Risch.Rde.ExistsW

/-!
# The pipeline always answers on honest data (ADR 0005 P10c, row 1)

* `innerRowsX_map`, `ansRowsX_map`: the executable rows, mapped, **are** the model chain's rows.
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

/-- **The executable inner rows, mapped, are the model chain's rows.** -/
theorem innerRowsX_map (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ} (D : PipeData K m)
    (S : LStateX K m) (qe' qd' : Fin m → k[X]) :
    (innerRowsX S D.r D.steps).map (fun w j => φ (w j)) = (D.toModel φ S qe' qd').rows := by
  have hcons := consRowsX_map φ hD D S qe' qd'
  unfold innerRowsX
  simp only [ChainEv.rows, PipeData.toModel] at hcons ⊢
  rw [List.map_append, toOut_rows_agree, ← hcons, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Function.comp_apply]; erw [Fin.append_left, Fin.append_left]
  · simp only [Function.comp_apply]; erw [Fin.append_right, Fin.append_right]; simp; rfl

/-- Mapping commutes with the re-encoding of a row (generic in `M`). -/
theorem reenc_map (φ : K →+* k) {m M : ℕ} (L : List (Fin (m + M) → K)) :
    (L.map fun v => Fin.append (fun i => v (Fin.castAdd M i))
      (Fin.append (0 : Fin m → K) (fun j => v (Fin.natAdd m j)))).map (fun w j => φ (w j)) =
    (L.map fun w j => φ (w j)).map fun v => Fin.append (fun i => v (Fin.castAdd M i))
      (Fin.append (0 : Fin m → k) (fun j => v (Fin.natAdd m j))) := by
  simp only [List.map_map]
  refine List.map_congr_left fun u _ => ?_
  funext j
  simp only [Function.comp_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp [Fin.append_left]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) b <;> simp [Fin.append_left, Fin.append_right]

/-- The link rows, mapped (generic). -/
theorem linkAns_map (φ : K →+* k) (m M : ℕ) :
    ((List.finRange m).map (fun i => Fin.append (-(Pi.single i (1 : K)))
      (Fin.append (Pi.single i 1) (0 : Fin M → K)))).map (fun w j => φ (w j)) =
    (List.finRange m).map (fun i => Fin.append (-(Pi.single i (1 : k)))
      (Fin.append (Pi.single i 1) (0 : Fin M → k))) := by
  simp only [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  funext j
  simp only [Function.comp_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · by_cases h : a = i <;> simp [Fin.append_left, Pi.single_apply, h]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) b
    · by_cases h : a = i <;> simp [Fin.append_left, Fin.append_right, Pi.single_apply, h]
    · simp [Fin.append_right]

/-- **The executable answer rows, mapped, are the model chain's answer rows.** -/
theorem ansRowsX_map (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ} (D : PipeData K m)
    (S : LStateX K m) (qe' qd' : Fin m → k[X]) :
    (ansRowsX S D.r D.steps).map (fun w j => φ (w j)) = (D.toModel φ S qe' qd').ansRows := by
  have hin := innerRowsX_map φ hD D S qe' qd'
  unfold ansRowsX ChainEv.ansRows
  rw [List.map_append, linkAns_map, reenc_map, hin]
  rfl

/-- **The executable basis, mapped, is the model chain's basis.** -/
theorem basisX_map (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) {m : ℕ} (D : PipeData K m)
    (gr : Fin m → RatFn K) (S : LStateX K m) (hh : D.nd.h ≠ 0) (qe' qd' : Fin m → k[X])
    (j : Fin (m + S.M)) :
    psiF φ (basisX η₀ D gr S hh j) = (D.toModel φ S qe' qd').basis (φ η₀) j := by
  obtain ⟨hnx1, hnx2, -⟩ := ndNextX_agree φ hD (CompPoly.CPolynomial.C η₀) D.nd gr
  have hback := stepsBackX_agree φ (CompPoly.CPolynomial.C η₀) hD D.steps
    (ndNextX (CompPoly.CPolynomial.C η₀) D.nd gr).1 (ndNextX (CompPoly.CPolynomial.C η₀) D.nd gr).2.1
    D.q
  rw [pm_C, hnx1, hnx2, pm_C] at hback
  unfold ChainEv.basis ChainEv.back
  simp only [PipeData.toModel, ParamNormalDenomEvX.toModel, SplitEvX.toModel]
  rw [hback]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [basisX, Fin.append_left, psiF_mk, rm_eq]; erw [Fin.append_left]; rfl
  · simp only [basisX, Fin.append_right, psiF_mk, rm_eq, pm_mul]; erw [Fin.append_right]; rfl

/-- **The model chain's answer rows are constant**, given constant output rows. -/
theorem ChainEv.ansRows_const {m : ℕ} (ev : ChainEv k m) (ho : ∀ l j, (ev.o.A l j)′ = 0) :
    ∀ v ∈ ev.ansRows, ∀ j, (v j)′ = 0 := by
  have hrows : ∀ v ∈ ev.rows, ∀ j, (v j)′ = 0 := by
    intro v hv j
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hv
      exact ho l j
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · rw [Fin.append_left]; exact ev.consRows_const u hu a
      · rw [Fin.append_right]; simp
  intro v hv j
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · rw [Fin.append_left, Pi.neg_apply, map_neg, neg_eq_zero, Pi.single_apply]
      split_ifs <;> simp
    · rw [Fin.append_right]
      refine Fin.addCases (fun a => ?_) (fun c => ?_) b
      · rw [Fin.append_left, Pi.single_apply]; split_ifs <;> simp
      · rw [Fin.append_right]; simp
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · rw [Fin.append_left]; exact hrows u hu _
    · rw [Fin.append_right]
      refine Fin.addCases (fun a => ?_) (fun c => ?_) b
      · rw [Fin.append_left]; simp
      · rw [Fin.append_right]; exact hrows u hu _

/-- **The pipeline always answers** (primitive case): for an oracle that always answers with
checked, spanning answers, and a model without new constants in which `η₀` is not a
derivative, `pipeline` returns `some` for every `g`. -/
theorem pipeline_isSome [ToRat K] (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hη₀ : ∀ v : k, v′ ≠ φ η₀) (hnc : ModelNoNewConstants (C (φ η₀)))
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M))
    (hsome : ∀ M (y : Fin M → K), ∃ a, oracle M y = some a ∧ ansCheckX 0 y a = true)
    (horacle : ∀ M (y : Fin M → K) a, oracle M y = some a →
      (ParamRdeAns.map φ a).Spans 0 (fun l => φ (y l)))
    {m : ℕ} (g : Fin m → Frac K) : (pipeline η₀ oracle g).isSome := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  set gr : Fin m → RatFn K := fun i => (g i).1
  set D := pipeData η₀ gr
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp
    (liouRunX_isSome η₀ oracle hsome (D.nB + 1) (liouInitX (D.fin η₀ gr).2.2 D.nB))
  have hc := pipeData_checks φ hD η₀ hnc gr
  have hhm : D.nd.h.leadingCoeff = 1 := by
    have := ndWit_checkLI φ hD η₀ hnc gr
    simp only [ParamNormalDenomEvX.checkLI, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hh : D.nd.h ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.leadingCoeff_zero] at hhm
    exact zero_ne_one hhm
  obtain ⟨qe', qd', hev⟩ := pipe_chainCheck φ hD η₀ oracle horacle gr D S hS hc
  set ev := D.toModel φ S qe' qd'
  have hψD : ∀ a : Frac K, psiF φ (a′) = (psiF φ a)′ := fun a => psiF_deriv φ hD η₀ a
  have hψinj := (psiF φ).injective
  set rows := ansRowsX S D.r D.steps
  set A : Matrix (Fin rows.length) (Fin (m + (m + S.M))) (Frac K) :=
    fun l j => Frac.C (rows.get l j)
  set vec : Fin (m + (m + S.M)) → Frac K :=
    Fin.addCases (fun i => -g i) (fun j => (basisX η₀ D gr S hh j)′)
  -- the model rows are constant, hence so are the executable ones
  have hoconst : ∀ l j, (ev.o.A l j)′ = 0 := by
    have h1 := paramLiouvillian_rowsConst (φ η₀) (stepsEnd (C (φ η₀)) ev.steps
      (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (Differential.implicitDeriv (C (φ η₀))) ev.nd.h))
      ev.q).2.2 ev.nB (oracleL φ oracle)
    rw [hev.2.2.2.2.2.2.2.2.2.2.1] at h1
    exact h1
  have hmap := ansRowsX_map φ hD D S qe' qd'
  have hrowconst : ∀ l j, (rows.get l j)′ = 0 := fun l j => by
    have hv : (fun j => φ (rows.get l j)) ∈ ev.ansRows := by
      rw [← hmap]; exact List.mem_map_of_mem (List.get_mem _ _)
    have := ChainEv.ansRows_const ev hoconst _ hv j
    rw [← hD] at this
    exact (map_eq_zero_iff φ φ.injective).mp this
  have hA : ∀ l j, (A l j)′ = 0 := fun l j => by
    show Frac.derivation _ (Frac.C _) = 0
    rw [Frac.derivation_C, hrowconst, map_zero]
  -- `hvec` over `Frac K`, from `chain_hvec` in the model
  have hvec : ∀ x : Fin (m + (m + S.M)) → Frac K, IsConstVec x →
      (∀ l, ∑ j, A l j * x j = 0) → ∑ j, vec j * x j = 0 := by
    intro x hx hrows
    have H := chain_hvec (φ η₀) hη₀ (fun i => rm φ (gr i)) (oracleL φ oracle) ev hev
      (fun j => psiF φ (x j)) (fun j => by show (psiF φ (x j))′ = 0; rw [← hψD, hx j, map_zero])
      (fun v hv => by
        rw [← hmap] at hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨l, rfl⟩ := List.get_of_mem hw
        have := congrArg (psiF φ) (hrows l)
        rw [map_sum, map_zero] at this
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => by rw [map_mul, psiF_C])
    apply hψinj
    rw [map_sum, map_zero, ← H]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [vec, Fin.addCases_left, map_neg]; erw [Fin.addCases_left]; rfl
    · simp only [vec, Fin.addCases_right]; erw [Fin.addCases_right]
      rw [hψD, basisX_map φ hD η₀ D gr S hh qe' qd']; rfl
  obtain ⟨W, hW⟩ := Risch.Rde.findW_inl A hA vec hvec
  have hWspec := Risch.Rde.findW_spec A vec
  rw [hW] at hWspec
  -- the selecting solve agrees
  have hsel := (Risch.Linear.solveSel_eq (Rat.castHom (Frac K)) ToRat.toRat? (m + (m + S.M))
    rows.length (Risch.Linear.Arr.ofMatrix fun j l => Frac.C (rows.get l j)) (Array.ofFn vec)).trans
    (Risch.Linear.solveArr_eq _ _ _ _)
  rw [Risch.Linear.Arr.toMatrix_ofMatrix, Risch.Linear.Arr.toVec_ofFn] at hsel
  have hW' : Risch.Linear.solve (m + (m + S.M)) rows.length (fun j l => Frac.C (rows.get l j))
      vec = .inl W := hW
  rw [hW'] at hsel
  cases hs : Risch.Linear.solveSel (Rat.castHom (Frac K)) ToRat.toRat? (m + (m + S.M)) rows.length
      (Risch.Linear.Arr.ofMatrix fun j l => Frac.C (rows.get l j)) (Array.ofFn vec) with
  | inr y => rw [hs] at hsel; cases hsel
  | inl W' =>
    rw [hs] at hsel
    simp only [Sum.map_inl, Sum.inl.injEq] at hsel
    -- the answer passes `ansCheckX`
    have hans : ansCheckX 0 g (assemble η₀ D gr S hh (Risch.Linear.Arr.toVec _ W')) = true := by
      rw [ansCheckX_iff]
      refine ⟨fun l j => hA l j, fun j => ?_⟩
      have := hWspec j
      rw [← hsel] at this
      refine this.trans ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [vec]; erw [Fin.addCases_left, Fin.addCases_left]
      · simp only [vec, zero_mul, add_zero]; erw [Fin.addCases_right]
    simp only [rows, vec, D, gr] at hs hans hc hh
    unfold pipeline
    simp only []
    rw [hS]
    dsimp only
    rw [dif_neg hh]
    split
    · rename_i y hy
      have := hy.symm.trans hs
      cases this
    · rename_i W'' hW''
      have := hW''.symm.trans hs
      cases this
      simp only [hc, hans, Bool.and_self, ite_true, Option.isSome_some]

end Risch.Run

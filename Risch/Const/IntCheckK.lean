import Risch.Const.TotalK
import Risch.Run.IntCheck

/-!
# ADR 0039 M2: the run's `int` answers over `K₀` are checked certificates

Today's `Risch/Run/IntCheck.lean` (P10c) re-typed over `K₀`: the base level's polynomial part
(`derivative_polyIntK`, `deriv_polyIntK`: `polyIntQ`'s with `ℚ ↦ K₀`).
-/

namespace Risch.S2

open Risch Risch.Run Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- `polyIntK` integrates `p` (`d/dx`; `derivative_polyIntQ` over `K₀`). -/
theorem derivative_polyIntK (p : Poly K₀) :
    derivative (CompPoly.CPolynomial.toPoly (polyIntK p)) = CompPoly.CPolynomial.toPoly p := by
  ext i
  have hz : ∀ j, p.natDegree < j → p.coeff j = 0 := fun j hj => by
    rw [CompPoly.CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt]
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hj
  rw [coeff_derivative, ← CompPoly.CPolynomial.coeff_toPoly, ← CompPoly.CPolynomial.coeff_toPoly,
    polyIntK, CompPoly.CPolynomial.coeff_ofArray]
  generalize hc : CompPoly.CPolynomial.coeff p = c at hz ⊢
  generalize p.natDegree = N at hz ⊢
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  by_cases hi : i + 1 < N + 2
  · rw [List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel]
    push_cast
    field_simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none, zero_mul]
    exact (hz i (by omega)).symm

/-- At level 0 over `K₀`, `(∫p)′ = p` (`deriv_polyIntQ` over `K₀`). -/
theorem deriv_polyIntK (p : Poly K₀) :
    letI : Differential K₀ := ⟨0⟩
    Frac.derivation (CompPoly.CPolynomial.C (1 : K₀)) (Frac.mk (RatFn.ofPoly (polyIntK p))) =
      Frac.mk (RatFn.ofPoly p) := by
  let _ : Differential K₀ := ⟨0⟩
  apply (psiF (RingHom.id K₀)).injective
  rw [psiF_deriv (RingHom.id K₀) (fun _ => rfl) 1, psiF_mk, psiF_mk, rm_ofPoly, rm_ofPoly,
    RingHom.id_apply, ← RatFunc.algebraMap_C, monomialDerivation_ι,
    Risch.Rde.implicitDeriv_of_isDdt ⟨Polynomial.C_1, fun c => Derivation.zero_apply c⟩]
  simp only [pm, Polynomial.map_id]
  rw [derivative_polyIntK]

section MapC
variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
  [Field K'] [DecidableEq K'] [CharZero K'] [Differential K'] (φ : K →+* K')

theorem mapRingHom_comp_apply (ι : K₀ →+* K) (r : Poly K₀) :
    CompPoly.CPolynomial.mapRingHom (φ.comp ι) r =
      CompPoly.CPolynomial.mapRingHom φ (CompPoly.CPolynomial.mapRingHom ι r) := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [CompPoly.CPolynomial.toPoly_mapRingHom, CompPoly.CPolynomial.toPoly_mapRingHom,
    CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.map_map]

/-- `rootOkC` is preserved by a differential ring hom of the level (`rootOkG_map` over `K₀`). -/
theorem rootOkC_map (ι : K₀ →+* K) (hf : ∀ x, φ x′ = (φ x)′) (rs : RootSumC K₀ K)
    (h : rootOkC ι rs = true) : rootOkC (φ.comp ι) (rs.map φ) = true := by
  unfold rootOkC at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  simp only [RootSumC.map]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, (_root_.map_ne_zero φ).mpr h5⟩, h6⟩, ?_⟩, ?_⟩, ?_⟩
  · rcases h7 with h7 | h7
    · exact Or.inl (by rw [h7, map_zero])
    · exact Or.inr (by rwa [Run.natDegree_mapRingHom])
  · rw [mapRingHom_comp_apply, ← CompPoly.CPolynomial.mapRingHom_C, ← map_mul, ← map_mul,
      ← map_sub, h8]
  · rw [mapRingHom_comp_apply, Run.mapRingHom_dz φ hf, RingHom.comp_apply,
      ← CompPoly.CPolynomial.mapRingHom_C, ← CompPoly.CPolynomial.mapRingHom_X φ, ← map_mul,
      ← map_mul, ← map_mul, ← map_mul, ← map_add, h9]

/-- The contribution commutes with a ring hom of the level (`contribG_map` over `K₀`). -/
theorem contribK_map (ι : K₀ →+* K) (rs : RootSumC K₀ K) :
    contribK (φ.comp ι) (rs.map φ) = φ (contribK ι rs) := by
  simp only [contribK, RootSumC.map, map_div₀, map_mul, map_sum, RingHom.comp_apply,
    Run.coeff_mapRingHom]

end MapC

section Check
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **What the run's check gives** (`logStage_ok_eq` over `K₀`): the root sums pass `rootOkC`, and
`f = v₀′ + Σ ι(cᵢ)·uᵢ′/uᵢ + Σ contributions + p`. -/
theorem checkOkK_eq (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) {p : Poly K}
    (h : checkOkK ι η₀ f v₀ logs roots = some p) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    roots.all (rootOkC (Frac.C.comp ι)) = true ∧
      f = v₀′ + (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum +
        (roots.map (contribK (Frac.C.comp ι))).sum + Frac.mk (RatFn.ofPoly p) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  unfold checkOkK at h
  split_ifs at h with hr
  refine ⟨hr, ?_⟩
  have e := Run.eq_of_ippEntryX _ p h
  unfold remK at e
  rw [← e]
  ring

/-- The decomposition of a level's `int` answer (`stepRunG_int` over `K₀`). -/
theorem stepRunK_int (ι : K₀ →+* K) (stage : LogResC K₀ K) (η₀ : K) (f : Frac K)
    (LI : K → LIAnswer K) (down : K → RunResC K₀ K) {v : Frac K} {logs : List (K₀ × Frac K)}
    {roots : List (RootSumC K₀ (Frac K))} (h : stepRunK ι stage η₀ f LI down = .int v logs roots) :
    ∃ v₀ logs₀ roots₀ p a₀ acc v' logs' roots',
      stage = .ok v₀ logs₀ roots₀ ∧ checkOkK ι η₀ f v₀ logs₀ roots₀ = some p ∧
      ippLoop η₀ LI (p.natDegree + 1) p 0 = .done a₀ acc ∧
      down a₀ = .int v' logs' roots' ∧ v = v₀ + acc + Frac.C v' ∧
      logs = logs₀ ++ logs'.map (fun cu => (cu.1, Frac.C cu.2)) ∧
      roots = roots₀ ++ roots'.map (RootSumC.map Frac.C) := by
  unfold stepRunK at h
  cases stage with
  | no => cases h
  | err => cases h
  | ok v₀ logs₀ roots₀ =>
    simp only at h
    cases hc : checkOkK ι η₀ f v₀ logs₀ roots₀ with
    | none => rw [hc] at h; cases h
    | some p =>
      rw [hc] at h
      simp only at h
      cases hl : ippLoop η₀ LI (p.natDegree + 1) p 0 with
      | no => rw [hl] at h; cases h
      | err => rw [hl] at h; cases h
      | done a₀ acc =>
        rw [hl] at h
        simp only at h
        cases hd : down a₀ with
        | int v' logs' roots' =>
          rw [hd] at h
          cases h
          exact ⟨_, _, _, _, _, _, _, _, _, rfl, hc, hl, hd, rfl, rfl, rfl⟩
        | no => rw [hd] at h; cases h
        | internalError => rw [hd] at h; cases h
        | notYetImplemented => rw [hd] at h; cases h

end Check

section Run

/-- `checkTowerIntegralK` as its three conditions. -/
theorem checkTowerIntegralK_iff {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n)
    (c : TowerIntegralCertK T f) :
    checkTowerIntegralK T f c = true ↔ (∀ cu ∈ c.logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0) ∧
      (∀ rs ∈ c.roots, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; rootOkC (LvlK.cst n) rs) = true) ∧
      f = T.D c.v + (c.logs.map fun cu => LvlK.cst n cu.1 * (T.D cu.2 / cu.2)).sum +
        (c.roots.map (contribK (LvlK.cst n))).sum := by
  simp only [checkTowerIntegralK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

/-- **The run's `int` answers are checked certificates, and it never fails** (`runX_total` and
`runX_int_check` over `K₀`), from the stage components' shapes (`Total.stage_ok`,
`Total.stage0_ok`) and the IPP loop's never-err. -/
theorem runXK_int_or_no_aux (P : RunParamsK K₀)
    (hs : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
          checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hs0 : ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
      (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hipp : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err) :
    ∀ {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n), T.IsLogTower → IsRegularTowerK T →
      (∃ v logs roots, runXK P T f = .int v logs roots ∧
        checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no
  | 0, .base, f, _, _ => by
    left
    let _ : Differential K₀ := ⟨0⟩
    obtain ⟨v₀, logs, roots, p, hst, hck, hlogs⟩ := hs0 f
    have hrun : runXK P TowerK.base f =
        .int (v₀ + Frac.mk (RatFn.ofPoly (polyIntK p))) logs roots := by
      change baseRunK P.stage0 f = _
      unfold baseRunK
      simp only [hst, hck]
      rfl
    refine ⟨_, _, _, hrun, ?_⟩
    obtain ⟨hroots, he⟩ := checkOkK_eq (RingHom.id K₀) 1 f v₀ logs roots hck
    have hD : (TowerK.base : TowerK K₀ 0).D (Frac.mk (RatFn.ofPoly (polyIntK p))) =
        Frac.mk (RatFn.ofPoly p) := deriv_polyIntK p
    rw [checkTowerIntegralK_iff]
    refine ⟨hlogs, fun rs hrs => List.all_eq_true.mp hroots rs hrs, ?_⟩
    let _ : Differential (Frac K₀) := ⟨Frac.derivation (CompPoly.CPolynomial.C (1 : K₀))⟩
    have hD' : (Frac.mk (RatFn.ofPoly (polyIntK p)) : Frac K₀)′ = Frac.mk (RatFn.ofPoly p) := hD
    show f = (v₀ + Frac.mk (RatFn.ofPoly (polyIntK p)))′ +
      (logs.map fun cu => Frac.C ((RingHom.id K₀) cu.1) * (cu.2′ / cu.2)).sum +
      (roots.map (contribK (Frac.C.comp (RingHom.id K₀)))).sum
    rw [map_add, hD']
    exact he.trans (by ring)
  | _, .snoc T (.log u hu), f, hT, hreg => by
    have hT' : T.IsLogTower := hT
    have hregT : IsRegularTowerK T := hreg.of_snoc
    let _ : Differential (LvlK K₀ _) := ⟨T.D⟩
    have ih := runXK_int_or_no_aux P hs hs0 hipp T
    change (∃ v logs roots, stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f
        (fun lc => P.LI T lc (T.D u / u)) (runXK P T) = .int v logs roots ∧ _) ∨
      stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f
        (fun lc => P.LI T lc (T.D u / u)) (runXK P T) = .no
    rcases hs T u hu f hT hreg with hno | ⟨v₀, logs₀, roots₀, p, hst, hck, hlogs₀⟩
    · right; rw [hno]; rfl
    have hip := hipp T u hu p hT hreg
    cases hl : ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0 with
    | err => exact absurd hl hip
    | no => right; simp only [stepRunK, hst, hck, hl]
    | done a₀ acc =>
      rcases ih a₀ hT' hregT with ⟨v', logs', roots', hd, hc'⟩ | hd
      · left
        refine ⟨_, _, _, by simp only [stepRunK, hst, hck, hl, hd]; rfl, ?_⟩
        rw [checkTowerIntegralK_iff] at hc' ⊢
        obtain ⟨hl', hr', he'⟩ := hc'
        obtain ⟨hroots₀, he₀⟩ := checkOkK_eq (LvlK.cst _) (T.D u / u) f v₀ logs₀ roots₀ hck
        have hip' := Run.ippLoop_done_eq (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) _ p 0 a₀
          acc hl
        have hup : ∀ x, (T.snoc (.log u hu)).D (LvlK.up x) = LvlK.up (T.D x) :=
          fun x => TowerK.D_up T _ x
        refine ⟨fun cu hcu => ?_, fun rs hrs => ?_, ?_⟩
        · rcases List.mem_append.mp hcu with hcu | hcu
          · exact hlogs₀ cu hcu
          · obtain ⟨cu', hcu', rfl⟩ := List.mem_map.mp hcu
            exact ⟨(hl' cu' hcu').1, (_root_.map_ne_zero _).mpr (hl' cu' hcu').2⟩
        · rcases List.mem_append.mp hrs with hrs | hrs
          · exact List.all_eq_true.mp hroots₀ rs hrs
          · obtain ⟨rs', hrs', rfl⟩ := List.mem_map.mp hrs
            let _ : Differential (LvlK K₀ (_ + 1)) := ⟨(T.snoc (.log u hu)).D⟩
            exact rootOkC_map LvlK.up (LvlK.cst _) (fun x => (hup x).symm) rs' (hr' rs' hrs')
        · let _ : Differential (Frac (LvlK K₀ _)) :=
            ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))⟩
          have hupd : ∀ x : LvlK K₀ _, (Frac.C x : Frac (LvlK K₀ _))′ = Frac.C (T.D x) :=
            fun x => hup x
          have hp' : (Frac.mk (RatFn.ofPoly p) : Frac (LvlK K₀ _)) = acc′ + Frac.C a₀ := by
            have := hip'
            rw [map_zero, add_zero] at this
            exact this
          have hlow : (Frac.C a₀ : Frac (LvlK K₀ _)) = (Frac.C v')′ +
              ((logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (LvlK K₀ _)))).map
                fun cu => Frac.C (LvlK.cst _ cu.1) * (cu.2′ / cu.2)).sum +
              ((roots'.map (RootSumC.map Frac.C)).map (contribK (Frac.C.comp (LvlK.cst _)))).sum := by
            have hl2 : ((logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (LvlK K₀ _)))).map
                fun cu => Frac.C (LvlK.cst _ cu.1) * (cu.2′ / cu.2)) =
                (logs'.map fun cu => LvlK.cst _ cu.1 * (T.D cu.2 / cu.2)).map Frac.C := by
              rw [List.map_map, List.map_map]
              refine List.map_congr_left fun cu _ => ?_
              simp only [Function.comp_apply, map_mul, map_div₀, hupd]
            have hr2 : (roots'.map (RootSumC.map Frac.C)).map (contribK (Frac.C.comp (LvlK.cst _))) =
                (roots'.map (contribK (LvlK.cst _))).map Frac.C := by
              rw [List.map_map, List.map_map]
              refine List.map_congr_left fun rs _ => ?_
              exact contribK_map Frac.C (LvlK.cst _) rs
            rw [hl2, hr2, ← map_list_sum, ← map_list_sum, hupd, ← map_add, ← map_add]
            exact congrArg Frac.C he'
          show f = (v₀ + acc + Frac.C v')′ +
            ((logs₀ ++ logs'.map fun cu => (cu.1, Frac.C cu.2)).map
              fun cu => Frac.C (LvlK.cst _ cu.1) * (cu.2′ / cu.2)).sum +
            ((roots₀ ++ roots'.map (RootSumC.map Frac.C)).map
              (contribK (Frac.C.comp (LvlK.cst _)))).sum
          rw [List.map_append, List.sum_append, List.map_append, List.sum_append, map_add,
            map_add]
          have he₁ : f = v₀′ + (logs₀.map fun cu => Frac.C (LvlK.cst _ cu.1) * (cu.2′ / cu.2)).sum +
              (roots₀.map (contribK (Frac.C.comp (LvlK.cst _)))).sum +
              Frac.mk (RatFn.ofPoly p) := he₀
          rw [hp', hlow] at he₁
          rw [he₁]
          ring_nf
          rfl
      · right; simp only [stepRunK, hst, hck, hl, hd]
  | _, .snoc _ (.exp _), _, hT, _ => absurd hT (by simp [TowerK.IsLogTower])

end Run

end Risch.S2

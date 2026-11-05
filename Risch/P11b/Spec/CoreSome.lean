import Risch.P11b.Spec.CoreBack
import Risch.P11b.Spec.CoreTotal

/-!
# P11b: `coreG` answers on every front end that is sound backward (toward S2)

* `CoreBack`: the front end's backward contract: `p/H` solves `Dy + f·y = Σ cᵢ·gᵢ` whenever `p`
  solves `a·Dp + b·p = Σ cᵢ·Gᵢ` (for constants `c`). This is an identity of the front end's
  transformation; it holds whatever the witnesses `h`, `N` are.
* `coreG_isSome`: with that contract, `a ≠ 0`, `H ≠ 0`, and a level below that always answers
  with checked answers, `coreG` returns `some`. Every exit is excluded:
  - the step checks and `fin.1 ≠ 1 ∧ 0 ≤ nBz` (`stepsWitB_spec`), LinearConstraints
    (`coreG_linCons`);
  - the rounds (`cRounds_isSome`);
  - the `W` solve (`findW_inl`: every constant kernel vector of the rows is a true solution, by
    `cRounds_bwd`, `core_steps_bwd`, LinearConstraints and `CoreBack`);
  - the final `ansCheckX` (the solve's identity).
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

section Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}

/-- The rows of a ConstantSystem are constant. -/
theorem csArr_const {m : ℕ} (E : List (Risch.Linear.EqnArr K)) :
    ∀ v ∈ (Risch.Linear.constantSystemArr m E).map (fun e => Risch.Linear.Arr.toVec m e.1),
      ∀ j, (v j)′ = 0 := by
  intro v hv j
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  have hmem : (Risch.Linear.Arr.toVec m e.1, e.2) ∈
      Risch.Linear.constantSystem (E.map fun e => (Risch.Linear.Arr.toVec m e.1, e.2)) := by
    rw [← Risch.Linear.constantSystemArr_eq]
    exact List.mem_map_of_mem (f := fun e => (Risch.Linear.Arr.toVec m e.1, e.2)) he
  exact (Risch.Linear.constantSystem_spec _).1 _ hmem j

/-- A state whose rows are constant. -/
def RowsConstX {m : ℕ} (S : LStateX K m) : Prop := ∀ v ∈ S.rows, ∀ j, (v j)′ = 0

theorem rowsConst_append {M r s : ℕ} (rows : List (Fin M → K)) (A : Fin s → Fin (M + r) → K)
    (hrows : ∀ v ∈ rows, ∀ j, (v j)′ = 0) (hA : ∀ l j, (A l j)′ = 0) :
    ∀ v ∈ rows.map (fun v => Fin.append v (0 : Fin r → K)) ++ List.ofFn A, ∀ j, (v j)′ = 0 := by
  intro v hv j
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hrows u hu i
    · rw [Fin.append_right]; simp
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hv
    exact hA l j

/-- **The exp rounds answer**, when the level below always answers with checked answers; the
rows stay constant. -/
theorem expRounds_isSome (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hbelow : ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} : ∀ (j : ℕ) (S : LStateX K m), RowsConstX S →
      ∃ S' qs, expRounds η₀ b₀ below j S = some (S', qs) ∧ RowsConstX S'
  | 0, S, hS => ⟨S, [], rfl, hS⟩
  | j + 1, S, hS => by
    obtain ⟨a, qs₀, ha, hc⟩ := hbelow (b₀ + (j : K) * η₀) S.M (fun l => (S.Q l).coeff j)
    have hA := ((ansCheckX_iff _ _ _).mp hc).1
    obtain ⟨S', qs', h', hS'⟩ := expRounds_isSome η₀ b₀ below hbelow j (nextExp S j a)
      (rowsConst_append S.rows a.A hS hA)
    refine ⟨S', qs₀ ++ qs', ?_, hS'⟩
    simp only [expRounds, ha, hc, ite_true, h', Option.map_some]

/-- **The primitive rounds answer.** -/
theorem primRounds_isSome (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hbelow : ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} : ∀ (j : ℕ) (S : LStateX K m), RowsConstX S →
      ∃ S' qs, primRounds η₀ b₀ below j S = some (S', qs) ∧ RowsConstX S'
  | 0, S, hS => ⟨S, [], rfl, hS⟩
  | j + 1, S, hS => by
    obtain ⟨a, qs₀, ha, hc⟩ := hbelow b₀ S.M (fun l => (S.Q l).coeff j)
    have hA := ((ansCheckX_iff _ _ _).mp hc).1
    obtain ⟨S', qs', h', hS'⟩ := primRounds_isSome η₀ b₀ below hbelow j (S.next η₀ j a)
      (rowsConst_append S.rows a.A hS hA)
    refine ⟨S', qs₀ ++ qs', ?_, hS'⟩
    simp only [primRounds, ha, hc, ite_true, h', Option.map_some]

variable (κ : Kind) (η₀ : K) {m : ℕ} (ci : CoreIn K m)

/-- **`coreG`'s rounds answer**, with constant rows. -/
theorem cRounds_isSome (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hbelow : ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true) :
    ∃ S qs, cRounds κ η₀ ci below = some (S, qs) ∧ RowsConstX S := by
  unfold cRounds
  split_ifs with hn hd
  · exact ⟨_, _, rfl, csArr_const _⟩
  · exact ⟨_, _, rfl, csArr_const _⟩
  · cases κ with
    | exp => exact expRounds_isSome η₀ _ below hbelow _ _ (csArr_const _)
    | prim => exact primRounds_isSome η₀ _ below hbelow _ _ (csArr_const _)

/-- `cA` is monic. -/
theorem cA_monic (ha0 : ci.a ≠ 0) : (cA ci).leadingCoeff = 1 := by
  have hP : pm (RingHom.id K) ci.a ≠ 0 := fun h => ha0 ((pm_eq_zero_iff _ _).mp h)
  have hlc : ci.a.leadingCoeff ≠ 0 := by
    have h := leadingCoeff_pm (RingHom.id K) ci.a
    rw [RingHom.id_apply] at h
    rw [← h]; exact leadingCoeff_ne_zero.mpr hP
  have h := leadingCoeff_pm (RingHom.id K) (cA ci)
  rw [RingHom.id_apply] at h
  rw [← h]
  unfold cA
  rw [pm_mul, pm_C, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pm, RingHom.id_apply,
    RingHom.id_apply, mul_inv_cancel₀ hlc]

/-- `coreG`'s step checks pass, and its loop ends at `a = 1` or with a negative bound. -/
theorem cSteps_ok (ha0 : ci.a ≠ 0) :
    stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) = true ∧
      ¬ ((cFin κ η₀ ci).1 ≠ 1 ∧ 0 ≤ cNBz κ η₀ ci) := by
  obtain ⟨hok, hend⟩ := stepsWitB_spec (κ.tp η₀) (2 * (cA ci).natDegree + ci.N + 3) (ci.N : ℤ)
    (cA ci) (cB ci) (cQ ci) (by omega) (cA_monic ci ha0) (by omega)
  refine ⟨hok, fun ⟨h1, h2⟩ => ?_⟩
  rcases hend with h | h
  · exact h1 h
  · exact absurd h2 (by unfold cNBz cSteps; omega)

/-- The re-encoded rows of `coreG` are constant. -/
theorem ansRowsX_const {m : ℕ} (S : LStateX K m) (hS : RowsConstX S) (r : Fin m → Poly K)
    (steps : List (ChainStepX K m)) : ∀ v ∈ ansRowsX S r steps, ∀ j, (v j)′ = 0 := by
  have hsingle : ∀ {n : ℕ} (i j : Fin n), ((Pi.single i (1 : K) : Fin n → K) j)′ = 0 := by
    intro n i j
    simp only [Pi.single_apply]
    split_ifs <;> simp
  intro v hv j
  unfold ansRowsX at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) j
    · rw [Fin.append_left, Pi.neg_apply, map_neg, hsingle, neg_zero]
    · rw [Fin.append_right]
      refine Fin.addCases (fun i' => ?_) (fun l => ?_) j'
      · rw [Fin.append_left]; exact hsingle _ _
      · rw [Fin.append_right]; simp
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have hw' : ∀ j, (w j)′ = 0 := by
      intro j
      unfold innerRowsX at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
          refine Fin.addCases (fun i => ?_) (fun l => ?_) j
          · rw [Fin.append_left]; simp
          · rw [Fin.append_right]; exact hS u hu l
        · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
          refine Fin.addCases (fun i' => ?_) (fun l => ?_) j
          · rw [Fin.append_left, Pi.neg_apply, map_neg, hsingle, neg_zero]
          · rw [Fin.append_right]; exact hsingle _ _
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        refine Fin.addCases (fun i => ?_) (fun l => ?_) j
        · rw [Fin.append_left]; exact csArr_const _ u hu i
        · rw [Fin.append_right]; simp
    refine Fin.addCases (fun i => ?_) (fun j' => ?_) j
    · rw [Fin.append_left]; exact hw' _
    · rw [Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j'
      · rw [Fin.append_left]; simp
      · rw [Fin.append_right]; exact hw' _

end Exec

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

local notation "φk" => algebraMap k[X] (RatFunc k)

/-- **The front-end contract of `coreG`'s input, backward**: `p/H` solves `Dy + f·y = Σ cᵢ·gᵢ`
whenever `p` solves `a·Dp + b·p = Σ cᵢ·Gᵢ`. -/
def CoreBack (φ : K →+* k) (tp : Poly K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K)
    (ci : CoreIn K m) : Prop :=
  letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (pm φ tp))⟩
  ∀ (c : Fin m → k) (p : k[X]),
    PolyParamRdeSolR (pm φ tp) (pm φ ci.a) (pm φ ci.b) (fun i => rm φ (ci.G i)) c p →
    (φk p / φk (pm φ ci.H))′ + psiF φ f * (φk p / φk (pm φ ci.H)) =
      ∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i)

set_option maxHeartbeats 1600000 in
/-- **Every constant kernel vector of `coreG`'s rows is a true solution**: `Σ vecⱼ·xⱼ = 0`. -/
theorem coreG_hvec (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hnc : ModelNoNewConstants (pm φ (κ.tp η₀)))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (hback : CoreBack φ (κ.tp η₀) f g ci) (ha0 : ci.a ≠ 0) (hH : ci.H ≠ 0)
    (hlc : linConsCheckX (cD ci) ci.G (cQd ci) (cQ0 ci) (cR ci) = true)
    (hok : stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) = true)
    (hfin : ¬ ((cFin κ η₀ ci).1 ≠ 1 ∧ 0 ≤ cNBz κ η₀ ci))
    (S : LStateX K m) (qs : List Q) (hR : cRounds κ η₀ ci below = some (S, qs))
    (x : Fin (m + (m + S.M)) → Frac K)
    (hx : ∀ j, Frac.derivation (κ.tp η₀) (x j) = 0)
    (hrows : ∀ l, ∑ j, Frac.C ((ansRowsX S (cR ci) (cSteps κ η₀ ci)).get l j) * x j = 0) :
    letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
    ∑ j, (Fin.addCases (fun i => -g i)
      (fun j => (cBasis κ η₀ ci S hH j)′ + f * cBasis κ η₀ ci S hH j) :
        Fin (m + (m + S.M)) → Frac K) j * x j = 0 := by
  classical
  let _ : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (φk (pm φ (κ.tp η₀)))⟩
  have hψD : ∀ a : Frac K, psiF φ (a′) = (psiF φ a)′ := fun a => psiF_derivG φ hD _ a
  have hconst : ∀ z : k, z′ = 0 ↔ (algebraMap k (RatFunc k) z)′ = 0 := fun z => by
    show _ ↔ monomialDerivation _ _ = 0
    rw [monomialDerivation_algebraMap, map_eq_zero_iff _
      (FaithfulSMul.algebraMap_injective k (RatFunc k))]
  -- the `x` are constants of `k`
  have hpre : ∀ j, ∃ e : k, algebraMap k (RatFunc k) e = psiF φ (x j) := fun j => by
    obtain ⟨e, he⟩ := hnc (psiF φ (x j)) (by
      show (psiF φ (x j))′ = 0
      rw [← hψD]; exact (congrArg (psiF φ) (hx j)).trans (map_zero _))
    exact ⟨e, he⟩
  choose e hee using hpre
  have he : IsConstVec e := fun j => (hconst _).mpr (by
    rw [hee, ← hψD]; exact (congrArg (psiF φ) (hx j)).trans (map_zero _))
  -- the rows, in `k`
  have hrowv : ∀ v ∈ ansRowsX S (cR ci) (cSteps κ η₀ ci), ∑ j, φ (v j) * e j = 0 := by
    intro v hv
    obtain ⟨l, rfl⟩ := List.get_of_mem hv
    have h := congrArg (psiF φ) (hrows l)
    rw [map_sum, map_zero] at h
    apply FaithfulSMul.algebraMap_injective k (RatFunc k)
    rw [map_sum, map_zero, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, psiF_C, hee]
  -- split `e = (c ; d ; e')`
  set c : Fin m → k := fun i => e (Fin.castAdd (m + S.M) i) with hcdef
  set d : Fin m → k := fun i => e (Fin.natAdd m (Fin.castAdd S.M i)) with hddef
  set e' : Fin S.M → k := fun l => e (Fin.natAdd m (Fin.natAdd m l)) with he'def
  have hedec : e = Fin.append c (Fin.append d e') := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun j' => ?_) j
    · rw [Fin.append_left]
    · rw [Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j'
      · rw [Fin.append_left]
      · rw [Fin.append_right]
  have hc : IsConstVec c := fun i => he _
  have he' : IsConstVec e' := fun l => he _
  -- the identity rows: `d = c`
  have hdc : ∀ i, d i = c i := fun i => by
    have h := hrowv _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    rw [hedec, Fin.sum_univ_add, Fin.sum_univ_add] at h
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, Pi.single_apply, map_neg,
      apply_ite φ, map_one, map_zero, neg_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply,
      Finset.sum_const_zero, add_zero] at h
    linear_combination h
  -- the inner rows, on `(c ; e')`
  have hinner : ∀ w ∈ innerRowsX S (cR ci) (cSteps κ η₀ ci),
      ∑ j, φ (w j) * Fin.append c e' j = 0 := by
    intro w hw
    have h := hrowv _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun v =>
      Fin.append (fun i => v (Fin.castAdd S.M i)) (Fin.append (0 : Fin m → K)
        (fun j => v (Fin.natAdd m j)))) hw))
    rw [hedec, Fin.sum_univ_add, Fin.sum_univ_add] at h
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add] at h ⊢
    exact h
  have hrowsS : ∀ u ∈ S.rows, ∑ l, φ (u l) * e' l = 0 := fun u hu => by
    have h := hinner _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun v => Fin.append (0 : Fin m → K) v) hu)))
    rw [Fin.sum_univ_add] at h
    simpa only [Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add] using h
  have hemb : ∀ i, e' (S.emb i) = c i := fun i => by
    have h := hinner _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
    rw [Fin.sum_univ_add] at h
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, Pi.single_apply, map_neg,
      apply_ite φ, map_one, map_zero, neg_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    linear_combination h
  have hconsK : ∀ v ∈ consRowsX (cR ci) (cSteps κ η₀ ci), ∑ i, φ (v i) * c i = 0 := fun v hv => by
    have h := hinner _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun v => Fin.append v (0 : Fin S.M → K)) hv))
    rw [Fin.sum_univ_add] at h
    simpa only [Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero] using h
  obtain ⟨hr0, hcons⟩ := (consRowsX_sat φ hD (cR ci) (cSteps κ η₀ ci) c hc).mp hconsK
  -- the final state, then the steps, backward
  set η := pm φ (κ.tp η₀) with hηdef
  have hF := cRounds_bwd φ hD κ η₀ below ci S qs hR hfin
  have hokM := stepsOkX_map φ (κ.tp η₀) hD (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) hok
  have hEnd := stepsEndX_agree φ (κ.tp η₀) hD (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)
  have hBack := stepsBackX_agree φ (κ.tp η₀) hD (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)
  have hS : FinalBwd η
      (stepsEnd η ((cSteps κ η₀ ci).map (ChainStepX.toModel φ)) (pm φ (cA ci))
        (pm φ (cB ci)) fun i => pm φ (cQ ci i)).1
      (stepsEnd η ((cSteps κ η₀ ci).map (ChainStepX.toModel φ)) (pm φ (cA ci))
        (pm φ (cB ci)) fun i => pm φ (cQ ci i)).2.1
      (stepsEnd η ((cSteps κ η₀ ci).map (ChainStepX.toModel φ)) (pm φ (cA ci))
        (pm φ (cB ci)) fun i => pm φ (cQ ci i)).2.2 (S.toModel φ) := by
    rw [hEnd]; exact hF
  have hrowsM : RowsSat (S.toModel φ).rows e' := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hrowsS u hu
  have hce : (fun i => e' ((S.toModel φ).emb i)) = c := funext hemb
  obtain ⟨n', hsol⟩ := core_steps_bwd η (pm φ (cA ci)) (pm φ (cB ci)) (fun i => pm φ (cQ ci i))
    ((cSteps κ η₀ ci).map (ChainStepX.toModel φ)) hokM (S.toModel φ) hS e' he' hrowsM
    (by
      intro v hv
      have := hcons v hv
      exact (Finset.sum_congr rfl fun i _ => by rw [show e' ((S.toModel φ).emb i) = c i from
        hemb i]).trans this)
  rw [hBack] at hsol
  have hemb' : ∀ i, e' ((S.toModel φ).emb i) = c i := fun i => hemb i
  simp only [hemb'] at hsol
  set p : k[X] := pm φ (cBack κ η₀ ci).2 * ∑ l, C (e' l) * (S.toModel φ).P l +
    ∑ i, C (c i) * pm φ ((cBack κ η₀ ci).1 i) with hpdef
  have hsol' : PolyParamRdeSol η (pm φ (cA ci)) (pm φ (cB ci)) (fun i => pm φ (cQ ci i)) n'
      (fun i => c i) p := hsol
  -- undo the monic scaling
  have hlc0 : ci.a.leadingCoeff ≠ 0 := by
    have hP : pm (RingHom.id K) ci.a ≠ 0 := fun h => ha0 ((pm_eq_zero_iff _ _).mp h)
    have h := leadingCoeff_pm (RingHom.id K) ci.a
    rw [RingHom.id_apply] at h
    rw [← h]; exact leadingCoeff_ne_zero.mpr hP
  set u := φ ci.a.leadingCoeff with hudef
  have hu : C (φ ci.a.leadingCoeff⁻¹) * C u = 1 := by
    rw [← C_mul, ← map_mul, inv_mul_cancel₀ hlc0, map_one, C_1]
  have hpA : pm φ (cA ci) = pm φ ci.a * C (φ ci.a.leadingCoeff⁻¹) := by
    unfold cA; rw [pm_mul, pm_C]
  have hpB : pm φ (cB ci) = pm φ ci.b * C (φ ci.a.leadingCoeff⁻¹) := by
    unfold cB; rw [pm_mul, pm_C]
  have hpQ : ∀ i, pm φ (cQ ci i) = pm φ (cQ0 ci i) * C (φ ci.a.leadingCoeff⁻¹) := fun i => by
    unfold cQ; rw [pm_mul, pm_C]
  have hpoly : pm φ ci.a * (Differential.implicitDeriv η) p + pm φ ci.b * p =
      ∑ i, C (c i) * pm φ (cQ0 ci i) := by
    have h2 := hsol'.2.2
    rw [hpA, hpB] at h2
    simp only [hpQ] at h2
    have hsum : ∑ i, C (c i) * (pm φ (cQ0 ci i) * C (φ ci.a.leadingCoeff⁻¹)) =
        (∑ i, C (c i) * pm φ (cQ0 ci i)) * C (φ ci.a.leadingCoeff⁻¹) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum] at h2
    linear_combination (C u) * h2 - (pm φ ci.a * (Differential.implicitDeriv η) p +
      pm φ ci.b * p - ∑ i, C (c i) * pm φ (cQ0 ci i)) * hu
  -- LinearConstraints, backward
  obtain ⟨qd', hd0, hqd, hdiv, hr⟩ :=
    linConsCheckX_map φ (cD ci) ci.G (cQd ci) (cQ0 ci) (cR ci) hlc
  have hsolR := (linearConstraints_sound η (pm φ ci.a) (pm φ ci.b)
    (fun i => rm φ (ci.G i)) (pm φ (cD ci)) hd0 qd' hqd (fun i => pm φ (cQ0 ci i))
    (fun i => pm φ (cR ci i)) hdiv hr c p).mpr ⟨hc, hr0, hpoly⟩
  have hY := hback c p hsolR
  -- the sum, in the model
  have hderc : ∀ (a : k) (z : RatFunc k), a′ = 0 →
      (algebraMap k (RatFunc k) a * z)′ = algebraMap k (RatFunc k) a * z′ := fun a z ha => by
    rw [Derivation.leibniz, (hconst a).mp ha, smul_zero, add_zero, smul_eq_mul]
  have hdc' : ∀ i (z : RatFunc k), (algebraMap k (RatFunc k) (c i) * z)′ =
      algebraMap k (RatFunc k) (c i) * z′ := fun i z => hderc _ z (hc i)
  have hde' : ∀ l (z : RatFunc k), (algebraMap k (RatFunc k) (e' l) * z)′ =
      algebraMap k (RatFunc k) (e' l) * z′ := fun l z => hderc _ z (he' l)
  set H := φk (pm φ ci.H) with hHdef
  set B : Fin m → RatFunc k := fun i => psiF φ (cBasis κ η₀ ci S hH (Fin.castAdd S.M i))
    with hBdef
  set B' : Fin S.M → RatFunc k := fun l => psiF φ (cBasis κ η₀ ci S hH (Fin.natAdd m l))
    with hB'def
  have hB : ∀ i, B i = φk (pm φ ((cBack κ η₀ ci).1 i)) / H := fun i => by
    simp only [hBdef, cBasis, Fin.append_left, psiF_mk, rm_eq]; rfl
  have hB' : ∀ l, B' l = φk (pm φ (cBack κ η₀ ci).2) * φk ((S.toModel φ).P l) / H := fun l => by
    simp only [hB'def, cBasis, Fin.append_right, psiF_mk, rm_eq, pm_mul, map_mul]
    rfl
  have hYsum : φk p / H = ∑ i, algebraMap k (RatFunc k) (c i) * B i +
      ∑ l, algebraMap k (RatFunc k) (e' l) * B' l := by
    simp only [hB, hB', hpdef, map_add, map_mul, map_sum, add_div, Finset.sum_div,
      Finset.mul_sum, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by ring
  have hYd := congrArg (fun z : RatFunc k => z′ + psiF φ f * z) hYsum
  simp only [map_add, map_sum, hdc', hde'] at hYd
  rw [hY] at hYd
  apply (psiF φ).injective
  rw [map_sum, map_zero]
  simp only [map_mul, ← hee]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hψD' : ∀ a : Frac K, psiF φ (Frac.derivation (κ.tp η₀) a) = (psiF φ a)′ := hψD
  simp only [Fin.addCases_left, Fin.addCases_right, map_neg, map_add, map_mul, hψD']
  have hcs : ∀ i, e (Fin.castAdd (m + S.M) i) = c i := fun i => rfl
  have hds : ∀ i, e (Fin.natAdd m (Fin.castAdd S.M i)) = c i := fun i => hdc i
  have hes : ∀ l, e (Fin.natAdd m (Fin.natAdd m l)) = e' l := fun l => rfl
  simp only [hcs, hds, hes]
  have e1 : ∑ x, -psiF φ (g x) * algebraMap k (RatFunc k) (c x) =
      -∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, ((psiF φ (cBasis κ η₀ ci S hH (Fin.castAdd S.M x)))′ +
      psiF φ f * psiF φ (cBasis κ η₀ ci S hH (Fin.castAdd S.M x))) *
        algebraMap k (RatFunc k) (c x) =
      ∑ i, algebraMap k (RatFunc k) (c i) * (B i)′ +
        psiF φ f * ∑ i, algebraMap k (RatFunc k) (c i) * B i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e3 : ∑ x, ((psiF φ (cBasis κ η₀ ci S hH (Fin.natAdd m x)))′ +
      psiF φ f * psiF φ (cBasis κ η₀ ci S hH (Fin.natAdd m x))) *
        algebraMap k (RatFunc k) (e' x) =
      ∑ l, algebraMap k (RatFunc k) (e' l) * (B' l)′ +
        psiF φ f * ∑ l, algebraMap k (RatFunc k) (e' l) * B' l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2, e3]
  linear_combination (-1 : RatFunc k) * hYd

set_option maxHeartbeats 1600000 in
/-- **`coreG` answers** (toward S2): on a front end that is sound backward, with `a ≠ 0`, `H ≠ 0`,
and a level below that always answers with checked answers. -/
theorem coreG_isSome (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hbelow : ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    (hnc : ModelNoNewConstants (pm φ (κ.tp η₀)))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (hback : CoreBack φ (κ.tp η₀) f g ci) (ha0 : ci.a ≠ 0) (hH : ci.H ≠ 0) :
    ∃ r, coreG κ η₀ below f g ci = some r := by
  classical
  let _ : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  have hlc : linConsCheckX (cD ci) ci.G (cQd ci) (cQ0 ci) (cR ci) = true := coreG_linCons ci.G
  obtain ⟨hok, hfin⟩ := cSteps_ok κ η₀ ci ha0
  obtain ⟨S, qs, hR, hSc⟩ := cRounds_isSome κ η₀ ci below hbelow
  set rows := ansRowsX S (cR ci) (cSteps κ η₀ ci) with hrowsdef
  have hrowconst : ∀ l j, (rows.get l j)′ = 0 := fun l j =>
    ansRowsX_const S hSc _ _ _ (List.get_mem _ _) j
  set A : Matrix (Fin rows.length) (Fin (m + (m + S.M))) (Frac K) :=
    fun l j => Frac.C (rows.get l j) with hAdef
  set vec : Fin (m + (m + S.M)) → Frac K := Fin.addCases (fun i => -g i)
    (fun j => (cBasis κ η₀ ci S hH j)′ + f * cBasis κ η₀ ci S hH j) with hvecdef
  have hA : ∀ l j, (A l j)′ = 0 := fun l j => by
    show Frac.derivation _ (Frac.C _) = 0
    rw [Frac.derivation_C, hrowconst, map_zero]
  have hvec : ∀ x : Fin (m + (m + S.M)) → Frac K, IsConstVec x →
      (∀ l, ∑ j, A l j * x j = 0) → ∑ j, vec j * x j = 0 :=
    fun x hx hrows => coreG_hvec φ hD κ η₀ below hnc f g ci hback ha0 hH hlc hok hfin S qs hR
      x hx hrows
  obtain ⟨W, hW⟩ := Risch.Rde.findW_inl A hA vec hvec
  have hWspec := Risch.Rde.findW_spec A vec
  rw [hW] at hWspec
  have hsel := (Risch.Linear.solveSel_eq (Rat.castHom (Frac K)) ToRat.toRat? (m + (m + S.M))
    rows.length (Risch.Linear.Arr.ofMatrix fun j l => Frac.C (rows.get l j))
      (Array.ofFn vec)).trans (Risch.Linear.solveArr_eq _ _ _ _)
  rw [Risch.Linear.Arr.toMatrix_ofMatrix, Risch.Linear.Arr.toVec_ofFn] at hsel
  have hW' : Risch.Linear.solve (m + (m + S.M)) rows.length (fun j l => Frac.C (rows.get l j))
      vec = .inl W := hW
  rw [hW'] at hsel
  cases hs : Risch.Linear.solveSel (Rat.castHom (Frac K)) ToRat.toRat? (m + (m + S.M))
      rows.length (Risch.Linear.Arr.ofMatrix fun j l => Frac.C (rows.get l j))
        (Array.ofFn vec) with
  | inr y => rw [hs] at hsel; cases hsel
  | inl W' =>
    rw [hs] at hsel
    simp only [Sum.map_inl, Sum.inl.injEq] at hsel
    have hans : ansCheckX f g ⟨m + S.M, cBasis κ η₀ ci S hH, rows.length,
        fun l j => Frac.C (rows.get l j), Risch.Linear.Arr.toVec _ W'⟩ = true := by
      rw [ansCheckX_iff]
      refine ⟨fun l j => hA l j, fun j => ?_⟩
      have := hWspec j
      rw [← hsel] at this
      exact this
    refine ⟨(⟨m + S.M, cBasis κ η₀ ci S hH, rows.length, fun l j => Frac.C (rows.get l j),
      Risch.Linear.Arr.toVec _ W'⟩, qs), ?_⟩
    rw [coreG_eq_alt]
    unfold coreGAlt
    simp only [ha0, ↓reduceIte, hlc, hok, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      hfin, hR]
    rw [dite_eq_right_of_eq_false (eq_false hH)]
    split
    · rename_i y hy
      exact absurd (hy.symm.trans hs) (by simp)
    · rename_i W'' hW''
      have := hW''.symm.trans hs
      cases this
      exact ite_eq_left_of_eq_true _ _ (eq_true hans)

end Main

end Risch.P11b

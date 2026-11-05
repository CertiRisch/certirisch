import Risch.P11b.Spec.CoreAgree
import Risch.P11b.Spec.CoreRounds

/-!
# P11b: `coreG` in the model, forward (S1's spanning for the polynomial core)

* `core_steps_fwd`: along checked divide-by-gcd / ParSPDE steps, a bounded solution of
  `a·Dp + b·p = Σ cᵢ·qᵢ` satisfies the steps' constraints and is
  `p = M·Σ eₗ·Pₗ + Σ cᵢ·ρᵢ` for the final state's parameters `e` (`steps_fwd`, then the final
  state's `FinalFwd`).
* `roundsState_fwd`: the final state of the rounds satisfies `FinalFwd` (`a = 1`, `b ∈ k`).
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

local notation "𝒟" η => Differential.implicitDeriv η

section Model

variable {k : Type*} [Field k] [CharZero k] [Differential k]

/-- **The steps, then the final state.** -/
theorem core_steps_fwd (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) (steps : List (ChainStep k m))
    (hok : StepsOk η steps a b q) (N : ℤ) (S : LState k m)
    (hS : FinalFwd η (stepsEnd η steps a b q).1 (stepsEnd η steps a b q).2.1
      (stepsEnd η steps a b q).2.2 (N - stepsDrop steps a) S)
    (c : Fin m → k) (p : k[X]) (hp : PolyParamRdeSol η a b q N c p) :
    ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧ RowsSat S.rows e ∧
      (∀ v ∈ stepsCons steps, ∑ i, C (c i) * v i = 0) ∧
      p = (stepsBack η steps a b q).2 * ∑ l, C (e l) * S.P l +
        ∑ i, C (c i) * (stepsBack η steps a b q).1 i := by
  obtain ⟨hcons, pf, hpf, hp⟩ := steps_fwd η steps a b q hok N c p hp
  obtain ⟨e, he, hemb, hrows, rfl⟩ := hS c pf hpf
  exact ⟨e, he, hemb, hrows, hcons, hp⟩

end Model

section Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

local notation "φk" => algebraMap k[X] (RatFunc k)

/-- `psiF` carries the executable derivation of `Frac K` (any `Dt`) to the model's. -/
theorem psiF_derivG (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (tp : Poly K) (a : Frac K) :
    psiF φ (Frac.derivation tp a) = monomialDerivation (φk (pm φ tp)) (psiF φ a) := by
  change ratFuncMap φ (Frac.toRF (Frac.derivation _ a)) = _
  erw [Frac.toRF_derivation]
  rw [ratFuncMap_monomialDeriv _ hD, Frac.tpRF, ratFuncMap_algebraMap]
  rfl

/-- **The front-end contract of `coreG`'s input**: every solution `y` of `Dy + f·y = Σ cᵢ·gᵢ` is
`p/H` with `p` a solution of `a·Dp + b·p = Σ cᵢ·Gᵢ` with `deg p ≤ N`. -/
def CoreFront (φ : K →+* k) (tp : Poly K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K)
    (ci : CoreIn K m) : Prop :=
  letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (pm φ tp))⟩
  ∀ (c : Fin m → k) (y : RatFunc k), IsConstVec c →
    y′ + psiF φ f * y = ∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i) →
    ∃ p : k[X], (p = 0 ∨ p.natDegree ≤ ci.N) ∧ y = φk p / φk (pm φ ci.H) ∧
      PolyParamRdeSolR (pm φ tp) (pm φ ci.a) (pm φ ci.b) (fun i => rm φ (ci.G i)) c p

/-! ### `coreG` with named pieces (equal to it by `rfl`) -/

section Named

variable (κ : Kind) (η₀ : K) {m : ℕ} (ci : CoreIn K m)

def cD : Poly K := lcmL fun i => (ci.G i).den
def cQd : Fin m → Poly K := fun i => CompPoly.CPolynomial.divR (cD ci) (ci.G i).den
def cQ0 : Fin m → Poly K := fun i =>
  CompPoly.CPolynomial.divR ((ci.G i).num * cQd ci i) (cD ci)
def cR : Fin m → Poly K := fun i => (ci.G i).num * cQd ci i - cD ci * cQ0 ci i
def cA : Poly K := ci.a * CompPoly.CPolynomial.C ci.a.leadingCoeff⁻¹
def cB : Poly K := ci.b * CompPoly.CPolynomial.C ci.a.leadingCoeff⁻¹
def cQ : Fin m → Poly K := fun i => cQ0 ci i * CompPoly.CPolynomial.C ci.a.leadingCoeff⁻¹
def cSteps : List (ChainStepX K m) :=
  stepsWitB (κ.tp η₀) (2 * (cA ci).natDegree + ci.N + 3) (ci.N : ℤ) (cA ci) (cB ci) (cQ ci)
def cFin : Poly K × Poly K × (Fin m → Poly K) :=
  stepsEndX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)
def cNBz : ℤ := (ci.N : ℤ) - stepsDropX (cSteps κ η₀ ci) (cA ci)
def cBack : (Fin m → Poly K) × Poly K :=
  stepsBackX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)

def cRounds (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) :
    Option (LStateX K m × List Q) :=
  if cNBz κ η₀ ci < 0 then some (zeroStateX (cFin κ η₀ ci).2.2, [])
  else if 0 < (cFin κ η₀ ci).2.1.natDegree then
    some (noCancel1G (κ.tp η₀) (cFin κ η₀ ci).2.1 (cNBz κ η₀ ci).toNat (cFin κ η₀ ci).2.2, [])
  else match κ with
    | .exp => expRounds η₀ ((cFin κ η₀ ci).2.1.coeff 0) below ((cNBz κ η₀ ci).toNat + 1)
        (liouInitX (cFin κ η₀ ci).2.2 (cNBz κ η₀ ci).toNat)
    | .prim => primRounds η₀ ((cFin κ η₀ ci).2.1.coeff 0) below ((cNBz κ η₀ ci).toNat + 1)
        (liouInitX (cFin κ η₀ ci).2.2 (cNBz κ η₀ ci).toNat)

def cBasis (S : LStateX K m) (hH : ci.H ≠ 0) : Fin (m + S.M) → Frac K :=
  Fin.append (fun i => Frac.mk ⟨(cBack κ η₀ ci).1 i, ci.H, hH⟩)
    (fun j => Frac.mk ⟨(cBack κ η₀ ci).2 * S.P j, ci.H, hH⟩)

def coreGAlt (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (f : Frac K) (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m × List Q) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  if ci.a = 0 then none else
  if !(linConsCheckX (cD ci) ci.G (cQd ci) (cQ0 ci) (cR ci) &&
      stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)) then none else
  if (cFin κ η₀ ci).1 ≠ 1 ∧ 0 ≤ cNBz κ η₀ ci then none else
  match cRounds κ η₀ ci below with
  | none => none
  | some (S, qs) =>
    if hH : ci.H = 0 then none else
    let rows := ansRowsX S (cR ci) (cSteps κ η₀ ci)
    let vec : Fin (m + (m + S.M)) → Frac K :=
      Fin.addCases (fun i => -g i) (fun j => (cBasis κ η₀ ci S hH j)′ + f * cBasis κ η₀ ci S hH j)
    match Risch.Linear.solveSel (Rat.castHom (Frac K)) ToRat.toRat? (m + (m + S.M)) rows.length
        (Risch.Linear.Arr.ofMatrix fun j l => Frac.C (rows.get l j)) (Array.ofFn vec) with
    | .inr _ => none
    | .inl W =>
      let ans : ParamRdeAns (Frac K) m :=
        ⟨m + S.M, cBasis κ η₀ ci S hH, rows.length, fun l j => Frac.C (rows.get l j),
          Risch.Linear.Arr.toVec _ W⟩
      if ansCheckX f g ans then some (ans, qs) else none

theorem coreG_eq_alt (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (f : Frac K) (g : Fin m → Frac K) :
    coreG κ η₀ below f g ci = coreGAlt κ η₀ ci below f g := rfl

/-- What `coreG` returning `some` means. -/
theorem coreG_eq_some (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (f : Frac K) (g : Fin m → Frac K) (ans : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : coreG κ η₀ below f g ci = some (ans, qs)) :
    ci.a ≠ 0 ∧ linConsCheckX (cD ci) ci.G (cQd ci) (cQ0 ci) (cR ci) = true ∧
      stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) = true ∧
      ¬ ((cFin κ η₀ ci).1 ≠ 1 ∧ 0 ≤ cNBz κ η₀ ci) ∧
      ∃ S, cRounds κ η₀ ci below = some (S, qs) ∧ ∃ hH : ci.H ≠ 0,
        ∃ W : Fin (ansRowsX S (cR ci) (cSteps κ η₀ ci)).length → Frac K,
          ans = ⟨m + S.M, cBasis κ η₀ ci S hH, (ansRowsX S (cR ci) (cSteps κ η₀ ci)).length,
            fun l j => Frac.C ((ansRowsX S (cR ci) (cSteps κ η₀ ci)).get l j), W⟩ := by
  rw [coreG_eq_alt] at h
  unfold coreGAlt at h
  by_cases ha0 : ci.a = 0
  · simp only [ha0, ↓reduceIte] at h; cases h
  simp only [ha0, ↓reduceIte] at h
  by_cases hchk : (!(linConsCheckX (cD ci) ci.G (cQd ci) (cQ0 ci) (cR ci) &&
      stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci))) = true
  · simp only [hchk, ↓reduceIte] at h; cases h
  simp only [hchk, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
  by_cases hfin : (cFin κ η₀ ci).1 ≠ 1 ∧ 0 ≤ cNBz κ η₀ ci
  · rw [if_pos hfin] at h; cases h
  rw [if_neg hfin] at h
  split at h
  · cases h
  rename_i S qs' hR
  by_cases hH : ci.H = 0
  · rw [dif_pos hH] at h; cases h
  rw [dif_neg hH] at h
  split at h
  · cases h
  rename_i W hW
  let _ : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  by_cases hans : ansCheckX f g
      ⟨m + S.M, cBasis κ η₀ ci S hH, (ansRowsX S (cR ci) (cSteps κ η₀ ci)).length,
        fun l j => Frac.C ((ansRowsX S (cR ci) (cSteps κ η₀ ci)).get l j),
        Risch.Linear.Arr.toVec _ W⟩ = true
  · rw [if_pos hans] at h
    cases h
    exact ⟨ha0, hchk.1, hchk.2, hfin, S, hR, hH, _, rfl⟩
  · rw [if_neg hans] at h
    cases h

/-- `coreG`'s answers pass `ansCheckX`. -/
theorem coreG_ansCheck (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (f : Frac K) (g : Fin m → Frac K) (ans : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : coreG κ η₀ below f g ci = some (ans, qs)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
    ansCheckX f g ans = true := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  rw [coreG_eq_alt] at h
  unfold coreGAlt at h
  by_cases ha0 : ci.a = 0
  · simp only [ha0, ↓reduceIte] at h; cases h
  simp only [ha0, ↓reduceIte] at h
  by_cases hchk : (!(linConsCheckX (cD ci) ci.G (cQd ci) (cQ0 ci) (cR ci) &&
      stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci))) = true
  · simp only [hchk, ↓reduceIte] at h; cases h
  simp only [hchk, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hfin : (cFin κ η₀ ci).1 ≠ 1 ∧ 0 ≤ cNBz κ η₀ ci
  · rw [if_pos hfin] at h; cases h
  rw [if_neg hfin] at h
  split at h
  · cases h
  rename_i S qs' hR
  by_cases hH : ci.H = 0
  · rw [dif_pos hH] at h; cases h
  rw [dif_neg hH] at h
  split at h
  · cases h
  rename_i W hW
  split_ifs at h with hans
  cases h
  exact hans

end Named

/-- **The executable LinearConstraints and divide-by-`g` rows, on constants**: they say
`Σ cᵢ·rᵢ = 0` and every divide-by-`g` constraint (`consRowsX_map` without `PipeData`). -/
theorem consRowsX_sat (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ} (r : Fin m → Poly K)
    (steps : List (ChainStepX K m)) (c : Fin m → k) (hc : IsConstVec c) :
    (∀ v ∈ consRowsX r steps, ∑ i, φ (v i) * c i = 0) ↔
      ∑ i, C (c i) * pm φ (r i) = 0 ∧
        ∀ v ∈ stepsCons (steps.map (ChainStepX.toModel φ)), ∑ i, C (c i) * v i = 0 := by
  classical
  set raw := (polyRowsX r) ++ (stepsConsX steps).flatMap polyRowsX
  have hrows : consRowsX r steps =
      ((Risch.Linear.constantSystemArr m (((raw.map fun v => ((v, (0 : K)) :
        Risch.Linear.Eqn K m))).map fun e => (Array.ofFn e.1, e.2)))).map
        fun e => Risch.Linear.Arr.toVec m e.1 := by
    unfold consRowsX; rw [List.map_map]; rfl
  have hmap := constRowsX_agree φ hD (raw.map fun v => (v, (0 : K)))
  simp only [List.map_map, Function.comp_def] at hmap
  set E : List (Risch.Linear.Eqn k m) := raw.map fun v => (fun j => φ (v j), (0 : k)) with hE
  have hE' : (raw.map fun v => ((v, (0 : K)) : Risch.Linear.Eqn K m)).map
      (fun e => (fun j => φ (e.1 j), φ e.2)) = E := by
    simp [hE, List.map_map, Function.comp_def]
  have hspec := Risch.Linear.constantSystem_spec E
  have h0 := Risch.Linear.constantSystem_rhs_zero E (by simp [hE])
  -- the executable rows, mapped, are the constant system's rows
  have hX : (consRowsX r steps).map (fun v j => φ (v j)) =
      (Risch.Linear.constantSystem E).map Prod.fst := by
    rw [hrows]
    have := constRowsX_agree φ hD (raw.map fun v => (v, (0 : K)))
    rw [hE'] at this
    rw [List.map_map] at this ⊢
    convert this using 2
  have hsat : (∀ v ∈ consRowsX r steps, ∑ i, φ (v i) * c i = 0) ↔
      Risch.Linear.Sat (Risch.Linear.constantSystem E) c := by
    constructor
    · intro H e he
      have hv : e.1 ∈ (consRowsX r steps).map (fun v j => φ (v j)) := by
        rw [hX]; exact List.mem_map_of_mem he
      obtain ⟨v, hv, hve⟩ := List.mem_map.mp hv
      rw [h0 e he, dotProduct, ← hve]
      exact H v hv
    · intro H v hv
      have hv' : (fun j => φ (v j)) ∈ (Risch.Linear.constantSystem E).map Prod.fst := by
        rw [← hX]; exact List.mem_map_of_mem hv
      obtain ⟨e, he, hev⟩ := List.mem_map.mp hv'
      have := H e he
      rw [h0 e he, dotProduct, hev] at this
      exact this
  rw [hsat, hspec.2 c hc]
  have hraw : Risch.Linear.Sat E c ↔ ∀ w ∈ raw, ∑ i, φ (w i) * c i = 0 := by
    simp only [Risch.Linear.Sat, hE, List.mem_map, dotProduct]
    constructor
    · intro H w hw; exact H _ ⟨w, hw, rfl⟩
    · rintro H e ⟨w, hw, rfl⟩; exact H w hw
  rw [hraw]
  have hpr : ∀ v : Fin m → Poly K, (∀ w ∈ polyRowsX v, ∑ i, φ (w i) * c i = 0) ↔
      ∑ i, C (c i) * pm φ (v i) = 0 := fun v => by
    rw [← polyRows_iff, ← polyRowsX_map]
    simp only [List.mem_map]
    constructor
    · rintro H _ ⟨w, hw, rfl⟩; exact H w hw
    · intro H w hw; exact H _ ⟨w, hw, rfl⟩
  rw [stepsConsX_agree]
  simp only [raw, List.mem_append, List.mem_flatMap, List.mem_map]
  constructor
  · intro H
    refine ⟨(hpr r).mp fun w hw => H w (Or.inl hw), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hpr u).mp fun w hw => H w (Or.inr ⟨u, hu, hw⟩)
  · rintro ⟨h1, h2⟩ w (hw | ⟨u, hu, hw⟩)
    · exact (hpr r).mpr h1 w hw
    · exact (hpr u).mpr (h2 _ ⟨u, hu, rfl⟩) w hw

/-- **The final state of `coreG` satisfies `FinalFwd`** in each of its three cases. -/
theorem cRounds_fwd (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (Good : Q → Prop)
    (hbelow : ∀ b' M rhs a qs, below b' M rhs = some (a, qs) → (∀ q ∈ qs, Good q) →
      (ParamRdeAns.map φ a).Spans (φ b') (fun l => φ (rhs l)))
    (hη : ∀ p : k[X], ((𝒟 (pm φ (κ.tp η₀))) p).degree ≤ p.degree)
    {m : ℕ} (ci : CoreIn K m) (S : LStateX K m) (qs : List Q)
    (hR : cRounds κ η₀ ci below = some (S, qs)) (hg : ∀ q ∈ qs, Good q)
    (hfin : ¬ ((cFin κ η₀ ci).1 ≠ 1 ∧ 0 ≤ cNBz κ η₀ ci)) :
    FinalFwd (pm φ (κ.tp η₀)) (pm φ (cFin κ η₀ ci).1) (pm φ (cFin κ η₀ ci).2.1)
      (fun i => pm φ ((cFin κ η₀ ci).2.2 i)) (cNBz κ η₀ ci) (S.toModel φ) := by
  unfold cRounds at hR
  by_cases hn : cNBz κ η₀ ci < 0
  · rw [if_pos hn] at hR
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hR)
    rw [zeroStateX_agree φ hD]
    exact zeroState_fwd _ _ _ _ hn
  have hn0 : 0 ≤ cNBz κ η₀ ci := by omega
  have ha1 : (cFin κ η₀ ci).1 = 1 := by
    by_contra h1; exact hfin ⟨h1, hn0⟩
  have hnb : cNBz κ η₀ ci = (((cNBz κ η₀ ci).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn0).symm
  rw [if_neg hn] at hR
  rw [ha1, pm_one, hnb]
  by_cases hd : 0 < (cFin κ η₀ ci).2.1.natDegree
  · rw [if_pos hd] at hR
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hR)
    rw [noCancel1G_agree φ hD]
    exact nc1State_fwd hη (by rwa [natDegree_pm]) _ _
  rw [if_neg hd] at hR
  set b := (cFin κ η₀ ci).2.1
  set qf := (cFin κ η₀ ci).2.2
  set nB := (cNBz κ η₀ ci).toNat
  have hb : pm φ b = C (φ (b.coeff 0)) := by
    have h0 : (pm φ b).natDegree = 0 := by rw [natDegree_pm]; omega
    rw [eq_C_of_natDegree_eq_zero h0, coeff_pm]
  rw [hb]
  intro c pf hpf
  have h1 := liouInit_fwdG hη (φ (b.coeff 0)) (fun i => pm φ (qf i)) nB c pf hpf
  rw [← liouInitX_agree φ hD] at h1
  have hdeg : ∀ l, (((liouInitX qf nB).toModel φ).Q l).degree < (nB + 1 : ℕ) := fun l => by
    show (pm φ (lowPartX nB (qf l))).degree < _
    rw [pm_lowPartX]
    exact degree_lowPart_lt nB _
  cases κ with
  | exp =>
    have hη' : pm φ (Kind.exp.tp η₀) = C (φ η₀) * X := by
      simp [Kind.tp]
    rw [hη'] at h1
    exact relG_zero (expRounds_fwd φ hD η₀ (b.coeff 0) below Good hbelow (nB + 1) _ S qs hR hg
      hdeg c pf h1)
  | prim =>
    have hη' : pm φ (Kind.prim.tp η₀) = C (φ η₀) := by
      simp [Kind.tp]
    rw [hη'] at h1
    exact relG_zero (primRounds_fwd φ hD η₀ (b.coeff 0) below Good hbelow (nB + 1) _ S qs hR hg
      hdeg c pf h1)

theorem coreG_spans (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (Good : Q → Prop)
    (hbelow : ∀ b' M rhs a qs, below b' M rhs = some (a, qs) → (∀ q ∈ qs, Good q) →
      (ParamRdeAns.map φ a).Spans (φ b') (fun l => φ (rhs l)))
    (hη : ∀ p : k[X], ((𝒟 (pm φ (κ.tp η₀))) p).degree ≤ p.degree)
    (hnc : ModelNoNewConstants (pm φ (κ.tp η₀)))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (hfront : CoreFront φ (κ.tp η₀) f g ci)
    (ans : ParamRdeAns (Frac K) m) (qs : List Q) (h : coreG κ η₀ below f g ci = some (ans, qs))
    (hg : ∀ q ∈ qs, Good q) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (pm φ (κ.tp η₀)))⟩
    (ParamRdeAns.map (psiF φ) ans).Spans (psiF φ f) (fun i => psiF φ (g i)) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (φk (pm φ (κ.tp η₀)))⟩
  obtain ⟨ha0, hlc, hok, hfin, S, hR, hH, W, rfl⟩ := coreG_eq_some κ η₀ ci below f g ans qs h
  intro c y hc hy
  -- the parameters are constants of `k`
  have hpre : ∀ i, ∃ c' : k, algebraMap k (RatFunc k) c' = c i := fun i => hnc (c i) (hc i)
  choose c' hc'e using hpre
  have hconst : ∀ x : k, x′ = 0 ↔ (algebraMap k (RatFunc k) x)′ = 0 := fun x => by
    show _ ↔ monomialDerivation _ _ = 0
    rw [monomialDerivation_algebraMap, map_eq_zero_iff _
      (FaithfulSMul.algebraMap_injective k (RatFunc k))]
  have hc' : IsConstVec c' := fun i => (hconst _).mpr (by rw [hc'e]; exact hc i)
  have hce : c = fun i => algebraMap k (RatFunc k) (c' i) := funext fun i => (hc'e i).symm
  subst hce
  -- the front end: `y = p/H`
  obtain ⟨p, hpN, hyp, hsolR⟩ := hfront c' y hc' hy
  -- LinearConstraints
  obtain ⟨qd', hd0, hqd, hdiv, hr⟩ :=
    linConsCheckX_map φ (cD ci) ci.G (cQd ci) (cQ0 ci) (cR ci) hlc
  obtain ⟨-, hr0, hpoly⟩ := (linearConstraints_sound (pm φ (κ.tp η₀)) (pm φ ci.a) (pm φ ci.b)
    (fun i => rm φ (ci.G i)) (pm φ (cD ci)) hd0 qd' hqd (fun i => pm φ (cQ0 ci i))
    (fun i => pm φ (cR ci i)) hdiv hr c' p).mp hsolR
  -- make `a` monic
  have hP : PolyParamRdeSol (pm φ (κ.tp η₀)) (pm φ (cA ci)) (pm φ (cB ci))
      (fun i => pm φ (cQ ci i)) (ci.N : ℤ) c' p := by
    refine ⟨hc', ?_, ?_⟩
    · rcases hpN with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by exact_mod_cast h0)
    · simp only [cA, cB, cQ, pm_mul, pm_C]
      have hsum : ∑ i, C (c' i) * (pm φ (cQ0 ci i) * C (φ ci.a.leadingCoeff⁻¹)) =
          (∑ i, C (c' i) * pm φ (cQ0 ci i)) * C (φ ci.a.leadingCoeff⁻¹) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, ← hpoly]
      ring
  -- the steps and the final state
  have hokM := stepsOkX_map φ (κ.tp η₀) hD (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) hok
  have hEnd := stepsEndX_agree φ (κ.tp η₀) hD (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)
  have hDrop := stepsDropX_agree φ (cSteps κ η₀ ci) (cA ci)
  have hBack := stepsBackX_agree φ (κ.tp η₀) hD (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)
  have hF := cRounds_fwd φ hD κ η₀ below Good hbelow hη ci S qs hR hg hfin
  have hS : FinalFwd (pm φ (κ.tp η₀))
      (stepsEnd (pm φ (κ.tp η₀)) ((cSteps κ η₀ ci).map (ChainStepX.toModel φ)) (pm φ (cA ci))
        (pm φ (cB ci)) fun i => pm φ (cQ ci i)).1
      (stepsEnd (pm φ (κ.tp η₀)) ((cSteps κ η₀ ci).map (ChainStepX.toModel φ)) (pm φ (cA ci))
        (pm φ (cB ci)) fun i => pm φ (cQ ci i)).2.1
      (stepsEnd (pm φ (κ.tp η₀)) ((cSteps κ η₀ ci).map (ChainStepX.toModel φ)) (pm φ (cA ci))
        (pm φ (cB ci)) fun i => pm φ (cQ ci i)).2.2
      ((ci.N : ℤ) - stepsDrop ((cSteps κ η₀ ci).map (ChainStepX.toModel φ)) (pm φ (cA ci)))
      (S.toModel φ) := by
    rw [hEnd, hDrop]; exact hF
  obtain ⟨e, he, hemb, hrows, hcons, hpe⟩ := core_steps_fwd _ _ _ _ _ hokM _ _ hS c' p hP
  rw [hBack] at hpe
  set e₀ : Fin S.M → k := e with hee
  -- the rows hold at `(c ; e)`
  have hrowsS : ∀ u ∈ S.rows, ∑ j, φ (u j) * e₀ j = 0 := fun u hu =>
    hrows _ (List.mem_map_of_mem (f := fun v j => φ (v j)) hu)
  have hconsS := (consRowsX_sat φ hD (cR ci) (cSteps κ η₀ ci) c' hc').mpr ⟨hr0, hcons⟩
  have hinner : ∀ w ∈ innerRowsX S (cR ci) (cSteps κ η₀ ci),
      ∑ j, φ (w j) * Fin.append c' e₀ j = 0 := by
    intro w hw
    unfold innerRowsX at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, zero_mul,
          Finset.sum_const_zero, zero_add]
        exact hrowsS u hu
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, Pi.single_apply, map_neg,
          apply_ite φ, map_one, map_zero, neg_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [show e₀ (S.emb i) = c' i from hemb i]
        ring
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact hconsS u hu
  have hans : ∀ v ∈ ansRowsX S (cR ci) (cSteps κ η₀ ci),
      ∑ j, φ (v j) * Fin.append c' (Fin.append c' e₀) j = 0 := by
    intro v hv
    unfold ansRowsX at hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, Pi.single_apply, map_neg,
        apply_ite φ, map_one, map_zero, neg_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply,
        Finset.sum_const_zero, add_zero]
      ring
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have := hinner w hw
      rw [Fin.sum_univ_add] at this
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, zero_mul,
        Finset.sum_const_zero, zero_add] at this ⊢
      exact this
  have hlift : ∀ j, Fin.append (fun i => algebraMap k (RatFunc k) (c' i))
      (Fin.append (fun i => algebraMap k (RatFunc k) (c' i))
        (fun l => algebraMap k (RatFunc k) (e₀ l))) j =
      algebraMap k (RatFunc k) (Fin.append c' (Fin.append c' e₀) j) := fun j => by
    refine Fin.addCases (fun i => ?_) (fun j' => ?_) j
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j'
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
  refine ⟨Fin.append (fun i => algebraMap k (RatFunc k) (c' i))
    (fun l => algebraMap k (RatFunc k) (e₀ l)), ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · rw [Fin.append_left]; exact (hconst _).mp (hc' i)
    · rw [Fin.append_right]; exact (hconst _).mp (he l)
  · intro l
    have hv := hans _ (List.get_mem (ansRowsX S (cR ci) (cSteps κ η₀ ci)) l)
    calc _ = algebraMap k (RatFunc k) (∑ j, φ ((ansRowsX S (cR ci) (cSteps κ η₀ ci)).get l j) *
          Fin.append c' (Fin.append c' e₀) j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, ← hlift j]
          exact congrArg (· * _) (psiF_C φ _)
      _ = 0 := by rw [hv, map_zero]
  · rw [hyp, hpe]
    show _ = ∑ j, Fin.append (fun i => algebraMap k (RatFunc k) (c' i))
      (fun l => algebraMap k (RatFunc k) (e₀ l)) j * psiF φ (cBasis κ η₀ ci S hH j)
    rw [Fin.sum_univ_add]
    simp only [cBasis, cBack, Fin.append_left, Fin.append_right, psiF_mk, rm_eq]
    rw [map_add, add_div, add_comm, map_mul, map_sum, map_sum, Finset.mul_sum, Finset.sum_div,
      Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← alg_mul_phi, mul_div_assoc]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← alg_mul_phi, pm_mul, map_mul]
      show φk (pm φ (stepsBackX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)).2) *
          (algebraMap k (RatFunc k) (e₀ l) * φk (pm φ (S.P l))) / φk (pm φ ci.H) = _
      ring

end Exec

end Risch.P11b

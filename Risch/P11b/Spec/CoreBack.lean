import Risch.P11b.Spec.CoreChain

/-!
# P11b: `coreG` in the model, backward (for S2's `W` solve)

The `W` solve of `coreG` succeeds once every constant vector in the kernel of the rows gives a
true solution. This file proves that direction stage by stage, in the model:

* `FinalBwd`: every constant `e` satisfying a final state's rows gives the solution `Σ eₗ·Pₗ` of
  the final problem. `zeroState_bwd`, `nc1State_bwd` (the loop keeps `q₀ = Dh + b·h + r`), and the
  rounds (`expRounds_bwd`, `primRounds_bwd`, from `expRound_bwd`/`primRound_bwd`, which need only
  the answers' checks, and `liouInit_bwdG`).
* `cRounds_bwd`: `coreG`'s final state satisfies `FinalBwd` in each of its three cases.
* `core_steps_bwd`: P10's `steps_bwd` with a final state.

Nothing here depends on the producers' witnesses being the right ones (`h`, bounds, splittings):
the review's I-1.
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

local notation "𝒟" η => Differential.implicitDeriv η

section Model

variable {k : Type*} [Field k] [CharZero k] [Differential k]

/-- A final state is sound: every constant `e` satisfying its rows gives the solution
`Σ eₗ·Pₗ` of the final problem `a·Dp + b·p = Σ e(emb i)·qᵢ`. -/
def FinalBwd (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) (S : LState k m) : Prop :=
  ∀ e : Fin S.M → k, IsConstVec e → RowsSat S.rows e →
    a * (𝒟 η) (∑ l, C (e l) * S.P l) + b * ∑ l, C (e l) * S.P l = ∑ i, C (e (S.emb i)) * q i

/-- **The negative-bound exit, backward.** -/
theorem zeroState_bwd (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) :
    FinalBwd η a b q (zeroStateM q) := by
  intro e he hrows
  have h := (rowsSat_coeffRowsM q e he).mp hrows
  simp only [zeroStateM, Pi.zero_apply, mul_zero, Finset.sum_const_zero, map_zero, add_zero,
    id]
  exact h.symm

/-- The NoCancel1 loop keeps `q₀ = Dh + b·h + r`. -/
theorem nc1Loop_lin (η b : k[X]) {m : ℕ} (q₀ : Fin m → k[X]) :
    ∀ (n : ℕ) (hq : (Fin m → k[X]) × (Fin m → k[X])),
      (∀ i, q₀ i = (𝒟 η) (hq.1 i) + b * hq.1 i + hq.2 i) →
      ∀ i, q₀ i = (𝒟 η) ((nc1Loop η b n hq).1 i) + b * (nc1Loop η b n hq).1 i +
        (nc1Loop η b n hq).2 i
  | 0, _, h => h
  | n + 1, hq, h => nc1Loop_lin η b q₀ n _ (fun i => by
      simp only [nc1Step, map_add]
      linear_combination h i)

/-- **ParamPolyRischDENoCancel1, backward.** -/
theorem nc1State_bwd (η b : k[X]) {m : ℕ} (N : ℕ) (q : Fin m → k[X]) :
    FinalBwd η 1 b q (nc1StateM η b N q) := by
  intro e he hrows
  set hq := nc1Loop η b (N + 1) (0, q)
  have hr : ∑ i, C (e i) * hq.2 i = 0 := (rowsSat_coeffRowsM _ e he).mp hrows
  have hlin := nc1Loop_lin η b q (N + 1) (0, q) (fun i => by simp)
  show 1 * (𝒟 η) (∑ l, C (e l) * hq.1 l) + b * ∑ l, C (e l) * hq.1 l = ∑ i, C (e i) * q i
  rw [one_mul, map_sum]
  simp only [implicitDeriv_C_mul_const η (he _)]
  calc _ = ∑ i, C (e i) * ((𝒟 η) (hq.1 i) + b * hq.1 i + hq.2 i) - ∑ i, C (e i) * hq.2 i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [hr, sub_zero]
        exact Finset.sum_congr rfl fun i _ => by rw [← hlin i]

/-- **The initial state of the rounds, backward**: a solution of the relation (any budget)
solves `Dp + b·p = Σ cᵢ·qᵢ`. -/
theorem liouInit_bwdG (η : k[X]) (b : k) {m : ℕ} (q : Fin m → k[X]) (n j : ℕ) (c : Fin m → k)
    (p : k[X]) (hr : RelG η b (liouInit q n) j c p) :
    (𝒟 η) p + C b * p = ∑ i, C (c i) * q i := by
  obtain ⟨e, he, hemb, hrows, p', -, hD, rfl⟩ := hr
  have hec : e = c := funext fun i => hemb i
  subst hec
  have hhigh := (rowsSat_liouInit q n e he).mp hrows
  have hlow : ∑ l, C (e l) * (liouInit q n).Q l = ∑ i, C (e i) * q i := by
    ext i
    rw [finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_C_mul]
    show ∑ l : Fin m, e l * (lowPart n (q l)).coeff i = _
    by_cases hi : i ≤ n
    · simp only [coeff_lowPart, hi, ↓reduceIte]; rfl
    · simp only [coeff_lowPart, hi, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact (hhigh i (by omega)).symm
  simp only [liouInit, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [hD, hlow]; rfl

/-- **Backward along the steps, with a final state.** -/
theorem core_steps_bwd (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) (steps : List (ChainStep k m))
    (hok : StepsOk η steps a b q) (S : LState k m)
    (hS : FinalBwd η (stepsEnd η steps a b q).1 (stepsEnd η steps a b q).2.1
      (stepsEnd η steps a b q).2.2 S)
    (e : Fin S.M → k) (he : IsConstVec e) (hrows : RowsSat S.rows e)
    (hcons : ∀ v ∈ stepsCons steps, ∑ i, C (e (S.emb i)) * v i = 0) :
    ∃ n', PolyParamRdeSol η a b q n' (fun i => e (S.emb i))
      ((stepsBack η steps a b q).2 * ∑ l, C (e l) * S.P l +
        ∑ i, C (e (S.emb i)) * (stepsBack η steps a b q).1 i) := by
  have hc : IsConstVec fun i => e (S.emb i) := fun i => he _
  exact steps_bwd η steps a b q hok _ _ hcons
    ⟨_, hc, Or.inr le_rfl, hS e he hrows⟩

end Model

section Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  {L : Type*} [Field L] [CharZero L] [Differential L] [DecidableEq L]

/-- A degree below `0` is the zero polynomial. -/
theorem eq_zero_of_degree_lt_zero {p : L[X]} (h : p.degree < ((0 : ℕ) : WithBot ℕ)) : p = 0 := by
  by_contra hne
  rw [degree_eq_natDegree hne] at h
  exact absurd h (by exact_mod_cast Nat.not_lt_zero _)

/-- **The exp rounds, backward**: along a successful run, a solution of the final state's
relation is one of the initial state's, and the final `Q`s vanish. Only the answers' checks
(made by `expRounds` itself) are used. -/
theorem expRounds_bwd (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) {m : ℕ} :
    ∀ (j : ℕ) (S S' : LStateX K m) (qs : List Q), expRounds η₀ b₀ below j S = some (S', qs) →
      (∀ l, ((S.toModel φ).Q l).degree < j) →
      (∀ c p, RelE (φ η₀) (φ b₀) (S'.toModel φ) 0 c p → RelE (φ η₀) (φ b₀) (S.toModel φ) j c p) ∧
        ∀ l, (S'.toModel φ).Q l = 0
  | 0, S, S', qs, h, hQ => by
    simp only [expRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨fun _ _ hr => hr, fun l => eq_zero_of_degree_lt_zero (hQ l)⟩
  | j + 1, S, S', qs, h, hQ => by
    simp only [expRounds] at h
    split at h
    · cases h
    rename_i a qs₀ ha
    split_ifs at h with hc
    obtain ⟨⟨S'', r⟩, hrest, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hq : (S.toModel φ).query j = fun l => φ ((S.Q l).coeff j) := toModel_query φ S j
    have hb : φ (b₀ + (j : K) * η₀) = φ b₀ + (j : L) * φ η₀ := by
      rw [map_add, map_mul, map_natCast]
    have hchk : (ParamRdeAns.map φ a).Check (φ b₀ + (j : L) * φ η₀) ((S.toModel φ).query j) := by
      rw [hq, ← hb]
      exact (ParamRdeAns.check_map_iff φ hD _ _ a).mpr ((ansCheckX_iff _ _ _).mp hc)
    have hdeg : ∀ l, (((nextExp S j a).toModel φ).Q l).degree < j := by
      rw [nextExp_agree]
      exact nextE_Q_deg _ j _ (fun l => by exact_mod_cast hQ l)
    obtain ⟨ih1, ih2⟩ := expRounds_bwd φ hD η₀ b₀ below j _ S'' r hrest hdeg
    refine ⟨fun c p hr => ?_, ih2⟩
    have h' := ih1 c p hr
    rw [nextExp_agree] at h'
    exact expRound_bwd (φ η₀) (φ b₀) (S.toModel φ) j _ hchk c p h'

/-- **The primitive rounds, backward.** -/
theorem primRounds_bwd (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) {m : ℕ} :
    ∀ (j : ℕ) (S S' : LStateX K m) (qs : List Q), primRounds η₀ b₀ below j S = some (S', qs) →
      (∀ l, ((S.toModel φ).Q l).degree < j) →
      (∀ c p, RelP (φ η₀) (φ b₀) (S'.toModel φ) 0 c p → RelP (φ η₀) (φ b₀) (S.toModel φ) j c p) ∧
        ∀ l, (S'.toModel φ).Q l = 0
  | 0, S, S', qs, h, hQ => by
    simp only [primRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨fun _ _ hr => hr, fun l => eq_zero_of_degree_lt_zero (hQ l)⟩
  | j + 1, S, S', qs, h, hQ => by
    simp only [primRounds] at h
    split at h
    · cases h
    rename_i a qs₀ ha
    split_ifs at h with hc
    obtain ⟨⟨S'', r⟩, hrest, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hq : (S.toModel φ).query j = fun l => φ ((S.Q l).coeff j) := toModel_query φ S j
    have hchk : (ParamRdeAns.map φ a).Check (φ b₀) ((S.toModel φ).query j) := by
      rw [hq]
      exact (ParamRdeAns.check_map_iff φ hD _ _ a).mpr ((ansCheckX_iff _ _ _).mp hc)
    have hdeg : ∀ l, (((S.next η₀ j a).toModel φ).Q l).degree < j := by
      rw [LStateX.next_agree]
      exact next_Q_deg _ _ j _ (fun l => by exact_mod_cast hQ l)
    obtain ⟨ih1, ih2⟩ := primRounds_bwd φ hD η₀ b₀ below j _ S'' r hrest hdeg
    refine ⟨fun c p hr => ?_, ih2⟩
    have h' := ih1 c p hr
    rw [LStateX.next_agree] at h'
    exact primRound_bwd (φ η₀) (φ b₀) (S.toModel φ) j _ hchk c p h'

/-- A state whose `Q`s vanish: constant `e` satisfying its rows gives a solution of its relation
with budget `0`. -/
theorem relG_of_Q_zero (η : L[X]) (b : L) {m : ℕ} (S : LState L m) (hQ : ∀ l, S.Q l = 0)
    (e : Fin S.M → L) (he : IsConstVec e) (hrows : RowsSat S.rows e) :
    RelG η b S 0 (fun i => e (S.emb i)) (∑ l, C (e l) * S.P l) :=
  ⟨e, he, fun _ => rfl, hrows, 0, by simp, by simp [hQ], by rw [add_zero]⟩

variable (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (κ : Kind) (η₀ : K)
  (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))

include hD in
/-- **The final state of `coreG` satisfies `FinalBwd`** in each of its three cases. -/
theorem cRounds_bwd {m : ℕ} (ci : CoreIn K m) (S : LStateX K m) (qs : List Q)
    (hR : cRounds κ η₀ ci below = some (S, qs))
    (hfin : ¬ ((cFin κ η₀ ci).1 ≠ 1 ∧ 0 ≤ cNBz κ η₀ ci)) :
    FinalBwd (pm φ (κ.tp η₀)) (pm φ (cFin κ η₀ ci).1) (pm φ (cFin κ η₀ ci).2.1)
      (fun i => pm φ ((cFin κ η₀ ci).2.2 i)) (S.toModel φ) := by
  unfold cRounds at hR
  by_cases hn : cNBz κ η₀ ci < 0
  · simp only [hn, ↓reduceIte] at hR
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hR)
    rw [zeroStateX_agree φ hD]
    exact zeroState_bwd _ _ _ _
  have hn0 : 0 ≤ cNBz κ η₀ ci := by omega
  have ha1 : (cFin κ η₀ ci).1 = 1 := by
    by_contra h1; exact hfin ⟨h1, hn0⟩
  simp only [hn, ↓reduceIte] at hR
  rw [ha1, pm_one]
  by_cases hd : 0 < (cFin κ η₀ ci).2.1.natDegree
  · simp only [hd, ↓reduceIte] at hR
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hR)
    rw [noCancel1G_agree φ hD]
    exact nc1State_bwd _ _ _ _
  simp only [hd, ↓reduceIte] at hR
  set b := (cFin κ η₀ ci).2.1
  set qf := (cFin κ η₀ ci).2.2
  set nB := (cNBz κ η₀ ci).toNat
  have hb : pm φ b = C (φ (b.coeff 0)) := by
    have h0 : (pm φ b).natDegree = 0 := by rw [natDegree_pm]; omega
    rw [eq_C_of_natDegree_eq_zero h0, coeff_pm]
  rw [hb]
  intro e he hrows
  have hdeg : ∀ l, (((liouInitX qf nB).toModel φ).Q l).degree < (nB + 1 : ℕ) := fun l => by
    show (pm φ (lowPartX nB (qf l))).degree < _
    rw [pm_lowPartX]
    exact degree_lowPart_lt nB _
  have hfinal : ∀ (η : L[X]), (∀ c p, RelG η (φ (b.coeff 0)) (S.toModel φ) 0 c p →
      RelG η (φ (b.coeff 0)) ((liouInitX qf nB).toModel φ) (nB + 1) c p) →
      (∀ l, (S.toModel φ).Q l = 0) → η = pm φ (κ.tp η₀) →
      1 * (𝒟 (pm φ (κ.tp η₀))) (∑ l, C (e l) * (S.toModel φ).P l) +
        C (φ (b.coeff 0)) * ∑ l, C (e l) * (S.toModel φ).P l =
        ∑ i, C (e ((S.toModel φ).emb i)) * pm φ (qf i) := by
    intro η hbwd hQ0 hη
    subst hη
    have h1 := hbwd _ _ (relG_of_Q_zero _ _ (S.toModel φ) hQ0 e he hrows)
    rw [liouInitX_agree φ hD] at h1
    rw [one_mul]
    exact liouInit_bwdG _ _ _ nB (nB + 1) _ _ h1
  cases κ with
  | exp =>
    have hη' : pm φ (Kind.exp.tp η₀) = C (φ η₀) * X := by
      simp [Kind.tp]
    obtain ⟨hb1, hb2⟩ := expRounds_bwd φ hD η₀ (b.coeff 0) below (nB + 1) _ S qs hR hdeg
    exact hfinal _ (fun c p h => by rw [hη'] at h ⊢; exact hb1 c p h) hb2 rfl
  | prim =>
    have hη' : pm φ (Kind.prim.tp η₀) = C (φ η₀) := by
      simp [Kind.tp]
    obtain ⟨hb1, hb2⟩ := primRounds_bwd φ hD η₀ (b.coeff 0) below (nB + 1) _ S qs hR hdeg
    exact hfinal _ (fun c p h => by rw [hη'] at h ⊢; exact hb1 c p h) hb2 rfl

end Exec

end Risch.P11b

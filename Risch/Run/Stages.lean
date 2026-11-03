import Risch.Run.Witness
import Risch.Run.Chain

/-!
# Executable pipeline stages and their agreement (ADR 0005 P10b, A4–A12)

The CompPoly stages of one parametric-RDE / LimitedIntegrate run, each with its agreement lemma:
- the next problem after the normal denominator (A4);
- the LinearConstraints division and rows (A5, A6);
- the bound (A7);
- the divide-by-`g` and SPDE steps (A8–A12).

`ChainStepX`, with `stepsOkX`, `stepsEndX`, `stepsDropX`, `stepsBackX` and `stepsConsX`, is the
executable step list. `stepsOkX_map` and its companions say it is the model's `ChainStep` list.
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [DecidableEq K] [Differential K] {L : Type*} [Field L]
  [Differential L]

/-! ### The next problem after the normal denominator (A4) -/

/-- `a = d_n·h`, `b = −d_n·Dh`, `gᵢ ↦ d_n·h²·gᵢ` (as fractions, not normalized). -/
def ndNextX (η : Poly K) {m : ℕ} (ev : ParamNormalDenomEvX K m) (g : Fin m → RatFn K) :
    Poly K × Poly K × (Fin m → RatFn K) :=
  (ev.sd.dn * ev.h, -(ev.sd.dn * Poly.polyDM η ev.h),
    fun i => ⟨ev.sd.dn * ev.h ^ 2 * (g i).num, (g i).den, (g i).den_ne_zero⟩)

/-- **(C) A4.** -/
theorem ndNextX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) {m : ℕ}
    (ev : ParamNormalDenomEvX K m) (g : Fin m → RatFn K) :
    pm φ (ndNextX η ev g).1 = pm φ ev.sd.dn * pm φ ev.h ∧
      pm φ (ndNextX η ev g).2.1 =
        -(pm φ ev.sd.dn * Differential.implicitDeriv (pm φ η) (pm φ ev.h)) ∧
      ∀ i, rm φ ((ndNextX η ev g).2.2 i) =
        algebraMap L[X] (RatFunc L) (pm φ ev.sd.dn * pm φ ev.h ^ 2) * rm φ (g i) := by
  refine ⟨pm_mul _ _ _, by simp [ndNextX, pm_polyDM φ hD], fun i => ?_⟩
  simp only [ndNextX, rm_eq, pm_mul, pm_pow, map_mul, map_pow]
  ring

/-! ### LinearConstraints (A5, A6) -/

def linConsCheckX {m : ℕ} (d : Poly K) (g : Fin m → RatFn K) (qd q r : Fin m → Poly K) : Bool :=
  d != 0 && (List.finRange m).all fun i =>
    d == (g i).den * qd i && (g i).num * qd i == d * q i + r i &&
      (r i == 0 || (r i).natDegree < d.natDegree)

/-- **(T) A5** (no `hnorm`: the quotients are rescaled). -/
theorem linConsCheckX_map (φ : K →+* L) {m : ℕ} (d : Poly K) (g : Fin m → RatFn K)
    (qd q r : Fin m → Poly K) (h : linConsCheckX d g qd q r = true) :
    ∃ qd' : Fin m → L[X], pm φ d ≠ 0 ∧ (∀ i, pm φ d = (rm φ (g i)).denom * qd' i) ∧
      (∀ i, (rm φ (g i)).num * qd' i = pm φ d * pm φ (q i) + pm φ (r i)) ∧
      ∀ i, pm φ (r i) = 0 ∨ (pm φ (r i)).natDegree < (pm φ d).natDegree := by
  simp only [linConsCheckX, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hall⟩ := h
  choose c hc using fun i => rm_num_den_eq φ (g i)
  refine ⟨fun i => c i * pm φ (qd i), fun h0 => hd ((pm_eq_zero_iff φ _).mp h0),
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [(hall i).1.1, pm_mul, (hc i).2]; ring
  · have := congrArg (pm φ) (hall i).1.2
    rw [pm_mul, pm_add, pm_mul, (hc i).1] at this
    rw [← this]; ring
  · rcases (hall i).2 with h0 | h0
    · left; rw [h0, pm_zero]
    · right; rwa [natDegree_pm, natDegree_pm]

/-- The constraint rows: the coefficients `j < N` of the `rᵢ`. -/
def linRowsX {m : ℕ} (r : Fin m → Poly K) (N : ℕ) : List (Fin m → K) :=
  (List.range N).map fun j i => (r i).coeff j

/-- **(C) A6** (`hN` allows `rᵢ = 0`, review L-1). -/
theorem linRowsX_agree (φ : K →+* L) {m : ℕ} (r : Fin m → Poly K) (N : ℕ)
    (hN : ∀ i, r i = 0 ∨ (r i).natDegree < N) (c : Fin m → L) :
    (∀ v ∈ linRowsX r N, ∑ i, φ (v i) * c i = 0) ↔ ∑ i, C (c i) * pm φ (r i) = 0 := by
  have hcoeff : ∀ j, (∑ i, C (c i) * pm φ (r i)).coeff j = ∑ i, φ ((r i).coeff j) * c i :=
    fun j => by
      rw [finset_sum_coeff]
      exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_pm, mul_comm]
  constructor
  · intro H
    ext j
    rw [hcoeff, coeff_zero]
    by_cases hj : j < N
    · exact H _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [← coeff_pm]
      rcases hN i with h0 | h0
      · rw [h0, pm_zero, coeff_zero, zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pm]; omega), zero_mul]
  · intro H v hv
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
    have := congrArg (fun p => p.coeff j) H
    simpa [hcoeff] using this

/-! ### The bound (A7) -/

/-- `ν∞(gᵢ) = deg den − deg num` of a representative. -/
def nuX (f : RatFn K) : ℤ := (f.den.natDegree : ℤ) - f.num.natDegree

/-- `μ`: the minimum of `ν∞` over the nonzero `gᵢ` (`0` if there are none). -/
def muX {m : ℕ} (g : Fin m → RatFn K) : ℤ :=
  let l := (List.finRange m).filterMap fun i => if (g i).num = 0 then none else some (nuX (g i))
  l.foldr min (l.foldr max 0)

def limIntBoundX {m : ℕ} (h : Poly K) (g : Fin m → RatFn K) : ℤ :=
  (h.natDegree : ℤ) + max 0 (1 - muX g)

theorem foldr_min_le (l : List ℤ) (b x : ℤ) (hx : x ∈ l) : l.foldr min b ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

/-- `ν∞` is representation-invariant after mapping. -/
theorem nuX_eq (φ : K →+* L) (f : RatFn K) (hf : rm φ f ≠ 0) :
    nuX f = ((rm φ f).denom.natDegree : ℤ) - (rm φ f).num.natDegree := by
  obtain ⟨c, h1, h2⟩ := rm_num_den_eq φ f
  have hnum : (rm φ f).num ≠ 0 := RatFunc.num_ne_zero hf
  have hc : c ≠ 0 := by
    rintro rfl; rw [mul_zero, pm_eq_zero_iff] at h2; exact f.den_ne_zero h2
  rw [nuX, ← natDegree_pm φ, ← natDegree_pm φ f.num, h1, h2,
    natDegree_mul (RatFunc.denom_ne_zero _) hc, natDegree_mul hnum hc]
  push_cast; ring

/-- **(V) A7.** -/
theorem limIntBoundX_agree (φ : K →+* L) {m : ℕ} (h : Poly K) (g : Fin m → RatFn K) :
    (∀ i, rm φ (g i) ≠ 0 →
      muX g ≤ ((rm φ (g i)).denom.natDegree : ℤ) - (rm φ (g i)).num.natDegree) ∧
    limIntBoundX h g = ((pm φ h).natDegree : ℤ) + max 0 (1 - muX g) := by
  refine ⟨fun i hi => ?_, by rw [limIntBoundX, natDegree_pm]⟩
  rw [← nuX_eq φ _ hi]
  refine foldr_min_le _ _ _ (List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  have : (g i).num ≠ 0 := by
    intro h0; apply hi; rw [rm_eq, h0, pm_zero, map_zero, zero_div]
  simp [this]

/-! ### Divide-by-`g` and SPDE (A8–A12) -/

inductive LIStepX (K : Type*) [Field K] where
  | div (G : GcdEvX K)
  | spde (s t : Poly K)

noncomputable def LIStepX.toModel (φ : K →+* L) : LIStepX K → LIStep L
  | .div G => .div (G.toModel φ)
  | .spde s t => .spde (pm φ s) (pm φ t)

def LIStepX.validX : LIStepX K → Poly K × Poly K → Bool
  | .div G, (a, b) => G.check a b && G.g.leadingCoeff == 1 && a != 0
  | .spde s t, (a, b) => s * a + t * b == 1 && 0 < a.natDegree

def LIStepX.applyX (η : Poly K) : LIStepX K → Poly K × Poly K → Poly K × Poly K
  | .div G, _ => (G.qa, G.qb)
  | .spde _ _, (a, b) => (a, b + Poly.polyDM η a)

/-- **(T) A8.** -/
theorem LIStepX.valid_map (φ : K →+* L) (st : LIStepX K) (ab : Poly K × Poly K)
    (h : st.validX ab = true) :
    (st.toModel φ).Valid (pm φ ab.1, pm φ ab.2) ∧
      (match st with
        | .div _ => pm φ ab.1 ≠ 0
        | .spde _ _ => 0 < (pm φ ab.1).natDegree) := by
  obtain ⟨a, b⟩ := ab
  cases st with
  | div G =>
    simp only [LIStepX.validX, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨hG, hm⟩, ha⟩ := h
    have := GcdEvX.check_map φ a b G hG
    exact ⟨⟨this.1, this.2 hm⟩, fun h0 => ha ((pm_eq_zero_iff φ _).mp h0)⟩
  | spde s t =>
    simp only [LIStepX.validX, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hst, ha⟩ := h
    refine ⟨?_, by rwa [natDegree_pm]⟩
    show pm φ s * pm φ a + pm φ t * pm φ b = 1
    rw [← pm_mul, ← pm_mul, ← pm_add, hst, pm_one]

/-- **(C) A9.** -/
theorem LIStepX.apply_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K)
    (st : LIStepX K) (ab : Poly K × Poly K) :
    (pm φ (st.applyX η ab).1, pm φ (st.applyX η ab).2) =
      (st.toModel φ).apply (pm φ η) (pm φ ab.1, pm φ ab.2) := by
  obtain ⟨a, b⟩ := ab
  cases st with
  | div G => rfl
  | spde s t => simp [LIStepX.applyX, LIStepX.toModel, LIStep.apply, pm_polyDM φ hD]

def divQCheckX {m : ℕ} (a : Poly K) (G : GcdEvX K) (q sq tq : Fin m → Poly K) : Bool :=
  a != 0 && (List.finRange m).all fun i =>
    q i == G.g * sq i + tq i && (tq i == 0 || (tq i).natDegree < G.g.natDegree)

/-- **(T) A10.** -/
theorem divQCheckX_map (φ : K →+* L) {m : ℕ} (a : Poly K) (G : GcdEvX K)
    (q sq tq : Fin m → Poly K) (h : divQCheckX a G q sq tq = true) :
    pm φ a ≠ 0 ∧ (∀ i, pm φ (q i) = pm φ G.g * pm φ (sq i) + pm φ (tq i)) ∧
      ∀ i, pm φ (tq i) = 0 ∨ (pm φ (tq i)).natDegree < (pm φ G.g).natDegree := by
  simp only [divQCheckX, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hall⟩ := h
  refine ⟨fun h0 => ha ((pm_eq_zero_iff φ _).mp h0), fun i => by rw [(hall i).1, pm_add, pm_mul],
    fun i => ?_⟩
  rcases (hall i).2 with h0 | h0
  · left; rw [h0, pm_zero]
  · right; rwa [natDegree_pm, natDegree_pm]

def spdeQCheckX {m : ℕ} (a b : Poly K) (q r z : Fin m → Poly K) : Bool :=
  0 < a.natDegree && (List.finRange m).all fun i =>
    q i == a * z i + b * r i && (r i == 0 || (r i).natDegree < a.natDegree)

/-- **(T) A11.** -/
theorem spdeQCheckX_map (φ : K →+* L) {m : ℕ} (a b : Poly K) (q r z : Fin m → Poly K)
    (h : spdeQCheckX a b q r z = true) :
    0 < (pm φ a).natDegree ∧
    (∀ i, pm φ (q i) = pm φ a * pm φ (z i) + pm φ b * pm φ (r i)) ∧
      ∀ i, pm φ (r i) = 0 ∨ (pm φ (r i)).natDegree < (pm φ a).natDegree := by
  simp only [spdeQCheckX, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hall⟩ := h
  refine ⟨by rwa [natDegree_pm], fun i => by rw [(hall i).1, pm_add, pm_mul, pm_mul],
    fun i => ?_⟩
  rcases (hall i).2 with h0 | h0
  · left; rw [h0, pm_zero]
  · right; rwa [natDegree_pm, natDegree_pm]

/-- **(C) A12.** -/
theorem spdeNextQ_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) {m : ℕ}
    (r z : Fin m → Poly K) (i : Fin m) :
    pm φ (z i - Poly.polyDM η (r i)) =
      pm φ (z i) - Differential.implicitDeriv (pm φ η) (pm φ (r i)) := by
  rw [pm_sub, pm_polyDM φ hD]

/-! ### The executable step list and its agreement with the model's -/

inductive ChainStepX (K : Type*) [Field K] (m : ℕ) where
  | div (G : GcdEvX K) (sq tq : Fin m → Poly K)
  | spde (s t : Poly K) (r z : Fin m → Poly K)

noncomputable def ChainStepX.toModel (φ : K →+* L) {m : ℕ} : ChainStepX K m → ChainStep L m
  | .div G sq tq => .div (G.toModel φ) (fun i => pm φ (sq i)) (fun i => pm φ (tq i))
  | .spde s t r z => .spde (pm φ s) (pm φ t) (fun i => pm φ (r i)) (fun i => pm φ (z i))

def stepsOkX (η : Poly K) {m : ℕ} : List (ChainStepX K m) → Poly K → Poly K → (Fin m → Poly K) →
    Bool
  | [], _, _, _ => true
  | .div G sq tq :: rest, a, b, q =>
    (LIStepX.div G).validX (a, b) && divQCheckX a G q sq tq && stepsOkX η rest G.qa G.qb sq
  | .spde s t r z :: rest, a, b, q =>
    (LIStepX.spde s t).validX (a, b) && spdeQCheckX a b q r z &&
      stepsOkX η rest a (b + Poly.polyDM η a) (fun i => z i - Poly.polyDM η (r i))

def stepsEndX (η : Poly K) {m : ℕ} : List (ChainStepX K m) → Poly K → Poly K → (Fin m → Poly K) →
    Poly K × Poly K × (Fin m → Poly K)
  | [], a, b, q => (a, b, q)
  | .div G sq _ :: rest, _, _, _ => stepsEndX η rest G.qa G.qb sq
  | .spde _ _ r z :: rest, a, b, _ =>
    stepsEndX η rest a (b + Poly.polyDM η a) (fun i => z i - Poly.polyDM η (r i))

def stepsDropX {m : ℕ} : List (ChainStepX K m) → Poly K → ℕ
  | [], _ => 0
  | .div G _ _ :: rest, _ => stepsDropX rest G.qa
  | .spde _ _ _ _ :: rest, a => a.natDegree + stepsDropX rest a

def stepsBackX (η : Poly K) {m : ℕ} : List (ChainStepX K m) → Poly K → Poly K →
    (Fin m → Poly K) → (Fin m → Poly K) × Poly K
  | [], _, _, _ => (0, 1)
  | .div G sq _ :: rest, _, _, _ => stepsBackX η rest G.qa G.qb sq
  | .spde _ _ r z :: rest, a, b, _ =>
    let back := stepsBackX η rest a (b + Poly.polyDM η a) (fun i => z i - Poly.polyDM η (r i))
    (fun i => a * back.1 i + r i, a * back.2)

def stepsConsX {m : ℕ} : List (ChainStepX K m) → List (Fin m → Poly K)
  | [] => []
  | .div _ _ tq :: rest => tq :: stepsConsX rest
  | .spde _ _ _ _ :: rest => stepsConsX rest

section StepsAgree

variable (φ : K →+* L) (η : Poly K) {m : ℕ}

theorem stepsOkX_map (hD : ∀ x, φ x′ = (φ x)′) : ∀ (St : List (ChainStepX K m)) (a b : Poly K) (q : Fin m → Poly K),
    stepsOkX η St a b q = true →
      StepsOk (pm φ η) (St.map (ChainStepX.toModel φ)) (pm φ a) (pm φ b) (fun i => pm φ (q i))
  | [], _, _, _, _ => trivial
  | .div G sq tq :: rest, a, b, q, h => by
    simp only [stepsOkX, Bool.and_eq_true] at h
    obtain ⟨⟨hv, hq⟩, hrest⟩ := h
    obtain ⟨⟨hG, hm⟩, -⟩ := LIStepX.valid_map φ (.div G) (a, b) hv
    obtain ⟨ha, hq1, hq2⟩ := divQCheckX_map φ a G q sq tq hq
    exact ⟨hG, hm, ha, hq1, hq2, stepsOkX_map hD rest G.qa G.qb sq hrest⟩
  | .spde s t r z :: rest, a, b, q, h => by
    simp only [stepsOkX, Bool.and_eq_true] at h
    obtain ⟨⟨hv, hq⟩, hrest⟩ := h
    obtain ⟨hst, -⟩ := LIStepX.valid_map φ (.spde s t) (a, b) hv
    obtain ⟨ha, hq1, hq2⟩ := spdeQCheckX_map φ a b q r z hq
    refine ⟨hst, ha, hq1, hq2, ?_⟩
    have := stepsOkX_map hD rest a (b + Poly.polyDM η a) (fun i => z i - Poly.polyDM η (r i)) hrest
    simpa [pm_polyDM φ hD] using this

theorem stepsEndX_agree (hD : ∀ x, φ x′ = (φ x)′) : ∀ (St : List (ChainStepX K m)) (a b : Poly K) (q : Fin m → Poly K),
    stepsEnd (pm φ η) (St.map (ChainStepX.toModel φ)) (pm φ a) (pm φ b) (fun i => pm φ (q i)) =
      (pm φ (stepsEndX η St a b q).1, pm φ (stepsEndX η St a b q).2.1,
        fun i => pm φ ((stepsEndX η St a b q).2.2 i))
  | [], _, _, _ => rfl
  | .div G sq tq :: rest, _, _, _ => stepsEndX_agree hD rest G.qa G.qb sq
  | .spde s t r z :: rest, a, b, q => by
    have := stepsEndX_agree hD rest a (b + Poly.polyDM η a) (fun i => z i - Poly.polyDM η (r i))
    simp only [pm_add, pm_sub, pm_polyDM φ hD] at this
    exact this

theorem stepsDropX_agree : ∀ (St : List (ChainStepX K m)) (a : Poly K),
    stepsDrop (St.map (ChainStepX.toModel φ)) (pm φ a) = stepsDropX St a
  | [], _ => rfl
  | .div G sq tq :: rest, _ => stepsDropX_agree rest G.qa
  | .spde s t r z :: rest, a => by
    simp only [List.map_cons, ChainStepX.toModel, stepsDrop, stepsDropX, natDegree_pm,
      stepsDropX_agree rest a]

theorem stepsBackX_agree (hD : ∀ x, φ x′ = (φ x)′) : ∀ (St : List (ChainStepX K m)) (a b : Poly K) (q : Fin m → Poly K),
    stepsBack (pm φ η) (St.map (ChainStepX.toModel φ)) (pm φ a) (pm φ b) (fun i => pm φ (q i)) =
      (fun i => pm φ ((stepsBackX η St a b q).1 i), pm φ (stepsBackX η St a b q).2)
  | [], _, _, _ => by simp [stepsBack, stepsBackX]; rfl
  | .div G sq tq :: rest, _, _, _ => stepsBackX_agree hD rest G.qa G.qb sq
  | .spde s t r z :: rest, a, b, q => by
    have := stepsBackX_agree hD rest a (b + Poly.polyDM η a) (fun i => z i - Poly.polyDM η (r i))
    simp only [pm_add, pm_sub, pm_polyDM φ hD] at this
    simp only [List.map_cons, ChainStepX.toModel, stepsBack, stepsBackX, this, pm_add, pm_mul]

theorem stepsConsX_agree : ∀ (St : List (ChainStepX K m)),
    stepsCons (St.map (ChainStepX.toModel φ)) = (stepsConsX St).map fun v i => pm φ (v i)
  | [] => rfl
  | .div G sq tq :: rest => by
    simp [ChainStepX.toModel, stepsCons, stepsConsX, stepsConsX_agree rest]
  | .spde s t r z :: rest => by
    simp [ChainStepX.toModel, stepsCons, stepsConsX, stepsConsX_agree rest]

end StepsAgree

end Risch.Run

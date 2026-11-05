import Risch.P11b.Spec.Rounds
import Risch.P11b.Spec.NoCancel1
import Risch.Run.Chain

/-!
# P11b: the final stages of `coreG` in the model (forward direction, for S1's spanning)

After the divide-by-gcd / ParSPDE steps, `coreG` ends in one of three states. Each lemma here says
that every bounded solution `p_fin` of the final problem is `Σ eₗ·Pₗ` for constants `e` that
extend `c` and satisfy the state's rows (`FinalFwd`). Only this direction is needed: the answer's
sound direction is checked at run time (`ansCheckX`).

* `zeroState_fwd`: the bound is negative, so `p_fin = 0` and `Σ cᵢ·qᵢ = 0` (rows of
  ConstantSystem on the coefficients, Lemma 7.1.2).
* `nc1State_fwd`: `a = 1`, `deg b > 0` (ParamPolyRischDENoCancel1, p.234; `nc1_exact`).
* `liouInit_fwdG`: the initial state of the cancellation rounds (`a = 1`, `b ∈ k`), for any
  `Dt = η` that does not raise degrees (P9's `liouInit_rel`, with `b`).
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run
open scoped Differential

local notation "𝒟" η => Differential.implicitDeriv η

variable {k : Type*} [Field k] [Differential k]

/-- What the final state must satisfy: every bounded solution of the final problem `(a, b, q)`
is `Σ eₗ·Pₗ` with constant `e` extending `c` and satisfying the rows. -/
def FinalFwd (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) (n : ℤ) (S : LState k m) : Prop :=
  ∀ c pf, PolyParamRdeSol η a b q n c pf →
    ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧ RowsSat S.rows e ∧
      pf = ∑ l, C (e l) * S.P l

/-- The coefficient equations `Σ cᵢ·coeff(qᵢ, e) = 0`, `e ≤ max deg qᵢ`. -/
noncomputable def coeffEqs {m : ℕ} (q : Fin m → k[X]) : List (Risch.Linear.Eqn k m) :=
  (List.range ((Finset.univ.sup fun i => (q i).natDegree) + 1)).map fun e =>
    (fun i => (q i).coeff e, 0)

open Classical in
/-- Their ConstantSystem rows. -/
noncomputable def coeffRowsM {m : ℕ} (q : Fin m → k[X]) : List (Fin m → k) :=
  (Risch.Linear.constantSystem (coeffEqs q)).map Prod.fst

/-- On constants, the rows say `Σ cᵢ·qᵢ = 0`. -/
theorem rowsSat_coeffRowsM {m : ℕ} (q : Fin m → k[X]) (c : Fin m → k) (hc : IsConstVec c) :
    RowsSat (coeffRowsM q) c ↔ ∑ i, C (c i) * q i = 0 := by
  classical
  set E := coeffEqs q
  have hspec := Risch.Linear.constantSystem_spec E
  have hrhs : ∀ e ∈ Risch.Linear.constantSystem E, e.2 = 0 :=
    Risch.Linear.constantSystem_rhs_zero E (by
      intro e he
      simp only [E, coeffEqs, List.mem_map] at he
      obtain ⟨j, -, rfl⟩ := he
      rfl)
  have hrows : RowsSat (coeffRowsM q) c ↔ Risch.Linear.Sat (Risch.Linear.constantSystem E) c := by
    simp only [RowsSat, coeffRowsM, Risch.Linear.Sat]
    constructor
    · intro h e he
      rw [hrhs e he, ← h e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)]; rfl
    · intro h v hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      rw [← hrhs e he, ← h e he]; rfl
  rw [hrows, hspec.2 c hc, ← polyRows_iff]
  simp only [Risch.Linear.Sat, E, coeffEqs, polyRows, List.mem_map, List.mem_range]
  constructor
  · rintro h v ⟨j, hj, rfl⟩
    have := h _ ⟨j, hj, rfl⟩
    simpa [dotProduct, mul_comm] using this
  · rintro h e ⟨j, hj, rfl⟩
    have := h _ ⟨j, hj, rfl⟩
    simpa [dotProduct, mul_comm] using this

/-- The model of `zeroStateX`: no unknowns; the constraint `Σ cᵢ·qᵢ = 0`. -/
noncomputable def zeroStateM {m : ℕ} (q : Fin m → k[X]) : LState k m :=
  ⟨m, id, 0, 0, coeffRowsM q⟩

/-- **The negative-bound exit** (p.231, `n < 0`). -/
theorem zeroState_fwd (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) {n : ℤ} (hn : n < 0) :
    FinalFwd η a b q n (zeroStateM q) := by
  rintro c pf ⟨hc, hpn, hD⟩
  obtain rfl : pf = 0 := hpn.resolve_right (by omega)
  refine ⟨c, hc, fun _ => rfl, (rowsSat_coeffRowsM q c hc).mpr ?_, by simp [zeroStateM]⟩
  rw [← hD]; simp

/-- The model of `noCancel1G`: the parameters are `c`, `P = h`, and the rows of
`Σ cᵢ·q_remᵢ = 0`. -/
noncomputable def nc1StateM (η b : k[X]) {m : ℕ} (N : ℕ) (q : Fin m → k[X]) : LState k m :=
  ⟨m, id, (nc1Loop η b (N + 1) (0, q)).1, 0, coeffRowsM (nc1Loop η b (N + 1) (0, q)).2⟩

/-- **ParamPolyRischDENoCancel1** (p.234), forward. -/
theorem nc1State_fwd {η b : k[X]} (hη : ∀ p : k[X], ((𝒟 η) p).degree ≤ p.degree)
    (hb : 0 < b.natDegree) {m : ℕ} (q : Fin m → k[X]) (N : ℕ) :
    FinalFwd η 1 b q N (nc1StateM η b N q) := by
  rintro c pf ⟨hc, hpn, hD⟩
  have hdeg : pf.degree ≤ N := by
    rcases hpn with rfl | hpn
    · simp
    · exact degree_le_natDegree.trans (by exact_mod_cast (by omega : pf.natDegree ≤ N))
  rw [one_mul] at hD
  obtain ⟨h1, h2⟩ := (nc1_exact hη hb q N c hc pf hdeg).mp hD
  exact ⟨c, hc, fun _ => rfl, (rowsSat_coeffRowsM _ c hc).mpr h2, h1⟩

/-- The rounds' relation for any `Dt = η` (`RelE` is `η = η₀·t`, `RelP` is `η = η₀`). -/
def RelG (η : k[X]) (b : k) {m : ℕ} (S : LState k m) (j : ℕ) (c : Fin m → k) (p : k[X]) : Prop :=
  ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧ RowsSat S.rows e ∧
    ∃ p' : k[X], p'.degree < j ∧ (𝒟 η) p' + C b * p' = ∑ l, C (e l) * S.Q l ∧
      p = ∑ l, C (e l) * S.P l + p'

theorem relE_iff (η₀ b : k) {m : ℕ} (S : LState k m) (j : ℕ) (c : Fin m → k) (p : k[X]) :
    RelE η₀ b S j c p ↔ RelG (C η₀ * X) b S j c p := Iff.rfl

theorem relP_iff (η₀ b : k) {m : ℕ} (S : LState k m) (j : ℕ) (c : Fin m → k) (p : k[X]) :
    RelP η₀ b S j c p ↔ RelG (C η₀) b S j c p := Iff.rfl

/-- **The initial state of the rounds**, forward (P9's `liouInit_rel` with `b ∈ k`). -/
theorem liouInit_fwdG {η : k[X]} (hη : ∀ p : k[X], ((𝒟 η) p).degree ≤ p.degree) (b : k)
    {m : ℕ} (q : Fin m → k[X]) (n : ℕ) (c : Fin m → k) (p : k[X])
    (hp : PolyParamRdeSol η 1 (C b) q n c p) : RelG η b (liouInit q n) (n + 1) c p := by
  obtain ⟨hc, hpn, hD⟩ := hp
  rw [one_mul] at hD
  have hlow : ∀ (e : Fin m → k) (i : ℕ), (∑ l, C (e l) * (liouInit q n).Q l).coeff i =
      if i ≤ n then (∑ l, C (e l) * q l).coeff i else 0 := by
    intro e i
    simp only [liouInit, coeff_sum_C_mul, coeff_lowPart]
    split_ifs <;> simp
  have hpd : p.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rcases hpn with rfl | hpn
    · simp
    · exact (degree_le_natDegree).trans_lt (by exact_mod_cast (by omega : p.natDegree < n + 1))
  have hhigh : ∀ j, n < j → ∑ i, c i * (q i).coeff j = 0 := by
    intro j hj
    rw [← coeff_sum_C_mul, ← hD]
    refine coeff_eq_zero_of_degree_lt ?_
    refine (degree_add_le _ _).trans_lt (max_lt ((hη p).trans_lt ?_) ?_)
    · exact hpd.trans_le (by exact_mod_cast hj)
    · have hCb : (C b * p).degree ≤ p.degree := by
        by_cases hb : b = 0
        · simp [hb]
        · rw [degree_C_mul hb]
      exact hCb.trans_lt (hpd.trans_le (by exact_mod_cast hj))
  refine ⟨c, hc, fun _ => rfl, (rowsSat_liouInit q n c hc).mpr hhigh, p, hpd, ?_, by
    simp [liouInit]⟩
  ext i
  erw [hlow]; rw [← hD]
  split_ifs with hi
  · rfl
  · rw [hD, coeff_sum_C_mul]; exact hhigh i (by omega)

/-- At budget `0` the remainder is `0`. -/
theorem relG_zero {η : k[X]} {b : k} {m : ℕ} {S : LState k m} {c : Fin m → k} {p : k[X]}
    (h : RelG η b S 0 c p) :
    ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧ RowsSat S.rows e ∧
      p = ∑ l, C (e l) * S.P l := by
  obtain ⟨e, he, hemb, hrows, p', hpd, -, rfl⟩ := h
  have : p' = 0 := by
    by_contra hne
    rw [degree_eq_natDegree hne] at hpd
    exact absurd hpd (by exact_mod_cast Nat.not_lt_zero _)
  exact ⟨e, he, hemb, hrows, by rw [this, add_zero]⟩

end Risch.P11b

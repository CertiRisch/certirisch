import Risch.Run.Question
import Risch.Monomial.ResidueCriterion
import Risch.G0.Param
import Risch.Rde.NoCancel
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Real.Irrational

/-!
# ℚ-log form (ADR 0007, Conjecture K1: K1-D1, K1-D2 and their sanity tests)

`IsQLogForm α`: `α = Dc + Σ qᵢ·Dhᵢ/hᵢ` with `qᵢ ∈ ℚ`, `hᵢ ≠ 0` (K1-D1), and `PLDQ.QLog q`: a cited
question's `α` has ℚ-log form in its step's level (K1-D2); both signed off 2026-11-08. The
algebra (sums, ℚ-multiples, transport along differential ring homs) and K1's sanity tests:
`qlog_deriv`, `qlog_logDeriv`, `qlog_zero_derivation` (not vacuous), `qlog_inv_x` (`1/x` in `ℚ(x)`)
and `not_qlog_irrational` (`1/(x² − 2)` has irrational residues, so no ℚ-log form; by Bronstein's
residue lemma `exists_const_residue`).

Proved in K3 (ADR 0007, "K3: L1–L3 and S1–S3 proved"); the per-site statements are in
`Risch.QLog.Exp` (L1–L3) and `Risch.QLog.Run` (S1–S3).
-/

namespace Risch.QLog
open scoped Differential

/-- **K1-D1. ℚ-log form**: `α = Dc + Σ qᵢ·Dhᵢ/hᵢ` with `qᵢ ∈ ℚ`, `hᵢ ≠ 0`. -/
def IsQLogForm {k : Type*} [Field k] [Differential k] (α : k) : Prop :=
  ∃ (c : k) (hs : List (ℚ × k)), (∀ p ∈ hs, p.2 ≠ 0) ∧
    α = c′ + (hs.map fun p => (p.1 : k) * (p.2′ / p.2)).sum

section Alg
variable {k : Type*} [Field k] [Differential k]

theorem IsQLogForm.add {a b : k} (ha : IsQLogForm a) (hb : IsQLogForm b) : IsQLogForm (a + b) := by
  obtain ⟨c, hs, h0, rfl⟩ := ha
  obtain ⟨d, gs, g0, rfl⟩ := hb
  refine ⟨c + d, hs ++ gs, fun p hp => ?_, ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    exacts [h0 p hp, g0 p hp]
  · simp only [map_add, List.map_append, List.sum_append]; ring

theorem deriv_ratCast [CharZero k] (q : ℚ) : (q : k)′ = 0 := by
  have hz : ∀ n : ℤ, (n : k)′ = 0 := fun n => by
    simpa using (Differential.deriv : Derivation ℤ k k).map_algebraMap n
  have hzN : ∀ n : ℕ, (n : k)′ = 0 := fun n => by simpa using hz n
  rw [Rat.cast_def, Derivation.leibniz_div, hz, hzN]
  simp

theorem IsQLogForm.qsmul [CharZero k] {a : k} (q : ℚ) (ha : IsQLogForm a) : IsQLogForm ((q : k) * a) := by
  obtain ⟨c, hs, h0, rfl⟩ := ha
  refine ⟨(q : k) * c, hs.map fun p => (q * p.1, p.2), ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact h0 p' hp'
  · have key : ∀ l : List (ℚ × k), (q : k) * (l.map fun p => (p.1 : k) * (p.2′ / p.2)).sum =
        (l.map fun p => ((q * p.1 : ℚ) : k) * (p.2′ / p.2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; push_cast; ring
    rw [mul_add, key hs, Derivation.leibniz, deriv_ratCast, List.map_map]
    simp [Function.comp_def]

theorem IsQLogForm.neg [CharZero k] {a : k} (ha : IsQLogForm a) : IsQLogForm (-a) := by
  simpa using ha.qsmul (-1)

theorem IsQLogForm.sub [CharZero k] {a b : k} (ha : IsQLogForm a) (hb : IsQLogForm b) : IsQLogForm (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

theorem IsQLogForm.deriv (c : k) : IsQLogForm c′ := ⟨c, [], by simp, by simp⟩

theorem IsQLogForm.logDeriv (q : ℚ) {h : k} (hh : h ≠ 0) : IsQLogForm ((q : k) * (h′ / h)) :=
  ⟨0, [(q, h)], by simpa using hh, by simp⟩

theorem IsQLogForm.sub_logDeriv [CharZero k] {a h : k} (ha : IsQLogForm a) (hh : h ≠ 0) :
    IsQLogForm (a - h′ / h) := by
  simpa using ha.sub (IsQLogForm.logDeriv 1 hh)

/-- Transport along a differential ring hom (e.g. `ofL : Lvl (n+1) → Frac (Lvl n)`). -/
theorem IsQLogForm.map {k' : Type*} [Field k'] [Differential k'] (φ : k →+* k')
    (hφ : ∀ x, φ x′ = (φ x)′) {a : k} (ha : IsQLogForm a) : IsQLogForm (φ a) := by
  obtain ⟨c, hs, h0, rfl⟩ := ha
  refine ⟨φ c, hs.map fun p => (p.1, φ p.2), ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact (map_ne_zero φ).mpr (h0 p' hp')
  · simp only [map_add, map_list_sum, List.map_map, hφ, Function.comp_def, map_mul, map_div₀,
      map_ratCast]

end Alg

/-! ## `K₀`-log form (ADR 0051 K1 over `K₀`; E1b-K): the coefficient map `ι` generalizes `ℚ`

`IsK₀LogForm ι α`: `α = Dc + Σ ι(cᵢ)·Dhᵢ/hᵢ` with `cᵢ ∈ K₀`, `hᵢ ≠ 0` (ADR 0051 M-2's text). At
`ι = algebraMap ℚ k` it is K1-D1 (`isK₀LogForm_ofQ`); K1's ℚ statements are its instances. -/

section K0Alg
variable {K₀ : Type*} [Field K₀] {k : Type*} [Field k] [Differential k]

/-- **K1-D1 over `K₀`** (ADR 0051, M-2). -/
def IsK₀LogForm (ι : K₀ →+* k) (α : k) : Prop :=
  ∃ (c : k) (hs : List (K₀ × k)), (∀ p ∈ hs, p.2 ≠ 0) ∧
    α = c′ + (hs.map fun p => ι p.1 * (p.2′ / p.2)).sum

/-- The pin at `ℚ`: K1-D1. -/
theorem isK₀LogForm_ofQ [CharZero k] (α : k) :
    IsK₀LogForm (algebraMap ℚ k) α ↔ IsQLogForm α := by
  constructor
  · rintro ⟨c, hs, h0, rfl⟩
    exact ⟨c, hs, h0, by simp⟩
  · rintro ⟨c, hs, h0, rfl⟩
    exact ⟨c, hs, h0, by simp⟩

/-- Any ring hom `ℚ →+* k` is `algebraMap ℚ k`, so the pin holds along it. -/
theorem isK₀LogForm_ofQ' [CharZero k] (ι : ℚ →+* k) (α : k) :
    IsK₀LogForm ι α ↔ IsQLogForm α := by
  rw [Subsingleton.elim ι (algebraMap ℚ k)]; exact isK₀LogForm_ofQ α

variable {ι : K₀ →+* k}

theorem IsK₀LogForm.add {a b : k} (ha : IsK₀LogForm ι a) (hb : IsK₀LogForm ι b) :
    IsK₀LogForm ι (a + b) := by
  obtain ⟨c, hs, h0, rfl⟩ := ha
  obtain ⟨d, gs, g0, rfl⟩ := hb
  refine ⟨c + d, hs ++ gs, fun p hp => ?_, ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    exacts [h0 p hp, g0 p hp]
  · simp only [map_add, List.map_append, List.sum_append]; ring

/-- Closed under `K₀`-multiples, when `ι`'s image is constant. -/
theorem IsK₀LogForm.smul (hι : ∀ c, (ι c)′ = 0) {a : k} (q : K₀) (ha : IsK₀LogForm ι a) :
    IsK₀LogForm ι (ι q * a) := by
  obtain ⟨c, hs, h0, rfl⟩ := ha
  refine ⟨ι q * c, hs.map fun p => (q * p.1, p.2), ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact h0 p' hp'
  · have key : ∀ l : List (K₀ × k), ι q * (l.map fun p => ι p.1 * (p.2′ / p.2)).sum =
        (l.map fun p => ι (q * p.1) * (p.2′ / p.2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih, map_mul]; ring
    rw [mul_add, key hs, Derivation.leibniz, hι, List.map_map]
    simp [Function.comp_def]

/-- Closed under integer multiples (no hypothesis on `ι`). -/
theorem IsK₀LogForm.zsmul {a : k} (n : ℤ) (ha : IsK₀LogForm ι a) : IsK₀LogForm ι ((n : k) * a) := by
  obtain ⟨c, hs, h0, rfl⟩ := ha
  refine ⟨(n : k) * c, hs.map fun p => ((n : K₀) * p.1, p.2), ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact h0 p' hp'
  · have hz : (n : k)′ = 0 := by simp
    have key : ∀ l : List (K₀ × k), (n : k) * (l.map fun p => ι p.1 * (p.2′ / p.2)).sum =
        (l.map fun p => ι ((n : K₀) * p.1) * (p.2′ / p.2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih, map_mul, map_intCast]; ring
    rw [mul_add, key hs, Derivation.leibniz, hz, List.map_map]
    simp [Function.comp_def]

theorem IsK₀LogForm.neg {a : k} (ha : IsK₀LogForm ι a) : IsK₀LogForm ι (-a) := by
  simpa using ha.zsmul (-1)

theorem IsK₀LogForm.sub {a b : k} (ha : IsK₀LogForm ι a) (hb : IsK₀LogForm ι b) :
    IsK₀LogForm ι (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

theorem IsK₀LogForm.deriv (c : k) : IsK₀LogForm ι c′ := ⟨c, [], by simp, by simp⟩

theorem IsK₀LogForm.logDeriv (q : K₀) {h : k} (hh : h ≠ 0) : IsK₀LogForm ι (ι q * (h′ / h)) :=
  ⟨0, [(q, h)], by simpa using hh, by simp⟩

/-- An integer multiple of a log-derivative. -/
theorem IsK₀LogForm.logDeriv_int (n : ℤ) {h : k} (hh : h ≠ 0) :
    IsK₀LogForm ι ((n : k) * (h′ / h)) := by
  simpa using (IsK₀LogForm.logDeriv (ι := ι) 1 hh).zsmul n

theorem IsK₀LogForm.sub_logDeriv {a h : k} (ha : IsK₀LogForm ι a) (hh : h ≠ 0) :
    IsK₀LogForm ι (a - h′ / h) := by
  simpa using ha.sub (IsK₀LogForm.logDeriv (ι := ι) 1 hh)

/-- Transport along a differential ring hom `φ`, with `φ ∘ ι` as the new coefficient map. -/
theorem IsK₀LogForm.map {k' : Type*} [Field k'] [Differential k'] (φ : k →+* k')
    (hφ : ∀ x, φ x′ = (φ x)′) {a : k} (ha : IsK₀LogForm ι a) : IsK₀LogForm (φ.comp ι) (φ a) := by
  obtain ⟨c, hs, h0, rfl⟩ := ha
  refine ⟨φ c, hs.map fun p => (p.1, φ p.2), ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact (map_ne_zero φ).mpr (h0 p' hp')
  · simp only [map_add, map_list_sum, List.map_map, hφ, Function.comp_def, map_mul, map_div₀,
      RingHom.comp_apply]

/-- Change of coefficient map along `K₀ → K₁`. -/
theorem IsK₀LogForm.comap {K₁ : Type*} [Field K₁] (ψ : K₀ →+* K₁) {ι₁ : K₁ →+* k}
    (h : ι₁.comp ψ = ι) {a : k} (ha : IsK₀LogForm ι a) : IsK₀LogForm ι₁ a := by
  obtain ⟨c, hs, h0, rfl⟩ := ha
  refine ⟨c, hs.map fun p => (ψ p.1, p.2), ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact h0 p' hp'
  · subst h; simp [List.map_map, Function.comp_def]

end K0Alg

/-- **K1-D2.** A question's `α` is of ℚ-log form in the level of its step. -/
def _root_.Risch.PLDQ.QLog {n : ℕ} {T : Tower n} (q : PLDQ T) : Prop :=
  letI : Differential (Lvl q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsQLogForm q.α

/-! ## Sanity tests for K1-D1 -/

theorem qlog_deriv {k : Type*} [Field k] [Differential k] (c : k) : IsQLogForm c′ :=
  ⟨c, [], by simp, by simp⟩

theorem qlog_logDeriv {k : Type*} [Field k] [Differential k] (q : ℚ) (h : k) (hh : h ≠ 0) :
    IsQLogForm ((q : k) * (h′ / h)) :=
  ⟨0, [(q, h)], by simpa using hh, by simp⟩

/-- Not vacuous: with the zero derivation only `0` has ℚ-log form. -/
theorem qlog_zero_derivation (a : ℚ) (ha : a ≠ 0) :
    letI : Differential ℚ := ⟨0⟩
    ¬ IsQLogForm a := by
  letI : Differential ℚ := ⟨0⟩
  rintro ⟨c, hs, -, h⟩
  have hz : ∀ y : ℚ, (0 : Derivation ℤ ℚ ℚ) y = 0 := fun _ => rfl
  simp only [hz, zero_div, mul_zero, zero_add, List.map_const', List.sum_replicate,
    smul_zero] at h
  exact ha h

section Sanity
open Polynomial

theorem irreducible_X_sq_sub_two : Irreducible (X ^ 2 - C (2 : ℚ)) := by
  have hdeg : (X ^ 2 - C (2 : ℚ)).natDegree = 2 := by
    rw [natDegree_sub_C, natDegree_X_pow]
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr => ?_
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  apply irrational_sqrt_two
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hr]
  norm_num

local notation "ι" => algebraMap ℚ[X] (RatFunc ℚ)

/-- In the model `ℚ(x)` (`RatFunc ℚ`, `Dx = 1`): `1/(x² − 2)` has no ℚ-log form. -/
theorem not_qlog_irrational_model :
    letI : Differential ℚ := ⟨0⟩
    letI : Differential (RatFunc ℚ) := ⟨monomialDerivation (ι 1)⟩
    ¬ IsQLogForm (ι 1 / ι (X ^ 2 - C 2)) := by
  letI : Differential ℚ := ⟨0⟩
  letI : Differential (RatFunc ℚ) := ⟨monomialDerivation (ι 1)⟩
  rintro ⟨c, hs, -, h⟩
  set p : ℚ[X] := X ^ 2 - C 2 with hpdef
  have hp : Irreducible p := irreducible_X_sq_sub_two
  let cc : Fin hs.length → ℚ := fun i => (hs.get i).1
  let u : Fin hs.length → RatFunc ℚ := fun i => (hs.get i).2
  have hdp : Differential.implicitDeriv 1 p = C 2 * X := by
    rw [Rde.implicitDeriv_of_isDdt ⟨rfl, fun _ => rfl⟩, hpdef, derivative_sub, derivative_C,
      sub_zero, derivative_X_pow]
    simp
  have hdeg : p.natDegree = 2 := by rw [hpdef, natDegree_sub_C, natDegree_X_pow]
  have hlow : ∀ q : ℚ[X], q ≠ 0 → q.natDegree ≤ 1 → ¬ p ∣ q := fun q hq hq1 hd => by
    have := natDegree_le_of_dvd hd hq
    omega
  have hn : ¬ p ∣ Differential.implicitDeriv 1 p := by
    rw [hdp]
    refine hlow _ (mul_ne_zero (by simp) X_ne_zero) ?_
    rw [natDegree_C_mul_X _ (by norm_num)]
  obtain ⟨c₀, -, hc₀⟩ := exists_const_residue hp 1 1 p 0 0 c cc (fun _ => rfl) u (by
    rw [map_zero, zero_add, add_zero, h, add_comm]
    congr 1
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_get (by simp) fun i h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, cc, u]
    congr 1
    exact (eq_ratCast _ _).symm) hn dvd_rfl hp.squarefree (by simp)
  rw [hdp] at hc₀
  refine hlow _ (fun h0 => ?_) ?_ hc₀
  · have := congrArg (eval 0) h0
    simp at this
  · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    rw [← mul_assoc, ← C_mul]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le


/-- `1/(x² − 2)` in `ℚ(x)` (`Tower.base`) has no ℚ-log form: K1's sanity test (its residues
`±1/(2√2)` are irrational), by Bronstein's residue lemma `exists_const_residue`. -/
theorem not_qlog_irrational :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ IsQLogForm (1 / (Lvl.x 0 ^ 2 - 2)) := by
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  intro h
  letI : Differential ℚ := ⟨0⟩
  letI : Differential (RatFunc ℚ) := ⟨monomialDerivation (ι 1)⟩
  have hφ : ∀ y : Lvl 0, G0.toR0 y′ = (G0.toR0 y)′ := by
    intro y
    show Frac.toRF (Tower.base.D y) = monomialDerivation (ι 1) (Frac.toRF y)
    rw [show (1 : ℚ[X]) = Polynomial.C 1 from C_1.symm, monomialDerivation_apply,
      RatFunc.algebraMap_C, ← Frac.tpRF_C]
    exact Frac.toRF_derivation _ (Exp.ofL0 y)
  apply not_qlog_irrational_model
  convert h.map G0.toR0 hφ using 1
  simp only [map_div₀, map_one, map_sub, map_pow, G0.toR0_x, map_ofNat, RatFunc.algebraMap_X]

/-- `1/x` in `ℚ(x)` has ℚ-log form (`h = x`): K1's other sanity test. -/
theorem qlog_inv_x :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    IsQLogForm (1 / Lvl.x 0) := by
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  refine ⟨0, [(1, Lvl.x 0)], by simpa using Lvl.x_ne_zero 0, ?_⟩
  show _ = Tower.base.D 0 + _
  simp

end Sanity

end Risch.QLog

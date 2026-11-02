import Risch.Rde.Basic
import Risch.Rde.Stage

/-!
# Rothstein's SPDE step (Bronstein Thm 6.4.1, p.202; SPDE, p.203), witness-passing

ADR 0005, P8; signed off 2026-11-02 (the split lemmas). For `a·Dq + b·q = c` in `k[t]`:
* `g = gcd(a, b)` is witnessed. If `g ∤ c` there is no solution of any degree (`spde_no`).
* Otherwise, with `a′ = a/g`, `b′ = b/g`, `c′ = c/g`, and witnessed `r, z` with
  `c′ = a′z + b′r` and `deg r < deg a′`:
  - `spde_next_bounded`: a solution of degree `≤ n` gives a solution `h = (q − r)/a′` of
    `a′·Dh + (b′ + Da′)·h = z − Dr` of degree `≤ n − deg a′`;
  - `spde_next_recover`: any solution `h` gives the solution `q = a′h + r` of the original.

Both need `a ≠ 0` (p.202; review 2 of P8, forgery S1). The bounded `⇔` is false (forgery S2).
`spdeStage` packages one step as a bounded stage (`spdeStage_sound`).
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- Witnesses for one SPDE step: `g = gcd(a, b)`, `c = g·qc`; then `r, z` with
`qc = (a/g)·z + (b/g)·r` and `deg r < deg(a/g)`. -/
structure SpdeEv (k : Type*) [Field k] where
  g : GcdEv k
  qc : k[X]
  r : k[X]
  z : k[X]

def SpdeEv.Check (a b c : k[X]) (e : SpdeEv k) : Prop :=
  e.g.Check a b ∧ c = e.g.g * e.qc ∧ e.qc = e.g.qa * e.z + e.g.qb * e.r ∧
    (e.r = 0 ∨ e.r.natDegree < e.g.qa.natDegree)

omit [CharZero k] in
/-- **"No" exit**: if a common divisor of `a, b` does not divide `c`, there is no solution of any
degree. -/
theorem spde_no (η a b c : k[X]) (n : ℤ) (g : GcdEv k) (hg : g.Check a b) (hnd : ¬ g.g ∣ c) :
    ¬ PolyRdeSolvable η a b c n := by
  rintro ⟨q, -, hq⟩
  obtain ⟨ha, hb, -⟩ := hg
  apply hnd
  rw [← hq, ha, hb]
  exact ⟨g.qa * (𝒟 η) q + g.qb * q, by ring⟩

omit [CharZero k] in
/-- The reduced equation: with `a ≠ 0` and a passing witness, `g ≠ 0`, and
`a·Dq + b·q = c ⇔ a′·Dq + b′·q = c′`. -/
theorem SpdeEv.reduce {η a b c : k[X]} (ha0 : a ≠ 0) {e : SpdeEv k} (he : e.Check a b c)
    (q : k[X]) :
    a * (𝒟 η) q + b * q = c ↔ e.g.qa * (𝒟 η) q + e.g.qb * q = e.qc := by
  obtain ⟨⟨ha, hb, -⟩, hc, -, -⟩ := he
  have hg0 : e.g.g ≠ 0 := by rintro h0; rw [h0, zero_mul] at ha; exact ha0 ha
  rw [ha, hb, hc, mul_assoc, mul_assoc, ← mul_add]
  exact ⟨fun h => mul_left_cancel₀ hg0 h, fun h => by rw [h]⟩

omit [CharZero k] [Differential k] in
/-- `a′, b′` are coprime (from the Bézout identity, since `g ≠ 0`). -/
theorem SpdeEv.isCoprime {a b c : k[X]} (ha0 : a ≠ 0) {e : SpdeEv k} (he : e.Check a b c) :
    IsCoprime e.g.qa e.g.qb := by
  obtain ⟨⟨ha, hb, hst⟩, -, -, -⟩ := he
  have hg0 : e.g.g ≠ 0 := by rintro h0; rw [h0, zero_mul] at ha; exact ha0 ha
  refine ⟨e.g.s, e.g.t, mul_left_cancel₀ hg0 ?_⟩
  linear_combination hst - e.g.s * ha - e.g.t * hb

omit [CharZero k] in
/-- The algebra of Thm 6.4.1: for `q = a′h + r`,
`a′·Dq + b′·q = c′ ⇔ a′·Dh + (b′ + Da′)·h = z − Dr` (when `a′ ≠ 0`). -/
theorem SpdeEv.step_iff {η a b c : k[X]} {e : SpdeEv k} (he : e.Check a b c)
    (hqa : e.g.qa ≠ 0) (h : k[X]) :
    e.g.qa * (𝒟 η) (e.g.qa * h + e.r) + e.g.qb * (e.g.qa * h + e.r) = e.qc ↔
      e.g.qa * (𝒟 η) h + (e.g.qb + (𝒟 η) e.g.qa) * h = e.z - (𝒟 η) e.r := by
  obtain ⟨-, -, hqc, -⟩ := he
  rw [hqc, map_add, implicitDeriv_mul]
  constructor
  · intro H
    apply mul_left_cancel₀ hqa
    linear_combination H
  · intro H
    linear_combination e.g.qa * H

omit [CharZero k] in
/-- **Next problem, bounded part** (Thm 6.4.1, p.202; SPDE's output spec, p.203). -/
theorem spde_next_bounded (η a b c : k[X]) (n : ℤ) (ha0 : a ≠ 0) (e : SpdeEv k)
    (he : e.Check a b c) (ha : 0 < e.g.qa.natDegree) :
    PolyRdeSolvable η a b c n → PolyRdeSolvable η e.g.qa (e.g.qb + (𝒟 η) e.g.qa)
      (e.z - (𝒟 η) e.r) (n - e.g.qa.natDegree) := by
  rintro ⟨q, hqn, hq⟩
  have hqa : e.g.qa ≠ 0 := by rintro h0; rw [h0, natDegree_zero] at ha; exact lt_irrefl 0 ha
  have hred := (SpdeEv.reduce ha0 he q).mp hq
  have hcop := SpdeEv.isCoprime ha0 he
  have hstep := SpdeEv.step_iff (η := η) he hqa
  obtain ⟨-, -, hqc, hr⟩ := he
  -- `a′ ∣ q − r`: `b′(q − r) = a′(z − Dq)` and `a′, b′` coprime
  have hdiv : e.g.qa ∣ q - e.r := by
    refine hcop.dvd_of_dvd_mul_left ⟨e.z - (𝒟 η) q, ?_⟩
    linear_combination hred + hqc
  obtain ⟨h, hh⟩ := hdiv
  have hq' : q = e.g.qa * h + e.r := by rw [← hh]; ring
  refine ⟨h, ?_, (hstep h).mp (hq' ▸ hred)⟩
  by_cases h0 : h = 0
  · exact Or.inl h0
  · right
    have hdeg : (e.g.qa * h).natDegree = e.g.qa.natDegree + h.natDegree :=
      natDegree_mul hqa h0
    have hlt : e.r.natDegree < (e.g.qa * h).natDegree := by
      rcases hr with hr0 | hr
      · rw [hr0, natDegree_zero]; omega
      · omega
    have hqd : q.natDegree = (e.g.qa * h).natDegree := by
      rw [hq', natDegree_add_eq_left_of_natDegree_lt hlt]
    rcases hqn with rfl | hqn
    · exfalso
      have : (e.g.qa * h).natDegree = 0 := by rw [← hqd, natDegree_zero]
      omega
    · omega

omit [CharZero k] in
/-- **Next problem, recovery** (Thm 6.4.1, converse): any solution `h` of the next problem gives
the solution `q = a′h + r` of the original, unbounded. -/
theorem spde_next_recover (η a b c : k[X]) (ha0 : a ≠ 0) (e : SpdeEv k) (he : e.Check a b c)
    (m : ℤ) :
    PolyRdeSolvable η e.g.qa (e.g.qb + (𝒟 η) e.g.qa) (e.z - (𝒟 η) e.r) m →
      ∃ n : ℤ, PolyRdeSolvable η a b c n := by
  rintro ⟨h, -, hh⟩
  have hqa : e.g.qa ≠ 0 := by
    intro h0
    obtain ⟨⟨ha, -, -⟩, -, -, -⟩ := he
    rw [h0, mul_zero] at ha
    exact ha0 ha
  refine ⟨(e.g.qa * h + e.r).natDegree, e.g.qa * h + e.r, Or.inr le_rfl, ?_⟩
  exact (SpdeEv.reduce ha0 he _).mpr ((SpdeEv.step_iff he hqa h).mpr hh)

/-! ## The stage -/

/-- The polynomial problem `(a, b, c, n)`: `a·Dq + b·q = c`, `deg q ≤ n`. -/
abbrev PolyProb (k : Type*) [Field k] := k[X] × k[X] × k[X] × ℤ

/-- Bounded and unbounded solvability of a `PolyProb`. -/
def PolyProb.S (η : k[X]) (p : PolyProb k) : Prop := PolyRdeSolvable η p.1 p.2.1 p.2.2.1 p.2.2.2
def PolyProb.Sinf (η : k[X]) (p : PolyProb k) : Prop :=
  ∃ n : ℤ, PolyRdeSolvable η p.1 p.2.1 p.2.2.1 n

open Classical in
/-- **One SPDE step as a stage** (for `0 < deg a′`; the terminal `deg a′ = 0` step is the
normalization `a = 1`, handled by the caller). Everything except `e` is computed. -/
noncomputable def spdeStage (η : k[X]) (p : PolyProb k) (e : SpdeEv k) : Outcome (PolyProb k) :=
  let (a, b, c, n) := p
  if a = 0 then .reject
  else if ¬ e.g.Check a b then .reject
  else if ¬ e.g.g ∣ c then .no
  else if ¬ (e.Check a b c ∧ 0 < e.g.qa.natDegree) then .reject
  else .next (e.g.qa, e.g.qb + (𝒟 η) e.g.qa, e.z - (𝒟 η) e.r, n - e.g.qa.natDegree)

omit [CharZero k] in
/-- **The SPDE stage is sound** for every witness (bounded form). -/
theorem spdeStage_sound (η : k[X]) (p : PolyProb k) (e : SpdeEv k) :
    Outcome.SoundBounded (PolyProb.S η) (PolyProb.Sinf η) (PolyProb.S η) (PolyProb.Sinf η) p
      (spdeStage η p e) := by
  obtain ⟨a, b, c, n⟩ := p
  unfold spdeStage
  by_cases h1 : a = 0
  · simp only [h1, ↓reduceIte]; trivial
  by_cases h2 : e.g.Check a b
  swap
  · simp only [h1, h2, not_false_eq_true, ↓reduceIte]; trivial
  by_cases h3 : e.g.g ∣ c
  swap
  · simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    exact spde_no η a b c n e.g h2 h3
  by_cases h4 : e.Check a b c ∧ 0 < e.g.qa.natDegree
  swap
  · simp only [h1, h2, h3, h4, not_true_eq_false, not_false_eq_true, ↓reduceIte]; trivial
  simp only [h1, h2, h3, h4, not_true_eq_false, ↓reduceIte]
  obtain ⟨he, hdeg⟩ := h4
  exact ⟨fun hs => spde_next_bounded η a b c n h1 e he hdeg hs,
    fun ⟨m, hm⟩ => spde_next_recover η a b c h1 e he m hm⟩

end Risch.Rde

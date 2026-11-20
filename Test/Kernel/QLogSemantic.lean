import Risch.QLog.Headline
import Risch.Exp.Driver
import Risch.P11b.Switch
import Risch.Rational.LogDeriv

/-!
# The semantic control for ℚ-log form (ADR 0007, Conjecture K1; K3), in the kernel

`semantic_ctl`: on the regular tower `ℚ(x)(eˣ)`, the coefficient `f = 1/(x² − 2)` (no ℚ-log form)
with an oracle answering `undecided` everywhere makes the RDE driver cite a specialDenom question
whose `α = −1/(x² − 2)` has no ℚ-log form (`not_qlog_irrational`). The driver's output is evaluated
in the kernel (`ctl_eval`, `decide +kernel`; it computes the driver's gcds: a test of the driver,
not a certificate check). `l1_needs_hf`: so K1-L1 **without** its hypothesis `hf` is false (the
driver there is `rdeExp`); this replaces K3's syntactic `hf` control (`drafts/k3/K3negctl.lean`).

In `Test/Kernel/` for its memory: about 14 GB peak, about a minute (measured 2026-11-09; over the
parallel phase's per-file cap, so it failed the gate there). Like the other kernel examples it runs
in the local suite only, not on GitHub's runner. The `hreg` controls are in `Test/QLogControls.lean`.
-/

namespace Risch.Test.QLogKernel

open Risch Risch.QLog Risch.Exp Risch.Run Risch.Rde Risch.P11b
open scoped Differential

section Ctl
open scoped Differential

def T1 : Tower 1 := Tower.base.snoc (.exp (Lvl.x 0))
def x0 : Lvl 0 := Lvl.x 0
def fBad : Lvl 1 := Lvl.up (1 / (x0 ^ 2 - 2))
def undecOrc : ElemOracleFam := fun _ _ _ => .undecided

theorem not_isLogDerivRadical_D_x :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ IsLogDerivRadical (Tower.base.D x0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have hD : ∀ w : Lvl 0, Frac.toRF (Tower.base.D w) = (Frac.toRF w)′ := fun w => by
    have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
        (Frac.toRF w) := Frac.toRF_derivation _ w
    rw [Frac.tpRF_C, map_one] at h1
    refine h1.trans ?_
    rw [← monomialDerivation_apply, monomialDerivation_one]
    rfl
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have hx : Frac.toRF (Tower.base.D x0) = 1 := by
    rw [hD]; erw [Frac.toRF_X]; exact deriv_X
  have h' : Frac.toRF ((n : Lvl 0) * Tower.base.D x0) = Frac.toRF (Tower.base.D v / v) :=
    congrArg Frac.toRF h
  have hmul : ∀ a b : Lvl 0, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hdiv : ∀ a b : Lvl 0, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hint : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n
  have e1 : Frac.toRF ((n : Lvl 0) * Tower.base.D x0) = (n : RatFunc ℚ) := by
    rw [hmul, hint, hx, mul_one]
  have e2 : Frac.toRF (Tower.base.D v / v) = (Frac.toRF v)′ / Frac.toRF v := by
    rw [hdiv, hD]
  rw [map_one, mul_one]
  exact e1.symm.trans (h'.trans e2)

theorem isRegularTower_T1 : IsRegularTower T1 :=
  IsRegularTower.base.snoc_exp not_isLogDerivRadical_D_x

set_option maxRecDepth 100000 in
/-- The run's first cited question has `α = −1/(x² − 2)` (kernel evaluation, about a minute). -/
theorem ctl_eval : (match rdeXWith undecOrc T1 fBad 1 with
    | .undecided (q :: _) =>
      (if h : q.j = 0 then decide ((h ▸ q.α : Lvl 0) = -(1 / (x0 ^ 2 - 2))) else false) &&
        decide (q.site = .specialDenom)
    | _ => false) = true := by decide +kernel

/-- **The control**: on the regular `T1`, a coefficient without ℚ-log form makes the driver cite a
question without ℚ-log form. -/
theorem semantic_ctl : ∃ qs, rdeXWith undecOrc T1 fBad 1 = .undecided qs ∧
    ∃ q ∈ qs, q.site = .specialDenom ∧ ¬ q.QLog := by
  have e := ctl_eval
  revert e
  generalize rdeXWith undecOrc T1 fBad 1 = o
  intro e
  rcases o with _ | _ | (_ | ⟨q, qs⟩) | _
  all_goals try (simp at e; done)
  refine ⟨q :: qs, rfl, q, List.mem_cons_self, ?_⟩
  rcases q with ⟨j, hj, b, hb, α, site, bound, inst⟩
  obtain rfl : j = 0 := by omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, dif_pos] at e
  obtain ⟨hα, hs⟩ := e
  refine ⟨hs, fun hq => ?_⟩
  unfold PLDQ.QLog at hq
  simp only at hq hα
  subst hα
  letI : Differential (Lvl 0) := ⟨(T1.prefix 0 (by omega)).D⟩
  have h2 := hq.neg
  rw [neg_neg] at h2
  exact not_qlog_irrational h2

end Ctl

/-- K1-L1 without `hf` is false: at the exp step of `T1`, `rdeExp` (with the oracle `undecOrc` and
the run's own drivers one level down) cites a specialDenom question at its own level without
ℚ-log form. -/
theorem l1_needs_hf : ¬ ∀ (orc : ElemOracleFam) (rdeBelow : Lvl 0 → Lvl 0 → RdeOutX Tower.base)
    (derivBelow : Lvl 0 → Ans3 (Lvl 0) (PLDQ Tower.base)) (f g : Lvl 1)
    (qs : List (PLDQ (Tower.base.snoc (.exp x0)))),
    rdeExp Tower.base x0 (orc Tower.base) rdeBelow derivBelow f g = .undecided qs →
    ∀ q ∈ qs, q.j = 0 → q.site = .specialDenom → q.QLog := by
  intro H
  obtain ⟨qs, hqs, q, hq, hs, hn⟩ := semantic_ctl
  have hj : q.j = 0 := by have := q.hj; omega
  exact hn (H undecOrc (rdeXWith undecOrc Tower.base) (derivXWith undecOrc Tower.base) fBad 1 qs
    hqs q hq hj hs)

end Risch.Test.QLogKernel

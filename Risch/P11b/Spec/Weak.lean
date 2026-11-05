import Risch.Rde.Param

/-!
# P11b: weak normalization preserves an answer (the spec of `viaWeak`)

With `z = q·y` and `f' = f − Dq/q`, `Dz + f'·z = q·(Dy + f·y)`. So an answer for `(f', q·g)` gives
one for `(f, g)` with basis `fⱼ/q` and witness `W/q`: the checked identity and spanning both
transfer, in any differential field and for any nonzero `q`.
-/

namespace Risch.P11b

open Risch.Rde
open scoped Differential

variable {L : Type*} [Field L] [Differential L]

/-- The answer `viaWeak` returns, from the answer `a` for `(f − Dq/q, q·g)`. -/
def divQ {m : ℕ} (q : L) (a : ParamRdeAns L m) : ParamRdeAns L m :=
  ⟨a.r, fun j => a.f j / q, a.s, a.A, fun l => a.W l / q⟩

/-- The key identity: `D(q·y) + (f − Dq/q)·(q·y) = q·(Dy + f·y)`. -/
theorem deriv_mul_add_weak (f q y : L) (hq : q ≠ 0) :
    (q * y)′ + (f - q′ / q) * (q * y) = q * (y′ + f * y) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- **Spanning transfers.** -/
theorem spans_divQ (f : L) {m : ℕ} (g : Fin m → L) (q : L) (hq : q ≠ 0)
    (a : ParamRdeAns L m) (h : a.Spans (f - q′ / q) (fun i => q * g i)) :
    (divQ q a).Spans f g := by
  intro c y hc hy
  have hz : (q * y)′ + (f - q′ / q) * (q * y) = ∑ i, c i * (q * g i) := by
    rw [deriv_mul_add_weak f q y hq, hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨d, hd, hA, hzy⟩ := h c (q * y) hc hz
  refine ⟨d, hd, hA, ?_⟩
  show y = ∑ j, d j * (a.f j / q)
  have : y = (q * y) / q := by field_simp
  rw [this, hzy, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `D(y/q) + f·(y/q) = (Dy + (f − Dq/q)·y)/q`. -/
theorem deriv_div_add_weak (f q y : L) (hq : q ≠ 0) :
    (y / q)′ + f * (y / q) = (y′ + (f - q′ / q) * y) / q := by
  have h := deriv_mul_add_weak f q (y / q) hq
  have e : q * (y / q) = y := by field_simp
  rw [e] at h
  rw [eq_div_iff hq, h]
  ring

/-- **The checked identity transfers** (constant rows are unchanged). -/
theorem check_divQ (f : L) {m : ℕ} (g : Fin m → L) (q : L) (hq : q ≠ 0)
    (a : ParamRdeAns L m) (h : a.Check (f - q′ / q) (fun i => q * g i)) :
    (divQ q a).Check f g := by
  obtain ⟨hc, hW⟩ := h
  refine ⟨hc, ?_⟩
  change ∀ j : Fin (m + a.r), ∑ l, a.W l / q * a.A l j =
    Fin.addCases (fun i => -g i) (fun j' => (a.f j' / q)′ + f * (a.f j' / q)) j
  have e : ∀ j : Fin (m + a.r), ∑ l, a.W l / q * a.A l j = (∑ l, a.W l * a.A l j) / q := fun j => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
  refine Fin.addCases (fun i => ?_) (fun j' => ?_)
  · rw [e, hW]; simp only [Fin.addCases_left]; field_simp
  · rw [e, hW]; simp only [Fin.addCases_right]; rw [deriv_div_add_weak f q _ hq]

end Risch.P11b

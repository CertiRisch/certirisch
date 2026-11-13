import Risch.Jac.Places

/-!
# The used places of `y² = P`, `deg P` odd, by kind (ADR 0023 stage J5a; generalizes ADR 0020's
`used_kind` from degree 3)

Each kind carries the data the reduction-step identity needs (`Risch/Jac/Places.lean`):
* `KOrd α G`: `s = α + t`, `yp = G`, `G(0) ≠ 0`, `G² = P(α + t)`;
* `KWei α G`: `P(α) = 0`, `s = α + t²`, `yp = t·G(t²)`, `G(0) ≠ 0`;
* `KInf G`: `s = t⁻²`, `yp = t^{−n}·G(t²)` (`n = deg P`), `G(0) ≠ 0`.
-/

universe u

namespace Risch.Jac.Kinds

open Risch Risch.Hyp Risch.Tor.AJ Polynomial HahnSeries

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)

local notation "κ" => algebraMap C (LaurentSeries C)

/-- An ordinary place over `α`. -/
def KOrd (inp : HypInput) (q : Place inp C) (α : C) (G : PowerSeries C) : Prop :=
  q.s = κ α + T ∧ q.yp = ofPowerSeries ℤ C G ∧ PowerSeries.constantCoeff G ≠ 0 ∧
    G ^ 2 = (taylor α (Pk (C := C) inp) : PowerSeries C)

/-- A Weierstrass place over a root `α` of `P`. -/
def KWei (inp : HypInput) (q : Place inp C) (α : C) (G : PowerSeries C) : Prop :=
  (Pk (C := C) inp).eval α = 0 ∧ q.s = sq2 (κ α + T) ∧ q.yp = T * sq2 (ofPowerSeries ℤ C G) ∧
    PowerSeries.constantCoeff G ≠ 0

/-- The place at `∞`, `deg P` odd. -/
def KInf (inp : HypInput) (q : Place inp C) (G : PowerSeries C) : Prop :=
  q.s = sq2 T⁻¹ ∧ q.yp = T⁻¹ ^ (Pk (C := C) inp).natDegree * sq2 (ofPowerSeries ℤ C G) ∧
    PowerSeries.constantCoeff G ≠ 0

/-- The three kinds. -/
def Kinded (inp : HypInput) (q : Place inp C) : Prop :=
  (∃ α G, KOrd inp q α G) ∨ (∃ α G, KWei inp q α G) ∨ ∃ G, KInf inp q G

lemma kinded_neg {q : Place inp C} (h : Kinded inp q) : Kinded inp q.neg := by
  rcases h with ⟨α, G, hs, hy, hG0, hG⟩ | ⟨α, G, hα, hs, hy, hG0⟩ | ⟨G, hs, hy, hG0⟩
  · refine Or.inl ⟨α, -G, hs, ?_, by rw [map_neg]; exact neg_ne_zero.2 hG0, by rw [neg_sq, hG]⟩
    show -q.yp = _; rw [hy, map_neg]
  · refine Or.inr (Or.inl ⟨α, -G, hα, hs, ?_, by rw [map_neg]; exact neg_ne_zero.2 hG0⟩)
    show -q.yp = _; rw [hy, map_neg, map_neg, mul_neg]
  · refine Or.inr (Or.inr ⟨-G, hs, ?_, by rw [map_neg]; exact neg_ne_zero.2 hG0⟩)
    show -q.yp = _; rw [hy, map_neg, map_neg, mul_neg]

include hc in
/-- **Every used place of `y² = P`, `deg P` odd, is of one of the three kinds.** -/
lemma used_kinds (hodd : Odd (pdeg inp.P)) {q : Place inp C} (hq : IsUsed hc q) : Kinded inp q := by
  have hexp : ∀ p : Place inp C, IsExplicit hc p → Kinded inp p := by
    rintro p (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ | ⟨-, rfl⟩ | ⟨he, -, -, -⟩)
    · exact Or.inl ⟨α, _, rfl, rfl, sqrtPS_constantCoeff _ _, sqrtPS_sq _ _⟩
    · exact Or.inr (Or.inl ⟨α, _, hα, rfl, rfl, sqrtPS_constantCoeff _ _⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, rfl, sqrtPS_constantCoeff _ _⟩)
    · exact absurd he (Nat.not_even_iff_odd.2 hodd)
  rcases hq with hq | ⟨p, hp, rfl⟩
  · exact hexp q hq
  · exact kinded_neg (hexp p hp)

end Risch.Jac.Kinds

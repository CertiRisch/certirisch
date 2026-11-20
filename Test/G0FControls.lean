import Risch.G0F.Sound

/-!
# ADR 0031 (G0-F): the statement-level controls C1–C4 (Appendix A's `Ctl`) and their data
(Appendix B §4)

Verbatim from the signed-off ADR (draft v3). C4neg, the must-fail control, is
`scripts/g0f/C4neg.lean` (run by hand: it must not compile).
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Risch Risch.Run Risch.G0
open scoped Differential

universe u

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-! ## Statement-level controls (proved; checklist 2b; the v1 review's C1–C3, adapted to v2)

Problem `3·√x`: node `(x, 2)`, `f = 3·root 0`. One factor `F = w² − 9x`, `X = s²`, `W = 3s`,
`coord = s = w/3`. The run's v1 certificate for `W·X′ = 6s²` is `v = 2s³` (`icH`; `#guard`ed in
Appendix B §4). The forgery `icN` is `v = −2s³`, the antiderivative read on the other branch
(`σ : s ↦ −s`); v1's check rejects it, so in v2 it cannot be an answer (L-2), and the controls are
stated on the meaning's clause `CertHolds`. -/

namespace Ctl

abbrev xx : Lvl 0 := Lvl.x 0
def I7 : G0FInput := ⟨[⟨.x, 2⟩], .mul (.rat 3) (.root 0)⟩
def fa : Factor := ⟨[-9 * xx, 0, 1], [0, 1/3], xx ^ 2, 3 * xx⟩
def C7 : G0FCert := ⟨[], [fa]⟩
def icH : TowerIntegralCert Tower.base (gF fa) := ⟨xx ^ 3 + xx ^ 3, [], []⟩
def icN : TowerIntegralCert Tower.base (gF fa) := ⟨-(xx ^ 3 + xx ^ 3), [], []⟩
def sg : Lvl 0 := -xx

/-- D7's clause without the source equation `ρ(W) = E` (ADR 0028 v1's shape). -/
def CertHoldsW {inp : G0FInput} (R : G0FRealization inp C L) (fa : Factor)
    (ic : TowerIntegralCert Tower.base (gF fa)) : Prop :=
  fa.evalAt R.ev R.srcVal = 0 ∧
    ∃ ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ R.srcVal = certVal C ρ ic

/-- `2·a·a′ = 1` from `a² = x`, `x′ = 1`. -/
lemma two_a_da (a xL : L) (h : a ^ 2 = xL) (hd : xL′ = 1) : 2 * a * a′ = 1 := by
  rw [← hd, ← h, Derivation.leibniz_pow]
  simp [nsmul_eq_mul, smul_eq_mul]
  ring

lemma certVal_v (ρ : Lvl 0 →+* L) (ic : TowerIntegralCert Tower.base (gF fa))
    (hl : ic.logs = []) (hr : ic.roots = []) : certVal C ρ ic = (ρ ic.v)′ := by
  simp [certVal, hl, hr]

lemma certVal_H (R : G0FRealization I7 C L) (ρ : Lvl 0 →+* L) (hX : ρ (xx ^ 2) = R.ev xx) :
    certVal C ρ icH = 3 * ρ xx := by
  have h2 := two_a_da (ρ xx) _ (by rw [← map_pow]; exact hX) R.x_deriv
  rw [certVal_v ρ icH rfl rfl]
  simp only [icH, map_add, map_pow, Derivation.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  linear_combination (3 * ρ xx) * h2

lemma certVal_N (R : G0FRealization I7 C L) (ρ : Lvl 0 →+* L) (hX : ρ (xx ^ 2) = R.ev xx) :
    certVal C ρ icN = -(3 * ρ xx) := by
  have h2 := two_a_da (ρ xx) _ (by rw [← map_pow]; exact hX) R.x_deriv
  rw [certVal_v ρ icN rfl rfl]
  simp only [icN, map_neg, map_add, map_pow, Derivation.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  linear_combination (-(3 * ρ xx)) * h2

/-- **C1 (the forgery satisfies the weaker meaning).** Given any `ρ` reading `x` and `E` (S4
gives one), the clause without the source equation holds for `icN`, through `ρ ∘ σ`. -/
theorem holdsW_forged (R : G0FRealization I7 C L)
    (ρ : Lvl 0 →+* L) (hX : ρ (xx ^ 2) = R.ev xx) (hW : ρ (3 * xx) = R.srcVal)
    (hd : 1 ≤ degX sg) (hsX : subst sg (xx ^ 2) = xx ^ 2) (hsx : subst sg xx = -xx) :
    CertHoldsW R fa icN := by
  refine ⟨?_, ρ.comp (substHom sg hd), ?_, ?_⟩
  · have ha : (ρ xx) ^ 2 = R.ev xx := by rw [← map_pow]; exact hX
    rw [← hW]
    simp [Factor.evalAt, fa, List.zipIdx, map_ofNat]
    rw [← ha]; ring
  · show ρ (subst sg (xx ^ 2)) = _
    rw [hsX, hX]
  · rw [certVal_N R _ (by show ρ (subst sg (xx ^ 2)) = _; rw [hsX, hX])]
    show R.srcVal = -(3 * ρ (subst sg xx))
    rw [hsx, map_neg, ← hW, map_mul, map_ofNat]; ring

/-- **C2 (D7 rejects the forgery).** In every realization of `3·√x`, D7's clause fails for
`icN`: the source equation forces `ρ(s) = E/3`, and then `certVal = −E ≠ E`. -/
theorem holds_forged_false (R : G0FRealization I7 C L) : ¬ CertHolds R fa icN := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  rintro ⟨-, ρ, hX, hW, hE⟩
  have hX' : ρ (xx ^ 2) = R.ev xx := hX
  rw [certVal_N R ρ hX'] at hE
  have hW' : ρ (3 * xx) = R.srcVal := hW
  rw [map_mul] at hW'
  have h3 : (ρ 3 : L) = 3 := map_ofNat ρ 3
  rw [h3] at hW'
  have h0 : ρ xx = 0 := by
    have : (6 : L) * ρ xx = 0 := by linear_combination hE + hW'
    rcases mul_eq_zero.mp this with h | h
    · norm_num at h
    · exact h
  have : R.ev xx = 0 := by rw [← hX', map_pow, h0]; ring
  have hd := R.x_deriv
  rw [show R.ev (Lvl.x 0) = R.ev xx from rfl, this, map_zero] at hd
  exact zero_ne_one hd

/-- **C3 (D7 accepts the run's certificate)**, given a `ρ` with the source equation. -/
theorem holds_honest (R : G0FRealization I7 C L)
    (ρ : Lvl 0 →+* L) (hX : ρ (xx ^ 2) = R.ev xx) (hW : ρ (3 * xx) = R.srcVal) :
    CertHolds R fa icH := by
  refine ⟨?_, ρ, hX, hW, ?_⟩
  · have ha : (ρ xx) ^ 2 = R.ev xx := by rw [← map_pow]; exact hX
    rw [← hW]
    simp [Factor.evalAt, fa, List.zipIdx, map_ofNat]
    rw [← ha]; ring
  · rw [certVal_H R ρ hX, ← hW, map_mul, map_ofNat]

/-- **C4 (the re-review's; v3, N-2).** With the run's (checked) certificate, the clause without
the source equation already implies `CertHolds`: `E = certVal(ρ, icH)` forces `ρ(W) = E`. So for
answers the source equation is implied (defense in depth with `CheckedIC`); its negative control,
the same implication for the forgery `icN` (`C4neg`, Appendix C), does not compile. -/
theorem weak_imp_strong_honest (R : G0FRealization I7 C L) (h : CertHoldsW R fa icH) :
    CertHolds R fa icH := by
  obtain ⟨hF, ρ, hX, hE⟩ := h
  refine ⟨hF, ρ, hX, ?_, hE⟩
  have hX' : ρ (xx ^ 2) = R.ev xx := hX
  rw [hE, certVal_H R ρ hX']
  show ρ (3 * xx) = _
  rw [map_mul, map_ofNat]

end Ctl

end Risch.G0F

namespace Risch.G0F.Tests
open Risch Risch.Run Risch.G0 Risch.G0F

/-! ## 4. The statement-level controls' data (v2; the v1 review's C1–C3, Appendix A `Ctl`) -/

#guard checkParamF Ctl.fa
#guard checkG0F Ctl.I7 Ctl.C7
#guard (runG0F (fun _ => some Ctl.C7) Ctl.I7).tag == "integral"
-- the run's certificate is `icH` (v1's `risch` on `W·X′`)
#guard match ratIntegrals [Ctl.fa] with
  | some [p] => decide (p.2.1.v = Ctl.icH.v) && p.2.1.logs.isEmpty && p.2.1.roots.isEmpty
  | _ => false
-- v1's check accepts `icH` and rejects the forgery `icN` (so `icN` is never an answer, L-2)
#guard checkTowerIntegral Tower.base (gF Ctl.fa) Ctl.icH
#guard !checkTowerIntegral Tower.base (gF Ctl.fa) Ctl.icN
-- the deck map `σ : s ↦ −s` (C1's hypotheses)
#guard subst Ctl.sg (Ctl.xx ^ 2) = Ctl.xx ^ 2
#guard subst Ctl.sg Ctl.xx = -Ctl.xx
#guard 1 ≤ degX Ctl.sg


end Risch.G0F.Tests

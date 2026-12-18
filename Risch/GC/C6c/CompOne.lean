import Risch.GC.C6c.Defs
import Risch.GC.R2Stop
import Risch.GC.R2AcceptStep

/-!
# ADR 0065 C6c-2-S6b `absIrrDecide_one_length` (§28.13, D-C6c12-7 (a))

The run's certificates satisfy S6's `hone`: an accepted certificate's `mc.one` is `tables`' linear solve
(`Solver.solve`, `n` entries), kept by `withChain`.
-/

set_option autoImplicit false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC

variable {K : Type} [Field K] [DecidableEq K]

lemma solve_length (S : R2.Solver K) (sc v : List (Poly K)) (dv : Poly K) : (S.solve sc v dv).length = S.n := by
  simp [R2.Solver.solve]

lemma tables_one_length (C : Curve K) (B : OrderBasis K) : (R2.tables C B).1.length = C.n := by
  simp only [R2.tables]; rw [solve_length]; rfl

lemma round_stop_one {C : Curve K} {B : OrderBasis K} {p : Poly K} {c : MaxCert K} (hr : R2.round C B p = .stop c) :
    c.one.length ≤ C.n := by
  obtain ⟨Psi, R, -, rfl⟩ := R2.round_stop C B p hr
  obtain ⟨k, ch, chW, hc⟩ := withChain_fields (R2.preCert C B p Psi R) C.n
  rw [hc]; exact (tables_one_length C B).le

lemma round2_one {C : Curve K} {p : Poly K} :
    ∀ (f : ℕ) (B : OrderBasis K) {B' : OrderBasis K} {c : MaxCert K}, R2.round2 C p f B = some (B', c) →
      c.one.length ≤ C.n
  | 0, _, _, _, h => by simp [R2.round2] at h
  | f + 1, B, B', c, h => by
    rw [R2.round2] at h
    split at h
    · rename_i c' hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact round_stop_one hr
    · exact round2_one f _ h
    · simp at h

lemma acceptStep_one {C : Curve K} {p : Poly K} {fuel fueli : ℕ} {W : List (R2.Elt K)} {δ0 : List ℤ}
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (h : R2.acceptStep C p fuel fueli W δ0 = .accept B mc Bi mci δ) : mc.one.length ≤ C.n := by
  unfold R2.acceptStep at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i B1 mc1 h1
      split at h
      · simp at h
      · simp only [R2.AbsIrrResult.accept.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact round2_one _ _ h1

lemma constantsStep_ne_accept {C : Curve K} {W : List (R2.Elt K)} {δ0 : List ℤ}
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} :
    R2.constantsStep C W δ0 ≠ .accept B mc Bi mci δ := by
  unfold R2.constantsStep
  dsimp only
  split <;> simp

section Prin

variable {W : Type} [Inhabited W]

/-- **C6c-2-S6b (D-C6c12-7 (a), §28.13): the run's certificates satisfy S6's `hone`.** An accepted certificate from
`absIrrDecide` has `mc.one` of length at most `n` (its `one` is the linear solve of `tables C B`). -/
theorem absIrrDecide_one_length (C : Curve K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (h : R2.absIrrDecide C = .accept B mc Bi mci δ) : mc.one.length ≤ C.n := by
  unfold R2.absIrrDecide at h
  dsimp only at h
  split_ifs at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · unfold R2.decideFrom at h
      dsimp only at h
      split at h
      · simp at h
      · split_ifs at h
        · exact acceptStep_one h
        · exact absurd h constantsStep_ne_accept

end Prin

end Risch.GC.C6c

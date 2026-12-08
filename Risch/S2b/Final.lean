import Risch.QLog.Basic
import Risch.Build.Expr
import Risch.TB.Point

/-!
# ADR 0051 S2b-S: the draft's last proved statements

Moved verbatim from the v3.4 draft (`notes/decisions/0051-draft/v3.4/Draft.lean`) at S2b-S, so that
every signed statement of ADR 0051 that is proved lives in `Risch/` and is pinned by
`Test/S2bStatements.lean`:
- C-S6 `expLog_eq_one` (proved, v2);
- `exists_lawfulRep` (v3.3, R-3: C-S2's hypothesis is satisfiable);
- K1 over `K₀` (M-2): the sanity facts `isK₀LogForm_logDeriv` and `isK₀LogForm_deriv`, about
  `Risch.QLog.IsK₀LogForm` (the draft's `IsK₀LogForm`, moved at E1b-i′ with the same body).

The draft keeps C-S8 `hyp_nonvacuous` only, as a stated goal: accepted by the lead (2026-12-03) as a
stated limitation, for the later strengthening milestone (known debt; estimate 1,000–2,500).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.FF Risch.TB
open Risch.Build (ExpLog)
open scoped Differential

universe v

/-- **C-S6 (proved; v2).** In an exp/log structure, `E(a) = 1` with `a ∈ A` forces `a = 0`: so a
log entry `E(c·σᵢ) = 1` reads `c·σᵢ = 0`. -/
theorem expLog_eq_one {L : Type v} [Field L] [Differential L] (S : ExpLog L) {a : L} (ha : a ∈ S.A)
    (h1 : S.E a = 1) : a = 0 := by
  have h0 : (0 : L) ∈ S.A := S.A.zero_mem
  have hE0 : S.E 0 = 1 := by
    have h := S.E_add 0 h0 0 h0
    rw [add_zero] at h
    have hne : S.E 0 ≠ 0 := S.P_ne_zero _ (S.E_mem 0 h0)
    have : S.E 0 * (S.E 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact sub_eq_zero.mp h'
  rw [← S.Lg_E a ha, h1, ← hE0, S.Lg_E 0 h0]

/-- **(v3.3, R-3; proved) A lawful representative exists**, so C-S2's hypothesis is satisfiable
(noncomputably: `Quotient.out`; the compiled `repT` is lawful in fact but opaque). -/
theorem exists_lawfulRep : ∃ rep : FQRep, ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x :=
  ⟨fun x => Quotient.out x, fun x => Quotient.out_eq x⟩

section K1

open Risch.QLog

variable {K₀ : Type} [Field K₀] {k' : Type} [Field k'] [Differential k']

/-- **(proved; sanity, M-2)** `c·Dx/x` with a `K₀` coefficient is in `K₀`-log form (with
`c = c₀ ∈ FQ k` transcendental it is not in ℚ-log form: `x^{c₀}`, ADR 0039 M-1). -/
theorem isK₀LogForm_logDeriv (ι : K₀ →+* k') (c₀ : K₀) (x : k') (hx : x ≠ 0) :
    IsK₀LogForm ι (ι c₀ * (x′ / x)) :=
  ⟨0, [(c₀, x)], by simpa using hx, by simp⟩

/-- **(proved; sanity)** a derivative is in `K₀`-log form (`hs = []`). -/
theorem isK₀LogForm_deriv (ι : K₀ →+* k') (c : k') : IsK₀LogForm ι c′ :=
  ⟨c, [], by simp, by simp⟩

end K1

end Risch.S2b

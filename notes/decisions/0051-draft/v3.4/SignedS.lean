/-!
# ADR 0051, S2b-S: the signed statements moved at S2b-S (not compiled)

From the v3.4 draft before S2b-S moved them (branch `s2b-s`, 2026-12-08): C-S6 `expLog_eq_one`,
`exists_lawfulRep` (v3.3, R-3), and the K1 sanity facts `isK₀LogForm_logDeriv`, `isK₀LogForm_deriv`
(M-2; `IsK₀LogForm` is `Risch.QLog.IsK₀LogForm` since E1b-i′, the same body).
`scripts/gen_s2b_statements.py` pins them. Proofs included as in the draft.
-/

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

/-- **(proved; sanity, M-2)** `c·Dx/x` with a `K₀` coefficient is in `K₀`-log form (with
`c = c₀ ∈ FQ k` transcendental it is not in ℚ-log form: `x^{c₀}`, ADR 0039 M-1). -/
theorem isK₀LogForm_logDeriv (ι : K₀ →+* k') (c₀ : K₀) (x : k') (hx : x ≠ 0) :
    IsK₀LogForm ι (ι c₀ * (x′ / x)) :=
  ⟨0, [(c₀, x)], by simpa using hx, by simp⟩

/-- **(proved; sanity)** a derivative is in `K₀`-log form (`hs = []`). -/
theorem isK₀LogForm_deriv (ι : K₀ →+* k') (c : k') : IsK₀LogForm ι c′ :=
  ⟨c, [], by simp, by simp⟩

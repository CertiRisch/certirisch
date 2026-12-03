/-!
# ADR 0051, Part B: signed statements whose draft sections moved (not compiled)

S2b-C2 replaced the v3.4 draft's sections `Real` and `Ops` (their definitions in `Risch/S2b/Run.lean`,
`OpsCore.lean`, `Ops.lean`) by "moved" comments (signed off by the lead, 2026-12-03). Two of their
theorems are pinned by the statement check: their signed text, verbatim from the draft at `3f4cbe34`.
-/

/-- **B-S9 (proved; checklist item 10, non-vacuity).** B-S2 quantifies over realizations over
`K₀`: every regular tower over `K₀`, **exp steps included**, has one over any embedding `κ` of `K₀`
(ADR 0039 M4's `exists_realizationK`, whose model `MO C n` covers exp steps). -/
theorem realizationK_exists_exp {n : ℕ} (T : TowerK K₀ n) (hT : IsRegularTowerK T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),
      ρ.κ = κ :=
  exists_realizationK T hT C κ

/-- **B-S5c (proved, `rfl`; v2, H-2: a pin).** At `ℚ` with today's readers the re-typed check is
today's `WeakNormEvX.check`. -/
theorem WeakNormEvXG.check_ofQ [Risch.Run.ToRat K] [FastResultant K] (η : Poly K) (f : Frac K)
    (e : Risch.Exp.WeakNormEvX K) :
    WeakNormEvXG.check (ExpOps.ofQ K) η f ⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ =
      e.check η f :=
  rfl

import Risch.GC.C6c7.Main
import Risch.GK.C6c7.Complete
import Risch.AlgC.M3.CompleteM3
import Risch.AlgC.M4.P4.Irr

/-!
# ADR 0065 §28.57: milestones 3 and 4 inside class C (the lead's Q1, 2026-12-23)

Milestone 3's and milestone 4's scopes lie inside class C's: `SC_of_S3`, `SC_of_S4` (`S₄` implies `Valid`, so this is
stronger than `S4 inp → inp.Valid → SC inp`). Completeness is monotone in the scope (`CompleteOn2.mono`; the
`outOfScope` meaning `¬ S` needs the new scope inside the old one outright), so class C's completeness gives
completeness on `S₃` and `S₄` for `integrateMCcQ` (`completeOn_S3_MCcQ`, `completeOn_S4_MCcQ`) and for `integrateMC`
(`completeOn_S3_MC`, `completeOn_S4_MC`): the statements milestones 3 and 4 can leave `integrateMC` behind, with no
published completeness lost. Milestones 3 and 4 refuse every input outside their scopes (`refused_M3_of_not_S3`,
`refused_M4_of_not_S4`), so every input they answer lies in `SC` (`SC_of_M3_answers`, `SC_of_M4_answers`).
Pinned: `SC_of_S3`, `SC_of_S4` and the four corollaries (`Test/Adr65C6c7Statements.lean`).
-/

set_option autoImplicit false

open Polynomial CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c

namespace Risch.GC.C6c7


/-- From absolute irreducibility to irreducibility over `ℚ(x)` (monic; Gauss). -/
theorem irreducibleK_of_absIrr (C : Curve) (h : AbsIrr C) : Irreducible C.toPolyK := by
  have hm : C.toPoly.Monic := Risch.GC.K.toPoly_monic C
  have hinj : Function.Injective (Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))) :=
    Polynomial.map_injective _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  have h1 : Irreducible C.toPoly := hm.isPrimitive.irreducible_of_irreducible_map_of_injective hinj h
  exact (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).1 h1

/-- **Kummer case.** A curve that normalizes to a K1 curve is absolutely irreducible: Eisenstein over `ℚ̄(x)` on the
normalized curve `wⁿ = S` (`irreducible_of_checkEis` at `Ck := ℚ̄`), the scaling `y = Q·w`, then Gauss over `ℚ̄[x]`. -/
theorem absIrr_of_kumIn (C : Curve) (hk : M3.kumIn C = true) : AbsIrr C := by
  unfold M3.kumIn at hk
  cases hn : M3.normC C with
  | none => simp [hn] at hk
  | some cq =>
    obtain ⟨C', Q⟩ := cq
    simp only [hn] at hk
    obtain ⟨T, S, hT, hSQ, rfl⟩ := M3.normC_eq hn
    have hn2 := Risch.G5.two_le_n_of_superF hT
    obtain ⟨hTSQ, hQ0⟩ := M3.normSQ_facts hn2 hSQ
    set ψ : ℚ[X] →+* RatFunc (AlgebraicClosure ℚ) := (algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ))).comp (Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))
    have hψ : Function.Injective ψ :=
      (IsFractionRing.injective (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ))).comp (Polynomial.map_injective _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective)
    have h' := Risch.GCInt.irreducible_of_checkEis _ _ (M3.checkEis_eisOf_kum _ hk) (AlgebraicClosure ℚ)
    have hK : ∀ (C₀ : Curve) (f : PQ), Risch.G5.superF C₀ = some f →
        C₀.toPoly.map ψ = X ^ C₀.n - Polynomial.C (ψ (CPolynomial.toPoly f)) := fun C₀ f hf => by
      rw [Risch.G5.toPoly_of_superF C₀ hf]; simp [Polynomial.map_sub]
    change Irreducible ((M3.supC C.n S).toPoly.map ψ) at h'
    rw [hK _ _ (M3.superF_supC hn2 S)] at h'
    have hirrK : Irreducible (C.toPoly.map ψ) := by
      rw [hK _ _ hT, hTSQ, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, map_mul, map_pow]
      exact M3.irreducible_pow_sub_mul_pow _ _ _
        ((map_ne_zero_iff _ hψ).2 (Risch.Poly.toPoly_ne_zero hQ0)) h'
    have hm : (C.toPoly.map (Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))).Monic := (Risch.GC.K.toPoly_monic C).map _
    unfold AbsIrr
    refine (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc (AlgebraicClosure ℚ))).2 ?_
    rw [Polynomial.map_map]
    exact hirrK

/-- **Class P case** (milestone 4's `irreducible_Ck` at `Ck := ℚ̄`). -/
theorem absIrr_of_classP (C : Curve) (hC : M4.ClassP C) : AbsIrr C :=
  M4.P4.irreducible_Ck (AlgebraicClosure ℚ) C hC

/-- `S₃ ⊆ SC`. -/
theorem SC_of_S3 (inp : AlgInput) (h : M3.S3 inp) : SC inp := by
  obtain ⟨hk, hd⟩ := h
  have ha := absIrr_of_kumIn inp.C hk
  have hV : inp.C.Valid = true := by
    unfold M3.kumIn at hk
    cases hn : M3.normC inp.C with
    | none => simp [hn] at hk
    | some cq =>
      obtain ⟨T, S, hT, -, -⟩ := M3.normC_eq hn
      exact (M1.superF_valid hT).1
  exact ⟨⟨hV, irreducibleK_of_absIrr _ ha, hd⟩, ha⟩

/-- `S₄ ⊆ SC` (stronger than the lead's `S4 inp → inp.Valid → SC inp`: `S₄` implies `Valid`). -/
theorem SC_of_S4 (inp : AlgInput) (h : M4.S4 inp) : SC inp := by
  rcases h with h3 | ⟨hP, hd⟩
  · exact SC_of_S3 inp h3
  · have ha := absIrr_of_classP inp.C hP
    obtain ⟨⟨hn, hlen, -⟩, -, -⟩ := hP
    have hV : inp.C.Valid = true := by
      simp [Curve.Valid, hlen]; omega
    exact ⟨⟨hV, irreducibleK_of_absIrr _ ha, hd⟩, ha⟩

/-- The lead's form. -/
theorem SC_of_S4_valid (inp : AlgInput) (h : M4.S4 inp) (_hv : inp.Valid) : SC inp := SC_of_S4 inp h

/-- Completeness is monotone in the scope (all four fields; `outOfScope`'s meaning `¬ S` needs `S' ⊆ S` outright). -/
theorem _root_.Risch.AlgC.M2.CompleteOn2.mono {S S' : AlgInput → Prop} {run : (inp : AlgInput) → AlgResult2 inp}
    (hS : ∀ inp, S' inp → S inp) (h : CompleteOn2 S run) : CompleteOn2 S' run where
  sound := h.sound
  total := fun inp hv hs => h.total inp hv (hS inp hs)
  refused_of_invalid := h.refused_of_invalid
  refused_meaning := fun inp why hr => by
    have hm := h.refused_meaning inp why hr
    cases why with
    | outOfScope => exact fun hs => hm (hS inp hs)
    | _ => exact hm

/-- Point 4's corollaries. For the run after the switch (`integrateMCcQ`, which `integrateMC` becomes in the smallest
step) and for today's `integrateMC`: complete on `S₃` and on `S₄`. -/
theorem completeOn_S4_MCcQ : CompleteOn2 M4.S4 Risch.AlgCK.integrateMCcQ :=
  CompleteOn2.mono SC_of_S4 Risch.AlgCK.completeOn_MCcQ
theorem completeOn_S3_MCcQ : CompleteOn2 M3.S3 Risch.AlgCK.integrateMCcQ :=
  CompleteOn2.mono SC_of_S3 Risch.AlgCK.completeOn_MCcQ
theorem completeOn_S4_MC : CompleteOn2 M4.S4 integrateMC :=
  CompleteOn2.mono SC_of_S4 completeOn_MC
theorem completeOn_S3_MC : CompleteOn2 M3.S3 integrateMC :=
  CompleteOn2.mono SC_of_S3 completeOn_MC

/-! ## Where milestones 3 and 4 answer at all (the lead's count of valid inputs outside `SC` they answer) -/

/-- Milestone 3 refuses every input outside `S₃` (`integrateM2` answers only on `S₂ ⊆ S₃`). -/
theorem refused_M3_of_not_S3 (inp : AlgInput) (h : ¬ M3.S3 inp) : ∃ why, M3.integrateM3 inp = .refused why := by
  unfold M3.integrateM3
  split_ifs with h1 hk hd
  · by_cases hd : inp.den = 0
    · exact ⟨.zeroDenominator, by simp [M2.integrateM2, h1, hd]⟩
    · exact absurd (M3.S3_of_S2 inp ⟨h1, hd⟩) h
  · exact ⟨_, rfl⟩
  · exact absurd ⟨hk, hd⟩ h
  · exact ⟨_, rfl⟩

/-- Milestone 4 refuses every input outside `S₄`. -/
theorem refused_M4_of_not_S4 (inp : AlgInput) (h : ¬ M4.S4 inp) :
    ∃ why, M4.P8.integrateM4 inp = .refused why := by
  have hP : ¬ (M4.classPB inp.C = true ∧ inp.den ≠ 0) := fun hb =>
    h (Or.inr ⟨(M4.classPB_iff inp.C).1 hb.1, hb.2⟩)
  unfold M4.P8.integrateM4
  split_ifs with h1 h2 h3
  · exfalso; apply hP; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1; exact ⟨h1.1.1, h1.1.2⟩
  · exfalso; apply hP; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2; exact ⟨h2.1.1, h2.1.2⟩
  · exfalso; apply hP; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h3; exact ⟨h3.1, h3.2⟩
  · exact refused_M3_of_not_S3 inp fun h3' => h (Or.inl h3')

/-- **The count is zero, by proof:** every input milestone 4 (hence milestone 3) answers lies in `SC`. -/
theorem SC_of_M4_answers (inp : AlgInput) (h : ∀ why, M4.P8.integrateM4 inp ≠ .refused why) : SC inp := by
  by_contra hc
  obtain ⟨why, hw⟩ := refused_M4_of_not_S4 inp fun h4 => hc (SC_of_S4 inp h4)
  exact h why hw

theorem SC_of_M3_answers (inp : AlgInput) (h : ∀ why, M3.integrateM3 inp ≠ .refused why) : SC inp := by
  by_contra hc
  obtain ⟨why, hw⟩ := refused_M3_of_not_S3 inp fun h3 => hc (SC_of_S3 inp h3)
  exact h why hw

end Risch.GC.C6c7

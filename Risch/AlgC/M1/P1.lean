import Risch.AlgC.M1.Scope
import Risch.GCInt.Eis

/-!
# ADR 0054 stage P1: irreducibility of `yⁿ − T`, validity on the scope

M1-D5 (`eisOf`), M1-S1 (`checkEis_eisOf`), M1-S2 (`irreducible_of_checkEis'`), M1-D6
(`curveService`), M1-S3 (`valid_of_superM1`); statements and definitions verbatim from ADR 0054
Appendix A (v3).
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain
open scoped Differential

/-! ### P1. Irreducibility of `yⁿ − T` (Eisenstein at `π = T`; Stichtenoth Cor. 3.7.4 over `ℚ̄`) -/

/-- **M1-D5. The Eisenstein witness at `π = T`** for `yⁿ = T` (ADR 0032 amendment B's `EisW`):
`a₀ = −T = T·(−1)`, `aᵢ = 0`, the Bézout pair of `T, T′` from `normXgcd`, and `0·T + (−1)(−1) = 1`. -/
def eisOf (C : Curve) : EisW :=
  match superF C with
  | some T =>
    let g := CPolynomial.normXgcd T (CPolynomial.derivative T)
    ⟨T, -1, List.replicate C.n 0, g.2.1, g.2.2, 0, -1⟩
  | none => default

/-- **M1-S1 (P1 complete).** On G5's curves the Eisenstein witness passes. -/
theorem checkEis_eisOf (C : Curve) (h : superM1 C = true) : checkEis C (eisOf C) = true := by
  unfold superM1 at h
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true] at h
    obtain ⟨hsc, hsq⟩ := h
    unfold inScope5 at hsc
    simp only [hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
    obtain ⟨⟨_, hg1⟩, _⟩ := hsc
    have hd : 2 ≤ T.natDegree := by
      unfold supGenus at hg1
      by_contra hlt
      have : T.natDegree - 1 ≤ 1 := by omega
      have : (C.n - 1) * (T.natDegree - 1) / 2 ≤ (C.n - 1) * 1 / 2 := by
        apply Nat.div_le_div_right; exact Nat.mul_le_mul_left _ this
      interval_cases h2 : T.natDegree <;> simp_all
    unfold superF at hT
    split_ifs at hT with hV
    obtain ⟨hValid, hdrop⟩ := Bool.and_eq_true_iff.1 hV
    cases hT
    have hb := CPolynomial.normXgcd_bezout (-(C.low.getD 0 0))
      (CPolynomial.derivative (-(C.low.getD 0 0))) 0
    simp only [CPolynomial.Bezout] at hb
    unfold sqfreeQ at hsq
    rw [beq_iff_eq] at hsq
    unfold eisOf
    rw [superF, if_pos hV]
    simp only [checkEis, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨by omega, hValid⟩, ?_⟩, ?_⟩, ?_⟩, by ring⟩
    · show C.low.getD 0 0 = _; ring
    · intro i hi
      by_cases h0 : i = 0
      · exact Or.inl h0
      · right
        have hz : C.low.getD i 0 = 0 := by
          rw [List.all_eq_true] at hdrop
          rcases Nat.lt_or_ge i C.low.length with hl | hl
          · have hm : C.low.getD i 0 ∈ C.low.drop 1 := by
              rw [List.getD_eq_getElem _ _ hl, List.mem_iff_getElem]
              exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
            simpa using hdrop _ hm
          · exact List.getD_eq_default _ _ hl
        show C.low.getD i 0 = _
        rw [hz]; simp [lget]
    · rw [← hb, hsq]


/-- **M1-S2 (P1 sound over `ℚ(x)`).** `checkEis` gives irreducibility over `ℚ(x)` (from AB-S1 over
`AlgebraicClosure ℚ`, since a factorization over `ℚ(x)` stays one over `Ck(x)`). -/
theorem irreducible_of_checkEis' (C : Curve) (w : EisW) (h : checkEis C w = true) :
    Irreducible C.toPolyK := by
  have h1 := irreducible_of_checkEis C w h (AlgebraicClosure ℚ)
  have hmon := toPoly_monic C
  have hirr : Irreducible C.toPoly := Polynomial.Monic.irreducible_of_irreducible_map _ _ hmon h1
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ) hmon).1 hirr

/-- **M1-D6. P1 as a service** (the instance; its fields are AB-S1, M1-S1). Computable (rule R2,
review L-1): `#guard`ed in Appendix B. -/
def curveService : Service Curve EisW (fun C => superM1 C = true)
    (fun C => ∀ (Ck : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck],
      Irreducible (C.toPoly.map ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp
        (Polynomial.mapRingHom (algebraMap ℚ Ck))))) where
  produce := eisOf
  check := checkEis
  sound C w h Ck _ _ _ := irreducible_of_checkEis C w h Ck
  complete := checkEis_eisOf

/-- **M1-S3 (validity is decided on the scope).** On `superM1` curves every input with `den ≠ 0`
is valid: `Valid` needs no search (W4 is not needed on this scope). -/
theorem valid_of_superM1 (inp : AlgInput) (h : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    inp.Valid := by
  refine ⟨?_, irreducible_of_checkEis' inp.C _ (checkEis_eisOf inp.C h), hd⟩
  unfold superM1 at h
  cases hT : superF inp.C with
  | none => simp [hT] at h
  | some T =>
    unfold superF at hT
    split_ifs at hT with hV
    exact (Bool.and_eq_true_iff.1 hV).1

end Risch.AlgC.M1

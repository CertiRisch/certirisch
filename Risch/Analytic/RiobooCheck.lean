import Risch.Analytic.Rioboo

/-!
# ADR 0069 stage R2 (Rioboo step 2): the checked certificate (trust base; for sign-off before merging)

Part 1: the chain checker over `ℚ[x]` (CompPoly) and its soundness: an accepted chain is a `RiobooChain` (D-RC) of the
images in `ℝ[X]`. No gcd is computed: every check is a product compared with a witness (CLAUDE.md, kernel checks).
-/

open Polynomial

namespace Risch.Analytic.A6r

open Risch

/-- `ℚ[x]` (CompPoly) into `ℝ[X]`. -/
noncomputable def toR : Poly ℚ →+* ℝ[X] :=
  (Polynomial.mapRingHom (algebraMap ℚ ℝ)).comp (CompPoly.CPolynomial.ringEquiv (R := ℚ)).toRingHom

/-- **D-CW (certificate language).** A chain witness: `LogToAtan`'s steps with their data. -/
inductive ChainW where
  | div (P : Poly ℚ)
  | swap (w : ChainW)
  | step (C D G P qa qb : Poly ℚ) (w : ChainW)
  deriving DecidableEq

/-- **D-CC (checker).** The chain's arctangent arguments if `w` is a chain for `(A, B)`: every condition is a
comparison of products. -/
def checkChain : Poly ℚ → Poly ℚ → ChainW → Option (List (Poly ℚ))
  | A, B, .div P => if B ≠ 0 ∧ A = P * B then some [P] else none
  | A, B, .swap w => checkChain (-B) A w
  | A, B, .step C D G P qa qb w =>
    if G ≠ 0 ∧ A = G * qa ∧ B = G * qb ∧ B * D - A * C = G ∧ A * D + B * C = P * G then
      (checkChain D C w).map (P :: ·)
    else none

/-- **R2-C (soundness of the chain checker).** -/
theorem checkChain_sound {A B : Poly ℚ} {w : ChainW} {Ps : List (Poly ℚ)}
    (h : checkChain A B w = some Ps) : RiobooChain (toR A) (toR B) (Ps.map toR) := by
  induction w generalizing A B Ps with
  | div P =>
    simp only [checkChain] at h
    split_ifs at h with hc
    cases h
    refine RiobooChain.div ?_ (by rw [hc.2, map_mul])
    intro h0
    apply hc.1
    exact (map_eq_zero_iff toR (by
      intro p q hpq
      exact (CompPoly.CPolynomial.ringEquiv (R := ℚ)).injective
        (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective hpq))).1 h0
  | swap w ih =>
    simp only [checkChain] at h
    exact RiobooChain.swap (by simpa [map_neg] using ih h)
  | step C D G P qa qb w ih =>
    simp only [checkChain] at h
    split_ifs at h with hc
    obtain ⟨Ps', hPs', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hG, hA, hB, hbez, hP⟩ := hc
    have hinj : Function.Injective toR := fun p q hpq =>
      (CompPoly.CPolynomial.ringEquiv (R := ℚ)).injective
        (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective hpq)
    refine RiobooChain.step (C := toR C) (D := toR D) (G := toR G) ((map_ne_zero_iff toR hinj).2 hG)
      ⟨toR qa, by rw [hA, map_mul]⟩ ⟨toR qb, by rw [hB, map_mul]⟩
      (by rw [← map_mul, ← map_mul, ← map_sub, hbez]) (by rw [← map_mul, ← map_mul, ← map_add, hP, map_mul])
      (ih hPs')

end Risch.Analytic.A6r

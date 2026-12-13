import Risch.GC.R2Total

/-!
# C1 T6: Round 2 stops at once on a maximal basis (ADR 0065 §11.4 T6)

`discDeg_mono`: if every element of `B′` lies in the `K[x]`-span of `B`, then `disc B′ = det(Q)²·disc B` for the
polynomial change-of-basis matrix `Q`, so `deg disc B ≤ deg disc B′`. With the enlarge lemma (an enlargement lowers
`deg disc` by ≥ 2 and keeps `R2Inv`, whose basis elements are integral), a round on a basis whose span contains
every integral element must stop (`round_stop_of_max`). This is what makes `absIrrDecide`'s re-runs of Round 2 on
the normalized basis return that basis unchanged (`round2_of_max`).
-/

namespace Risch.GC.R2

open CompPoly Polynomial

variable {K : Type} [Field K] [DecidableEq K] {C : Curve K}

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

/-- **The discriminant's degree is monotone under inclusion of spans.** -/
theorem discDeg_mono {B B' : OrderBasis K} (hc : R2Core C B) (hc' : R2Core C B')
    (hsub : ∀ j : Fin C.n, B'.elemR C j ∈ B.spanR C) (h0 : discOf C B' ≠ 0) : discDeg C B ≤ discDeg C B' := by
  haveI := KR.nontrivial_FF C hc.low (by have := hc.n2; omega)
  have hF : KR.BasisFacts C B (c1Of C B 1) := basisFacts_c1 (bridgeCore hc)
  have hF' : KR.BasisFacts C B' (c1Of C B' 1) := basisFacts_c1 (bridgeCore hc')
  have hP : ∀ r : Fin C.n, ∃ P : Fin C.n → A, ∑ j, P j • B.elemR C j = B'.elemR C r := fun r =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (hsub r)
  choose P hPr using hP
  set Pm : Matrix (Fin C.n) (Fin C.n) A := Matrix.of P
  have hdisc : tp (discOf C B') = Pm.det ^ 2 * tp (discOf C B) := by
    have hold : (KR.bK hF' : Fin C.n → FF C) =
        ((Pm.map (algebraMap A (RatFunc K))).map (algebraMap (RatFunc K) (FF C))).mulVec (KR.bK hF) := by
      funext r
      rw [KR.bK_apply, KR.bv_eq_elem hF', ← hPr r, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [KR.bK_apply, KR.bv_eq_elem hF, Matrix.map_apply, Matrix.map_apply, ← IsScalarTower.algebraMap_apply,
        Algebra.smul_def]
      rfl
    have := discr_old_eq (KR.bK hF) (Pm.map (algebraMap A (RatFunc K))) (KR.bK hF') hold
    rw [KR.discr_bK hF, KR.discr_bK hF',
      show (Pm.map (algebraMap A (RatFunc K))).det = algebraMap A (RatFunc K) Pm.det from
        (RingHom.map_det (algebraMap A (RatFunc K)) Pm).symm, ← map_pow, ← map_mul] at this
    have hinj := IsFractionRing.injective A (RatFunc K)
    rw [discOf, discOf, TOf_eq' (p := 1), TOf_eq' (p := 1)]
    exact hinj this
  have h0' : tp (discOf C B') ≠ 0 := fun h => h0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  have hdet0 : Pm.det ≠ 0 := fun hd => h0' (by rw [hdisc, hd]; simp)
  have hD0 : tp (discOf C B) ≠ 0 := fun hd => h0' (by rw [hdisc, hd, mul_zero])
  unfold discDeg
  rw [← CPolynomial.toPoly_natDegree, ← CPolynomial.toPoly_natDegree, hdisc,
    Polynomial.natDegree_mul (pow_ne_zero _ hdet0) hD0]
  omega

/-- **T6.** A round on a basis whose span contains every integral element stops. -/
theorem round_stop_of_max {B : OrderBasis K} {p : Poly K} (h : R2Inv C B p)
    (hmax : ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ B.spanR C) : ∃ c, round C B p = .stop c := by
  rcases hr : round C B p with c | B' | _
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨h', hdrop⟩ := enlarge_spec' h hr
    have hsub : ∀ j : Fin C.n, B'.elemR C j ∈ B.spanR C := fun j => hmax _ (h'.int j)
    have := discDeg_mono h.toCore h'.toCore hsub h'.disc0
    omega
  · exact absurd hr round_ne_stuck

/-- **T6 for `round2`**: on such a basis, `round2` (any fuel ≥ 1) returns the basis itself. -/
theorem round2_of_max {B : OrderBasis K} {p : Poly K} (h : R2Inv C B p)
    (hmax : ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ B.spanR C) (f : ℕ) :
    ∃ c, round2 C p (f + 1) B = some (B, c) ∧ round C B p = .stop c := by
  obtain ⟨c, hc⟩ := round_stop_of_max h hmax
  exact ⟨c, by rw [round2, hc], hc⟩

/-- **T6, local form** (over `R2InvLoc`, e.g. at infinity with `p = t`). -/
theorem round_stop_of_max_loc {B : OrderBasis K} {p : Poly K} (h : R2InvLoc C B p)
    (hmax : ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ B.spanR C) : ∃ c, round C B p = .stop c := by
  rcases hr : round C B p with c | B' | _
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨h', hdrop⟩ := enlarge_loc' h hr
    have hsub : ∀ j : Fin C.n, B'.elemR C j ∈ B.spanR C := fun j => hmax _ (h'.int j)
    have := discDeg_mono h.toCore h'.toCore hsub h'.disc0
    omega
  · exact absurd hr round_ne_stuck

/-- **T6 for `round2`, local form.** -/
theorem round2_of_max_loc {B : OrderBasis K} {p : Poly K} (h : R2InvLoc C B p)
    (hmax : ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ B.spanR C) (f : ℕ) :
    ∃ c, round2 C p (f + 1) B = some (B, c) ∧ round C B p = .stop c := by
  obtain ⟨c, hc⟩ := round_stop_of_max_loc h hmax
  exact ⟨c, by rw [round2, hc], hc⟩

end Risch.GC.R2

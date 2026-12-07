import Risch.S2b.RelFree
import Risch.TB.Indep

/-!
# ADR 0051 S2b-C1: the irreducibility certificate is sound (the spike's H and H′)

**H′ `isPowQ_complete`:** a `p`-th power in `ℚ` passes `isPowQ` (`natRootExact`'s binary search
finds an exact root within its fuel `log₂ a + 2`).

**H `irrCheck_sound`:** `irrCheck` at a point `pt` certifies that `β ∈ FQ m` has no `p`-th root in
`FQ m`. Let `R = ℤ[c₀, …, c_m]` and `𝔭 = ker(R → ℚ, c ↦ pt)`, a prime. `β`'s checked representative
`N/D` has `D(pt) ≠ 0`, so `β` lies in the localization `O = R_𝔭` (inside `Frac R`), which is
integrally closed (`R` is a UFD). A root `b` of `Xᵖ − β` is integral over `O`, so `b ∈ O`, and the
point's evaluation `O → ℚ` sends `bᵖ = β` to `b(pt)ᵖ = q`, a `p`-th power in `ℚ`, against
`isPowQ q p = false` (H′).
-/

namespace Risch.S2b

open Risch Risch.FF Risch.TB

/-! ## H′: `isPowQ` is complete -/

/-- The binary search finds `b` in `[lo, hi]` when the interval is shorter than `2 ^ fuel`. -/
theorem natRootExact_go_complete {a p b : ℕ} (hp : 0 < p) (hb : b ^ p = a) :
    ∀ fuel lo hi, lo ≤ b → b ≤ hi → hi + 1 - lo < 2 ^ fuel → natRootExact.go a p fuel lo hi = true
  | 0, lo, hi, hlo, hhi, hs => by simp at hs; omega
  | fuel + 1, lo, hi, hlo, hhi, hs => by
    have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
    rw [h2] at hs
    unfold natRootExact.go
    have hle : ¬ lo > hi := by omega
    simp only [hle, ↓reduceIte]
    by_cases hv : ((lo + hi) / 2) ^ p = a
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      by_cases hlt : ((lo + hi) / 2) ^ p < a
      · simp only [hlt, ↓reduceIte]
        have hmid : (lo + hi) / 2 < b := by
          by_contra hc
          push Not at hc
          have := Nat.pow_le_pow_left hc p
          omega
        exact natRootExact_go_complete hp hb fuel _ hi (by omega) hhi (by omega)
      · simp only [hlt, ↓reduceIte]
        have hmid : b < (lo + hi) / 2 := by
          by_contra hc
          push Not at hc
          have := Nat.pow_le_pow_left hc p
          omega
        exact natRootExact_go_complete hp hb fuel lo _ hlo (by omega) (by omega)

/-- `natRootExact` accepts every exact `p`-th power (`p ≥ 1`). -/
theorem natRootExact_complete (b p : ℕ) (hp : 0 < p) : natRootExact (b ^ p) p = true := by
  unfold natRootExact
  have hb : b ≤ b ^ p := Nat.le_self_pow hp.ne' b
  have hlog := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (b ^ p)
  have h2 : 2 ^ (Nat.log 2 (b ^ p) + 2) = 2 * 2 ^ (Nat.log 2 (b ^ p)).succ := by
    rw [Nat.succ_eq_add_one, pow_succ 2 (Nat.log 2 (b ^ p) + 1)]; ring
  exact natRootExact_go_complete hp rfl _ 0 (b ^ p) (Nat.zero_le _) hb (by omega)

/-- **H′ (the spike's `isPowQ_complete`).** A `p`-th power in `ℚ` (`p ≥ 1`) passes `isPowQ`. -/
theorem isPowQ_complete (q r : ℚ) (p : ℕ) (hp : 0 < p) (h : r ^ p = q) : isPowQ q p = true := by
  subst h
  unfold isPowQ
  have hsign : ((r ^ p).num ≥ 0 || decide (p % 2 = 1)) = true := by
    rcases Nat.even_or_odd p with he | ho
    · have : 0 ≤ (r ^ p).num := Rat.num_nonneg.mpr (he.pow_nonneg r)
      rw [Rat.num_pow] at this
      simp [this]
    · simp [Nat.odd_iff.mp ho]
  rw [hsign, Rat.num_pow, Rat.den_pow, Int.natAbs_pow, natRootExact_complete _ _ hp,
    natRootExact_complete _ _ hp]
  rfl

/-! ## H: `irrCheck` is sound -/

section Irr

open MvPolynomial

variable {m : ℕ}

/-- `evalAt`'s success: the checked representative's value at the point, with nonzero denominator. -/
theorem evalAt_some (rep : FQRep) (pt : ℕ → ℚ) {x : FQ m} {q : ℚ}
    (h : FQOps.evalAt rep pt x = some q) :
    ∃ N D : MvPolynomial (Fin (m + 1)) ℤ, evPt pt D ≠ 0 ∧
      FQ.toFrac x = algebraMap _ (FQpair.Fk m) N / algebraMap _ (FQpair.Fk m) D ∧
      q = evPt pt N / evPt pt D := by
  unfold FQOps.evalAt at h
  cases hr : FQOps.rep? rep x with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, bind, Option.bind_some] at h
    have hmk : FQ.mk r = x := by
      unfold FQOps.rep? at hr
      simp only at hr
      split_ifs at hr with hh
      cases hr; exact hh
    split_ifs at h with hd
    cases h
    refine ⟨denK m r.n.val, denK m r.d.val, by rw [evPt_denK]; exact hd, ?_, ?_⟩
    · rw [← hmk, FQ.toFrac_mk]; rfl
    · rw [evPt_denK, evPt_denK]

/-- **H (the spike's `irrCheck_sound`).** `irrCheck` at a point certifies that `β` has no `p`-th
root in `FQ m` (`p ≥ 1`). -/
theorem irrCheck_sound (rep : FQRep) (pt : ℕ → ℚ) (p : ℕ) (hp : 0 < p) (β : FQ m)
    (h : irrCheck rep pt p β = true) : ∀ b : FQ m, b ^ p ≠ β := by
  classical
  intro b hb
  unfold irrCheck at h
  cases he : FQOps.evalAt rep pt β with
  | none => rw [he] at h; cases h
  | some q =>
  rw [he] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨-, hpow⟩ := h
  -- the localization at the point's prime, inside `Frac R`
  set R := MvPolynomial (Fin (m + 1)) ℤ
  set K := FQpair.Fk m
  set ev : R →+* ℚ := evPt pt
  have hpr : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  set M := (RingHom.ker ev).primeCompl
  have hM : M ≤ nonZeroDivisors R := fun s hs => mem_nonZeroDivisors_of_ne_zero fun h0 => hs (by
    rw [h0]; exact (RingHom.ker ev).zero_mem)
  obtain ⟨N, D, hD, hβ, hq⟩ := evalAt_some rep pt he
  set O := Localization.subalgebra K M hM
  have : IsIntegrallyClosed O := isIntegrallyClosed_of_isLocalization O M hM
  have hunit : ∀ s : M, IsUnit (ev s) := fun s => isUnit_iff_ne_zero.mpr fun h0 =>
    s.2 (RingHom.mem_ker.mpr h0)
  let evO : O →+* ℚ := IsLocalization.lift (M := M) (S := O) hunit
  have hDM : D ∈ M := fun hm => hD (RingHom.mem_ker.mp hm)
  -- `β` in `O`, read as `q`
  let y : O := IsLocalization.mk' O N ⟨D, hDM⟩
  have hy : y * algebraMap R O D = algebraMap R O N := IsLocalization.mk'_spec O N ⟨D, hDM⟩
  have hyK : (y : K) = FQ.toFrac β := by
    have h1 := congrArg (fun z : O => (z : K)) hy
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at h1
    have hD0 : algebraMap R K D ≠ 0 := fun h0 => hD (by
      have := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
      rw [this, map_zero])
    rw [hβ, eq_div_iff hD0, h1]
  have hyq : evO y = q := by
    have h1 := congrArg evO hy
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
    rw [hq, eq_div_iff hD]
    exact h1
  -- the root is integral over `O`, hence in `O`
  have hbK : FQ.toFrac b ^ p = (y : K) := by
    rw [hyK, ← hb]
    exact (map_pow (toFracRH m) b p).symm
  have hint : IsIntegral O (FQ.toFrac b) := by
    refine ⟨Polynomial.X ^ p - Polynomial.C y, Polynomial.monic_X_pow_sub_C y hp.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hbK]
    exact sub_self _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hzy : z ^ p = y := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow]
    change algebraMap O K z ^ p = _
    rw [hz, hbK]
  have : isPowQ q p = true := isPowQ_complete q (evO z) p hp (by rw [← map_pow, hzy, hyq])
  rw [this] at hpow
  cases hpow

end Irr

end Risch.S2b

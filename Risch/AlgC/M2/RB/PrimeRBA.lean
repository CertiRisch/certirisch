import Risch.AlgC.M2.RB.PrimeRB
import Risch.AlgC.M2.Run

/-!
# ADR 0058 part B: M2-S22a `exists_primeOKRBA` (B5's; the signed text, verbatim)

B4's run (`resBranch2`) searches the R-B prime without a base point with `Nat.find`, whose
existence is M2-S22a, proved here at B5 (B4 merges together with B5; the lead, 2026-12-01): K0-P2 for two
polynomials (`exists_prime_gt_root2_mod_one`) gives one prime `p ≡ 1 (mod n)` past the bounds with a root
of `P` cleared of denominators (`degOne_of_root`, K0-P4's core) and an `n`-th root of `f(x₀)` mod `p`; the
rest is part A's M1-S23ᵃ (`exists_goodRed5_a`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.G5 CompPoly Risch.AlgC.M1

/-- **M2-S22a (new; D1).** Without a base point: Schur for a primitive element of the compositum of
`NF P`, `ℚ(ζₙ)` and `ℚ(α)`, `αⁿ = T(x₀)` (proof only), with part A's M1-S23ᵃ's cofiniteness. -/
theorem exists_primeOKRBA (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKRBA P C.n f gw x₀ p = true := by
  classical
  have hsc : inScope5 C = true := by
    have h' := h
    simp only [superM1, Bool.and_eq_true] at h'
    exact h'.1
  have hcop : Nat.gcd C.n f.natDegree = 1 := by
    have h' := hsc
    simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1
  have hn2 := two_le_n_of_superF hf
  obtain ⟨ha0, hW⟩ := nonWeierA_facts hx
  have hlen : (holoIdx C.n f.natDegree).length = supGenus C.n f.natDegree :=
    length_holoIdx C.n _ (by omega) hcop
  have hdet : (tayMat C.n f x₀ 1 (supGenus C.n f.natDegree)).det ≠ 0 := by
    have hW' := hW
    unfold nonWeier5 at hW'
    rw [bne_iff_ne, ne_eq] at hW'
    rwa [tayMat, ← detQ_eq_det _ _ (by simp [taylorM]; exact hlen)
      (fun r hr => by
        simp only [taylorM, List.mem_map] at hr
        obtain ⟨ij, -, rfl⟩ := hr
        exact length_taylorRow _ _ _ _ _ _)]
  obtain ⟨N₀, hN₀⟩ := cofinite_goodA C f hf hsc x₀ gw hgw hW
  -- one prime for `NF P`'s degree-1 test and the `n`-th root of `a = f(x₀)` (K0-P2 for two polynomials)
  obtain ⟨M, N, hM, hdeg⟩ := Risch.GC.K.degOne_of_root P 1
  set a : ℚ := f.eval (x₀ : ℚ) with hadef
  set Q : Polynomial ℤ := Polynomial.C (a.den : ℤ) * Polynomial.X ^ C.n - Polynomial.C a.num with hQdef
  have hden : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hQ : Q.natDegree = C.n := by
    rw [hQdef, Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X_pow C.n _ hden]
  obtain ⟨p, hpB, hpr, hpn, hr, y, hy⟩ :=
    Risch.NumField.Schur.exists_prime_gt_root2_mod_one M Q hM (by omega) C.n (by omega)
      (B + N₀ + N + C.n + a.num.natAbs + a.den)
  have hnum0 : a.num ≠ 0 := Rat.num_ne_zero.2 ha0
  have hpnum : ¬ (p : ℤ) ∣ a.num := fun h => by
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hnum0) (by simpa using Int.natAbs_dvd_natAbs.2 h)
    omega
  have hpden : ¬ p ∣ a.den := Nat.not_dvd_of_pos_of_lt a.den_pos (by omega)
  have hy' : y ^ C.n * (a.den : ZMod p) = (a.num : ZMod p) := by
    have h0 := hy
    simp only [Polynomial.IsRoot, hQdef, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      eq_intCast, Int.cast_natCast, Polynomial.map_natCast, Polynomial.map_intCast,
      Polynomial.eval_natCast, Polynomial.eval_intCast] at h0
    rw [mul_comm]; exact sub_eq_zero.1 h0
  have hmod : p % C.n = 1 := by rwa [Nat.mod_eq_of_lt (show 1 < C.n by omega)] at hpn
  obtain ⟨hp5, -, hL⟩ := hN₀ p (by omega) hpr hmod
  have : NeZero p := ⟨hpr.ne_zero⟩
  refine ⟨p, by omega, ?_⟩
  unfold primeOKRBA primeOKA
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨hp5, ?_⟩, (powResMod_iff p C.n _).2 ⟨y, hy'⟩⟩, fun d' hd' => ?_⟩,
    hdeg p (by omega) hpr (by simp [Nat.mod_one]) hr⟩
  · unfold pUnit pInt
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h0 => hpden (Nat.dvd_of_mod_eq_zero h0), fun h0 => hpnum (Int.dvd_of_emod_eq_zero h0)⟩
  · rw [taylorInv_eq_invL _ _ _ _ hdet, take_invL _ _ _ _ _ _ (by omega)]
    exact hL (d' + 1) (by omega) (by omega)

end Risch.AlgC.M2

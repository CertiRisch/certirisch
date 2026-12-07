import Risch.AlgC.M3.PrimeRB3
import Risch.AlgC.M2.RB.PrimeRBA
import Risch.AlgC.M2.RB.PrimeRBS
import Risch.AlgC.M3.CheckNF3

/-!
# ADR 0060 stage S1b: the R-B primes without a base point, and the checked searches, on K1

The K1 texts (ADR 0060 Appendix A part 2, verbatim, each in its generated section) of M2-S22a
`exists_primeOKRBA`, M2-S22c `exists_primeOKRBS`, M2-S22d `exists_primeOKRBAS` and M2-S22e
`primeOfRBS_spec`, replaced by the K1 bodies (review H-1). Their proofs are milestone 2's with the K1
bodies and the `g`-parameterized cofiniteness lemma (`cofinite_goodA_g`). Since §11r (2026-12-05) the bodies'
direct check is `checkNF3` (with the places at infinity): the existence texts go through `boundNF3` and
`checkNF3_of_boundNF3`, and `primeOfRBS_spec3`'s check conjunct reads `checkNF3`.

**Cyclic-specific** (ADR 0060 §11): the torsion test's primes on `yⁿ = T`.
-/

set_option linter.unusedVariables false

section
namespace Risch.AlgC.M2
open Risch Risch.GC Risch.G5 CompPoly Risch.AlgC.M1
open Risch.AlgC.M3
/-- **M3-K1-exists_primeOKRBA (`exists_primeOKRBA`; source: M2-S22a [new; D1]).** Generated K1 text (ADR 0060 part 2). -/
theorem exists_primeOKRBA3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : Risch.AlgC.M3.nonWeierA3 C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ Risch.AlgC.M3.primeOKRBA3 P C.n f gw x₀ p = true := by
  classical
  obtain ⟨hn2, hg1, hd⟩ := kumSqf_shape h hf
  obtain ⟨ha0, hW⟩ := nonWeierA3_facts hx
  have hlen := holoIdx_length C.n f.natDegree hn2 (by omega)
  have hdet := tayMat_det_of_nonWeier53 C f hf h x₀ 1 hW
  obtain ⟨N₀, hN₀⟩ := cofinite_goodA_g C f hf _ hlen hg1 (by omega) x₀ gw hgw hdet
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
  unfold primeOKRBA3 primeOKA3
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨hp5, ?_⟩, (powResMod_iff p C.n _).2 ⟨y, hy'⟩⟩, fun d' hd' => ?_⟩,
    hdeg p (by omega) hpr (by simp [Nat.mod_one]) hr⟩
  · unfold pUnit pInt
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h0 => hpden (Nat.dvd_of_mod_eq_zero h0), fun h0 => hpnum (Int.dvd_of_emod_eq_zero h0)⟩
  · rw [taylorInv3_eq_invL _ _ _ _ hdet, take_invL _ _ _ _ _ _ (by omega)]
    exact hL (d' + 1) (by omega) (by omega)

end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open CompPoly Risch.GC Risch.G5 Risch.GC.K Risch.NumField Risch.AlgC.M1
open Risch.AlgC.M3
/-- **M3-K1-exists_primeOKRBS (`exists_primeOKRBS`; source: M2-S22c [new, §11j]. R-B primes with the check exist past every bound).** Generated K1 text (ADR 0060 part 2). -/
theorem exists_primeOKRBS3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P))
    (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : Risch.AlgC.M3.basePt3 C = some (x₀, y₀)) (hlen : Risch.AlgC.M3.lenInf3 C.n s fK = true) (B : ℕ) :
    ∃ p, B < p ∧ Risch.AlgC.M3.primeOKRBS3 P s fK C.n f gw x₀ y₀ p = true := by
  obtain ⟨p, hBp, hp⟩ := exists_primeOKRB3 P C h f hf gw hgw x₀ y₀ hA (max B (boundNF3 P C.n s fK))
  have hdeg : isDegOnePrime P 1 p = true := by
    unfold primeOKRB3 at hp; simp only [Bool.and_eq_true] at hp; exact hp.2
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hBp, ?_⟩
  unfold primeOKRBS3
  rw [hp, Bool.true_and]
  exact checkNF3_of_boundNF3 P C.n s fK p hdeg (lt_of_le_of_lt (le_max_right _ _) hBp) hlen

end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open CompPoly Risch.GC Risch.G5 Risch.GC.K Risch.NumField Risch.AlgC.M1
open Risch.AlgC.M3
/-- **M3-K1-exists_primeOKRBAS (`exists_primeOKRBAS`; source: M2-S22d [new, §11j; D1, B5]).** Generated K1 text (ADR 0060 part 2). -/
theorem exists_primeOKRBAS3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P))
    (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : Risch.AlgC.M3.nonWeierA3 C.n f x₀ = true) (hlen : Risch.AlgC.M3.lenInf3 C.n s fK = true) (B : ℕ) :
    ∃ p, B < p ∧ Risch.AlgC.M3.primeOKRBAS3 P s fK C.n f gw x₀ p = true := by
  obtain ⟨p, hBp, hp⟩ := exists_primeOKRBA3 P C h f hf gw hgw x₀ hx (max B (boundNF3 P C.n s fK))
  have hdeg : isDegOnePrime P 1 p = true := by
    unfold primeOKRBA3 at hp; simp only [Bool.and_eq_true] at hp; exact hp.2
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hBp, ?_⟩
  unfold primeOKRBAS3
  rw [hp, Bool.true_and]
  exact checkNF3_of_boundNF3 P C.n s fK p hdeg (lt_of_le_of_lt (le_max_right _ _) hBp) hlen

end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open CompPoly Risch.GC Risch.G5 Risch.GC.K Risch.NumField Risch.AlgC.M1
open Risch.AlgC.M3
/-- **M3-K1-primeOfRBS_spec (`primeOfRBS_spec`; source: M2-S22e [new, §11j; M2-S22b for the checked search]).** Generated K1 text (ADR 0060 part 2). -/
theorem primeOfRBS_spec3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P))
    (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : Risch.AlgC.M3.basePt3 C = some (x₀, y₀)) (B fuel p : ℕ)
    (hp : primeOfRB (Risch.AlgC.M3.primeOKRBS3 P s fK C.n f gw x₀ y₀) B fuel = some p) :
    B < p ∧ p.Prime ∧ Risch.AlgC.M3.primeOKB3 C.n f gw x₀ y₀ p = true ∧ Risch.GC.K.isDegOnePrime P 1 p = true ∧
    Risch.AlgC.M3.checkNF3 (nfAt P p) C.n s fK = true ∧
    ∀ [hpr : Fact p.Prime],
      letI : Fact (Risch.GC.K.nfAt P p).p.Prime := hpr
      ∃ σ : NF P →+* ℚ_[(Risch.GC.K.nfAt P p).p], (Risch.GC.K.nfAt P p).Realizes σ ∧
        Risch.GC.K.goodRed5K (Risch.GC.K.nfAt P p) C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f)
          ⟨(CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.s), (CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.t)⟩ = true ∧
        Risch.GC.K.pIntK (Risch.GC.K.nfAt P p) (x₀ : NF P) = true ∧
        Risch.GC.K.pUnitK (Risch.GC.K.nfAt P p) (y₀ : NF P) = true ∧
        ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
          ∃ L, Risch.GC.K.leftInvPK (Risch.GC.K.nfAt P p) L
            (Risch.GC.K.taylorMK C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f) (x₀ : NF P) (y₀ : NF P) d) d = true := by
  have hmem := List.mem_of_find?_eq_some hp
  have hok := List.find?_some hp
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hmem
  have hBp : B < p := by omega
  unfold primeOKRBS3 at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hbase, hck⟩ := hok
  obtain ⟨-, hpr, hB, hdeg, hrest⟩ := primeOfRB_spec3 P C h f hf gw hgw x₀ y₀ hA (p - 1) 1 p
    (primeOfRB_single _ p (by omega) hbase)
  exact ⟨hBp, hpr, hB, hdeg, hck, hrest⟩

end Risch.AlgC.M2
end

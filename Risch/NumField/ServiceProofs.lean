import Risch.NumField.Service
import Risch.NumField.Schur

/-!
# ADR 0058 part A, S1: `NF P`'s service primes exist (ADR 0057 Appendix D.1, K0-P4)

* `evalMod`, `derivMod` evaluate a coefficient list and its formal derivative (`lpoly`);
* `liftZp`: a `p`-integral rational polynomial in `ℤ_p[X]`, and its reduction (`coeff_red`: the
  coefficients' `ratRes`);
* **K0-P4** `exists_degOnePrimeNF`: `P` is separable (`s·P + t·P′ = 1`); K0-P2 for `P` cleared of
  denominators and `Φ_{max n 1}`, past the denominators of `P`, `s`, `t`: the root mod `p` is simple
  (the Bézout identity reduced), and it is `simpleRootMod`'s witness.
-/

namespace Risch.GC.K

open Polynomial

variable {R : Type*} [CommRing R]

/-- A list as a polynomial (little-endian). -/
noncomputable def lpoly : List R → R[X]
  | [] => 0
  | c :: cs => C c + X * lpoly cs

theorem eval_lpoly (cs : List R) (r : R) : (lpoly cs).eval r = cs.foldr (fun c acc => c + r * acc) 0 := by
  induction cs with
  | nil => simp [lpoly]
  | cons c cs ih => simp [lpoly, ih]

theorem coeff_lpoly (cs : List R) (i : ℕ) : (lpoly cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp [lpoly]
  | cons c cs ih =>
    rcases i with _ | i
    · simp [lpoly]
    · simp [lpoly, coeff_X_mul, ih]

theorem evalMod_eq (p : ℕ) (cs : List (ZMod p)) (r : ZMod p) : evalMod p cs r = (lpoly cs).eval r := by
  rw [eval_lpoly]; rfl

theorem lpoly_derivMod (p : ℕ) (cs : List (ZMod p)) : lpoly (derivMod p cs) = derivative (lpoly cs) := by
  ext i
  rw [coeff_lpoly, coeff_derivative, coeff_lpoly]
  simp only [derivMod]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_drop,
    List.getD_eq_getElem?_getD]
  rw [show i + 1 = 1 + i by omega]
  rcases h : cs[1 + i]? with _ | c
  · simp
  · simp; ring

section Red

variable {p : ℕ} [hp : Fact p.Prime]

theorem coeffs_sub_Zp (Q : ℚ[X]) (h : ∀ i, ¬ p ∣ (Q.coeff i).den) :
    (↑(Q.map (algebraMap ℚ ℚ_[p])).coeffs : Set ℚ_[p]) ⊆ ↑(PadicInt.subring p) := by
  intro c hc
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
  rw [coeff_map]
  exact Padic.norm_rat_le_one (h n)

/-- A rational polynomial with `p`-integral coefficients, lifted to `ℤ_[p]`. -/
noncomputable def liftZp (Q : ℚ[X]) (h : ∀ i, ¬ p ∣ (Q.coeff i).den) : ℤ_[p][X] :=
  (Q.map (algebraMap ℚ ℚ_[p])).toSubring (PadicInt.subring p) (coeffs_sub_Zp Q h)

theorem map_liftZp (Q : ℚ[X]) (h : ∀ i, ¬ p ∣ (Q.coeff i).den) :
    (liftZp Q h).map PadicInt.Coe.ringHom = Q.map (algebraMap ℚ ℚ_[p]) :=
  map_toSubring _ _ _

theorem map_coe_injective : Function.Injective (Polynomial.map (PadicInt.Coe.ringHom (p := p))) :=
  Polynomial.map_injective _ Subtype.val_injective

theorem coeff_red (Q : ℚ[X]) (h : ∀ i, ¬ p ∣ (Q.coeff i).den) (i : ℕ) :
    ((liftZp Q h).map PadicInt.toZMod).coeff i = ratRes p (Q.coeff i) := by
  rw [coeff_map]
  have e : (((liftZp Q h).coeff i : ℤ_[p]) : ℚ_[p]) = ((Q.coeff i : ℚ) : ℚ_[p]) := by
    exact (coeff_toSubring (Q.map (algebraMap ℚ ℚ_[p])) (PadicInt.subring p) (coeffs_sub_Zp Q h)).trans
      (by rw [coeff_map]; rfl)
  rw [← toZMod_rat (Q.coeff i) (Padic.norm_rat_le_one (h i))]
  congr 1; exact Subtype.ext e

end Red

section NFRed

open Risch.NumField CompPoly.Extension

variable (P : ExtensionParams ℚ)

theorem coeff_poly (i : ℕ) : P.poly.coeff i = if i = P.d then 1 else P.lowerCoeffNat i := by
  rw [ExtensionParams.poly, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h1
  · subst h1
    rw [Finset.sum_eq_zero (fun j _ => by rw [if_neg (by have := j.isLt; omega)])]
    simp
  · rw [zero_add]
    by_cases hi : i < P.d
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => if_neg (fun h => hj (Fin.ext h.symm)))
        (by simp), if_pos rfl, ← ExtensionParams.lowerCoeffNat_coe]
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (by have := j.isLt; omega)),
        ExtensionParams.lowerCoeffNat_of_ge P (by omega)]

theorem getD_nfCoeffsMod (p : ℕ) (i : ℕ) :
    (nfCoeffsMod P p).getD i 0 = ratRes p (P.poly.coeff i) := by
  rw [coeff_poly, nfCoeffsMod, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i P.d with hi | rfl | hi
  · rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi.ne, ExtensionParams.lowerCoeffNat, hi]; rfl
  · rw [List.getElem?_append_right (by simp)]
    simp [ratRes]
  · rw [List.getElem?_append_right (by simp; omega)]
    have : [(1 : ZMod p)][i - (List.map (fun i => ratRes p (P.lower.get i)) (List.finRange P.d)).length]? = none := by
      simp; omega
    rw [this, if_neg hi.ne', ExtensionParams.lowerCoeffNat_of_ge P hi.le]
    simp [ratRes]

end NFRed

section P4

open Risch.NumField CompPoly.Extension Risch.NumField.Schur

variable (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-- K0-P4's core (ADR 0058 part B, B5: shared with M2-S22a): `P` cleared of denominators is an
integer polynomial `M` such that, past `N` (the denominators of `P.lower` and of a Bézout pair of `P`,
`P′`), a root of `M` mod `p` is a simple root of `P` mod `p`. -/
theorem degOne_of_root (n : ℕ) : ∃ (M : ℤ[X]) (N : ℕ), 0 < M.natDegree ∧
    ∀ p, N < p → p.Prime → p % max n 1 = 1 % max n 1 →
      (∃ r : ZMod p, (M.map (Int.castRingHom (ZMod p))).IsRoot r) → isDegOnePrime P n p = true := by
  classical
  -- `P` is separable: a Bézout identity with `P′`
  obtain ⟨s, t, hst⟩ := (Fact.out : Irreducible P.poly).separable
  -- `P` cleared of denominators
  obtain ⟨b, hb, hM⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P.poly
  set M := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P.poly
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbq : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb0
  have hM' : M.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * P.poly := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, hM, ← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  have hMdeg : 0 < M.natDegree := by
    have h1 := congrArg natDegree hM'
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_C_mul hbq,
      ExtensionParams.natDegree_poly] at h1
    rw [h1]; have := P.two_le; omega
  -- the prime
  refine ⟨M, (b : ℤ).natAbs + denSum P.poly + denSum s + denSum t, hMdeg, ?_⟩
  rintro p hpB hpr hpn ⟨r, hr⟩
  have : Fact p.Prime := ⟨hpr⟩
  have hdP := not_dvd_den (p := p) P.poly (by omega)
  have hds := not_dvd_den (p := p) s (by omega)
  have hdt := not_dvd_den (p := p) t (by omega)
  have hpb : ((b : ℤ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hb0) (by simpa using Int.natAbs_dvd_natAbs.2 h)
    omega
  -- the lifts to `ℤ_p`, and their reductions
  set Lp := liftZp P.poly hdP
  set Ls := liftZp s hds
  set Lt := liftZp t hdt
  have hbez : Ls * Lp + Lt * derivative Lp = 1 := by
    apply map_coe_injective
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      map_liftZp, map_liftZp, map_liftZp, Polynomial.map_one, Polynomial.derivative_map,
      ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hst, Polynomial.map_one]
  have hMz : M.map (Int.castRingHom ℤ_[p]) = C ((b : ℤ) : ℤ_[p]) * Lp := by
    apply map_coe_injective
    rw [Polynomial.map_map, Polynomial.map_mul, map_C, map_liftZp,
      show (PadicInt.Coe.ringHom).comp (Int.castRingHom ℤ_[p]) =
        (algebraMap ℚ ℚ_[p]).comp (Int.castRingHom ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map, hM', Polynomial.map_mul, map_C]
    simp
  set Pb := Lp.map PadicInt.toZMod
  have hroot : Pb.eval r = 0 := by
    have h1 : M.map (Int.castRingHom (ZMod p)) = C ((b : ℤ) : ZMod p) * Pb := by
      rw [show Int.castRingHom (ZMod p) = PadicInt.toZMod.comp (Int.castRingHom ℤ_[p]) from
        RingHom.ext_int _ _, ← Polynomial.map_map, hMz, Polynomial.map_mul, map_C, map_intCast]
    have h2 := hr
    rw [IsRoot, h1, eval_mul, eval_C] at h2
    exact (mul_eq_zero.1 h2).resolve_left hpb
  have hsimple : (derivative Pb).eval r ≠ 0 := by
    have h1 := congrArg (fun q => (q.map PadicInt.toZMod).eval r) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map, Polynomial.map_one,
      eval_add, eval_mul, eval_one] at h1
    rw [← Polynomial.derivative_map] at h1
    intro h0
    rw [hroot, h0] at h1
    simp at h1
  have hcs : lpoly (nfCoeffsMod P p) = Pb := by
    ext i
    rw [coeff_lpoly, getD_nfCoeffsMod, coeff_red]
  simp only [isDegOnePrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hpr, hpn⟩, fun i _ => ?_⟩, ?_⟩
  · have := hdP i
    rw [coeff_poly, if_neg (by have := i.isLt; omega), ExtensionParams.lowerCoeffNat_coe] at this
    rwa [← Nat.dvd_iff_mod_eq_zero]
  · rw [simpleRootMod, List.find?_isSome]
    refine ⟨r.val, List.mem_range.2 (ZMod.val_lt r), ?_⟩
    simp only [evalMod_eq, lpoly_derivMod, hcs, ZMod.natCast_zmod_val, hroot, Bool.and_eq_true,
      beq_self_eq_true, bne_iff_ne, ne_eq, true_and]
    exact hsimple

/-- **K0-P4 (new).** Service primes exist past every bound (K0-P2 for `P` and `Φ_n`, past the
denominators of `P.lower` and the discriminant of `P`, where every root mod `p` is simple). -/
theorem exists_degOnePrimeNF (B n : ℕ) : ∃ p, B < p ∧ isDegOnePrime P n p = true := by
  obtain ⟨M, N, hM, hdeg⟩ := degOne_of_root P n
  obtain ⟨p, hpB, hpr, hpn, hr⟩ := exists_prime_gt_root_mod_one M hM (max n 1) (by omega) (B + N)
  exact ⟨p, by omega, hdeg p (by omega) hpr hpn hr⟩

end P4

end Risch.GC.K

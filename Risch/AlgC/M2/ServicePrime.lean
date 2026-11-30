import Risch.NumField.Realizes
import Risch.G5.Defs

/-!
# ADR 0058 part A, S3: the Hensel factor's prime is a service prime (for M1-S12ᵃ)

`isDegOnePrime_hensel`: at a route (a) prime `p`, the Hensel factor `F` of `Yⁿ − a` (degree `≥ 2`)
makes `p` a service prime of `ℚ[Y]/(F)`: `F`'s coefficients are `p`-integral (Gauss's lemma over `ℤ_p`,
`sp_den_of_dvd`), and the root `ȳ` of `F` mod `p` is simple (`Xⁿ − ā` is separable mod `p`, `p ∤ n·a`).
-/

/-!
# ADR 0058 part A, S3 (a3/a4): the Hensel factor's prime is a service prime

`isDegOnePrime_hensel`: a monic factor `F` (degree `≥ 2`) of `Yⁿ − a` over `ℚ`, at a prime
`p ≡ 1 (mod n)` with `a` a `p`-unit and a root `β ∈ ℤ_p` of `F`, makes `p` a service prime of
`NF (nfParams F hd)`: `F`'s coefficients are `p`-integral (Gauss's lemma over `ℤ_p`), and
`β mod p` is a simple root of `F mod p` (`Xⁿ − ā` is separable mod `p`, `p ∤ n`, `ā ≠ 0`).
-/

namespace Risch.AlgC.M2

open Polynomial Risch.GC.K Risch.NumField CompPoly.Extension

/-- Gauss's lemma over `ℤ_p`: a monic rational factor of a monic `ℤ_p`-polynomial has
`p`-integral coefficients. -/
theorem sp_den_of_dvd {p : ℕ} [Fact p.Prime] (Q : ℚ[X]) (hQ : Q.Monic) (f : ℤ_[p][X])
    (hf : f.Monic) (hdvd : Q.map (algebraMap ℚ ℚ_[p]) ∣ f.map (algebraMap ℤ_[p] ℚ_[p])) (i : ℕ) :
    ¬ p ∣ (Q.coeff i).den := by
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[p] hf hdvd
  rw [(hQ.map _).leadingCoeff, C_1, mul_one] at hg'
  rw [← norm_rat_le_one_iff]
  have h1 := congrArg (fun q => q.coeff i) hg'
  simp only [coeff_map] at h1
  have h2 : ‖(algebraMap ℤ_[p] ℚ_[p]) (g'.coeff i)‖ ≤ 1 := PadicInt.norm_le_one (g'.coeff i)
  rw [h1] at h2
  exact h2

/-- `p ≡ 1 (mod n)` with `n ≥ 2` and `p` prime: `p ∤ n`. -/
theorem sp_not_dvd {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hpn : p % n = 1) : ¬ p ∣ n := by
  intro h
  have hle := Nat.le_of_dvd (by omega) h
  rcases hle.lt_or_eq with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hpn; exact hp.one_lt.ne' hpn
  · rw [heq, Nat.mod_self] at hpn; exact absurd hpn (by decide)

theorem isDegOnePrime_hensel (p : ℕ) [hpf : Fact p.Prime] (n : ℕ) (hn : 2 ≤ n) (hpn : p % n = 1)
    (a : ℚ) (ha : Risch.G5.pUnit p a = true) (F : Risch.GC.PQ) (hF1 : F.leadingCoeff = 1)
    (hd : 2 ≤ F.natDegree)
    (hdvd : CompPoly.CPolynomial.toPoly F ∣ Polynomial.X ^ n - Polynomial.C a)
    (β : ℤ_[p]) (hβ : Polynomial.aeval (β : ℚ_[p]) (CompPoly.CPolynomial.toPoly F) = 0) :
    Risch.GC.K.isDegOnePrime (Risch.NumField.nfParams F hd) n p = true := by
  set P := nfParams F hd
  have hQ : P.poly = CompPoly.CPolynomial.toPoly F := nfParams_poly F hd hF1
  have hQm : P.poly.Monic := P.monic_poly
  -- `a` is a `p`-unit
  simp only [Risch.G5.pUnit, Risch.G5.pInt, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
  obtain ⟨haden, hanum⟩ := ha
  have haden' : ¬ p ∣ a.den := fun h => haden (Nat.mod_eq_zero_of_dvd h)
  have hanum' : ¬ (p : ℤ) ∣ a.num := fun h => hanum (Int.emod_eq_zero_of_dvd h)
  have hanorm : ‖(a : ℚ_[p])‖ ≤ 1 := Padic.norm_rat_le_one haden'
  set ap : ℤ_[p] := ⟨(a : ℚ_[p]), hanorm⟩
  set f : ℤ_[p][X] := X ^ n - C ap
  have hfm : f.Monic := monic_X_pow_sub_C _ (by omega)
  have hfmap : f.map PadicInt.Coe.ringHom = (X ^ n - C a).map (algebraMap ℚ ℚ_[p]) := by
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
  have hdvd' : P.poly.map (algebraMap ℚ ℚ_[p]) ∣ f.map PadicInt.Coe.ringHom := by
    rw [hfmap, hQ]; exact Polynomial.map_dvd _ hdvd
  -- `F`'s coefficients are `p`-integral
  have hdP : ∀ i, ¬ p ∣ (P.poly.coeff i).den := sp_den_of_dvd P.poly hQm f hfm hdvd'
  set Lp := liftZp P.poly hdP
  have hLmap : Lp.map PadicInt.Coe.ringHom = P.poly.map (algebraMap ℚ ℚ_[p]) := map_liftZp _ _
  have hLm : Lp.Monic := monic_of_injective Subtype.val_injective (by
    show (Lp.map PadicInt.Coe.ringHom).Monic
    rw [hLmap]; exact hQm.map _)
  have hLdvd : Lp ∣ f := by
    rw [← modByMonic_eq_zero_iff_dvd hLm]
    apply map_coe_injective
    rw [map_modByMonic _ hLm, hLmap, Polynomial.map_zero,
      modByMonic_eq_zero_iff_dvd (hQm.map _)]
    exact hdvd'
  obtain ⟨G, hG⟩ := hLdvd
  have hLβ : Lp.eval β = 0 := by
    have h1 : PadicInt.Coe.ringHom (Lp.eval β) = 0 := by
      rw [← eval₂_at_apply, ← eval_map, hLmap, hQ, eval_map, ← aeval_def]; exact hβ
    exact (map_eq_zero_iff _ Subtype.val_injective).1 h1
  set yb := PadicInt.toZMod β
  set Pb := Lp.map PadicInt.toZMod
  have hroot : Pb.eval yb = 0 := by rw [eval_map, eval₂_at_apply, hLβ, map_zero]
  -- `yb ≠ 0`: `yb ^ n = ā ≠ 0`
  have hyn : yb ^ n = PadicInt.toZMod ap := by
    have h1 := congrArg (fun q => q.eval β) hG
    simp only [f, eval_sub, eval_pow, eval_X, eval_C, eval_mul, hLβ, zero_mul, sub_eq_zero] at h1
    rw [← map_pow, h1]
  have hap : PadicInt.toZMod ap ≠ 0 := by
    rw [toZMod_rat, ratRes]
    refine mul_ne_zero (fun h => hanum' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)) ?_
    refine inv_ne_zero fun h => haden' ?_
    exact (ZMod.natCast_eq_zero_iff _ _).1 h
  have hy0 : yb ≠ 0 := fun h => hap (by rw [← hyn, h, zero_pow (by omega)])
  have hn0 : (n : ZMod p) ≠ 0 := fun h =>
    sp_not_dvd hpf.out hn hpn ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have hsimple : (derivative Pb).eval yb ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => (derivative (q.map PadicInt.toZMod)).eval yb) hG
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Polynomial.map_mul,
      derivative_sub, derivative_X_pow, derivative_C, derivative_mul, eval_mul, eval_add, eval_C, eval_pow, eval_X, sub_zero] at h1
    change _ = (derivative Pb).eval yb * _ + Pb.eval yb * _ at h1
    rw [h0, hroot, zero_mul, zero_mul, add_zero] at h1
    exact mul_ne_zero hn0 (pow_ne_zero _ hy0) h1
  have hcs : lpoly (nfCoeffsMod P p) = Pb := (red_poly_eq P hdP).symm
  simp only [isDegOnePrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hpf.out, ?_⟩, fun i _ => ?_⟩, ?_⟩
  · rw [max_eq_left (by omega : 1 ≤ n), hpn, Nat.mod_eq_of_lt (by omega : 1 < n)]
  · have := hdP i
    rw [coeff_poly, ite_eq_right_of_eq_false _ _ (eq_false (by have := i.isLt; omega)),
      ExtensionParams.lowerCoeffNat_coe] at this
    rwa [← Nat.dvd_iff_mod_eq_zero]
  · rw [simpleRootMod, List.find?_isSome]
    refine ⟨yb.val, List.mem_range.2 (ZMod.val_lt yb), ?_⟩
    simp only [evalMod_eq, lpoly_derivMod, hcs, ZMod.natCast_zmod_val, hroot, Bool.and_eq_true,
      beq_self_eq_true, bne_iff_ne, ne_eq, true_and]
    exact hsimple

end Risch.AlgC.M2

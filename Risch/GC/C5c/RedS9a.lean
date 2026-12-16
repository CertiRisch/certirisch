import Risch.GC.C5c.RedHomK

/-!
# ADR 0065 C5c-4, S9a (`lc_unit_of_affine`, review M-1 (a)): lying-over at infinity

Let `P` be a finite place with `x ∉ P`, `f` the primitive generator of `P ∩ ℚ[x]`, and `Q` the place `P` in the chart
at infinity. If `p ∣ lc f`, then `Λ∞ ∩ Q ∩ ℤ_(p)[t] ⊆ (p, t)` (`under_le_qX`: Gauss on `f`, since `f^rev(0) = lc f`), so a
prime of `Λ∞` lies over `(p, t)`. Its residue field is algebraic over `𝔽_p`, and the resulting map `Λ∞ → K̄`
extends to `Ō∞` (`rhoOrd`). Its kernel is a place of `C̄` at infinity containing `redIdealInf P`, so `redPlace P` has a
part at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)]

local notation "xI" => algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X

/-- **Gauss at infinity.** If `p ∣ lc f`, every `r ∈ ℤ_(p)[t]` vanishing at `P` (read in the chart at infinity) lies
in `(p, t)`. -/
lemma under_le_qX (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) (f : ℤ[X])
    (hf : Ideal.span {f.map (algebraMap ℤ ℚ)} = v.asIdeal.under ℚ[X]) (hprim : f.IsPrimitive)
    (hlc : (f.leadingCoeff : ZMod q) = 0) (r : (Zq q)[X])
    (hr : (infOfFin C v hx).valuation (FF C.atInf) (algebraMap ℚ[X] (FF C.atInf) (zqPoly q r)) < 1) :
    r ∈ Ideal.span {Polynomial.C ((q : ℕ) : Zq q), X} := by
  classical
  rw [Ideal.mem_span_pair]
  by_cases h0 : r.coeff 0 = 0
  · obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.2 h0
    exact ⟨0, s, by rw [hs, zero_mul, zero_add, mul_comm]⟩
  set N := r.natDegree
  set g : ℚ[X] := reflect N (zqPoly q r)
  have hzN : (zqPoly q r).natDegree = N := by
    rw [zqPoly, Polynomial.coe_mapRingHom]; exact Polynomial.natDegree_map_eq_of_injective Subtype.val_injective r
  have hgN : g.natDegree ≤ N := Polynomial.natDegree_reflect_le.trans (by rw [hzN]; omega)
  -- `g(x)` vanishes at `v`
  have hkey : algebraMap ℚ[X] (FF C.atInf) (zqPoly q r) = xF C.atInf ^ N * K.phiInf C (algebraMap ℚ[X] (FF C) g) := by
    rw [← alg_reflect_eq g hgN, Polynomial.reflect_reflect]
  have htv : (infOfFin C v hx).valuation (FF C.atInf) (xF C.atInf) = 1 := by
    rw [xF_atInf_eq, IsScalarTower.algebraMap_apply ℚ[X] (K.OC C.atInf) (FF C.atInf),
      HeightOneSpectrum.valuation_of_algebraMap, (infOfFin C v hx).intValuation_eq_one_iff.2 (t_not_mem_infOfFin v hx)]
  rw [hkey, map_mul, map_pow, htv, one_pow, one_mul, val_infOfFin, RingEquiv.symm_apply_apply,
    IsScalarTower.algebraMap_apply ℚ[X] (K.OC C) (FF C), HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem] at hr
  have hgmem : g ∈ v.asIdeal.under ℚ[X] := hr
  rw [← hf, Ideal.mem_span_singleton] at hgmem
  -- clear denominators and apply Gauss over `ℤ`
  have hgI : IntP q g := IntP_reflect (IntP_zqPoly q r) N
  obtain ⟨M, hM, c, hc⟩ := exists_int_scale q (fun _ : Fin 1 => g) (fun _ => hgI)
  have hc0 : Polynomial.map (algebraMap ℤ ℚ) (c 0) = Polynomial.C (M : ℚ) * g := by
    rw [← hc 0, algebraMap_int_eq, Polynomial.coe_mapRingHom]
  have hdvd : f ∣ c 0 := hprim.dvd_of_fraction_map_dvd_fraction_map (by rw [hc0]; exact dvd_mul_of_dvd_right hgmem _)
  obtain ⟨h, hh⟩ := hdvd
  -- the coefficient of `x^N`
  have hgN' : g.coeff N = r.coeff 0 := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, zqPoly, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map]
    rfl
  have hg0 : g ≠ 0 := fun h' => h0 (by
    have := congrArg (fun p => p.coeff N) h'; simp only [hgN', Polynomial.coeff_zero] at this
    exact Subtype.ext this)
  have hcN : ((c 0).coeff N : ℚ) = M * r.coeff 0 := by
    have := congrArg (fun p => p.coeff N) hc0
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, hgN'] at this
    rw [← this]; rfl
  have hfdeg : f.natDegree + h.natDegree = N := by
    have hcd : (c 0).natDegree = N := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hc0,
        Polynomial.natDegree_C_mul (by exact_mod_cast (fun h => hM (by rw [h, Nat.cast_zero])))]
      refine le_antisymm hgN (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hgN']; exact fun h' => h0 (Subtype.ext h')
    rw [← hcd, hh, Polynomial.natDegree_mul hprim.ne_zero (fun h' => by
      rw [h', mul_zero] at hh; rw [hh, Polynomial.coeff_zero, Int.cast_zero] at hcN
      exact h0 (Subtype.ext (by
        have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (fun h => hM (by rw [h, Nat.cast_zero]))
        exact (mul_eq_zero.1 hcN.symm).resolve_left hMq)))]
  have hlcN : (c 0).coeff N = f.leadingCoeff * h.leadingCoeff := by
    rw [hh, ← hfdeg, Polynomial.coeff_mul_degree_add_degree]
  have hqd : (q : ℤ) ∣ (c 0).coeff N := by
    rw [hlcN]; exact dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hlc) _
  -- so `r(0) ≡ 0 (mod p)`
  have hr0 : (((r.coeff 0 : Zq q) : ℚ) : ZMod q) = 0 := by
    have h1 : (((c 0).coeff N : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqd
    have h2 : ((((c 0).coeff N : ℤ) : ℚ) : ZMod q) = (((c 0).coeff N : ℤ) : ZMod q) := Rat.cast_intCast _
    rw [hcN] at h2
    rw [← h2] at h1
    have hMden : (((M : ℚ)).den : ZMod q) ≠ 0 := by simp
    rw [Rat.cast_mul_of_ne_zero hMden (r.coeff 0).2, Rat.cast_natCast] at h1
    exact (mul_eq_zero.1 h1).resolve_left hM
  have hdiv : ((r.coeff 0 : Zq q) : ℚ) / q ∈ Zq q := div_mem_Zq (r.coeff 0).2 hr0
  obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.2 (show (r - Polynomial.C (r.coeff 0)).coeff 0 = 0 by simp)
  refine ⟨Polynomial.C ⟨_, hdiv⟩, s, ?_⟩
  have hq0 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hCq : Polynomial.C (⟨_, hdiv⟩ : Zq q) * Polynomial.C ((q : ℕ) : Zq q) = Polynomial.C (r.coeff 0) := by
    rw [← Polynomial.C_mul]; congr 1; apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_natCast]; field_simp
  rw [hCq, mul_comm s, ← hs]; ring

end Risch.GC.C5c

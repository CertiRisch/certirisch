import Risch.G5.DistCombine

/-!
# ADR 0038 P4, part 10: `ord_v ψ ≥ N·E(v)`

The sharpening of `psi_regular` that sheet 0 needs: at every finite place,
`ord_v ψ ≥ N·E(v)` (`psi_val_le`).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- **`ord_v ψ ≥ N·E(v)`** at every finite place. -/
theorem psi_val_le_of (c : KCert5)
    (hsupp : SuppFacts inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext))
    (hA : baseOK c.p (extS (repS inp.s c.rep) c.ext) c.A = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hE0 : ∀ l ∈ c.E.fin, ∀ x ∈ l, 0 ≤ x) (hEi : ∀ x ∈ c.E.inf, 0 ≤ x)
    (hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E)
    (N : ℕ) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) (v : HeightOneSpectrum (OC inp.C)) :
    Place.val inp.C (.inl v)
      ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat) * φ) ≤
      WithZero.exp (-((N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext) c.E (.inl v))) := by
  classical
  set s' := extS (repS inp.s c.rep) c.ext
  set d := degE s' c.E with hddef
  set w := baseW inp c with hwdef
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
  obtain ⟨⟨hA1, hA2⟩, ⟨⟨hμ1, he1⟩, -⟩, -⟩ := hA
  have hfA : s'.fins.getD c.A.1 default = s'.fins[c.A.1] := List.getD_eq_getElem _ _ hA1
  rw [hfA] at hA2 hμ1 he1
  have hpA : s'.fins[c.A.1].places.getD c.A.2 default = s'.fins[c.A.1].places[c.A.2] :=
    List.getD_eq_getElem _ _ hA2
  rw [hpA] at hμ1 he1
  have hw' : w = s'.fins[c.A.1].places[c.A.2] := by
    rw [hwdef, baseW]; exact (congrArg (fun fw : FibreW => fw.places.getD c.A.2 default) hfA).trans hpA
  have hB_basis := hsupp.fin
  have hB_span := hsupp.span
  have hfib := hsupp.fibs
  have hmax := hB_basis
  obtain ⟨vA, -, -, -, huniq, -, -⟩ := fibre_place inp.B inp.mc hmax s'.fins[c.A.1]
    (hfib _ (List.getElem_mem hA1)) ⟨c.A.2, hA2⟩
  have hvA : PlaceIs inp.C s'.fins[c.A.1].places[c.A.2] vA.asIdeal := (huniq vA).2 rfl
  -- the orders of `φ`
  have hφv : Place.val inp.C (.inl v) φ =
      WithZero.exp (-((N : ℤ) * (wdivFun inp.C s' c.E (.inl v) -
        d * Finsupp.single (.inl vA : Place inp.C) 1 (.inl v)))) := by
    have := hφ.2 (.inl v)
    rw [this, Finsupp.coe_zero, Pi.zero_apply, zero_sub, hY]
    simp only []
    rw [wdivFun_xMults_of inp.C hsupp hE c.A hA1 hA2 d vA hvA]
  have hEv : 0 ≤ wdivFun inp.C s' c.E (.inl v) := wdivFun_nonneg inp.C hE0 hEi _
  have hdn : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg (by omega)
  -- `x − x_A ∈ OC`
  set t : FF inp.C := xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt w).1)
  have ht1 : Place.val inp.C (.inl v) t ≤ 1 := by
    have : t = algebraMap (OC inp.C) (FF inp.C)
        (algebraMap ℚ[X] (OC inp.C) (X - Polynomial.C (ratPt w).1)) := by
      rw [← IsScalarTower.algebraMap_apply ℚ[X] (OC inp.C) (FF inp.C),
        IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF inp.C), map_sub, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, map_sub]
      rfl
    rw [this]
    exact HeightOneSpectrum.valuation_le_one v _
  change v.valuation (FF inp.C) (t ^ (N * d.toNat) * φ) ≤ _
  change v.valuation (FF inp.C) φ = _ at hφv
  change v.valuation (FF inp.C) t ≤ 1 at ht1
  rw [map_mul, map_pow, hφv]
  by_cases hv : v = vA
  · have hvb := val_base_of hsupp (List.getElem_mem hA1) (List.getElem_mem hA2) vA hvA hμ1 he1
    have ht' : t = xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C)
        (RatFunc.C (ratPt s'.fins[c.A.1].places[c.A.2]).1) := by rw [← hw']
    have htA : v.valuation (FF inp.C) t = WithZero.exp (-1) := by rw [hv, ht']; exact hvb
    rw [htA, Finsupp.single_apply, if_pos (by rw [hv]), ← WithZero.exp_nsmul, ← WithZero.exp_add,
      WithZero.exp_le_exp]
    rw [nsmul_eq_mul]
    push_cast
    rw [hdn]
    nlinarith
  · rw [Finsupp.single_apply, if_neg (fun h => hv (Sum.inl_injective h).symm), mul_zero, sub_zero]
    calc v.valuation (FF inp.C) t ^ (N * d.toNat) * WithZero.exp (-((N : ℤ) * wdivFun inp.C s' c.E (.inl v)))
        ≤ 1 * WithZero.exp (-((N : ℤ) * wdivFun inp.C s' c.E (.inl v))) :=
          mul_le_mul_left (pow_le_one' ht1 _) _
      _ = _ := one_mul _

theorem psi_val_le (c : KCert5)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) = true)
    (hA : baseOK c.p (extS (repS inp.s c.rep) c.ext) c.A = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hE0 : ∀ l ∈ c.E.fin, ∀ x ∈ l, 0 ≤ x) (hEi : ∀ x ∈ c.E.inf, 0 ≤ x)
    (hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E)
    (N : ℕ) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) (v : HeightOneSpectrum (OC inp.C)) :
    Place.val inp.C (.inl v)
      ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat) * φ) ≤
      WithZero.exp (-((N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext) c.E (.inl v))) := by
  classical
  exact psi_val_le_of (hsupp := checkSupp_facts _ hsupp) (c := c) (hA := hA) (hE := hE) (hE0 := hE0) (hEi := hEi) (hd := hd) (N := N) (Y := Y) (φ := φ) (hY := hY) (hφ := hφ) (v := v)

end Risch.G5

import Risch.Roots.FQ.OfMQ
import Risch.Roots.FQ.Roots
import Risch.Roots.FQ.Live

/-!
# ADR 0059 stage 59-F7: completeness (R-S13′, R-S13, R-S14, R-S17b)

The proof runs through the monic transform `M(Z) = lc^{n−1}·P(Z/lc)` (`monicT`): `lc·ρ` is an exact
root of `M` over `ℤ[c]` (R-S8), and `lc_u·ρ_N` (Newton, R-S9) a root modulo `(u)^N`, with the same
simple constant term at a lucky point; Hensel (R-S10) makes them agree modulo `(u)^N`, truncation
and the shift back (R-S11) recover `lc·ρ`, and `ofMQ` (R-S12) the pair `lc·ρ / lc`.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

/-! ### The monic transform -/

section Monic
variable {A : Type*} [CommRing A]

/-- `M(Z) = Σ_{i<n} Pᵢ·lc^{n−1−i}·Zⁱ + Zⁿ`, i.e. `lc^{n−1}·P(Z/lc)`. -/
noncomputable def monicT (P : Polynomial A) : Polynomial A :=
  ∑ i ∈ Finset.range P.natDegree,
    Polynomial.C (P.coeff i * P.leadingCoeff ^ (P.natDegree - 1 - i)) * Polynomial.X ^ i +
    Polynomial.X ^ P.natDegree

theorem eval_monicT (P : Polynomial A) (hn : 1 ≤ P.natDegree) (y : A) :
    (monicT P).eval (P.leadingCoeff * y) = P.leadingCoeff ^ (P.natDegree - 1) * P.eval y := by
  set n := P.natDegree
  set l := P.leadingCoeff
  rw [monicT, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range (p := P) y,
    Finset.sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have : l ^ (n - 1 - i) * l ^ i = l ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    calc P.coeff i * l ^ (n - 1 - i) * (l * y) ^ i = P.coeff i * (l ^ (n - 1 - i) * l ^ i) * y ^ i := by
          ring
      _ = _ := by rw [this]; ring
  · simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [show P.coeff n = l from rfl, mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

theorem map_monicT {B : Type*} [CommRing B] (f : A →+* B) (P : Polynomial A)
    (hf : f P.leadingCoeff ≠ 0) : (monicT P).map f = monicT (P.map f) := by
  have hdeg : (P.map f).natDegree = P.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero f hf
  have hlc : (P.map f).leadingCoeff = f P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero f hf
  simp only [monicT, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hdeg, hlc, Polynomial.coeff_map, map_mul, map_pow]

theorem monicT_comp [IsDomain A] [Infinite A] (P : Polynomial A) (hn : 1 ≤ P.natDegree) :
    (monicT P).comp (Polynomial.C P.leadingCoeff * Polynomial.X) =
      Polynomial.C (P.leadingCoeff ^ (P.natDegree - 1)) * P := by
  refine Polynomial.funext fun y => ?_
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    eval_monicT P hn, Polynomial.eval_mul, Polynomial.eval_C]

/-- The derivative identity: `lc · M′(lc·y) = lc^{n−1} · P′(y)`. -/
theorem eval_derivative_monicT [IsDomain A] [Infinite A] (P : Polynomial A)
    (hn : 1 ≤ P.natDegree) (y : A) :
    P.leadingCoeff * (Polynomial.derivative (monicT P)).eval (P.leadingCoeff * y) =
      P.leadingCoeff ^ (P.natDegree - 1) * (Polynomial.derivative P).eval y := by
  have h := congrArg Polynomial.derivative (monicT_comp P hn)
  rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, mul_one] at h
  have := congrArg (Polynomial.eval y) h
  rwa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at this

end Monic

/-! ### The pieces of `liftAt` through `Φ` -/

section Pieces
variable {k : ℕ}

theorem polyQ_clearQ (ps : List (FQpair k)) : polyQ (clearQ ps) = (polyZ ps).map (ZQ k) := by
  rw [polyQ, clearQ_spec, polyZ, map_polyOf]

theorem polyQ_shift (a : Fin (k + 1) → ℤ) (St : List (MQ k)) :
    polyQ (St.map (shiftTo a)) = (polyQ St).map (shiftM a 1).toRingHom := by
  rw [polyQ, polyQ, map_polyOf, List.map_map, List.map_map]
  congr 2
  funext s
  exact Φ_shiftTo a s

/-- The constant term after the shift is the value at the point. -/
theorem cc_shiftM (a : Fin (k + 1) → ℤ) :
    MvPolynomial.constantCoeff.comp (shiftM a 1).toRingHom =
      MvPolynomial.eval (fun i => (a i : ℚ)) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [shiftM]
  · simp [shiftM]

theorem eval_ZQ (a : Fin (k + 1) → ℤ) :
    (MvPolynomial.eval (fun i => (a i : ℚ))).comp (ZQ k) =
      (Int.castRingHom ℚ).comp (MvPolynomial.eval a) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

/-- The constant term of a Horner evaluation at precision 1. -/
theorem coeff_evalZ_one (S : List (MQ k)) (ρ : MQ k) :
    CPoly.CMvPolynomial.coeff 0 (evalZ 1 S ρ) = ((polyQ S).eval (Φ k ρ)).coeff 0 := by
  have := (small_one_iff _).1 (evalZ_spec 1 ρ S)
  rwa [MvPolynomial.coeff_sub, sub_eq_zero, coeff_zero_Φ] at this

theorem Φ_getLastD_clearQ (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps) :
    Φ k ((clearQ ps).getLastD 0) = ZQ k (lcZ ps) := by
  have hlenQ : (clearQ ps).length = S.natDegree + 1 := by rw [length_clearQ, hps.1]
  have hlenZ : (clearZ ps).length = S.natDegree + 1 := by rw [length_clearZ, hps.1]
  rw [lcZ, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlenQ, List.getLastD_eq_getLast?,
    List.getLast?_eq_getElem?, hlenZ]
  have := Φ_clearQ_getD ps S.natDegree
  simp only [List.getD_eq_getElem?_getD] at this
  simpa using this

theorem Φ_low_clearQ (ps : List (FQpair k)) :
    Φ k (((clearQ ps).find? fun s => s != 0).getD 0) = ZQ k (lowZ ps) := by
  have hinj : Function.Injective (ZQ k) := MvPolynomial.map_injective _ (RingHom.injective_int _)
  have h1 : ((clearQ ps).find? fun s => s != 0).map (Φ k) =
      ((clearQ ps).map (Φ k)).find? fun s => decide (s ≠ 0) := by
    rw [List.find?_map]
    congr 2
    funext s
    by_cases h : s = 0 <;> simp [h]
  have h2 : ((clearZ ps).find? fun s => decide (s ≠ 0)).map (ZQ k) =
      ((clearZ ps).map (ZQ k)).find? fun s => decide (s ≠ 0) := by
    rw [List.find?_map]
    congr 2
    funext s
    simp [map_eq_zero_iff _ hinj]
  have e1 : ∀ o : Option (MQ k), Φ k (o.getD 0) = (o.map (Φ k)).getD 0 := fun o => by
    cases o <;> simp
  have e2 : ∀ o : Option (MvPolynomial (Fin (k + 1)) ℤ), ZQ k (o.getD 0) = (o.map (ZQ k)).getD 0 :=
    fun o => by cases o <;> simp
  rw [lowZ, e1, e2, h1, h2, clearQ_spec]

end Pieces

/-! ### R-S13′ -/

section Assembly
variable {k : ℕ}

/-- **R-S13′ (completeness at any lucky point; M-1).** For checked representatives `ps` of a
nonzero `S` and any point `a` lucky for `S̃`, every root of `S` in `FQ k` is among `liftAt`'s
candidates. Squarefreeness of `S` is not assumed. -/
theorem mem_liftAt (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps) (hS : S ≠ 0)
    (a : Fin (k + 1) → ℤ) (ha : luckyB (clearQ ps) a = true) (ρ : FQ k)
    (hρ : (CPolynomial.toPoly S).eval ρ = 0) : ρ ∈ liftAt (clearQ ps) a := by
  classical
  set A := MvPolynomial (Fin (k + 1)) ℤ
  set St := clearQ ps with hSt
  set P := polyZ ps with hP
  have hn : P.natDegree = S.natDegree := natDegree_polyZ S ps hps
  have hP0 : P ≠ 0 := polyZ_ne_zero S ps hps hS
  have hn1 : 1 ≤ P.natDegree := by
    rw [hn]
    by_contra h0
    have h0' : (CPolynomial.toPoly S).natDegree = 0 := by
      rw [← CPolynomial.natDegree_toPoly]; omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0', Polynomial.eval_C] at hρ
    apply toPoly_ne_zero' hS
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0', hρ, map_zero]
  -- the specialization
  set ψ : A →+* ℚ := (Int.castRingHom ℚ).comp (MvPolynomial.eval a) with hψdef
  have hSa : CPolynomial.toPoly (specQ St a) = P.map ψ := by
    rw [hSt, toPoly_specQ_clearQ, Polynomial.map_map]
  unfold luckyB at ha
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ha
  obtain ⟨⟨hdegA, hlcA⟩, hgcdA⟩ := ha
  have hlenSt : St.length = P.natDegree + 1 := by rw [hSt, length_clearQ, hps.1, hn]
  have hdegψ : (P.map ψ).natDegree = P.natDegree := by
    rw [← hSa, ← CPolynomial.natDegree_toPoly]; omega
  have hlcψ : ψ P.leadingCoeff ≠ 0 := by
    have h1 : (P.map ψ).leadingCoeff ≠ 0 := by rw [← hSa, ← CPolynomial.leadingCoeff_toPoly]; exact hlcA
    rwa [Polynomial.leadingCoeff, hdegψ, Polynomial.coeff_map] at h1
  have hcop : IsCoprime (P.map ψ) (Polynomial.derivative (P.map ψ)) := by
    rw [gcdMonic_eq_one_iff, CPolynomial.derivative_toPoly, hSa] at hgcdA
    exact hgcdA
  -- R-S8: `lc·ρ` is a polynomial `Pt`
  obtain ⟨Pt, hPt, hPtdeg⟩ := lcRoot_poly ps S hps hS ρ hρ
  have hl : lcZ ps = P.leadingCoeff := lcZ_eq S ps hps
  rw [hl] at hPt hPtdeg
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  -- `Pt` is an exact root of the monic transform
  have hM0 : (monicT P).eval Pt = 0 := by
    set φ := algebraMap A (FQpair.Fk k)
    have hinj : Function.Injective φ := IsFractionRing.injective _ _
    apply hinj
    rw [map_zero, ← Polynomial.eval_map_apply, map_monicT φ P (by rwa [map_ne_zero_iff _ hinj]), hPt,
      mul_comm]
    have hlcφ : (P.map φ).leadingCoeff = φ P.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ (by rwa [map_ne_zero_iff _ hinj])
    have hdegφ : (P.map φ).natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hinj P
    rw [← hlcφ, eval_monicT _ (by rw [hdegφ]; exact hn1), Polynomial.eval_map,
      ← Polynomial.aeval_def, aeval_polyZ S ps hps ρ hρ, mul_zero]
  -- the rational point `ρ₀ = Pt(a)/lc(a)`, a simple root of the specialization
  set ρ₀ : ℚ := ψ Pt / ψ P.leadingCoeff with hρ₀def
  have hρ₀Pt : ψ P.leadingCoeff * ρ₀ = ψ Pt := by rw [hρ₀def]; field_simp
  have hρ₀root : (P.map ψ).eval ρ₀ = 0 := by
    have h := congrArg ψ hM0
    rw [map_zero, ← Polynomial.eval_map_apply, map_monicT ψ P hlcψ, ← hρ₀Pt,
      ← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ hlcψ,
      eval_monicT _ (by rw [hdegψ]; exact hn1)] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ hlcψ]; exact hlcψ))
  have hρ₀simple : (Polynomial.derivative (P.map ψ)).eval ρ₀ ≠ 0 := by
    obtain ⟨u, v, huv⟩ := hcop
    intro h0
    have := congrArg (Polynomial.eval ρ₀) huv
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hρ₀root, h0, mul_zero,
      mul_zero, add_zero, Polynomial.eval_one] at this
    exact zero_ne_one this
  have hSa0 : CPolynomial.toPoly (specQ St a) ≠ 0 := by
    rw [hSa]; intro h0; rw [h0, Polynomial.natDegree_zero] at hdegψ; omega
  have hρ₀mem : ρ₀ ∈ Poly.fastRationalRoots (specQ St a) :=
    Poly.mem_fastRationalRoots_of_eval_eq_zero hSa0 (by rw [hSa]; exact hρ₀root)
  -- the shifted polynomial and its constant terms
  set χ : A →+* MvPolynomial (Fin (k + 1)) ℚ := (shiftM a 1).toRingHom.comp (ZQ k) with hχ
  set Su := St.map (shiftTo a) with hSu
  have hTu : polyQ Su = P.map χ := by
    rw [hSu, polyQ_shift, hSt, polyQ_clearQ, Polynomial.map_map]
  have hccχ : MvPolynomial.constantCoeff.comp χ = ψ := by
    rw [hχ, ← RingHom.comp_assoc, cc_shiftM, eval_ZQ]
  have hTucc : (polyQ Su).map MvPolynomial.constantCoeff = P.map ψ := by
    rw [hTu, Polynomial.map_map, hccχ]
  have h0 : CPoly.CMvPolynomial.coeff 0 (evalZ 1 Su (CPoly.CMvPolynomial.C ρ₀)) = 0 := by
    rw [coeff_evalZ_one, Φ_C, ← MvPolynomial.constantCoeff_eq, ← Polynomial.eval_map_apply,
      MvPolynomial.constantCoeff_C, hTucc, hρ₀root]
  have hc : CPoly.CMvPolynomial.coeff 0 (evalZ 1 (derivZ Su) (CPoly.CMvPolynomial.C ρ₀)) =
      (Polynomial.derivative (P.map ψ)).eval ρ₀ := by
    rw [coeff_evalZ_one, Φ_C, ← MvPolynomial.constantCoeff_eq, ← Polynomial.eval_map_apply,
      MvPolynomial.constantCoeff_C, polyQ_derivZ, ← Polynomial.derivative_map, hTucc]
  have hdSa : (CPolynomial.derivative (specQ St a)).eval ρ₀ =
      (Polynomial.derivative (P.map ψ)).eval ρ₀ := by
    rw [CPolynomial.eval_toPoly, CPolynomial.derivative_toPoly, hSa]
  rw [liftAt, List.mem_filterMap]
  refine ⟨ρ₀, hρ₀mem, ?_⟩
  dsimp only
  set lcS := St.getLastD 0 with hlcS
  set low := (List.find? (fun s => s != 0) St).getD 0 with hlow
  set N := CPoly.CMvPolynomial.totalDegree lcS + CPoly.CMvPolynomial.totalDegree low + 1 with hN
  have hΦlcS : Φ k lcS = ZQ k P.leadingCoeff := by rw [hlcS, hSt, Φ_getLastD_clearQ S ps hps, hl]
  have hΦlow : Φ k low = ZQ k (lowZ ps) := by rw [hlow, hSt, Φ_low_clearQ]
  have hNdeg : Pt.totalDegree < N := by
    have e1 : CPoly.CMvPolynomial.totalDegree lcS = P.leadingCoeff.totalDegree := by
      rw [CPoly.totalDegree_equiv (S := ℚ), ← CPoly.coe_polyRingEquiv]
      change (Φ k lcS).totalDegree = _
      rw [hΦlcS, totalDegree_ZQ]
    have e2 : CPoly.CMvPolynomial.totalDegree low = (lowZ ps).totalDegree := by
      rw [CPoly.totalDegree_equiv (S := ℚ), ← CPoly.coe_polyRingEquiv]
      change (Φ k low).totalDegree = _
      rw [hΦlow, totalDegree_ZQ]
    rw [hN, e1, e2]; omega
  rw [hdSa, ← hc]
  obtain ⟨hNewt, hconst⟩ := newton_spec N Su ρ₀ h0 (by rw [hc]; exact hρ₀simple)
  set ρN := newton N Su ρ₀ (1 / CPoly.CMvPolynomial.coeff 0
    (evalZ 1 (derivZ Su) (CPoly.CMvPolynomial.C ρ₀))) with hρN
  -- `lc_u·ρ_N` is a root of the shifted monic transform modulo `(u)^N`
  have hTuN : Small N ((polyQ Su).eval (Φ k ρN)) := by
    have h2 := (tr_eq_zero_iff.1 hNewt).sub (evalZ_spec N ρN Su)
    rwa [sub_sub_cancel] at h2
  have hZQinj : Function.Injective (ZQ k) := MvPolynomial.map_injective _ (RingHom.injective_int _)
  have hshinj : Function.Injective (shiftM a 1) := fun x y h => by
    rw [← shiftM_shiftM a x, h, shiftM_shiftM]
  have hχinj : Function.Injective χ := hshinj.comp hZQinj
  have hχlc : χ P.leadingCoeff ≠ 0 := by rwa [map_ne_zero_iff _ hχinj]
  set Mu := (monicT P).map χ with hMudef
  have hMu : Mu = monicT (polyQ Su) := by rw [hMudef, hTu]; exact map_monicT χ P hχlc
  have hdegTu : (polyQ Su).natDegree = P.natDegree := by
    rw [hTu]; exact Polynomial.natDegree_map_eq_of_injective hχinj P
  have hlcTu : (polyQ Su).leadingCoeff = Φ k (shiftTo a lcS) := by
    rw [hTu, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero χ hχlc, Φ_shiftTo, hΦlcS]
    rfl
  set X := χ Pt with hX
  set Y := Φ k (shiftTo a lcS * ρN) with hY
  have hMuX : Mu.eval X = 0 := by rw [hX, hMudef, Polynomial.eval_map_apply, hM0, map_zero]
  have hMuY : Small N (Mu.eval Y) := by
    rw [hMu, hY, map_mul, ← hlcTu, eval_monicT _ (by rw [hdegTu]; exact hn1)]
    exact hTuN.mul_left _
  have hcc : ∀ x, (χ x).coeff 0 = ψ x := fun x => by
    rw [← MvPolynomial.constantCoeff_eq, ← RingHom.comp_apply, hccχ]
  have hXY0 : X.coeff 0 = Y.coeff 0 := by
    rw [hX, hcc, hY, map_mul]
    rw [show ((Φ k) (shiftTo a lcS) * (Φ k) ρN).coeff 0 =
        ((Φ k) (shiftTo a lcS)).coeff 0 * ((Φ k) ρN).coeff 0 by
      simp only [← MvPolynomial.constantCoeff_eq, map_mul]]
    rw [Φ_shiftTo, hΦlcS, coeff_zero_Φ, hconst]
    change ψ Pt = (χ P.leadingCoeff).coeff 0 * ρ₀
    rw [hcc, hρ₀Pt]
  have hs : (Mu.derivative.eval X).coeff 0 ≠ 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← Polynomial.eval_map_apply, ← Polynomial.derivative_map,
      hMudef, Polynomial.map_map, hccχ, map_monicT ψ P hlcψ, MvPolynomial.constantCoeff_eq, hcc,
      ← hρ₀Pt, ← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ hlcψ]
    intro h0
    have := eval_derivative_monicT (P.map ψ) (by rw [hdegψ]; exact hn1) ρ₀
    rw [h0, mul_zero] at this
    exact hρ₀simple ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (by
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ hlcψ]; exact hlcψ)))
  have hH := hensel_unique N Mu X Y hXY0 hs (fun d _ => by simp [hMuX]) hMuY
  -- truncation and the shift back recover `Pt`
  set Ptq : MQ k := (Φ k).symm (ZQ k Pt) with hPtq
  have hΦPtq : Φ k Ptq = ZQ k Pt := by rw [hPtq, RingEquiv.apply_symm_apply]
  have htr : tr N (shiftTo a lcS * ρN) = tr N (shiftTo a Ptq) := by
    apply tr_congr
    intro d hd
    rw [MvPolynomial.coeff_sub, Φ_shiftTo, hΦPtq]
    change Y.coeff d - X.coeff d = 0
    rw [hH d hd, sub_self]
  have hPtqdeg : CPoly.CMvPolynomial.totalDegree Ptq < N := by
    rw [CPoly.totalDegree_equiv (S := ℚ), ← CPoly.coe_polyRingEquiv]
    change (Φ k Ptq).totalDegree < N
    rw [hΦPtq, totalDegree_ZQ]; exact hNdeg
  have hback : shiftBack a (tr N (shiftTo a lcS * ρN)) = Ptq := by
    rw [htr, tr_shift_eq N a Ptq hPtqdeg]
  -- the pair `Pt / lc`
  obtain ⟨y, hy, hyv⟩ := ofMQ_spec Ptq Pt hΦPtq
  obtain ⟨lk, hlk, hlkv⟩ := ofMQ_spec lcS P.leadingCoeff hΦlcS
  have hlk0 : lk.val.isZero = false := by
    cases h : lk.val.isZero
    · rfl
    · exact absurd ((denK_eq_zero_iff lk.wf lk.bd).2 h) (by rw [hlkv]; exact hlc0)
  obtain ⟨z, hz⟩ := FQpair.mkPair_some (n := y) hlk0
  rw [hback, hy, hlk]
  simp only [hz, Option.map_some]
  congr 1
  apply toFrac_injective
  rw [toFrac_mk, FQpair.value_mkPair hz, FQpair.ι, FQpair.ι, hyv, hlkv, hPt]
  have hd : algebraMap A (FQpair.Fk k) P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hlc0
  rw [mul_div_assoc, div_self hd, mul_one]
  rfl

end Assembly

/-! ### R-S13, R-S14, R-S17b -/

section Finder
variable {k : ℕ}

/-- A lawful representative reads every coefficient. -/
theorem repsOf_lawful (rep : Risch.TB.FQRep) (hrep : RepLawful rep) (S : Poly (FQ k)) :
    repsOf rep S = some ((List.range (S.natDegree + 1)).map fun i => rep (S.coeff i)) := by
  unfold repsOf
  generalize List.range (S.natDegree + 1) = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.mapM_cons, ih]
    unfold Risch.TB.FQOps.rep?
    rw [if_pos (hrep (S.coeff i))]
    rfl

/-- A successful `mapM` in `Option` pairs each entry with its value (as
`List.forall₂_of_mapM_eq_some` in `Risch.Run.RemPolySpec`, not imported here). -/
theorem forall₂_of_mapM_eq_some' {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) l ys
  | [], ys, h => by cases h; exact List.Forall₂.nil
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h
        cases h
        exact List.Forall₂.cons ha (forall₂_of_mapM_eq_some' f l bs hl)

/-- What `repsOf` returns represents `S`. -/
theorem repsOfSpec_of_repsOf (rep : Risch.TB.FQRep) (S : Poly (FQ k)) (ps : List (FQpair k))
    (h : repsOf rep S = some ps) : repsOfSpec S ps := by
  unfold repsOf at h
  have h2 := forall₂_of_mapM_eq_some' _ _ _ h
  have hlen := h2.length_eq
  rw [List.length_range] at hlen
  refine ⟨hlen.symm, fun i hi => ?_⟩
  have hi' : i < (List.range (S.natDegree + 1)).length := by rw [List.length_range]; omega
  have := (List.forall₂_iff_get.1 h2).2 i hi' hi
  simp only [List.get_eq_getElem, List.getElem_range] at this
  unfold Risch.TB.FQOps.rep? at this
  dsimp only at this
  split_ifs at this with hm
  rw [List.getD_eq_getElem _ _ hi]
  have he := Option.some.inj this
  rw [← he]
  exact hm

theorem searchFrom_spec (p : ℕ → Bool) : ∀ (fuel j₀ j : ℕ), searchFrom p fuel j₀ = some j → p j = true
  | 0, _, _, h => by cases h
  | fuel + 1, j₀, j, h => by
    unfold searchFrom at h
    split at h
    · cases h; assumption
    · exact searchFrom_spec p fuel (j₀ + 1) j h

/-- The fast path's point is lucky. -/
theorem fastPoint_lucky (St : List (MQ k)) (a : Fin (k + 1) → ℤ) (h : fastPoint St = some a) :
    luckyB St a = true := by
  unfold fastPoint at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  exact searchFrom_spec _ _ _ j hj

/-- **R-S13 (one squarefree factor's completeness):** `Nat.find`'s point is lucky, and R-S13′. -/
theorem mem_rootsSq (rep : Risch.TB.FQRep) (hrep : RepLawful rep) (S : Poly (FQ k)) (hS : S ≠ 0)
    (hsq : CPolynomial.gcdMonic S (CPolynomial.derivative S) = 1) (ρ : FQ k)
    (hρ : (CPolynomial.toPoly S).eval ρ = 0) : ρ ∈ rootsSq rep S := by
  have hr := repsOf_lawful rep hrep S
  have hps := repsOfSpec_of_repsOf rep S _ hr
  have hG : GoodB S ((List.range (S.natDegree + 1)).map fun i => rep (S.coeff i)) :=
    ⟨hS, hsq, hps.1, hps.2⟩
  rw [rootsSq, hr]
  dsimp only
  rw [dif_pos hG]
  exact mem_liftAt S _ hps hS _ (Nat.find_spec (exists_lucky S _ hG)) ρ hρ

/-- **R-S14 (completeness, for a lawful representative).** The fast path: R-S13′ at its point; the
slow path: a root of `g` is a root of one of Yun's factors, each squarefree, and R-S13. -/
theorem rootFinderFQ_complete (rep : Risch.TB.FQRep) (hrep : RepLawful rep) :
    (rootFinderFQ (k := k) rep).Complete := by
  intro g r hg hr
  show r ∈ rootsFQ rep g
  have hreps := repsOf_lawful rep hrep g
  have hps := repsOfSpec_of_repsOf rep g _ hreps
  unfold rootsFQ
  rw [if_neg hg, List.mem_dedup, List.mem_filter, decide_eq_true_iff, CPolynomial.eval_toPoly]
  refine ⟨?_, hr⟩
  rw [hreps, Option.bind_some]
  cases hf : fastPoint (clearQ ((List.range (g.natDegree + 1)).map fun i => rep (g.coeff i))) with
  | some a =>
    simp only [Option.map_some]
    exact mem_liftAt g _ hps hg a (fastPoint_lucky _ a hf) r hr
  | none =>
    simp only [Option.map_none]
    rw [Poly.squarefreeFactor_eq_some hg]
    dsimp only
    obtain ⟨hprod, hsqf, -⟩ := Poly.squarefreeFactor_spec (Poly.squarefreeFactor_eq_some hg)
    -- a root of `g` is a root of some factor
    have hlc : (CPolynomial.toPoly g).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.2 (toPoly_ne_zero' hg)
    have h0 := congrArg (Polynomial.eval r) hprod
    rw [hr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_list_prod] at h0
    have h1 := (mul_eq_zero.1 h0.symm).resolve_left hlc
    obtain ⟨x, hx, hx0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h1)
    rw [List.mem_mapIdx] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Polynomial.eval_pow] at hx0
    have hroot := pow_eq_zero_iff (Nat.succ_ne_zero i) |>.1 hx0
    set S := (Poly.yun g)[i]
    have hSmem : S ∈ Poly.yun g := List.getElem_mem _
    have hSsq := hsqf S hSmem
    have hS0 : S ≠ 0 := fun h0 => by
      apply hSsq.ne_zero; rw [h0, CPolynomial.toPoly_zero]
    have hgcd : CPolynomial.gcdMonic S (CPolynomial.derivative S) = 1 := by
      rw [gcdMonic_eq_one_iff, CPolynomial.derivative_toPoly]
      exact PerfectField.separable_iff_squarefree.2 hSsq
    exact List.mem_flatMap.2 ⟨S, hSmem, mem_rootsSq rep hrep S hS0 hgcd r hroot⟩

/-- **R-D15′. `FQ k`'s root system, for a lawful representative.** -/
def rootSystemFQ (rep : Risch.TB.FQRep) (hrep : RepLawful rep) : RootSystem (FQ k) :=
  ⟨rootFinderFQ rep, rootFinderFQ_complete rep hrep⟩

/-- **R-S17b (M-2). Lawful representatives give the same root set** (the order may differ). -/
theorem rootsFQ_perm (rep₁ rep₂ : Risch.TB.FQRep) (h₁ : RepLawful rep₁) (h₂ : RepLawful rep₂)
    (g : Poly (FQ k)) (hg : g ≠ 0) : (rootsFQ rep₁ g).Perm (rootsFQ rep₂ g) :=
  RootFinder.perm_of_complete (rootFinderFQ rep₁) (rootFinderFQ rep₂)
    (rootFinderFQ_complete rep₁ h₁) (rootFinderFQ_complete rep₂ h₂) g hg

end Finder

end Risch.Roots

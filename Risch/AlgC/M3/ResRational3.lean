import Risch.AlgC.M3.ResZero3
import Risch.AlgC.M1.ResRational

/-!
# ADR 0060 stage S3: M3-S6b `resRational3_iff` (the rational-residue clause on K1)

`resRational3 = resRational ∧` every factor of `R∞` linear. Over `∞` the residue is the `y⁰` part's
(rational: milestone 1's `res_inf_frac`) plus `E'·β(u)` (`res_inf_eq`), and `β(u)` is a root of `R∞`;
conversely the places over `∞` at every `ζⁱu₀` (`exists_dplace_inf3`) make every root of `R∞`
(`charpolyU_map`) rational.
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- **The `y⁰` part's residue over `∞` is rational.** -/
lemma res_g0_inf_rat {J : AlgInput} (hk : kumSqf J.C = true) (hd : J.den ≠ 0) (R : AlgReal J Ck L)
    (p : DPlace Ck L) {e : ℤ} (he : 0 < e) (hx : (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ)) :
    p.res (g0Val R) ∈ Set.range (algebraMap ℚ Ck) := by
  classical
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
  have hD0s : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).Separable := separable_map_of_squarefree hsq
  have hD0' : mC (tp (Risch.decompose (g0Fn J hd)).2.2.2) ≠ 0 := hD0s.ne_zero
  rw [g0Val_decomp_of hd R (R.deg3 hk), DPlace.res_add, DPlace.res_deriv, zero_add]
  by_cases hc : (Risch.decompose (g0Fn J hd)).2.2.2.natDegree = 0
  · have hc' : (tp (Risch.decompose (g0Fn J hd)).2.2.2).natDegree = 0 := by
      rw [← CPolynomial.natDegree_toPoly]; exact hc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hc', Polynomial.map_C, RatFunc.algebraMap_C, R.ψ_C,
      div_eq_mul_inv, mul_comm, ← map_inv₀, DPlace.res_const_mul, DPlace.res_poly R p, mul_zero]
    exact ⟨0, map_zero _⟩
  · have hlt : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).natDegree <
        (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).natDegree := by
      rw [natDegree_map, natDegree_map]; exact hdeg hc
    rw [res_inf_frac R p he hx _ _ hD0' hlt, Polynomial.coeff_map, Polynomial.leadingCoeff_map]
    exact ⟨-(e : ℚ) * (tp (Risch.decompose (g0Fn J hd)).2.2.1).coeff
      ((mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).natDegree - 1) /
        (tp (Risch.decompose (g0Fn J hd)).2.2.2).leadingCoeff, by simp⟩

local notation "Q" => RingHom.fieldRange (algebraMap ℚ Ck)

/-- `R∞ ≠ 0` and its roots in `Ck` are the `β(ζⁱu₀)`. -/
lemma rInf_roots {inp : AlgInput} {T : PQ} (hT : superF inp.C = some T) (hg1 : 1 ≤ Nat.gcd inp.C.n T.natDegree)
    {ζ : Ck} (hζ : IsPrimitiveRoot ζ (Nat.gcd inp.C.n T.natDegree)) (u₀ : Ck)
    (hu₀ : u₀ ^ Nat.gcd inp.C.n T.natDegree = algebraMap ℚ Ck T.leadingCoeff) :
    rInf (upper (red inp)) ≠ 0 ∧ ∀ z ∈ (mC (tp (rInf (upper (red inp))))).roots,
      ∃ i < Nat.gcd inp.C.n T.natDegree, z = evalU (Nat.gcd inp.C.n T.natDegree)
        ((List.range (Nat.gcd inp.C.n T.natDegree)).map fun m => if m = 0 then 0 else
          infCoef inp.C.n T ((upper (red inp)).num.getD (inp.C.n / Nat.gcd inp.C.n T.natDegree * m) 0)
            (upper (red inp)).den m) (ζ ^ i * u₀) := by
  classical
  have hr : rInf (upper (red inp)) = charpolyU (Nat.gcd inp.C.n T.natDegree) T.leadingCoeff
      ((List.range (Nat.gcd inp.C.n T.natDegree)).map fun m => if m = 0 then 0 else
          infCoef inp.C.n T ((upper (red inp)).num.getD (inp.C.n / Nat.gcd inp.C.n T.natDegree * m) 0)
            (upper (red inp)).den m) := by
    show (match superF (upper (red inp)).C with
      | none => pX
      | some T => charpolyU (Nat.gcd (upper (red inp)).C.n T.natDegree) T.leadingCoeff
          ((List.range (Nat.gcd (upper (red inp)).C.n T.natDegree)).map fun m =>
            if m = 0 then 0 else infCoef (upper (red inp)).C.n T ((upper (red inp)).num.getD
              ((upper (red inp)).C.n / Nat.gcd (upper (red inp)).C.n T.natDegree * m) 0) (upper (red inp)).den m)) = _
    rw [show (upper (red inp)).C = inp.C from rfl, hT]
  rw [hr]
  set β : List ℚ := (List.range (Nat.gcd inp.C.n T.natDegree)).map fun m => if m = 0 then 0 else
    infCoef inp.C.n T ((upper (red inp)).num.getD (inp.C.n / Nat.gcd inp.C.n T.natDegree * m) 0)
      (upper (red inp)).den m with hβ
  have hM := charpolyU_map _ hg1 T.leadingCoeff β hζ u₀ hu₀
  refine ⟨fun h0 => ?_, fun z hz => ?_⟩
  · rw [h0, CPolynomial.toPoly_zero, Polynomial.map_zero] at hM
    exact (Polynomial.monic_multiset_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C t).ne_zero hM.symm
  · rw [hM, Polynomial.roots_multiset_prod_X_sub_C] at hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨i, i.2, rfl⟩

/-- `resRational3_iff`'s forward direction, in a realization. -/
theorem resRational3_iff_fwd (inp : AlgInput) (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0) (h : resRational3 inp = true)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res R.gVal ∈ Set.range (algebraMap ℚ Ck) := by
  classical
  set J := red inp with hJ
  have hkJ : kumSqf J.C = true := hk
  have hdJ : J.den ≠ 0 := hd
  have hlenJ : J.num.length ≤ J.C.n := length_red inp
  have hJJ : red J = J := red_red inp
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  have hTJ : superF J.C = some T := hT
  have hg1 : 1 ≤ Nat.gcd inp.C.n T.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
  simp only [resRational3, resRational, Bool.and_eq_true] at h
  obtain ⟨⟨hQ, hU⟩, hI⟩ := h
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  rw [← gVal_red_of hT R (R.deg3 hk)]
  set R' := R.toRed
  have hdeg' := R'.deg3 hkJ
  have hQ' := (resPolyQ_rat_iff (Ck := Ck) hdJ).1 hQ
  have hU' := (resPoly_rat_iff_of (Ck := Ck) hTJ hsq (by omega) hdJ).1 hU
  rw [← mem_Q_iff]
  obtain ⟨-, hsqD, -, hD0, -⟩ := Risch.decompose_spec (g0Fn J hdJ)
  have hD0s : (Polynomial.map (algebraMap ℚ Ck) (tp (Risch.decompose (g0Fn J hdJ)).2.2.2)).Separable := separable_map_of_squarefree hsqD
  have hD0' : Polynomial.map (algebraMap ℚ Ck) (tp (Risch.decompose (g0Fn J hdJ)).2.2.2) ≠ 0 := hD0s.ne_zero
  have hh := checkHerm_hermOf_of hTJ hsq (by omega) (gOf J) hdJ
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDrs : (Polynomial.map (algebraMap ℚ Ck) (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  have hDr' : Polynomial.map (algebraMap ℚ Ck) (tp (hermOf J.C (gOf J)).r.d) ≠ 0 := hDrs.ne_zero
  rcases DPlace.cases R' p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · -- a finite place: milestone 1's argument
    obtain ⟨-, hYn⟩ := DPlace.y_reg_of R' hdeg' p hTJ hx
    rw [res_gVal_fin_of hTJ hsq (by omega) hdJ hlenJ hTJ R' hdeg' p hx he hse]
    have heQ : (e : Ck) ∈ RingHom.fieldRange (algebraMap ℚ Ck) := by
      rw [show (e : Ck) = algebraMap ℚ Ck (e : ℚ) by simp]; exact ⟨_, rfl⟩
    refine add_mem ?_ ?_
    · split_ifs with h1
      · rw [mul_div_assoc]
        exact mul_mem heQ ((mem_Q_iff _).2 (hQ' _ ((mem_roots hD0').2 h1)))
      · exact zero_mem _
    · split_ifs with h2
      · rw [mul_div_assoc]
        refine mul_mem heQ ((mem_Q_iff _).2 (hU' _ ((mem_roots hDr').2 h2) _ ?_))
        rw [mem_roots (X_pow_sub_C_ne_zero (show 0 < J.C.n from by have : J.C.n = inp.C.n := rfl; omega) _)]
        simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
        exact sub_eq_zero.2 hYn
      · exact zero_mem _
  · -- over `∞`: the `y⁰` part and `E'·β(u)`
    have hx0 : p.φ R'.x ≠ 0 := by
      intro h; rw [h, HahnSeries.orderTop_zero] at hx; exact WithTop.top_ne_coe hx
    have hord : (p.φ R'.x).order < 0 := by
      have := (HahnSeries.order_eq_orderTop_of_ne_zero hx0).trans hx
      have : (p.φ R'.x).order = -e := by exact_mod_cast this
      omega
    obtain ⟨E', -, -, hres'⟩ := res_inf_eq hkJ hdJ hlenJ hTJ R' p hord
    rw [hJJ] at hres'
    have hsplit : p.res R'.gVal = p.res (R'.gVal - g0Val R') + p.res (g0Val R') := by
      rw [← DPlace.res_add, sub_add_cancel]
    rw [hsplit, hres']
    refine add_mem (mul_mem ⟨E', by simp⟩ ?_) ((mem_Q_iff _).2 (res_g0_inf_rat hkJ hdJ R' p he hx))
    -- `β(u)` is a root of `R∞`, whose roots are rational
    obtain ⟨-, -, -, hug⟩ := infV_facts hkJ hTJ R' p he hx
    have hroot := charpolyU_root _ hg1 T.leadingCoeff
      ((List.range (Nat.gcd inp.C.n T.natDegree)).map fun m => if m = 0 then 0 else
        infCoef inp.C.n T ((upper (red inp)).num.getD (inp.C.n / Nat.gcd inp.C.n T.natDegree * m) 0)
          (upper (red inp)).den m) _ hug
    haveI : NeZero (Nat.gcd inp.C.n T.natDegree : Ck) := ⟨by exact_mod_cast (show Nat.gcd inp.C.n T.natDegree ≠ 0 by omega)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck (Nat.gcd inp.C.n T.natDegree)
    obtain ⟨hP0, -⟩ := rInf_roots hT hg1 hζ _ hug
    have hr : rInf (upper (red inp)) = charpolyU (Nat.gcd inp.C.n T.natDegree) T.leadingCoeff
        ((List.range (Nat.gcd inp.C.n T.natDegree)).map fun m => if m = 0 then 0 else
          infCoef inp.C.n T ((upper (red inp)).num.getD (inp.C.n / Nat.gcd inp.C.n T.natDegree * m) 0)
            (upper (red inp)).den m) := by
      show (match superF (upper (red inp)).C with
        | none => pX
        | some T => charpolyU (Nat.gcd (upper (red inp)).C.n T.natDegree) T.leadingCoeff
            ((List.range (Nat.gcd (upper (red inp)).C.n T.natDegree)).map fun m =>
              if m = 0 then 0 else infCoef (upper (red inp)).C.n T ((upper (red inp)).num.getD
                ((upper (red inp)).C.n / Nat.gcd (upper (red inp)).C.n T.natDegree * m) 0) (upper (red inp)).den m)) = _
      rw [show (upper (red inp)).C = inp.C from rfl, hT]
    rw [← hr] at hroot
    refine (mem_Q_iff _).2 ((factorQ_linear_iff _ hP0).1 hI _ ?_)
    rw [mem_roots ((Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2
      (fun h0 => hP0 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))), IsRoot.def,
      Polynomial.eval_map]
    exact hroot

/-- `resRational3_iff`'s backward direction, from a realization over `ℚ̄`. -/
theorem resRational3_iff_bwd (inp : AlgInput) (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0) {L : Type} [Field L]
    [Differential L] [Algebra (AlgebraicClosure ℚ) L] [CharZero L]
    (R0 : AlgReal (⟨inp.C, [], 1⟩ : AlgInput) (AlgebraicClosure ℚ) L)
    (hres : ∀ (R : AlgReal inp (AlgebraicClosure ℚ) L) (p : DPlace (AlgebraicClosure ℚ) L), p.res R.gVal ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ))) :
    resRational3 inp = true := by
  classical
  set J := red inp with hJ
  have hkJ : kumSqf J.C = true := hk
  have hdJ : J.den ≠ 0 := hd
  have hlenJ : J.num.length ≤ J.C.n := length_red inp
  have hJJ : red J = J := red_red inp
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  have hTJ : superF J.C = some T := hT
  have hg1 : 1 ≤ Nat.gcd inp.C.n T.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
  simp only [resRational3, resRational, Bool.and_eq_true]
  set R : AlgReal inp (AlgebraicClosure ℚ) L := AlgReal.recast (inp := ⟨inp.C, [], 1⟩) (inp' := inp) rfl R0
  set R' : AlgReal J (AlgebraicClosure ℚ) L := R.toRed
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  have hR'g : ∀ p : DPlace (AlgebraicClosure ℚ) L, p.res R'.gVal ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) :=
    fun p => by rw [gVal_red_of hT R (R.deg3 hk)]; exact hres R p
  obtain ⟨hQ, hU⟩ := roots_of_res_rat_of hTJ hsq (by omega) hdJ hlenJ hTJ R' (fK_irreducible3 R' hkJ)
    (R'.deg3 hkJ) hR'g
  refine ⟨⟨(resPolyQ_rat_iff hdJ).2 hQ, (resPoly_rat_iff_of hTJ hsq (by omega) hdJ).2 hU⟩, ?_⟩
  set n := inp.C.n with hn
  set g := Nat.gcd n T.natDegree with hg
  set e := n / g with he
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n T.natDegree)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  haveI : NeZero (g : AlgebraicClosure ℚ) := ⟨by exact_mod_cast (show g ≠ 0 by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) g
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) T.leadingCoeff) hg1
  obtain ⟨hP0, hroots⟩ := rInf_roots hT hg1 hζ u₀ hu₀
  rw [factorQ_linear_iff (Ck := AlgebraicClosure ℚ) _ hP0]
  intro z hz
  obtain ⟨i, hi, rfl⟩ := hroots z hz
  set u := ζ ^ i * u₀ with hu
  have hug : u ^ g = algebraMap ℚ (AlgebraicClosure ℚ) T.leadingCoeff := by
    rw [hu, mul_pow, ← pow_mul, mul_comm i g, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hu₀]
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq u he0
  have hw₀n : w₀ ^ J.C.n = algebraMap ℚ (AlgebraicClosure ℚ) T.leadingCoeff := by
    show w₀ ^ n = _
    rw [← heg, pow_mul, hw₀, hug]
  obtain ⟨p, hord, hV⟩ := exists_dplace_inf3 hkJ hTJ R' w₀ hw₀n
  have hneg : (p.φ R'.x).order < 0 := by rw [hord]; exact_mod_cast (show -(e : ℤ) < 0 by omega)
  obtain ⟨E', hE'1, -, hres'⟩ := res_inf_eq hkJ hdJ hlenJ hTJ R' p hneg
  have hw₀' : w₀ ^ (J.C.n / Nat.gcd J.C.n T.natDegree) = u := hw₀
  rw [hV, hw₀', hJJ] at hres'
  have hx0 : p.φ R'.x ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at hneg; exact lt_irrefl _ hneg
  have hxo : (p.φ R'.x).orderTop = ((-(e : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, hord]; rfl
  obtain ⟨q₀, hq₀⟩ := res_g0_inf_rat hkJ hdJ R' p (by exact_mod_cast he0) hxo
  obtain ⟨q₁, hq₁⟩ := hR'g p
  have htot : p.res R'.gVal = p.res (R'.gVal - g0Val R') + p.res (g0Val R') := by
    rw [← DPlace.res_add, sub_add_cancel]
  rw [hres', ← hq₀, ← hq₁] at htot
  have hE' : ((E' : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (show E' ≠ 0 by omega)
  refine ⟨(q₁ - q₀) / E', ?_⟩
  rw [map_div₀, map_sub, map_natCast, htot, add_sub_cancel_right, mul_div_cancel_left₀ _ hE']
  rfl

/-- **M3-S6b (M1-S13 on K1).** The rational-residue clause is decided by `resRational3`. -/
theorem resRational3_iff (inp : AlgInput) (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0) :
    resRational3 inp = true ↔ RationalResidues inp := ⟨fun h _ _ _ _ _ _ _ _ _ R p =>
    resRational3_iff_fwd inp hk hd h R p, fun hres => by
    obtain ⟨L, _, _, _, _, ⟨R0⟩⟩ := exists_algRealK1 inp.C hk
    exact resRational3_iff_bwd inp hk hd R0 (fun R p => hres _ L R p)⟩

end Risch.AlgC.M3

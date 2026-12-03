import Risch.AlgC.M3.PlaceInf3
import Risch.AlgC.M3.ResRoot3
import Risch.AlgC.M2.RB.RedRed

/-!
# ADR 0060 stage S3: M3-S6 `resZero3_iff` (the residue-free clause on K1)

`resZero3 = resZero ∧ R∞` a monomial. (→): the `y⁰` part has no residue (`res_g0_zero3`, milestone 1's
argument through the `_of` helpers), the `y^{≥1}` part's residue is `e·z` with `z` a root of a monomial
(M3-S5), so `z = 0`. (←): milestone 1's `roots_of_res_zero_of` gives `resZero`; at a place over `∞` with
`u = ζⁱu₀` (`exists_dplace_inf3`) the residue is `E'·β(ζⁱu₀)` (`res_inf_eq`), so every `β(ζⁱu₀) = 0` and
`R∞` is a monomial (`isMonoZ_charpolyU_iff`).
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5

local notation "tp" => CPolynomial.toPoly
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- A root of a monomial is `0`. -/
lemma eq_zero_of_isMonoZ {P : PQ} (hP : isMonoZ P = true) {z : Ck} (hz : cval z P = 0) : z = 0 := by
  have hm := (isMonoZ_iff P).1 hP
  have he := hm.eq
  rw [cval, he, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hz
  have hlc : algebraMap ℚ Ck (tp P).leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).2 (Polynomial.leadingCoeff_ne_zero.2 hm.1)
  rcases Nat.eq_zero_or_pos (tp P).natDegree with h0 | hpos
  · rw [h0, pow_zero, mul_one] at hz; exact absurd hz hlc
  · exact pow_eq_zero_iff (by omega) |>.1 ((mul_eq_zero.1 hz).resolve_left hlc)

/-- A realization of a curve is a realization of every input on it. -/
def _root_.Risch.AlgC.AlgReal.recast {inp inp' : AlgInput} (h : inp'.C = inp.C) (R : AlgReal inp Ck L) : AlgReal inp' Ck L :=
  ⟨R.x, R.y, R.x_deriv, by rw [h]; exact R.curve, R.const, R.constants, R.gen⟩

/-- **The `y⁰` part has no residue** (milestone 1's argument, through the `_of` helpers) when `A₀` vanishes
at the roots of `D₀`. -/
lemma res_g0_zero3 {J : AlgInput} (hk : kumSqf J.C = true) (hd : J.den ≠ 0) (R : AlgReal J Ck L)
    (hQ : ∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
      (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α = 0)
    (p : DPlace Ck L) : p.res (g0Val R) = 0 := by
  classical
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  have hdeg := R.deg3 hk
  obtain ⟨-, hsq, -, hD0, hdg⟩ := Risch.decompose_spec (g0Fn J hd)
  have hD0s : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).Separable := separable_map_of_squarefree hsq
  have hD0' : mC (tp (Risch.decompose (g0Fn J hd)).2.2.2) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 hD0
  rw [g0Val_decomp_of hd R hdeg, DPlace.res_add, DPlace.res_deriv, zero_add]
  rcases DPlace.cases R p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · rw [DPlace.res_fin_rat_of R hdeg p hT hx he hse _ hD0s]
    split_ifs with h1
    · rw [hQ _ ((mem_roots hD0').2 h1)]; simp
    · rfl
  · by_cases hc : (Risch.decompose (g0Fn J hd)).2.2.2.natDegree = 0
    · have hc' : (tp (Risch.decompose (g0Fn J hd)).2.2.2).natDegree = 0 := by
        rw [← CPolynomial.natDegree_toPoly]; exact hc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc', Polynomial.map_C, RatFunc.algebraMap_C, R.ψ_C,
        div_eq_mul_inv, mul_comm, ← map_inv₀, DPlace.res_const_mul]
      rw [DPlace.res_poly R p, mul_zero]
    · have hA0 : mC (tp (Risch.decompose (g0Fn J hd)).2.2.1) = 0 :=
        eq_zero_of_roots hD0s hQ (by rw [natDegree_map, natDegree_map]; exact hdg hc)
      rw [hA0, map_zero, map_zero, zero_div]
      simp [DPlace.res, Risch.Hyp.Laurent.res]

/-- `resZero3_iff`'s forward direction, in a realization. -/
theorem resZero3_iff_fwd (inp : AlgInput) (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0) (h : resZero3 inp = true)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res R.gVal = 0 := by
  classical
  set J := red inp with hJ
  have hkJ : kumSqf J.C = true := hk
  have hdJ : J.den ≠ 0 := hd
  have hlenJ : J.num.length ≤ J.C.n := length_red inp
  have hJJ : red J = J := red_red inp
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  have hTJ : superF J.C = some T := hT
  simp only [resZero3, resZero, Bool.and_eq_true] at h
  obtain ⟨⟨hQ, hU⟩, hI⟩ := h
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  rw [← gVal_red_of hT R (R.deg3 hk)]
  set R' := R.toRed
  have hQ' := (resPolyQ_iff (Ck := Ck) hdJ).1 hQ
  have hsplit : R'.gVal = g0Val R' + (R'.gVal - g0Val R') := by ring
  rw [hsplit, DPlace.res_add, res_g0_zero3 hkJ hdJ R' hQ' p, zero_add]
  obtain ⟨e, z, -, hres, hz⟩ := res_root3 hkJ hdJ hlenJ R' p
  rw [hres]
  rw [hJJ] at hz
  rcases hz with rfl | hz | hz
  · simp
  · rw [eq_zero_of_isMonoZ hU hz, mul_zero]
  · rw [eq_zero_of_isMonoZ hI hz, mul_zero]

/-- `resZero3_iff`'s backward direction, from a realization over `ℚ̄`. -/
theorem resZero3_iff_bwd (inp : AlgInput) (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0) {L : Type} [Field L]
    [Differential L] [Algebra (AlgebraicClosure ℚ) L] [CharZero L]
    (R0 : AlgReal (⟨inp.C, [], 1⟩ : AlgInput) (AlgebraicClosure ℚ) L)
    (hres : ∀ (R : AlgReal inp (AlgebraicClosure ℚ) L) (p : DPlace (AlgebraicClosure ℚ) L), p.res R.gVal = 0) :
    resZero3 inp = true := by
  classical
  set J := red inp with hJ
  have hkJ : kumSqf J.C = true := hk
  have hdJ : J.den ≠ 0 := hd
  have hlenJ : J.num.length ≤ J.C.n := length_red inp
  have hJJ : red J = J := red_red inp
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  have hTJ : superF J.C = some T := hT
  simp only [resZero3, resZero, Bool.and_eq_true]
  set R : AlgReal inp (AlgebraicClosure ℚ) L := AlgReal.recast (inp := ⟨inp.C, [], 1⟩) (inp' := inp) rfl R0
  set R' : AlgReal J (AlgebraicClosure ℚ) L := R.toRed
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  have hR'g : ∀ p : DPlace (AlgebraicClosure ℚ) L, p.res R'.gVal = 0 := fun p => by
    rw [gVal_red_of hT R (R.deg3 hk)]; exact hres R p
  obtain ⟨hQ, hU⟩ := roots_of_res_zero_of hTJ hsq (by omega) hdJ hlenJ hTJ R' (fK_irreducible3 R' hkJ)
    (R'.deg3 hkJ) hR'g
  refine ⟨⟨(resPolyQ_iff hdJ).2 hQ, (resPoly_iff_of hTJ hsq (by omega) hdJ).2 hU⟩, ?_⟩
  -- `R∞` a monomial: every `β(ζⁱu₀)` vanishes
  set n := inp.C.n with hn
  set g := Nat.gcd n T.natDegree with hg
  set e := n / g with he
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n T.natDegree)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  set β : List ℚ := (List.range g).map fun m => if m = 0 then 0 else
    infCoef n T ((upper (red inp)).num.getD (e * m) 0) (upper (red inp)).den m with hβ
  have hr : rInf (upper (red inp)) = charpolyU g T.leadingCoeff β := by
    show (match superF (upper (red inp)).C with
      | none => pX
      | some T => charpolyU (Nat.gcd (upper (red inp)).C.n T.natDegree) T.leadingCoeff
          ((List.range (Nat.gcd (upper (red inp)).C.n T.natDegree)).map fun m =>
            if m = 0 then 0 else infCoef (upper (red inp)).C.n T ((upper (red inp)).num.getD
              ((upper (red inp)).C.n / Nat.gcd (upper (red inp)).C.n T.natDegree * m) 0) (upper (red inp)).den m)) = _
    rw [show (upper (red inp)).C = inp.C from rfl, hT]
  rw [hr]
  haveI : NeZero (g : AlgebraicClosure ℚ) := ⟨by exact_mod_cast (show g ≠ 0 by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) g
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) T.leadingCoeff) hg1
  rw [isMonoZ_charpolyU_iff g hg1 T.leadingCoeff β hζ u₀ hu₀]
  intro i hi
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
  have hg0 := res_g0_zero3 hkJ hdJ R' hQ p
  have htot : p.res R'.gVal = p.res (R'.gVal - g0Val R') + p.res (g0Val R') := by
    rw [← DPlace.res_add, sub_add_cancel]
  rw [hR'g p, hres', hg0, add_zero] at htot
  have hE' : ((E' : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (show E' ≠ 0 by omega)
  exact (mul_eq_zero.1 htot.symm).resolve_left hE'

/-- **M3-S6 (M1-S13⁰ on K1).** The residue-free clause is decided by `resZero3`. -/
theorem resZero3_iff (inp : AlgInput) (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0) :
    resZero3 inp = true ↔ ResidueFree inp := ⟨fun h _ _ _ _ _ _ _ _ _ R p =>
    resZero3_iff_fwd inp hk hd h R p, fun hres => by
    obtain ⟨L, _, _, _, _, ⟨R0⟩⟩ := exists_algRealK1 inp.C hk
    exact resZero3_iff_bwd inp hk hd R0 (fun R p => hres _ L R p)⟩

end Risch.AlgC.M3

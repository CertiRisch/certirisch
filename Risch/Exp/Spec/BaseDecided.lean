import Risch.Exp.Spec.OracleNo

/-!
# P11a item (3): the base decides (`expLogDerivCore_base_decided`, revised in P11a status 4)

* `stripG_ne_none`: `stripG` never fails internally, at any `tp` (a passing gcd test and integer
  residues make `α − Dz₁/z₁` a polynomial; `model_strip_of_res`).
* `candG_base_ne_none`: at `ℚ(x)` with `η = Db ≠ 0`, Lemma 7.3.1's candidate is found: `η` has a
  polynomial part, or a pole of order `≥ 2` (`base_double_pole`), so `z = gcd(l, Dl)` is
  non-constant and `l·η mod z ≠ 0`.
* `expLogDerivCore_base_decided` (signed off, with `hb`).
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

section ModelB

variable {k : Type*} [Field k] [Differential k]

open WithZero

local notation "𝒟" η => Differential.implicitDeriv η
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- A normal `d`: every irreducible factor is normal and simple. -/
theorem normal_simple_of_isNormal {η D : k[X]} (hd : IsNormalPoly η D) {p : k[X]}
    (hp : Irreducible p) (hpD : p ∣ D) : ¬ p ∣ (𝒟 η) p ∧ ¬ p * p ∣ D := by
  constructor
  · intro hs
    obtain ⟨w, rfl⟩ := hpD
    apply hp.not_isUnit
    refine hd.isUnit_of_dvd' (dvd_mul_right p w) ?_
    rw [implicitDeriv_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hs _)
  · rintro ⟨w, rfl⟩
    apply hp.not_isUnit
    refine hd.isUnit_of_dvd' (dvd_mul_of_dvd_left (dvd_mul_right p p) w) ?_
    rw [implicitDeriv_mul, implicitDeriv_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right p p) _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)) _)

/-- **Rational resultant roots give the residues**: if the monic RT resultant divides a product of
`X − m` over `ℚ` (a power of it), then at every irreducible factor `p` of a normal `d` the residue
is one of the `m`. -/
theorem model_res_of_roots [CharZero k] (η A D : k[X]) (hd : IsNormalPoly η D)
    (Q : ℚ[X]) (hQ : C (monoRTResultant η A D).leadingCoeff⁻¹ * monoRTResultant η A D =
      Q.map (algebraMap ℚ k))
    (rts : List ℚ) (n : ℕ) (hQdvd : Q ∣ (rts.map fun m => X - C m).prod ^ n)
    (p : k[X]) (hp : Irreducible p) (hpD : p ∣ D) :
    ∃ m ∈ rts, p ∣ A - C (m : k) * (𝒟 η) D := by
  classical
  set K' := D.SplittingField
  have hs : (D.map (algebraMap k K')).Splits := SplittingField.splits D
  have hD0 : D ≠ 0 := hd.ne_zero
  have hinj : Function.Injective (algebraMap k K') := (algebraMap k K').injective
  have hqs : (p.map (algebraMap k K')).Splits :=
    hs.of_dvd ((Polynomial.map_ne_zero_iff hinj).mpr hD0) (Polynomial.map_dvd _ hpD)
  have hdeg : (p.map (algebraMap k K')).roots ≠ 0 := by
    intro h0
    have := hqs.natDegree_eq_card_roots
    rw [h0, Multiset.card_zero, natDegree_map] at this
    exact hp.not_isUnit (isUnit_iff_degree_eq_zero.mpr (degree_eq_natDegree hp.ne_zero ▸ by
      rw [this]; rfl))
  obtain ⟨β, hβp⟩ := Multiset.exists_mem_of_ne_zero hdeg
  rw [mem_roots_map_of_injective hinj hp.ne_zero] at hβp
  have hβd : β ∈ (D.map (algebraMap k K')).roots := by
    rw [mem_roots_map_of_injective hinj hD0]
    obtain ⟨w, rfl⟩ := hpD
    rw [eval₂_mul, hβp, zero_mul]
  have hroot : aeval β p = 0 := by rwa [aeval_def]
  have hDβ := aeval_deriv_ne_zero_of_root hd hβd
  set y0 := aeval β A / aeval β ((𝒟 η) D)
  have h1 : ((monoRTResultant η A D).map (algebraMap k K')).eval y0 = 0 := by
    rw [map_monoRTResultant η A D hs, eval_mul, eval_multiset_prod]
    refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero ?_)
    refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map_of_mem _ hβd, ?_⟩
    simp only [eval_sub, eval_C, eval_mul, eval_X, y0]
    rw [div_mul_cancel₀ _ hDβ, sub_self]
  set f : ℚ →+* K' := (algebraMap k K').comp (algebraMap ℚ k)
  have h2 : (Q.map f).eval y0 = 0 := by
    have := congrArg (fun P => (P.map (algebraMap k K')).eval y0) hQ
    simp only [Polynomial.map_mul, map_C, eval_mul, eval_C, h1, mul_zero,
      Polynomial.map_map] at this
    exact this.symm
  have h3 : ((rts.map fun m => X - C m).prod.map f).eval y0 = 0 := by
    obtain ⟨c, hc⟩ := hQdvd
    have := congrArg (fun P => (P.map f).eval y0) hc
    simp only [Polynomial.map_pow, Polynomial.map_mul, eval_pow, eval_mul, h2, zero_mul] at this
    exact pow_eq_zero_iff'.mp this |>.1
  rw [Polynomial.map_list_prod, eval_list_prod, List.prod_eq_zero_iff, List.map_map,
    List.map_map] at h3
  obtain ⟨m, hm, hv0⟩ := List.mem_map.mp h3
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X,
    eval_C] at hv0
  refine ⟨m, hm, ?_⟩
  have hfm : f m = algebraMap k K' (m : k) := by simp [f]
  have hAβ : aeval β (A - C (m : k) * (𝒟 η) D) = 0 := by
    rw [map_sub, map_mul, aeval_C, ← hfm, ← sub_eq_zero.mp hv0]
    rw [div_mul_cancel₀ _ hDβ, sub_self]
  have hint : IsIntegral k β := Algebra.IsIntegral.isIntegral β
  have hmin1 := minpoly.dvd k β hroot
  have hmin2 := minpoly.dvd k β hAβ
  exact ((minpoly.irreducible hint).dvd_symm hp hmin1).trans hmin2

open Risch.Exp.OracleSpec in
/-- **The log-derivative candidate removes every pole** (from a normal `d` and integer residues
among `rts`; no log-derivative hypothesis). -/
theorem model_strip_of_res [CharZero k] [DecidableEq k] (η N D : k[X]) (hD0 : D ≠ 0)
    (hnorm : IsNormalPoly η D) (rts : List ℚ) (hnd : rts.Nodup)
    (hres : ∀ p, Irreducible p → p ∣ D → ∃ e : ℤ, (e : ℚ) ∈ rts ∧ p ∣ N % D - C (e : k) * (𝒟 η) D) :
    ∃ P : k[X], ι N / ι D - (Δ η) (rts.map fun m => ι (gU η D (N % D) m) ^ m.num).prod /
        (rts.map fun m => ι (gU η D (N % D) m) ^ m.num).prod = ι P := by
  classical
  set A := N % D
  set u₁ := (rts.map fun m => ι (gU η D A m) ^ m.num).prod with hu₁def
  have hns := fun p (hp : Irreducible p) (hpD : p ∣ D) => normal_simple_of_isNormal hnorm hp hpD
  have hu₁ : u₁ ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨m, -, hm⟩ := List.mem_map.mp h0
    exact zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (gU_ne_zero η D A hD0 m)) hm
  refine ⟨_, eq_algebraMap_num_of_valuation_le_one fun p hp => ?_⟩
  have hνu₁ : valuationAt hp u₁ =
      (rts.map fun m => valuationAt hp (ι (gU η D A m)) ^ m.num).prod := by
    rw [hu₁def, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, map_zpow₀]
  by_cases hpD : p ∣ D
  · obtain ⟨hn, hsq⟩ := hns p hp hpD
    obtain ⟨w, hw⟩ := hpD
    have hpw : ¬ p ∣ w := fun ⟨y, hy⟩ => hsq ⟨y, by rw [hw, hy, mul_assoc]⟩
    obtain ⟨e, heR, hdvd⟩ := hres p hp ⟨w, hw⟩
    have hlog : valuationAt hp (ι N / ι D - (e : RatFunc k) * ((Δ η) (ι p) / ι p)) ≤ 1 := by
      have h0 := (valuation_sub_logDeriv_le_one_iff hp η A D w hw hpw (e : k)).mpr hdvd
      have hsplit : ι N / ι D = ι A / ι D + ι (N / D) := by
        have hD' : ι D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
        have hN : ι N = ι D * ι (N / D) + ι A := by
          rw [← map_mul, ← map_add, EuclideanDomain.div_add_mod]
        rw [hN]
        field_simp
        ring
      rw [map_intCast] at h0
      rw [hsplit, show ι A / ι D + ι (N / D) - (e : RatFunc k) * ((Δ η) (ι p) / ι p) =
        (ι A / ι D - (e : RatFunc k) * ((Δ η) (ι p) / ι p)) + ι (N / D) by ring]
      exact (Valuation.map_add _ _ _).trans (max_le h0 (valuation_algebraMap_le_one hp _))
    -- `p ∣ gU m` exactly for `m = e`
    have hiff : ∀ m : ℚ, p ∣ gU η D A m ↔ m = e := by
      intro m
      rw [dvd_gU_iff]
      constructor
      · rintro ⟨-, h1⟩
        by_contra hne
        have h2 : p ∣ C ((e : k) - (m : k)) * (𝒟 η) D := by
          have := dvd_sub h1 hdvd
          rw [show A - C (m : k) * (𝒟 η) D - (A - C (e : k) * (𝒟 η) D) =
            C ((e : k) - (m : k)) * (𝒟 η) D by rw [C_sub]; ring] at this
          exact this
        have hne' : (e : k) - (m : k) ≠ 0 := by
          rw [sub_ne_zero]
          intro h
          apply hne
          apply Rat.cast_injective (α := k)
          rw [← h, Rat.cast_intCast]
        have hu' : IsUnit (C ((e : k) - (m : k))) := isUnit_C.mpr (IsUnit.mk0 _ hne')
        exact hp.not_isUnit (hnorm.isUnit_of_dvd' ⟨w, hw⟩ ((hu'.dvd_mul_left).mp h2))
      · rintro rfl
        exact ⟨⟨w, hw⟩, by rw [Rat.cast_intCast]; exact hdvd⟩
    have hν₁ : valuationAt hp u₁ = exp (-e) := by
      rw [hνu₁]
      have : (rts.map fun m => valuationAt hp (ι (gU η D A m)) ^ m.num) =
          rts.map fun m => if m = (e : ℚ) then exp (-1 : ℤ) ^ m.num else 1 := by
        refine List.map_congr_left fun m _ => ?_
        by_cases hm : m = (e : ℚ)
        · rw [val_gU_of_dvd η D A hp (hw ▸ hsq) m ((hiff m).mpr hm), if_pos hm]
        · rw [(valuation_algebraMap_eq_one_iff hp _).mpr (fun h => hm ((hiff m).mp h)),
            if_neg hm, one_zpow]
      rw [this, ← List.prod_toFinset _ hnd, Finset.prod_ite_eq', if_pos (List.mem_toFinset.mpr heR),
        Rat.num_intCast, ← exp_zsmul, smul_eq_mul, mul_neg_one]
    have hlog₁ := valuation_logDeriv_sub_le_one hp η hu₁ hν₁
    rw [show ι N / ι D - (Δ η) u₁ / u₁ =
      (ι N / ι D - (e : RatFunc k) * ((Δ η) (ι p) / ι p)) -
        ((Δ η) u₁ / u₁ - (e : RatFunc k) * ((Δ η) (ι p) / ι p)) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hlog hlog₁)
  · have hν₁ : valuationAt hp u₁ = exp (-(0 : ℤ)) := by
      rw [hνu₁, neg_zero, exp_zero]
      refine List.prod_eq_one fun v hv => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hv
      rw [(valuation_algebraMap_eq_one_iff hp _).mpr (fun h => hpD (h.trans (gU_dvd η D A m))),
        one_zpow]
    have hlog₁ := valuation_logDeriv_sub_le_one hp η hu₁ hν₁
    rw [Int.cast_zero, zero_mul, sub_zero] at hlog₁
    have hx1 : valuationAt hp (ι N / ι D) ≤ 1 := by
      rw [map_div₀, (valuation_algebraMap_eq_one_iff hp D).mpr hpD, div_one]
      exact valuation_algebraMap_le_one hp N
    exact (Valuation.map_sub _ _ _).trans (max_le hx1 hlog₁)

end ModelB

section GenericB

open Risch.Exp.OracleSpec CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

/-- A constant `gcdU` means coprime. -/
lemma isCoprime_of_gcdU_natDegree {d B : Poly K} (hd : d ≠ 0)
    (h : (CPolynomial.gcdU d B).natDegree = 0) :
    IsCoprime (CPolynomial.toPoly d) (CPolynomial.toPoly B) := by
  classical
  set g := EuclideanDomain.gcd (CPolynomial.toPoly d) (CPolynomial.toPoly B) with hg
  have hT : CPolynomial.toPoly (CPolynomial.gcdU d B) = normalize g := by
    rw [CPolynomial.gcdU_eq, CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]
  have hd' : CPolynomial.toPoly d ≠ 0 := (CPolynomial.toPoly_eq_zero_iff _).not.mpr hd
  have hg0 : g ≠ 0 := fun h0 => hd' (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hng0 : normalize g ≠ 0 := by rwa [Ne, normalize_eq_zero]
  rw [CPolynomial.natDegree_toPoly, hT] at h
  have hu : IsUnit (normalize g) := by
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h
    rw [← hc] at hng0 ⊢
    exact isUnit_C.mpr (IsUnit.mk0 c (fun h0 => hng0 (by rw [h0, C_0])))
  obtain ⟨u, hu'⟩ := ((normalize_associated g).isUnit hu)
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA (CPolynomial.toPoly d) (CPolynomial.toPoly B),
    ↑u⁻¹ * EuclideanDomain.gcdB (CPolynomial.toPoly d) (CPolynomial.toPoly B), ?_⟩
  have hb := EuclideanDomain.gcd_eq_gcd_ab (CPolynomial.toPoly d) (CPolynomial.toPoly B)
  rw [← hg, ← hu'] at hb
  calc _ = ↑u⁻¹ * (CPolynomial.toPoly d * EuclideanDomain.gcdA _ _ +
        CPolynomial.toPoly B * EuclideanDomain.gcdB _ _) := by ring
    _ = 1 := by rw [← hb, Units.inv_mul]

/-- A polynomial with `natDegree`-many distinct listed roots is their product. -/
lemma eq_C_mul_prod_of_roots (P : ℚ[X]) (hP0 : P ≠ 0) (rts : List ℚ) (hnd : rts.Nodup)
    (hr : ∀ m ∈ rts, P.eval m = 0) (hl : rts.length = P.natDegree) :
    P = C P.leadingCoeff * (rts.map fun m => X - C m).prod := by
  have hle : (rts : Multiset ℚ) ≤ P.roots :=
    (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd)).mpr fun m hm =>
      (mem_roots hP0).mpr (hr m hm)
  have heq : (rts : Multiset ℚ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [Multiset.coe_card, hl]; exact card_roots' P)
  have hc : P.roots.card = P.natDegree := by rw [← heq, Multiset.coe_card, hl]
  have := C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  rw [← heq, Multiset.map_coe, Multiset.prod_coe] at this
  exact this.symm

/-- **`stripG` never fails internally** (any `tp`): its answer is `some _`. -/
theorem stripG_ne_none (hL : ToRatLawful K) (tp : Poly K) (α : Frac K) : stripG tp α ≠ none := by
  classical
  rw [Option.ne_none_iff_exists']
  set η := CPolynomial.toPoly tp
  set N := CPolynomial.toPoly α.1.num
  set D := CPolynomial.toPoly α.1.den
  have hcop : IsCoprime N D := isCoprime_num_den α
  have hmon : D.Monic := monic_den α
  have hD0 : D ≠ 0 := hmon.ne_zero
  have hDd : CPolynomial.toPoly (Poly.polyDM tp α.1.den) = (Differential.implicitDeriv η) D :=
    Poly.toPoly_polyDM _ _
  unfold stripG
  dsimp only
  by_cases hg : 0 < (CPolynomial.gcdU α.1.den (Poly.polyDM tp α.1.den)).natDegree
  · rw [if_pos hg]; exact ⟨none, rfl⟩
  rw [if_neg hg]
  have hnorm : IsNormalPoly η D := by
    have := isCoprime_of_gcdU_natDegree α.1.den_ne_zero (Nat.eq_zero_of_not_pos hg)
    rw [hDd] at this; exact this
  by_cases hdeg : α.1.den.natDegree = 0
  · rw [if_pos hdeg]
    have hD1 : D = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon
      (by rw [← CPolynomial.natDegree_toPoly]; exact hdeg)
    obtain ⟨w, hw⟩ := tail_isSome tp α 1 (asPoly_isSome (P := N) (by
      rw [Derivation.map_one_eq_zero, zero_div, sub_zero, toRF_eq_div]
      change ι N / ι D = ι N
      rw [hD1, map_one, div_one]))
    exact ⟨some w, hw⟩
  rw [if_neg hdeg]
  set A := N % D with hAdef
  have hA : CPolynomial.toPoly (CPolynomial.modU α.1.num α.1.den) = A :=
    CPolynomial.modU_toPoly _ _ α.1.den_ne_zero
  have hR : CPolynomial.toPoly (rtResultantF (CPolynomial.modU α.1.num α.1.den)
      (Poly.polyDM tp α.1.den) α.1.den) = monoRTResultant η A D := by
    rw [rtResultantF_eq, toPoly_rtResultantM' η _ _ _ hDd, hA]
  have hcopA : IsCoprime A D := by
    have : A = N + D * (-(N / D)) := by
      rw [hAdef, EuclideanDomain.mod_eq_sub_mul_div]; ring
    rw [this]; exact hcop.add_mul_left_left _
  rcases hRm : readMonic (rtResultantF (CPolynomial.modU α.1.num α.1.den)
      (Poly.polyDM tp α.1.den) α.1.den) with _ | Rm
  · exact ⟨none, rfl⟩
  dsimp only
  set rts := (if (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree then
        Poly.fastRationalRoots (sqfreeQ Rm) else Poly.rationalRoots (sqfreeQ Rm)) with hrts
  by_cases hbad : rts.length ≠ (sqfreeQ Rm).natDegree ∨ rts.any (fun m => m.den ≠ 1) = true
  · rw [if_pos hbad]; exact ⟨none, rfl⟩
  rw [if_neg hbad]
  rw [not_or, not_not, Bool.not_eq_true, List.any_eq_false] at hbad
  obtain ⟨hlen, hden⟩ := hbad
  have hden' : ∀ m ∈ rts, m.den = 1 := fun m hm => by simpa using hden m hm
  -- the monic resultant over `ℚ`
  have hQ : C (monoRTResultant η A D).leadingCoeff⁻¹ * monoRTResultant η A D =
      (CPolynomial.toPoly Rm).map (algebraMap ℚ K) := by
    have h1 := congrArg CPolynomial.toPoly (readMonic_spec hL.1 _ Rm hRm)
    rw [toPoly_toK, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
      show (Rat.castHom K : ℚ →+* K) = algebraMap ℚ K from RingHom.ext_rat _ _,
      CPolynomial.leadingCoeff_toPoly, hR] at h1
    exact h1.symm
  have hRm0 : Rm ≠ 0 := by
    rintro rfl
    rw [CPolynomial.toPoly_zero, Polynomial.map_zero] at hQ
    rcases mul_eq_zero.mp hQ with h | h
    · exact (leadingCoeff_ne_zero.mpr (monoRTResultant_ne_zero η hcopA))
        (inv_eq_zero.mp (C_eq_zero.mp h))
    · exact monoRTResultant_ne_zero η hcopA h
  obtain ⟨hsq, -, -, -, hpow⟩ := sqfreeQ_spec Rm hRm0
  have hP0 : CPolynomial.toPoly (sqfreeQ Rm) ≠ 0 := hsq.ne_zero
  have hroots : rts.Nodup ∧ ∀ m ∈ rts, (CPolynomial.toPoly (sqfreeQ Rm)).eval m = 0 := by
    by_cases hf : (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree
    · rw [hrts, if_pos hf]
      exact ⟨Poly.nodup_fastRationalRoots (sqfreeQ Rm), fun m h => Poly.mem_fastRationalRoots h⟩
    · rw [hrts, if_neg hf]
      exact ⟨List.nodup_dedup _, fun m h => Poly.mem_rationalRoots h⟩
  have hfac := eq_C_mul_prod_of_roots _ hP0 rts hroots.1 hroots.2
    (by rw [hlen, CPolynomial.natDegree_toPoly])
  have hQdvd : CPolynomial.toPoly Rm ∣ (rts.map fun m => X - C m).prod ^ Rm.natDegree := by
    have hlc : IsUnit (C (CPolynomial.toPoly (sqfreeQ Rm)).leadingCoeff ^ Rm.natDegree) :=
      (isUnit_C.mpr (IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr hP0))).pow _
    rw [hfac, mul_pow] at hpow
    exact hlc.dvd_mul_left.mp hpow
  have hres : ∀ p, Irreducible p → p ∣ D →
      ∃ e : ℤ, (e : ℚ) ∈ rts ∧ p ∣ A - C (e : K) * (Differential.implicitDeriv η) D := by
    intro p hp hpD
    obtain ⟨m, hm, hdvd⟩ := model_res_of_roots η A D hnorm _ hQ rts _ hQdvd p hp hpD
    have hmz : ((m.num : ℤ) : ℚ) = m := Rat.coe_int_num_of_den_eq_one (hden' m hm)
    refine ⟨m.num, by rw [hmz]; exact hm, ?_⟩
    rwa [show ((m.num : ℤ) : K) = ((m : ℚ) : K) by rw [← hmz, Rat.cast_intCast, hmz]]
  have hG : ∀ m : ℚ, CPolynomial.toPoly (CPolynomial.gcdU α.1.den
      (CPolynomial.modU α.1.num α.1.den - CPolynomial.C (m : K) * Poly.polyDM tp α.1.den)) =
      gU η D A m := fun m => by
    rw [CPolynomial.gcdU_eq, CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, CPolynomial.toPoly_sub,
      CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hA, hDd]
    rfl
  obtain ⟨P, hP⟩ := model_strip_of_res η N D hD0 hnorm rts hroots.1 hres
  obtain ⟨w, hw⟩ := tail_isSome tp α (rts.foldl (fun acc (m : ℚ) => acc * ofP (CPolynomial.gcdU
    α.1.den (CPolynomial.modU α.1.num α.1.den - CPolynomial.C (m : K) * Poly.polyDM tp α.1.den))
      ^ m.num) 1) (asPoly_isSome (P := P) (by
    rw [Frac.toRF_sub, Frac.toRF_div, toRF_deriv, toRF_foldl, Frac.toRF_one, one_mul, toRF_eq_div]
    simp only [hG]
    exact hP))
  exact ⟨some w, hw⟩

end GenericB

section BaseB

open Risch.Exp.OracleSpec CompPoly WithZero

local notation "ι" => algebraMap ℚ[X] (RatFunc ℚ)

/-- At `ℚ(x)`, a proper nonzero derivative `Dy` has a pole of order `≥ 2`. -/
lemma base_double_pole (y : RatFunc ℚ) :
    letI : Differential ℚ := ⟨0⟩
    GD.Proper (monomialDerivation (ι 1) y) → monomialDerivation (ι 1) y ≠ 0 →
      ∃ (p : ℚ[X]) (hp : Irreducible p) (s : ℤ), 2 ≤ s ∧
        valuationAt hp (monomialDerivation (ι 1) y) = exp s := by
  letI : Differential ℚ := ⟨0⟩
  intro hpr h0
  by_cases hall : ∀ (p : ℚ[X]) (hp : Irreducible p), valuationAt hp y ≤ 1
  · exfalso
    have hy := eq_algebraMap_num_of_valuation_le_one hall
    rw [hy, monomialDerivation_algebraMap_eq_implicitDeriv] at hpr h0
    exact h0 (by rw [GD.eq_zero_of_proper_poly hpr, map_zero])
  push_neg at hall
  obtain ⟨p, hp, hlt⟩ := hall
  have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hlt; exact absurd hlt (not_lt.mpr zero_le_one)
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hp hy0
  rw [he, ← exp_zero, exp_lt_exp] at hlt
  have hn : ¬ p ∣ Differential.implicitDeriv (1 : ℚ[X]) p := fun h => by
    rw [Risch.Rde.implicitDeriv_of_isDdt ⟨rfl, fun c => rfl⟩] at h
    have hdeg : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible hp)
    have hd0 : Polynomial.derivative p ≠ 0 := by
      intro h0
      rw [Polynomial.derivative_eq_zero.mp h0] at hdeg
      exact lt_irrefl 0 hdeg
    have := Polynomial.natDegree_le_of_dvd h hd0
    have := Polynomial.natDegree_derivative_lt (p := p) hdeg.ne'
    omega
  have hr : (((-e - 1).toNat : ℕ) : ℤ) + 1 = -e := by omega
  have hx : valuationAt hp y = exp ((((-e - 1).toNat : ℕ) : ℤ) + 1) := by rw [hr, he]
  refine ⟨p, hp, _, by omega, valuation_deriv_of_pole hp 1 hn hx⟩

/-- At `ℚ(x)` no irreducible divides its derivative. -/
lemma base_normal (p : ℚ[X]) (hp : Irreducible p) :
    letI : Differential ℚ := ⟨0⟩
    ¬ p ∣ Differential.implicitDeriv (1 : ℚ[X]) p := by
  letI : Differential ℚ := ⟨0⟩
  intro h
  rw [Risch.Rde.implicitDeriv_of_isDdt ⟨rfl, fun c => rfl⟩] at h
  have hdeg : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hp)
  have hd0 : Polynomial.derivative p ≠ 0 := by
    intro h0
    rw [Polynomial.derivative_eq_zero.mp h0] at hdeg
    exact lt_irrefl 0 hdeg
  have := Polynomial.natDegree_le_of_dvd h hd0
  have := Polynomial.natDegree_derivative_lt (p := p) hdeg.ne'
  omega

/-- **At `ℚ(x)` the candidate never fails** when `η = Db ≠ 0`. -/
theorem candG_base_ne_none (η α : Frac ℚ) :
    letI : Differential ℚ := ⟨0⟩
    (∃ b : Frac ℚ, η = Frac.derivation (CPolynomial.C 1) b) → η ≠ 0 →
      candG true false (CPolynomial.C 1) η α ≠ none := by
  letI : Differential ℚ := ⟨0⟩
  rintro ⟨b, hb⟩ hη0
  dsimp only [candG]
  set p := CPolynomial.divR α.1.num α.1.den with hp
  set q := CPolynomial.divR η.1.num η.1.den with hq
  by_cases hb1 : (true = true ∧ q ≠ 0) ∨ 0 < q.natDegree
  · rw [if_pos hb1]; split_ifs <;> simp
  rw [if_neg hb1]
  by_cases hb2 : (true = true ∧ p ≠ 0) ∨ 0 < p.natDegree
  · rw [if_pos hb2]; simp
  rw [if_neg hb2]
  have hq0 : q = 0 := by by_contra h; exact hb1 (Or.inl ⟨rfl, h⟩)
  -- the model
  set y := Frac.toRF b
  have hηy : Frac.toRF η = monomialDerivation (ι 1) y := by
    rw [hb, toRF_deriv, CPolynomial.C_toPoly, map_one]
  have hpr : GD.Proper (Frac.toRF η) := by
    have := GD.isPP_frac η
    rw [← hq, hq0, CPolynomial.toPoly_zero] at this
    simpa [GD.IsPP] using this
  have hη0' : Frac.toRF η ≠ 0 := fun h => hη0 (Frac.toRF_injective (h.trans Frac.toRF_zero.symm))
  obtain ⟨P, hP, s, hs2, hνη⟩ := base_double_pole y (hηy ▸ hpr) (hηy ▸ hη0')
  rw [← hηy] at hνη
  -- the third branch
  simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
  set l := lcmX α.1.den η.1.den with hl
  set ln := CPolynomial.divR l 1 with hln
  set z := CPolynomial.gcdU ln (Poly.polyDM (CPolynomial.C 1) ln) with hz
  set L : ℚ[X] := CPolynomial.toPoly l with hLdef
  have hl0 : l ≠ 0 := (lcmX_spec _ _).2.2 α.1.den_ne_zero η.1.den_ne_zero
  have hL0 : L ≠ 0 := (CPolynomial.toPoly_eq_zero_iff _).not.mpr hl0
  have hlnL : CPolynomial.toPoly ln = L := by
    rw [hln, toPoly_divR, CPolynomial.toPoly_one, EuclideanDomain.div_one]
  set g := EuclideanDomain.gcd L (Differential.implicitDeriv (1 : ℚ[X]) L) with hg
  have hzG : CPolynomial.toPoly z = normalize g := by
    rw [hz, CPolynomial.gcdU_eq, CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, Poly.toPoly_polyDM,
      hlnL, CPolynomial.C_toPoly, map_one]
  have hg0 : g ≠ 0 := fun h0 => hL0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hG0 : CPolynomial.toPoly z ≠ 0 := by rw [hzG, Ne, normalize_eq_zero]; exact hg0
  have hz0 : z ≠ 0 := fun h => hG0 (by rw [h, CPolynomial.toPoly_zero])
  -- valuations at `P`
  set ν := valuationAt hP
  have hι : ∀ {Q : ℚ[X]}, Q ≠ 0 → ι Q ≠ 0 := fun h => RatFunc.algebraMap_ne_zero h
  obtain ⟨j, hj⟩ := exists_valuation_eq_exp hP (hι hL0)
  have hn : ¬ P ∣ Differential.implicitDeriv (1 : ℚ[X]) P := base_normal P hP
  have hnorm : IsNormalPoly (1 : ℚ[X]) P := (Irreducible.coprime_iff_not_dvd hP).mpr hn
  -- the polynomial `l·η`
  have hlη : ∃ lw, asPoly (ofP l * η) = some lw := by
    obtain ⟨c, hc⟩ := (lcmX_spec α.1.den η.1.den).2.1
    refine Option.isSome_iff_exists.mp (asPoly_isSome (P := c * CPolynomial.toPoly η.1.num) ?_)
    rw [Frac.toRF_mul, Risch.Run.toRF_ofP, toRF_eq_div, hc, map_mul, map_mul]
    have : ι (CPolynomial.toPoly η.1.den) ≠ 0 := hι (GD.den_toPoly_ne_zero η)
    field_simp
  have hlα : ∃ lu, asPoly (ofP l * α) = some lu := by
    obtain ⟨c, hc⟩ := (lcmX_spec α.1.den η.1.den).1
    refine Option.isSome_iff_exists.mp (asPoly_isSome (P := c * CPolynomial.toPoly α.1.num) ?_)
    rw [Frac.toRF_mul, Risch.Run.toRF_ofP, toRF_eq_div, hc, map_mul, map_mul]
    have : ι (CPolynomial.toPoly α.1.den) ≠ 0 := hι (GD.den_toPoly_ne_zero α)
    field_simp
  obtain ⟨lw, hlw⟩ := hlη
  obtain ⟨lu, hlu⟩ := hlα
  have hLW : ι (CPolynomial.toPoly lw) = ι L * Frac.toRF η := by
    rw [← GD.toRF_of_asPoly hlw, Frac.toRF_mul, Risch.Run.toRF_ofP]
  have hνlw : ν (ι (CPolynomial.toPoly lw)) = exp (-j + s) := by
    rw [hLW, map_mul, hj, hνη, ← exp_add]
  have hjs : s ≤ j := by
    have := valuation_algebraMap_le_one hP (CPolynomial.toPoly lw)
    rw [hνlw, ← exp_zero, exp_le_exp] at this
    omega
  have hDL := Risch.Rde.valuation_implicitDeriv_poly hP hnorm hL0 hj (by omega)
  have hνG : ν (ι (CPolynomial.toPoly z)) ≤ exp (-(j - 1)) := by
    rw [hzG]
    refine (GD.val_le_of_dvd hP (normalize_associated g).symm.dvd).trans ?_
    rw [hg, EuclideanDomain.gcd_eq_gcd_ab, map_add, map_mul, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, hj]
      refine (mul_le_of_le_one_right' (valuation_algebraMap_le_one hP _)).trans ?_
      rw [exp_le_exp]; omega
    · rw [map_mul, hDL]
      exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hP _)
  have hzdeg : ¬ z.natDegree = 0 := by
    intro h0
    rw [CPolynomial.natDegree_toPoly] at h0
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
    have hc0 : c ≠ 0 := fun h => hG0 (by rw [← hc, h, C_0])
    have h1 : ν (ι (CPolynomial.toPoly z)) = 1 := by
      rw [← hc]
      exact (valuation_algebraMap_eq_one_iff hP _).mpr fun hd =>
        hP.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr (IsUnit.mk0 c hc0)))
    rw [h1, ← exp_zero, exp_le_exp] at hνG
    omega
  rw [if_neg hzdeg, hlu, hlw]
  dsimp only
  rcases hF : List.find? (fun i => decide ((CPolynomial.modU lw z).coeff i ≠ 0))
      (List.range z.natDegree) with _ | i
  · exfalso
    have hall := List.find?_eq_none.mp hF
    have hr0 : CPolynomial.toPoly lw % CPolynomial.toPoly z = 0 := by
      ext i
      rw [coeff_zero]
      by_cases hi : i < (CPolynomial.toPoly z).natDegree
      · have := hall i (List.mem_range.mpr (by rwa [CPolynomial.natDegree_toPoly]))
        simp only [decide_eq_true_eq, not_not] at this
        rwa [CPolynomial.coeff_toPoly, CPolynomial.modU_toPoly _ _ hz0] at this
      · apply coeff_eq_zero_of_degree_lt
        refine (degree_mod_lt _ hG0).trans_le ?_
        rw [degree_eq_natDegree hG0]
        exact_mod_cast not_lt.mp hi
    have hdv := EuclideanDomain.mod_eq_zero.mp hr0
    have := (GD.val_le_of_dvd hP hdv).trans hνG
    rw [hνlw, exp_le_exp] at this
    omega
  · dsimp only
    split_ifs <;> simp

end BaseB

/-! ## B: the base decides (revised, P11a status 4) -/

theorem expLogDerivCore_base_decided (η α : Lvl 0)
    (hη : letI : Differential (Lvl 0) := ⟨Tower.base.D⟩; ¬ IsLogDerivRadical η)
    (hb : ∃ b : Lvl 0, η = Tower.base.D b) :
    expLogDerivCore Tower.base η α ≠ .undecided := by
  letI : Differential ℚ := ⟨0⟩
  have hη0 : η ≠ 0 := by
    rintro rfl
    apply hη
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp [Differential.logDeriv]⟩
  have hc := candG_base_ne_none (ofL0 η) (ofL0 α) (by obtain ⟨b, hb⟩ := hb; exact ⟨b, hb⟩) hη0
  have hlog : ∀ β : Lvl 0, logDerivO Tower.base β ≠ none := by
    intro β
    have hs := stripG_ne_none OracleSpec.ratLawful (CompPoly.CPolynomial.C 1) (ofL0 β)
    have e : strip0 β = stripG (CompPoly.CPolynomial.C 1) (ofL0 β) := by unfold strip0; rfl
    simp only [logDerivO, e]
    rcases h : stripG (CompPoly.CPolynomial.C 1) (ofL0 β) with _ | _ | ⟨z₁, r⟩
    · exact absurd h hs
    · simp
    · obtain ⟨hz₁, hr⟩ := OracleSpec.stripG_some _ h
      dsimp only
      split_ifs with hr0 hcond
      · simp
      · simp
      · exfalso
        apply hcond
        refine ⟨hz₁, ?_⟩
        rw [not_not.mp hr0, OracleSpec.ofP_zero', sub_eq_zero] at hr
        exact hr
  simp only [expLogDerivCore]
  split_ifs with h0
  · simp
  rcases hcg : candG true false (CompPoly.CPolynomial.C 1) (ofL0 η) (ofL0 α) with _ | _ | M
  · exact absurd hcg hc
  · simp
  · simp only
    rcases hl : logDerivO Tower.base (α - (M : Lvl 0) * η) with _ | ⟨w | _⟩
    · exact absurd hl (hlog _)
    · simp
    · simp

end Risch.Exp



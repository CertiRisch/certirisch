import Risch.AlgC.M1.ResZeroIff
import Risch.Fac.FactorQ

/-!
# ADR 0054 stage M1e: M1-S13 `resRational_iff`

On `J = red inp`, as for M1-S13⁰ (`ResZeroIff`): at a finite place through `(α, β)` the residue of
`g` is `e·(A₀(α)/D₀′(α) + G(α, β)/D′(α))` (each term only at a root). At a place over `∞` the `yᵏ`
terms (`k ≥ 1`) have none, and the rational part's residue is `−e·A₀[d−1]/lc D₀`, rational
(`res_inf_frac`). The residue polynomials are products over these values (`rtResultantMath_map`,
`rMath_map`), so all their roots are rational iff every `factorQ` factor is linear
(`factorQ_linear_iff`). Averaging over the `n` roots of `Yⁿ = T(α)` separates the two parts.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Polynomial Laurent CompPoly
open scoped Differential Risch

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "tp" => CPolynomial.toPoly
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-! ## The rational part at infinity -/

section AtInf
variable {inp : AlgInput} (R : AlgReal inp Ck L)

lemma _root_.Risch.AlgC.AlgReal.deriv_aeval_Ck (q : Ck[X]) : (aeval R.x q)′ = aeval R.x (derivative q) := by
  induction q using Polynomial.induction_on with
  | C c => rw [aeval_C, R.const, derivative_C, map_zero]
  | add a b ha hb => rw [map_add, Derivation.map_add, ha, hb, derivative_add, map_add]
  | monomial k c _ =>
    simp only [map_mul, map_pow, aeval_C, aeval_X, Derivation.leibniz, Derivation.leibniz_pow, R.const,
      R.x_deriv, derivative_C_mul_X_pow, map_natCast, smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero, mul_one]
    ring

/-- **The residue of `A/D` at a place over `∞`** (`deg A < deg D`): `−e·A[d−1]/lc D`. -/
lemma res_inf_frac (p : DPlace Ck L) {e : ℤ} (he : 0 < e) (hx : (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ))
    (A D : Ck[X]) (hD : D ≠ 0) (hAD : A.natDegree < D.natDegree) :
    p.res (R.ψ (ι A) / R.ψ (ι D)) = -(e : Ck) * A.coeff (D.natDegree - 1) / D.leadingCoeff := by
  classical
  set d := D.natDegree with hd
  have hd1 : 1 ≤ d := by omega
  set s := p.φ R.x with hsdef
  have hlc : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hD
  have hd0 : (d : Ck) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  set c : Ck := A.coeff (d - 1) / ((d : Ck) * D.leadingCoeff) with hc
  set A1 := A - Polynomial.C c * derivative D with hA1
  have hDd : (derivative D).coeff (d - 1) = (d : Ck) * D.leadingCoeff := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd1, mul_comm, Polynomial.leadingCoeff, ← hd]
    congr 1; exact_mod_cast Nat.sub_add_cancel hd1
  have hA1deg : ∀ j, d - 1 ≤ j → A1.coeff j = 0 := by
    intro j hj
    rw [hA1, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hDd, hc]; field_simp; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt
        ((natDegree_derivative_le D).trans_lt (by omega)), mul_zero, sub_zero]
  have hψ : ∀ q : Ck[X], R.ψ (ι q) = aeval R.x q := R.ψ_algebraMap
  have hφψ : ∀ q : Ck[X], p.φ (aeval R.x q) = aeval s q := fun q => DPlace.φ_aeval p _ _
  have hD0 : aeval R.x D ≠ 0 := R.aeval_x_ne_zero_Ck hD
  have hsplit : R.ψ (ι A) / R.ψ (ι D) = algebraMap Ck L c * ((aeval R.x D)′ / aeval R.x D) +
      aeval R.x A1 / aeval R.x D := by
    rw [hψ, hψ, R.deriv_aeval_Ck, hA1, map_sub, map_mul, aeval_C]
    field_simp; ring
  rw [hsplit, DPlace.res_add, DPlace.res_const_mul, DPlace.res_logDeriv p hD0]
  have hord : ((p.φ (aeval R.x D)).order : Ck) = -(e : Ck) * d := by
    rw [hφψ]
    have h1 := orderTop_aeval_neg he hx hD
    have hne : aeval s D ≠ 0 := by intro h0; rw [h0, HahnSeries.orderTop_zero] at h1; exact WithTop.top_ne_coe h1
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, WithTop.coe_inj] at h1
    rw [h1]; push_cast; ring
  have hres1 : p.res (aeval R.x A1 / aeval R.x D) = 0 := by
    by_cases hA10 : A1 = 0
    · rw [hA10, map_zero, zero_div, DPlace.res, map_zero, zero_mul]; rfl
    have hA1d : A1.natDegree + 2 ≤ d := by
      have : A1.natDegree < d - 1 := by
        by_contra hge; rw [not_lt] at hge
        exact hA10 (Polynomial.leadingCoeff_eq_zero.1 (hA1deg _ hge))
      omega
    have hinvo : ∀ {z : LaurentSeries Ck} {o : ℤ}, z.orderTop = (o : WithTop ℤ) →
        (z⁻¹).orderTop = ((-o : ℤ) : WithTop ℤ) := by
      intro z o hz
      have hz0 : z ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hz; exact WithTop.top_ne_coe hz
      have h1 := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hz0)
      rw [HahnSeries.orderTop_mul, hz, HahnSeries.orderTop_one] at h1
      cases h : (z⁻¹).orderTop with
      | top => rw [h] at h1; simp at h1
      | coe a => rw [h, ← WithTop.coe_add] at h1; congr 1; have := WithTop.coe_injective h1; omega
    have hw : p.w = ld s := by
      have := p.deriv R.x; rw [R.x_deriv, map_one, one_mul] at this; exact this.symm
    have hwo : p.w.orderTop = ((-e - 1 : ℤ) : WithTop ℤ) := by rw [hw]; exact orderTop_ld hx (by omega)
    have htot : (0 : WithTop ℤ) ≤ (p.φ (aeval R.x A1 / aeval R.x D) * p.w).orderTop := by
      rw [map_div₀, hφψ, hφψ, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
        orderTop_aeval_neg he hx hA10, hinvo (orderTop_aeval_neg he hx hD), hwo, ← WithTop.coe_add,
        ← WithTop.coe_add, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
      have : ((A1.natDegree : ℤ) + 2) ≤ d := by exact_mod_cast hA1d
      nlinarith
    rw [DPlace.res, Laurent.res]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (show (-1 : ℤ) < 0 by norm_num)) htot)
  rw [hres1, add_zero, hord, hc]
  field_simp

end AtInf

/-! ## Linear factors and rational roots -/

/-- **Every `factorQ` factor is linear iff every root (in `Ck`) is rational.** -/
lemma factorQ_linear_iff (P : PQ) (hP : P ≠ 0) :
    (factorQ P).all (fun fe => fe.1.natDegree == 1) = true ↔
      ∀ z ∈ (mC (tp P)).roots, z ∈ Set.range (algebraMap ℚ Ck) := by
  classical
  obtain ⟨hexp, -, hmem⟩ := factorQ_spec P hP
  set L := factorQ P with hL
  have hlc : P.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]
    exact leadingCoeff_ne_zero.2 (fun h => hP (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm)))
  have hprod : tp P = Polynomial.C P.leadingCoeff * (L.map fun qe => tp qe.1 ^ qe.2).prod := by
    conv_lhs => rw [← hexp]
    rw [expandF, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Risch.Poly.toPoly_list_prod, List.map_map]
    exact congrArg _ (congrArg List.prod (List.map_congr_left fun qe _ => CPolynomial.toPoly_pow _ _))
  have hP0 : mC (tp P) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2
      (fun h => hP (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm)))
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro hlin z hz
    rw [mem_roots hP0, IsRoot, hprod, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C,
      Polynomial.map_list_prod, eval_list_prod, List.map_map, List.map_map] at hz
    have hz' := (mul_eq_zero.1 hz).resolve_left ((algebraMap ℚ Ck).injective.ne hlc |>.trans_eq (map_zero _) |> fun h => by
      simpa using h)
    obtain ⟨y, hy, hy0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 hz')
    obtain ⟨hy1, -, -⟩ := hmem y hy
    have hm : (tp y.1).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hy1
    have hd1 : (tp y.1).natDegree = 1 := by rw [← CPolynomial.natDegree_toPoly]; exact hlin y hy
    simp only [Function.comp_apply, Polynomial.map_pow, eval_pow] at hy0
    have h0 := pow_eq_zero_iff (n := y.2) (by have := (hmem y hy).2.2; omega) |>.1 hy0
    rw [hm.eq_X_add_C hd1, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C] at h0
    exact ⟨-(tp y.1).coeff 0, by rw [map_neg]; linear_combination -h0⟩
  · intro hroots qe hqe
    obtain ⟨-, hirr, he⟩ := hmem qe hqe
    have hdeg : (mC (tp qe.1)).degree ≠ 0 := by
      rw [degree_map, degree_eq_natDegree hirr.ne_zero]
      exact_mod_cast hirr.natDegree_pos.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    have hdvd : tp qe.1 ∣ tp P := by
      rw [hprod]
      exact (dvd_pow_self _ (by omega)).trans
        ((List.dvd_prod (List.mem_map_of_mem (f := fun qe : PQ × ℕ => tp qe.1 ^ qe.2) hqe)).trans (dvd_mul_left _ _))
    have hzP : z ∈ (mC (tp P)).roots := by
      rw [mem_roots hP0]; exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdvd) hz
    obtain ⟨q, rfl⟩ := hroots z hzP
    have hq : (tp qe.1).IsRoot q := by
      rw [IsRoot, eval_map, eval₂_at_apply] at hz
      exact (algebraMap ℚ Ck).injective (hz.trans (map_zero _).symm)
    rw [CPolynomial.natDegree_toPoly]
    exact natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hirr hq)

/-- The roots of `c·∏ (aᵢ − bᵢ·Z)` (`c ≠ 0`, `bᵢ ≠ 0`) are the `aᵢ/bᵢ`. -/
lemma roots_C_mul_prod (c : Ck) (hc : c ≠ 0) (s : Multiset (Ck × Ck)) (hb : ∀ ab ∈ s, ab.2 ≠ 0) :
    (Polynomial.C c * (s.map fun ab => Polynomial.C ab.1 - X * Polynomial.C ab.2).prod).roots =
      s.map fun ab => ab.1 / ab.2 := by
  have hfac : (s.map fun ab => Polynomial.C ab.1 - X * Polynomial.C ab.2) =
      s.map fun ab => Polynomial.C (-ab.2) * (X - Polynomial.C (ab.1 / ab.2)) :=
    Multiset.map_congr rfl fun ab hab => by
      rw [mul_sub, ← Polynomial.C_mul, show -ab.2 * (ab.1 / ab.2) = -ab.1 by field_simp [hb ab hab]]
      simp only [Polynomial.C_neg]; ring
  have hCprod : (s.map fun ab => Polynomial.C (-ab.2)).prod = Polynomial.C ((s.map fun ab => -ab.2).prod) := by
    rw [map_multiset_prod, Multiset.map_map]; rfl
  have hne : (s.map fun ab => -ab.2).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨ab, hab, h0⟩ := Multiset.mem_map.1 h; exact hb ab hab (neg_eq_zero.1 h0)
  rw [hfac, Multiset.prod_map_mul, ← mul_assoc, hCprod, ← Polynomial.C_mul, roots_C_mul _ (mul_ne_zero hc hne),
    show (s.map fun ab => X - Polynomial.C (ab.1 / ab.2)) = (s.map fun ab => ab.1 / ab.2).map
      (fun r => X - Polynomial.C r) by rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]

variable {inp : AlgInput} in
/-- **`resPolyQ` decided (rational):** `A₀(α)/D₀′(α)` rational at the roots of `D₀`. -/
lemma resPolyQ_rat_iff {J : AlgInput} (hd : J.den ≠ 0) :
    (factorQ (resPolyQ J)).all (fun fe => fe.1.natDegree == 1) = true ↔
      ∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
        (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α /
          (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck) := by
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
  have hD0s : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).Separable := separable_map_of_squarefree hsq
  by_cases h0 : (Risch.decompose (g0Fn J hd)).2.2.2.natDegree = 0
  · have hP : resPolyQ J = 1 := by simp only [resPolyQ, dif_neg hd, if_pos h0]
    have hc : (tp (Risch.decompose (g0Fn J hd)).2.2.2).natDegree = 0 := by
      rw [← CPolynomial.natDegree_toPoly]; exact h0
    have hroots : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc, Polynomial.map_C, roots_C]
    rw [hroots, hP, factorQ_linear_iff (Ck := Ck) _ one_ne_zero, CPolynomial.toPoly_one, Polynomial.map_one, roots_one]
    simp
  · have hP : tp (resPolyQ J) = Risch.rtResultantMath (tp (Risch.decompose (g0Fn J hd)).2.2.1)
        (tp (Risch.decompose (g0Fn J hd)).2.2.2) := by
      simp only [resPolyQ, dif_neg hd, if_neg h0]; exact Risch.Poly.toPoly_rtResultant _ _ (hdeg h0)
    have hmap := rtResultantMath_map (algebraMap ℚ Ck) _ _ (hdeg h0)
    have hD0' : mC (tp (Risch.decompose (g0Fn J hd)).2.2.2) ≠ 0 := hD0s.ne_zero
    have hlc : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).leadingCoeff ^
        ((tp (Risch.decompose (g0Fn J hd)).2.2.2).natDegree - 1) ≠ 0 :=
      pow_ne_zero _ (leadingCoeff_ne_zero.2 hD0')
    have hb : ∀ ab ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots.map (fun α =>
        ((mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α,
          (derivative (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2))).eval α)), ab.2 ≠ 0 := by
      intro ab hab
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hab
      have := hD0s.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact (mem_roots hD0').1 hα)
      rwa [coe_aeval_eq_eval] at this
    have hprod := roots_C_mul_prod _ hlc _ hb
    simp only [Multiset.map_map, Function.comp_def] at hprod
    have hne0 : Polynomial.C ((mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).leadingCoeff ^
        ((tp (Risch.decompose (g0Fn J hd)).2.2.2).natDegree - 1)) *
        ((mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots.map fun α =>
          Polynomial.C ((mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α) -
            X * Polynomial.C ((derivative (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2))).eval α)).prod ≠ 0 := by
      refine mul_ne_zero (Polynomial.C_ne_zero.2 hlc) (Multiset.prod_ne_zero fun h => ?_)
      obtain ⟨α, hα, h0⟩ := Multiset.mem_map.1 h
      have := congrArg (fun q => q.coeff 1) h0
      simp only [coeff_sub, coeff_C, coeff_X_mul, Polynomial.coeff_zero] at this
      exact hb _ (Multiset.mem_map_of_mem _ hα) (by simpa using this)
    have hne : resPolyQ J ≠ 0 := by
      intro h0'; apply hne0; rw [← hmap, ← hP, h0', CPolynomial.toPoly_zero, Polynomial.map_zero]
    rw [factorQ_linear_iff (Ck := Ck) _ hne, hP, hmap, hprod]
    simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

variable {inp : AlgInput} in
/-- **`resPoly` decided (rational):** `G(α, β)/D′(α)` rational at every point over the roots of `D`. -/
lemma resPoly_rat_iff_of {J : AlgInput} {T : PQ} (hT : superF J.C = some T) (hsq : Squarefree (tp T))
    (hd1 : 1 ≤ T.natDegree) [Fact (Irreducible J.C.toPolyK)] (hd : J.den ≠ 0) :
    (factorQ (resPoly (upper J))).all (fun fe => fe.1.natDegree == 1) = true ↔
      ∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
        ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
          gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
            (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck) := by
  have hn2 : 2 ≤ J.C.n := two_le_n_of_superF hT
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hrd : tp (hermOf J.C (gOf J)).r.d ≠ 0 := by
    simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
    intro h0; exact hh.1.1.2 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  have hDs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  have hres : resPoly (upper J) = rPoly J.C.n T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c := by
    simp only [resPoly, show (upper J).C = J.C from rfl, hT, gOf_upper]
  have hP := toPoly_rPoly J.C.n (by omega) T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c
  have hmap := rMath_map (algebraMap ℚ Ck) J.C.n (by omega) (tp T) (tp (hermOf J.C (gOf J)).r.d)
    (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
  have hD' : mC (tp (hermOf J.C (gOf J)).r.d) ≠ 0 := hDs.ne_zero
  have hlc : (mC (tp (hermOf J.C (gOf J)).r.d)).leadingCoeff ^ degB J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
      (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.2 hD')
  have hb : ∀ ab ∈ ptsPairs (algebraMap ℚ Ck) J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
      (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)), ab.2 ≠ 0 := by
    intro ab hab
    simp only [ptsPairs, Multiset.mem_bind, Multiset.mem_map] at hab
    obtain ⟨α, hα, β, -, rfl⟩ := hab
    have := hDs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact (mem_roots hD').1 hα)
    rw [coe_aeval_eq_eval] at this
    exact neg_ne_zero.2 this
  have hne0 : Polynomial.C ((mC (tp (hermOf J.C (gOf J)).r.d)).leadingCoeff ^ degB J.C.n (tp T)
      (tp (hermOf J.C (gOf J)).r.d) (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))) *
      ((ptsPairs (algebraMap ℚ Ck) J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
        (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))).map fun ab =>
          Polynomial.C ab.1 - X * Polynomial.C ab.2).prod ≠ 0 := by
    refine mul_ne_zero (Polynomial.C_ne_zero.2 hlc) (Multiset.prod_ne_zero fun h => ?_)
    obtain ⟨ab, hab, h0⟩ := Multiset.mem_map.1 h
    have := congrArg (fun q => q.coeff 1) h0
    simp only [coeff_sub, coeff_C, coeff_X_mul, Polynomial.coeff_zero] at this
    exact hb ab hab (by simpa using this)
  have hne : resPoly (upper J) ≠ 0 := by
    intro h0; apply hne0; rw [← hmap, ← hP, ← hres, h0, CPolynomial.toPoly_zero, Polynomial.map_zero]
  rw [factorQ_linear_iff (Ck := Ck) _ hne, hres, hP, hmap, roots_C_mul_prod _ hlc _ hb]
  simp only [ptsPairs, Multiset.map_bind, Multiset.mem_bind, Multiset.map_map, Function.comp_def,
    Multiset.mem_map, neg_div_neg_eq, forall_exists_index, and_imp]
  constructor
  · intro h α hα β hβ; exact h _ α hα β hβ rfl
  · rintro h z α hα β hβ rfl; exact h α hα β hβ

/-! ## The residues -/


variable {inp : AlgInput} in
/-- **`resPoly` decided (rational):** `G(α, β)/D′(α)` rational at every point over the roots of `D`. -/
lemma resPoly_rat_iff {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) {T : PQ}
    (hT : superF J.C = some T) :
    (factorQ (resPoly (upper J))).all (fun fe => fe.1.natDegree == 1) = true ↔
      ∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
        ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
          gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
            (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck) := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T₀, hT₀, hsq₀⟩ := squarefree_of_superM1 hS
  obtain ⟨T₁, hT₁, -, hd₂, -⟩ := infData_facts hS
  rw [hT₀] at hT₁; obtain rfl := Option.some.inj hT₁
  rw [hT] at hT₀; obtain rfl := Option.some.inj hT₀
  exact resPoly_rat_iff_of hT hsq₀ (by omega) hd
lemma RationalResidues_red_iff {inp : AlgInput} (hS : superM1 inp.C = true) :
    RationalResidues (red inp) ↔ RationalResidues inp := by
  constructor
  · intro h Ck L _ _ _ _ _ _ _ R p
    have := h Ck L R.toRed p
    rwa [gVal_red hS] at this
  · intro h Ck L _ _ _ _ _ _ _ R p
    have := h Ck L R.ofRed p
    rwa [← gVal_red hS R.ofRed] at this

/-- Power sums of the `n`-th roots of `t ≠ 0` vanish below `n`. -/
lemma sum_nthRoots_pow {n k : ℕ} (hk : 0 < k) (hkn : k < n) {t : Ck} (ht : t ≠ 0) :
    ((nthRoots n t).map (· ^ k)).sum = 0 := by
  have hn : 0 < n := by omega
  haveI : NeZero (n : Ck) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck n
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq t hn
  rw [hζ.nthRoots_eq hβ₀, Multiset.map_map]
  have h1 : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk.ne' hkn
  have h2 : (ζ ^ k) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  calc ((Multiset.range n).map ((fun x => x ^ k) ∘ fun x => ζ ^ x * β₀)).sum
      = ∑ j ∈ Finset.range n, β₀ ^ k * (ζ ^ k) ^ j := by
        rw [Finset.sum_eq_multiset_sum]; congr 1
        exact Multiset.map_congr rfl fun j _ => by simp only [Function.comp_apply]; ring
    _ = 0 := by rw [← Finset.mul_sum, geom_sum_eq h1, h2, sub_self, zero_div, mul_zero]

lemma card_nthRoots_eq {n : ℕ} (hn : 0 < n) (t : Ck) : (nthRoots n t).card = n := by
  haveI : NeZero (n : Ck) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck n
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq t hn
  rw [hζ.nthRoots_eq hβ₀, Multiset.card_map, Multiset.card_range]

local notation "Q" => RingHom.fieldRange (algebraMap ℚ Ck)

lemma mem_Q_iff (z : Ck) : z ∈ Q ↔ z ∈ Set.range (algebraMap ℚ Ck) := by
  rw [← SetLike.mem_coe, RingHom.coe_fieldRange]

variable {inp : AlgInput} in
/-- **(→) of M1-S13 on `J`:** rational values at the roots give rational residues everywhere. -/
theorem res_rat_of_roots {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L)
    (hQ : ∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
      (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α /
        (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck))
    (hU : ∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
          (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck))
    (p : DPlace Ck L) : p.res R.gVal ∈ Set.range (algebraMap ℚ Ck) := by
  classical
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  rw [← mem_Q_iff]
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
  have hD0s : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).Separable := separable_map_of_squarefree hsq
  have hD0' : mC (tp (Risch.decompose (g0Fn J hd)).2.2.2) ≠ 0 := hD0s.ne_zero
  have hh := checkHerm_hermOf J.C hS (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDrs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  have hDr' : mC (tp (hermOf J.C (gOf J)).r.d) ≠ 0 := hDrs.ne_zero
  rcases DPlace.cases R p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · -- a finite place
    obtain ⟨-, hYn⟩ := DPlace.y_reg hS R p hT hx
    rw [res_gVal_fin hS hd hlen hT R p hx he hse]
    have heQ : (e : Ck) ∈ Q := by
      rw [show (e : Ck) = algebraMap ℚ Ck (e : ℚ) by simp]; exact ⟨_, rfl⟩
    refine add_mem ?_ ?_
    · split_ifs with h1
      · rw [mul_div_assoc]
        exact mul_mem heQ ((mem_Q_iff _).2 (hQ _ ((mem_roots hD0').2 h1)))
      · exact zero_mem _
    · split_ifs with h2
      · rw [mul_div_assoc]
        refine mul_mem heQ ((mem_Q_iff _).2 (hU _ ((mem_roots hDr').2 h2) _ ?_))
        rw [mem_roots (X_pow_sub_C_ne_zero (by obtain ⟨_, _, hn2, _⟩ := infData_facts hS; omega) _)]
        simp [hYn]
      · exact zero_mem _
  · -- over `∞`: only the rational part, `−e·A₀[d−1]/lc D₀`
    obtain ⟨hup, hr0⟩ := up_decomp hS hd hlen R
    have hgV : R.gVal = g0Val R + (R.gVal - g0Val R) := by ring
    rw [hgV, hup, g0Val_decomp hS hd R, DPlace.res_add, DPlace.res_add, DPlace.res_add, DPlace.res_deriv,
      DPlace.res_deriv, zero_add, zero_add]
    have hupper : p.res ((∑ k ∈ Finset.range J.C.n, R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).r.c k)))) * R.y ^ k) /
        R.ψ (ι (mC (tp (hermOf J.C (gOf J)).r.d)))) = 0 := by
      rw [Finset.sum_div, DPlace.res_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [mul_div_right_comm, ← map_div₀]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [pow_zero, mul_one, hr0, ← neg_one_mul, show (-1 : L) = algebraMap Ck L (-1) by simp,
          DPlace.res_const_mul, DPlace.res_deriv, mul_zero]
      · exact res_inf_y hS R p he hx hk1 (Finset.mem_range.1 hk) _
    rw [hupper, add_zero]
    have hmemQ : ∀ q : ℚ, algebraMap ℚ Ck q ∈ Q := fun q => ⟨q, rfl⟩
    by_cases hc : (Risch.decompose (g0Fn J hd)).2.2.2.natDegree = 0
    · have hc' : (tp (Risch.decompose (g0Fn J hd)).2.2.2).natDegree = 0 := by
        rw [← CPolynomial.natDegree_toPoly]; exact hc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc', Polynomial.map_C, RatFunc.algebraMap_C, R.ψ_C,
        div_eq_mul_inv, mul_comm, ← map_inv₀, DPlace.res_const_mul, DPlace.res_poly R p, mul_zero]
      exact zero_mem _
    · have hlt : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).natDegree <
          (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).natDegree := by
        rw [natDegree_map, natDegree_map]; exact hdeg hc
      rw [res_inf_frac R p he hx _ _ hD0' hlt, Polynomial.coeff_map, Polynomial.leadingCoeff_map]
      refine div_mem (mul_mem (neg_mem ?_) (hmemQ _)) (hmemQ _)
      rw [show (e : Ck) = algebraMap ℚ Ck (e : ℚ) by simp]; exact hmemQ _

variable {inp : AlgInput} in
/-- **(←) of M1-S13 on `J`:** rational residues at the places through every point give rational
values at the roots (averaging over the `n` roots of `Yⁿ = T(α)`). -/
theorem roots_of_res_rat_of {J : AlgInput} {T₀ : PQ} (hT₀ : superF J.C = some T₀) (hsq₀ : Squarefree (tp T₀))
    (hd₀ : 1 ≤ T₀.natDegree) [hF : Fact (Irreducible J.C.toPolyK)] (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L) (hirr : Irreducible R.fK)
    (hdegR : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = J.C.n)
    (hres : ∀ p : DPlace Ck L, p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) :
    (∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
      (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α /
        (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck)) ∧
    (∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
          (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck)) := by
  classical
  haveI : Fact (Irreducible (gin J).C.toPolyK) := hF
  have hn2 : 2 ≤ J.C.n := two_le_n_of_superF hT₀
  have hn : 0 < J.C.n := by omega
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
  have hh := checkHerm_hermOf_of hT₀ hsq₀ hd₀ (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hD0s : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).Separable := separable_map_of_squarefree hsq
  have hDrs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  obtain ⟨-, hr0⟩ := up_decomp_of hT₀ hsq₀ hd₀ hd hlen R hdegR
  set A0 := mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)
  set D0 := mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)
  set Dr := mC (tp (hermOf J.C (gOf J)).r.d)
  set c : ℕ → Ck[X] := fun k => mC (tp (lget (hermOf J.C (gOf J)).r.c k))
  set G := gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
  have hGdef : ∀ α β, G α β = ∑ k ∈ Finset.range J.C.n, (c k).eval α * β ^ k := fun α β => rfl
  -- at a point `(α, β)`: a place, and its residue
  have hpt : ∀ α β : Ck, β ^ J.C.n = (tCk (Ck := Ck) T).eval α →
      (if D0.eval α = 0 then A0.eval α / D0.derivative.eval α else 0) +
        (if Dr.eval α = 0 then G α β / Dr.derivative.eval α else 0) ∈ Q ∧
      (Dr.eval α = 0 → (c 0).eval α = 0) := by
    intro α β hβ
    obtain ⟨p, D, hφ, hφy, -⟩ := exists_dplace_of R hirr hdegR hT (by rw [Option.some.inj (hT.symm.trans hT₀)]; exact hsq₀)
      (by rw [Option.some.inj (hT.symm.trans hT₀)]; exact hd₀) α β hβ
    have hsx : p.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
    have hc0 : (p.φ R.x).coeff 0 = α := by
      have h1 := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := D.s - HahnSeries.C α) (i := 0)
        (by rw [D.hse]; exact WithTop.coe_lt_coe.2 (by have := D.he; omega))
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_eq_zero] at h1
      rw [hsx, h1]
    have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
      rw [hsx]
      have h1 : D.s = HahnSeries.C α + (D.s - HahnSeries.C α) := by ring
      rw [h1]
      refine le_trans (le_min (orderTop_C α) ?_) HahnSeries.min_orderTop_le_orderTop_add
      rw [D.hse]; exact WithTop.coe_le_coe.2 (by have := D.he; omega)
    have hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (D.e : WithTop ℤ) := by
      rw [hc0, hsx]; exact D.hse
    have hyc : (p.φ R.y).coeff 0 = β := by rw [hφy]; exact D.hYc
    have he0 : (D.e : Ck) ≠ 0 := by have := D.he; exact_mod_cast (show D.e ≠ 0 by omega)
    refine ⟨?_, fun hroot => ?_⟩
    · have h := (mem_Q_iff _).2 (hres p)
      rw [res_gVal_fin_of hT₀ hsq₀ hd₀ hd hlen hT R hdegR p hx D.he hse, hc0, hyc] at h
      have h' : (D.e : Ck) * ((if D0.eval α = 0 then A0.eval α / D0.derivative.eval α else 0) +
          (if Dr.eval α = 0 then G α β / Dr.derivative.eval α else 0)) ∈ Q := by
        rw [mul_add]; convert h using 2 <;> split_ifs <;> ring
      have heQ : (D.e : Ck) ∈ Q := by
        rw [show (D.e : Ck) = algebraMap ℚ Ck (D.e : ℚ) by simp]; exact ⟨_, rfl⟩
      have := div_mem h' heQ
      rwa [mul_div_cancel_left₀ _ he0] at this
    · have h := congrArg p.res hr0
      rw [map_div₀ R.ψ] at h
      rw [DPlace.res_fin_rat_of R hdegR p hT hx D.he hse _ hDrs, hc0, if_pos hroot, ← neg_one_mul,
        show (-1 : L) = algebraMap Ck L (-1) by simp, DPlace.res_const_mul, DPlace.res_deriv, mul_zero] at h
      have hd' : Dr.derivative.eval α ≠ 0 := by
        have := hDrs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact hroot)
        rwa [coe_aeval_eq_eval] at this
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hd') with h1 | h1
      · exact absurd h1 he0
      · exact h1
  have key : ∀ α : Ck, (if D0.eval α = 0 then A0.eval α / D0.derivative.eval α else 0) ∈ Q ∧
      (Dr.eval α = 0 → ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        G α β / Dr.derivative.eval α ∈ Q) := by
    intro α
    set t := (tCk (Ck := Ck) T).eval α
    set a := if D0.eval α = 0 then A0.eval α / D0.derivative.eval α else 0
    obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq t hn
    have hXne : (X ^ J.C.n - Polynomial.C t : Ck[X]) ≠ 0 := X_pow_sub_C_ne_zero hn t
    by_cases hDr : Dr.eval α = 0
    · have hc0 := (hpt α β₀ hβ₀).2 hDr
      have hrel : ∀ β, β ^ J.C.n = t → a + G α β / Dr.derivative.eval α ∈ Q := fun β hβ => by
        have := (hpt α β hβ).1; rwa [if_pos hDr] at this
      have hG0 : G α 0 = 0 := by
        rw [hGdef, Finset.sum_eq_single 0 (fun k _ hk => by rw [zero_pow hk, mul_zero])
          (fun h => absurd (Finset.mem_range.2 hn) h), pow_zero, mul_one]
        exact hc0
      have haQ : a ∈ Q := by
        by_cases ht : t = 0
        · have := hrel 0 (by rw [zero_pow (by omega), ht]); rwa [hG0, zero_div, add_zero] at this
        · -- average over the `n` roots
          have hsum : ((nthRoots J.C.n t).map fun β => a + G α β / Dr.derivative.eval α).sum = (J.C.n : Ck) * a := by
            rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, card_nthRoots_eq hn, nsmul_eq_mul]
            have hGs : ((nthRoots J.C.n t).map fun β => G α β / Dr.derivative.eval α).sum = 0 := by
              simp only [div_eq_mul_inv]
              rw [Multiset.sum_map_mul_right]
              simp only [hGdef]
              rw [Multiset.sum_map_sum, Finset.sum_eq_zero, zero_mul]
              intro k hk
              rw [Multiset.sum_map_mul_left]
              rcases Nat.eq_zero_or_pos k with rfl | hk1
              · rw [hc0, zero_mul]
              · rw [sum_nthRoots_pow hk1 (Finset.mem_range.1 hk) ht, mul_zero]
            rw [hGs, add_zero]
          have hmem : ((nthRoots J.C.n t).map fun β => a + G α β / Dr.derivative.eval α).sum ∈ Q :=
            Subfield.multiset_sum_mem _ _ fun z hz => by
              obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hz
              exact hrel β ((mem_nthRoots hn).1 hβ)
          rw [hsum] at hmem
          have hnQ : (J.C.n : Ck) ∈ Q := by
            rw [show (J.C.n : Ck) = algebraMap ℚ Ck (J.C.n : ℚ) by simp]; exact ⟨_, rfl⟩
          have := div_mem hmem hnQ
          rwa [mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')] at this
      refine ⟨haQ, fun _ β hβ => ?_⟩
      rw [mem_roots hXne, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hβ
      have := sub_mem (hrel β hβ) haQ
      rwa [add_sub_cancel_left] at this
    · refine ⟨?_, fun h => absurd h hDr⟩
      have := (hpt α β₀ hβ₀).1; rwa [if_neg hDr, add_zero] at this
  refine ⟨fun α hα => ?_, fun α hα β hβ => (mem_Q_iff _).1 ((key α).2 ((mem_roots hDrs.ne_zero).1 hα) β hβ)⟩
  have hroot : D0.eval α = 0 := (mem_roots hD0s.ne_zero).1 hα
  have h1 := (key α).1
  rw [if_pos hroot] at h1
  exact (mem_Q_iff _).1 h1

variable {inp : AlgInput} in
/-- **(←) of M1-S13 on `J`:** rational residues at the places through every point give rational
values at the roots (averaging over the `n` roots of `Yⁿ = T(α)`). -/
theorem roots_of_res_rat {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L)
    (hres : ∀ p : DPlace Ck L, p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) :
    (∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
      (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α /
        (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck)) ∧
    (∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
          (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck)) := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T₀, hT₀, hsq₀⟩ := squarefree_of_superM1 hS
  obtain ⟨T₁, hT₁, -, hd₂, -⟩ := infData_facts hS
  rw [hT₀] at hT₁; obtain rfl := Option.some.inj hT₁
  exact roots_of_res_rat_of hT₀ hsq₀ (by omega) hd hlen hT R (R.fK_irreducible hS) (R.deg hS) hres

/-- **M1-S13 (`S₁`'s residue clause is decided).** -/
theorem resRational_iff (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    resRational inp = true ↔ RationalResidues inp := by
  rw [← RationalResidues_red_iff hS]
  obtain ⟨T, hT, -⟩ := infData_facts hS
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  have hT' : superF (red inp).C = some T := hT
  have hlen := length_red inp
  simp only [resRational, Bool.and_eq_true]
  constructor
  · rintro ⟨hQ, hU⟩ Ck L _ _ _ _ _ _ _ R p
    exact res_rat_of_roots hS' hd' hlen hT' R ((resPolyQ_rat_iff hd').1 hQ) ((resPoly_rat_iff hS' hd' hT').1 hU) p
  · intro hres
    obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal hS'
    obtain ⟨hQ, hU⟩ := roots_of_res_rat hS' hd' hlen hT' R (hres _ L R)
    exact ⟨(resPolyQ_rat_iff hd').2 hQ, (resPoly_rat_iff hS' hd' hT').2 hU⟩

end Risch.AlgC.M1

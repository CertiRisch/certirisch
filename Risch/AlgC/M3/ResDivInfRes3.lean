import Risch.AlgC.M3.ResDivInfPl3
import Risch.AlgC.M3.RInfSpec3
import Risch.AlgC.M3.ResInfAt3
import Risch.AlgC.M1.ResDivLocal

/-!
# ADR 0060 stage S3: the residue at a place over a listed place at infinity (`resDiv_forall3`'s `.inr`)

For `p` over the place `P` of `fibreInfOf3`'s `i`-th witness (factor `q` of `Yᵍ − ℓ`), with index `k`:
`res_p(g − g₀) = k·resInfQ3 q` on `S₁` (`res_inf_listed3`):
- `x` has value `exp e` at `P` (`inf_place_vals`), so `−ord_p x = k·e`, and M3-S4's `res_inf_eq` gives
  `res_p = k·β(u_p)`, `u_p = (φ(y)ᵉ φ(x)^{−d'})(0)`;
- `q(u_p) = 0`: for `deg q < g`, `q(yᵉ/x^{d'}) ∈ P` (`inf_place_vals`), so its image has positive order;
  for `deg q = g`, `q = Yᵍ − ℓ` and `u_pᵍ = ℓ`;
- `β(u_p)` is rational (`beta_rat3`), so the reading `resInfQ3 q` is `β(u_p)` (`resInfQ3_read`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial IsDedekindDomain
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- `φ ∘ embR` on a `ℚ`-polynomial in an element. -/
lemma phi_embR_eval₂ {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (P : ℚ[X]) (z : FF inp.C) :
    p.φ (embR R (P.eval₂ (algebraMap ℚ (FF inp.C)) z)) =
      P.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp (algebraMap ℚ Ck)) (p.φ (embR R z)) := by
  rw [show p.φ (embR R (P.eval₂ (algebraMap ℚ (FF inp.C)) z)) =
    (p.φ.comp (embR R)) (P.eval₂ (algebraMap ℚ (FF inp.C)) z) from rfl, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

/-- **The residue at a place over a listed place at infinity.** -/
theorem res_inf_listed3 {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] (hR : resRational3 inp = true)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) (w' : InfPlace inp.C) (k : ℕ) (hk1 : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inr w') a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j)
    (i : ℕ) (hi : i < (infFactors3 (infData3 inp.C)).length)
    (hw : PlaceIs inp.C.atInf ((fibreInfOf3 inp.C).places[i]'(by rw [fibreInfOf3_length]; exact hi)) w'.1.asIdeal) :
    p.res (R.gVal - g0Val R) =
      (k : Ck) * algebraMap ℚ Ck (resInfQ3 inp ((infFactors3 (infData3 inp.C))[i])) := by
  classical
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  obtain ⟨T', hT', -, -, -, hD3⟩ := infData3_facts hk
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hDg : (infData3 inp.C).g = Nat.gcd inp.C.n T'.natDegree := by rw [hD3]
  have hDe : (infData3 inp.C).e = inp.C.n / Nat.gcd inp.C.n T'.natDegree := by rw [hD3]
  have hDℓ : (infData3 inp.C).ℓ = T'.leadingCoeff := by rw [hD3]
  obtain ⟨hxv, hqv⟩ := inf_place_vals hk hT' i hi w' hw
  clear hw
  obtain ⟨hfac, -, -⟩ := infFactors3_facts hk
  set q := (infFactors3 (infData3 inp.C))[i] with hqdef
  obtain ⟨hqlc, hqirr, hqK⟩ := hfac q (List.getElem_mem hi)
  set g := Nat.gcd inp.C.n T'.natDegree with hg
  set e := inp.C.n / g with he
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have heg : e * g = inp.C.n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  -- `x`: order `−k·e` at `p`
  have hx0 : xF inp.C ≠ 0 := by
    rw [xF_eq_algebraMap]; intro h0
    exact X_ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hxord := hD (xF inp.C) (-(e : ℤ)) hx0 (by rw [hxv, neg_neg, hDe])
  rw [embR_x] at hxord
  have hφx0 : p.φ R.x ≠ 0 := by
    rw [← embR_x]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hx0)
  have hneg : (p.φ R.x).order < 0 := by
    rw [hxord]; have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    nlinarith
  obtain ⟨E', hE'1, hEe, hres⟩ := res_inf_eq hk hd hlen hT' R p hneg
  have hE'k : E' = k := by
    rw [hxord] at hEe
    have : (e : ℤ) * E' = (e : ℤ) * k := by rw [← hEe]; ring
    exact_mod_cast (Int.eq_of_mul_eq_mul_left (by omega) this)
  -- `V` and `u_p`
  set E : ℤ := -(p.φ R.x).order with hEdef
  have hE : 0 < E := by omega
  have hxT : (p.φ R.x).orderTop = ((-E : ℤ) : WithTop ℤ) := by
    rw [hEdef, neg_neg]; exact (HahnSeries.order_eq_orderTop_of_ne_zero hφx0).symm
  obtain ⟨-, hVo, -, hug⟩ := infV_facts hk hT' R p hE hxT
  set V := p.φ R.y ^ e * p.φ R.x ^ (-((T'.natDegree / g : ℕ) : ℤ)) with hV
  set u := V.coeff 0 with hu
  have hV0 : (0 : WithTop ℤ) ≤ V.orderTop := by rw [hVo]
  -- `q(u) = 0`
  have hqu : (tp q).eval₂ (algebraMap ℚ Ck) u = 0 := by
    have hqdeg : q.natDegree ≤ g := by
      have h1 := Polynomial.natDegree_le_of_dvd hqK (Polynomial.X_pow_sub_C_ne_zero (by rw [hDg]; omega) _)
      rw [Polynomial.natDegree_X_pow_sub_C, hDg] at h1
      rw [CPolynomial.natDegree_toPoly]; exact h1
    rcases Nat.lt_or_ge q.natDegree g with hlt | hge
    · -- the separator element `q(yᵉ/x^{d'})` lies in `P`
      set a := (tp q).eval₂ (algebraMap ℚ (FF inp.C))
        (yF inp.C ^ (infData3 inp.C).e * ((xF inp.C) ^ (T'.natDegree / (infData3 inp.C).g))⁻¹) with ha
      have hφa : p.φ (embR R a) = (tp q).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp (algebraMap ℚ Ck)) V := by
        rw [ha, phi_embR_eval₂, map_mul, map_pow, map_inv₀, map_pow, map_mul, map_pow, map_inv₀, map_pow,
          embR_x, embR_y, hDe, hDg, hV, zpow_neg, zpow_natCast]
      obtain ⟨hφa0, hφac⟩ := coeff_zero_eval₂ (algebraMap ℚ Ck) V hV0 (tp q)
      rw [← hφa, ← hu] at hφac
      rw [← hφa] at hφa0
      rw [← hφac]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero, HahnSeries.coeff_zero]
      have hvne : Place.val inp.C (.inr w') a ≠ 0 := by
        simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0)
      have hord := hD a (-WithZero.log (Place.val inp.C (.inr w') a)) ha0 (by rw [neg_neg, WithZero.exp_log hvne])
      have hlt1 := hqv (by rw [hDg]; exact hlt)
      have hj : 0 < -WithZero.log (Place.val inp.C (.inr w') a) := by
        have : WithZero.log (Place.val inp.C (.inr w') a) < 0 := by
          rw [← WithZero.exp_lt_exp, WithZero.exp_log hvne, WithZero.exp_zero]; exact hlt1
        omega
      have hφ0 : p.φ (embR R a) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0, hord]
      have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
      exact_mod_cast (show (0 : ℤ) < k * -WithZero.log (Place.val inp.C (.inr w') a) by positivity)
    · -- `q = Yᵍ − ℓ`
      have hqe : tp q = X ^ g - Polynomial.C T'.leadingCoeff := by
        rw [hDg, hDℓ] at hqK
        have hm : (tp q).Monic := monic_of_lc hqlc
        have hdq : (tp q).natDegree = g := by
          have : q.natDegree = g := le_antisymm hqdeg hge
          rw [← CPolynomial.natDegree_toPoly]; exact this
        exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm
          (Polynomial.monic_X_pow_sub_C _ (by omega)) hqK (by rw [Polynomial.natDegree_X_pow_sub_C, hdq])).symm
      rw [hqe, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hug, sub_self]
  -- the reading
  have hrat := beta_rat3 hk hR hT' (θ := u) hug
  have hread := resInfQ3_read (monic_of_lc hqlc) hqirr hqu (betaInf3 inp) hrat
  have hlenβ : (betaInf3 inp).length = g := by rw [betaInf3_eq hT', List.length_map, List.length_range]
  rw [hres, hE'k, ← betaInf3_eq hT', evalU_eq_cval _ _ hlenβ, ← hread]
  rfl

end Risch.AlgC.M3

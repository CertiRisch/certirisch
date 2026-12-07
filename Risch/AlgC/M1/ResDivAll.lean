import Risch.AlgC.M1.ResDivListed
import Risch.AlgC.M1.TragerSuper

/-!
# ADR 0054 stage M1e: M1-S19's realization conjunct (`resDiv_forall`)

At every `DPlace` `p` over a place `P` of `FF C` with index `k`:
`m · res_p(g − g₀) = k · wdivFun s mD P`, for `resDivOf F inp = (m, s, mD)` on `S₁`.
- over a listed place, `res_listed` and the integer reading `m·q_w`;
- over an unlisted finite place, the residue is `0`: `D(α_p) = 0` would put a factor `π` of `D` in
  the place's prime, which `fibreOf F C π` lists (fibre completeness);
- over an infinite place, the residue is `0` (`res_inf_y`, `c₀/D` a derivative) and so is the
  multiplicity.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries
open scoped Differential

local notation "tp" => CPolynomial.toPoly

lemma den_dvd_denLcmL (l : List ℚ) {q : ℚ} (hq : q ∈ l) : q.den ∣ denLcmL l := by
  unfold denLcmL
  suffices ∀ (l : List ℚ) (a : ℕ), a ∣ l.foldl (fun a q => Nat.lcm a q.den) a ∧
      ∀ q ∈ l, q.den ∣ l.foldl (fun a q => Nat.lcm a q.den) a from (this l 1).2 q hq
  intro l
  induction l with
  | nil => intro a; exact ⟨dvd_rfl, fun q hq => absurd hq List.not_mem_nil⟩
  | cons r l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (Nat.lcm a r.den)
    refine ⟨(Nat.dvd_lcm_left a r.den).trans h1, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (Nat.dvd_lcm_right a q.den).trans h1
    · exact h2 q hq

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- The residue of the `y^{≥1}` part at a place over `∞` is `0`. -/
lemma res_upper_inf {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) (R : AlgReal inp Ck L) (p : DPlace Ck L) {e : ℤ} (he : 0 < e)
    (hx : (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ)) : p.res (R.gVal - g0Val R) = 0 := by
  obtain ⟨hup, hr0⟩ := up_decomp hS hd hlen R
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add, Finset.sum_div, DPlace.res_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [mul_div_right_comm, ← map_div₀]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [pow_zero, mul_one, hr0, ← neg_one_mul, show (-1 : L) = algebraMap Ck L (-1) by simp,
      DPlace.res_const_mul, DPlace.res_deriv, mul_zero]
  · exact res_inf_y hS R p he hx hk1 (Finset.mem_range.1 hk) _

/-- A root of `D` is a root of one of `factorQ`'s factors. -/
lemma factor_root {D : PQ} (hD : D ≠ 0) {α : Ck} (hα : ((tp D).map (algebraMap ℚ Ck)).eval α = 0) :
    ∃ pe ∈ factorQ D, ((tp pe.1).map (algebraMap ℚ Ck)).eval α = 0 := by
  obtain ⟨hexp, -, -⟩ := factorQ_spec D hD
  generalize factorQ D = Lf at hexp ⊢
  have key : ∀ (c : ℚ) (l : List (PQ × ℕ)), ((tp (expandF c l)).map (algebraMap ℚ Ck)).eval α =
      algebraMap ℚ Ck c * (l.map fun qe => ((tp qe.1).map (algebraMap ℚ Ck)).eval α ^ qe.2).prod := by
    intro c l
    induction l generalizing c with
    | nil => simp [expandF, CPolynomial.toPoly_one, Risch.NumField.toPoly_pC]
    | cons qe l ih =>
      have h1 : expandF c (qe :: l) = (qe.1 ^ qe.2) * expandF c l := by
        simp only [expandF, List.map_cons, List.prod_cons]; ring
      rw [h1, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, Polynomial.map_mul, eval_mul, ih,
        Polynomial.map_pow, eval_pow, List.map_cons, List.prod_cons]
      ring
  rw [← hexp, key] at hα
  have hc : algebraMap ℚ Ck D.leadingCoeff ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℚ Ck).injective, CPolynomial.leadingCoeff_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.2 (fun h => hD ((CPolynomial.toPoly_eq_zero_iff _).1 h))
  rcases mul_eq_zero.1 hα with h | h
  · exact absurd h hc
  · obtain ⟨y, hy, hy0⟩ := List.mem_map.1 ((List.prod_eq_zero_iff).1 h)
    exact ⟨y, hy, pow_eq_zero_iff'.1 hy0 |>.1⟩

/-- `listed_of_pi_mem` from its inputs (generalized in place, ADR 0060 S3). -/
lemma listed_of_pi_mem_of (F : FactorDeliverable) {C : Curve} [Fact (Irreducible C.toPolyK)] {T s t : PQ} (hT : superF C = some T)
    (hbez : s * T + t * CPolynomial.derivative T = 1) (π : PQ) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (v : HeightOneSpectrum (OC C)) (hv : algebraMap ℚ[X] (OC C) (tp π) ∈ v.asIdeal) :
    ∃ i : Fin (fibreOf F C π).places.length, PlaceIs C ((fibreOf F C π).places.get i) v.asIdeal := by
  have hfw := checkFibre_fibreOf_of F hT hbez π hπm hπirr
  obtain ⟨P, -, hP, -, hall⟩ := fibre_complete_of_basis (powB C.n) (mcPow C)
    (checkC01_basis (checkC01_mcPow_of hT)) _ hfw
  have hmax : (Ideal.span {tp π} : Ideal ℚ[X]).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπirr
  have hle : (Ideal.span {tp π} : Ideal ℚ[X]) ≤ v.asIdeal.under ℚ[X] := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hv
  have hne : v.asIdeal.under ℚ[X] ≠ ⊤ := (Ideal.IsPrime.under ℚ[X] v.asIdeal).ne_top
  have hlies : v.asIdeal.LiesOver (Ideal.span {tp (fibreOf F C π).π}) := by
    rw [fibreOf_π]; exact ⟨hmax.eq_of_le hne hle⟩
  obtain ⟨i, hi⟩ := hall v.asIdeal v.isPrime hlies
  obtain ⟨ε, hε, hval⟩ := hP i
  exact ⟨i, ε, hε, hi ▸ hval⟩

/-- A prime containing a factor `π` is listed in `fibreOf F C π` (fibre completeness). -/
lemma listed_of_pi_mem (F : FactorDeliverable) {C : Curve} [Fact (Irreducible C.toPolyK)]
    (hS : superM1 C = true) (π : PQ) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (v : HeightOneSpectrum (OC C)) (hv : algebraMap ℚ[X] (OC C) (tp π) ∈ v.asIdeal) :
    ∃ i : Fin (fibreOf F C π).places.length, PlaceIs C ((fibreOf F C π).places.get i) v.asIdeal := by
  obtain ⟨T, s, t, hT, -, -, hbez⟩ := superM1_in hS
  exact listed_of_pi_mem_of F hT hbez π hπm hπirr v hv

lemma wdivFun_inr_zeroM {C : Curve} [Fact (Irreducible C.toPolyK)] (s : WSupp) (fin : List (List ℤ))
    (w : InfPlace C) : wdivFun C s ⟨fin, s.inf.places.map fun _ => 0⟩ (.inr w) = 0 := by
  simp only [wdivFun]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
  have : wk.2 = 0 := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwk
    simp [List.getElem_zip]
  simp [this]

/-- `x` at a finite place: `p`'s order of `x` is `≥ 0`. -/
lemma order_x_nonneg {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (v : HeightOneSpectrum (OC inp.C)) (k : ℕ)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
  have hxv : Place.val inp.C (.inl v) (xF inp.C) ≤ 1 := by
    rw [xF_eq_algebraMap]; exact val_poly_le_one v _
  have hx0 : xF inp.C ≠ 0 := by
    rw [xF_eq_algebraMap]; intro h0
    exact X_ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hxne : Place.val inp.C (.inl v) (xF inp.C) ≠ 0 := by
    simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 hx0
  have hxord := hD (xF inp.C) (-WithZero.log (Place.val inp.C (.inl v) (xF inp.C))) hx0
    (by rw [neg_neg, WithZero.exp_log hxne])
  rw [embR_x] at hxord
  have hlog : WithZero.log (Place.val inp.C (.inl v) (xF inp.C)) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hxne, WithZero.exp_zero]; exact hxv
  have hφx0 : p.φ R.x ≠ 0 := by
    rw [← embR_x]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hx0)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφx0, hxord]
  exact_mod_cast (by nlinarith)

/-- **M1-S19's realization conjunct.** -/
theorem resDiv_forall (F : FactorDeliverable) {inp : AlgInput} (hS1 : S1 inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (P : Place inp.C) (k : ℕ) (hP : DOver R p P k) :
    ((resDivOf F inp).1 : Ck) * p.res (R.gVal - g0Val R) =
      (k : Ck) * (wdivFun inp.C (resDivOf F inp).2.1 (resDivOf F inp).2.2 P : Ck) := by
  classical
  obtain ⟨hS, hd, hres⟩ := hS1
  obtain ⟨hk, hD⟩ := hP
  have hsR := checkSuppP_resDivOf F hS hd
  have hF := checkSuppP_facts hsR
  have hm := checkMults_resDivOf F inp
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf inp.C hS (gOf inp) hd
  obtain ⟨hR0, -⟩ := herm_facts hh
  obtain ⟨-, hcop⟩ := herm_sound hh
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  cases P with
  | inr w' =>
    rw [show (resDivOf F inp).2.2 = ⟨(resDivOf F inp).2.2.fin,
      (resDivOf F inp).2.1.inf.places.map fun _ => 0⟩ from rfl, wdivFun_inr_zeroM]
    -- `x` has a pole at `p`
    have hX : algebraMap ℚ[X] (OC inp.C.atInf) X ∈ w'.1.asIdeal := w'.2
    have hlt := (w'.1.valuation_lt_one_iff_mem (K := FF inp.C.atInf) _).2 hX
    have hx0 : xF inp.C ≠ 0 := by
      rw [xF_eq_algebraMap]; intro h0
      exact X_ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
    have hxval : Place.val inp.C (.inr w') (xF inp.C) =
        (w'.1.valuation (FF inp.C.atInf) (algebraMap ℚ[X] (FF inp.C.atInf) X))⁻¹ := by
      simp only [Place.val]
      rw [phiInf_xF, map_inv₀, xF_eq_algebraMap (C := inp.C.atInf)]
    have hne : Place.val inp.C (.inr w') (xF inp.C) ≠ 0 := by
      simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx0)
    have hX0 : w'.1.valuation (FF inp.C.atInf) (algebraMap ℚ[X] (FF inp.C.atInf) X) ≠ 0 := by
      rw [hxval] at hne; exact fun h0 => hne (by rw [h0, inv_zero])
    have hgt : 1 < Place.val inp.C (.inr w') (xF inp.C) := by
      rw [hxval]; exact (one_lt_inv₀ (zero_lt_iff.2 hX0)).2 hlt
    have hxord := hD (xF inp.C) (-WithZero.log (Place.val inp.C (.inr w') (xF inp.C))) hx0
      (by rw [neg_neg, WithZero.exp_log hne])
    rw [embR_x] at hxord
    have hlog : 0 < WithZero.log (Place.val inp.C (.inr w') (xF inp.C)) := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hgt
    have hφx0 : p.φ R.x ≠ 0 := by
      rw [← embR_x]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hx0)
    have hneg : (p.φ R.x).order < 0 := by rw [hxord]; nlinarith
    rcases DPlace.cases R p with ⟨hx, -⟩ | ⟨e, he, hxe⟩
    · exfalso
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφx0] at hx
      have : (0 : ℤ) ≤ (p.φ R.x).order := by exact_mod_cast hx
      omega
    · rw [res_upper_inf hS hd hlen R p he hxe]; simp
  | inl v =>
    rcases listed_or (resDivOf F inp).2.1 v with ⟨kf, hkf, i, hi, hv⟩ | hun
    · -- a listed place
      have hkf' : kf < (factorQ HW.r.d).length := by
        have := hkf; rw [resDivOf_s] at this; simpa using this
      set pe := (factorQ HW.r.d)[kf] with hpedef
      have hpe : pe ∈ factorQ HW.r.d := List.getElem_mem hkf'
      have hfk : (resDivOf F inp).2.1.fins[kf] = fibreOf F inp.C pe.1 := by
        simp only [resDivOf_s, List.getElem_map]; rfl
      have hi' : i < (fibreOf F inp.C pe.1).places.length := by rw [← hfk]; exact hi
      have hv' : PlaceIs inp.C ((fibreOf F inp.C pe.1).places.get ⟨i, hi'⟩) v.asIdeal := by
        have := hv; simp only [hfk] at this; exact this
      have hresl := res_listed F ⟨hS, hd, hres⟩ hlen R p pe hpe ⟨i, hi'⟩ v hv' k hk hD
      set q := resAt inp.C.n HW ((fibreOf F inp.C pe.1).places.get ⟨i, hi'⟩) with hq
      have hqs : (resDivOf F inp).2.2.fin = ((resDivOf F inp).2.1.fins.map fun fw =>
          fw.places.map (resAt inp.C.n HW)).map (·.map fun q : ℚ => (q * ((resDivOf F inp).1 : ℚ)).num) := rfl
      have hmD : ((resDivOf F inp).2.2.fin.getD kf []).getD i 0 = (q * ((resDivOf F inp).1 : ℚ)).num := by
        rw [hqs]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkf,
          Option.map_some, Option.getD_some, List.getElem?_eq_getElem hi]
        rw [hq]
        congr 2
        simp only [List.get_eq_getElem]
        exact congrArg (resAt inp.C.n HW) (List.getElem_of_eq (congrArg FibreW.places hfk) _)
      have hm1 : (resDivOf F inp).1 = denLcmL ((resDivOf F inp).2.1.fins.map fun fw =>
          fw.places.map (resAt inp.C.n HW)).flatten := rfl
      have hqmem : q ∈ ((resDivOf F inp).2.1.fins.map fun fw => fw.places.map (resAt inp.C.n HW)).flatten := by
        rw [List.mem_flatten]
        refine ⟨((resDivOf F inp).2.1.fins[kf]).places.map (resAt inp.C.n HW),
          List.mem_map.2 ⟨_, List.getElem_mem hkf, rfl⟩, ?_⟩
        rw [hfk]; exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩
      have hdvd : q.den ∣ (resDivOf F inp).1 := by rw [hm1]; exact den_dvd_denLcmL _ hqmem
      rw [hresl, wdivFun_inl_of inp.C hF hm kf hkf i hi v hv, hmD, num_mul_cast hdvd]
      ring
    · -- an unlisted place
      rw [wdivFun_inl_zero inp.C v hun, Int.cast_zero, mul_zero]
      have hx := order_x_nonneg R p v k hD
      rcases DPlace.cases R p with ⟨-, e, he, hse⟩ | ⟨e, he, hxe⟩
      swap
      · exfalso; rw [hxe] at hx; exact absurd hx (by norm_cast; omega)
      obtain ⟨T, hT, hn2, -⟩ := infData_facts hS
      have hDsep : ((tp HW.r.d).map (algebraMap ℚ Ck)).Separable :=
        Polynomial.Separable.map (show (tp HW.r.d).Separable from hcop)
      obtain ⟨hup, -⟩ := up_decomp hS hd hlen R
      rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add,
        DPlace.res_fin hS R p hT hx he hse inp.C.n (fun k => (tp (lget HW.r.c k)).map (algebraMap ℚ Ck)) hDsep]
      split_ifs with hDα
      · exfalso
        obtain ⟨pe, hpe, hπα⟩ := factor_root hR0 hDα
        obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
        -- `π(x)` has positive order at `p`, so `π ∈ v`
        have hπ0 : algebraMap ℚ[X] (FF inp.C) (tp pe.1) ≠ 0 := by
          intro h0; exact hπirr.ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
        have hvne : Place.val inp.C (.inl v) (algebraMap ℚ[X] (FF inp.C) (tp pe.1)) ≠ 0 := by
          simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 hπ0
        have hord := hD _ (-WithZero.log (Place.val inp.C (.inl v) (algebraMap ℚ[X] (FF inp.C) (tp pe.1))))
          hπ0 (by rw [neg_neg, WithZero.exp_log hvne])
        rw [phi_embR_ιA, ← eval₂_map] at hord
        have hφ0 : ((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x) ≠ 0 := by
          rw [eval₂_map, ← phi_embR_ιA]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hπ0)
        obtain ⟨h0, hc⟩ := coeff_zero_eval₂ (RingHom.id Ck) (p.φ R.x) hx ((tp pe.1).map (algebraMap ℚ Ck))
        rw [RingHom.comp_id] at h0 hc
        rw [eval₂_id, hπα] at hc
        have hpos : 1 ≤ (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order := by
          have h00 : 0 ≤ (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order := by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0] at h0; exact_mod_cast h0
          by_contra hlt
          have : (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order = 0 := by
            omega
          exact HahnSeries.coeff_orderTop_ne (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0, this]) hc
        rw [hord] at hpos
        have hj : 0 < -WithZero.log (Place.val inp.C (.inl v) (algebraMap ℚ[X] (FF inp.C) (tp pe.1))) := by
          by_contra hle; push Not at hle; nlinarith
        have hlt : Place.val inp.C (.inl v) (algebraMap ℚ[X] (FF inp.C) (tp pe.1)) < 1 := by
          rw [← WithZero.exp_log hvne, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
        have hmem : algebraMap ℚ[X] (OC inp.C) (tp pe.1) ∈ v.asIdeal :=
          (v.valuation_lt_one_iff_mem (K := FF inp.C) _).1 hlt
        obtain ⟨i, hi⟩ := listed_of_pi_mem F hS pe.1 hπm hπirr v hmem
        exact hun _ (by rw [resDivOf_s]; exact List.mem_map.2 ⟨pe, hpe, rfl⟩) _ (List.get_mem _ _) hi
      · simp

end Risch.AlgC.M1

import Risch.AlgC.M3.ResDivInfRes3
import Risch.AlgC.M1.ResDivSpec

/-!
# ADR 0060 stage S3: M3-K1 `resDiv_forall3` (M1-S19's realization conjunct on K1)

At every `DPlace` `p` over a place `P` with index `k`: `m · res_p(g − g₀) = k · wdivFun s mD P`, for
`resDivOf3 F inp = (m, s, mD)` on `S₁`:
- at a finite place, milestone 1's argument with its lemmas generalized in place (`res_listed_of`,
  `listed_of_pi_mem_of`, `up_decomp_of`, `DPlace.res_fin_of`);
- at a place at infinity, `inf_listed_of` (the fibre `fibreInfOf3` lists every place over `t = 0`)
  names its witness `i`, and `res_inf_listed3` gives `res_p = k·resInfQ3 qᵢ`, read as `mᵢ = m·resInfQ3 qᵢ`.
-/

section
namespace Risch.AlgC.M1
open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries
open scoped Differential
open Risch.AlgC.M3
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-resDiv_forall (`resDiv_forall`; source: M1-S19's realization conjunct).** Generated K1 text (ADR 0060 part 2). -/
theorem resDiv_forall3 (F : FactorDeliverable) {inp : AlgInput} (hS1 : S1K inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (P : Place inp.C) (k : ℕ) (hP : DOver R p P k) :
    ((resDivOf3 F inp).1 : Ck) * p.res (R.gVal - g0Val R) =
      (k : Ck) * (wdivFun inp.C (resDivOf3 F inp).2.1 (resDivOf3 F inp).2.2 P : Ck) := by
  classical
  obtain ⟨⟨hS, hd⟩, hres⟩ := hS1
  have hR : resRational3 inp = true := (resRational3_iff inp hS hd).2 hres
  obtain ⟨T, s, t, hT, hbT, hn2, hd2⟩ := kumSqf_data hS
  obtain ⟨T', hT', hsq⟩ := squarefree_of_kumSqf hS
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hd1 : 1 ≤ T'.natDegree := by omega
  have hirr : Irreducible R.fK := fK_irreducible3 R hS
  have hdeg := R.deg_of hirr
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  obtain ⟨hk, hD⟩ := hP
  have hsR := checkSuppP3_resDivOf3 F hS hd
  have hF := checkSuppP3_facts hsR
  have hm := checkMults_resDivOf3 F inp
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf3 inp.C hS (gOf inp) hd
  obtain ⟨hR0, -⟩ := herm_facts hh
  obtain ⟨-, hcop⟩ := herm_sound hh
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  -- the readings and `m`
  have hm1 : (resDivOf3 F inp).1 = denLcmL ((((resDivOf3 F inp).2.1.fins.map fun fw =>
      fw.places.map (resAt inp.C.n HW)).flatten) ++
      (infFactors3 (infData3 inp.C)).map (resInfQ3 inp)) := rfl
  cases P with
  | inr w' =>
    obtain ⟨i, hi, hwi⟩ := inf_listed_of inp.C hF w'
    have hi' : i < (infFactors3 (infData3 inp.C)).length := by
      rw [← fibreInfOf3_length]; exact hi
    rw [wdivFun_inr_of inp.C hF hm i hi w' hwi]
    have hres_eq := res_inf_listed3 hS hd hlen hR R p w' k hk hD i hi' hwi
    have hmD : (resDivOf3 F inp).2.2.inf.getD i 0 =
        (resInfQ3 inp ((infFactors3 (infData3 inp.C))[i]) * ((resDivOf3 F inp).1 : ℚ)).num := by
      show (((infFactors3 (infData3 inp.C)).map (resInfQ3 inp)).map fun q : ℚ =>
        (q * ((resDivOf3 F inp).1 : ℚ)).num).getD i 0 = _
      rw [List.map_map, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
      rfl
    have hqmem : resInfQ3 inp ((infFactors3 (infData3 inp.C))[i]) ∈
        (((resDivOf3 F inp).2.1.fins.map fun fw => fw.places.map (resAt inp.C.n HW)).flatten) ++
          (infFactors3 (infData3 inp.C)).map (resInfQ3 inp) :=
      List.mem_append_right _ (List.mem_map.2 ⟨_, List.getElem_mem hi', rfl⟩)
    have hdvd : (resInfQ3 inp ((infFactors3 (infData3 inp.C))[i])).den ∣ (resDivOf3 F inp).1 := by
      rw [hm1]; exact den_dvd_denLcmL _ hqmem
    rw [hres_eq, hmD, num_mul_cast hdvd]
    ring
  | inl v =>
    rcases listed_or (resDivOf3 F inp).2.1 v with ⟨kf, hkf, i, hi, hv⟩ | hun
    · -- a listed place
      have hkf' : kf < (factorQ HW.r.d).length := by
        have := hkf; rw [resDivOf3_s] at this; simpa using this
      set pe := (factorQ HW.r.d)[kf] with hpedef
      have hpe : pe ∈ factorQ HW.r.d := List.getElem_mem hkf'
      have hfk : (resDivOf3 F inp).2.1.fins[kf] = fibreOf F inp.C pe.1 := by
        simp only [resDivOf3_s, List.getElem_map]; rfl
      have hi' : i < (fibreOf F inp.C pe.1).places.length := by rw [← hfk]; exact hi
      have hv' : PlaceIs inp.C ((fibreOf F inp.C pe.1).places.get ⟨i, hi'⟩) v.asIdeal := by
        have := hv; simp only [hfk] at this; exact this
      have hresl := res_listed_of F hT' hsq hd1 hbT hd hlen R hirr (hres Ck L R) p pe hpe ⟨i, hi'⟩ v hv' k hk hD
      set q := resAt inp.C.n HW ((fibreOf F inp.C pe.1).places.get ⟨i, hi'⟩) with hq
      have hqs : (resDivOf3 F inp).2.2.fin = ((resDivOf3 F inp).2.1.fins.map fun fw =>
          fw.places.map (resAt inp.C.n HW)).map (·.map fun q : ℚ => (q * ((resDivOf3 F inp).1 : ℚ)).num) := rfl
      have hmD : ((resDivOf3 F inp).2.2.fin.getD kf []).getD i 0 = (q * ((resDivOf3 F inp).1 : ℚ)).num := by
        rw [hqs]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkf,
          Option.map_some, Option.getD_some, List.getElem?_eq_getElem hi]
        rw [hq]
        congr 2
        simp only [List.get_eq_getElem]
        exact congrArg (resAt inp.C.n HW) (List.getElem_of_eq (congrArg FibreW.places hfk) _)
      have hqmem : q ∈ (((resDivOf3 F inp).2.1.fins.map fun fw => fw.places.map (resAt inp.C.n HW)).flatten) ++
          (infFactors3 (infData3 inp.C)).map (resInfQ3 inp) := by
        refine List.mem_append_left _ ?_
        rw [List.mem_flatten]
        refine ⟨((resDivOf3 F inp).2.1.fins[kf]).places.map (resAt inp.C.n HW),
          List.mem_map.2 ⟨_, List.getElem_mem hkf, rfl⟩, ?_⟩
        rw [hfk]; exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩
      have hdvd : q.den ∣ (resDivOf3 F inp).1 := by rw [hm1]; exact den_dvd_denLcmL _ hqmem
      rw [hresl, wdivFun_inl_of inp.C hF hm kf hkf i hi v hv, hmD, num_mul_cast hdvd]
      ring
    · -- an unlisted place
      rw [wdivFun_inl_zero inp.C v hun, Int.cast_zero, mul_zero]
      have hx := order_x_nonneg R p v k hD
      rcases DPlace.cases R p with ⟨-, e, he, hse⟩ | ⟨e, he, hxe⟩
      swap
      · exfalso; rw [hxe] at hx; exact absurd hx (by norm_cast; omega)
      have hDsep : ((tp HW.r.d).map (algebraMap ℚ Ck)).Separable :=
        Polynomial.Separable.map (show (tp HW.r.d).Separable from hcop)
      obtain ⟨hup, -⟩ := up_decomp_of hT' hsq hd1 hd hlen R hdeg
      rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add,
        DPlace.res_fin_of R hdeg p hT' hx he hse inp.C.n (fun k => (tp (lget HW.r.c k)).map (algebraMap ℚ Ck)) hDsep]
      split_ifs with hDα
      · exfalso
        obtain ⟨pe, hpe, hπα⟩ := factor_root hR0 hDα
        obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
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
        obtain ⟨i, hi⟩ := listed_of_pi_mem_of F hT' hbT pe.1 hπm hπirr v hmem
        exact hun _ (by rw [resDivOf3_s]; exact List.mem_map.2 ⟨pe, hpe, rfl⟩) _ (List.get_mem _ _) hi
      · simp
end Risch.AlgC.M1
end

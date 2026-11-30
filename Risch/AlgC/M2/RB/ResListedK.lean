import Risch.AlgC.M2.RB.ResDivK
import Risch.AlgC.M1.ResDivListed

/-!
# ADR 0058 part B, B3: milestone 1's `res_listed` without rational residues

`res_listed_gen`: on G5's curves with `den ≠ 0` (no rationality), at a `DPlace` over a listed place `w`
of the remainder's fibre (index `k`), the residue of the `y^{≥1}` part is `k·r_w(θ)`, `r_w` the residue
polynomial (`resPolyAt`) and `θ` the root of `μ_w` with `α(θ) = x(p)`, `y₀(θ) = y(p)` (milestone 1's
`exists_theta`). Milestone 1's proof up to its rationality step, verbatim.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

theorem res_listed_gen (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d)
    (i : Fin (fibreOf F inp.C pe.1).places.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C ((fibreOf F inp.C pe.1).places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    ∃ θ : Ck, (tp ((fibreOf F inp.C pe.1).places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      evθ θ ((fibreOf F inp.C pe.1).places.get i).α = (p.φ R.x).coeff 0 ∧
      evθ θ (lget ((fibreOf F inp.C pe.1).places.get i).ys 0) = (p.φ R.y).coeff 0 ∧
      p.res (R.gVal - g0Val R) =
        (k : Ck) * evθ θ (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
          ((fibreOf F inp.C pe.1).places.get i)) := by
  classical
  obtain ⟨T, hT, hn2, -⟩ := infData_facts hS
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf inp.C hS (gOf inp) hd
  obtain ⟨hR0, hbez⟩ := herm_facts hh
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDsep : (mC (tp HW.r.d)).Separable :=
    Polynomial.Separable.map (show (tp HW.r.d).Separable from hcop)
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
  have hfw : checkFibre inp.C (powB inp.C.n) (fibreOf F inp.C pe.1) = true := checkFibre_fibreOf F _ hS _ hπm hπirr
  have pc : PlaceCheck inp.C (powB inp.C.n) (fibreOf F inp.C pe.1).π ((fibreOf F inp.C pe.1).places.get i) := placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ _))
  have hfπ : (fibreOf F inp.C pe.1).π = pe.1 := fibreOf_π F _ _
  have hys : 0 < ((fibreOf F inp.C pe.1).places.get i).ys.length := by
    have := (fibreOfN_prec F inp.C hS pe.1 2 le_rfl ((fibreOf F inp.C pe.1).places.get i) (by rw [← fibreOf_eq]; exact List.get_mem _ _)).1
    omega
  -- `x` is finite at `p`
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
  have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφx0, hxord]
    exact_mod_cast (by nlinarith)
  rcases DPlace.cases R p with ⟨-, e, he, hse⟩ | ⟨e, he, hxe⟩
  swap
  · exfalso; rw [hxe] at hx; exact absurd hx (by norm_cast; omega)
  set α := (p.φ R.x).coeff 0 with hα
  set β := (p.φ R.y).coeff 0 with hβ
  -- the centre
  obtain ⟨θ, hθ, hθα, hθβ⟩ := exists_theta hS R p (fibreOf F inp.C pe.1) hfw i hys v hv k hk hD
  -- `π(x)`: order `e_w` at `v`, `e_p` at `p`
  obtain ⟨j, hj, hjpe⟩ := List.getElem_of_mem hpe
  have hsR := checkSuppP_resDivOf F hS hd
  have hjl : j < (resDivOf F inp).2.1.fins.length := by rw [resDivOf_s]; simpa using hj
  have hs1 := checkSuppP_single hsR j hjl
  have hfj : (resDivOf F inp).2.1.fins[j] = fibreOf F inp.C pe.1 := by
    simp only [resDivOf_s, List.getElem_map]
    exact congrArg (fun q : PQ × ℕ => fibreOf F inp.C q.1) hjpe
  simp only [hfj] at hs1
  have hvπ := val_piPow_listed hS ⟨[(fibreOf F inp.C pe.1)], (resDivOf F inp).2.1.inf⟩ hs1 0 (by simp) i i.2 [1] rfl v hv
  have hpi : tp (piPow ([(fibreOf F inp.C pe.1)].map (·.π)) [1]) = tp pe.1 := by simp [piPow, hfπ]
  rw [hpi] at hvπ
  have hπ0 : algebraMap ℚ[X] (FF inp.C) (tp pe.1) ≠ 0 := by
    intro h0; exact hπirr.ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hπord := hD _ _ hπ0 hvπ
  rw [phi_embR_ιA, ← eval₂_map] at hπord
  change _ = (k : ℤ) * ((((fibreOf F inp.C pe.1).places.get i).e * [1].getD 0 0 : ℕ) : ℤ) at hπord
  have hφπ0 : (mC (tp pe.1)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x) ≠ 0 := by
    rw [eval₂_map, ← phi_embR_ιA]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hπ0)
  have hew1 : 1 ≤ ((((fibreOf F inp.C pe.1).places.get i).e : ℕ) : ℤ) := by have := pc.e_pos; omega
  -- `π(α) = 0`
  have hπα : (mC (tp pe.1)).eval α = 0 := by
    obtain ⟨-, hc⟩ := coeff_zero_eval₂ (RingHom.id Ck) (p.φ R.x) hx (mC (tp pe.1))
    rw [RingHom.comp_id, eval₂_id] at hc
    rw [← hc]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [hπord]
    simp only [List.getD_cons_zero, mul_one]
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    push_cast; nlinarith
  have hπsep : (mC (tp pe.1)).Separable := (hπirr.separable).map
  have hep : (e : ℤ) = (k : ℤ) * ((((fibreOf F inp.C pe.1).places.get i).e * [1].getD 0 0 : ℕ) : ℤ) := by
    have h1 := orderTop_eval_simple (mC (tp pe.1)) hπsep (p.φ R.x) hx hπα
    rw [hse, ← HahnSeries.order_eq_orderTop_of_ne_zero hφπ0, hπord] at h1
    exact_mod_cast h1.symm
  simp only [List.getD_cons_zero, mul_one] at hep
  -- `D(α) = 0`
  have hDα : (mC (tp HW.r.d)).eval α = 0 := by
    obtain ⟨c, hc⟩ := pi_dvd_factorQ hR0 hpe
    rw [hc, Polynomial.map_mul, eval_mul, hπα, zero_mul]
  -- the residue formula
  obtain ⟨hup, -⟩ := up_decomp hS hd hlen R
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add,
    DPlace.res_fin hS R p hT hx he hse inp.C.n (fun k => mC (tp (lget HW.r.c k))) hDsep, if_pos hDα]
  -- `1/D′(α) = t(α)`
  have htα : (mC (tp HW.t)).eval α * (derivative (mC (tp HW.r.d))).eval α = 1 := by
    have := congrArg (fun q => (mC q).eval α) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
      eval_one] at this
    rw [← hHW, hDα, mul_zero, zero_add, ← Polynomial.derivative_map] at this
    exact this
  -- the reading
  set V := pC (((fibreOf F inp.C pe.1).places.get i).e : ℚ) * gAtK ((fibreOf F inp.C pe.1).places.get i).μ ((fibreOf F inp.C pe.1).places.get i).α (((fibreOf F inp.C pe.1).places.get i).ys.headD 0) inp.C.n HW.r.c * evK ((fibreOf F inp.C pe.1).places.get i).μ ((fibreOf F inp.C pe.1).places.get i).α HW.t with hV
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have : Fact (Irreducible (tp ((fibreOf F inp.C pe.1).places.get i).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hVθ : evθ θ V = (((fibreOf F inp.C pe.1).places.get i).e : Ck) * gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget HW.r.c k)) α β *
      (mC (tp HW.t)).eval α := by
    rw [hV, evθ_mul, evθ_mul, evθ_pC, eval_gAtK hμm hθ, eval_evK hμm hθ, hθα, headD_eq_lget, hθβ,
      map_natCast]
  refine ⟨θ, hθ, hθα, hθβ, ?_⟩
  rw [Risch.AlgC.M2.resPolyAt, eval_nred hμm hθ, ← hV, hVθ,
    show ((e : ℤ) : Ck) = (k : Ck) * (((fibreOf F inp.C pe.1).places.get i).e : Ck) by exact_mod_cast hep]
  rw [div_eq_mul_inv, eq_inv_of_mul_eq_one_left htα]
  simp only [gAt]
  ring

end Risch.AlgC.M1

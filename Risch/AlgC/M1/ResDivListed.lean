import Risch.AlgC.M1.ResDivHelp
import Risch.AlgC.M1.ResZeroIff
import Risch.AlgC.M1.ResRational
import Risch.GCInt5.Char

/-!
# ADR 0054 stage M1e: the residue at a place over a listed place (M1-S19)

For `p` over the place `v` of the witness `w` of `fibreOf F C π` (`π` a factor of `D`), with index
`k`: `res_p(g − g₀) = k·q_w`, `q_w = resAt w` the run's reading (`res_listed`).
- `p` is finite (`x` is integral at `v`), centred at `(α_w(θ), β_w(θ))` for a root `θ` of `μ_w`
  (`exists_theta`);
- `π(x)` has order `e_w` at `v` and `e_p` at `p` (a simple root), so `e_p = k·e_w`;
- `D(α_p) = 0` (`π ∣ D`), so `res_p = e_p·gAt(α_p, β_p)/D′(α_p)` (`DPlace.res_fin`), and
  `1/D′(α_p) = t(α_p)` (`s·D + t·D′ = 1`);
- on `S₁` that value is rational (`roots_of_res_rat`), so the reading is exact (`rat_val`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- `res_listed` from its inputs (generalized in place, ADR 0060 S3). -/
theorem res_listed_of (F : FactorDeliverable) {inp : AlgInput} {T s t : PQ} (hT : superF inp.C = some T) (hsq : Squarefree (tp T))
    (hd1 : 1 ≤ T.natDegree) (hbT : s * T + t * CPolynomial.derivative T = 1) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (hirr : Irreducible R.fK) (hres : ∀ p : DPlace Ck L, p.res R.gVal ∈ Set.range (algebraMap ℚ Ck))
    (p : DPlace Ck L) (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d)
    (i : Fin (fibreOf F inp.C pe.1).places.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C ((fibreOf F inp.C pe.1).places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    p.res (R.gVal - g0Val R) =
      (k : Ck) * algebraMap ℚ Ck (resAt inp.C.n (hermOf inp.C (gOf inp)) ((fibreOf F inp.C pe.1).places.get i)) := by
  classical
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  have hdeg := R.deg_of hirr
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf inp) hd
  obtain ⟨hR0, hbez⟩ := herm_facts hh
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDsep : (mC (tp HW.r.d)).Separable :=
    Polynomial.Separable.map (show (tp HW.r.d).Separable from hcop)
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
  have hfw : checkFibre inp.C (powB inp.C.n) (fibreOf F inp.C pe.1) = true := checkFibre_fibreOf_of F hT hbT _ hπm hπirr
  have pc : PlaceCheck inp.C (powB inp.C.n) (fibreOf F inp.C pe.1).π ((fibreOf F inp.C pe.1).places.get i) := placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ _))
  have hfπ : (fibreOf F inp.C pe.1).π = pe.1 := fibreOf_π F _ _
  have hys : 0 < ((fibreOf F inp.C pe.1).places.get i).ys.length := by
    have := (fibreOfN_prec_of F inp.C hn2 pe.1 2 le_rfl ((fibreOf F inp.C pe.1).places.get i) (by rw [← fibreOf_eq]; exact List.get_mem _ _)).1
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
  obtain ⟨θ, hθ, hθα, hθβ⟩ := exists_theta_of hT R p (fibreOf F inp.C pe.1) hfw i hys v hv k hk hD
  -- `π(x)`: order `e_w` at `v`, `e_p` at `p`
  have hvπ := val_piPow_listed_of hn2 (checkC01_basis (checkC01_mcPow_of hT))
    ⟨[(fibreOf F inp.C pe.1)], default⟩
    (by intro fw hfw'; rw [List.mem_singleton] at hfw'; subst hfw'; exact hfw)
    (by intro i j hi hj hij; simp only [List.length_singleton] at hi hj; omega) 0 (by simp) i i.2 [1] rfl v hv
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
  obtain ⟨hup, -⟩ := up_decomp_of hT hsq hd1 hd hlen R hdeg
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add,
    DPlace.res_fin_of R hdeg p hT hx he hse inp.C.n (fun k => mC (tp (lget HW.r.c k))) hDsep, if_pos hDα]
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
  -- rational on `S₁`
  obtain ⟨-, hU⟩ := roots_of_res_rat_of hT hsq hd1 hd hlen hT R hirr hdeg hres
  have hrat : gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget HW.r.c k)) α β /
      (mC (tp HW.r.d)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck) := by
    refine hU α ((mem_roots (hDsep.ne_zero)).2 hDα) β ?_
    obtain ⟨-, hYn⟩ := DPlace.y_reg_of R hdeg p hT hx
    rw [mem_roots (X_pow_sub_C_ne_zero (by omega) _), IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
      ← hYn, sub_self]
  have hD'0 : (mC (tp HW.r.d)).derivative.eval α ≠ 0 := by
    intro h0; rw [h0, mul_zero] at htα; exact zero_ne_one htα
  have hVrat : evθ θ V ∈ Set.range (algebraMap ℚ Ck) := by
    obtain ⟨q, hq⟩ := hrat
    refine ⟨(((fibreOf F inp.C pe.1).places.get i).e : ℚ) * q, ?_⟩
    rw [hVθ, map_mul, hq, map_natCast, div_eq_mul_inv, mul_assoc,
      eq_inv_of_mul_eq_one_left htα]
  have hisRat : isRat ((fibreOf F inp.C pe.1).places.get i).μ V = true := by
    by_contra hno
    exact eval_not_rat (Fact.out : Irreducible (tp ((fibreOf F inp.C pe.1).places.get i).μ)) hμm (by simpa using hno) θ hθ hVrat
  have hread := rat_val hμm hisRat θ hθ
  change evθ θ V = _ at hread
  -- assemble
  have hres_eq : resAt inp.C.n HW ((fibreOf F inp.C pe.1).places.get i) = (nred ((fibreOf F inp.C pe.1).places.get i).μ V).coeff 0 := rfl
  rw [hres_eq, ← hread, hVθ, show ((e : ℤ) : Ck) = (k : Ck) * (((fibreOf F inp.C pe.1).places.get i).e : Ck) by exact_mod_cast hep]
  rw [div_eq_mul_inv, eq_inv_of_mul_eq_one_left htα]
  simp only [gAt]
  ring

/-- **The residue at a place over a listed place.** -/
theorem res_listed (F : FactorDeliverable) {inp : AlgInput} (hS1 : S1 inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d)
    (i : Fin (fibreOf F inp.C pe.1).places.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C ((fibreOf F inp.C pe.1).places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    p.res (R.gVal - g0Val R) =
      (k : Ck) * algebraMap ℚ Ck (resAt inp.C.n (hermOf inp.C (gOf inp)) ((fibreOf F inp.C pe.1).places.get i)) := by
  obtain ⟨hS, hd, hres⟩ := hS1
  obtain ⟨T, s, t, hT, hsq, hd1, hbez⟩ := superM1_in hS
  exact res_listed_of F hT hsq hd1 hbez hd hlen R (R.fK_irreducible hS) (hres Ck L R) p pe hpe i v hv k hk hD

end Risch.AlgC.M1

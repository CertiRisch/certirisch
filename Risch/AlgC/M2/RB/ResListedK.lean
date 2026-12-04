import Risch.AlgC.M2.RB.ResDivK
import Risch.AlgC.M1.ResDivListed
import Risch.AlgC.M1.ResDivTheta

/-!
# ADR 0058 part B, B3: milestone 1's `res_listed` without rational residues

`res_listed_gen`: on G5's curves with `den ≠ 0` (no rationality), at a `DPlace` over a listed place `w`
of the remainder's fibre (index `k`), the residue of the `y^{≥1}` part is `k·r_w(θ)`, `r_w` the residue
polynomial (`resPolyAt`) and `θ` the root of `μ_w` with `α(θ) = x(p)`, `y₀(θ) = y(p)` (milestone 1's
`exists_theta`, here `exists_theta_eq`, which names the root: the value at `p` of the residue
generator). Milestone 1's proof up to its rationality step, verbatim.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

omit [IsAlgClosed Ck] in
/-- `exists_theta_eq` from its inputs (generalized in place, ADR 0060 S3). -/
theorem exists_theta_eq_of {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hC01 : checkC01 inp.C (powB inp.C.n) (mcPow inp.C) = true) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (fw : FibreW) (hfw : checkFibre inp.C (powB inp.C.n) fw = true) (i : Fin fw.places.length)
    (hys : 0 < (fw.places.get i).ys.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C (fw.places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    ∃ θ : Ck, θ = (p.φ (embR R (zOC (checkC01_basis (hC01))
        (fw.places.get i).resgen).1)).coeff 0 ∧
      (tp (fw.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      evθ θ (fw.places.get i).α = (p.φ R.x).coeff 0 ∧
      evθ θ (lget (fw.places.get i).ys 0) = (p.φ R.y).coeff 0 := by
  classical
  set w := fw.places.get i with hwdef
  have hmax := checkC01_basis (hC01)
  have pc : PlaceCheck inp.C (powB inp.C.n) fw.π w := placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ _))
  have : Fact (Irreducible (tp w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := val_bridge_of inp.C (powB inp.C.n) (mcPow inp.C) hmax fw hfw i
  have hvv : v = v0 := (huniq v).1 hv
  subst hvv
  have hεw : IsExpansion inp.C w (RingEquiv.refl _) ε := hε
  set Φ : FF inp.C →+* LaurentSeries Ck := p.φ.comp (embR R) with hΦ
  -- orders scale by `k`
  have hord : ∀ z : FF inp.C, z ≠ 0 → (Φ z).order = (k : ℤ) * (ε z).order := by
    intro z hz
    have hεz : ε z ≠ 0 := (map_ne_zero ε).2 hz
    refine hD z _ hz (val_eq_of_bridge _ ?_ (hbr z))
    exact (HahnSeries.order_eq_orderTop_of_ne_zero hεz).symm
  -- Lemma A: positive order at `w` gives positive order at `p`
  have hA : ∀ z : FF inp.C, (0 : WithTop ℤ) ≤ (ε z).orderTop →
      (0 : WithTop ℤ) ≤ (Φ z).orderTop ∧ ((ε z).coeff 0 = 0 → (Φ z).coeff 0 = 0) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp
    have hεz : ε z ≠ 0 := (map_ne_zero ε).2 hz0
    have hΦz : Φ z ≠ 0 := (map_ne_zero Φ).2 hz0
    have h0 : 0 ≤ (ε z).order := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hεz] at hz; exact_mod_cast hz
    have hΦo := hord z hz0
    refine ⟨?_, fun hc => ?_⟩
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hΦz, hΦo]; exact_mod_cast (by positivity)
    · have h1 : 1 ≤ (ε z).order := by
        by_contra hlt
        have h00 : (ε z).order = 0 := by omega
        exact HahnSeries.coeff_orderTop_ne
          (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hεz, h00]) hc
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [hΦo]; nlinarith
  -- the rational coefficients
  have hΦq : Φ.comp (algebraMap ℚ (FF inp.C)) = (HahnSeries.C (Γ := ℤ) (R := Ck)).comp (algebraMap ℚ Ck) :=
    ratHom_eq _ _
  have hεq : ε.comp (algebraMap ℚ (FF inp.C)) =
      (HahnSeries.C (Γ := ℤ) (R := Kμ w.μ)).comp (algebraMap ℚ (Kμ w.μ)) := ratHom_eq _ _
  -- the residue generator
  set zrg := (zOC hmax w.resgen).1 with hzrg
  have hzε : ε zrg = HahnSeries.ofPowerSeries ℤ _ (sigmaW hεw (zOC hmax w.resgen)) :=
    (ofPS_sigma _ _ _ (zOC hmax w.resgen)).symm
  have hz0 : (0 : WithTop ℤ) ≤ (ε zrg).orderTop := orderTop_nonneg hεw (zOC hmax w.resgen)
  have hzc : (ε zrg).coeff 0 = AdjoinRoot.root (tp w.μ) := by
    rw [hzε, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      resgen_value hεw hmax hμm (by omega) _ pc.resgen.1.1 pc.resgen.2]
  set θ := (Φ zrg).coeff 0 with hθ
  have hΦz0 := (hA zrg hz0).1
  have hmkg : ∀ r : ℚ[X], AdjoinRoot.mk (tp w.μ) r = r.eval₂ (algebraMap ℚ (Kμ w.μ)) (AdjoinRoot.root _) := by
    intro r
    conv_lhs => rw [← r.eval₂_C_X]
    rw [hom_eval₂, ratHom_eq ((AdjoinRoot.mk (tp w.μ)).comp Polynomial.C) (algebraMap ℚ _), AdjoinRoot.mk_X]
  -- polynomials in `z_rg`
  have key : ∀ (z : FF inp.C) (r : ℚ[X]), (0 : WithTop ℤ) ≤ (ε z).orderTop →
      (ε z).coeff 0 = AdjoinRoot.mk (tp w.μ) r → (Φ z).coeff 0 = r.eval₂ (algebraMap ℚ Ck) θ := by
    intro z r hz hc
    set zr := r.eval₂ (algebraMap ℚ (FF inp.C)) zrg
    have hεr : ε zr = r.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Kμ w.μ)).comp (algebraMap ℚ (Kμ w.μ))) (ε zrg) := by
      rw [hom_eval₂, hεq]
    have hΦr : Φ zr = r.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp (algebraMap ℚ Ck)) (Φ zrg) := by
      rw [hom_eval₂, hΦq]
    obtain ⟨hεr0, hεrc⟩ := coeff_zero_eval₂ (algebraMap ℚ (Kμ w.μ)) (ε zrg) hz0 r
    obtain ⟨-, hΦrc⟩ := coeff_zero_eval₂ (algebraMap ℚ Ck) (Φ zrg) hΦz0 r
    rw [← hεr] at hεr0 hεrc
    rw [← hΦr] at hΦrc
    rw [hzc, ← hmkg] at hεrc
    have hdiff := hA (z - zr) (by
      rw [map_sub]; exact le_trans (le_min hz (by simpa using hεr0)) HahnSeries.min_orderTop_le_orderTop_sub)
    have := hdiff.2 (by rw [map_sub, HahnSeries.coeff_sub, hc, hεrc, sub_self])
    rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at this
    rw [this, hΦrc]
  -- `θ` is a root of `μ`
  have hroot : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0 := by
    set zμ := (tp w.μ).eval₂ (algebraMap ℚ (FF inp.C)) zrg
    have hεμ : ε zμ = (tp w.μ).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Kμ w.μ)).comp (algebraMap ℚ (Kμ w.μ)))
        (ε zrg) := by rw [hom_eval₂, hεq]
    have hΦμ : Φ zμ = (tp w.μ).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp (algebraMap ℚ Ck)) (Φ zrg) := by
      rw [hom_eval₂, hΦq]
    obtain ⟨h1, h2⟩ := coeff_zero_eval₂ (algebraMap ℚ (Kμ w.μ)) (ε zrg) hz0 (tp w.μ)
    obtain ⟨-, h3⟩ := coeff_zero_eval₂ (algebraMap ℚ Ck) (Φ zrg) hΦz0 (tp w.μ)
    rw [← hεμ] at h1 h2
    rw [← hΦμ] at h3
    have := key zμ 0 h1 (by rw [h2, hzc, ← hmkg, AdjoinRoot.mk_self, map_zero])
    rw [eval₂_zero] at this
    rw [← h3]; exact this
  refine ⟨θ, rfl, hroot, ?_, ?_⟩
  · -- `x`
    have hx := key (xF inp.C) (tp w.α) ?_ ?_
    · rw [hΦ, RingHom.comp_apply, embR_x] at hx; exact hx.symm
    · rw [xF_eq_algebraMap]; exact orderTop_nonneg hεw (algebraMap ℚ[X] (OC inp.C) X)
    · have he : w.e ≠ 0 := by have := pc.e_pos; omega
      rw [hεw.1]
      simp [PlaceW.xSeries]
      rw [HahnSeries.coeff_single_of_ne (by exact_mod_cast he.symm)]
  · -- `y`
    have hy := key (yF inp.C) (tp (lget w.ys 0)) (orderTop_nonneg hεw (yOC inp.C)) (by
      have := hεw.2.1 0 hys; simpa using this)
    rw [hΦ, RingHom.comp_apply, embR_y] at hy; exact hy.symm

/-- `res_listed_gen` from its inputs (generalized in place, ADR 0060 S3). -/
theorem res_listed_gen_of (F : FactorDeliverable) {inp : AlgInput} {T s t : PQ} (hT : superF inp.C = some T) (hsq : Squarefree (tp T))
    (hd1 : 1 ≤ T.natDegree) (hbT : s * T + t * CPolynomial.derivative T = 1) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (hirr : Irreducible R.fK)
    (p : DPlace Ck L) (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d)
    (i : Fin (fibreOf F inp.C pe.1).places.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C ((fibreOf F inp.C pe.1).places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    ∃ θ : Ck, θ = (p.φ (embR R (zOC (checkC01_basis (checkC01_mcPow_of hT))
        ((fibreOf F inp.C pe.1).places.get i).resgen).1)).coeff 0 ∧
      (tp ((fibreOf F inp.C pe.1).places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      evθ θ ((fibreOf F inp.C pe.1).places.get i).α = (p.φ R.x).coeff 0 ∧
      evθ θ (lget ((fibreOf F inp.C pe.1).places.get i).ys 0) = (p.φ R.y).coeff 0 ∧
      p.res (R.gVal - g0Val R) =
        (k : Ck) * evθ θ (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
          ((fibreOf F inp.C pe.1).places.get i)) := by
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
  obtain ⟨θ, hθdef, hθ, hθα, hθβ⟩ := exists_theta_eq_of (checkC01_mcPow_of hT) R p (fibreOf F inp.C pe.1) hfw i hys v hv k hk hD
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
  refine ⟨θ, hθdef, hθ, hθα, hθβ, ?_⟩
  rw [Risch.AlgC.M2.resPolyAt, eval_nred hμm hθ, ← hV, hVθ,
    show ((e : ℤ) : Ck) = (k : Ck) * (((fibreOf F inp.C pe.1).places.get i).e : Ck) by exact_mod_cast hep]
  rw [div_eq_mul_inv, eq_inv_of_mul_eq_one_left htα]
  simp only [gAt]
  ring

/-- **M1's `exists_theta` with its root named** (`θ` is the value at `p` of the residue generator;
proof verbatim). -/
theorem exists_theta_eq {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (fw : FibreW) (hfw : checkFibre inp.C (powB inp.C.n) fw = true) (i : Fin fw.places.length)
    (hys : 0 < (fw.places.get i).ys.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C (fw.places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    ∃ θ : Ck, θ = (p.φ (embR R (zOC (checkC01_basis (checkC01_mcPow inp.C hS))
        (fw.places.get i).resgen).1)).coeff 0 ∧
      (tp (fw.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      evθ θ (fw.places.get i).α = (p.φ R.x).coeff 0 ∧
      evθ θ (lget (fw.places.get i).ys 0) = (p.φ R.y).coeff 0 := by
  exact exists_theta_eq_of (checkC01_mcPow inp.C hS) R p fw hfw i hys v hv k hk hD

theorem res_listed_gen (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d)
    (i : Fin (fibreOf F inp.C pe.1).places.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C ((fibreOf F inp.C pe.1).places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    ∃ θ : Ck, θ = (p.φ (embR R (zOC (checkC01_basis (checkC01_mcPow inp.C hS))
        ((fibreOf F inp.C pe.1).places.get i).resgen).1)).coeff 0 ∧
      (tp ((fibreOf F inp.C pe.1).places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      evθ θ ((fibreOf F inp.C pe.1).places.get i).α = (p.φ R.x).coeff 0 ∧
      evθ θ (lget ((fibreOf F inp.C pe.1).places.get i).ys 0) = (p.φ R.y).coeff 0 ∧
      p.res (R.gVal - g0Val R) =
        (k : Ck) * evθ θ (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
          ((fibreOf F inp.C pe.1).places.get i)) := by
  obtain ⟨T, s, t, hT, hsq, hd1, hbez⟩ := superM1_in hS
  exact res_listed_gen_of F hT hsq hd1 hbez hd hlen R (R.fK_irreducible hS) p pe hpe i v hv k hk hD

end Risch.AlgC.M1

import Risch.AlgC.M1.ResDivLocal
import Risch.AlgC.M1.PrinVal

/-!
# ADR 0054 stage M1e: a `DPlace` over a listed place is centred at the witness, under a root of `μ`

If `p` lies over the place `v` of a witness `w` (orders scale by `k ≥ 1`), then some root `θ` of
`μ_w` in `Ck` has `α_w(θ) = x(p)` and `y_w(0)(θ) = y(p)` (`exists_theta`). The root is the value at
`p` of the residue generator `z_rg` (whose value at `w` is `θ`, `resgen_value`): an element whose
value at `w` is `r(θ)` differs from `r(z_rg)` by an element of positive order at `v`, hence at `p`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries

local notation "tp" => CPolynomial.toPoly

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)]

lemma ratHom_eq {A : Type*} [Semiring A] (f g : ℚ →+* A) : f = g := RingHom.ext_rat f g

/-- `exists_theta` from its inputs (generalized in place, ADR 0060 S3). -/
theorem exists_theta_of {T : PQ} (hT : superF inp.C = some T) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (fw : FibreW) (hfw : checkFibre inp.C (powB inp.C.n) fw = true) (i : Fin fw.places.length)
    (hys : 0 < (fw.places.get i).ys.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C (fw.places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    ∃ θ : Ck, (tp (fw.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      evθ θ (fw.places.get i).α = (p.φ R.x).coeff 0 ∧
      evθ θ (lget (fw.places.get i).ys 0) = (p.φ R.y).coeff 0 := by
  classical
  set w := fw.places.get i with hwdef
  have hmax := checkC01_basis (checkC01_mcPow_of hT)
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
  refine ⟨θ, hroot, ?_, ?_⟩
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

/-- **The centre of a place over a witnessed place.** -/
theorem exists_theta (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (fw : FibreW) (hfw : checkFibre inp.C (powB inp.C.n) fw = true) (i : Fin fw.places.length)
    (hys : 0 < (fw.places.get i).ys.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C (fw.places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    ∃ θ : Ck, (tp (fw.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      evθ θ (fw.places.get i).α = (p.φ R.x).coeff 0 ∧
      evθ θ (lget (fw.places.get i).ys 0) = (p.φ R.y).coeff 0 := by
  obtain ⟨T, hT, -⟩ := infData_facts hS
  exact exists_theta_of hT R p fw hfw i hys v hv k hk hD

end Risch.AlgC.M1

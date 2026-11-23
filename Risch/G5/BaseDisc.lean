import Risch.G5.SheetZeroDiv

/-!
# ADR 0038 P6, part 2: the base fibre's disc place is `A`

On the base fibre (`π = x − x_A`), a place passing `inDisc` is `A`'s (`disc_place_base`): it has a
point `(x_A, η)` with `ηⁿ = f(x_A)` and `η` close to `y_A`, so `η = y_A`, and `A`'s place is the
kernel of evaluation at `(x_A, y_A)` (its residue field is `ℚ`). `A` itself need not pass `inDisc`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

theorem disc_place_base_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (hB : BasisFacts C B mc) (fw : FibreW)
    (hfw : checkFibre C B fw = true) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hπA : CPolynomial.toPoly fw.π = X - Polynomial.C xA) (j : Fin fw.places.length)
    (hdA : (fw.places.get j).μ.natDegree = 1) (hratA : ratPt (fw.places.get j) = (xA, yA))
    (i : Fin fw.places.length) (hi : inDisc p xA yA (fw.places.get i) = true) : i = j := by
  classical
  have hmax := hB
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hp' := hp
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hp2⟩, hmod⟩, -⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1 := by
    have hpn0 : ¬ p ∣ C.n := by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      rcases Nat.lt_or_ge p C.n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
      · have : p = C.n := le_antisymm hle hge
        rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
    rw [show ((C.n : ℕ) : 𝕂) = algebraMap ℚ_[p] 𝕂 (C.n : ℚ_[p]) by simp, norm_algebraMap_Qp]
    have h1 := Padic.norm_int_le_one (p := p) (C.n : ℤ)
    have h2 : ¬ ‖((C.n : ℤ) : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hpn0
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.1 h2)
  obtain ⟨P, hinj, hP, -, -⟩ := fibre_complete_of_basis B mc hB fw hfw
  have hyA1 : ‖algebraMap ℚ 𝕂 yA‖ = 1 := norm_eq_one_of_pUnit _ hyA
  -- each disc place has a point over every root of `π`, with `y` close to `y_A`
  have hpoint : ∀ k : Fin fw.places.length, inDisc p xA yA (fw.places.get k) = true →
      ∀ ρ : 𝕂, aeval ρ (CPolynomial.toPoly fw.π) = 0 →
      ∃ (ε : FF C →+* LaurentSeries (Kμ (fw.places.get k).μ))
        (hε : IsExpansion C (fw.places.get k) (RingEquiv.refl _) ε)
        (_ : Fact (Irreducible (CPolynomial.toPoly (fw.places.get k).μ)))
        (σ : Kμ (fw.places.get k).μ →+* 𝕂) (he : 1 ≤ (fw.places.get k).e)
        (hys : 0 < (fw.places.get k).ys.length),
        σ (ev _ (fw.places.get k).α) = ρ ∧
        ‖σ (ev _ (lget (fw.places.get k).ys 0)) - algebraMap ℚ 𝕂 yA‖ < 1 ∧
        placeW hε = P k ∧
        RingHom.ker (evPt C f hf gw hgw (σ (ev _ (fw.places.get k).α))
          (σ (ev _ (lget (fw.places.get k).ys 0))) (ys_pow_lift hε f hf he hys σ)) = P k := by
    intro k hk ρ hρ
    obtain ⟨ε, hε, hv⟩ := hP k
    have pc : PlaceCheck C B fw.π (fw.places.get k) :=
      placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ k))
    have hF : Fact (Irreducible (CPolynomial.toPoly (fw.places.get k).μ)) :=
      ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    have hys : 0 < (fw.places.get k).ys.length := by have := pc.unif.1; omega
    simp only [inDisc, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨-, -⟩, hny⟩ := hk
    have hdeq : (CPolynomial.toPoly (fw.places.get k).μ).natDegree =
        (CPolynomial.toPoly fw.π).natDegree :=
      le_antisymm (natDegree_mu_le hε f hf gw hgw hmax pc hys yA hyA hpn hny) (natDegree_pi_le pc)
    have hprod := map_pi_eq_prod hε f hf gw hgw hmax pc hys yA hyA hpn hny hdeq
    have hρ' : ((CPolynomial.toPoly fw.π).map (algebraMap ℚ 𝕂)).eval ρ = 0 := by
      rw [eval_map, ← aeval_def]; exact hρ
    rw [hprod, eval_prod, Finset.prod_eq_zero_iff] at hρ'
    obtain ⟨θ, hθ, hθ0⟩ := hρ'
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hθ0
    have hθμ := mem_rootsμ hθ
    refine ⟨ε, hε, hF, sθ θ hθμ, pc.e_pos, hys, ?_, ?_, (eq_placeW hmax pc hε hv).symm, ?_⟩
    · rw [sθ_ev]; exact hθ0.symm
    · have := norm_lt_one_of_nilP _ _ hny θ hθμ
      rwa [CPolynomial.toPoly_sub, map_sub, pC, CPolynomial.C_toPoly, aeval_C, ← sθ_ev θ hθμ] at this
    · rw [ker_evPt hε f hf gw hgw pc.e_pos hys, (eq_placeW hmax pc hε hv).symm]
  -- the root `x_A` of `π`
  have hρ : aeval (algebraMap ℚ 𝕂 xA) (CPolynomial.toPoly fw.π) = 0 := by
    rw [hπA]; simp
  obtain ⟨εi, hεi, hFi, σi, hei, hysi, hαi, hyi, -, hki⟩ := hpoint i hi _ hρ
  -- `A`'s point is `(x_A, y_A)` exactly
  obtain ⟨εj, hεj, hvj⟩ := hP j
  have pcj : PlaceCheck C B fw.π (fw.places.get j) :=
    placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ j))
  have hFj : Fact (Irreducible (CPolynomial.toPoly (fw.places.get j).μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pcj.μIrr⟩
  have hμj := mu_eq_of_deg_one (monic_of_checkIrrQZ pcj.μIrr) hdA
  set σj : Kμ (fw.places.get j).μ →+* 𝕂 := (algebraMap ℚ 𝕂).comp (evR _ hμj) with hσj
  have hysj : 0 < (fw.places.get j).ys.length := by have := pcj.unif.1; omega
  have hαj : σj (ev _ (fw.places.get j).α) = algebraMap ℚ 𝕂 xA := by
    have h1 : (ratPt (fw.places.get j)).1 = xA := by rw [hratA]
    rw [hσj, RingHom.comp_apply, evR_ev, ← h1]
    congr 1
    rw [ratPt, ← CPolynomial.eval_toPoly]
  have hyj : σj (ev _ (lget (fw.places.get j).ys 0)) = algebraMap ℚ 𝕂 yA := by
    have h1 : (ratPt (fw.places.get j)).2 = yA := by rw [hratA]
    rw [hσj, RingHom.comp_apply, evR_ev, ← h1]
    congr 1
    rw [ratPt, ← CPolynomial.eval_toPoly]
  have hkj : RingHom.ker (evPt C f hf gw hgw (σj (ev _ (fw.places.get j).α))
      (σj (ev _ (lget (fw.places.get j).ys 0))) (ys_pow_lift hεj f hf pcj.e_pos hysj σj)) = P j := by
    rw [ker_evPt hεj f hf gw hgw pcj.e_pos hysj, (eq_placeW hmax pcj hεj hvj).symm]
  -- the two `y`-values agree
  have hηη : σi (ev _ (lget (fw.places.get i).ys 0)) = σj (ev _ (lget (fw.places.get j).ys 0)) := by
    refine eq_of_pow_eq_of_norm_sub_lt C.n hpn _ _ ?_ ?_ ?_
    · rw [ys_pow_lift hεi f hf hei hysi σi, ys_pow_lift hεj f hf pcj.e_pos hysj σj, hαi, hαj]
    · rw [← hyA1]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hyA1]; exact hyi)
    · rw [hyj]; exact hyi
  have hPij : P i = P j := by
    rw [← hki, ← hkj]
    have hcongr : ∀ (a a' b b' : 𝕂) (h : b ^ C.n = aeval a (CPolynomial.toPoly f))
        (h' : b' ^ C.n = aeval a' (CPolynomial.toPoly f)), a = a' → b = b' →
        evPt C f hf gw hgw a b h = evPt C f hf gw hgw a' b' h' := by
      rintro a _ b _ h h' rfl rfl; rfl
    rw [hcongr _ _ _ _ _ _ (hαi.trans hαj.symm) hηη]
  exact hinj hPij

theorem disc_place_base (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (fw : FibreW)
    (hfw : checkFibre C B fw = true) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hπA : CPolynomial.toPoly fw.π = X - Polynomial.C xA) (j : Fin fw.places.length)
    (hdA : (fw.places.get j).μ.natDegree = 1) (hratA : ratPt (fw.places.get j) = (xA, yA))
    (i : Fin fw.places.length) (hi : inDisc p xA yA (fw.places.get i) = true) : i = j := by
  classical
  exact disc_place_base_of (p := p) (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (fw := fw) (hfw := hfw) (xA := xA) (yA := yA) (hyA := hyA) (hπA := hπA) (j := j) (hdA := hdA) (hratA := hratA) (i := i) (hi := hi)

end Risch.G5

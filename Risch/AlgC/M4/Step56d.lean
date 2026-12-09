import Risch.AlgC.M4.Step56c

/-!
# ADR 0062 PK′, step 5 (assembly): `ψ′ = u·Wᴺ` with `ψ′ ≡ s^{Nd}`, and `W = sᵈ ⇒ E = d·A`

`W(t) = u_x(x_A + t)` through `σ`; `ψ′ = c⁻¹·ψ(x_A + t, Y(t))` with `c` the natural-number lift of step 4's `c̄`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

theorem isUnit_natCast_val (cbar : ZMod p) (hc : cbar ≠ 0) : IsUnit ((cbar.val : ℕ) : ℤ_[p]) := by
  by_contra h
  have hm : ((cbar.val : ℕ) : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := h
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_zmod_val] at hm
  exact hc hm

theorem toZMod_natCast_val (cbar : ZMod p) : PadicInt.toZMod ((cbar.val : ℕ) : ℤ_[p]) = cbar := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem mem_max_of_toZMod (a : ℤ_[p]) (h : PadicInt.toZMod a = 0) : a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact h

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

omit [DecidableEq K] [CharZero K] in
theorem polyσ_map_jz (σ : K →+* ℚ_[p]) (u : K[X]) (hu : ∀ j, ‖σ (u.coeff j)‖ ≤ 1) :
    (polyσ σ u).map jz = u.map (embC σ) := by
  ext j; rw [coeff_map, coeff_polyσ, jz_toZp σ _ (hu j), coeff_map]

omit [DecidableEq K] [CharZero K] in
theorem polyσ_map_toZMod (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (u : K[X]) (hu : ∀ j, ‖σ (u.coeff j)‖ ≤ 1) : (polyσ σ u).map PadicInt.toZMod = resPoly R u := by
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  ext j; rw [coeff_map, coeff_polyσ, coeff_resPoly R hres0, toZMod_toZp R σ hR _ (hu j)]

omit [DecidableEq K] [CharZero K] in
theorem polyσ_monic (σ : K →+* ℚ_[p]) (u : K[X]) (hu : ∀ j, ‖σ (u.coeff j)‖ ≤ 1) (hm : u.Monic) :
    (polyσ σ u).Monic := by
  have hinj : Function.Injective (jz (p := p)) := jz_injective'
  have hmj : ((polyσ σ u).map jz).Monic := by rw [polyσ_map_jz σ u hu]; exact hm.map _
  rw [Monic, ← map_eq_one_iff jz hinj, ← leadingCoeff_map_of_injective hinj]
  exact hmj

/-- **`W` is distinguished of degree `d`** (check (i)). -/
theorem W_dist (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (E : Divisor C) (xA : K) (hxA : ‖σ xA‖ ≤ 1) (d : ℕ) (hix : CheckI R (normCoord C E (xOC C)) xA d) :
    ((polyσ σ (normCoord C E (xOC C))).comp (X + Polynomial.C (toZp (σ xA)))).IsDistinguishedAt
        (IsLocalRing.maximalIdeal ℤ_[R.p]) ∧
      ((polyσ σ (normCoord C E (xOC C))).comp (X + Polynomial.C (toZp (σ xA)))).natDegree = d := by
  set u := normCoord C E (xOC C)
  have hu : ∀ j, ‖σ (u.coeff j)‖ ≤ 1 := fun j => (hR.isInt_iff _).1 (hix.1 j)
  have hm := polyσ_monic σ u hu (normCoord_monic C E _)
  have hmap := polyσ_map_toZMod R σ hR u hu
  have hdeg : (polyσ σ u).natDegree = d := by
    rw [← hm.natDegree_map PadicInt.toZMod, hmap, hix.2, natDegree_pow, natDegree_X_sub_C, mul_one]
  set W := (polyσ σ u).comp (X + Polynomial.C (toZp (σ xA)))
  have hWm : W.Monic := hm.comp_X_add_C _
  have hWdeg : W.natDegree = d := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
  have hWred : W.map PadicInt.toZMod = X ^ d := by
    rw [Polynomial.map_comp, hmap, hix.2, Polynomial.map_add, map_X, map_C, toZMod_toZp R σ hR _ hxA]
    simp [sub_comp, pow_comp]
  refine ⟨⟨⟨fun {n} hn => mem_max_of_toZMod _ ?_⟩, hWm⟩, hWdeg⟩
  have := congrArg (fun q => q.coeff n) hWred
  simp only [coeff_map, coeff_X_pow] at this
  rw [this]
  simp only [show n ≠ d by omega, ↓reduceIte]

omit [Fact (Irreducible C.toPolyK)] in
omit [DecidableEq K] [CharZero K] in
/-- `Ψ̄ = c̄·(x − x̄_A)^{Nd}` (step 4). -/
theorem redB_Psi (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (xA : K) (b : Fin C.n → K[X]) (hbσ : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (M : ℕ) (cbar : ZMod R.p)
    (hn : 1 ≤ C.n)
    (hred : ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ M else 0) :
    redB (bivσ σ (bivOfVec b)) = Polynomial.C (Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ M) := by
  ext1 k
  rw [coeff_C]
  by_cases hk : k < C.n
  · rw [coeff_redB_bivOfVec C R σ hR b hbσ k hk, hred]
  · rw [coeff_redB_bivOfVec_ge C σ b k (by omega)]
    simp only [show k ≠ 0 by omega, ↓reduceIte]

omit [Fact (Irreducible C.toPolyK)] in
omit [DecidableEq K] [CharZero K] in
/-- `ψ̄ = c̄·t^{Nd}` along any branch. -/
theorem sheet_red (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (xA : K) (hxA : ‖σ xA‖ ≤ 1) (b : Fin C.n → K[X]) (hbσ : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (M : ℕ)
    (cbar : ZMod R.p) (hn : 1 ≤ C.n)
    (hred : ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ M else 0)
    (Y : PowerSeries ℤ_[R.p]) :
    PowerSeries.map PadicInt.toZMod (sheetZ (toZp (σ xA)) Y (bivσ σ (bivOfVec b))) =
      PowerSeries.C cbar * PowerSeries.X ^ M := by
  rw [sheetZ_red, redB_Psi C R σ hR xA b hbσ M cbar hn hred, toZMod_toZp R σ hR xA hxA, shiftZ, Polynomial.map_C,
    eval_C]
  simp [sub_comp, pow_comp]

open Classical in
/-- **Step 5.** -/
theorem step5_main (hC : ClassPShape C) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ)
    (hix : CheckI R (normCoord C E (xOC C)) xA d)
    (N : ℕ) (hN : 1 ≤ N) (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a)
    (c₀ : K) (b : Fin C.n → K[X]) (hc₀ : c₀ ≠ 0)
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hbint : ∀ k i, R.isInt ((b k).coeff i) = true)
    (cbar : ZMod R.p) (hcbar : cbar ≠ 0)
    (hred : ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0) :
    ∃ (Y : PowerSeries ℤ_[R.p]) (W : ℤ_[R.p][X]) (S : PowerSeries ℤ_[R.p]),
      sheetZ (toZp (σ xA)) Y (bivσ σ C.toPoly) = 0 ∧ PowerSeries.constantCoeff Y = toZp (σ yA) ∧
      W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[R.p]) ∧ W.natDegree = d ∧
      PowerSeries.C ((cbar.val : ℕ) : ℤ_[R.p]) * S = sheetZ (toZp (σ xA)) Y (bivσ σ (bivOfVec b)) ∧
      ((W ^ N : ℤ_[R.p][X]) : PowerSeries ℤ_[R.p]) ∣ S ∧
      (∀ k, PowerSeries.coeff k (S - PowerSeries.X ^ (N * W.natDegree)) ∈ IsLocalRing.maximalIdeal ℤ_[R.p]) ∧
      (W = X ^ d → E = d • Finsupp.single (.inl vA) 1) := by
  have hn : 3 ≤ C.n := hC.1
  have hσF : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hint i j)
  have hbσ : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1 := fun k j => (hR.isInt_iff _).1 (hbint k j)
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have hyA' : ‖σ yA‖ ≤ 1 := (hR.isInt_iff _).1 hyA
  have hsm := smooth_of_goodRed' σ C hC hσF hgood
  have hsmCp := smoothCp_of_goodRed σ C hC hσF hgood
  set Fp := bivσ σ C.toPoly
  set x₀ := toZp (σ xA)
  set y₀ := toZp (σ yA)
  set u := normCoord C E (xOC C)
  have hu : ∀ j, ‖σ (u.coeff j)‖ ≤ 1 := fun j => (hR.isInt_iff _).1 (hix.1 j)
  -- the branch
  have hev : ∀ G : K[X][X], (∀ i j, ‖σ ((G.coeff i).coeff j)‖ ≤ 1) →
      jz ((((bivσ σ G).map (evalRingHom x₀)).eval y₀)) = embC σ (evalAt G xA yA) := fun G hG => by
    have hevR : evR (bivσ σ G) x₀ y₀ = (((bivσ σ G).map (evalRingHom x₀)).eval y₀) := by rw [evR, eval_map]
    rw [← hevR, evR_map, bivσ_map σ _ hG, jz_toZp σ xA hxA', jz_toZp σ yA hyA', evR_eq_evalAt,
      ← evalAt_map_hom]
  have h0 : (Fp.map (evalRingHom x₀)).eval y₀ = 0 := by
    apply jz_injective'; rw [hev _ hσF, hA, map_zero, map_zero]
  have h1 : IsUnit (((derivative Fp).map (evalRingHom x₀)).eval y₀) := by
    have hder : derivative Fp = bivσ σ (derivative C.toPoly) := by
      apply Polynomial.map_injective (mapRingHom jz) (Polynomial.map_injective _ jz_injective')
      rw [← derivative_map, bivσ_map σ _ hσF, bivσ_map σ _ (int_derivative σ _ hσF), derivative_map]
    rw [hder, PadicInt.isUnit_iff]
    have := hev _ (int_derivative σ _ hσF)
    have hn1 := norm_eq_one_of_pUnitσ R hR _ hchart
    rw [norm_embσ] at hn1
    have hnj : ∀ z : ℤ_[R.p], ‖jz z‖ = ‖z‖ := fun z => by
      simp only [jz, RingHom.comp_apply, norm_algebraMap']; rfl
    rw [← hnj, this, embC, RingHom.comp_apply, norm_algebraMap', hn1]
  obtain ⟨Y, hY, hY0⟩ := exists_branchZp Fp x₀ y₀ h0 h1
  -- `W`
  obtain ⟨hWd, hWdeg⟩ := W_dist C R σ hR E xA hxA' d hix
  set W := (polyσ σ u).comp (X + Polynomial.C x₀)
  -- `S`
  have hcl := isUnit_natCast_val cbar hcbar
  set S := PowerSeries.C (↑hcl.unit⁻¹ : ℤ_[R.p]) * sheetZ x₀ Y (bivσ σ (bivOfVec b))
  have hCS : PowerSeries.C ((cbar.val : ℕ) : ℤ_[R.p]) * S = sheetZ x₀ Y (bivσ σ (bivOfVec b)) := by
    simp only [S, ← mul_assoc, ← map_mul]
    rw [show ((cbar.val : ℕ) : ℤ_[R.p]) * ↑hcl.unit⁻¹ = 1 from hcl.mul_val_inv, map_one, one_mul]
  have hSred : PowerSeries.map PadicInt.toZMod S = PowerSeries.X ^ (N * d) := by
    have hcu : PadicInt.toZMod (↑hcl.unit⁻¹ : ℤ_[R.p]) * cbar = 1 := by
      have key : PadicInt.toZMod ((↑hcl.unit⁻¹ : ℤ_[R.p]) * ((cbar.val : ℕ) : ℤ_[R.p])) = 1 := by
        rw [show (↑hcl.unit⁻¹ : ℤ_[R.p]) * ((cbar.val : ℕ) : ℤ_[R.p]) = 1 from hcl.val_inv_mul, map_one]
      rw [map_mul, toZMod_natCast_val] at key
      exact key
    rw [map_mul, sheet_red C R σ hR xA hxA' b hbσ (N * d) cbar (by omega) hred, PowerSeries.map_C, ← mul_assoc,
      ← map_mul, hcu, map_one, one_mul]
  have hordS : ∀ t₀ : ℂ_[R.p], ‖t₀‖ < 1 → orderAt t₀ S = orderAt t₀ (sheetZ x₀ Y (bivσ σ (bivOfVec b))) :=
    fun t₀ ht => by
      rw [orderAt_mul _ ht, orderAt_unit _ ht _ (by
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; exact Units.isUnit _), zero_add]
  have hWcoe : sheetZ x₀ Y (bivσ σ (bivOfVec (bConst C u))) = (W : PowerSeries ℤ_[R.p]) := by
    rw [bivOfVec_bConst C (by omega), bivσ_C, sheetZ_C]
  have hdvd : ((W ^ N : ℤ_[R.p][X]) : PowerSeries ℤ_[R.p]) ∣ S := by
    refine dvd_of_orderAt_le S W hWd N (by rw [hSred]; exact pow_ne_zero _ PowerSeries.X_ne_zero)
      (by rw [hSred, PowerSeries.order_X_pow, hWdeg]) fun t₀ ht => ?_
    rw [hordS t₀ ht, ← hWcoe]
    exact orderAt_le C σ hσF hsm hsmCp (by omega) xA yA hxA' hyA' vA hvA E hE0 d N a ha c₀ hc₀ b hb hbσ hu Y hY hY0
      t₀ ht
  refine ⟨Y, W, S, hY, hY0, hWd, hWdeg, hCS, hdvd, fun k => mem_max_of_toZMod _ ?_, fun hWX => ?_⟩
  · rw [← PowerSeries.coeff_map, map_sub, hSred, map_pow, PowerSeries.map_X, hWdeg, sub_self, map_zero]
  -- `W = t^d`: the order of `S` at `0` is at least `Nd`, and the point identity there reads `N·E(v_A)`
  obtain ⟨h, hh⟩ := hdvd
  have h0lt : ‖(0 : ℂ_[R.p])‖ < 1 := by simp
  have hge : ((N * d : ℕ) : ℕ∞) ≤ orderAt 0 S := by
    rw [hh, orderAt_mul _ h0lt, hWX, ← pow_mul, orderAt_coe _ _ (pow_ne_zero _ X_ne_zero)]
    refine le_trans ?_ le_self_add
    rw [Polynomial.map_pow, map_X, ← sub_zero (X : ℂ_[R.p][X]), ← map_zero Polynomial.C,
      rootMultiplicity_X_sub_C_pow, mul_comm]
  rw [hordS 0 h0lt, orderAt_eq C σ hσF hsm hsmCp (by omega) xA yA hxA' hyA' vA hvA E hE0 d N a ha c₀ hc₀ b hb hbσ
    Y hY hY0 0 h0lt] at hge
  set ξ := jz x₀ + 0
  set η := PowerSeries.constantCoeff (recentreHom 0 h0lt Y)
  have hξ : ξ = embC σ xA := by simp [ξ, x₀, jz_toZp σ xA hxA']
  have hη : η = embC σ yA := by
    simp only [η]
    change PowerSeries.constantCoeff (recentre 0 Y) = _
    rw [cc_recentre_zero, hY0, jz_toZp σ yA hyA']
  have hAo : OverPlC σ C vA ξ η := by rw [hξ, hη]; exact overA C σ hsm (by omega) xA yA vA hvA
  have h0' : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0 := by rw [← evalAt_map_eq]; exact hAo.1
  have hle := sum_over_le C σ hsm ξ η h0' (E.support.preimage Sum.inl Sum.inl_injective.injOn)
    (fun v => (((E (.inl v)).toNat : ℕ) : ℕ∞)) (((E (.inl vA)).toNat : ℕ) : ℕ∞) fun v hv => by
      rw [over_unique C σ hsm ξ η h0' v vA hv hAo]
  have hdA : d ≤ (E (.inl vA)).toNat := by
    have h2 : ((N * d : ℕ) : ℕ∞) ≤ (N : ℕ∞) * (((E (.inl vA)).toNat : ℕ) : ℕ∞) := hge.trans (by gcongr)
    have h3 : N * d ≤ N * (E (.inl vA)).toNat := by exact_mod_cast h2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  -- the degree count
  have hdsum := d_eq C R σ hR E xA d hix
  set Sp := E.support.preimage Sum.inl Sum.inl_injective.injOn
  have hpos : ∀ v : HeightOneSpectrum (OC C), 0 < Module.finrank K (OC C ⧸ v.asIdeal) := fun v =>
    finrank_pos_kappa C v
  have hEnn : ∀ P, (0 : ℤ) ≤ E P := fun P => hE0 P
  by_cases hd0 : d = 0
  · -- `d = 0`: `E = 0`
    have hall : ∀ v ∈ Sp, (E (.inl v)).toNat = 0 := by
      intro v hv
      have := Finset.sum_eq_zero_iff.1 (hdsum.symm.trans hd0) v hv
      rcases Nat.mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (hpos v).ne'
    ext P
    rcases P with v | w
    · rw [hd0, zero_smul, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hv : v ∈ Sp
      · have := hall v hv; have := hEnn (.inl v); omega
      · by_contra h; exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
    · rw [hEaff, hd0, zero_smul]; rfl
  have hvA' : vA ∈ Sp := Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 (by omega))
  rw [← Finset.add_sum_erase _ _ hvA'] at hdsum
  have hf1 := hpos vA
  have hmul : (E (.inl vA)).toNat ≤ (E (.inl vA)).toNat * Module.finrank K (OC C ⧸ vA.asIdeal) :=
    Nat.le_mul_of_pos_right _ hf1
  have hrest : ∑ v ∈ Sp.erase vA, (E (.inl v)).toNat * Module.finrank K (OC C ⧸ v.asIdeal) = 0 := by omega
  have hEA : (E (.inl vA)).toNat = d := by
    have : (E (.inl vA)).toNat * Module.finrank K (OC C ⧸ vA.asIdeal) = d := by omega
    have := Nat.le_mul_of_pos_right (E (.inl vA)).toNat hf1
    omega
  ext P
  rcases P with v | w
  · rw [Finsupp.smul_apply, nsmul_eq_mul]
    rcases eq_or_ne v vA with rfl | hne
    · rw [Finsupp.single_eq_same, mul_one]
      have := hEnn (.inl v); omega
    · rw [Finsupp.single_eq_of_ne (fun h => hne (Sum.inl_injective h)), mul_zero]
      by_cases hv : v ∈ Sp
      · have := Finset.sum_eq_zero_iff.1 hrest v (Finset.mem_erase.2 ⟨hne, hv⟩)
        rcases Nat.mul_eq_zero.1 this with h | h
        · have := hEnn (.inl v); omega
        · exact absurd h (hpos v).ne'
      · by_contra h; exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
  · rw [hEaff, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by simp), smul_zero]

end Main

end Risch.AlgC.M4

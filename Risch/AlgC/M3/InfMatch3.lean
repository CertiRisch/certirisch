import Risch.AlgC.M3.InfCount3
import Risch.AlgC.M3.CheckNF3Defs
import Risch.G5.Base.OrderBranch
import Risch.GC.K.Bridge
import Risch.AlgC.M3.AtInfK3
import Risch.AlgC.M3.InfWdeg3

/-!
# ADR 0060 stage S5a: the places at infinity of a checked support and their points (§11q, `sound_port.md` (W))

**Cyclic-specific.** For a listed place at infinity (witness `pw`, `PlaceIs C.atInf pw w`), the expansion `ε`
of the checked witness reads the residue of `z₀ = yᵉ/x^β` at `w`:
* `coeff_pow_of_le_orderTop`, `coeff_zero_eval₂`: Laurent-series facts;
* `place_e_eq`: the witness's `e` is `n/g` (`ord ε(t) = pw.e` against `log v(x) = n/g`);
* `z0_residue`: `coeff₀ ε(z₀) = ys[r']ᵉ·cinv^{r'}` (given `r' < #ys`), and `ord ε(z₀) ≥ 0`;
* `mem_iff_theta`: `P(z₀) ∈ w ⟺ P(θ_w) = 0` in `K[z]/(μ)`, `θ_w = thetaW e r' μ cinv ys`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.GC.K

section Laurent

variable {R : Type*} [CommRing R]

/-- **The coefficient of `Yᵃ` at `a·k`** is `(coeff_k Y)ᵃ` when `ord Y ≥ k`. -/
lemma coeff_pow_of_le_orderTop (Y : LaurentSeries R) (k : ℤ) (hk : (k : WithTop ℤ) ≤ Y.orderTop) (a : ℕ) :
    (Y ^ a).coeff (a * k) = Y.coeff k ^ a := by
  set Y' : LaurentSeries R := HahnSeries.single (-k) 1 * Y with hY'
  have hY : Y = HahnSeries.single k 1 * Y' := by
    rw [hY', ← mul_assoc, HahnSeries.single_mul_single, one_mul, add_neg_cancel, HahnSeries.single_zero_one, one_mul]
  have h0 : ((0 : ℤ) : WithTop ℤ) ≤ Y'.orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    rw [hY', show j = (j + k) + -k by ring, HahnSeries.coeff_single_mul_add, one_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (by
      have : j < 0 := by exact_mod_cast hj
      omega : j + k < k)) hk)
  have hYk : Y.coeff k = Y'.coeff 0 := by
    rw [hY', show (0 : ℤ) = k + -k by ring, HahnSeries.coeff_single_mul_add, one_mul]
  rw [hYk, hY, mul_pow, HahnSeries.single_pow, one_pow, show ((a : ℤ) * k) = 0 + a • k by simp,
    HahnSeries.coeff_single_mul_add, one_mul]
  rw [Risch.G5.eq_ofPS_of_nonneg Y' h0, ← map_pow]
  rw [show ((0 : ℤ)) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]

/-- **The constant term of a polynomial in a series of nonnegative order** is the polynomial at its constant
term (and the order stays nonnegative). -/
lemma coeff_zero_eval₂ {S : Type*} [CommRing S] (φ : S →+* R) (P : S[X]) (Z : LaurentSeries R)
    (hZ : ((0 : ℤ) : WithTop ℤ) ≤ Z.orderTop) :
    ((0 : ℤ) : WithTop ℤ) ≤ (P.eval₂ ((HahnSeries.C : R →+* LaurentSeries R).comp φ) Z).orderTop ∧
      (P.eval₂ ((HahnSeries.C : R →+* LaurentSeries R).comp φ) Z).coeff 0 = P.eval₂ φ (Z.coeff 0) := by
  set Q := PowerSeries.mk fun n => Z.coeff n with hQ
  have hZQ := Risch.G5.eq_ofPS_of_nonneg Z hZ
  rw [← hQ] at hZQ
  have hev : P.eval₂ ((HahnSeries.C : R →+* LaurentSeries R).comp φ) Z =
      HahnSeries.ofPowerSeries ℤ R (P.eval₂ ((PowerSeries.C).comp φ) Q) := by
    rw [hZQ, hom_eval₂]
    congr 1
    ext s : 1
    simp [HahnSeries.ofPowerSeries_C]
  rw [hev]
  refine ⟨?_, ?_⟩
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range]
    rintro ⟨m, hm⟩
    have : (m : ℤ) = j := by simpa using hm
    have : j < 0 := by exact_mod_cast hj
    omega
  · rw [show ((0 : ℤ)) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hom_eval₂]
    have hc : Z.coeff ((0 : ℕ) : ℤ) = PowerSeries.constantCoeff Q := by
      rw [hQ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    rw [hc]
    congr 1

end Laurent

section Arith

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K}

/-- On `yⁿ = f`, `infExp = ⌈deg f / n⌉` (`infArith`'s `E`). -/
lemma infExp_eq_of_superF {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    C.infExp = (f.natDegree + C.n - 1) / C.n := by
  obtain ⟨hV, hdrop, hf0⟩ := superF_validK hf
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV
  obtain ⟨hn2, hlen⟩ := hV
  have hz : ∀ i, 1 ≤ i → C.low.getD i 0 = 0 := by
    intro i hi
    rcases Nat.lt_or_ge i C.low.length with h | h
    · have hm : C.low[i] ∈ C.low.drop 1 := by
        rw [List.mem_drop_iff_getElem]; exact ⟨i - 1, by omega, by congr 1; omega⟩
      have := List.all_eq_true.1 hdrop _ hm
      rw [List.getD_eq_getElem _ _ h]; simpa using this
    · exact List.getD_eq_default _ _ h
  have hrest : ∀ (l : List ℕ) (acc : ℕ), (∀ i ∈ l, 1 ≤ i) →
      l.foldl (fun acc i => let a := C.low.getD i 0
        if a == 0 then acc else max acc ((a.natDegree + (C.n - i) - 1) / (C.n - i))) acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons i l ih =>
      intro acc hl
      rw [List.foldl_cons, hz i (hl i (List.mem_cons_self))]
      simp only [beq_self_eq_true, if_true]
      exact ih acc fun j hj => hl j (List.mem_cons_of_mem _ hj)
  unfold Curve.infExp
  obtain ⟨m, hm⟩ : ∃ m, C.n = m + 1 := ⟨C.n - 1, by omega⟩
  have hr : List.range C.n = 0 :: (List.range m).map Nat.succ := by rw [hm, List.range_succ_eq_map]
  rw [hr, List.foldl_cons]
  rw [hrest _ _ (fun i hi => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; omega)]
  have hf' : C.low.getD 0 0 = -f := by rw [hf0, neg_neg]
  simp only [hf', Nat.sub_zero]
  by_cases h0 : f = 0
  · subst h0
    simp only [neg_zero, beq_self_eq_true, if_true, CPolynomial.natDegree_zero, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · have : (-f == 0) = false := by simpa using h0
    rw [this, if_neg (by simp), CPolynomial.natDegree_neg, Nat.zero_max]

end Arith

section Place

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} {Bi : OrderBasis K} {π : Poly K}
  {wi : Risch.GC.K.PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly wi.μ))]
  {ε : FF C.atInf →+* LaurentSeries (Risch.GC.K.Kμ wi.μ)} (hε : Risch.GC.K.IsExpansion C.atInf wi (RingEquiv.refl _) ε)
  (pc : Risch.GC.K.PlaceCheck S C.atInf Bi π wi)
  {f : Poly K} (hf : Risch.GC.K.superF C = some f)

/-- Integral elements have nonnegative order under a place valuation. -/
lemma hint_of_val {P : Ideal (Risch.GC.K.OC C.atInf)} (hval : Risch.GC.K.IsPlaceValuation C.atInf ε P) :
    ∀ a : Risch.GC.K.OC C.atInf, (0 : WithTop ℤ) ≤ (ε a.1).orderTop := by
  intro a
  have hmem : a ∈ P ^ 0 := by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  rcases (hval a 0).1 hmem with h | h
  · rw [h, HahnSeries.orderTop_zero]; exact le_top
  · by_cases hz : ε a.1 = 0
    · rw [hz, HahnSeries.orderTop_zero]; exact le_top
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hz]; exact_mod_cast h

include hε pc hf in
/-- **The witness's ramification at a place at infinity is `n/g`.** -/
theorem wi_e_eq (hX : CPolynomial.toPoly π = X) (w : Risch.GC.K.InfPlace C)
    (hval : Risch.GC.K.IsPlaceValuation C.atInf ε w.1.asIdeal) :
    wi.e = C.n / Nat.gcd C.n f.natDegree := by
  have hint := hint_of_val hval
  have hbr : ∀ (z : FF C) (k : ℤ), Risch.GC.K.Place.val C (.inr w) z ≤ WithZero.exp k ↔
      (((-k : ℤ)) : WithTop ℤ) ≤ (ε (Risch.GC.K.phiInf C z)).orderTop := fun z k =>
    Risch.GC.K.valuation_le_iff w.1 hval hint (Risch.GC.K.phiInf C z) k
  have h1 := log_val_x_listed hε pc hX w hbr
  have hw := placeW_eq_of_val hε w hval
  have hq := qW_irreducible hε hf
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap K (AlgebraicClosure K)) (qW hε hf)
    (Polynomial.degree_pos_of_irreducible hq).ne'
  have hov := (overInf_iff_qW hε pc hf (algebraMap K (AlgebraicClosure K)) w hw u).2 hu
  have h2 := log_val_x_of_over hf (superF_ne_zero3 hf) (algebraMap K (AlgebraicClosure K)) u w hov
  rw [h1] at h2
  exact_mod_cast h2

include hε pc hf in
/-- **The residue of `z₀` at a checked place at infinity**: `resW(z₀) = ys[r']ᵉ·cinv^{r'}` (`e = n/g`,
`r' = (n·E − d)/g`), given `r' < #ys`. -/
theorem resW_z0 (hX : CPolynomial.toPoly π = X) (w : Risch.GC.K.InfPlace C)
    (hval : Risch.GC.K.IsPlaceValuation C.atInf ε w.1.asIdeal)
    (hlen : (C.n * C.infExp - f.natDegree) / Nat.gcd C.n f.natDegree < wi.ys.length) :
    Risch.GC.K.resW hε (z0OC hf) =
      Risch.GC.K.ev wi.μ (lget wi.ys ((C.n * C.infExp - f.natDegree) / Nat.gcd C.n f.natDegree)) ^
          (C.n / Nat.gcd C.n f.natDegree) *
        Risch.GC.K.ev wi.μ wi.cinv ^ ((C.n * C.infExp - f.natDegree) / Nat.gcd C.n f.natDegree) := by
  obtain ⟨hg, heg, hdg, hrg, he0, -, -, hEa⟩ := infK_arith hf
  set g := Nat.gcd C.n f.natDegree with hgdef
  set a := C.n / g with ha
  set b := f.natDegree / g with hb
  set r' := (C.n * C.infExp - f.natDegree) / g with hr'
  have hint := hint_of_val hval
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  have hwe : wi.e = a := wi_e_eq hε pc hf hX w hval
  -- `ε(t) = c·sᵉ`
  have hxt : xF C.atInf = algebraMap K[X] (FF C.atInf) X := by
    rw [Risch.G5.K.xF_atInf_eqK, ← IsScalarTower.algebraMap_apply]
  have hα : Risch.GC.K.ev wi.μ wi.α = 0 := by
    have h := Risch.GC.K.ev2_pi hμm pc.α_root
    rw [hX, Risch.GC.K.ev2, eval₂_X] at h
    exact h
  have hcne := Risch.GC.K.ev_c_ne hμm pc.c_unit
  have hεx : ε (xF C.atInf) = HahnSeries.single (a : ℤ) (Risch.GC.K.ev wi.μ wi.c) := by
    rw [Risch.GC.K.eps_xF hε, Risch.GC.K.xPS, hα, map_zero, zero_add, hwe, map_mul,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
  -- `ε(z₀) = ε(w∞)ᵃ · s^{−a r'}·c^{−r'}`
  have hEa' : a * C.infExp = r' + b := hEa
  have hz0 : Risch.GC.K.phiInf C (z0FK C f) = yF C.atInf ^ a * ((xF C.atInf) ^ r')⁻¹ := by
    have hx0 := Risch.GC.K.xF_ne_zero C.atInf
    have hxE : (xF C.atInf ^ C.infExp) ^ a = xF C.atInf ^ r' * xF C.atInf ^ b := by
      rw [← pow_mul, mul_comm C.infExp a, hEa', pow_add]
    rw [z0FK]
    simp only [zExpK1]
    rw [map_div₀, map_pow, map_pow, Risch.GC.K.phiInf_yF, Risch.GC.K.phiInf_xF, mul_pow, inv_pow, hxE,
      inv_pow, div_eq_mul_inv, inv_inv, mul_inv, mul_assoc, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hx0), mul_one]

  set u : Risch.GC.K.Kμ wi.μ := (Risch.GC.K.ev wi.μ wi.c ^ r')⁻¹ with hu
  have hεz : ε (Risch.GC.K.phiInf C (z0FK C f)) =
      ε (yF C.atInf) ^ a * HahnSeries.single (-((a : ℤ) * r')) u := by
    rw [hz0, map_mul, map_pow, map_inv₀, map_pow, hεx, HahnSeries.single_pow]
    congr 1
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, hu, mul_inv_cancel₀ (pow_ne_zero _ hcne)]
    rw [show (r' • (a : ℤ)) + -((a : ℤ) * r') = 0 by simp [nsmul_eq_mul]; ring]
    rfl
  -- `z₀ ≠ 0`, so `ε(w∞) ≠ 0`, and `ord ε(w∞) ≥ r'`
  have hz0ne : Risch.GC.K.phiInf C (z0FK C f) ≠ 0 := by
    intro h0
    have := z0_pow_g hf
    rw [h0, zero_pow (by omega)] at this
    have hrev : (CPolynomial.toPoly f).reverse ≠ 0 := by
      rw [Ne, Polynomial.reverse_eq_zero, ← CPolynomial.toPoly_zero]
      exact fun h => superF_ne_zero3 hf (CPolynomial.toPolyLinearEquiv.injective (by
        rw [CPolynomial.toPolyLinearEquiv_apply, CPolynomial.toPolyLinearEquiv_apply, h]))
    exact hrev ((map_eq_zero_iff _ (Risch.GC.K.algebraMap_injective C.atInf)).1 this.symm)
  have hεz0 : ε (Risch.GC.K.phiInf C (z0FK C f)) ≠ 0 := (map_ne_zero_iff _ ε.injective).2 hz0ne
  have hεy0 : ε (yF C.atInf) ≠ 0 := by
    intro h0; apply hεz0; rw [hεz, h0, zero_pow (by omega), zero_mul]
  have hordz : (0 : WithTop ℤ) ≤ (ε (Risch.GC.K.phiInf C (z0FK C f))).orderTop := hint (z0OC hf)
  have hordy : ((r' : ℤ) : WithTop ℤ) ≤ (ε (yF C.atInf)).orderTop := by
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.1 (HahnSeries.orderTop_ne_top.2 hεy0)
    rw [← ho, WithTop.coe_le_coe]
    by_contra hlt
    push Not at hlt
    have hpow : (ε (yF C.atInf) ^ a).orderTop = ((o * a : ℤ) : WithTop ℤ) := by
      have := Risch.GC.orderTop_zpow (show (ε (yF C.atInf)).orderTop = ((o : ℤ) : WithTop ℤ) from ho.symm) a
      rwa [zpow_natCast] at this
    have hu0 : u ≠ 0 := inv_ne_zero (pow_ne_zero _ hcne)
    rw [hεz, HahnSeries.orderTop_mul, hpow, HahnSeries.orderTop_single hu0, ← WithTop.coe_add,
      WithTop.coe_nonneg] at hordz
    have : (a : ℤ) * o < a * r' := mul_lt_mul_of_pos_left hlt (by exact_mod_cast he0)
    nlinarith
  -- the constant term
  have hres : Risch.GC.K.resW hε (z0OC hf) = (ε (Risch.GC.K.phiInf C (z0FK C f))).coeff 0 := by
    have h := Risch.GC.K.ofPS_psOf (C := C.atInf) (ε := ε) (ρ := Risch.GC.K.rhoW wi)
      (hρ := Risch.GC.K.eps_algebraMap hε) (z0OC hf)
    show _ = (ε (z0OC hf).1).coeff 0
    rw [← h, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  rw [hres, hεz, show (0 : ℤ) = (a : ℤ) * r' + -((a : ℤ) * r') by ring, HahnSeries.coeff_mul_single_add,
    coeff_pow_of_le_orderTop _ _ hordy, hε.2.1 r' hlen]
  rw [hu, ← inv_pow]
  congr 2
  apply inv_eq_of_mul_eq_one_right
  have := congrArg (Risch.GC.K.ev wi.μ) pc.c_unit
  rwa [Risch.GC.K.ev_nred hμm, map_mul, map_one] at this

include pc in
/-- **The points over a checked place at infinity are the values `θ^σ(τ)`** at the roots `τ` of `μ^σ`, once
`θ` is the residue of `z₀` (`resW_z0`). -/
theorem overInf_iff_theta {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (σ : K →+* Ck) (w : Risch.GC.K.InfPlace C)
    (hw : w.1.asIdeal = Risch.GC.K.placeW hε) (θ : Poly K)
    (hθ : Risch.GC.K.resW hε (z0OC hf) = Risch.GC.K.ev wi.μ θ) (u : Ck) :
    OverPlσ3 σ C f (.inr w) (.inr u) ↔
      ∃ τ : Ck, (CPolynomial.toPoly wi.μ).eval₂ σ τ = 0 ∧ u = (CPolynomial.toPoly θ).eval₂ σ τ := by
  have hevθ : Risch.GC.K.ev wi.μ θ = AdjoinRoot.mk (CPolynomial.toPoly wi.μ) (CPolynomial.toPoly θ) := rfl
  rw [overInf_iff_qW hε pc hf σ w hw u, qW, hθ, hevθ]
  constructor
  · intro hu
    letI : Algebra K Ck := σ.toAlgebra
    have hK' : ∀ x : Risch.GC.K.Kμ wi.μ, IsIntegral K x ∧ ((minpoly K x).map (algebraMap K Ck)).Splits :=
      fun x => ⟨IsIntegral.of_finite K x, IsAlgClosed.splits _⟩
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hK' (x := AdjoinRoot.mk _ (CPolynomial.toPoly θ))
      (y := u) (by rw [aeval_def]; exact hu)
    refine ⟨φ (AdjoinRoot.root _), ?_, ?_⟩
    · have h := congrArg φ (AdjoinRoot.aeval_eq (f := CPolynomial.toPoly wi.μ) (CPolynomial.toPoly wi.μ))
      rw [AdjoinRoot.mk_self, map_zero, ← Polynomial.aeval_algHom_apply] at h
      show Polynomial.aeval (φ (AdjoinRoot.root _)) (CPolynomial.toPoly wi.μ) = 0
      exact h
    · show _ = Polynomial.aeval (φ (AdjoinRoot.root _)) (CPolynomial.toPoly θ)
      rw [← hφ, ← AdjoinRoot.aeval_eq, Polynomial.aeval_algHom_apply]
  · rintro ⟨τ, hτ, rfl⟩
    have h := minpoly.aeval K (AdjoinRoot.mk (CPolynomial.toPoly wi.μ) (CPolynomial.toPoly θ))
    have h2 := congrArg (AdjoinRoot.lift σ τ hτ) h
    rw [map_zero, aeval_def, hom_eval₂, AdjoinRoot.lift_mk] at h2
    have hc : (AdjoinRoot.lift σ τ hτ).comp (algebraMap K (AdjoinRoot (CPolynomial.toPoly wi.μ))) = σ := by
      ext a; exact AdjoinRoot.lift_of hτ
    rw [hc] at h2
    exact h2

end Place

end Risch.AlgC.M3

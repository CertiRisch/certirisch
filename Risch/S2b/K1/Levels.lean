import Risch.S2b.K1.Param

/-!
# E1b-K: the level helpers over `K₀` (ports of `Risch.QLog.Drv`'s `Levels` section)
-/

namespace Risch.S2b.K1
open Polynomial Risch.Exp Risch.Run Risch.P11b Risch.QLog
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

section Levels
variable {n : ℕ}

/-- Back from the model: `K₀`-log form of `toRF y` (for `Dt = η₀·t`) gives it for `y`. -/
theorem k0log_of_toRF_X (T' : TowerK K₀ n) (η₀ : LvlK K₀ n) (y : Frac (LvlK K₀ n))
    (h : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      letI : Differential (RatFunc (LvlK K₀ n)) :=
        ⟨monomialDerivation (algebraMap (LvlK K₀ n)[X] (RatFunc (LvlK K₀ n)) (C η₀ * X))⟩
      IsK₀LogForm (ιR n) (Frac.toRF y)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    @IsK₀LogForm K₀ _ (Frac (LvlK K₀ n)) _
      ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩ (LvlK.cst (n + 1)) y := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI dR : Differential (RatFunc (LvlK K₀ n)) :=
    ⟨monomialDerivation (algebraMap (LvlK K₀ n)[X] (RatFunc (LvlK K₀ n)) (C η₀ * X))⟩
  letI : Differential (Frac (LvlK K₀ n)) :=
    ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩
  have hφ : ∀ z : RatFunc (LvlK K₀ n), Frac.toRFEquiv.symm.toRingHom z′ =
      (Frac.toRFEquiv.symm.toRingHom z)′ := by
    intro z
    obtain ⟨w, rfl⟩ := Frac.toRFEquiv.surjective z
    simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    apply Frac.toRFEquiv.injective
    rw [RingEquiv.apply_symm_apply, Frac.toRFEquiv_apply, Frac.toRFEquiv_apply]
    exact (toRF_derivX η₀ w).symm
  have := IsK₀LogForm.map Frac.toRFEquiv.symm.toRingHom hφ h
  have e : Frac.toRFEquiv.symm.toRingHom (Frac.toRF y) = y := Frac.toRFEquiv.symm_apply_apply y
  have hc : (Frac.toRFEquiv.symm.toRingHom : RatFunc (LvlK K₀ n) →+* Frac (LvlK K₀ n)).comp (ιR n) =
      LvlK.cst (n + 1) := by
    ext c
    apply Frac.toRFEquiv.injective
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, Frac.toRFEquiv_apply]
    show _ = Frac.toRF (Frac.C (LvlK.cst n c))
    rw [Frac.toRF_C, RatFunc.algebraMap_eq_C]
  rw [e, hc] at this
  exact this

/-- At an exp level, a constant of `K₀`-log form in `K(t)` has it in `K`, and so does `c + j·Db₀`. -/
theorem k0log_const_exp (T' : TowerK K₀ n) (b0 : LvlK K₀ n)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (c : LvlK K₀ n)
    (hc : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      @IsK₀LogForm K₀ _ (Frac (LvlK K₀ n)) _
        ⟨Frac.derivation (CPolynomial.C (T'.D b0) * CPolynomial.X)⟩ (LvlK.cst (n + 1)) (Frac.C c))
    (j : ℕ) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    IsK₀LogForm (LvlK.cst n) (c + (j : LvlK K₀ n) * T'.D b0) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hη := not_radical_of_regular_expK T' b0 hreg
  letI dR : Differential (RatFunc (LvlK K₀ n)) :=
    ⟨monomialDerivation (algebraMap (LvlK K₀ n)[X] (RatFunc (LvlK K₀ n)) (C (T'.D b0) * X))⟩
  have hm : IsK₀LogForm (ιR n) (Frac.toRF (Frac.C c)) := k0log_toRF T' (T'.D b0) _ hc
  rw [Frac.toRF_C, ← RatFunc.algebraMap_C] at hm
  obtain ⟨h0, hv⟩ := ev0_const c
  have hq := ev0_k0log (LvlK.cst n) (hιK T') (T'.D b0) hη (IsK₀LogForm.deriv b0) _ hm h0
  rw [hv] at hq
  have hj := (IsK₀LogForm.deriv (ι := LvlK.cst n) b0).zsmul (j : ℤ)
  rw [Int.cast_natCast] at hj
  exact hq.add hj

theorem ofP_neg'' {K : Type} [Field K] [DecidableEq K] [Differential K] (p : Poly K) :
    ofP (-p) = -ofP p := by
  have := ofP_add'' (-p) p
  rw [neg_add_cancel, OracleSpec.ofP_zero'] at this
  linear_combination -this

/-- `liReduceExp`'s ratio `b/a = −Dh_n/h_n − k·η₀` has `K₀`-log form. -/
theorem liReduceExp_ratioK (T' : TowerK K₀ n) (b0 : LvlK K₀ n) {m : ℕ}
    (g : Fin m → Frac (LvlK K₀ n)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    @IsK₀LogForm K₀ _ (Frac (LvlK K₀ n)) _
      ⟨Frac.derivation (CPolynomial.C (T'.D b0) * CPolynomial.X)⟩ (LvlK.cst (n + 1))
      (ofP (liReduceExp (T'.D b0) g).b / ofP (liReduceExp (T'.D b0) g).a) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (Frac (LvlK K₀ n)) :=
    ⟨Frac.derivation (CPolynomial.C (T'.D b0) * CPolynomial.X)⟩
  let ιF : K₀ →+* Frac (LvlK K₀ n) := LvlK.cst (n + 1)
  show IsK₀LogForm ιF _
  set hn := (liReduceExp (T'.D b0) g).a
  set k := Finset.univ.sup fun i => ordX (g i).1.den
  have hb : (liReduceExp (T'.D b0) g).b =
      -(Poly.polyDM (CPolynomial.C (T'.D b0) * CPolynomial.X) hn +
        CPolynomial.C ((k : LvlK K₀ n) * T'.D b0) * hn) := rfl
  by_cases h0 : ofP hn = 0
  · rw [h0, div_zero]; simpa using IsK₀LogForm.deriv (ι := ιF) (0 : Frac (LvlK K₀ n))
  rw [hb, ofP_neg'', ofP_add'', ofP_polyDM'', ofP_mul'', OracleSpec.ofP_C']
  have e : -(Frac.derivation (CPolynomial.C (T'.D b0) * CPolynomial.X) (ofP hn) +
      Frac.C ((k : LvlK K₀ n) * T'.D b0) * ofP hn) / ofP hn =
      ((-1 : ℤ) : Frac (LvlK K₀ n)) * ((ofP hn)′ / ofP hn) +
        ((-(k : ℤ) : ℤ) : Frac (LvlK K₀ n)) * (Frac.C b0)′ := by
    have hC : (Frac.C b0)′ = Frac.C (T'.D b0) := Frac.derivation_C _ b0
    rw [hC, map_mul, map_natCast]
    push_cast
    field_simp
    exact neg_add _ _
  rw [e]
  exact (IsK₀LogForm.logDeriv_int (-1) h0).add ((IsK₀LogForm.deriv _).zsmul _)

theorem k0log_cmul_logDeriv {k : Type*} [Field k] [Differential k] (ι : K₀ →+* k) (c : K₀) (h : k) :
    IsK₀LogForm ι (ι c * (h′ / h)) := by
  by_cases hh : h = 0
  · rw [hh, div_zero, mul_zero]; simpa using IsK₀LogForm.deriv (ι := ι) (0 : k)
  · exact IsK₀LogForm.logDeriv c hh

theorem k0log_finsum {k : Type*} [Field k] [Differential k] (ι : K₀ →+* k) {α : Type*}
    (s : Finset α) (F : α → k) (hF : ∀ i ∈ s, IsK₀LogForm ι (F i)) :
    IsK₀LogForm ι (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsK₀LogForm.deriv (ι := ι) (0 : k)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- **K3-LD over `K₀` (log-level descent).** Over a regular `T.snoc (log u0)`: an element `β` of the
level below that has `K₀`-log form in `LvlK K₀ n (t)` already has it in `LvlK K₀ n`. As
`qlog_log_descent` (Rosenlicht's tracked core): `β = Σ ι(cᵢ)·lcᵢ′/lcᵢ + c₁·Du0/u0 + c₀′` with
`c₁′ = 0`, so `c₁ ∈ K₀` by regularity. -/
theorem k0log_log_descent {n : ℕ} (T : TowerK K₀ n) (u0 : LvlK K₀ n) (hu0 : u0 ≠ 0)
    (hreg : IsRegularTowerK (T.snoc (.log u0 hu0))) (β : LvlK K₀ n)
    (h : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T.snoc (.log u0 hu0)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) (LvlK.up β)) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    IsK₀LogForm (LvlK.cst n) β := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  have hT : IsRegularTowerK T := IsRegularTowerK.of_snoc hreg
  have hnc := hnc_of_regularK T (.log u0 hu0) hreg
    (CompPoly.CPolynomial.C (T.D u0 / u0)) (fun _ => rfl)
  rw [CompPoly.CPolynomial.C_toPoly] at hnc
  set Δ := monomialDerivation (algebraMap (Polynomial (LvlK K₀ n)) (RatFunc (LvlK K₀ n))
    (Polynomial.C (T.D u0 / u0)))
  have hD : ∀ f : LvlK K₀ (n + 1), Frac.toRF ((T.snoc (.log u0 hu0)).D f) = Δ (Frac.toRF f) := by
    intro f
    show Frac.toRF (Frac.derivation (CompPoly.CPolynomial.C (T.D u0 / u0)) (ofLK f)) = _
    rw [Frac.toRF_derivation, monomialDerivation_apply, Frac.tpRF_C]
    rfl
  obtain ⟨c, hs, -, he⟩ := h
  let R : LvlK K₀ (n + 1) →+* RatFunc (LvlK K₀ n) := Frac.toRFHom
  have hR : ∀ x : LvlK K₀ (n + 1), R x = Frac.toRF x := fun _ => rfl
  have he' := congrArg R he
  rw [map_add, map_list_sum, List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn] at he'
  have hβ : R (LvlK.up β) = algebraMap (LvlK K₀ n) (RatFunc (LvlK K₀ n)) β := by
    show Frac.toRF (Frac.C β) = _
    rw [Frac.toRF_C, RatFunc.algebraMap_eq_C]
  have hterm : ∀ p : K₀ × LvlK K₀ (n + 1),
      R (LvlK.cst (n + 1) p.1 * ((T.snoc (.log u0 hu0)).D p.2 / p.2)) =
      algebraMap (LvlK K₀ n) (RatFunc (LvlK K₀ n)) (LvlK.cst n p.1) *
        (Δ (Frac.toRF p.2) / Frac.toRF p.2) := by
    intro p
    rw [map_mul, map_div₀, hR, hR, hD]
    congr 1
    show Frac.toRF (Frac.C (LvlK.cst n p.1)) = _
    rw [Frac.toRF_C, RatFunc.algebraMap_eq_C]
  simp only [Function.comp_apply] at he'
  rw [hβ, hR, hD] at he'
  simp only [hterm] at he'
  obtain ⟨c₁, c₀, hc1, -, hA⟩ := exists_liouville_form_log_tracked hnc β
    (fun i : Fin hs.length => LvlK.cst n hs[(i : ℕ)].1) (fun i => Frac.toRF hs[(i : ℕ)].2)
    (Frac.toRF c) (by rw [he']; ring)
  obtain ⟨r, hr⟩ := hT c₁ hc1
  rw [hA, hr]
  refine ((k0log_finsum _ _ _ fun i _ => ?_).add (k0log_cmul_logDeriv _ r u0)).add
    (IsK₀LogForm.deriv c₀)
  exact k0log_cmul_logDeriv _ _ _

end Levels

end Risch.S2b.K1

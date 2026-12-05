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

end Place

end Risch.AlgC.M3

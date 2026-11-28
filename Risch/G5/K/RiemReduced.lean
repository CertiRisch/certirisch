import Risch.G5.K.RiemPlace
import Risch.G5.K.LiftDiv
import Risch.G5.Base.RiemReduced

/-!
# K0-3 step 5: G5c milestone 3 (C1d) over `K`: E-S2, reduced representatives (K0-E2)

Appendix D's K0-E2 `exists_reducedK`, the signed text, proved. `main`'s route (Hess's construction):
the largest `r` with `L(D − r·A) ≠ 0`, `z ≠ 0` in it, `E = D − r·A + (z)`. Over `K` the points are
taken over `𝕂 = ℚ̄₂` through an embedding `σ : K →+* 𝕂` built from `hK` (`IsAlgClosed.lift`: `K` is
algebraic over `ℚ`); it is in the proof only, not in the statement.

* `degK_liftDiv_nonnegσ`: `L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0` (`main`'s, through `σ`).
* `exists_mem_LSpaceσ`: `q₀·L(X_𝕂) → L(X)` over `k := σ(K)` (`σ.fieldRange`; Appendix D-4's "change to
  state": `v : Fin n → k[X]`), mapped back to `K` by `σ`'s inverse on its range.
* `exists_reducedK`: `riemann_core` at `k := σ(K)`, its `RatK` hypothesis K0-H16 (`liftDiv_ratKK`), the
  poles cleared by `exists_clear_poles` from K0-H17 (`liftDiv_algK`); the rest as `main`.
`sum_ordZ_zero`, `degK_zsmul` (generic) are reused from `main`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Coords

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
  (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
/-- **Every element of `FF C` is `(Σ bₖ yᵏ)/q`.** -/
lemma exists_coords_mulK (z : FF C) :
    ∃ q : K[X], q ≠ 0 ∧ ∃ b : Fin C.n → K[X], InRK C (algebraMap K[X] (FF C) q * z) b := by
  have halg : IsAlgebraic K[X] z :=
    (IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) (FF C)).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨q, hq0, hint⟩ := halg.exists_integral_multiple
  rw [Algebra.smul_def] at hint
  obtain ⟨b, hb⟩ := exists_inR_OCK C hf gw hgw ⟨_, hint⟩
  exact ⟨q, hq0, b, hb⟩

lemma inR_ne_zeroK {z : FF C} {b : Fin C.n → K[X]} (hz : InRK C z b) (hz0 : z ≠ 0) : b ≠ 0 := by
  rintro rfl
  apply hz0
  rw [hz]
  simp

include hf in
lemma ne_zero_of_inRK {z : FF C} {b : Fin C.n → K[X]} (hz : InRK C z b) (hb : b ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact hb (inR_uniqueK C hf hz (inR_zeroK C))

lemma Place.val_one'K (v : Risch.GC.K.Place C) : Risch.GC.K.Place.val C v 1 = 1 := by
  rcases v with v | w <;> simp [Risch.GC.K.Place.val, map_one]

lemma Place.val_div'K (v : Risch.GC.K.Place C) (x : FF C) {y : FF C} (hy : y ≠ 0) :
    Risch.GC.K.Place.val C v (x / y) =
      Risch.GC.K.Place.val C v x * (Risch.GC.K.Place.val C v y)⁻¹ := by
  have h1 : Risch.GC.K.Place.val C v y * Risch.GC.K.Place.val C v y⁻¹ = 1 := by
    rw [← Place.val_mul'K, mul_inv_cancel₀ hy, Place.val_one'K]
  rw [div_eq_mul_inv, Place.val_mul'K, eq_inv_of_mul_eq_one_right h1]

lemma Place.val_inv'K (v : Risch.GC.K.Place C) {z : FF C} (hz : z ≠ 0) :
    Risch.GC.K.Place.val C v z⁻¹ = (Risch.GC.K.Place.val C v z)⁻¹ := by
  have h1 : Risch.GC.K.Place.val C v z * Risch.GC.K.Place.val C v z⁻¹ = 1 := by
    rw [← Place.val_mul'K, mul_inv_cancel₀ hz, Place.val_one'K]
  exact eq_inv_of_mul_eq_one_right h1

end Coords

section Bound

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
  (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (hgcd : Nat.gcd C.n f.natDegree = 1)

/-- The order of an element with coordinates, as an integer, at a point over `v` (D-S2). -/
lemma ordZ_bridgeσ (σ : K →+* 𝕂) (v : Risch.GC.K.Place C) (P : G5.PtK 𝕂) (z : FF C)
    (b : Fin C.n → K[X])
    (hbr : G5.ordK C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (b k)) P =
      ((-(WithZero.log (Risch.GC.K.Place.val C v z)) : ℤ) : WithTop ℤ)) :
    G5.ordZ C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (b k)) P =
      -(WithZero.log (Risch.GC.K.Place.val C v z)) := by
  unfold G5.ordZ; rw [hbr]; exact WithTop.untopD_coe _ _

include hf gw hgw hgcd in
/-- **`L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0`**, through `σ`. -/
theorem degK_liftDiv_nonnegσ (σ : K →+* 𝕂) (X : Risch.GC.K.Divisor C) (z : FF C)
    (hz : z ∈ Risch.GC.K.LSpace C X) (hz0 : z ≠ 0) :
    0 ≤ G5.degK (liftDivK σ C f X) := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hn0 : 0 < C.n := by omega
  have hnK : (C.n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨q, hq0, b, hb⟩ := exists_coords_mulK C hf gw hgw z
  have hqF0 : algebraMap K[X] (FF C) q ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq0)
  have hw0 : algebraMap K[X] (FF C) q * z ≠ 0 := mul_ne_zero hqF0 hz0
  have hb0 : b ≠ 0 := inR_ne_zeroK C hb hw0
  set F := toKKσ σ (CPolynomial.toPoly f) with hFdef
  set bK : Fin C.n → 𝕂[X] := fun k => toKKσ σ (b k)
  set qK : Fin C.n → 𝕂[X] := fun k => toKKσ σ (G5.polyB C.n q k)
  have hfP0 : CPolynomial.toPoly f ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_zero, ← CPolynomial.natDegree_toPoly] at this
    rw [this, Nat.gcd_zero_right] at hgcd
    omega
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hfP0
  have hgcdK : Nat.gcd C.n F.natDegree = 1 := by
    rw [hFdef, toKKσ, natDegree_map, ← CPolynomial.natDegree_toPoly]; exact hgcd
  have hbK0 : bK ≠ 0 := by
    intro h0
    apply hb0
    funext k
    exact (Polynomial.map_eq_zero_iff σ.injective).1 (congrFun h0 k)
  have hNb : G5.nrmK C.n F bK ≠ 0 := G5.nrmK_ne_zero_of_ne C.n hnK F hF0 hgcdK bK hbK0
  have hqKe : qK = G5.polyB C.n (toKKσ σ q) := toKKσ_polyB σ q
  have hqK0 : toKKσ σ q ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hq0
  have hNq : G5.nrmK C.n F qK ≠ 0 := by rw [hqKe, G5.nrmK_polyB]; exact pow_ne_zero _ hqK0
  -- pointwise: `div b − div q ≥ −X_𝕂` on the curve
  have hpt : ∀ P, G5.onCurveK C.n F P →
      -(liftDivK σ C f X P) ≤ G5.ordZ C.n F bK P - G5.ordZ C.n F qK P := by
    intro P hP
    by_cases hover : ∃ v, OverPlσ σ C f v P
    · obtain ⟨v, hv⟩ := hover
      rw [liftDiv_overσ C hf gw hgw σ hgcd X v P hv]
      have z1 := ordZ_bridgeσ C σ v P _ b
        (ordK_bridgeσ C σ f hf gw hgw hgcd v P hv _ b hb hw0)
      have z2 := ordZ_bridgeσ C σ v P _ (G5.polyB C.n q)
        (ordK_bridgeσ C σ f hf gw hgw hgcd v P hv _ (G5.polyB C.n q) (inR_polyBK C q) hqF0)
      rw [z1, z2, Place.val_mul'K, WithZero.log_mul (Place.val_ne_zero'K C v hqF0)
        (Place.val_ne_zero'K C v hz0)]
      have := (WithZero.log_le_iff_le_exp (Place.val_ne_zero'K C v hz0)).2 (hz v)
      linarith
    · push Not at hover
      rw [liftDiv_not_overσ σ C f X P hover]
      have h1 : G5.ordK C.n F bK P = 0 := by
        by_contra h
        have hbk : ∃ k, b k ≠ 0 := by
          by_contra hno; push Not at hno; exact hb0 (funext hno)
        obtain ⟨v, hv, -⟩ := overPl_uniqueσ C σ f hf gw hgw hgcd P hP b hbk h
        exact hover v hv
      have h2 : G5.ordK C.n F qK P = 0 := by
        by_contra h
        obtain ⟨v, hv, -⟩ := overPl_uniqueσ C σ f hf gw hgw hgcd P hP (G5.polyB C.n q)
          ⟨⟨0, hn0⟩, by simp [G5.polyB, hq0]⟩ h
        exact hover v hv
      simp [G5.ordZ, h1, h2]
  -- the sums
  let T : Finset (G5.PtK 𝕂) := G5.fibOver C.n F (G5.nrmK C.n F bK) ∪
    G5.fibOver C.n F (G5.nrmK C.n F qK) ∪ (liftDivK σ C f X).support ∪ {none}
  have hsb := G5.sum_ordZ_zero C.n hn0 hnK F bK hNb T (by
    intro P hP; simp only [T, Finset.mem_union, Finset.mem_singleton] at hP ⊢; tauto)
  have hsq := G5.sum_ordZ_zero C.n hn0 hnK F qK hNq T (by
    intro P hP; simp only [T, Finset.mem_union, Finset.mem_singleton] at hP ⊢; tauto)
  have hsumX : ∑ P ∈ T, (if G5.onCurveK C.n F P then -(liftDivK σ C f X P) else 0) =
      -G5.degK (liftDivK σ C f X) := by
    have hsub : (liftDivK σ C f X).support ⊆ T := fun P hP => by simp only [T]; simp [hP]
    rw [G5.degK, Finsupp.sum, ← Finset.sum_neg_distrib, ← Finset.sum_subset hsub fun P _ hP => by
      rw [Finsupp.notMem_support_iff.1 hP]; simp]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [if_pos (liftDiv_onCurveσ C hf gw hgw σ X P (Finsupp.mem_support_iff.1 hP))]
  have hle : ∑ P ∈ T, (if G5.onCurveK C.n F P then -(liftDivK σ C f X P) else 0) ≤
      ∑ P ∈ T, ((if G5.onCurveK C.n F P then G5.ordZ C.n F bK P else 0) -
        (if G5.onCurveK C.n F P then G5.ordZ C.n F qK P else 0)) := by
    refine Finset.sum_le_sum fun P _ => ?_
    split_ifs with h
    · exact hpt P h
    · simp
  rw [Finset.sum_sub_distrib, hsb, hsq, hsumX] at hle
  linarith

/-- `σ`'s range is `K` again: the coefficients of `k := σ(K)` read back in `K`. -/
lemma map_rangeRestrictField_symmσ (σ : K →+* 𝕂) (a : σ.fieldRange[X]) :
    (a.map (σ.rangeRestrictFieldEquiv).symm.toRingHom).map σ = a.map (algebraMap σ.fieldRange 𝕂) := by
  rw [Polynomial.map_map]
  congr 1
  ext x
  change σ ((σ.rangeRestrictFieldEquiv).symm x) = (x : 𝕂)
  have := congrArg Subtype.val ((σ.rangeRestrictFieldEquiv).apply_symm_apply x)
  exact this

include hf gw hgw hgcd in
/-- **`q₀·L(X_𝕂)` gives elements of `L(X)`**, over `k := σ(K)` (Appendix D-4: `v : Fin n → k[X]`). -/
theorem exists_mem_LSpaceσ (σ : K →+* 𝕂) (X : Risch.GC.K.Divisor C) (q₀ : σ.fieldRange[X])
    (hq₀ : q₀ ≠ 0) (b : Fin C.n → σ.fieldRange[X]) (hb0 : b ≠ 0)
    (hL : b ∈ G5.LKq (K := 𝕂) σ.fieldRange C.n ((CPolynomial.toPoly f).map σ.rangeRestrictField) q₀
      (liftDivK σ C f X)) :
    ∃ z : FF C, z ≠ 0 ∧ z ∈ Risch.GC.K.LSpace C X := by
  set e := (σ.rangeRestrictFieldEquiv).symm.toRingHom with he
  have hmap : ∀ a : σ.fieldRange[X], (a.map e).map σ = a.map (algebraMap σ.fieldRange 𝕂) :=
    map_rangeRestrictField_symmσ σ
  have he_inj : Function.Injective e := (σ.rangeRestrictFieldEquiv).symm.injective
  set b' : Fin C.n → K[X] := fun k => (b k).map e with hb'def
  set q' : K[X] := q₀.map e with hq'def
  have hb'0 : b' ≠ 0 := by
    intro h0; apply hb0; funext k
    exact (Polynomial.map_eq_zero_iff he_inj).1 (congrFun h0 k)
  have hq'0 : q' ≠ 0 := (Polynomial.map_ne_zero_iff he_inj).2 hq₀
  set w : FF C := ∑ k, algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) (b' k)) *
    yF C ^ (k : ℕ)
  have hw : InRK C w b' := rfl
  have hw0 : w ≠ 0 := ne_zero_of_inRK C hf hw hb'0
  have hqF0 : algebraMap K[X] (FF C) q' ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq'0)
  refine ⟨w / algebraMap K[X] (FF C) q', div_ne_zero hw0 hqF0, fun v => ?_⟩
  obtain ⟨P, hP⟩ := exists_overPlσ C hf gw hgw σ v
  have hon := overPl_onCurveσ C σ v P hP
  have hF : ((CPolynomial.toPoly f).map σ.rangeRestrictField).map (algebraMap σ.fieldRange 𝕂) =
      toKKσ σ (CPolynomial.toPoly f) := by
    rw [Polynomial.map_map, toKKσ]; rfl
  rw [← hF] at hon
  have hLP := hL P hon
  rw [liftDiv_overσ C hf gw hgw σ hgcd X v P hP] at hLP
  have e1 := ordK_bridgeσ C σ f hf gw hgw hgcd v P hP w b' hw hw0
  have e2 := ordK_bridgeσ C σ f hf gw hgw hgcd v P hP _ (G5.polyB C.n q') (inR_polyBK C q') hqF0
  have hc : G5.cstK C.n (q₀.map (algebraMap σ.fieldRange 𝕂)) =
      fun k => toKKσ σ (G5.polyB C.n q' k) := by
    rw [toKKσ_polyB, toKKσ, hq'def, hmap]; rfl
  have hb' : (fun i => (b i).map (algebraMap σ.fieldRange 𝕂)) = fun k => toKKσ σ (b' k) := by
    funext k; rw [toKKσ, hb'def, hmap]
  rw [hc, hb', hF, e1, e2, ← WithTop.coe_add] at hLP
  have hle := WithTop.coe_le_coe.1 hLP
  have hvw := Place.val_ne_zero'K C v hw0
  have hvq := Place.val_ne_zero'K C v hqF0
  rw [Place.val_div'K C v w hqF0, ← WithZero.log_le_iff_le_exp (mul_ne_zero hvw (inv_ne_zero hvq)),
    WithZero.log_mul hvw (inv_ne_zero hvq), WithZero.log_inv]
  linarith

end Bound

/-- **K0-E2 (E-S2 over `K`; A.7's preview restated).** -/
theorem exists_reducedK (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (s t : Poly K) (hgw : s * f + t * CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (A : Risch.GC.K.Place C) (Dv : Risch.GC.K.Divisor C) :
    ∃ (E : Risch.GC.K.Divisor C) (r : ℤ) (a : FF C),
      Risch.GC.K.IsReducedAlong C A E ∧
        Risch.GC.K.PrincipalRel C Dv (E + r • Finsupp.single A 1) a := by
  classical
  set gw : GoodWK K := ⟨s, t⟩ with hgwdef
  have hgw' : gw.s * f + gw.t * CPolynomial.derivative f = 1 := hgw
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hn0 : 0 < C.n := by omega
  have hnK : (C.n : PadicAlgCl 2) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the embedding, from `K` algebraic over `ℚ` (proof-internal)
  let σ : K →+* PadicAlgCl 2 := (IsAlgClosed.lift : K →ₐ[ℚ] PadicAlgCl 2).toRingHom
  -- `S r`: `L(D − r·A) ≠ 0`
  let S : ℤ → Prop := fun r => ∃ z : FF C, z ≠ 0 ∧
    z ∈ Risch.GC.K.LSpace C (Dv - r • Finsupp.single A 1)
  have hdeg : ∀ r : ℤ, G5.degK (liftDivK σ C f (Dv - r • Finsupp.single A 1)) =
      G5.degK (liftDivK σ C f Dv) - r * G5.degK (ptsKσ σ C f A) := by
    intro r
    rw [sub_eq_add_neg, liftDiv_addσ, ← neg_smul, liftDiv_zsmulσ, liftDiv_singleσ, G5.degK_add,
      G5.degK_zsmul]
    ring
  have hA1 := one_le_degK_ptsKσ C hf gw hgw' σ A
  -- bounded above
  have hbdd : ∃ b : ℤ, ∀ r, S r → r ≤ b := by
    refine ⟨max 0 (G5.degK (liftDivK σ C f Dv)), fun r ⟨z, hz0, hz⟩ => ?_⟩
    have h := degK_liftDiv_nonnegσ C hf gw hgw' hgcd σ _ z hz hz0
    rw [hdeg] at h
    rcases le_or_gt r 0 with hr | hr
    · exact hr.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
  -- nonempty, by E-S1 over `k := σ(K) ⊆ ℚ̄₂`
  have hne : ∃ r, S r := by
    set g : ℤ := (((C.n - 1) * ((CPolynomial.toPoly f).natDegree - 1) / 2 : ℕ) : ℤ)
    set r₁ : ℤ := -(|G5.degK (liftDivK σ C f Dv)| + g)
    refine ⟨r₁, ?_⟩
    set X := Dv - r₁ • Finsupp.single A 1
    set Fk : σ.fieldRange[X] := (CPolynomial.toPoly f).map σ.rangeRestrictField with hFk
    have hFk𝕂 : Fk.map (algebraMap σ.fieldRange (PadicAlgCl 2)) = toKKσ σ (CPolynomial.toPoly f) := by
      rw [hFk, Polynomial.map_map, toKKσ]; rfl
    have hsep : (Fk.map (algebraMap σ.fieldRange (PadicAlgCl 2))).Separable := by
      have hB := bezout_toPolyK hgw'
      rw [hFk𝕂, toKKσ]
      exact Polynomial.Separable.map ⟨_, _, hB⟩
    have hgcd' : Nat.gcd C.n Fk.natDegree = 1 := by
      rw [hFk, natDegree_map, ← CPolynomial.natDegree_toPoly]; exact hgcd
    obtain ⟨q₀, hq₀, hpole⟩ := G5.exists_clear_poles (K := PadicAlgCl 2) C.n hn0 Fk
      (liftDivK σ C f X) (fun ξ η h => (liftDiv_algK σ C hf gw hgw' X ξ η h).1)
    obtain ⟨r, v, hv, hmem, hr⟩ := G5.riemann_core (K := PadicAlgCl 2) (k := σ.fieldRange) C.n hn hnK
      Fk hsep hgcd' (liftDivK σ C f X) (liftDiv_ratKK σ C hf gw hgw' X)
      (fun P h => by rw [hFk𝕂]; exact liftDiv_onCurveσ C hf gw hgw' σ X P h) q₀ hq₀
      (fun ξ η _ => hpole ξ η)
    have hX := hdeg r₁
    have hr1 : 1 ≤ r := by
      have hFdeg : Fk.natDegree = (CPolynomial.toPoly f).natDegree := by rw [hFk, natDegree_map]
      have h1 : G5.degK (liftDivK σ C f X) ≥ g := by
        rw [hX]
        have h2 : -r₁ * G5.degK (ptsKσ σ C f A) ≥ -r₁ := by
          have : 0 ≤ -r₁ := by
            have := abs_nonneg (G5.degK (liftDivK σ C f Dv)); have : (0 : ℤ) ≤ g := Nat.cast_nonneg _
            omega
          nlinarith
        have := le_abs_self (G5.degK (liftDivK σ C f Dv))
        have := neg_abs_le (G5.degK (liftDivK σ C f Dv))
        linarith
      have : G5.degK (liftDivK σ C f X) - g + 1 ≤ (r : ℤ) := by rw [hFdeg] at hr; exact hr
      omega
    exact exists_mem_LSpaceσ C hf gw hgw' hgcd σ X q₀ hq₀ (v ⟨0, hr1⟩) (hv.ne_zero _) (hmem _)
  obtain ⟨r₀, hr₀, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  obtain ⟨z, hz0, hz⟩ := hr₀
  -- the divisor of `z`
  have hv0 : ∀ q : Risch.GC.K.Place C, Risch.GC.K.Place.val C q z ≠ 0 := fun q =>
    Place.val_ne_zero'K C q hz0
  have hfin : {q : Risch.GC.K.Place C | Risch.GC.K.Place.val C q z ≠ 1}.Finite := by
    have hinf : (Set.range (Sum.inr : Risch.GC.K.InfPlace C → Risch.GC.K.Place C)).Finite := by
      have : Subsingleton (Risch.GC.K.InfPlace C) :=
        ⟨fun w₁ w₂ => infPlace_uniqueK C f hf hgcd gw hgw' w₁ w₂⟩
      exact Set.finite_range _
    refine (((HeightOneSpectrum.Support.finite (Risch.GC.K.OC C) z).union
      (HeightOneSpectrum.Support.finite (Risch.GC.K.OC C) z⁻¹)).image Sum.inl |>.union hinf).subset ?_
    rintro (v | w) hq
    · left
      refine ⟨v, ?_, rfl⟩
      have h1 : v.valuation (FF C) z ≠ 1 := hq
      have h0 : v.valuation (FF C) z ≠ 0 := hv0 (.inl v)
      rcases lt_or_gt_of_ne h1 with h | h
      · right
        show 1 < v.valuation (FF C) z⁻¹
        rw [map_inv₀]
        exact (one_lt_inv₀ (zero_lt_iff.2 h0)).2 h
      · left; exact h
    · right; exact ⟨w, rfl⟩
  let divZ : Risch.GC.K.Divisor C :=
    Finsupp.ofSupportFinite (fun q => -(WithZero.log (Risch.GC.K.Place.val C q z))) (by
      refine hfin.subset fun q hq => ?_
      intro h1
      apply hq
      show -(WithZero.log (Risch.GC.K.Place.val C q z)) = 0
      rw [h1, WithZero.log_one, neg_zero])
  have hdivZ : ∀ q, divZ q = -(WithZero.log (Risch.GC.K.Place.val C q z)) := fun q => by
    simp only [divZ, Finsupp.ofSupportFinite_coe]
  have hlogz : ∀ q, WithZero.log (Risch.GC.K.Place.val C q z) ≤
      (Dv - r₀ • Finsupp.single A 1 : Risch.GC.K.Divisor C) q := fun q =>
    (WithZero.log_le_iff_le_exp (hv0 q)).2 (hz q)
  refine ⟨Dv - r₀ • Finsupp.single A 1 + divZ, r₀, z⁻¹, ⟨?_, ?_⟩, inv_ne_zero hz0, fun q => ?_⟩
  · -- `E ≥ 0`
    rw [Finsupp.le_def]
    intro q
    rw [Finsupp.add_apply, hdivZ]
    have := hlogz q
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linarith
  · -- `L(E − A) = 0`
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨fun q => ?_, fun w hw => ?_⟩
    · rcases q with v | w' <;> simp [Risch.GC.K.Place.val]
    · by_contra hw0
      have hS : S (r₀ + 1) := by
        refine ⟨w * z, mul_ne_zero hw0 hz0, fun q => ?_⟩
        rw [Place.val_mul'K, ← WithZero.exp_log (hv0 q)]
        have h1 := hw q
        calc Risch.GC.K.Place.val C q w * WithZero.exp (WithZero.log (Risch.GC.K.Place.val C q z))
            ≤ WithZero.exp ((Dv - r₀ • Finsupp.single A 1 + divZ - Finsupp.single A 1 :
                Risch.GC.K.Divisor C) q) *
                WithZero.exp (WithZero.log (Risch.GC.K.Place.val C q z)) := mul_le_mul_left h1 _
          _ = WithZero.exp ((Dv - (r₀ + 1) • Finsupp.single A 1 : Risch.GC.K.Divisor C) q) := by
              rw [← WithZero.exp_add]
              congr 1
              simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
                Finsupp.smul_apply, smul_eq_mul, hdivZ]
              ring
      have := hmax _ hS
      omega
  · -- `D = E + r·A + (z⁻¹)`
    rw [Place.val_inv'K C q hz0, ← WithZero.exp_log (hv0 q), ← WithZero.exp_neg]
    congr 1
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hdivZ]
    ring

end Risch.G5.K

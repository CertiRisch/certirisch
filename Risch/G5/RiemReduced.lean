import Risch.G5.RiemPlace
import Risch.G5.RiemTors
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# G5c milestone 3 (C1d): E-S2, reduced representatives over `ℚ`

ADR 0038 amendment E, E-S2 `exists_reduced` (signed off 2026-11-19). Hess's construction
(review answer 2): take the largest `r` with `L(D − r·A) ≠ 0` and `z ≠ 0` in it; then
`E = D − r·A + (z)` is maximally reduced along `A`, and `D = E + r·A + (z⁻¹)`.

* `L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0` (`degK_liftDiv_nonneg`): write `z = (Σ bₖ yᵏ)/q`
  (`exists_coords_mul`); on `𝕂`-points `div b − div q` has degree `0` (`sum_ordZ_zero`), and at a
  point over `v` it is `ord_v z ≥ −X(v)` (D-S2 `ordK_bridge`); points over no place contribute `0`
  (`overPl_unique`).
* `q₀·L(X_𝕂) → L(X)` (`exists_mem_LSpace`): `z = (Σ bₖ yᵏ)/q₀`, checked at a point over each place
  (`exists_overPl`, `ordK_bridge`).
* `L(D − r·A) ≠ 0` for `r ≪ 0`: E-S1 over `ℚ ⊆ 𝕂` on the pullback (`liftDiv`), whose degree grows
  with `−r` (`one_le_degK_ptsK`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

section SumZero

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

open Classical in
/-- **`deg div c = 0`** on a finite set containing the fibres over the roots of `N(c)` and `∞`. -/
lemma sum_ordZ_zero (n : ℕ) (hn0 : 0 < n) (hnK : (n : K) ≠ 0) (F : K[X]) (c : Fin n → K[X])
    (hc : nrmK n F c ≠ 0) (T : Finset (PtK K)) (hsub : fibOver n F (nrmK n F c) ∪ {none} ⊆ T) :
    ∑ P ∈ T, (if onCurveK n F P then ordZ n F c P else 0) = 0 := by
  classical
  rw [← Finset.sum_subset hsub fun P _ hP => ?_]
  · rw [Finset.sum_union (Finset.disjoint_singleton_right.2 fun h => by
        obtain ⟨ξ, η, he, -⟩ := (mem_fibOver n hn0 F _ hc _).1 h; cases he)]
    rw [Finset.sum_singleton, if_pos (show onCurveK n F none from trivial)]
    have h1 := sum_ordK_fibOver n hnK F c hc
    have h2 : ∑ P ∈ fibOver n F (nrmK n F c), (if onCurveK n F P then ordZ n F c P else 0) =
        (nrmK n F c).natDegree := by
      have : ∀ P ∈ fibOver n F (nrmK n F c), ordK n F c P =
          (((if onCurveK n F P then ordZ n F c P else 0 : ℤ)) : WithTop ℤ) := by
        intro P hP
        obtain ⟨ξ, η, rfl, hon, -⟩ := (mem_fibOver n hn0 F _ hc _).1 hP
        rw [if_pos (show onCurveK n F (some (ξ, η)) from hon)]
        exact ordK_eq_ordZ n hnK F c hc _ hon
      rw [Finset.sum_congr rfl this, ← WithTop.coe_sum] at h1
      exact WithTop.coe_injective h1
    rw [h2]
    have h3 : ordZ n F c none = -((nrmK n F c).natDegree : ℤ) := by
      simp only [ordZ, ordK, if_neg hc]
      exact WithTop.untopD_coe _ _
    rw [h3]; ring
  · rcases P with _ | ⟨ξ, η⟩
    · exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) hP
    · split_ifs with hon
      · have hξ : (nrmK n F c).eval ξ ≠ 0 := fun h0 =>
          hP (Finset.mem_union_left _ ((mem_fibOver n hn0 F _ hc _).2 ⟨ξ, η, rfl, hon, h0⟩))
        simp [ordZ, ordK_eq_zero_of_not_root n hnK F c hc ξ η hon hξ]
      · rfl

end SumZero

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Coords

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
/-- **Every element of `FF C` is `(Σ bₖ yᵏ)/q`.** -/
lemma exists_coords_mul (z : FF C) :
    ∃ q : ℚ[X], q ≠ 0 ∧ ∃ b : Fin C.n → ℚ[X], InR C (algebraMap ℚ[X] (FF C) q * z) b := by
  have halg : IsAlgebraic ℚ[X] z :=
    (IsFractionRing.isAlgebraic_iff ℚ[X] (RatFunc ℚ) (FF C)).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨q, hq0, hint⟩ := halg.exists_integral_multiple
  rw [Algebra.smul_def] at hint
  obtain ⟨b, hb⟩ := exists_inR_OC C hf gw hgw ⟨_, hint⟩
  exact ⟨q, hq0, b, hb⟩

lemma inR_ne_zero {z : FF C} {b : Fin C.n → ℚ[X]} (hz : InR C z b) (hz0 : z ≠ 0) : b ≠ 0 := by
  rintro rfl
  apply hz0
  rw [hz]
  simp

include hf in
lemma ne_zero_of_inR {z : FF C} {b : Fin C.n → ℚ[X]} (hz : InR C z b) (hb : b ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact hb (inR_unique C hf hz (inR_zero C))

lemma Place.val_one' (v : Place C) : Place.val C v 1 = 1 := by
  rcases v with v | w <;> simp [Place.val, map_one]

lemma Place.val_div' (v : Place C) (x : FF C) {y : FF C} (hy : y ≠ 0) :
    Place.val C v (x / y) = Place.val C v x * (Place.val C v y)⁻¹ := by
  have h1 : Place.val C v y * Place.val C v y⁻¹ = 1 := by
    rw [← Place.val_mul', mul_inv_cancel₀ hy, Place.val_one']
  rw [div_eq_mul_inv, Place.val_mul', eq_inv_of_mul_eq_one_right h1]

end Coords

section Bound

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (hgcd : Nat.gcd C.n f.natDegree = 1)

/-- The order of an element with coordinates, as an integer, at a point over `v` (D-S2). -/
lemma ordZ_bridge (v : Place C) (P : PtK 𝕂) (hP : OverPl (p := p) C f v P) (z : FF C)
    (b : Fin C.n → ℚ[X]) (hz : InR C z b) (hz0 : z ≠ 0)
    (hbr : ordK C.n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P =
      ((-(WithZero.log (Place.val C v z)) : ℤ) : WithTop ℤ)) :
    ordZ C.n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P =
      -(WithZero.log (Place.val C v z)) := by
  unfold ordZ; rw [hbr]; exact WithTop.untopD_coe _ _

include hf gw hgw hgcd in
/-- **`L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0`.** -/
theorem degK_liftDiv_nonneg (X : Divisor C) (z : FF C) (hz : z ∈ LSpace C X) (hz0 : z ≠ 0) :
    0 ≤ degK (liftDiv (p := p) C f X) := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hn0 : 0 < C.n := by omega
  have hnK : (C.n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨q, hq0, b, hb⟩ := exists_coords_mul C hf gw hgw z
  have hqF0 : algebraMap ℚ[X] (FF C) q ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hq0)
  have hw0 : algebraMap ℚ[X] (FF C) q * z ≠ 0 := mul_ne_zero hqF0 hz0
  have hb0 : b ≠ 0 := inR_ne_zero C hb hw0
  set F := toKK (p := p) (CPolynomial.toPoly f) with hFdef
  set bK : Fin C.n → 𝕂[X] := fun k => toKK (p := p) (b k)
  set qK : Fin C.n → 𝕂[X] := fun k => toKK (p := p) (polyB C.n q k)
  have hfP0 : CPolynomial.toPoly f ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_zero, ← CPolynomial.natDegree_toPoly] at this
    rw [this, Nat.gcd_zero_right] at hgcd
    omega
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hfP0
  have hgcdK : Nat.gcd C.n F.natDegree = 1 := by
    rw [hFdef, toKK, natDegree_map, ← CPolynomial.natDegree_toPoly]; exact hgcd
  have hbK0 : bK ≠ 0 := by
    intro h0
    apply hb0
    funext k
    exact (Polynomial.map_eq_zero_iff (algebraMap ℚ 𝕂).injective).1 (congrFun h0 k)
  have hNb : nrmK C.n F bK ≠ 0 := nrmK_ne_zero_of_ne C.n hnK F hF0 hgcdK bK hbK0
  have hqKe : qK = polyB C.n (toKK (p := p) q) := toKK_polyB q
  have hqK0 : toKK (p := p) q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hq0
  have hNq : nrmK C.n F qK ≠ 0 := by rw [hqKe, nrmK_polyB]; exact pow_ne_zero _ hqK0
  -- pointwise: `div b − div q ≥ −X_𝕂` on the curve
  have hpt : ∀ P, onCurveK C.n F P →
      -(liftDiv (p := p) C f X P) ≤ ordZ C.n F bK P - ordZ C.n F qK P := by
    intro P hP
    by_cases hover : ∃ v, OverPl (p := p) C f v P
    · obtain ⟨v, hv⟩ := hover
      rw [liftDiv_over C hf gw hgw hgcd X v P hv]
      have z1 := ordZ_bridge C v P hv _ b hb hw0
        (ordK_bridge C f hf gw hgw hgcd v P hv _ b hb hw0)
      have z2 := ordZ_bridge C v P hv _ (polyB C.n q) (inR_polyB C q) hqF0
        (ordK_bridge C f hf gw hgw hgcd v P hv _ (polyB C.n q) (inR_polyB C q) hqF0)
      rw [z1, z2, Place.val_mul', WithZero.log_mul (Place.val_ne_zero' C v hqF0)
        (Place.val_ne_zero' C v hz0)]
      have := (WithZero.log_le_iff_le_exp (Place.val_ne_zero' C v hz0)).2 (hz v)
      linarith
    · push Not at hover
      rw [liftDiv_not_over C hf gw hgw X P hover]
      have h1 : ordK C.n F bK P = 0 := by
        by_contra h
        have hbk : ∃ k, b k ≠ 0 := by
          by_contra hno; push Not at hno; exact hb0 (funext hno)
        obtain ⟨v, hv, -⟩ := overPl_unique C f hf gw hgw hgcd P hP b hbk h
        exact hover v hv
      have h2 : ordK C.n F qK P = 0 := by
        by_contra h
        obtain ⟨v, hv, -⟩ := overPl_unique C f hf gw hgw hgcd P hP (polyB C.n q)
          ⟨⟨0, hn0⟩, by simp [polyB, hq0]⟩ h
        exact hover v hv
      simp [ordZ, h1, h2]
  -- the sums
  let T : Finset (PtK 𝕂) := fibOver C.n F (nrmK C.n F bK) ∪ fibOver C.n F (nrmK C.n F qK) ∪
    (liftDiv (p := p) C f X).support ∪ {none}
  have hsb := sum_ordZ_zero C.n hn0 hnK F bK hNb T (by
    intro P hP; simp only [T, Finset.mem_union, Finset.mem_singleton] at hP ⊢; tauto)
  have hsq := sum_ordZ_zero C.n hn0 hnK F qK hNq T (by
    intro P hP; simp only [T, Finset.mem_union, Finset.mem_singleton] at hP ⊢; tauto)
  have hsumX : ∑ P ∈ T, (if onCurveK C.n F P then -(liftDiv (p := p) C f X P) else 0) =
      -degK (liftDiv (p := p) C f X) := by
    have hsub : (liftDiv (p := p) C f X).support ⊆ T := fun P hP => by simp only [T]; simp [hP]
    rw [degK, Finsupp.sum, ← Finset.sum_neg_distrib, ← Finset.sum_subset hsub fun P _ hP => by
      rw [Finsupp.notMem_support_iff.1 hP]; simp]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [if_pos (liftDiv_onCurve C hf gw hgw X P (Finsupp.mem_support_iff.1 hP))]
  have hle : ∑ P ∈ T, (if onCurveK C.n F P then -(liftDiv (p := p) C f X P) else 0) ≤
      ∑ P ∈ T, ((if onCurveK C.n F P then ordZ C.n F bK P else 0) -
        (if onCurveK C.n F P then ordZ C.n F qK P else 0)) := by
    refine Finset.sum_le_sum fun P _ => ?_
    split_ifs with h
    · exact hpt P h
    · simp
  rw [Finset.sum_sub_distrib, hsb, hsq, hsumX] at hle
  linarith

include hf gw hgw hgcd in
/-- **`q₀·L(X_𝕂)` gives elements of `L(X)`.** -/
theorem exists_mem_LSpace (X : Divisor C) (q₀ : ℚ[X]) (hq₀ : q₀ ≠ 0) (b : Fin C.n → ℚ[X]) (hb0 : b ≠ 0)
    (hL : b ∈ LKq (K := 𝕂) ℚ C.n (CPolynomial.toPoly f) q₀ (liftDiv (p := p) C f X)) :
    ∃ z : FF C, z ≠ 0 ∧ z ∈ LSpace C X := by
  set w : FF C := ∑ k, algebraMap (RatFunc ℚ) (FF C) (algebraMap ℚ[X] (RatFunc ℚ) (b k)) *
    yF C ^ (k : ℕ)
  have hw : InR C w b := rfl
  have hw0 : w ≠ 0 := ne_zero_of_inR C hf hw hb0
  have hqF0 : algebraMap ℚ[X] (FF C) q₀ ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hq₀)
  refine ⟨w / algebraMap ℚ[X] (FF C) q₀, div_ne_zero hw0 hqF0, fun v => ?_⟩
  obtain ⟨P, hP⟩ := exists_overPl (p := p) C hf gw hgw v
  have hon := overPl_onCurve C v P hP
  have hLP := hL P hon
  rw [liftDiv_over C hf gw hgw hgcd X v P hP] at hLP
  have e1 := ordK_bridge C f hf gw hgw hgcd v P hP w b hw hw0
  have e2 := ordK_bridge C f hf gw hgw hgcd v P hP _ (polyB C.n q₀) (inR_polyB C q₀) hqF0
  have hc : cstK C.n (q₀.map (algebraMap ℚ 𝕂)) = fun k => toKK (p := p) (polyB C.n q₀ k) := by
    rw [toKK_polyB]; rfl
  have hb' : (fun i => (b i).map (algebraMap ℚ 𝕂)) = fun k => toKK (p := p) (b k) := rfl
  rw [hc, hb', show (CPolynomial.toPoly f).map (algebraMap ℚ 𝕂) = toKK (p := p) (CPolynomial.toPoly f)
    from rfl, e1, e2, ← WithTop.coe_add] at hLP
  have hle := WithTop.coe_le_coe.1 hLP
  have hvw := Place.val_ne_zero' C v hw0
  have hvq := Place.val_ne_zero' C v hqF0
  rw [Place.val_div' C v w hqF0, ← WithZero.log_le_iff_le_exp (mul_ne_zero hvw (inv_ne_zero hvq)),
    WithZero.log_mul hvw (inv_ne_zero hvq), WithZero.log_inv]
  linarith

end Bound

lemma degK_zsmul {K : Type*} (r : ℤ) (A : PtK K →₀ ℤ) : degK (r • A) = r * degK A := by
  rw [degK, degK, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp

lemma Place.val_inv' (C : Curve) [Fact (Irreducible C.toPolyK)] (v : Place C) {z : FF C}
    (hz : z ≠ 0) : Place.val C v z⁻¹ = (Place.val C v z)⁻¹ := by
  have h1 : Place.val C v z * Place.val C v z⁻¹ = 1 := by
    rw [← Place.val_mul', mul_inv_cancel₀ hz, Place.val_one']
  exact eq_inv_of_mul_eq_one_right h1

/-- **E-S2 (C1d), reduced representatives exist over `ℚ`.** (Signed off, ADR 0038 amendment E.) -/
theorem exists_reduced (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (A : Place C) (D : Divisor C) :
    ∃ (E : Divisor C) (r : ℤ) (a : FF C),
      IsReducedAlong C A E ∧ PrincipalRel C D (E + r • Finsupp.single A 1) a := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hn0 : 0 < C.n := by omega
  have hnK : (C.n : PadicAlgCl 2) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- `S r`: `L(D − r·A) ≠ 0`
  let S : ℤ → Prop := fun r => ∃ z : FF C, z ≠ 0 ∧ z ∈ LSpace C (D - r • Finsupp.single A 1)
  have hdeg : ∀ r : ℤ, degK (liftDiv (p := 2) C f (D - r • Finsupp.single A 1)) =
      degK (liftDiv (p := 2) C f D) - r * degK (ptsK (p := 2) C f A) := by
    intro r
    rw [sub_eq_add_neg, liftDiv_add, ← neg_smul, liftDiv_zsmul, liftDiv_single, degK_add, degK_zsmul]
    ring
  have hA1 := one_le_degK_ptsK (p := 2) C hf gw hgw A
  -- bounded above
  have hbdd : ∃ b : ℤ, ∀ r, S r → r ≤ b := by
    refine ⟨max 0 (degK (liftDiv (p := 2) C f D)), fun r ⟨z, hz0, hz⟩ => ?_⟩
    have h := degK_liftDiv_nonneg (p := 2) C hf gw hgw hgcd _ z hz hz0
    rw [hdeg] at h
    rcases le_or_gt r 0 with hr | hr
    · exact hr.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
  -- nonempty, by E-S1 over `ℚ ⊆ ℚ̄₂`
  have hne : ∃ r, S r := by
    set g : ℤ := (((C.n - 1) * ((CPolynomial.toPoly f).natDegree - 1) / 2 : ℕ) : ℤ)
    set r₁ : ℤ := -(|degK (liftDiv (p := 2) C f D)| + g)
    refine ⟨r₁, ?_⟩
    set X := D - r₁ • Finsupp.single A 1
    have hsep : ((CPolynomial.toPoly f).map (algebraMap ℚ (PadicAlgCl 2))).Separable := by
      have hB := bezout_toPoly hgw
      exact Polynomial.Separable.map ⟨_, _, hB⟩
    have hgcd' : Nat.gcd C.n (CPolynomial.toPoly f).natDegree = 1 := by
      rw [← CPolynomial.natDegree_toPoly]; exact hgcd
    obtain ⟨q₀, hq₀, hpole⟩ := exists_clear_poles (K := PadicAlgCl 2) C.n hn0 (CPolynomial.toPoly f)
      (liftDiv (p := 2) C f X) (fun ξ η h => (liftDiv_alg C hf gw hgw X ξ η h).1)
    obtain ⟨r, v, hv, hmem, hr⟩ := riemann_core (K := PadicAlgCl 2) (k := ℚ) C.n hn hnK
      (CPolynomial.toPoly f) hsep hgcd' (liftDiv (p := 2) C f X) (liftDiv_ratK C hf gw hgw X)
      (fun P h => liftDiv_onCurve C hf gw hgw X P h) q₀ hq₀ (fun ξ η _ => hpole ξ η)
    have hX := hdeg r₁
    have hr1 : 1 ≤ r := by
      have h1 : degK (liftDiv (p := 2) C f X) ≥ g := by
        rw [hX]
        have h2 : -r₁ * degK (ptsK (p := 2) C f A) ≥ -r₁ := by
          have : 0 ≤ -r₁ := by
            have := abs_nonneg (degK (liftDiv (p := 2) C f D)); have : (0 : ℤ) ≤ g := Nat.cast_nonneg _; omega
          nlinarith
        have := le_abs_self (degK (liftDiv (p := 2) C f D))
        have := neg_abs_le (degK (liftDiv (p := 2) C f D))
        linarith
      have : degK (liftDiv (p := 2) C f X) - g + 1 ≤ (r : ℤ) := hr
      omega
    exact exists_mem_LSpace (p := 2) C hf gw hgw hgcd X q₀ hq₀ (v ⟨0, hr1⟩) (hv.ne_zero _) (hmem _)
  obtain ⟨r₀, hr₀, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  obtain ⟨z, hz0, hz⟩ := hr₀
  -- the divisor of `z`
  have hv0 : ∀ q : Place C, Place.val C q z ≠ 0 := fun q => Place.val_ne_zero' C q hz0
  have hfin : {q : Place C | Place.val C q z ≠ 1}.Finite := by
    have hinf : (Set.range (Sum.inr : InfPlace C → Place C)).Finite := by
      have : Subsingleton (InfPlace C) := ⟨fun w₁ w₂ => infPlace_unique C f hf hgcd gw hgw w₁ w₂⟩
      exact Set.finite_range _
    refine (((HeightOneSpectrum.Support.finite (OC C) z).union
      (HeightOneSpectrum.Support.finite (OC C) z⁻¹)).image Sum.inl |>.union hinf).subset ?_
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
  let divZ : Divisor C := Finsupp.ofSupportFinite (fun q => -(WithZero.log (Place.val C q z))) (by
    refine hfin.subset fun q hq => ?_
    intro h1
    apply hq
    show -(WithZero.log (Place.val C q z)) = 0
    rw [h1, WithZero.log_one, neg_zero])
  have hdivZ : ∀ q, divZ q = -(WithZero.log (Place.val C q z)) := fun q => by
    simp only [divZ, Finsupp.ofSupportFinite_coe]
  have hlogz : ∀ q, WithZero.log (Place.val C q z) ≤ (D - r₀ • Finsupp.single A 1 : Divisor C) q := fun q =>
    (WithZero.log_le_iff_le_exp (hv0 q)).2 (hz q)
  refine ⟨D - r₀ • Finsupp.single A 1 + divZ, r₀, z⁻¹, ⟨?_, ?_⟩, inv_ne_zero hz0, fun q => ?_⟩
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
    · rcases q with v | w' <;> simp [Place.val]
    · by_contra hw0
      have hS : S (r₀ + 1) := by
        refine ⟨w * z, mul_ne_zero hw0 hz0, fun q => ?_⟩
        rw [Place.val_mul', ← WithZero.exp_log (hv0 q)]
        have h1 := hw q
        calc Place.val C q w * WithZero.exp (WithZero.log (Place.val C q z))
            ≤ WithZero.exp ((D - r₀ • Finsupp.single A 1 + divZ - Finsupp.single A 1 : Divisor C) q) *
                WithZero.exp (WithZero.log (Place.val C q z)) := mul_le_mul_left h1 _
          _ = WithZero.exp ((D - (r₀ + 1) • Finsupp.single A 1 : Divisor C) q) := by
              rw [← WithZero.exp_add]
              congr 1
              simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
                Finsupp.smul_apply, smul_eq_mul, hdivZ]
              ring
      have := hmax _ hS
      omega
  · -- `D = E + r·A + (z⁻¹)`
    rw [Place.val_inv' C q hz0, ← WithZero.exp_log (hv0 q), ← WithZero.exp_neg]
    congr 1
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hdivZ]
    ring

end Risch.G5

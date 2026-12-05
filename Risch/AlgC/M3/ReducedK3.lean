import Risch.AlgC.M3.LiftDiv3
import Risch.AlgC.M3.SumInf3
import Risch.AlgC.M3.RiemCore3
import Risch.AlgC.M3.BridgeTexts3
import Risch.G5.K.RiemReduced

/-!
# ADR 0060 stage S4: reduced representatives over `K` on K1 (`exists_reducedK3`'s core)

Milestone 2's `exists_reducedK` (Hess's construction: the largest `r` with `L(D − r·A) ≠ 0`, `z ≠ 0` in it,
`E = D − r·A + (z)`) on the K1 model, with no `gcd` condition:

* the degree bound `degK3_liftDiv_nonnegσ`: `L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0`, from `deg div = 0` on `PtK3`
  (`sum_ordK3_zero`) and the bridge (`ordK_bridgeσ3`, `overPl_uniqueσ3`). Norms are nonzero because
  `Yⁿ − f` is prime over `K[x]` (`Fact (Irreducible C.toPolyK)`; this covers a constant `f`);
* nonemptiness from `riemann_core3` at `k := σ(K)` (`liftDivσ3_ratK3`, `exists_clear_poles3`) and
  `exists_mem_LSpaceσ3` (elements of `L(X)` from `LKq3`);
* the places at infinity are finitely many (`infPlace_finite3`: each has a point `.inr u` over it, and `u`
  determines it).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.GC CompPoly IsDedekindDomain Risch.G5.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma degK3_add {L : Type*} (A B : PtK3 L →₀ ℤ) : degK3 (A + B) = degK3 A + degK3 B :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

lemma degK3_zsmul {L : Type*} (r : ℤ) (A : PtK3 L →₀ ℤ) : degK3 (r • A) = r * degK3 A := by
  rw [degK3, degK3, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp

section Bound

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
  (gw : Risch.GC.K.GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf in
/-- `Yⁿ − f` is prime over `K[x]`, so a nonzero element has a nonzero norm, also after `σ`. -/
lemma nrmK_toKKσ_ne_zero (σ : K →+* 𝕂) (c : Fin C.n → K[X]) (hc : c ≠ 0) :
    Risch.G5.nrmK C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (c k)) ≠ 0 := by
  have hprime : Prime ((X : (K[X])[X]) ^ C.n - Polynomial.C (CPolynomial.toPoly f)) := by
    have hirr : Irreducible C.toPoly :=
      (Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K) (Risch.GC.K.toPoly_monic C)).2
        (Fact.out : Irreducible C.toPolyK)
    rw [toPoly_of_superFK C hf] at hirr
    exact hirr.prime
  have hNK : Risch.G5.nrmK C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (c k)) =
      toKKσ σ (Risch.G5.nrmK C.n (CPolynomial.toPoly f) c) := by
    rw [Risch.G5.nrmK, Risch.G5.nrmK, Risch.G5.mulMatK_eq, Risch.G5.mulMatK_eq]
    conv_rhs => rw [toKKσ, ← coe_mapRingHom, RingHom.map_det, Risch.G5.map_mulMatG]
    rfl
  rw [hNK]
  exact (Polynomial.map_ne_zero_iff σ.injective).2 (Risch.G5.nrmK_ne_zero_of_prime C.n _ hprime c hc)

include hf gw hgw in
/-- **The places at infinity are finitely many.** -/
lemma infPlace_finite3 (σ : K →+* 𝕂) : Finite (Risch.GC.K.InfPlace C) := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgw
    exact zero_ne_one hgw
  set R := (infDatumK1 C.n (CPolynomial.toPoly f)).R.map σ with hR
  have hR0 : R ≠ 0 := by
    have hn0 : 0 < C.n := by have := Risch.G5.K.two_le_n_of_superFK hf; omega
    have hg0 : 0 < Nat.gcd C.n (CPolynomial.toPoly f).natDegree := Nat.gcd_pos_of_pos_left _ hn0
    intro h
    have := congrArg natDegree h
    rw [hR, show (infDatumK1 C.n (CPolynomial.toPoly f)).R =
        X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff
        from rfl, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      natDegree_X_pow_sub_C, natDegree_zero] at this
    omega
  have hu : ∀ w : Risch.GC.K.InfPlace C, ∃ u : 𝕂, OverPlσ3 σ C f (.inr w) (.inr u) :=
    fun w => exists_over_inr σ hf w
  let u : Risch.GC.K.InfPlace C → R.roots.toFinset := fun w =>
    ⟨(hu w).choose, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hR0).2 (hu w).choose_spec.1)⟩
  refine Finite.of_injective u fun w w' h => ?_
  have h' : (hu w).choose = (hu w').choose := congrArg Subtype.val h
  exact over_inr_unique hf hf0 σ _ w w' (hu w).choose_spec (h' ▸ (hu w').choose_spec)

lemma ordZ3_bridge (σ : K →+* 𝕂) (v : Risch.GC.K.Place C) (P : PtK3 𝕂) (z : FF C) (b : Fin C.n → K[X])
    (hbr : ordK3 C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (b k)) P =
      ((-(WithZero.log (Risch.GC.K.Place.val C v z)) : ℤ) : WithTop ℤ)) :
    (ordK3 C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (b k)) P).untopD 0 =
      -(WithZero.log (Risch.GC.K.Place.val C v z)) := by
  rw [hbr]; exact WithTop.untopD_coe _ _

include hf gw hgw in
/-- **`L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0`** on `PtK3`, through `σ`. -/
theorem degK3_liftDiv_nonnegσ (σ : K →+* 𝕂) (X : Risch.GC.K.Divisor C) (z : FF C)
    (hz : z ∈ Risch.GC.K.LSpace C X) (hz0 : z ≠ 0) :
    0 ≤ degK3 (liftDivσ3 σ C f X) := by
  classical
  have hn : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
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
  set qK : Fin C.n → 𝕂[X] := fun k => toKKσ σ (Risch.G5.polyB C.n q k)
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgw
    exact zero_ne_one hgw
  have hfP0 : CPolynomial.toPoly f ≠ 0 := fun h0 =>
    hf0 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hfP0
  have hqB0 : Risch.G5.polyB C.n q ≠ 0 := fun h0 => hq0 (by
    have := congrFun h0 ⟨0, hn0⟩; simpa [Risch.G5.polyB] using this)
  have hNb : Risch.G5.nrmK C.n F bK ≠ 0 := nrmK_toKKσ_ne_zero C hf σ b hb0
  have hNq : Risch.G5.nrmK C.n F qK ≠ 0 := nrmK_toKKσ_ne_zero C hf σ _ hqB0
  -- pointwise: `div b − div q ≥ −X_𝕂` on the curve
  have hpt : ∀ P, onCurveK3 C.n F P →
      -(liftDivσ3 σ C f X P) ≤ (ordK3 C.n F bK P).untopD 0 - (ordK3 C.n F qK P).untopD 0 := by
    intro P hP
    by_cases hover : ∃ v, OverPlσ3 σ C f v P
    · obtain ⟨v, hv⟩ := hover
      rw [liftDivσ3_over C hf gw hgw σ X v P hv]
      have z1 := ordZ3_bridge C σ v P _ b
        (Risch.G5.K.ordK_bridgeσ3 C σ f hf gw hgw v P hv _ b hb hw0)
      have z2 := ordZ3_bridge C σ v P _ (Risch.G5.polyB C.n q)
        (Risch.G5.K.ordK_bridgeσ3 C σ f hf gw hgw v P hv _ (Risch.G5.polyB C.n q) (inR_polyBK C q) hqF0)
      rw [z1, z2, Place.val_mul'K, WithZero.log_mul (Place.val_ne_zero'K C v hqF0)
        (Place.val_ne_zero'K C v hz0)]
      have := (WithZero.log_le_iff_le_exp (Place.val_ne_zero'K C v hz0)).2 (hz v)
      linarith
    · push Not at hover
      rw [liftDivσ3_not_over σ C f X P hover]
      have h1 : ordK3 C.n F bK P = 0 := by
        by_contra h
        have hbk : ∃ k, b k ≠ 0 := by
          by_contra hno; push Not at hno; exact hb0 (funext hno)
        obtain ⟨v, hv, -⟩ := Risch.G5.K.overPl_uniqueσ3 C σ f hf gw hgw P hP b hbk h
        exact hover v hv
      have h2 : ordK3 C.n F qK P = 0 := by
        by_contra h
        obtain ⟨v, hv, -⟩ := Risch.G5.K.overPl_uniqueσ3 C σ f hf gw hgw P hP (Risch.G5.polyB C.n q)
          ⟨⟨0, hn0⟩, by simp [Risch.G5.polyB, hq0]⟩ h
        exact hover v hv
      rw [h1, h2]; simp
  -- the sums
  let fA : Risch.G5.PtK 𝕂 → PtK3 𝕂 := fun P => Option.elim P (.inr 0) Sum.inl
  let T : Finset (PtK3 𝕂) := (Risch.G5.fibOver C.n F (Risch.G5.nrmK C.n F bK)).image fA ∪
    (Risch.G5.fibOver C.n F (Risch.G5.nrmK C.n F qK)).image fA ∪ (liftDivσ3 σ C f X).support ∪
    (infDatumK1 C.n F).R.roots.toFinset.image Sum.inr
  have hR0 : (infDatumK1 C.n F).R ≠ 0 := by
    have hg0 : 0 < Nat.gcd C.n F.natDegree := Nat.gcd_pos_of_pos_left _ hn0
    intro h
    have := congrArg natDegree h
    rw [show (infDatumK1 C.n F).R = Polynomial.X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff from rfl,
      natDegree_X_pow_sub_C, natDegree_zero] at this
    omega
  have hI : ∀ u : 𝕂, (infDatumK1 C.n F).R.IsRoot u → (.inr u : PtK3 𝕂) ∈ T := fun u hu => by
    simp only [T, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨u, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hR0).2 hu), rfl⟩
  have hsb := sum_ordK3_zero C.n hn hnK F hF0 bK hNb T (fun ξ η hon h0 => by
    simp only [T, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl ⟨some (ξ, η),
      (Risch.G5.mem_fibOver C.n hn0 F _ hNb _).2 ⟨ξ, η, rfl, hon, h0⟩, rfl⟩))) hI
  have hsq := sum_ordK3_zero C.n hn hnK F hF0 qK hNq T (fun ξ η hon h0 => by
    simp only [T, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨some (ξ, η),
      (Risch.G5.mem_fibOver C.n hn0 F _ hNq _).2 ⟨ξ, η, rfl, hon, h0⟩, rfl⟩))) hI
  have hsumX : ∑ P ∈ T, (if onCurveK3 C.n F P then -(liftDivσ3 σ C f X P) else 0) =
      -degK3 (liftDivσ3 σ C f X) := by
    have hsub : (liftDivσ3 σ C f X).support ⊆ T := fun P hP => by
      simp only [T, Finset.mem_union]; exact Or.inl (Or.inr hP)
    rw [degK3, Finsupp.sum, ← Finset.sum_neg_distrib, ← Finset.sum_subset hsub fun P _ hP => by
      rw [Finsupp.notMem_support_iff.1 hP]; simp]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [if_pos (liftDivσ3_onCurve C σ X P (Finsupp.mem_support_iff.1 hP))]
  have hle : ∑ P ∈ T, (if onCurveK3 C.n F P then -(liftDivσ3 σ C f X P) else 0) ≤
      ∑ P ∈ T, ((if onCurveK3 C.n F P then (ordK3 C.n F bK P).untopD 0 else 0) -
        (if onCurveK3 C.n F P then (ordK3 C.n F qK P).untopD 0 else 0)) := by
    refine Finset.sum_le_sum fun P _ => ?_
    split_ifs with h
    · exact hpt P h
    · simp
  rw [Finset.sum_sub_distrib, hsb, hsq, hsumX] at hle
  linarith

include hf gw hgw in
/-- **`q₀·L(X_𝕂)` gives elements of `L(X)`** on `PtK3`, over `k := σ(K)`. -/
theorem exists_mem_LSpaceσ3 (σ : K →+* 𝕂) (X : Risch.GC.K.Divisor C) (q₀ : σ.fieldRange[X])
    (hq₀ : q₀ ≠ 0) (b : Fin C.n → σ.fieldRange[X]) (hb0 : b ≠ 0)
    (hL : b ∈ LKq3 (K := 𝕂) σ.fieldRange C.n ((CPolynomial.toPoly f).map σ.rangeRestrictField) q₀
      (liftDivσ3 σ C f X)) :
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
  obtain ⟨P, hP⟩ := exists_overPlσ3 C hf gw hgw σ v
  have hon := overPl3_onCurveσ C σ v P hP
  have hF : ((CPolynomial.toPoly f).map σ.rangeRestrictField).map (algebraMap σ.fieldRange 𝕂) =
      toKKσ σ (CPolynomial.toPoly f) := by
    rw [Polynomial.map_map, toKKσ]; rfl
  rw [← hF] at hon
  have hLP := hL P hon
  rw [liftDivσ3_over C hf gw hgw σ X v P hP] at hLP
  have e1 := Risch.G5.K.ordK_bridgeσ3 C σ f hf gw hgw v P hP w b' hw hw0
  have e2 := Risch.G5.K.ordK_bridgeσ3 C σ f hf gw hgw v P hP _ (Risch.G5.polyB C.n q') (inR_polyBK C q') hqF0
  have hc : Risch.G5.cstK C.n (q₀.map (algebraMap σ.fieldRange 𝕂)) =
      fun k => toKKσ σ (Risch.G5.polyB C.n q' k) := by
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

/-- **`exists_reducedK3`'s core** (E-S2 over `K` on K1; no `gcd` condition). -/
theorem exists_reducedK3_core (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (s t : Poly K) (hgw : s * f + t * CPolynomial.derivative f = 1)
    (A : Risch.GC.K.Place C) (Dv : Risch.GC.K.Divisor C) :
    ∃ (E : Risch.GC.K.Divisor C) (r : ℤ) (a : FF C),
      Risch.GC.K.IsReducedAlong C A E ∧
        Risch.GC.K.PrincipalRel C Dv (E + r • Finsupp.single A 1) a := by
  classical
  set gw : Risch.GC.K.GoodWK K := ⟨s, t⟩ with hgwdef
  have hgw' : gw.s * f + gw.t * CPolynomial.derivative f = 1 := hgw
  have hn : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
  have hn0 : 0 < C.n := by omega
  have hnK : (C.n : PadicAlgCl 2) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the embedding, from `K` algebraic over `ℚ` (proof-internal)
  let σ : K →+* PadicAlgCl 2 := (IsAlgClosed.lift : K →ₐ[ℚ] PadicAlgCl 2).toRingHom
  -- `S r`: `L(D − r·A) ≠ 0`
  let S : ℤ → Prop := fun r => ∃ z : FF C, z ≠ 0 ∧
    z ∈ Risch.GC.K.LSpace C (Dv - r • Finsupp.single A 1)
  have hdeg : ∀ r : ℤ, degK3 (liftDivσ3 σ C f (Dv - r • Finsupp.single A 1)) =
      degK3 (liftDivσ3 σ C f Dv) - r * degK3 (ptsKσ3 σ C f A) := by
    intro r
    rw [sub_eq_add_neg, liftDivσ3_add, ← neg_smul, liftDivσ3_zsmul, liftDivσ3_single, degK3_add,
      degK3_zsmul]
    ring
  have hA1 := one_le_degK3_ptsKσ3 C hf gw hgw' σ A
  -- bounded above
  have hbdd : ∃ b : ℤ, ∀ r, S r → r ≤ b := by
    refine ⟨max 0 (degK3 (liftDivσ3 σ C f Dv)), fun r ⟨z, hz0, hz⟩ => ?_⟩
    have h := degK3_liftDiv_nonnegσ C hf gw hgw' σ _ z hz hz0
    rw [hdeg] at h
    rcases le_or_gt r 0 with hr | hr
    · exact hr.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
  -- nonempty, by Riemann's inequality (`riemann_core3`) over `k := σ(K) ⊆ ℚ̄₂`
  have hne : ∃ r, S r := by
    set g : ℤ := ((kumGenus C.n (CPolynomial.toPoly f).natDegree : ℕ) : ℤ)
    set r₁ : ℤ := -(|degK3 (liftDivσ3 σ C f Dv)| + g)
    refine ⟨r₁, ?_⟩
    set X := Dv - r₁ • Finsupp.single A 1
    set Fk : σ.fieldRange[X] := (CPolynomial.toPoly f).map σ.rangeRestrictField with hFk
    have hFk𝕂 : Fk.map (algebraMap σ.fieldRange (PadicAlgCl 2)) = toKKσ σ (CPolynomial.toPoly f) := by
      rw [hFk, Polynomial.map_map, toKKσ]; rfl
    have hsep : (Fk.map (algebraMap σ.fieldRange (PadicAlgCl 2))).Separable := by
      have hB := bezout_toPolyK hgw'
      rw [hFk𝕂, toKKσ]
      exact Polynomial.Separable.map ⟨_, _, hB⟩
    obtain ⟨q₀, hq₀, hpole⟩ := exists_clear_poles3 (L := PadicAlgCl 2) C.n hn0 Fk
      (liftDivσ3 σ C f X) (fun ξ η h => (liftDivσ3_alg C hf gw hgw' σ X ξ η h).1)
    obtain ⟨r, v, hv, hmem, hr⟩ := Risch.G5.riemann_core3 (K := PadicAlgCl 2) (k := σ.fieldRange) C.n hn hnK
      Fk hsep (liftDivσ3 σ C f X) (liftDivσ3_ratK3 C σ X)
      (fun P h => by rw [hFk𝕂]; exact liftDivσ3_onCurve C σ X P h) q₀ hq₀
      (fun ξ η _ => hpole ξ η)
    have hX := hdeg r₁
    have hr1 : 1 ≤ r := by
      have hFdeg : Fk.natDegree = (CPolynomial.toPoly f).natDegree := by rw [hFk, natDegree_map]
      have h1 : degK3 (liftDivσ3 σ C f X) ≥ g := by
        rw [hX]
        have h2 : -r₁ * degK3 (ptsKσ3 σ C f A) ≥ -r₁ := by
          have : 0 ≤ -r₁ := by
            have := abs_nonneg (degK3 (liftDivσ3 σ C f Dv)); have : (0 : ℤ) ≤ g := Nat.cast_nonneg _
            omega
          nlinarith
        have := le_abs_self (degK3 (liftDivσ3 σ C f Dv))
        have := neg_abs_le (degK3 (liftDivσ3 σ C f Dv))
        linarith
      have : degK3 (liftDivσ3 σ C f X) - g + 1 ≤ (r : ℤ) := by rw [hFdeg] at hr; exact hr
      omega
    exact exists_mem_LSpaceσ3 C hf gw hgw' σ X q₀ hq₀ (v ⟨0, hr1⟩) (hv.ne_zero _) (hmem _)
  obtain ⟨r₀, hr₀, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  obtain ⟨z, hz0, hz⟩ := hr₀
  -- the divisor of `z`
  have hv0 : ∀ q : Risch.GC.K.Place C, Risch.GC.K.Place.val C q z ≠ 0 := fun q =>
    Place.val_ne_zero'K C q hz0
  have hfin : {q : Risch.GC.K.Place C | Risch.GC.K.Place.val C q z ≠ 1}.Finite := by
    have hinf : (Set.range (Sum.inr : Risch.GC.K.InfPlace C → Risch.GC.K.Place C)).Finite := by
      have := infPlace_finite3 C hf gw hgw' σ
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

end Risch.AlgC.M3

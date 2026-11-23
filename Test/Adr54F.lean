import Risch.AlgC.M1.DPlaceOver
import Risch.AlgC.M1.ResZeroIff
import Risch.G5.CompDeg
import Risch.AlgC.M1.DPlaceEx
import Risch.AlgC.M1.FibreOf
import Risch.AlgC.F2.Deliver
import Risch.NumField.Irreducible
import Risch.Fac.FactorQ
import Risch.AlgC.M1.P2

/-!
# ADR 0054 amendment F: M1-S25's guards (permanent)

Amendment F's guards (`~/scratch/adr54/amendF/Guards.lean`), committed with the build of M1-S25
(rule 9b: each forgery found is a permanent test). Up to `end Risch.AlgC.M1.ReviewS25` this is the
first review's `~/scratch/review-m1s25/Cex.lean`, verbatim: `principal_descent_false` refutes
amendment F v1's text, and `unseen_place` exhibits the place of `L` that `hunseen` controls.
Then the guards of v2 and v3:
* `hunseen_excludes_cex`: v2's `hunseen` fails for the counterexample's `u = x − τ`;
* `honest_instance`: `u = x`, `D = div x` meet every hypothesis, and the conclusion holds;
* `hdeg_fails_Dinf` (namespace `ConfF`): the confirmation review's, verbatim;
* `cx_instance`: `u = τ·x` with `τ` transcendental (review L-1); every hypothesis holds, and the
  conclusion holds with `a = x`;
* `xzeta_no_D`: the negative guard for `hord`'s rationality content (review L-1, with `ζ` for `√2`;
  see amendment F v3).
The case that needs `hunseen` (M-2, `y² = x³ + 1`, `u = (y − 1 − λx)/(x − τ)`) is argued in the
ADR, not built: the dropped-`hunseen` mutant is a known survivor.
-/

open Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial CompPoly
open scoped Differential

namespace Risch.AlgC.M1.ReviewS25

/-- A realization over any algebraically closed `Ck` of characteristic `0` (GI-S9's construction,
generic in `Ck`; `exists_gReal_of` fixes `ℚ̄`). -/
theorem exists_algReal_any {inp : AlgInput} (Ck : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    (hirr0 : Irreducible (inp.C.toPoly.map
      ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp (Polynomial.mapRingHom (algebraMap ℚ Ck))))) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra Ck L)
      (_ : CharZero L), Nonempty (AlgReal inp Ck L) := by
  letI : Differential Ck := ⟨0⟩
  have : Fact (∀ c : Ck, c′ = 0) := ⟨fun _ => rfl⟩
  set ι : ℚ[X] →+* RatFunc Ck :=
    (algebraMap (Polynomial Ck) (RatFunc Ck)).comp (Polynomial.mapRingHom (algebraMap ℚ Ck)) with hι
  set fK : (RatFunc Ck)[X] := inp.C.toPoly.map ι with hfK
  have hirr : Irreducible fK := hirr0
  have hmon : fK.Monic := (toPoly_monic' inp.C).map ι
  have : Fact (Irreducible fK) := ⟨hirr⟩
  have : Fact fK.Monic := ⟨hmon⟩
  set L := AdjoinRoot fK
  set of := AdjoinRoot.of fK
  set x : L := of RatFunc.X
  set y : L := AdjoinRoot.root fK
  have hfK0 : fK ≠ 0 := hmon.ne_zero
  haveI : Module.Finite (RatFunc Ck) L := (AdjoinRoot.powerBasis hfK0).finite
  haveI : Algebra.IsAlgebraic (RatFunc Ck) L := Algebra.IsAlgebraic.of_finite _ _
  have hCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have halg : ∀ k : Ck, algebraMap Ck L k = of (RatFunc.C k) := fun k => by
    rw [IsScalarTower.algebraMap_apply Ck (RatFunc Ck) L, RatFunc.algebraMap_eq_C]; rfl
  have hofι : of.comp ι = Polynomial.eval₂RingHom (algebraMap ℚ L) x := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim ((of.comp ι).comp Polynomial.C)
        ((Polynomial.eval₂RingHom (algebraMap ℚ L) x).comp Polynomial.C))
    · simp [hι, x, RatFunc.algebraMap_X]
  set Kx : IntermediateField Ck L := IntermediateField.adjoin Ck {x}
  have hof : ∀ a : RatFunc Ck, of a ∈ Kx := by
    let T : Subfield (RatFunc Ck) := Kx.toSubfield.comap of
    have hT := Risch.G0.subfield_top T
      (fun k => by show of (RatFunc.C k) ∈ Kx; rw [← halg]; exact Kx.algebraMap_mem k)
      (IntermediateField.subset_adjoin Ck _ (Set.mem_singleton x))
    intro a
    have : a ∈ T := hT ▸ Subfield.mem_top a
    exact this
  refine ⟨L, inferInstance, inferInstance, inferInstance, hCharL, ⟨{
    x := x
    y := y
    x_deriv := by
      show (algebraMap (RatFunc Ck) L RatFunc.X)′ = 1
      rw [← algebraMap.coe_deriv, deriv_X]; exact algebraMap.coe_one
    curve := by
      have h := AdjoinRoot.eval₂_root fK
      rw [hfK, eval₂_map, hofι] at h
      exact h
    const := fun k => by
      rw [halg]
      show (algebraMap (RatFunc Ck) L (RatFunc.C k))′ = 0
      rw [← algebraMap.coe_deriv, deriv_C]; exact algebraMap.coe_zero
    constants := fun z hz => by
      have h := Risch.NonVac.constants_of_algebraic (C := Ck) (K := RatFunc Ck) (M := L)
        (algebraMap Ck (RatFunc Ck)) (fun a ha => by
          obtain ⟨k, hk⟩ := Risch.G0K.ratFunc_constants Ck a ha
          exact ⟨k, by rw [← hk, RatFunc.algebraMap_eq_C]⟩) z hz
      rwa [← IsScalarTower.algebraMap_eq] at h
    gen := ?_ }⟩⟩
  set S := IntermediateField.adjoin Ck ({x, y} : Set L)
  have hxS : Kx ≤ S := IntermediateField.adjoin.mono _ _ _ (by simp)
  have hyS : y ∈ S := IntermediateField.subset_adjoin Ck _ (by simp)
  rw [eq_top_iff]
  rintro z -
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  induction g using Polynomial.induction_on with
  | C a => exact hxS (hof a)
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial k a _ =>
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact S.mul_mem (hxS (hof a)) (_root_.pow_mem hyS _)


/-! ## The core: `u = x − τ` with `τ` transcendental meets `hord` for the polar part of `div x` -/

open IsDedekindDomain

section Core

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `D(P) = ord_P(x)` at the infinite places, `0` at the finite ones (`ord = −log val`). -/
noncomputable def Dinf (C : Curve) [Fact (Irreducible C.toPolyK)] : Divisor C :=
  Finsupp.ofSupportFinite (fun P => match P with
    | .inl _ => 0
    | .inr w => -WithZero.log (Place.val C (.inr w) (xF C))) (by
      have hX0 : algebraMap (Polynomial ℚ) (OC C.atInf) Polynomial.X ≠ 0 := fun h0 =>
        Polynomial.X_ne_zero ((algebraMap_OC_injective C.atInf) (h0.trans (map_zero _).symm))
      haveI : Finite (InfPlace C) := (finite_setOf_mem hX0).to_subtype
      refine (Set.finite_range (Sum.inr : InfPlace C → Place C)).subset ?_
      rintro (v | w) h
      · exact absurd rfl h
      · exact ⟨w, rfl⟩)

lemma Dinf_inl (C : Curve) [Fact (Irreducible C.toPolyK)] (v) : Dinf C (.inl v) = 0 := by
  simp [Dinf, Finsupp.ofSupportFinite_coe]

lemma Dinf_inr (C : Curve) [Fact (Irreducible C.toPolyK)] (w) :
    Dinf C (.inr w) = -WithZero.log (Place.val C (.inr w) (xF C)) := by
  simp [Dinf, Finsupp.ofSupportFinite_coe]

/-- `DOver` read with `ord = −log val`. -/
lemma dover_ord {R : AlgReal inp Ck L} {p : DPlace Ck L} {P : Place inp.C} {e : ℕ}
    (h : DOver R p P e) {a : FF inp.C} (ha : a ≠ 0) :
    (p.φ (embR R a)).order = (e : ℤ) * -WithZero.log (Place.val inp.C P a) :=
  h.2 a _ ha (by rw [neg_neg, WithZero.exp_log (Risch.G5.Place.val_ne_zero' inp.C P ha)])

lemma embR_poly (R : AlgReal inp Ck L) (g : ℚ[X]) :
    embR R (algebraMap ℚ[X] (FF inp.C) g) = aeval R.x g := by
  have : (embR R).comp (algebraMap ℚ[X] (FF inp.C)) = (aeval R.x : ℚ[X] →ₐ[ℚ] L).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show algebraMap ℚ[X] (FF inp.C) (Polynomial.C q) = (q : FF inp.C) from
        algebraMap_C_eq_ratCast q, map_ratCast, eq_ratCast]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [← xF_eq_algebraMap, embR_x]
  exact congrArg (· g) this

lemma V_const (p : DPlace Ck L) (k : Ck) : ordVal p.φ (algebraMap Ck L k) ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [ordVal_apply _ ((_root_.map_ne_zero _).2 hk), p.φ_C, HahnSeries.order_C, neg_zero,
      WithZero.exp_zero]

lemma V_const_eq (p : DPlace Ck L) {k : Ck} (hk : k ≠ 0) : ordVal p.φ (algebraMap Ck L k) = 1 := by
  rw [ordVal_apply _ ((_root_.map_ne_zero _).2 hk), p.φ_C, HahnSeries.order_C, neg_zero, WithZero.exp_zero]

lemma V_poly (p : DPlace Ck L) (z : L) (hz : ordVal p.φ z ≤ 1) (h : Ck[X]) :
    ordVal p.φ (aeval z h) ≤ 1 := by
  induction h using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact ((ordVal p.φ).map_add _ _).trans (max_le ha hb)
  | monomial n c =>
    rw [aeval_monomial, Valuation.map_mul, Valuation.map_pow]
    calc ordVal p.φ (algebraMap Ck L c) * ordVal p.φ z ^ n ≤ 1 * 1 :=
          mul_le_mul' (V_const p c) (pow_le_one₀ zero_le hz)
      _ = 1 := one_mul 1

lemma order_eq_of_V_eq (p : DPlace Ck L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ordVal p.φ a = ordVal p.φ b) : (p.φ a).order = (p.φ b).order := by
  rw [ordVal_apply _ ha, ordVal_apply _ hb, WithZero.exp_inj] at h
  omega

/-- **At a place over a finite place of `FF C`, `x − τ` is a unit** (τ transcendental over `ℚ`). -/
theorem ord_fin (R : AlgReal inp Ck L) (τ : Ck) (hτ : ∀ g : ℚ[X], g ≠ 0 → aeval τ g ≠ 0)
    (p : DPlace Ck L) (v : HeightOneSpectrum (OC inp.C)) (e : ℕ) (hO : DOver R p (.inl v) e) :
    (p.φ (R.x - algebraMap Ck L τ)).order = 0 := by
  have hRx0 : R.x ≠ 0 := fun h => by
    have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
  have hxF0 : xF inp.C ≠ 0 := fun h => hRx0 (by rw [← embR_x R, h, map_zero])
  have hu0 : R.x - algebraMap Ck L τ ≠ 0 := fun h => by
    have h1 := R.x_deriv
    rw [sub_eq_zero.1 h, R.const τ] at h1; exact zero_ne_one h1
  -- `V(x) ≤ 1`: `x` is integral at `v`
  have hxle : Place.val inp.C (.inl v) (xF inp.C) ≤ 1 := by
    show v.valuation (FF inp.C) (xF inp.C) ≤ 1
    rw [xF_eq_algebraMap, IsScalarTower.algebraMap_apply ℚ[X] (OC inp.C) (FF inp.C)]
    exact HeightOneSpectrum.valuation_le_one v _
  have hVx : ordVal p.φ R.x ≤ 1 := by
    rw [ordVal_apply _ hRx0, ← embR_x R, dover_ord hO hxF0]
    have hl := (WithZero.log_le_iff_le_exp (Risch.G5.Place.val_ne_zero' inp.C _ hxF0)).2
      (hxle.trans_eq WithZero.exp_zero.symm)
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    nlinarith [hO.1]
  have hVu : ordVal p.φ (R.x - algebraMap Ck L τ) = 1 := by
    refine le_antisymm (((ordVal p.φ).map_sub _ _).trans (max_le hVx (V_const p τ))) ?_
    by_contra hlt
    push Not at hlt
    -- a nonzero `g ∈ ℚ[x]` in `v`
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hun := Ideal.under_ne_bot_of_integral_mem hz0 hz (Algebra.IsIntegral.isIntegral (R := ℚ[X]) z)
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hun
    have hgv : algebraMap ℚ[X] (OC inp.C) g ∈ v.asIdeal := hg
    have hgF0 : algebraMap ℚ[X] (FF inp.C) g ≠ 0 := fun h0 =>
      algReal_aeval_x_ne_zero R hg0 (by rw [← embR_poly R g, h0, map_zero])
    have hvg : Place.val inp.C (.inl v) (algebraMap ℚ[X] (FF inp.C) g) < 1 := by
      show v.valuation (FF inp.C) _ < 1
      rw [IsScalarTower.algebraMap_apply ℚ[X] (OC inp.C) (FF inp.C)]
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem v _).2 hgv
    have hlog : WithZero.log (Place.val inp.C (.inl v) (algebraMap ℚ[X] (FF inp.C) g)) < 0 := by
      have h' := Risch.G5.Place.val_ne_zero' inp.C (.inl v) hgF0
      rw [← WithZero.exp_log h', ← WithZero.exp_zero, WithZero.exp_lt_exp] at hvg
      exact hvg
    have hg1 : ordVal p.φ (aeval R.x g) < 1 := by
      rw [← embR_poly R g, ordVal_apply _ ((_root_.map_ne_zero _).2 hgF0), dover_ord hO hgF0,
        ← WithZero.exp_zero, WithZero.exp_lt_exp]
      nlinarith [hO.1]
    -- but `g(x) = g(τ) + (x − τ)·h(x)` has `V = 1`
    set gC : Ck[X] := g.map (algebraMap ℚ Ck)
    have hdec : gC = Polynomial.C (gC.eval τ) + (X - Polynomial.C τ) * (gC /ₘ (X - Polynomial.C τ)) := by
      conv_lhs => rw [← modByMonic_add_div gC (X - Polynomial.C τ)]
      rw [modByMonic_X_sub_C_eq_C_eval]
    have hev : gC.eval τ ≠ 0 := by
      rw [eval_map, ← aeval_def]; exact hτ g hg0
    have hsum : aeval R.x g = algebraMap Ck L (gC.eval τ) +
        (R.x - algebraMap Ck L τ) * aeval R.x (gC /ₘ (X - Polynomial.C τ)) := by
      rw [← aeval_map_algebraMap Ck R.x g]
      conv_lhs => rw [show g.map (algebraMap ℚ Ck) = gC from rfl, hdec]
      simp only [map_add, map_mul, aeval_C, map_sub, aeval_X]
    have hsmall : ordVal p.φ ((R.x - algebraMap Ck L τ) * aeval R.x (gC /ₘ (X - Polynomial.C τ))) <
        ordVal p.φ (algebraMap Ck L (gC.eval τ)) := by
      rw [V_const_eq p hev, Valuation.map_mul]
      calc _ ≤ ordVal p.φ (R.x - algebraMap Ck L τ) * 1 :=
            mul_le_mul' le_rfl (V_poly p _ hVx _)
        _ < 1 := by rw [mul_one]; exact hlt
    have h1 : ordVal p.φ (aeval R.x g) = 1 := by
      rw [hsum, Valuation.map_add_eq_of_lt_left _ hsmall, V_const_eq p hev]
    rw [h1] at hg1
    exact lt_irrefl _ hg1
  rw [ordVal_apply _ hu0, ← WithZero.exp_zero, WithZero.exp_inj] at hVu
  omega

/-- **At a place over an infinite place, `ord(x − τ) = ord(x)`.** -/
theorem ord_inf (R : AlgReal inp Ck L) (τ : Ck) (p : DPlace Ck L) (w : InfPlace inp.C) (e : ℕ)
    (hO : DOver R p (.inr w) e) :
    (p.φ (R.x - algebraMap Ck L τ)).order = (e : ℤ) * Dinf inp.C (.inr w) := by
  have hRx0 : R.x ≠ 0 := fun h => by
    have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
  have hxF0 : xF inp.C ≠ 0 := fun h => hRx0 (by rw [← embR_x R, h, map_zero])
  have hu0 : R.x - algebraMap Ck L τ ≠ 0 := fun h => by
    have h1 := R.x_deriv
    rw [sub_eq_zero.1 h, R.const τ] at h1; exact zero_ne_one h1
  have hxv : 1 < Place.val inp.C (.inr w) (xF inp.C) := Risch.G5.one_lt_vInf_xF inp.C w
  have hlog : 0 < WithZero.log (Place.val inp.C (.inr w) (xF inp.C)) := by
    have h' := Risch.G5.Place.val_ne_zero' inp.C (.inr w) hxF0
    rw [← WithZero.exp_log h', ← WithZero.exp_zero, WithZero.exp_lt_exp] at hxv
    exact hxv
  have hordx : (p.φ R.x).order = (e : ℤ) * Dinf inp.C (.inr w) := by
    rw [← embR_x R, dover_ord hO hxF0, Dinf_inr]
  have hVx : 1 < ordVal p.φ R.x := by
    rw [ordVal_apply _ hRx0, hordx, Dinf_inr, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    nlinarith [hO.1]
  have hV : ordVal p.φ (R.x - algebraMap Ck L τ) = ordVal p.φ R.x :=
    Valuation.map_sub_eq_of_lt_left _ ((V_const p τ).trans_lt hVx)
  rw [order_eq_of_V_eq p hu0 hRx0 hV, hordx]

/-- **`hord` holds** for `u = x − τ` and `D = Dinf`. -/
theorem hord_cex (R : AlgReal inp Ck L) (τ : Ck) (hτ : ∀ g : ℚ[X], g ≠ 0 → aeval τ g ≠ 0) :
    ∀ (p : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R p P e →
      (p.φ (R.x - algebraMap Ck L τ)).order = (e : ℤ) * Dinf inp.C P := by
  rintro p (v | w) e hO
  · rw [ord_fin R τ hτ p v e hO, Dinf_inl, mul_zero]
  · exact ord_inf R τ p w e hO

end Core

/-! ## The concrete counterexample: `y² = x³ + 1` over `Ck = (ℚ(s))‾`, `τ = s` -/

section Concrete

open Risch.G5

def Tq : PQ := ofList [1, 0, 0, 1]
/-- `y² = x³ + 1` (the curve of `Test/Adr54Cex.lean`'s `CE`). -/
def CE : AlgInput := ⟨⟨2, [-Tq, 0]⟩, [0, 0, 1], ofList [1, 2, 1]⟩

lemma hS : superM1 CE.C = true := by decide +kernel
lemma hT : superF CE.C = some Tq := by decide +kernel
lemma hgcd : Nat.gcd CE.C.n (CPolynomial.natDegree Tq) = 1 := by decide +kernel
/-- `1·(x³ + 1) − (x/3)·3x² = 1`. -/
def gw : GoodW := ⟨1, ofList [0, -1/3]⟩
lemma hgw : gw.s * Tq + gw.t * CPolynomial.derivative Tq = 1 := by decide +kernel

instance : Fact (Irreducible CE.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma log_pos_inf (w : InfPlace CE.C) : 0 < WithZero.log (Place.val CE.C (.inr w) (xF CE.C)) := by
  have hxF0 : xF CE.C ≠ 0 := by
    rw [xF_eq_algebraMap, IsScalarTower.algebraMap_apply ℚ[X] (OC CE.C) (FF CE.C)]
    exact (_root_.map_ne_zero_iff _ (IsFractionRing.injective (OC CE.C) (FF CE.C))).2
      ((_root_.map_ne_zero_iff _ (algebraMap_OC_injective CE.C)).2 X_ne_zero)
  have hxv : 1 < Place.val CE.C (.inr w) (xF CE.C) := one_lt_vInf_xF CE.C w
  have h' := Risch.G5.Place.val_ne_zero' CE.C (.inr w) hxF0
  rw [← WithZero.exp_log h', ← WithZero.exp_zero, WithZero.exp_lt_exp] at hxv
  exact hxv

/-- **`Dinf` is not principal over `ℚ`** (it is `≤ 0`, nonzero, and principal divisors have
degree `0`). -/
theorem not_principal : ¬ ∃ a : FF CE.C, PrincipalRel CE.C (Dinf CE.C) 0 a := by
  rintro ⟨a, ha⟩
  have h1 := degK_liftDiv_eq_of_principal (p := 5) CE.C hT gw hgw hgcd (Dinf CE.C) 0 a ha
  have hl0 : liftDiv (p := 5) CE.C Tq (0 : Divisor CE.C) = 0 := by
    have := liftDiv_sub (p := 5) CE.C (f := Tq) 0 0
    rwa [sub_self, sub_self] at this
  have hlog := log_pos_inf
  have hE : 0 ≤ -Dinf CE.C := by
    rintro (v | w)
    · simp [Dinf_inl]
    · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_neg, Pi.neg_apply, Dinf_inr, neg_neg]
      exact (hlog w).le
  have hdeg : degK (redDiv (p := 5) CE.C Tq (-Dinf CE.C)) = 0 := by
    rw [← degK_liftDiv_eq_redDiv (p := 5) CE.C hT gw hgw, show -Dinf CE.C = 0 - Dinf CE.C by simp,
      liftDiv_sub, degK_sub', h1]
    simp
  have h0 := eq_zero_of_degK_redDiv (p := 5) CE.C hT gw hgw _ hE hdeg
  obtain ⟨w⟩ := exists_infPlace' CE.C
  have := congrArg (· (Sum.inr w : Place CE.C)) h0
  simp only [Finsupp.coe_neg, Pi.neg_apply, Dinf_inr, neg_neg, Finsupp.coe_zero, Pi.zero_apply] at this
  exact (hlog w).ne' this

abbrev Ck : Type := AlgebraicClosure (RatFunc ℚ)
/-- A transcendental constant: `τ = s ∈ ℚ(s) ⊂ Ck`. -/
noncomputable def τ : Ck := algebraMap (RatFunc ℚ) Ck RatFunc.X

lemma hτ : ∀ g : ℚ[X], g ≠ 0 → aeval τ g ≠ 0 := by
  intro g hg h
  have hX : aeval (RatFunc.X : RatFunc ℚ) g ≠ 0 := fun h0 => RatFunc.transcendental_X ⟨g, hg, by convert h0 <;> exact Subsingleton.elim _ _⟩
  have hq : algebraMap ℚ Ck = (algebraMap (RatFunc ℚ) Ck).comp (algebraMap ℚ (RatFunc ℚ)) :=
    RingHom.ext_rat _ _
  apply hX
  apply (algebraMap (RatFunc ℚ) Ck).injective
  rw [map_zero, ← h, aeval_def, aeval_def, hq, τ, Polynomial.hom_eval₂]


/-- **The gap, as a control:** in every realization over `Ck`, some place of `L` (through
`(τ, β)`) has `u = x − τ` as a non-unit and lies over **no** place of `FF C`, so `hord` says
nothing there. This refutes the draft guard's comment "every place of `L` with a non-unit lies over a
place of `FF C`" (that holds for elements of `FF C`, `dplace_over`'s `hp`, not for `u ∈ L`). -/
theorem unseen_place (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : AlgReal CE Ck L) :
    ∃ p : DPlace Ck L, 0 < (p.φ (R.x - algebraMap Ck L τ)).order ∧
      ∀ (P : Place CE.C) (e : ℕ), ¬ DOver R p P e := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((tCk (Ck := Ck) Tq).eval τ)
    (show 0 < CE.C.n by decide)
  obtain ⟨p, D, hφ, -, -⟩ := exists_dplace hS R hT τ β hβ
  have hx : p.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
  have hu : p.φ (R.x - algebraMap Ck L τ) = D.s - HahnSeries.C τ := by rw [map_sub, hx, p.φ_C]
  have hne : D.s - HahnSeries.C τ ≠ 0 := by
    intro h0; have := D.hse; rw [h0, HahnSeries.orderTop_zero] at this; exact WithTop.top_ne_coe this
  have hpos : 0 < (p.φ (R.x - algebraMap Ck L τ)).order := by
    have h1 := D.hse
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
    have h2 := WithTop.coe_inj.1 h1
    rw [hu, h2]; exact D.he
  refine ⟨p, hpos, ?_⟩
  rintro (v | w) e hO
  · have := ord_fin R τ hτ p v e hO; omega
  · have h1 := ord_inf R τ p w e hO
    rw [Dinf_inr] at h1
    have := log_pos_inf w
    nlinarith [hO.1]

/-- **M1-S25 (amendment F's text, verbatim, with the library's `DOver`/`embR`)** as a `Prop`. -/
def PDStmt : Prop :=
  ∀ {inp : AlgInput} (_hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (D : Divisor inp.C) (u : L) (_hu : u ≠ 0)
    (_hord : ∀ (p : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R p P e →
      (p.φ u).order = (e : ℤ) * D P),
    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a

/-- **M1-S25 as drafted is false.** -/
theorem principal_descent_false : ¬ PDStmt := by
  intro h
  obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal_any (inp := CE) Ck
    (irreducible_of_checkEis CE.C _ (checkEis_eisOf CE.C hS) Ck)
  have hu0 : R.x - algebraMap Ck L τ ≠ 0 := fun h0 => by
    have h1 := R.x_deriv
    rw [sub_eq_zero.1 h0, R.const τ] at h1; exact zero_ne_one h1
  exact not_principal (h hS Ck L R (Dinf CE.C) _ hu0 (hord_cex R τ hτ))

end Concrete

end Risch.AlgC.M1.ReviewS25



/-! ## Amendment F v2's own guards -/

namespace Risch.AlgC.M1.GuardsF

open Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M1.ReviewS25 Risch.G5
open IsDedekindDomain Polynomial CompPoly

/-- **v2's `hunseen` excludes the counterexample:** over `Ck = (ℚ(s))‾`, `u = x − τ` has nonzero order
at a place of `L` that sees no nonzero element of `FF C` (`unseen_place`, with M1-S18
`dplace_over`'s contrapositive). -/
theorem hunseen_excludes_cex (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : AlgReal CE Ck L) :
    ¬ ∀ q : DPlace Ck L, (∀ a : FF CE.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ (R.x - algebraMap Ck L τ)).order = 0 := by
  intro h
  obtain ⟨q, hpos, hno⟩ := unseen_place L R
  have hsees : ∀ a : FF CE.C, a ≠ 0 → (q.φ (embR R a)).order = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨P, e, hO⟩ := dplace_over hS Ck L R q ⟨a, ha, hne⟩
    exact hno P e hO
  have := h q hsees
  omega

lemma xF_ne : xF CE.C ≠ 0 := by
  rw [xF_eq_algebraMap, IsScalarTower.algebraMap_apply ℚ[X] (OC CE.C) (FF CE.C)]
  exact (_root_.map_ne_zero_iff _ (IsFractionRing.injective (OC CE.C) (FF CE.C))).2
    ((_root_.map_ne_zero_iff _ (algebraMap_OC_injective CE.C)).2 X_ne_zero)

/-- `div x` on `y² = x³ + 1`: `ord_P(x) = −log val_P(x)` at every place. -/
noncomputable def divX : Divisor CE.C :=
  Finsupp.ofSupportFinite (fun P => -WithZero.log (Place.val CE.C P (xF CE.C))) (by
    have hv0 : ∀ q : Place CE.C, Place.val CE.C q (xF CE.C) ≠ 0 := fun q =>
      Risch.G5.Place.val_ne_zero' CE.C q xF_ne
    have hX0 : algebraMap (Polynomial ℚ) (OC CE.C.atInf) Polynomial.X ≠ 0 := fun h0 =>
      Polynomial.X_ne_zero ((algebraMap_OC_injective CE.C.atInf) (h0.trans (map_zero _).symm))
    haveI : Finite (InfPlace CE.C) := (finite_setOf_mem hX0).to_subtype
    refine (((HeightOneSpectrum.Support.finite (OC CE.C) (xF CE.C)).union
      (HeightOneSpectrum.Support.finite (OC CE.C) (xF CE.C)⁻¹)).image Sum.inl |>.union
        (Set.finite_range (Sum.inr : InfPlace CE.C → Place CE.C))).subset ?_
    rintro (v | w) hq
    · left
      refine ⟨v, ?_, rfl⟩
      have h1 : v.valuation (FF CE.C) (xF CE.C) ≠ 1 := by
        intro h1; apply hq; show -WithZero.log _ = 0
        rw [show Place.val CE.C (.inl v) (xF CE.C) = v.valuation (FF CE.C) (xF CE.C) from rfl, h1,
          WithZero.log_one, neg_zero]
      have h0 : v.valuation (FF CE.C) (xF CE.C) ≠ 0 := hv0 (.inl v)
      rcases lt_or_gt_of_ne h1 with h | h
      · right
        show 1 < v.valuation (FF CE.C) (xF CE.C)⁻¹
        rw [map_inv₀]
        exact (one_lt_inv₀ (zero_lt_iff.2 h0)).2 h
      · left; exact h
    · right; exact ⟨w, rfl⟩)

lemma divX_apply (P : Place CE.C) : divX P = -WithZero.log (Place.val CE.C P (xF CE.C)) := by
  simp [divX, Finsupp.ofSupportFinite_coe]

lemma prin_divX : PrincipalRel CE.C divX 0 (xF CE.C) := by
  refine ⟨xF_ne, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub, divX_apply, neg_neg,
    WithZero.exp_log (Risch.G5.Place.val_ne_zero' CE.C P xF_ne)]

/-- **An honest instance of M1-S25 v2:** `u = x` and `D = div x` meet `hu`, `hord`, `hunseen` and
`hdeg` (at `p = 5`) in every realization over any `Ck`, and the conclusion holds (`a = x`). -/
theorem honest_instance (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal CE Ck L) :
    R.x ≠ 0 ∧
    (∀ (q : DPlace Ck L) (P : Place CE.C) (e : ℕ), DOver R q P e →
      (q.φ R.x).order = (e : ℤ) * divX P) ∧
    (∀ q : DPlace Ck L, (∀ a : FF CE.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ R.x).order = 0) ∧
    degK (liftDiv (p := 5) CE.C Tq divX) = 0 ∧
    ∃ a : FF CE.C, PrincipalRel CE.C divX 0 a := by
  refine ⟨fun h => by have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this,
    fun q P e hO => ?_, fun q hq => ?_, ?_, ⟨_, prin_divX⟩⟩
  · rw [← embR_x R, dover_ord hO xF_ne, divX_apply]
  · rw [← embR_x R]; exact hq _ xF_ne
  · have h1 := degK_liftDiv_eq_of_principal (p := 5) CE.C hT gw hgw hgcd divX 0 _ prin_divX
    have hl0 : liftDiv (p := 5) CE.C Tq (0 : Divisor CE.C) = 0 := by
      have := liftDiv_sub (p := 5) CE.C (f := Tq) 0 0
      rwa [sub_self, sub_self] at this
    rw [h1, hl0]; rfl

end Risch.AlgC.M1.GuardsF


/-! ## Confirmation review: `hdeg` alone already excludes `Cex`'s witness -/
namespace Risch.AlgC.M1.ConfF
open Risch Risch.GC Risch.AlgC.M1 Risch.AlgC.M1.ReviewS25 Risch.G5

/-- `Dinf` fails v2's `hdeg` (at `p = 5`), so `hunseen_excludes_cex` does not show that `hunseen` is
needed once `hdeg` is present. -/
theorem hdeg_fails_Dinf : degK (liftDiv (p := 5) CE.C Tq (Dinf CE.C)) ≠ 0 := by
  intro h
  have hE : 0 ≤ -Dinf CE.C := by
    rintro (v | w)
    · simp [Dinf_inl]
    · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_neg, Pi.neg_apply, Dinf_inr, neg_neg]
      exact (log_pos_inf w).le
  have hl0 : liftDiv (p := 5) CE.C Tq (0 : Divisor CE.C) = 0 := by
    have := liftDiv_sub (p := 5) CE.C (f := Tq) 0 0
    rwa [sub_self, sub_self] at this
  have hdeg : degK (redDiv (p := 5) CE.C Tq (-Dinf CE.C)) = 0 := by
    rw [← degK_liftDiv_eq_redDiv (p := 5) CE.C hT gw hgw, show -Dinf CE.C = 0 - Dinf CE.C by simp,
      liftDiv_sub, degK_sub', h, hl0]
    rfl
  have h0 := eq_zero_of_degK_redDiv (p := 5) CE.C hT gw hgw _ hE hdeg
  obtain ⟨w⟩ := exists_infPlace' CE.C
  have := congrArg (· (Sum.inr w : Place CE.C)) h0
  simp only [Finsupp.coe_neg, Pi.neg_apply, Dinf_inr, neg_neg, Finsupp.coe_zero, Pi.zero_apply] at this
  exact (log_pos_inf w).ne' this

end Risch.AlgC.M1.ConfF


/-! ## Amendment F v3's further guards (confirmation review L-1) -/

namespace Risch.AlgC.M1.GuardsF3

open Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M1.ReviewS25
open Risch.AlgC.M1.GuardsF Risch.G5 IsDedekindDomain Polynomial CompPoly

/-- **`u = τ·x` with `τ` transcendental** (`u ∉ embR (FF C)`): `hord` for `div x`, `hunseen` and `hdeg`
hold, and the conclusion holds with `a = x` (not `u`). -/
theorem cx_instance (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : AlgReal CE Ck L) :
    algebraMap Ck L τ * R.x ≠ 0 ∧
    (∀ (q : DPlace Ck L) (P : Place CE.C) (e : ℕ), DOver R q P e →
      (q.φ (algebraMap Ck L τ * R.x)).order = (e : ℤ) * divX P) ∧
    (∀ q : DPlace Ck L, (∀ a : FF CE.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ (algebraMap Ck L τ * R.x)).order = 0) ∧
    degK (liftDiv (p := 5) CE.C Tq divX) = 0 ∧
    ∃ a : FF CE.C, PrincipalRel CE.C divX 0 a := by
  obtain ⟨hx0, hord, hun, hdeg, hprin⟩ := honest_instance Ck L R
  have hτ0 : τ ≠ 0 := fun h => hτ Polynomial.X Polynomial.X_ne_zero (by simp [h])
  have hord' : ∀ q : DPlace Ck L, (q.φ (algebraMap Ck L τ * R.x)).order = (q.φ R.x).order := by
    intro q
    have hφx : q.φ R.x ≠ 0 := (map_ne_zero_iff _ q.φ.injective).2 hx0
    rw [map_mul, q.φ_C, HahnSeries.order_mul (HahnSeries.C_ne_zero hτ0) hφx, HahnSeries.order_C,
      zero_add]
  refine ⟨mul_ne_zero ((map_ne_zero_iff _ (algebraMap Ck L).injective).2 hτ0) hx0,
    fun q P e hO => by rw [hord']; exact hord q P e hO, fun q hq => by rw [hord']; exact hun q hq,
    hdeg, hprin⟩

end Risch.AlgC.M1.GuardsF3

/-! ### The negative guard: `u = x − ζ` (`ζ` a root of `x² − x + 1`) meets no `D` -/

namespace Risch.AlgC.M1.GuardsF3

open Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M1.ReviewS25
open Risch.AlgC.M1.GuardsF Risch.G5 IsDedekindDomain Polynomial CompPoly Risch.NumField

/-- `x² − x + 1`, a factor of `T = x³ + 1`. -/
def πz : PQ := ofList [1, -1, 1]

lemma πz_irr : Irreducible (CPolynomial.toPoly πz) :=
  irreducible_of_checkIrrZ πz (zcertOf πz) (by decide +kernel)
lemma πz_lc : πz.leadingCoeff = 1 := by decide +kernel
lemma πz_deg : πz.natDegree = 2 := by decide +kernel
lemma Tq_mod : (Tq % πz == 0) = true := by decide +kernel

/-- The fibre over `πz` is one (ramified) place. -/
lemma fib_len (F : FactorDeliverable) : (fibreOf F CE.C πz).places.length = 1 := by
  simp only [fibreOf, fibreOfN, hT, Tq_mod, ite_true, List.length_singleton]

lemma toPoly_Tq_dvd : CPolynomial.toPoly πz ∣ CPolynomial.toPoly Tq := by
  have h : Tq % πz = 0 := by simpa using Tq_mod
  have hm : (CPolynomial.toPoly πz).Monic := by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, πz_lc]
  have h2 := Risch.GC.toPoly_mod_monic (a := Tq) hm
  rw [h, CPolynomial.toPoly_zero] at h2
  exact EuclideanDomain.mod_eq_zero.1 h2.symm

section NegGuard

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- `A + c` with `ord A ≥ 1` and `c ≠ 0` has order `0`. -/
lemma order_add_C {A : LaurentSeries Ck} {e : ℤ} (he : 1 ≤ e) (hA : A.orderTop = (e : WithTop ℤ))
    {c : Ck} (hc : c ≠ 0) : (A + HahnSeries.C c).order = 0 := by
  have hA0 : A.coeff 0 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hA]; exact WithTop.coe_lt_coe.2 (by omega))
  have hcoef : (A + HahnSeries.C c).coeff 0 = c := by
    rw [HahnSeries.coeff_add, hA0, zero_add, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  have hne : A + HahnSeries.C c ≠ 0 := fun h0 => hc (by rw [← hcoef, h0, HahnSeries.coeff_zero])
  have hle : (A + HahnSeries.C c).order ≤ 0 := HahnSeries.order_le_of_coeff_ne_zero (by rw [hcoef]; exact hc)
  have hge : (0 : WithTop ℤ) ≤ (A + HahnSeries.C c).orderTop := by
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · rw [hA]; exact WithTop.coe_le_coe.2 (by omega)
    · exact orderTop_C c
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at hge
  have := WithTop.coe_le_coe.1 hge
  omega

/-- `A + c` with `ord A ≥ 1` and `c ≠ 0` is nonzero (its constant coefficient is `c`). -/
lemma add_C_ne {A : LaurentSeries Ck} {e : ℤ} (he : 1 ≤ e) (hA : A.orderTop = (e : WithTop ℤ))
    {c : Ck} (hc : c ≠ 0) : A + HahnSeries.C c ≠ 0 := by
  have hA0 : A.coeff 0 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hA]; exact WithTop.coe_lt_coe.2 (by omega))
  intro h0
  have := congrArg (fun z : LaurentSeries Ck => z.coeff 0) h0
  simp only [HahnSeries.coeff_add, hA0, zero_add, HahnSeries.C_apply, HahnSeries.coeff_single_same,
    HahnSeries.coeff_zero] at this
  exact hc this

/-- `φ` of `g(x)` for `g ∈ ℚ[x]`. -/
lemma phi_aeval (R : AlgReal CE Ck L) (q : DPlace Ck L) (g : ℚ[X]) :
    q.φ (aeval R.x g) = (g.map (algebraMap ℚ Ck)).eval₂ HahnSeries.C (q.φ R.x) := by
  rw [aeval_def, Polynomial.hom_eval₂, eval₂_map]
  congr 1
  exact RingHom.ext_rat _ _

end NegGuard


section NegGuard2

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "gz" => CPolynomial.toPoly πz

/-- A place of `L` seeing `πz` with positive order lies over the finite place's prime over `(πz)`. -/
lemma over_pi (R : AlgReal CE Ck L) (q : DPlace Ck L) (P : Place CE.C) (e : ℕ)
    (hO : DOver R q P e) (hpos : 0 < (q.φ (embR R (algebraMap ℚ[X] (FF CE.C) gz))).order) :
    ∃ v : HeightOneSpectrum (OC CE.C), P = .inl v ∧ v.asIdeal.LiesOver (Ideal.span {gz}) := by
  have hg0 : gz ≠ 0 := πz_irr.ne_zero
  have hgF0 : algebraMap ℚ[X] (FF CE.C) gz ≠ 0 := fun h0 => by
    have := congrArg (embR R) h0
    rw [embR_poly, map_zero] at this
    exact algReal_aeval_x_ne_zero R hg0 this
  have hord := dover_ord hO hgF0
  have hlog : WithZero.log (Place.val CE.C P (algebraMap ℚ[X] (FF CE.C) gz)) < 0 := by
    rw [hord] at hpos; nlinarith [hO.1]
  rcases P with v | w
  · refine ⟨v, rfl, ⟨?_⟩⟩
    have hval : v.valuation (FF CE.C) (algebraMap ℚ[X] (FF CE.C) gz) < 1 := by
      have h' := Risch.G5.Place.val_ne_zero' CE.C (.inl v) hgF0
      have := (WithZero.log_lt_iff_lt_exp h').1 hlog
      rwa [WithZero.exp_zero] at this
    rw [IsScalarTower.algebraMap_apply ℚ[X] (OC CE.C) (FF CE.C)] at hval
    have hmem : algebraMap ℚ[X] (OC CE.C) gz ∈ v.asIdeal :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem v _).1 hval
    have hmax : (Ideal.span {gz}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible πz_irr
    have hle : Ideal.span {gz} ≤ v.asIdeal.under ℚ[X] := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    have hne : v.asIdeal.under ℚ[X] ≠ ⊤ := (Ideal.IsPrime.under ℚ[X] v.asIdeal).ne_top
    exact hmax.eq_of_le hne hle
  · exfalso
    have h1 := Risch.G5.vInf_poly CE.C w gz hg0
    have h2 : 1 < Place.val CE.C (.inr w) (algebraMap ℚ[X] (FF CE.C) gz) := by
      rw [← Risch.G5.vInf_apply, h1]
      exact one_lt_pow₀ (Risch.G5.one_lt_vInf_xF CE.C w) (by
        rw [← CPolynomial.natDegree_toPoly, πz_deg]; omega)
    have h' := Risch.G5.Place.val_ne_zero' CE.C (.inr w) hgF0
    rw [← WithZero.exp_log h', ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    omega

end NegGuard2


section NegGuard3

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "gz" => CPolynomial.toPoly πz

/-- **The negative guard (confirmation review L-1):** for a root `ζ` of `x² − x + 1` in `Ck`,
`u = x − ζ` satisfies `hord` for **no** divisor `D`: the places of `L` at `(ζ, 0)` and `(ζ′, 0)`
(`ζ′` the other root) lie over the same place of `FF C` (the fibre over `x² − x + 1` is one
ramified place), but `u` has positive order at the first and order `0` at the second. This is
`hord`'s rationality content. (The review suggested `u = x − √2`; the fibre over `x² − 2` goes
through F2's factor system, and its single place would need `2√2 + 1` non-square in `ℚ(√2)`.) -/
theorem xzeta_no_D (R : AlgReal CE Ck L) (ζ : Ck) (hζ : ((gz).map (algebraMap ℚ Ck)).eval ζ = 0)
    (D : Divisor CE.C) :
    ¬ ∀ (q : DPlace Ck L) (P : Place CE.C) (e : ℕ), DOver R q P e →
      (q.φ (R.x - algebraMap Ck L ζ)).order = (e : ℤ) * D P := by
  intro hord
  classical
  set gC := (gz).map (algebraMap ℚ Ck) with hgC
  have hgCm : gC.Monic := by
    rw [hgC]; refine Monic.map _ ?_
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, πz_lc]
  have hgCs : gC.Separable := πz_irr.separable.map
  have hgCdeg : gC.natDegree = 2 := by
    rw [hgC, natDegree_map, ← CPolynomial.natDegree_toPoly, πz_deg]
  have hcard : gC.roots.card = 2 := by rw [IsAlgClosed.card_roots_eq_natDegree, hgCdeg]
  have hnd : gC.roots.Nodup := nodup_roots hgCs
  have hζr : ζ ∈ gC.roots := (mem_roots hgCm.ne_zero).2 hζ
  -- the other root
  obtain ⟨ζ', hζ'r, hne⟩ : ∃ ζ' ∈ gC.roots, ζ' ≠ ζ := by
    by_contra h
    push Not at h
    have : gC.roots = Multiset.replicate gC.roots.card ζ := Multiset.eq_replicate.2 ⟨rfl, h⟩
    rw [hcard] at this
    have h2 := hnd; rw [this] at h2
    have h3 := (Multiset.nodup_iff_count_le_one.1 h2) ζ
    rw [Multiset.count_replicate_self] at h3
    omega
  have hroots : gC.roots = ζ ::ₘ {ζ'} := by
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hζr
    have htc : t.card = 1 := by rw [ht, Multiset.card_cons] at hcard; omega
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 htc
    have : ζ' ∈ ζ ::ₘ {b} := ht ▸ hζ'r
    rcases Multiset.mem_cons.1 this with h | h
    · exact absurd h hne
    · rw [ht, Multiset.mem_singleton.1 h]
  have hfac : gC = (X - Polynomial.C ζ) * (X - Polynomial.C ζ') := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hgCm (by rw [hcard, hgCdeg]), hroots]
    simp
  -- `T` vanishes at both roots
  have hT0 : ∀ r ∈ gC.roots, (tCk (Ck := Ck) Tq).eval r = 0 := by
    intro r hr
    obtain ⟨c, hc⟩ := toPoly_Tq_dvd
    rw [tCk, hc, Polynomial.map_mul, eval_mul, (mem_roots hgCm.ne_zero).1 hr, zero_mul]
  -- the two places
  obtain ⟨q₁, D₁, hφ₁, -, -⟩ := exists_dplace hS R hT ζ 0 (by rw [hT0 ζ hζr]; exact zero_pow (by decide))
  obtain ⟨q₂, D₂, hφ₂, -, -⟩ := exists_dplace hS R hT ζ' 0 (by rw [hT0 ζ' hζ'r]; exact zero_pow (by decide))
  have hx₁ : q₁.φ R.x = D₁.s := by rw [← R.ψ_X, hφ₁, Hyp.expand_X]
  have hx₂ : q₂.φ R.x = D₂.s := by rw [← R.ψ_X, hφ₂, Hyp.expand_X]
  have hne₁ : D₁.s - HahnSeries.C ζ ≠ 0 := by
    intro h0; have := D₁.hse; rw [h0, HahnSeries.orderTop_zero] at this; exact WithTop.top_ne_coe this
  have hne₂ : D₂.s - HahnSeries.C ζ' ≠ 0 := by
    intro h0; have := D₂.hse; rw [h0, HahnSeries.orderTop_zero] at this; exact WithTop.top_ne_coe this
  have hord₁ : (D₁.s - HahnSeries.C ζ).order = D₁.e := by
    have h1 := D₁.hse; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne₁] at h1
    exact WithTop.coe_inj.1 h1
  have hord₂ : (D₂.s - HahnSeries.C ζ').order = D₂.e := by
    have h1 := D₂.hse; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne₂] at h1
    exact WithTop.coe_inj.1 h1
  -- `u` at the two places
  have hu₁ : q₁.φ (R.x - algebraMap Ck L ζ) = D₁.s - HahnSeries.C ζ := by rw [map_sub, hx₁, q₁.φ_C]
  have hu₂ : (q₂.φ (R.x - algebraMap Ck L ζ)).order = 0 := by
    rw [map_sub, hx₂, q₂.φ_C,
      show D₂.s - HahnSeries.C ζ = (D₂.s - HahnSeries.C ζ') + HahnSeries.C (ζ' - ζ) by
        rw [map_sub]; ring]
    exact order_add_C D₂.he D₂.hse (sub_ne_zero.2 hne)
  -- both see `πz` with positive order
  have hsee : ∀ (q : DPlace Ck L) (s : LaurentSeries Ck), q.φ R.x = s →
      (s - HahnSeries.C ζ) ≠ 0 → (s - HahnSeries.C ζ') ≠ 0 →
      (q.φ (embR R (algebraMap ℚ[X] (FF CE.C) gz))).order =
        (s - HahnSeries.C ζ).order + (s - HahnSeries.C ζ').order := by
    intro q s hs h1 h2
    rw [embR_poly, phi_aeval, hs, ← hgC, hfac]
    simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
    exact HahnSeries.order_mul h1 h2
  have hc₁ : D₁.s - HahnSeries.C ζ' ≠ 0 := by
    rw [show D₁.s - HahnSeries.C ζ' = (D₁.s - HahnSeries.C ζ) + HahnSeries.C (ζ - ζ') by
      rw [map_sub]; ring]
    exact add_C_ne D₁.he D₁.hse (sub_ne_zero.2 (Ne.symm hne))
  have hc₂ : D₂.s - HahnSeries.C ζ ≠ 0 := by
    rw [show D₂.s - HahnSeries.C ζ = (D₂.s - HahnSeries.C ζ') + HahnSeries.C (ζ' - ζ) by
      rw [map_sub]; ring]
    exact add_C_ne D₂.he D₂.hse (sub_ne_zero.2 hne)
  have hz₁ : (D₁.s - HahnSeries.C ζ').order = 0 := by
    rw [show D₁.s - HahnSeries.C ζ' = (D₁.s - HahnSeries.C ζ) + HahnSeries.C (ζ - ζ') by
      rw [map_sub]; ring]
    exact order_add_C D₁.he D₁.hse (sub_ne_zero.2 (Ne.symm hne))
  have hz₂ : (D₂.s - HahnSeries.C ζ).order = 0 := by
    rw [show D₂.s - HahnSeries.C ζ = (D₂.s - HahnSeries.C ζ') + HahnSeries.C (ζ' - ζ) by
      rw [map_sub]; ring]
    exact order_add_C D₂.he D₂.hse (sub_ne_zero.2 hne)
  have hpos₁ : 0 < (q₁.φ (embR R (algebraMap ℚ[X] (FF CE.C) gz))).order := by
    rw [hsee q₁ _ hx₁ hne₁ hc₁, hord₁, hz₁]; have := D₁.he; omega
  have hpos₂ : 0 < (q₂.φ (embR R (algebraMap ℚ[X] (FF CE.C) gz))).order := by
    rw [hsee q₂ _ hx₂ hc₂ hne₂, hord₂, hz₂]; have := D₂.he; omega
  -- they lie over places of `FF C`
  have hsees : ∀ q : DPlace Ck L, 0 < (q.φ (embR R (algebraMap ℚ[X] (FF CE.C) gz))).order →
      ∃ a : FF CE.C, a ≠ 0 ∧ (q.φ (embR R a)).order ≠ 0 := fun q hq =>
    ⟨_, fun h0 => by rw [h0, map_zero, map_zero, HahnSeries.order_zero] at hq; exact lt_irrefl _ hq,
      hq.ne'⟩
  obtain ⟨P₁, e₁, hO₁⟩ := dplace_over hS Ck L R q₁ (hsees q₁ hpos₁)
  obtain ⟨P₂, e₂, hO₂⟩ := dplace_over hS Ck L R q₂ (hsees q₂ hpos₂)
  obtain ⟨v₁, rfl, hl₁⟩ := over_pi R q₁ P₁ e₁ hO₁ hpos₁
  obtain ⟨v₂, rfl, hl₂⟩ := over_pi R q₂ P₂ e₂ hO₂ hpos₂
  -- the fibre over `πz` is one place, so `v₁ = v₂`
  obtain ⟨Pf, -, -, -, hcov⟩ := fibre_complete_of_basis (C := CE.C) (powB CE.C.n) (mcPow CE.C)
    (checkC01_basis (checkC01_mcPow CE.C hS)) (fibreOf Risch.AlgC.F2.factorSystemNF CE.C πz)
    (checkFibre_fibreOf Risch.AlgC.F2.factorSystemNF CE.C hS πz πz_lc πz_irr)
  rw [fibreOf_π] at hcov
  obtain ⟨i₁, hi₁⟩ := hcov v₁.asIdeal v₁.isPrime hl₁
  obtain ⟨i₂, hi₂⟩ := hcov v₂.asIdeal v₂.isPrime hl₂
  have hlen : (fibreOf Risch.AlgC.F2.factorSystemNF CE.C πz).places.length = 1 := fib_len Risch.AlgC.F2.factorSystemNF
  have hi : i₁ = i₂ := by
    have h1 : (i₁ : ℕ) < 1 := lt_of_lt_of_eq i₁.2 hlen
    have h2 : (i₂ : ℕ) < 1 := lt_of_lt_of_eq i₂.2 hlen
    exact Fin.ext (by omega)
  have hv : v₁ = v₂ := HeightOneSpectrum.ext (by rw [hi₁, hi₂, hi])
  subst hv
  -- the contradiction
  have h1 := hord q₁ (.inl v₁) e₁ hO₁
  have h2 := hord q₂ (.inl v₁) e₂ hO₂
  rw [hu₁, hord₁] at h1
  rw [hu₂] at h2
  have he₁ := hO₁.1
  have he₂ := hO₂.1
  have hD1 := D₁.he
  rcases lt_trichotomy (D (.inl v₁)) 0 with hd | hd | hd
  · nlinarith
  · rw [hd, mul_zero] at h1; omega
  · have : (e₂ : ℤ) * D (.inl v₁) > 0 := by positivity
    omega

end NegGuard3

end Risch.AlgC.M1.GuardsF3


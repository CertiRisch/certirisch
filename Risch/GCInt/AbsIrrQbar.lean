import Risch.GCInt.AbsIrr
import Risch.GCInt.Eis

/-!
# ADR 0032 stage GI2: GI-S1 over `ℚ̄` (amendment A1)

A checked curve's `f` stays irreducible over `ℚ̄(x)`. Suppose `f = g·h` over `ℚ̄(x)`, `g` irreducible
monic with `0 < deg g < n`. In `E = ℚ̄(x)[Y]/(g)` with `y′ = root g`, take a number field `ℚ(θ)`
containing every constant of `g`, and count the degree of `K⟮y′, θ′⟯` over `K = ℚ(x)` twice:
* through `K⟮y′⟯ ≅ FF C`: `n · deg m` (`irreducible_map_FF` keeps `m = minpoly θ` irreducible);
* through `K⟮θ′⟯`: at most `deg m · deg g`, since `y′` is a root of `g`, whose coefficients lie in
  `K⟮θ′⟯`.
So `n ≤ deg g`, a contradiction.
-/

set_option linter.unusedSectionVars false

open Polynomial IntermediateField CompPoly

namespace Risch.GCInt

open Risch.GC

/-! ## The function-field tower: an irreducible `m` over `ℚ` stays irreducible over `K⟮y⟯` -/

section Tower

variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] [Algebra ℚ E]

/-- If `K⟮y⟯ ≃ₐ FF` and `m` stays irreducible over `FF`, then `θ` (a root of `m`) has degree
`deg m` over `K⟮y⟯`, so `K⟮y, θ⟯` has degree `[K⟮y⟯ : K] · deg m` over `K`. -/
lemma finrank_adjoin_pair_eq {y θ : E} (hy : IsIntegral K y) {m : ℚ[X]} (hmon : m.Monic)
    (hirr : Irreducible (m.map (algebraMap ℚ K⟮y⟯))) (hθ : aeval θ m = 0) :
    Module.finrank K (K⟮y⟯⟮θ⟯.restrictScalars K) = Module.finrank K K⟮y⟯ * m.natDegree := by
  have hrat : ∀ a : ℚ, algebraMap K⟮y⟯ E (algebraMap ℚ K⟮y⟯ a) = algebraMap ℚ E a := fun a => by
    simp only [eq_ratCast, map_ratCast]
  have hroot : aeval θ (m.map (algebraMap ℚ K⟮y⟯)) = 0 := by
    rw [aeval_def, eval₂_map, ← hθ, aeval_def]
    congr 1
    exact RingHom.ext hrat
  have hint : IsIntegral K⟮y⟯ θ := ⟨_, hmon.map _, hroot⟩
  have hmin : minpoly K⟮y⟯ θ = m.map (algebraMap ℚ K⟮y⟯) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (hmon.map _)).symm
  have h1 : Module.finrank K⟮y⟯ K⟮y⟯⟮θ⟯ = m.natDegree := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_map]
  change Module.finrank K K⟮y⟯⟮θ⟯ = _
  rw [← Module.finrank_mul_finrank K K⟮y⟯ K⟮y⟯⟮θ⟯, h1]

/-- Through `K⟮θ⟯`: `θ` a root of `m ∈ ℚ[Z]`, and `y` a root of a monic `G` with coefficients in
`K⟮θ⟯` give `[K⟮θ, y⟯ : K] ≤ deg m · deg G`. -/
lemma finrank_adjoin_pair_le {θ y : E} {m : ℚ[X]} (hmon : m.Monic) (hθ : aeval θ m = 0) {G : E[X]}
    (hG : G.Monic) (hcoef : ∀ i, G.coeff i ∈ K⟮θ⟯) (hy : G.eval y = 0) :
    Module.finrank K (K⟮θ⟯⟮y⟯.restrictScalars K) ≤ m.natDegree * G.natDegree := by
  have hrat : ∀ a : ℚ, algebraMap K E (algebraMap ℚ K a) = algebraMap ℚ E a := fun a => by
    simp only [eq_ratCast, map_ratCast]
  have hroot : aeval θ (m.map (algebraMap ℚ K)) = 0 := by
    rw [aeval_def, eval₂_map, ← hθ, aeval_def]
    congr 1
    exact RingHom.ext hrat
  have hθi : IsIntegral K θ := ⟨_, hmon.map _, hroot⟩
  have h1 : Module.finrank K K⟮θ⟯ ≤ m.natDegree := by
    rw [IntermediateField.adjoin.finrank hθi]
    have := natDegree_le_natDegree (minpoly.min K θ (hmon.map (algebraMap ℚ K)) hroot)
    rwa [natDegree_map] at this
  have hl : G ∈ Polynomial.lifts (algebraMap K⟮θ⟯ E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨G.coeff i, hcoef i⟩, rfl⟩
  obtain ⟨G₀, hG₀, hdeg, hG₀m⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hG
  have hy0 : aeval y G₀ = 0 := by rw [aeval_def, ← eval_map, hG₀, hy]
  have hyi : IsIntegral K⟮θ⟯ y := ⟨G₀, hG₀m, hy0⟩
  have h2 : Module.finrank K⟮θ⟯ K⟮θ⟯⟮y⟯ ≤ G.natDegree := by
    rw [IntermediateField.adjoin.finrank hyi]
    have hn : G₀.natDegree = G.natDegree := by
      rw [← hG₀]; exact (natDegree_map_eq_of_injective (algebraMap K⟮θ⟯ E).injective _).symm
    rw [← hn]
    exact natDegree_le_natDegree (minpoly.min K⟮θ⟯ y hG₀m hy0)
  change Module.finrank K K⟮θ⟯⟮y⟯ ≤ _
  rw [← Module.finrank_mul_finrank K K⟮θ⟯ K⟮θ⟯⟮y⟯]
  exact Nat.mul_le_mul h1 h2

end Tower

/-! ## A checked curve on its degree-1 branch has a rational place -/

/-- On the degree-1 branch of `checkCurveG` (ADR 0032 amendment B: the other branch is the
Eisenstein witness), the listed place is rational. -/
lemma checkCurveG_rational {inp : GInput} [Fact (Irreducible inp.C.toPolyK)] {c : GCert}
    (hc : checkCurveG inp c = true) (hdeg : (c.s.placeAt c.A).μ.natDegree = 1) :
    ∃ A : Place inp.C, Place.IsRational inp.C A := by
  simp only [checkCurveG, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨-, hs⟩, hidx⟩, -⟩, -⟩ := hc
  obtain ⟨hB, hBi, hfib, hfi, hπ, -⟩ := checkSupp_spec inp.C hs
  have hmax := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  cases hA : c.A.1 with
  | false =>
    rw [hA] at hidx
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at hidx
    obtain ⟨hk, hi⟩ := hidx
    rw [List.getD_eq_getElem _ _ hk] at hi
    have hfw := hfib _ (List.getElem_mem hk)
    obtain ⟨v₀, ε₀, hε₀, -, -, hbr, -⟩ := fibre_place c.B c.mc hmax c.s.fins[c.A.2.1] hfw ⟨c.A.2.2, hi⟩
    have hPA : c.s.placeAt c.A = c.s.fins[c.A.2.1].places[c.A.2.2] := by
      simp only [WSupp.placeAt, hA, Bool.false_eq_true, if_false]
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
    have pcw := placeCheck_of ((checkFibre_spec hfw).1 _ (List.getElem_mem hi))
    have : Fact (Irreducible (CPolynomial.toPoly c.s.fins[c.A.2.1].places[c.A.2.2].μ)) :=
      ⟨irreducible_of_checkIrrQZ _ _ _ pcw.μIrr⟩
    rw [hPA, CPolynomial.natDegree_toPoly] at hdeg
    exact ⟨.inl v₀, rational_of_deg_one (monic_of_checkIrrQZ pcw.μIrr) hdeg hε₀ v₀ hbr⟩
  | true =>
    rw [hA] at hidx
    simp only [if_true, decide_eq_true_eq] at hidx
    obtain ⟨v₀, ε₀, hε₀, -, -, hbr, hmem⟩ := fibre_place c.Bi c.mci (checkMaxAt_basis hBi) c.s.inf hfi ⟨c.A.2.2, hidx⟩
    have hX : algebraMap (Polynomial ℚ) (OC inp.C.atInf) Polynomial.X ∈ v₀.asIdeal := by
      rwa [hπ, pX, CompPoly.CPolynomial.X_toPoly] at hmem
    have hPA : c.s.placeAt c.A = c.s.inf.places[c.A.2.2] := by
      simp only [WSupp.placeAt, hA, if_true]
      rw [List.getD_eq_getElem _ _ hidx]
    have pcw := placeCheck_of ((checkFibre_spec hfi).1 _ (List.getElem_mem hidx))
    have : Fact (Irreducible (CPolynomial.toPoly c.s.inf.places[c.A.2.2].μ)) :=
      ⟨irreducible_of_checkIrrQZ _ _ _ pcw.μIrr⟩
    rw [hPA, CPolynomial.natDegree_toPoly] at hdeg
    exact ⟨.inr ⟨v₀, hX⟩, rational_of_deg_one (monic_of_checkIrrQZ pcw.μIrr) hdeg hε₀ v₀ hbr⟩

/-! ## GI-S1 over `ℚ̄` -/

local notation "Qb" => AlgebraicClosure ℚ

/-- `ℚ(x) → ℚ̄(x)`. -/
noncomputable def ratQb : RatFunc ℚ →+* RatFunc Qb :=
  RatFunc.liftRingHom ((algebraMap (Polynomial Qb) (RatFunc Qb)).comp (Polynomial.mapRingHom (algebraMap ℚ Qb)))
    fun p hp => mem_nonZeroDivisors_of_ne_zero (by
      rw [RingHom.comp_apply, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), coe_mapRingHom,
        Polynomial.map_eq_zero_iff (algebraMap ℚ Qb).injective]
      exact nonZeroDivisors.ne_zero hp)

lemma ratQb_algebraMap (p : ℚ[X]) :
    ratQb (algebraMap ℚ[X] (RatFunc ℚ) p) = algebraMap (Polynomial Qb) (RatFunc Qb) (p.map (algebraMap ℚ Qb)) := by
  have := RatFunc.liftRingHom_apply_div ((algebraMap (Polynomial Qb) (RatFunc Qb)).comp
    (Polynomial.mapRingHom (algebraMap ℚ Qb))) (fun p hp => mem_nonZeroDivisors_of_ne_zero (by
      rw [RingHom.comp_apply, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), coe_mapRingHom,
        Polynomial.map_eq_zero_iff (algebraMap ℚ Qb).injective]
      exact nonZeroDivisors.ne_zero hp)) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

section GIS1

variable {inp : GInput}

/-- **GI-S1 (GI2; amendment A1).** A checked curve is irreducible over `ℚ̄(x)`. -/
theorem checkCurveG_absIrr (c : GCert) (h : checkCurveG inp c = true) :
    Irreducible (inp.C.toPoly.map ((algebraMap (Polynomial (AlgebraicClosure ℚ))
      (RatFunc (AlgebraicClosure ℚ))).comp (Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) := by
  classical
  -- ADR 0032 amendment B: the Eisenstein branch is AB-S1 at `ℚ̄`; the degree-1 branch as before
  have hor : (c.s.placeAt c.A).μ.natDegree = 1 ∨ checkEis inp.C c.eis = true := by
    simp only [checkCurveG, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact h.1.2
  rcases hor with hd | he
  swap
  · exact irreducible_of_checkEis inp.C c.eis he (AlgebraicClosure ℚ)
  haveI hF : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr h⟩
  obtain ⟨A, hA⟩ := checkCurveG_rational h hd
  have hv := checkCurveG_valid h
  have hn2 : 2 ≤ inp.C.n := by
    simp only [checkCurveG, Bool.and_eq_true, checkIrr, Curve.Valid, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1
  set ψ : ℚ[X] →+* RatFunc Qb := (algebraMap (Polynomial Qb) (RatFunc Qb)).comp (mapRingHom (algebraMap ℚ Qb))
  have hψ : ratQb.comp (algebraMap ℚ[X] (RatFunc ℚ)) = ψ := RingHom.ext fun q => ratQb_algebraMap q
  have hf'K : inp.C.toPoly.map ψ = inp.C.toPolyK.map ratQb := by
    rw [Curve.toPolyK, Polynomial.map_map, hψ]
  have hmonK : inp.C.toPolyK.Monic := monic_toPolyK inp.C
  have hmon : (inp.C.toPoly.map ψ).Monic := hf'K ▸ hmonK.map _
  have hdeg : (inp.C.toPoly.map ψ).natDegree = inp.C.n := by
    rw [hf'K, natDegree_map, natDegree_toPolyK inp.C hv]
  rw [hmon.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun p q hp hq hpq => ?_⟩
  · have := congrArg natDegree h1; rw [hdeg, natDegree_one] at this; omega
  by_contra hne
  push_neg at hne
  obtain ⟨hp0, hq0⟩ := hne
  have hpn : p.natDegree < inp.C.n := by
    have := congrArg natDegree hpq
    rw [natDegree_mul hp.ne_zero hq.ne_zero, hdeg] at this; omega
  -- a root `y'` of `p` in `E = (ℚ̄(x))^alg`
  let E := AlgebraicClosure (RatFunc Qb)
  obtain ⟨y', hy'⟩ := IsAlgClosed.exists_aeval_eq_zero E p (by
    rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast hp0)
  letI : Algebra (RatFunc ℚ) E := ((algebraMap (RatFunc Qb) E).comp ratQb).toAlgebra
  have hyK : aeval y' inp.C.toPolyK = 0 := by
    have e1 : aeval y' inp.C.toPolyK = aeval y' (inp.C.toPoly.map ψ) := by
      rw [hf'K, aeval_def, aeval_def, eval₂_map]; rfl
    rw [e1, ← hpq, map_mul, hy', zero_mul]
  have hyint : IsIntegral (RatFunc ℚ) y' := ⟨_, hmonK, hyK⟩
  have hmin : minpoly (RatFunc ℚ) y' = inp.C.toPolyK :=
    (minpoly.eq_of_irreducible_of_monic hF.out hyK hmonK).symm
  have hfin1 : Module.finrank (RatFunc ℚ) (RatFunc ℚ)⟮y'⟯ = inp.C.n := by
    rw [adjoin.finrank hyint, hmin, natDegree_toPolyK inp.C hv]
  -- the constants of `p`, and a primitive element `θ` of the field they generate
  let S : Finset Qb := p.support.biUnion fun i =>
    ((p.coeff i).num.support.image (p.coeff i).num.coeff) ∪ ((p.coeff i).denom.support.image (p.coeff i).denom.coeff)
  let K₂ := IntermediateField.adjoin ℚ (S : Set Qb)
  haveI : FiniteDimensional ℚ K₂ :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K₂
  set θ : Qb := (α : Qb)
  have hθpoly : ∀ s ∈ S, ∃ r : ℚ[X], aeval θ r = s := by
    intro s hs
    have hsK : (⟨s, IntermediateField.subset_adjoin ℚ _ hs⟩ : K₂) ∈ ℚ⟮α⟯ := by rw [hα]; trivial
    have halg : IsAlgebraic ℚ α := (Algebra.IsIntegral.isIntegral α).isAlgebraic
    rw [← IntermediateField.mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic halg,
      Algebra.adjoin_singleton_eq_range_aeval] at hsK
    obtain ⟨r, hr⟩ := hsK
    exact ⟨r, by rw [show θ = algebraMap K₂ Qb α from rfl, aeval_algebraMap_apply]; exact congrArg Subtype.val hr⟩
  set m := minpoly ℚ θ
  have hθint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hmmon : m.Monic := minpoly.monic hθint
  have hmirr : Irreducible m := minpoly.irreducible hθint
  -- the embeddings into `E`
  let ιQ : Qb →+* E := (algebraMap (RatFunc Qb) E).comp (algebraMap Qb (RatFunc Qb))
  letI : Algebra ℚ E := (ιQ.comp (algebraMap ℚ Qb)).toAlgebra
  set θ' : E := ιQ θ
  have hθ' : aeval θ' m = 0 := by
    rw [show θ' = ιQ θ from rfl, aeval_def, show algebraMap ℚ E = ιQ.comp (algebraMap ℚ Qb) from rfl,
      ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  -- `m` stays irreducible over `K⟮y'⟯ ≅ FF C` (step 1)
  set K := RatFunc ℚ
  let e : FF inp.C ≃ₐ[K] K⟮y'⟯ :=
    (AdjoinRoot.algEquivOfEq K _ _ hmin.symm).trans (adjoinRootEquivAdjoin K hyint)
  have hirr : Irreducible (m.map (algebraMap ℚ K⟮y'⟯)) := by
    have h1 := irreducible_map_FF inp.C A hA hmirr hmmon
    have e2 : (m.map (algebraMap ℚ (FF inp.C))).map (e : FF inp.C →+* K⟮y'⟯) = m.map (algebraMap ℚ K⟮y'⟯) := by
      rw [Polynomial.map_map]; congr 1; exact RingHom.ext fun a => by simp only [eq_ratCast, map_ratCast]
    rw [← e2]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv)).2 h1
  -- `p`'s coefficients lie in `K⟮θ'⟯`
  set G : E[X] := p.map (algebraMap (RatFunc Qb) E)
  have hGm : G.Monic := hp.map _
  have hGdeg : G.natDegree = p.natDegree := natDegree_map _
  have hGy : G.eval y' = 0 := by rw [eval_map, ← aeval_def, hy']
  have hcoef : ∀ i, G.coeff i ∈ K⟮θ'⟯ := by
    -- rationals and `θ'` lie in `K⟮θ'⟯`, hence `aeval θ' r` for `r ∈ ℚ[X]`
    have hrat : ∀ a : ℚ, algebraMap ℚ E a ∈ K⟮θ'⟯ := fun a => by
      rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ a
    have haeval : ∀ r : ℚ[X], aeval θ' r ∈ K⟮θ'⟯ := by
      intro r
      induction r using Polynomial.induction_on with
      | C a => rw [aeval_C]; exact hrat a
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | monomial k a _ =>
        rw [map_mul, map_pow, aeval_C, aeval_X]
        exact mul_mem (hrat a) (pow_mem (mem_adjoin_simple_self K θ') _)
    have hS : ∀ t ∈ S, ιQ t ∈ K⟮θ'⟯ := by
      intro t ht
      obtain ⟨r, rfl⟩ := hθpoly t ht
      have : ιQ (aeval θ r) = aeval θ' r := by
        rw [aeval_def, hom_eval₂, aeval_def]; rfl
      rw [this]; exact haeval r
    have hx' : algebraMap (RatFunc Qb) E RatFunc.X ∈ K⟮θ'⟯ := by
      have : algebraMap (RatFunc Qb) E RatFunc.X = algebraMap K E RatFunc.X := by
        show _ = algebraMap (RatFunc Qb) E (ratQb RatFunc.X)
        rw [show (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X from (RatFunc.algebraMap_X).symm,
          ratQb_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    have hpoly : ∀ q : Polynomial Qb, (∀ j ∈ q.support, q.coeff j ∈ S) →
        algebraMap (RatFunc Qb) E (algebraMap (Polynomial Qb) (RatFunc Qb) q) ∈ K⟮θ'⟯ := by
      intro q hq
      conv => enter [2]; rw [q.as_sum_support_C_mul_X_pow]
      rw [map_sum, map_sum]
      refine sum_mem fun j hj => ?_
      rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact mul_mem (hS _ (hq j hj)) (pow_mem hx' _)
    intro i
    rw [coeff_map]
    by_cases hi : p.coeff i = 0
    · rw [hi, map_zero]; exact zero_mem _
    have hi' : i ∈ p.support := mem_support_iff.2 hi
    rw [← RatFunc.num_div_denom (p.coeff i), map_div₀]
    refine div_mem (hpoly _ fun j hj => ?_) (hpoly _ fun j hj => ?_)
    · exact Finset.mem_biUnion.2 ⟨i, hi', Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)⟩
    · exact Finset.mem_biUnion.2 ⟨i, hi', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)⟩
  -- the two towers
  have t1 := finrank_adjoin_pair_eq (K := K) hyint hmmon hirr hθ'
  have t2 := finrank_adjoin_pair_le (K := K) hmmon hθ' hGm hcoef hGy
  rw [adjoin_simple_comm, t1, hfin1, hGdeg] at t2
  have hmpos : 0 < m.natDegree := minpoly.natDegree_pos hθint
  have : inp.C.n ≤ p.natDegree := by
    rw [mul_comm] at t2; exact le_of_mul_le_mul_left t2 hmpos
  omega

end GIS1

end Risch.GCInt

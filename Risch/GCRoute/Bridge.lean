import Risch.GCRoute.Eval
import Risch.Route.BridgeHyp
import Risch.NLM.PsiX

/-!
# ADR 0045 (R1): GC-S6, the bridge

In the router's field `L` (ADR 0014's hypotheses), `toXY_sound` gives `y` with `yⁿ = a(X)`. Then
`w = Q(X)·y` satisfies `wⁿ = T(X)` (`ev_curve`), and `K = C⟮X, w⟯ ⊆ L` is `D`-stable and carries
ADR 0032's `GReal` for `inpOf p st`:
- the curve, by `curveOf`'s shape (`eval_curveOf`);
- `deg`, by GC-S5 and `finrank_adjoin_x_eq`;
- the integrand, by `fracGC_eval` and `checkSrcGC`, using the independence of `1, …, wⁿ⁻¹`
  (`indep_of_finrank`).
`L` is an elementary tower over `K` (the routed steps), so an elementary integral over `L` is one
over `K` (`anyConstants_of_tower`), as ADR 0014's `hyp_bridge`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCRoute

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCInt

local notation "tp" => CPolynomial.toPoly

/-! ## Values of `ℚ(x)` -/

/-- `ofP` into `Lvl 0` (so that `Lvl 0`'s instances apply). -/
abbrev lofP (q : PQ) : Lvl 0 := Frac.ofP q

/-- `ℚ(x)`'s representation as Mathlib's `RatFunc ℚ`. -/
noncomputable abbrev eRF : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv

lemma eRF_ofP (q : PQ) : eRF (lofP q) = algebraMap ℚ[X] (RatFunc ℚ) (tp q) := by
  show Frac.toRF (Frac.ofP q) = _
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly]

lemma eRF_x : eRF (Lvl.x 0) = RatFunc.X := Frac.toRF_X

/-- `ofP p` at `X` is `p(X)`. -/
lemma ev_ofP {L : Type*} [Field L] [CharZero L] (ev : Lvl 0 →+* L) {X : L}
    (hx : ev (Lvl.x 0) = X) (p : PQ) :
    ev (lofP p) = (tp p).eval₂ (algebraMap ℚ L) X := by
  let F : RatFunc ℚ →+* L := ev.comp eRF.symm.toRingHom
  have hA : ∀ a : Lvl 0, ev a = F (eRF a) := fun a => by
    simp [F]
  have hB : F.comp (algebraMap ℚ[X] (RatFunc ℚ)) = eval₂RingHom (algebraMap ℚ L) X := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim ((F.comp (algebraMap ℚ[X] (RatFunc ℚ))).comp
        Polynomial.C) ((eval₂RingHom (algebraMap ℚ L) X).comp Polynomial.C))
    · rw [RingHom.comp_apply, RatFunc.algebraMap_X, coe_eval₂RingHom, eval₂_X, ← hx, hA, eRF_x]
  rw [hA, eRF_ofP]
  exact congrArg (· (tp p)) hB

/-- `Q(X)ⁿ·a = T(X)`, for `a = P/Q` reduced and `n ≥ 1`. -/
lemma ofP_den_pow_mul (p : XYProblem) (hn : 1 ≤ p.n) :
    lofP p.a.1.den ^ p.n * p.a = lofP (curveT p) := by
  apply eRF.injective
  have hd : algebraMap ℚ[X] (RatFunc ℚ) (tp p.a.1.den) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    intro h0
    exact p.a.1.den_ne_zero (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have ha : eRF p.a = algebraMap ℚ[X] (RatFunc ℚ) (tp p.a.1.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (tp p.a.1.den) := rfl
  rw [map_mul, map_pow, ha, eRF_ofP, eRF_ofP, curveT, CPolynomial.toPoly_mul,
    CPolynomial.toPoly_pow, map_mul, map_pow]
  obtain ⟨m, hm⟩ : ∃ m, p.n = m + 1 := ⟨p.n - 1, by omega⟩
  rw [hm, show m + 1 - 1 = m by omega, pow_succ]
  field_simp

/-- The curve `curveOf p` at `(x, w)`: `wⁿ − T(x)`. -/
lemma eval_curveOf {K : Type*} [Field K] [CharZero K] (p : XYProblem) (hn : 1 ≤ p.n) (x w : K) :
    (curveOf p).toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) w =
      w ^ p.n - (tp (curveT p)).eval₂ (algebraMap ℚ K) x := by
  simp only [Curve.toPoly, curveOf, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C,
    eval₂_X_pow]
  obtain ⟨m, hm⟩ : ∃ m, p.n = m + 1 := ⟨p.n - 1, by omega⟩
  rw [hm, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun i _ => by simp [List.getD_eq_getElem?_getD])]
  simp [CPolynomial.toPoly_neg, sub_eq_add_neg]

/-- **GC-S6 (the bridge; v2, review M-1: `hyp_bridge`'s form).** Under the router's hypotheses,
with both checks: a `D`-stable `K ⊆ L` carries a realization of the input whose integrand is `e`'s
value, and an elementary integral over `L` is one over `K` (`L` is an elementary tower over `K`;
ADR 0014's `anyConstants_of_tower`). -/
theorem gc_bridge {L : Type u} [Field L] [Differential L] (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] [Algebra C L] [CharZero L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (e : Expr) (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (st : GCStored)
    (hs : checkSrcGC p st = true) (hd : checkDegGC p st = true) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : GReal (inpOf p st) C K, ((R.gVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.gVal) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  -- the source check's parts
  have hs' := hs
  unfold checkSrcGC at hs'
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hs'
  obtain ⟨⟨⟨⟨hk, hn2⟩, hden⟩, hlen⟩, hfr⟩ := hs'
  have hn1 : 1 ≤ p.n := by omega
  obtain ⟨y, θ, hradK, hy0, hlawK, -, hf, hgen1, -⟩ := toXY_sound e p hp S X hdef
  obtain ⟨ev, hevD, hevx⟩ := exists_base X hX
  have hrad : y ^ p.n = ev p.a := hradK ev (by rw [hk]; exact hevx)
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C L := ⟨fun c => by
    change (algebraMap C L c)′ = algebraMap C L ((0 : Derivation ℤ C C) c)
    rw [hconst, Derivation.zero_apply, map_zero]⟩
  have hofP0 : ∀ q : PQ, q ≠ 0 → ev (lofP q) ≠ 0 := fun q hq => by
    rw [Ne, map_eq_zero_iff _ ev.injective]
    intro h0
    have := congrArg eRF h0
    rw [eRF_ofP, map_zero, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at this
    exact hq (CPolynomial.toPoly_injective (by rw [this, CPolynomial.toPoly_zero]))
  -- `w = Q(X)·y`, `wⁿ = T(X)`
  set Qv := ev (lofP p.a.1.den) with hQvdef
  have hQ0 : Qv ≠ 0 := hofP0 _ p.a.1.den_ne_zero
  set w := Qv * y with hwdef
  have hwT : w ^ p.n = ev (lofP (curveT p)) := by
    rw [hwdef, mul_pow, hrad, hQvdef, ← map_pow, ← map_mul, ofP_den_pow_mul p hn1]
  have hyw : y = w / Qv := by rw [hwdef]; field_simp
  -- `K = C⟮X, w⟯`
  set K := IntermediateField.adjoin C ({X, w} : Set L) with hKdef
  have hXK : X ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hwK : w ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hevK : ∀ a, ev a ∈ K := ev_mem ev K.toSubfield (by rw [hevx]; exact hXK)
  have hyK : y ∈ K := by rw [hyw]; exact K.div_mem hwK (hevK _)
  have hy' : y′ = ev (Tower.base.D p.a) / ((p.n : L) * y ^ (p.n - 1)) := by
    have hd := congrArg (fun z => z′) hrad
    rw [Derivation.leibniz_pow, ← hevD, nsmul_eq_mul, smul_eq_mul] at hd
    have hne : (p.n : L) * y ^ (p.n - 1) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (by omega : p.n ≠ 0)) (pow_ne_zero _ hy0)
    rw [eq_div_iff hne, ← hd]; ring
  have hy'K : y′ ∈ K := by
    rw [hy']
    exact K.div_mem (hevK _) (K.mul_mem (by simp) (_root_.pow_mem hyK _))
  have hQ'K : Qv′ ∈ K := by rw [hQvdef, ← hevD]; exact hevK _
  have hK : ∀ z ∈ K, z′ ∈ K := adjoin_deriv_mem _ (by
    rintro z (rfl | hz)
    · rw [hX]; exact K.one_mem
    · simp only [Set.mem_singleton_iff] at hz
      subst hz
      rw [hwdef, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact K.add_mem (K.mul_mem (hevK _) hy'K) (K.mul_mem hyK hQ'K))
  let _ : Differential K := restrictDifferential K hK
  have : DifferentialAlgebra K L := differentialAlgebra_restrict_top K hK
  -- `L` is an elementary tower over `K`: the routed steps' values (as `hyp_bridge`)
  have hW := toXY_mentions hp
  have hcl : ∀ i, Subfield.closure (insert X (insert y (θ '' Set.Iio i))) ≤
      (IntermediateField.adjoin K (θ '' Set.Iio i)).toSubfield := by
    intro i
    rw [Subfield.closure_le]
    rintro z (rfl | rfl | ⟨j, hj, rfl⟩)
    · exact IntermediateField.algebraMap_mem _ (⟨_, hXK⟩ : K)
    · exact IntermediateField.algebraMap_mem _ (⟨_, hyK⟩ : K)
    · exact IntermediateField.subset_adjoin K _ ⟨j, hj, rfl⟩
  have himg : ∀ i : Fin p.src.steps.length, (fun j : Fin p.src.steps.length => θ j) '' Set.Iio i =
      θ '' Set.Iio (i : ℕ) := by
    intro i; ext z; constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, lt_trans hj i.2⟩, hj, rfl⟩
  let TL : ElementaryTower K L :=
    { n := p.src.steps.length
      gen := fun i => θ i
      elementary := by
        intro i
        rw [himg]
        obtain ⟨st', hst⟩ : ∃ st', p.src.steps[(i : ℕ)]? = some st' :=
          ⟨_, List.getElem?_eq_getElem i.2⟩
        have hL := hlawK i st' hst
        have hmem : st'.arg.eval X y θ ∈ IntermediateField.adjoin K (θ '' Set.Iio (i : ℕ)) :=
          hcl i (eval_mem_closure X y θ i st'.arg (hW i st' hst))
        cases hkd : st'.kind with
        | log =>
          simp only [hkd] at hL
          exact Or.inr (Or.inl ⟨⟨_, hmem⟩, fun h => hL.1 (congrArg Subtype.val h), hL.2⟩)
        | exp =>
          simp only [hkd] at hL
          refine Or.inr (Or.inr ⟨hL.1, ⟨_, hmem⟩, ?_⟩)
          show Differential.logDeriv (θ i) = (st'.arg.eval X y θ)′
          rw [Differential.logDeriv, hL.2, mul_div_cancel_right₀ _ hL.1]
      top := by
        apply top_le_iff.mp
        have hle : (IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X})).toSubfield
            ≤ (IntermediateField.adjoin K (Set.range fun i : Fin p.src.steps.length => θ i)).toSubfield := by
          rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
          have hθall : θ '' Set.Iio p.src.steps.length ⊆
              Set.range fun i : Fin p.src.steps.length => θ i := by
            rintro _ ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
          have hcl' := hcl p.src.steps.length
          rintro z (⟨c', rfl⟩ | rfl | ⟨t, ht, rfl⟩)
          · rw [IsScalarTower.algebraMap_apply C K L]
            exact IntermediateField.algebraMap_mem _ _
          · exact IntermediateField.algebraMap_mem _ (⟨_, hXK⟩ : K)
          · exact IntermediateField.adjoin.mono K _ _ hθall (hcl' (hgen1 t ht))
        intro z _
        exact hle (by rw [hgen]; trivial) }
  -- the realization in `K`
  let xK : K := ⟨X, hXK⟩
  let wK : K := ⟨w, hwK⟩
  have hcoe : ∀ q : ℚ[X], ((q.eval₂ (algebraMap ℚ K) xK : K) : L) = q.eval₂ (algebraMap ℚ L) X :=
    fun q => by
      have h := Polynomial.hom_eval₂ q (algebraMap ℚ K) (algebraMap K L) xK
      rw [show (algebraMap K L).comp (algebraMap ℚ K) = algebraMap ℚ L from RingHom.ext_rat _ _] at h
      exact h
  have htrL : Transcendental C X := Risch.NLM.Core.X_transcendental hconst hX
  have htr : Transcendental C xK := fun h => htrL (h.algHom (IsScalarTower.toAlgHom C K L))
  set Tc : C[X] := (tp (curveT p)).map (algebraMap ℚ C) with hTc
  have hirr := irreducible_of_checkDegGC p st hd hn1 C
  have hwT' : wK ^ p.n = (tp (curveT p)).eval₂ (algebraMap ℚ K) xK := Subtype.ext (by
    rw [IntermediateField.coe_pow, hcoe]
    exact hwT.trans (ev_ofP ev hevx _))
  have hwK' : wK ^ p.n = aeval xK Tc := by
    rw [hTc, Polynomial.aeval_map_algebraMap, aeval_def, hwT']
  have hgenK : IntermediateField.adjoin C ({xK, wK} : Set K) = ⊤ := by
    apply top_le_iff.mp
    intro z _
    have hz : (z : L) ∈ IntermediateField.map K.val (IntermediateField.adjoin C ({xK, wK} : Set K)) := by
      rw [IntermediateField.adjoin_map]
      have hsub : K ≤ IntermediateField.adjoin C (K.val '' ({xK, wK} : Set K)) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro v (rfl | hv)
        · exact IntermediateField.subset_adjoin C _ ⟨xK, Or.inl rfl, rfl⟩
        · simp only [Set.mem_singleton_iff] at hv; subst hv
          exact IntermediateField.subset_adjoin C _ ⟨wK, Or.inr rfl, rfl⟩
      exact hsub z.2
    obtain ⟨v, hv, hvz⟩ := hz
    have : v = z := Subtype.ext hvz
    rw [← this]; exact hv
  let R : GReal (inpOf p st) C K :=
    { x := xK
      y := wK
      x_deriv := Subtype.ext (by change X′ = 1; exact hX)
      curve := by
        show (curveOf p).toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) xK) wK = 0
        rw [eval_curveOf p hn1, hwT', sub_self]
      const := fun c' => Subtype.ext (by
        change (algebraMap C L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK
      deg := finrank_adjoin_x_eq htr hn1 hirr hwK' hgenK }
  -- independence of `1, …, wⁿ⁻¹` over `ev(ℚ(x))`
  obtain ⟨hint, hmd⟩ := natDegree_minpoly_eq htr hn1 hirr hwK' hgenK
  set F := IntermediateField.adjoin C ({xK} : Set K) with hF
  let evK : Lvl 0 →+* K := ev.codRestrict K.toSubfield hevK
  have hevF : ∀ a, evK a ∈ F := ev_mem evK F.toSubfield
    (by show (⟨ev (Lvl.x 0), hevK _⟩ : K) ∈ F
        have : (⟨ev (Lvl.x 0), hevK _⟩ : K) = xK := Subtype.ext hevx
        rw [this]; exact IntermediateField.subset_adjoin C _ (Set.mem_singleton _))
  have hind : ∀ c : ℕ → Lvl 0, ∑ i ∈ Finset.range p.n, ev (c i) * w ^ i = 0 →
      ∀ i < p.n, c i = 0 := by
    intro c hc i hi
    let f : ℕ → F := fun j => ⟨evK (c j), hevF _⟩
    have hK0 : ∑ j ∈ Finset.range p.n, algebraMap F K (f j) * wK ^ j = 0 := by
      apply (algebraMap K L).injective
      rw [map_sum, map_zero, ← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
      rfl
    have h0 := coeffs_zero_of_sum hint hmd f hK0 i hi
    have : ev (c i) = 0 := congrArg (fun z : F => ((z : K) : L)) h0
    exact (map_eq_zero_iff _ ev.injective).1 this
  -- the source as a fraction
  rcases hfrac : fracGC p.n (Frac.ofP (curveT p)) (Frac.ofP p.a.1.den) p.src.f with _ | ⟨N, M⟩
  · rw [hfrac] at hfr; cases hfr
  rw [hfrac] at hfr
  obtain ⟨hM, hsrc⟩ := fracGC_eval ev hn1 hwT hind hQ0 X hevx θ p.src.f N M hfrac
  have hzero := eval_wP_of_wZero ev hn1 hwT hfr
  rw [wP_wAdd, wP_wNeg, wP_wMul, wP_wMul] at hzero
  erw [wP_single] at hzero
  rw [eval_add, eval_neg, eval_mul, eval_mul, eval_C, add_neg_eq_zero] at hzero
  have hden0 : ev (lofP st.den) ≠ 0 := hofP0 _ hden
  have hsum : (wP ev (st.num.map Frac.ofP)).eval w =
      ∑ i ∈ Finset.range st.num.length, ev (lofP (lget st.num i)) * w ^ i := by
    rw [wP, eval_finsetSum]
    erw [List.length_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial]
    congr 2
    have h0 : (lofP 0 : Lvl 0) = 0 := by
      apply eRF.injective; rw [eRF_ofP, CPolynomial.toPoly_zero, map_zero, map_zero]
    rw [wGet, ← h0]
    erw [List.getD_map]
    rfl
  have hgv : ((R.gVal : K) : L) = (∑ i ∈ Finset.range st.num.length,
      ev (lofP (lget st.num i)) * w ^ i) / ev (lofP st.den) := by
    show ((R.vy st.num / R.vx st.den : K) : L) = _
    rw [IntermediateField.coe_div]
    congr 1
    · rw [GReal.vy]
      show algebraMap K L (∑ i ∈ Finset.range st.num.length, R.vx (lget st.num i) * R.y ^ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, GReal.vx]
      show ((_ : K) : L) * ((wK : K) : L) ^ i = _
      rw [hcoe, ← ev_ofP ev hevx]
    · rw [GReal.vx, hcoe, ← ev_ofP ev hevx]
  have hval : ((R.gVal : K) : L) = e.eval S X := by
    rw [hgv, ← hf, hyw, hsrc, ← hsum, div_eq_div_iff hden0 hM, hzero]
    ring
  refine ⟨K, hK, R, hval, fun h => ?_⟩
  apply anyConstants_of_tower TL
  rw [show algebraMap K L R.gVal = e.eval S X from hval]
  exact h

end Risch.GCRoute

import Risch.C7a.Defs
import Risch.C7a.SrcDef

/-!
# ADR 0065 C7a-S0: the bridge (`bridge3`)

`gc_bridge` (ADR 0045, GC-S6) for an `AlgReal`, without its degree part: in the router's field `L`, `w = Q(X)·y`
satisfies `wⁿ = T(X)`, and `K = C⟮X, w⟯ ⊆ L` is `D`-stable and carries an `AlgReal` for the input computed from `e`
whose integrand is `e`'s value; `L` is an elementary tower over `K`, so an elementary integral over `L` is one over `K`.

Where `gc_bridge` evaluates `fracGC`'s fraction through the independence of `1, …, wⁿ⁻¹` (Eisenstein's witness), this
proof uses the source's definedness (`toXY_g0_def`, `fracGC_eval_def`): the curve may be reducible here (the runs
refuse it). The rest follows `gc_bridge`'s proof.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7a

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.GCInt Risch.AlgC

local notation "tp" => CPolynomial.toPoly

/-- `checkSrc3`'s parts: the curve is `curveOf p`, and `checkSrcGC` on the stored part carrying `num`, `den`. -/
lemma checkSrc3_parts {p : XYProblem} {inp : AlgInput} (hs : checkSrc3 p inp = true) :
    inp.C = curveOf p ∧ checkSrcGC p ⟨inp.num, inp.den, 0, 0, 0, 0, 0, 0⟩ = true := by
  unfold checkSrc3 at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hn, hl⟩, hg⟩ := hs
  refine ⟨?_, hg⟩
  cases h : inp.C
  rw [h] at hn hl
  simp only at hn hl
  rw [hn, hl]

set_option linter.unusedVariables false in
/-- **C7a-S0 (the bridge; general curves' review point 2).** `gc_bridge` for an `AlgReal`, without its degree part:
under the router's hypotheses, for the input computed from `e` and passing the source check, a `D`-stable
`K = C(x, y) ⊆ L` carries a realization whose `y` is `w = Q·y` (the radical times the radicand's denominator) and whose
integrand is `e`'s value, and an elementary integral over `L` is one over `K`. (`L` is generated over `K` by the values
of `e`'s other subterms, `log a` among them, so `K ≠ L` in general and the descent is `gc_bridge`'s tower argument.)
`hi` is not used: only `checkSrc3` is trusted (the signed statement keeps it). -/
theorem bridge3 {L : Type} [Field L] [Differential L] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] [CharZero L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : Expr)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (inp : AlgInput) (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) → HasElementaryIntegralAnyConstants K R.gVal) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨hCv, hsg⟩ := checkSrc3_parts hs
  -- the source check's parts
  have hs' := hsg
  unfold checkSrcGC at hs'
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hs'
  obtain ⟨⟨⟨⟨hk, hn2⟩, hden⟩, hlen⟩, hfr⟩ := hs'
  have hn1 : 1 ≤ p.n := by omega
  obtain ⟨y, θ, ⟨hradK, hy0, hlawK, -, hf, hgen1, -⟩, hD⟩ := toXY_g0_def e p hp hk S X hdef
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
  -- `L` is an elementary tower over `K`: the routed steps' values (as `gc_bridge`)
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
  have hwT' : wK ^ p.n = (tp (curveT p)).eval₂ (algebraMap ℚ K) xK := Subtype.ext (by
    rw [IntermediateField.coe_pow, hcoe]
    exact hwT.trans (ev_ofP ev hevx _))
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
  let R : AlgReal inp C K :=
    { x := xK
      y := wK
      x_deriv := Subtype.ext (by change X′ = 1; exact hX)
      curve := by
        rw [hCv]
        show (curveOf p).toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) xK) wK = 0
        rw [eval_curveOf p hn1, hwT', sub_self]
      const := fun c' => Subtype.ext (by
        change (algebraMap C L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK }
  -- the source as a fraction, through definedness
  rcases hfrac : fracGC p.n (Frac.ofP (curveT p)) (Frac.ofP p.a.1.den) p.src.f with _ | ⟨N, M⟩
  · rw [hfrac] at hfr; cases hfr
  rw [hfrac] at hfr
  have hDw : XYDef X (w / ev (Frac.ofP p.a.1.den)) θ p.src.f := by rw [← hyw]; exact hD
  obtain ⟨hM, hsrc⟩ := fracGC_eval_def ev hQ0 X hevx θ p.src.f N M hDw hfrac
  have hzero := eval_wP_of_wZero ev hn1 hwT hfr
  rw [wP_wAdd, wP_wNeg, wP_wMul, wP_wMul] at hzero
  erw [wP_single] at hzero
  rw [eval_add, eval_neg, eval_mul, eval_mul, eval_C, add_neg_eq_zero] at hzero
  have hden0 : ev (lofP inp.den) ≠ 0 := hofP0 _ hden
  have hsum : (wP ev (inp.num.map Frac.ofP)).eval w =
      ∑ i ∈ Finset.range inp.num.length, ev (lofP (lget inp.num i)) * w ^ i := by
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
  have hgv : ((R.gVal : K) : L) = (∑ i ∈ Finset.range inp.num.length,
      ev (lofP (lget inp.num i)) * w ^ i) / ev (lofP inp.den) := by
    show ((((∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) / R.vx inp.den : K)) : L) = _
    rw [IntermediateField.coe_div]
    congr 1
    · show algebraMap K L (∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, AlgReal.vx]
      show ((_ : K) : L) * ((wK : K) : L) ^ i = _
      rw [hcoe, ← ev_ofP ev hevx]
      rfl
    · rw [AlgReal.vx, hcoe, ← ev_ofP ev hevx]
  have hval : ((R.gVal : K) : L) = e.eval S X := by
    rw [hgv, ← hf, hyw, hsrc, ← hsum, div_eq_div_iff hden0 hM, hzero]
    ring
  refine ⟨K, hK, R, hval, fun h => ?_⟩
  apply anyConstants_of_tower TL
  rw [show algebraMap K L R.gVal = e.eval S X from hval]
  exact h

end Risch.C7a

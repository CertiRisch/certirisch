import Risch.C7b.Front
import Risch.C7b.Check
/-!
# ADR 0065 C7b: the bridge and the transfer theorem (S5, S6, S7)

Statements signed off as draft v1.1 (ADR 0065 §28.41, §28.42), copied verbatim from
`~/scratch/adr65/c7b/d1/stmt/Draft.v1.1.lean`.
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

section Statements

variable {L : Type} [Field L] [Differential L]

local notation "τ" => CPolynomial.toPoly

/-- A child of an expression is smaller (`sizeOf`). -/
lemma sizeOf_lt_of_child {s c : Expr} (h : c ∈ s.children) : sizeOf c < sizeOf s := by
  cases s <;> simp only [Expr.children, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    (try rcases h with rfl | rfl) <;> simp <;> omega

/-- **The subterm tower.** Over any `K ∋ X`, the values of `e`'s subterms (sorted by size) are an elementary tower
reaching `L`, when `e` is defined and its subterms generate `L` over `C`: each value is in the field of the
smaller ones, or is an `exp`/`log` of an element of it. -/
theorem tower_of_subterms {C : Type} [Field C] [Algebra C L] (S : ExpLog L) (X : L) (e : Expr)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (K : IntermediateField C L) (hXK : X ∈ K) :
    Nonempty (ElementaryTower K L) := by
  classical
  set l := e.subterms.mergeSort (fun a b => decide (sizeOf a ≤ sizeOf b)) with hl
  have hperm := List.mergeSort_perm e.subterms (fun a b => decide (sizeOf a ≤ sizeOf b))
  have hmem : ∀ t ∈ e.subterms, t ∈ l := fun t ht => hperm.symm.mem_iff.mp ht
  have hmem' : ∀ t ∈ l, t ∈ e.subterms := fun t ht => hperm.mem_iff.mp ht
  have hsort : l.Pairwise (fun a b => decide (sizeOf a ≤ sizeOf b) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  let gen : Fin l.length → L := fun i => (l[(i : ℕ)]).eval S X
  have hchild : ∀ (i : Fin l.length) (c : Expr), c ∈ (l[(i : ℕ)]).children →
      c.eval S X ∈ IntermediateField.adjoin K (gen '' Set.Iio i) := by
    intro i c hc
    have hcs : c ∈ e.subterms :=
      ExprSub.mem_trans (hmem' _ (List.getElem_mem i.2)) (ExprSub.child_mem hc)
    obtain ⟨j, hj, hlj⟩ := List.mem_iff_getElem.mp (hmem c hcs)
    have hsz := sizeOf_lt_of_child hc
    have hji : j < (i : ℕ) := by
      by_contra hn
      rcases Nat.lt_or_eq_of_le (not_lt.mp hn) with h | h
      · have := List.pairwise_iff_getElem.mp hsort _ _ i.2 hj h
        rw [hlj, decide_eq_true_eq] at this
        omega
      · have h' : l[(i : ℕ)] = c := by rw [← hlj]; congr 1
        rw [h'] at hsz; omega
    exact IntermediateField.subset_adjoin K _ ⟨⟨j, hj⟩, hji, by simp only [gen, hlj]⟩
  refine ⟨{ n := l.length, gen := gen, elementary := ?_, top := ?_ }⟩
  · intro i
    have hc := hchild i
    have hloc : (l[(i : ℕ)]).LocalOK S X :=
      (Expr.defined_iff S X e).mp hdef _ (hmem' _ (List.getElem_mem i.2))
    show IsElementaryOver _ ((l[(i : ℕ)]).eval S X)
    set F := IntermediateField.adjoin K (gen '' Set.Iio i) with hF
    have halg : ∀ z, z ∈ F → IsElementaryOver F z := fun z hz =>
      Or.inl (isAlgebraic_algebraMap (⟨z, hz⟩ : F))
    generalize l[(i : ℕ)] = s at hc hloc
    cases s with
    | x => exact halg _ (IntermediateField.algebraMap_mem F (⟨X, hXK⟩ : K))
    | rat q => exact halg _ (SubfieldClass.ratCast_mem F q)
    | add a b =>
      exact halg _ (F.add_mem (hc a (by simp [Expr.children])) (hc b (by simp [Expr.children])))
    | mul a b =>
      exact halg _ (F.mul_mem (hc a (by simp [Expr.children])) (hc b (by simp [Expr.children])))
    | neg a => exact halg _ (F.neg_mem (hc a (by simp [Expr.children])))
    | inv a => exact halg _ (F.inv_mem (hc a (by simp [Expr.children])))
    | zpow a k => exact halg _ (zpow_mem (hc a (by simp [Expr.children])) k)
    | exp a =>
      simp only [Expr.LocalOK] at hloc
      have hne : S.E (a.eval S X) ≠ 0 := S.P_ne_zero _ (S.E_mem _ hloc)
      refine Or.inr (Or.inr ⟨hne, ⟨_, hc a (by simp [Expr.children])⟩, ?_⟩)
      show Differential.logDeriv (S.E (a.eval S X)) = (a.eval S X)′
      rw [Differential.logDeriv, S.deriv_E _ hloc, mul_div_cancel_right₀ _ hne]
    | log a =>
      simp only [Expr.LocalOK] at hloc
      refine Or.inr (Or.inl ⟨⟨_, hc a (by simp [Expr.children])⟩,
        fun h => S.P_ne_zero _ hloc (congrArg Subtype.val h), ?_⟩)
      show (S.Lg (a.eval S X))′ = Differential.logDeriv (a.eval S X)
      rw [S.deriv_Lg hloc, Differential.logDeriv]
  · apply top_le_iff.mp
    have hle : (IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X})).toSubfield
        ≤ (IntermediateField.adjoin K (Set.range gen)).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro z (⟨c', rfl⟩ | rfl | ⟨t, ht, rfl⟩)
      · rw [IsScalarTower.algebraMap_apply C K L]
        exact IntermediateField.algebraMap_mem _ _
      · exact IntermediateField.algebraMap_mem _ (⟨_, hXK⟩ : K)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hmem t ht)
        exact IntermediateField.subset_adjoin K _ ⟨⟨j, hj⟩, rfl⟩
    intro z _
    exact hle (by rw [hgen]; trivial)

omit [Differential L] in
lemma qM_ne_zero [CharZero L] (p : XYMProblem) (ex : List ℕ) (ev : Lvl 0 →+* L) (X : L)
    (hX : ev (Lvl.x 0) = X) : ev (Frac.ofP (qM p ex)) ≠ 0 := by
  rw [Hlp.ev_ofP' ev hX]
  unfold qM
  rw [Hlp.qfold_eval, Hlp.phi_one, one_mul]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  split_ifs
  · rw [← Hlp.ev_ofP' ev hX]; exact Hlp.ofP_ne_zero ev _ (p.a.getD i 0).1.den_ne_zero
  · exact one_ne_zero

/-- **C7b-S5 (the bridge; `bridge3`'s analogue).** For the problem computed from `e` and an input passing the
check, a `D`-stable `K = C(x, w) ⊆ L` carries a realization whose integrand is `e`'s value, and an elementary
integral over `L` is one over `K` (`L ⊇ K` by the `rᵢ`, algebraic over `K`, then the steps). -/
theorem bridgeM (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1) (e : Expr)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) → HasElementaryIntegralAnyConstants K R.gVal) := by
  have hs' := hs
  simp only [checkSrcM, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hs'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, halen⟩, hall⟩, hm2⟩, hCn⟩, hClow⟩, hden⟩, hnum⟩, -⟩ := hs'
  have hCv : inp.C = curveM p ex := by
    cases h : inp.C
    rw [h] at hCn hClow
    simp only at hCn hClow
    rw [hCn, hClow]
  obtain ⟨ev, hevD, hevx⟩ := exists_base X hX
  obtain ⟨r, θ, -, -, hradK, hr0, -, -, hf, -, -, hD⟩ := toXYm_def e p hp S X hdef
  have hrad := hradK ev hevx
  obtain ⟨hwT, hsrc⟩ := checkSrcM_eval p ex inp hs ev X hevx r θ hrad hD
  have hq0 := qM_ne_zero p ex ev X hevx
  have hw0 : ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0 ≠ 0 :=
    mul_ne_zero hq0 (Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hr0 i (Finset.mem_range.mp hi)))
  set m := mergeM p.n ex with hm
  set w := ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0 with hwdef
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C L := ⟨fun c => by
    change (algebraMap C L c)′ = algebraMap C L ((0 : Derivation ℤ C C) c)
    rw [hconst, Derivation.zero_apply, map_zero]⟩
  -- `w′` from `w^m = T(X)`
  have hne : (m : L) * w ^ (m - 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) (pow_ne_zero _ hw0)
  have hwd : (m : L) * w ^ (m - 1) * w′ = (ev (Frac.ofP (curveTM p ex)))′ := by
    have hd := congrArg (fun z => z′) hwT
    simp only [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    rw [← hd]; ring
  have hw'eq : w′ = ev ((Tower.base : Tower 0).D (GCRoute.lofP (curveTM p ex))) / ((m : L) * w ^ (m - 1)) := by
    rw [hevD, eq_div_iff hne, mul_comm]; exact hwd
  -- `K = C⟮X, w⟯`
  set K := IntermediateField.adjoin C ({X, w} : Set L) with hKdef
  have hXK : X ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hwK : w ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hevK : ∀ a, ev a ∈ K := ev_mem ev K.toSubfield (by rw [hevx]; exact hXK)
  have hw'K : w′ ∈ K := by
    rw [hw'eq]
    exact K.div_mem (hevK _) (K.mul_mem (by simp) (_root_.pow_mem hwK _))
  have hK : ∀ z ∈ K, z′ ∈ K := adjoin_deriv_mem _ (by
    rintro z (rfl | hz)
    · rw [hX]; exact K.one_mem
    · simp only [Set.mem_singleton_iff] at hz
      subst hz
      exact hw'K)
  let _ : Differential K := restrictDifferential K hK
  have : DifferentialAlgebra K L := differentialAlgebra_restrict_top K hK
  -- `L` is an elementary tower over `K`
  obtain ⟨TL⟩ := tower_of_subterms S X e hgen hdef K hXK
  -- the realization in `K`
  let xK : K := ⟨X, hXK⟩
  let wK : K := ⟨w, hwK⟩
  have hcoe : ∀ q : ℚ[X], ((q.eval₂ (algebraMap ℚ K) xK : K) : L) = q.eval₂ (algebraMap ℚ L) X :=
    fun q => by
      have h := Polynomial.hom_eval₂ q (algebraMap ℚ K) (algebraMap K L) xK
      rw [show (algebraMap K L).comp (algebraMap ℚ K) = algebraMap ℚ L from RingHom.ext_rat _ _] at h
      exact h
  have hwT' : wK ^ m = (τ (curveTM p ex)).eval₂ (algebraMap ℚ K) xK := Subtype.ext (by
    rw [IntermediateField.coe_pow, hcoe]
    exact hwT.trans (GCRoute.ev_ofP ev hevx _))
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
        show (curveM p ex).toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) xK) wK = 0
        rw [show curveM p ex = ⟨m, (-curveTM p ex) :: List.replicate (m - 1) 0⟩ from rfl,
          Hlp.toPoly_curve _ (by omega), Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, hwT', sub_self]
      const := fun c' => Subtype.ext (by
        change (algebraMap C L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK }
  have hgv : ((R.gVal : K) : L) = (∑ j ∈ Finset.range inp.num.length,
      ev (Frac.ofP (inp.num.getD j 0)) * w ^ j) / ev (Frac.ofP inp.den) := by
    show ((((∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) / R.vx inp.den : K)) : L) = _
    rw [IntermediateField.coe_div]
    congr 1
    · show algebraMap K L (∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, AlgReal.vx]
      show ((_ : K) : L) * ((wK : K) : L) ^ i = _
      rw [hcoe, ← GCRoute.ev_ofP ev hevx]
    · rw [AlgReal.vx, hcoe, ← GCRoute.ev_ofP ev hevx]
  have hval : ((R.gVal : K) : L) = e.eval S X := by
    rw [hgv, ← hf, hsrc]
  refine ⟨K, hK, R, hval, fun h => ?_⟩
  apply anyConstants_of_tower TL
  rw [show algebraMap K L R.gVal = e.eval S X from hval]
  exact h

/-- **C7b-S6 (any run sound in every realization reads as an answer about `e`).** C7a's `Reads`, unchanged. -/
theorem readsM_of_sound (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) (r : AlgResult2 inp)
    (hr : ∀ (Ck L' : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L'] [Differential L'] [Algebra Ck L']
      [CharZero L'] (R : AlgReal inp Ck L'), r.Holds R) :
    Risch.C7a.Reads C S X e r := by
  obtain ⟨K, hK, R, hval, hdesc⟩ := bridgeM C hconst hC S X hX e hgen hdef p hp ex inp hs
  let _ : Differential K := restrictDifferential K hK
  cases r with
  | integral a => exact ⟨⟨K, hK, R, hval⟩, hr⟩
  | notElementary =>
    intro h
    exact hr C K R (hdesc h)
  | refused why => trivial

/-- **C7b-S7 (the transfer theorem, several radicals).** The run's answer on the checked input is an answer about
`e`. -/
theorem integrateMC_readsM (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) :
    Risch.C7a.Reads C S X e (Risch.GC.C6c7.integrateMC inp) := by
  exact readsM_of_sound C e hconst hC S X hX hgen hdef p hp ex inp hs (Risch.GC.C6c7.integrateMC inp)
    fun Ck L' _ _ _ _ _ _ _ R => Risch.GC.C6c7.completeOn_MC.sound inp Ck L' R

end Statements

end Risch.C7b

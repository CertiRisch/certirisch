import Risch.Route.Run2Sound
import Risch.G0K.Exists

/-!
# ADR 0017, T2: the G0K route

* **N2** `g0k_bridge`: with G0K's parametrization and source checks on the routed input, E2E's
  hypotheses give a `D`-stable `K = C(x, y) ⊆ L` and a realization of the G0K input in `K` whose
  source integrand is `e`'s value. K4's shape (`hyp_bridge`: the realization in `C⟮X, y⟯`) with
  K2's parametrization (`exists_param_hom`, here over `ℚ(√d)`), the constants `ℚ(√d)` embedded in
  `C` by `σ` (`IsAlgClosed.lift`), and `x ↦ X` on `C(x)` (`X` is transcendental over `C`).
* **N6** `routeExpr2_g0k` (provenance), and N5 / N5′ on the `g0k` route.
* **N7** `routed_model_g0k`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt Polynomial
open scoped Differential

/-! ## The parametrization map over `K` (K2's `exists_param_hom`, over `K`) -/

section ParamK

variable {F : Type} [Field F] [DecidableEq F] [CharZero F]

/-- **The base map over `K`.** For a checked parametrization, a ring hom `ev` out of `K(x)` and a
radical value `y` (`yⁿ = ev a`) give a ring hom `g` out of `K(t)` with `X(t) ↦ ev x`, `Y(t) ↦ y`,
`t ↦ Σ ev(cᵢ)·yⁱ`, agreeing with `ev` on `K`. -/
theorem exists_paramK_hom {inp : G0KInput F} {w : G0KWitness F} (hc : checkParamK inp w = true)
    {M : Type u} [Field M] (ev : RatFunc F →+* M) (y : M)
    (hy : y ^ inp.n = ev (toRK (ofQ inp.a))) :
    ∃ g : RatFunc F →+* M, g (toRK w.X) = ev RatFunc.X ∧ g (toRK w.Y) = y ∧
      g RatFunc.X = coordVal ev (inp.coord.map toRK) y ∧
      ∀ c, g (RatFunc.C c) = ev (RatFunc.C c) := by
  obtain ⟨hu, h⟩ := checkParamK_isParam hc
  let _ := Fact.mk h.irreducible
  have hyev : (X ^ inp.n - C (toRK (ofQ inp.a)) : (RatFunc F)[X]).eval₂ ev y = 0 := by
    simp [hy]
  let χ := AdjoinRoot.lift ev y hyev
  refine ⟨χ.comp h.equiv.symm.toRingHom, ?_, ?_, ?_, ?_⟩
  · show χ (h.equiv.symm (toRK w.X)) = ev RatFunc.X
    rw [(RingEquiv.symm_apply_eq _).mpr (by rw [h.equiv_of, substRF_X]), AdjoinRoot.lift_of]
  · show χ (h.equiv.symm (toRK w.Y)) = y
    rw [(RingEquiv.symm_apply_eq _).mpr h.equiv_root.symm, AdjoinRoot.lift_root]
  · show χ (h.equiv.symm RatFunc.X) = _
    rw [(RingEquiv.symm_apply_eq _).mpr h.equiv_coord.symm, coordVal_map, AdjoinRoot.lift_root]
    congr 1
    ext z; simp [χ]
  · intro c
    show χ (h.equiv.symm (RatFunc.C c)) = _
    rw [(RingEquiv.symm_apply_eq _).mpr (by rw [h.equiv_of, substRF_C]), AdjoinRoot.lift_of]

/-- `ρS σ ∘ ofQ = iota` (ADR 0015's `rhoS_ofQ`, the review's proof, for constants in any
universe). -/
theorem rhoS_ofQ_univ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (σ : F →+* C)
    (g : Lvl 0) : ρS C σ (ofQ g) = iota g := by
  have key : (ratFuncMap σ).comp (ratFuncMap (algebraMap ℚ F)) =
      (RatFunc.liftRingHom ((algebraMap C[X] (RatFunc C)).comp
        (Polynomial.mapRingHom (algebraMap ℚ C))) (fun p hp => by
          simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.coe_comp,
            Function.comp_apply, coe_mapRingHom] at hp ⊢
          rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective C)]
          exact (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr hp)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
    apply Polynomial.ringHom_ext
    · intro a
      rw [← RingHom.comp_apply _ Polynomial.C, ← RingHom.comp_apply _ Polynomial.C]
      exact RingHom.congr_fun (Subsingleton.elim _ _) a
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, ratFuncMap_X]
      conv_rhs => rw [← RatFunc.algebraMap_X, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) X),
        ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), RatFunc.liftRingHom_apply_div]
      simp
  have := RingHom.congr_fun key (toR0 g)
  simpa [ρS, toRK_ofQ, iota] using this

end ParamK

/-! ## `x ↦ X` on `C(x)` -/

section Psi

variable {C M : Type u} [Field C] [IsAlgClosed C] [Field M] [Differential M] [Algebra C M]

/-- With constants `C` (algebraically closed), `X′ = 1` makes `X` transcendental over `C`. -/
theorem transcendental_of_deriv_eq_one (hconst : ∀ c : C, (algebraMap C M c)′ = 0) {X : M}
    (hX : X′ = 1) : Transcendental C X := by
  intro halg
  have hint : IsIntegral C X := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C X hdeg
  rw [← hc, hconst] at hX
  exact zero_ne_one hX

/-- `C(x) → M`, `x ↦ X`, for `X` transcendental over `C`. -/
noncomputable def psiAt (X : M) (htr : Transcendental C X) : RatFunc C →+* M :=
  RatFunc.liftRingHom (Polynomial.aeval X).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact fun h => htr ⟨_, hp, h⟩

lemma psiAt_algebraMap (X : M) (htr : Transcendental C X) (p : C[X]) :
    psiAt X htr (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval X p := by
  rw [psiAt, ← div_one (algebraMap C[X] (RatFunc C) p), ← map_one (algebraMap C[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma psiAt_X (X : M) (htr : Transcendental C X) : psiAt X htr RatFunc.X = X := by
  rw [← RatFunc.algebraMap_X, psiAt_algebraMap, aeval_X]

lemma psiAt_C (X : M) (htr : Transcendental C X) (c : C) :
    psiAt X htr (RatFunc.C c) = algebraMap C M c := by
  rw [← RatFunc.algebraMap_C, psiAt_algebraMap, aeval_C]

end Psi

/-! ## N2 -/

section N2

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N2 (the G0K bridge; K4's pattern).** With G0K's parametrization and source checks on the
routed input (v2: `checkParamK` added; review M-1: with an empty coordinate `checkSrcK` passes but
`OrigRealizationK.coord` admits no realization), E2E's hypotheses give a `D`-stable `K = C(x, y) ⊆ L`, a realization of the G0K input in `K` (for an
embedding of `ℚ(√d)` into `C`) whose source integrand is `e`'s value. -/
theorem g0k_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (hc : checkParamK (p.toG0K o.s) o.w = true)
    (hsrc : checkSrcK (p.toG0K o.s) o.w = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK (p.toG0K o.s) C K,
        ((R.srcVal (p.toG0K o.s).src.f : K) : L) = e.eval S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨y, θ, hradK, hy0, -, -, hf, -, -⟩ := toXY_sound e p hp S X hdef
  obtain ⟨ev, hevD, hevx⟩ := exists_base X hX
  have hrad' : y ^ p.n = ev p.a := hradK ev (by rw [hk]; exact hevx)
  have hn : 1 ≤ p.n := (checkParamK_iff.mp hc).1
  -- the constants `ℚ(√d)` in `C`, and `x ↦ X` on `C(x)`
  let σ : QF o.d →+* C := (IsAlgClosed.lift : QF o.d →ₐ[ℚ] C).toRingHom
  have htr : Transcendental C X := transcendental_of_deriv_eq_one hconst hX
  set ψ := psiAt X htr with hψ
  have hψX : ψ RatFunc.X = X := psiAt_X X htr
  have hψC : ∀ c, ψ (RatFunc.C c) = algebraMap C L c := psiAt_C X htr
  have hrad2 : y ^ p.n = ψ (iota p.a) :=
    hradK (ψ.comp iota) (by rw [hk]; show ψ (iota (Lvl.x 0)) = X; rw [iota_x, hψX])
  let ev' : RatFunc (QF o.d) →+* L := ψ.comp (ratFuncMap σ)
  have hev'a : ev' (toRK (ofQ p.a)) = ψ (iota p.a) := by
    rw [← rhoS_ofQ_univ C σ p.a]; rfl
  have hev'X : ev' RatFunc.X = X := by simp [ev', ratFuncMap_X, hψX]
  obtain ⟨g, hgX, hgY, hgt, hgC⟩ :=
    exists_paramK_hom (inp := p.toG0K o.s) hc ev' y (hrad2.trans hev'a.symm)
  -- `K = C⟮X, y⟯` is `D`-stable
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C L := ⟨fun c => by
    change (algebraMap C L c)′ = algebraMap C L ((0 : Derivation ℤ C C) c)
    rw [hconst, Derivation.zero_apply, map_zero]⟩
  set K := IntermediateField.adjoin C ({X, y} : Set L) with hKdef
  have hXK : X ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hyK : y ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hevK : ∀ a, ev a ∈ K := ev_mem ev K.toSubfield (by rw [hevx]; exact hXK)
  have hea0 : ev p.a ≠ 0 := by rw [← hrad']; exact pow_ne_zero _ hy0
  have hy' : y′ = ev (Tower.base.D p.a) * y / (p.n * ev p.a) := by
    have hd := congrArg (fun z => z′) hrad'
    change (y ^ p.n)′ = (ev p.a)′ at hd
    rw [Derivation.leibniz_pow, ← hevD, nsmul_eq_mul, smul_eq_mul] at hd
    have hpow : y ^ p.n = y ^ (p.n - 1) * y := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hn0 : (p.n : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff (mul_ne_zero hn0 hea0), ← hrad', hpow, ← hd]
    ring
  have hK : ∀ z ∈ K, z′ ∈ K := adjoin_deriv_mem _ (by
    rintro z (rfl | hz)
    · rw [hX]; exact K.one_mem
    · simp only [Set.mem_singleton_iff] at hz
      subst hz
      rw [hy']
      exact K.div_mem (K.mul_mem (hevK _) hyK)
        (K.mul_mem (K.natCast_mem _) (hevK _)))
  let _ : Differential K := restrictDifferential K hK
  -- the maps land in `K`
  have hψK : ∀ z, ψ z ∈ K := by
    have h := subfield_eq_top_of_C_X (K.toSubfield.comap ψ)
      (fun c => by
        show ψ (RatFunc.C c) ∈ K
        rw [hψC]; exact K.algebraMap_mem c)
      (by show ψ RatFunc.X ∈ K; rw [hψX]; exact hXK)
    intro z
    have : z ∈ K.toSubfield.comap ψ := h ▸ Subfield.mem_top z
    exact this
  have hev'K : ∀ z, ev' z ∈ K := fun z => hψK _
  have hgK : ∀ z, g z ∈ K := by
    have h := subfield_eq_top_of_C_X (K.toSubfield.comap g)
      (fun c => by show g (RatFunc.C c) ∈ K; rw [hgC]; exact hev'K _)
      (by
        show g RatFunc.X ∈ K
        rw [hgt, coordVal]
        refine list_sum_mem fun z hz => ?_
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hz
        exact K.mul_mem (hev'K _) (pow_mem hyK _))
    intro z
    have : z ∈ K.toSubfield.comap g := h ▸ Subfield.mem_top z
    exact this
  -- the realization in `K`
  let ρK : LvlK (QF o.d) 0 →+* K := (g.comp toRK).codRestrict K (fun z => hgK _)
  let evK : LvlK (QF o.d) 0 →+* K := (ev'.comp toRK).codRestrict K (fun z => hev'K _)
  let yK : K := ⟨y, hyK⟩
  have hρK : ∀ z, ((ρK z : K) : L) = g (toRK z) := fun _ => rfl
  have hevK' : ∀ z, ((evK z : K) : L) = ev' (toRK z) := fun _ => rfl
  have hevKx : ((evK (LvlK.x 0) : K) : L) = X := by rw [hevK', toRK_x, hev'X]
  have hgenK : IntermediateField.adjoin C (Set.range ρK) = ⊤ := by
    apply top_le_iff.mp
    intro z _
    have hz : (z : L) ∈ IntermediateField.map K.val (IntermediateField.adjoin C (Set.range ρK)) := by
      rw [IntermediateField.adjoin_map]
      have hsub : K ≤ IntermediateField.adjoin C (K.val '' Set.range ρK) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro w (rfl | hw)
        · exact IntermediateField.subset_adjoin C _
            ⟨ρK o.w.X, ⟨_, rfl⟩, by simp [hρK, hgX, hev'X]⟩
        · simp only [Set.mem_singleton_iff] at hw; subst hw
          exact IntermediateField.subset_adjoin C _ ⟨ρK o.w.Y, ⟨_, rfl⟩, by simp [hρK, hgY]⟩
      exact hsub z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw
  let R : OrigRealizationK (p.toG0K o.s) C K :=
    { ρ := ρK
      ev := evK
      y := yK
      x_deriv := Subtype.ext (by
        change ((evK (LvlK.x 0) : K) : L)′ = 1
        rw [hevKx, hX])
      rad := Subtype.ext (by
        change y ^ p.n = ev' (toRK (ofQ p.a))
        rw [hev'a]; exact hrad2)
      coord := Subtype.ext (by
        change g (toRK (LvlK.x 0)) = K.val (List.sum _)
        rw [toRK_x, hgt, coordVal_toRK, map_list_sum, List.map_map]
        rfl)
      agree := fun c => Subtype.ext (by
        change g (toRK (LvlK.const c)) = ev' (toRK (LvlK.const c))
        rw [toRK_const, hgC])
      const := fun c' => Subtype.ext (by
        change (algebraMap C L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK }
  have htk : toTK o.w p.src.f = some o.s.f := by
    simp only [checkSrcK, Bool.and_eq_true, decide_eq_true_eq] at hsrc
    exact hsrc.2
  have hnog : ∀ g, ¬ p.src.f.Mentions g := hasGen_false_mentions _ (toTK_hasGen htk)
  refine ⟨K, hK, R, ?_⟩
  have h1 := eval_map K.val.toRingHom (evK (LvlK.x 0)) yK (fun _ => 0) p.src.f
  calc ((R.srcVal (p.toG0K o.s).src.f : K) : L)
      = K.val.toRingHom (p.src.f.eval (evK (LvlK.x 0)) yK (fun _ => 0)) := rfl
    _ = p.src.f.eval (K.val.toRingHom (evK (LvlK.x 0))) (K.val.toRingHom yK)
          (fun _ => K.val.toRingHom 0) := h1.symm
    _ = p.src.f.eval X y θ := by
        rw [show K.val.toRingHom (evK (LvlK.x 0)) = X from hevKx]
        exact eval_congr (k := 0) (fun g hg => absurd hg (Nat.not_lt_zero _)) _
          (fun g hg => absurd hg (hnog g))
    _ = e.eval S X := hf

end N2

/-! ## N6 (provenance, G0K) -/

/-- **N6 (provenance, rule 9c).** A G0K answer is `rischG0K` on `toXY e`'s problem with the
producer's offer for that problem, after ADR 0014's run gave the report back; it is not a
refusal. -/
theorem routeExpr2_g0k (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer) (r : G0KResult (p.toG0K o.s))
    (h : routeExpr2 pr pr2 e = .g0k p hp hk o r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ pr2.g0k p = some o ∧
      r = rischG0K (fun _ => some o.w) (p.toG0K o.s) ∧ ∀ why, r ≠ .refused why := by
  unfold routeExpr2 at h
  split at h
  next r₀ hr₀ =>
    simp only at h
    repeat' (first
      | (cases h; done)
      | (simp at h; done)
      | split at h)
    all_goals
      cases h
      rename_i hne
      exact ⟨⟨r₀, hr₀, by assumption⟩, by assumption, rfl, hne⟩
  next r₀ hr₀ => cases h

/-- An `integral` answer of `rischG0K` carries the producer's witness. -/
theorem rischG0K_integral_witness {F : Type} [Field F] [DecidableEq F] [CharZero F]
    (prod : G0KInput F → Option (G0KWitness F)) (inp : G0KInput F) {w : G0KWitness F}
    {hc : checkParamK inp w = true} {hs : checkSrcK inp w = true} {ic : IntegralCert F}
    {hi : checkIntegral (show Frac F from gOfK inp w).1 ic = true}
    (h : rischG0K prod inp = .integral w hc hs ic hi) : prod inp = some w := by
  unfold rischG0K at h
  split at h
  · cases h
  · rename_i w' hw'
    split_ifs at h
    split at h
    · cases h
    · split_ifs at h
      cases h
      exact hw'

/-! ## N5 and N5′ on the `g0k` route -/

section N5

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N5 (the `g0k` route).** Through N2 (`g0k_bridge`, the realization exists) and ADR 0012's K1
(`rischG0K_sound`, every realization). -/
theorem routeExpr2_holds_g0k (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (r : G0KResult (p.toG0K o.s))
    (h : routeExpr2 pr pr2 e = .g0k p hp hk o r) :
    (Routed2.g0k p hp hk o r).Holds C S X := by
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_g0k pr pr2 e p hp hk o r h
  have hsound : ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∀ R : OrigRealizationK (p.toG0K o.s) C K, r.Holds R := by
    intro K hK
    let _ : Differential K := restrictDifferential K hK
    intro R
    have := rischG0K_sound (fun _ => some o.w) (p.toG0K o.s) R
    rwa [← hrc] at this
  rcases r with ⟨w, hc, hs, ic, hi⟩ | why
  · have hw : o.w = w := Option.some.inj (rischG0K_integral_witness _ _ hrc.symm)
    subst hw
    obtain ⟨K, hK, R, hval⟩ := g0k_bridge hp hk o hc hs hconst hC S X hX hgen hdef
    exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
  · trivial

/-- **N5′ (the `g0k` route).** A routed G0K `integral` gives an elementary integral of `e`'s
value, over `L` with any constants (ADR 0012's K1′ in `K`, then `lf_val` to `L`). -/
theorem routeExpr2_integral_g0k (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (r : G0KResult (p.toG0K o.s))
    (h : routeExpr2 pr pr2 e = .g0k p hp hk o r)
    (hv : (Routed2.g0k p hp hk o r).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hH := routeExpr2_holds_g0k pr pr2 e hconst hC S X hX hgen hdef p hp hk o r h
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_g0k pr pr2 e p hp hk o r h
  rcases r with ⟨w, hc, hs, ic, hi⟩ | why
  · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
    let _ : Differential K := restrictDifferential K hK
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
    have hK' := rischG0K_hasElementaryIntegral (fun _ => some o.w) (p.toG0K o.s) R hrc.symm
    have hlf := lf_val K hK (liouville hK')
    rw [← hval]
    exact (hasElementaryIntegral_of_liouville hlf).anyConstants
  · simp [Routed2.verdict] at hv

end N5

end Risch.Route

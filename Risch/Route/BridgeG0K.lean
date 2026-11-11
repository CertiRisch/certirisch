import Risch.Route.Run2Sound
import Risch.G0K.Exists
import Risch.Structure.CC.Step
import Risch.Route.Model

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

/-! ## N7: helpers -/

section N7Helpers

/-- A rational function of `x` with no `exp`/`log` (`toLvl0` with no atoms) is defined at `X`,
with the value of any ring hom reading `x` as `X`. -/
theorem plain_defined {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)
    (ev : Lvl 0 →+* L) (hx : ev (Lvl.x 0) = X) :
    ∀ (a : Expr) (av : Lvl 0), toLvl0 (some (Lvl.x 0)) (fun _ => none) a = some av →
      a.Defined S X ∧ a.eval S X = ev av := by
  intro a
  induction a with
  | x =>
    intro av h; unfold toLvl0 at h; simp only [Option.orElse] at h; cases h
    exact ⟨trivial, hx.symm⟩
  | rat q =>
    intro av h; unfold toLvl0 at h; simp only [Option.orElse] at h; cases h
    exact ⟨trivial, by simp [Expr.eval]⟩
  | add a b iha ihb =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    obtain ⟨d1, e1⟩ := iha va ha
    obtain ⟨d2, e2⟩ := ihb vb hb
    exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
  | mul a b iha ihb =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    obtain ⟨d1, e1⟩ := iha va ha
    obtain ⟨d2, e2⟩ := ihb vb hb
    exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
  | neg a iha =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    obtain ⟨d1, e1⟩ := iha va ha
    exact ⟨d1, by simp [Expr.eval, e1]⟩
  | inv a iha =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, h⟩ := h
    split_ifs at h with h0
    simp only [pure, Option.some.injEq] at h; subst h
    obtain ⟨d1, e1⟩ := iha va ha
    exact ⟨⟨d1, by rw [e1]; exact (map_ne_zero ev).mpr h0⟩, by simp [Expr.eval, e1, map_inv₀]⟩
  | zpow a k iha =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, h⟩ := h
    split_ifs at h with h0
    simp only [pure, Option.some.injEq] at h; subst h
    obtain ⟨d1, e1⟩ := iha va ha
    refine ⟨⟨d1, fun hk => by rw [e1]; exact (map_ne_zero ev).mpr fun hv => h0 ⟨hk, hv⟩⟩, ?_⟩
    simp [Expr.eval, e1, map_zpow₀]
  | exp a _ => intro av h; unfold toLvl0 at h; cases h
  | log a _ => intro av h; unfold toLvl0 at h; cases h

variable {F : Type} [Field F] [DecidableEq F] [CharZero F]

/-- `ofQ` as a ring hom `ℚ(x) → K(x)`. -/
noncomputable def ofQHom : Lvl 0 →+* LvlK F 0 :=
  (Frac.toRFEquiv (K := F)).symm.toRingHom.comp ((ratFuncMap (algebraMap ℚ F)).comp toR0)

lemma toRK_ofQHom (g : Lvl 0) : toRK (ofQHom (F := F) g) = toRK (ofQ g : LvlK F 0) := by
  rw [toRK_ofQ]
  change Frac.toRFEquiv (Frac.toRFEquiv.symm _) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

lemma ofQHom_apply (g : Lvl 0) : ofQHom (F := F) g = ofQ g := toRK_injective (toRK_ofQHom g)

lemma ofQHom_x : ofQHom (F := F) (Lvl.x 0) = LvlK.x 0 := by
  apply toRK_injective
  rw [toRK_ofQHom, toRK_ofQ, toR0_x, ratFuncMap_X, toRK_x]

/-- A ring hom out of `K(x)` lands in every subfield containing the images of `K` and `x`. -/
theorem lvlK_mem {M : Type u} [Field M] (ρ : LvlK F 0 →+* M) (Fs : Subfield M)
    (hc : ∀ c, ρ (LvlK.const c) ∈ Fs) (hx : ρ (LvlK.x 0) ∈ Fs) (g : LvlK F 0) : ρ g ∈ Fs := by
  have h := Frac.subfield_eq_top (Fs.comap ρ) hc hx
  have : g ∈ Fs.comap ρ := h ▸ Subfield.mem_top g
  exact this

/-- With `n ≥ 2`, a parametrization's `Y(t)` is not constant (`Xⁿ − A` is irreducible over
`k(x)`, and a constant `Y` would be a root). -/
theorem IsParam.v_nonconst {k : Type*} [Field k] {n : ℕ} {A : RatFunc k} {cs : List (RatFunc k)}
    {u v : RatFunc k} {hu : ¬∃ c, u = RatFunc.C c} (h : IsParam n A cs u v hu) (hn : 2 ≤ n) :
    ¬∃ c, v = RatFunc.C c := by
  rintro ⟨c, rfl⟩
  have hA : A = RatFunc.C (c ^ n) := by
    apply (substRF u hu).toRingHom.injective
    change substRF u hu A = substRF u hu (RatFunc.C (c ^ n))
    rw [substRF_C, ← h.hrad, map_pow]
  have hirr := h.irreducible
  rw [hA] at hirr
  have hroot : (X ^ n - C (RatFunc.C (c ^ n)) : (RatFunc k)[X]).IsRoot (RatFunc.C c) := by
    simp [map_pow]
  have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
  rw [Polynomial.degree_X_pow_sub_C (by omega)] at hdeg
  have : n = 1 := by exact_mod_cast hdeg
  omega

/-- In `C(s)` with a scaled `d/ds`, the logarithmic derivative of a non-constant `Aⁿ` is not a
derivative (`cc_base`: the residue argument). -/
theorem not_deriv_logDeriv_scaled {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (W : RatFunc C) (hW : W ≠ 0) (A : RatFunc C) (hA : ¬∃ c, A = RatFunc.C c) (n : ℕ)
    (hn : 1 ≤ n) :
    letI : Differential (RatFunc C) := ⟨ratDerivation⟩
    ∀ v : Scaled (RatFunc C) W, v′ ≠ Differential.logDeriv (Scaled.of (A ^ n)) := by
  let _ : Differential (RatFunc C) := ⟨ratDerivation⟩
  have hd : ∀ z : RatFunc C, z′ = ratDeriv z := fun _ => rfl
  intro v hv
  rw [Scaled.logDeriv_of] at hv
  have h1 : W * v.val′ = W * Differential.logDeriv (A ^ n) := congrArg Scaled.val hv
  have h2 : ratDeriv v.val = ratDeriv (A ^ n) / A ^ n := by
    have := mul_left_cancel₀ hW h1
    rw [hd] at this; rw [this, Differential.logDeriv, hd]
  have hA0 : A ≠ 0 := fun h0 => hA ⟨0, by rw [h0, map_zero]⟩
  let _ : Differential C := ⟨0⟩
  have hmd : ∀ z : RatFunc C,
      monomialDerivation (algebraMap C[X] (RatFunc C) (Polynomial.C 1)) z = ratDeriv z := by
    intro z
    rw [Polynomial.C_1, map_one, monomialDerivation_apply, ← ratDeriv_eq_monomialDeriv]
  obtain ⟨hU, -⟩ := Risch.CC.cc_base (fun _ : Fin 1 => (1 : C))
    (LinearIndependent.of_subsingleton 0 one_ne_zero) (fun _ => A ^ n)
    (fun _ => pow_ne_zero _ hA0) v.val (by
      rw [hmd, hmd, Fin.sum_univ_one, map_one, one_mul]; exact h2)
  obtain ⟨c, -, hc⟩ := hU 0
  have hD : ratDeriv (A ^ n) = 0 := by
    rw [hc, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap, derivative_C,
      map_zero]
  have hD' : (n : RatFunc C) * A ^ (n - 1) * ratDeriv A = 0 := by
    have := Derivation.leibniz_pow (ratDerivation (K := C)) A n
    change ratDeriv (A ^ n) = _ at this
    rw [hD, nsmul_eq_mul, smul_eq_mul] at this
    have e : ratDerivation A = ratDeriv A := rfl
    rw [e] at this
    rw [mul_assoc]; exact this.symm
  have hn0 : (n : RatFunc C) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA' : ratDeriv A = 0 := by
    rcases mul_eq_zero.mp hD' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hn0
      · exact absurd (eq_zero_of_pow_eq_zero h) hA0
    · exact h
  obtain ⟨c', hc'⟩ := ratFunc_constants C A hA'
  exact hA ⟨c', hc'.symm⟩

end N7Helpers

/-! ## N7 -/

section N7

/-- N7 over any algebraically closed `C` of characteristic 0 (in `Type`). The model: K2's
`C(s)` with the scaled derivation (`exists_origRealizationK`'s), then `ℓ = log a` as a
primitive monomial over it (`MonomialExt`; no new constants: `aₓ/a` is not a derivative there,
`not_deriv_logDeriv_scaled`, since `Y(t)` is not constant, `IsParam.v_nonconst`), and the
exp/log structure from the one family `(ℓ/n, y)` (`ofFamilies`). -/
theorem routed_model_g0k_of (C : Type) [Field C] [IsAlgClosed C] [CharZero C] {e : Expr}
    {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (hc : checkParamK (p.toG0K o.s) o.w = true)
    (hs : checkSrcK (p.toG0K o.s) o.w = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : C, (algebraMap C L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  -- the routed problem, route `g0`
  unfold toXY at hp
  rcases hr : radicand e with _ | _ | ⟨a, n⟩
  · simp [hr] at hp
  · simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp
    have := (assemble_step0 hp).1; rw [this] at hk; cases hk
  simp only [hr, bind, Option.bind_some] at hp
  split_ifs at hp with h1 h2 h3
  rotate_left
  · simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, -, hp⟩ := hp
    have := (assemble_step0 hp).1; rw [this] at hk; cases hk
  · simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, -, hp⟩ := hp
    have := (assemble_step0 hp).1; rw [this] at hk; cases hk
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨av, hav, hp⟩ := hp
  have hlogS := log_mem_of_radicand hr
  obtain ⟨hnpos, hdvd, -, hex⟩ := radicand_spec hr
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, -, f, hf, rfl⟩ := hp
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hf
  set nodes := stepNodes e (radAtoms e a n) (some (.log a)) with hnodes
  set env := radAtoms e a n ++ nodes.zipIdx.map (fun q => (q.1, XYExpr.gen q.2)) with henv
  have hn2 : 2 ≤ n := by
    obtain ⟨s0, hs0, c0, hrc0, hden⟩ := hex
    have hd0 := (hdvd s0 hs0 c0 a hrc0 hden).2
    have := Nat.le_of_dvd hnpos hd0
    have := c0.den_nz
    omega
  have htk : toTK o.w f = some o.s.f := by
    simp only [checkSrcK, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.2
  -- K2's model `C(s)`, scaled
  let σ : QF o.d →+* C := (IsAlgClosed.lift : QF o.d →ₐ[ℚ] C).toRingHom
  obtain ⟨hn1, hrad, hcoord, hdeg⟩ := checkParamK_iff.mp hc
  have hX1 : 1 ≤ degXK o.w.X := hdeg ▸ hn1
  let _ : Differential (RatFunc C) := ⟨ratDerivation⟩
  have hd : ∀ z : RatFunc C, z′ = ratDeriv z := fun _ => rfl
  set W := ρS C σ ((TowerK.base : TowerK (QF o.d) 0).D o.w.X) with hWdef
  have hW : W ≠ 0 := by
    intro h0
    have h0' : ratDeriv (ρS C σ o.w.X) = 0 := by rw [← ρS_D]; exact h0
    obtain ⟨c, hc'⟩ := ratFunc_constants C _ h0'
    have h1 := natDegree_ratFuncMap σ (toRK o.w.X)
    change max (ρS C σ o.w.X).num.natDegree (ρS C σ o.w.X).denom.natDegree = _ at h1
    rw [← hc', RatFunc.num_C, RatFunc.denom_C, natDegree_C, natDegree_one, ← degXK_eq] at h1
    omega
  let L₀ := Scaled (RatFunc C) W⁻¹
  let φ : LvlK (QF o.d) 0 →+* L₀ := (Scaled.toS W⁻¹).comp (ρS C σ)
  let ev : LvlK (QF o.d) 0 →+* L₀ := φ.comp (substHomK o.w.X hX1)
  have hev : ∀ g, ev g = φ (substK o.w.X g) := fun _ => rfl
  have hevx : ev (LvlK.x 0) = φ o.w.X := by rw [hev, substK_x _ hX1]
  have hX₀' : (φ o.w.X)′ = 1 := by
    apply Scaled.val_injective
    change W⁻¹ * (ρS C σ o.w.X)′ = 1
    rw [hd, ← ρS_D, inv_mul_cancel₀ hW]
  have hy₀n : φ o.w.Y ^ n = ev (ofQ av) := by
    rw [← map_pow, hev]; exact congrArg φ hrad
  have hcoord₀ : φ (LvlK.x 0) = (o.s.coord.zipIdx.map fun q => ev q.1 * φ o.w.Y ^ q.2).sum := by
    have h := congrArg φ hcoord
    rw [evalCoordK, map_list_sum, List.map_map] at h
    rw [← h]
    congr 1
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply, map_mul, map_pow, hev]
  have hconst₀ : ∀ c : C, (algebraMap C L₀ c)′ = 0 := Scaled.const_of _ (fun c => by
    rw [hd, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap,
      derivative_C, map_zero])
  have hC₀ : ∀ z : L₀, z′ = 0 → z ∈ (algebraMap C L₀).range :=
    Scaled.constants_of (inv_ne_zero hW) (fun z hz => by
      obtain ⟨c, hc'⟩ := ratFunc_constants C z hz
      exact ⟨c, by rw [RatFunc.algebraMap_eq_C, hc']⟩)
  have hφc : ∀ c, φ (LvlK.const c) = algebraMap C L₀ (σ c) := by
    intro c
    change Scaled.of (ratFuncMap σ (toRK (LvlK.const c))) =
      Scaled.of (algebraMap C (RatFunc C) (σ c))
    rw [toRK_const, ratFuncMap_C, RatFunc.algebraMap_eq_C]
  have hevc : ∀ c, ev (LvlK.const c) = algebraMap C L₀ (σ c) := by
    intro c; rw [hev, substK_const _ hX1, hφc]
  -- `Y(t)` is not constant, so `aₓ/a` is not a derivative in `L₀`
  have hAnc : ¬∃ c, ρS C σ o.w.Y = RatFunc.C c := by
    obtain ⟨hu, hP⟩ := checkParamK_isParam hc
    obtain ⟨hu', hP'⟩ := IsParam.map σ hP
    exact IsParam.v_nonconst hP' hn2
  have hA0 : ρS C σ o.w.Y ≠ 0 := fun h0 => hAnc ⟨0, by rw [h0, map_zero]⟩
  have hy₀0 : φ o.w.Y ≠ 0 := by
    intro h0; apply hA0; exact congrArg Scaled.val h0
  set fl : L₀ := Differential.logDeriv (ev (ofQ av)) with hfl
  have hnd : ∀ v : L₀, v′ ≠ fl := by
    intro v
    rw [hfl, ← hy₀n]
    have : φ o.w.Y ^ n = Scaled.of (ρS C σ o.w.Y ^ n) := by
      rw [← Scaled.toS_apply, map_pow]; rfl
    rw [this]
    exact not_deriv_logDeriv_scaled W⁻¹ (inv_ne_zero hW) _ hAnc n hn1 v
  have hfl0 : fl ≠ 0 := fun h0 => hnd 0 (by rw [Derivation.map_zero, h0])
  have hfly : fl * φ o.w.Y = (n : L₀) * (φ o.w.Y)′ := by
    rw [hfl, ← hy₀n, Differential.logDeriv, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    have hpow : φ o.w.Y ^ n = φ o.w.Y ^ (n - 1) * φ o.w.Y := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
    have hp0 : φ o.w.Y ^ (n - 1) * φ o.w.Y ≠ 0 := mul_ne_zero (pow_ne_zero _ hy₀0) hy₀0
    rw [hpow, div_mul_eq_mul_div, div_eq_iff hp0]
    ring
  -- `L = L₀(ℓ)`, `ℓ′ = aₓ/a`
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap C L₀).injective
  have hnc : ModelNoNewConstants (Polynomial.C fl) := modelNoNewConstants_of_primitive fl hnd
  let L := MonomialExt L₀ (Polynomial.C fl)
  let ι : L₀ →+* L := algebraMap L₀ L
  have hιD : ∀ z, (ι z)′ = ι z′ := fun z => DifferentialAlgebra.deriv_algebraMap z
  have hιC : ∀ c : C, algebraMap C L c = ι (algebraMap C L₀ c) := fun c =>
    IsScalarTower.algebraMap_apply C L₀ L c
  let ℓ : L := MonomialExt.t
  have hℓ : ℓ′ = ι fl := MonomialExt.deriv_t_of_eq_C rfl
  have hconstL : ∀ c : C, (algebraMap C L c)′ = 0 := by
    intro c; rw [hιC, hιD, hconst₀, map_zero]
  have hCL : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range := by
    intro z hz
    obtain ⟨w, hw⟩ := hnc z hz
    have hw' : ι w = z := hw
    have hw0 : w′ = 0 := by
      apply ι.injective
      rw [← hιD, hw', hz, map_zero]
    obtain ⟨c, hc'⟩ := hC₀ w hw0
    exact ⟨c, by rw [hιC, hc', hw']⟩
  set X : L := ι (φ o.w.X) with hXdef
  set y : L := ι (φ o.w.Y) with hydef
  have hX1' : X′ = 1 := by rw [hXdef, hιD, hX₀', map_one]
  have hy0 : y ≠ 0 := (map_ne_zero ι).mpr hy₀0
  have hn0 : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- the exp/log structure: one family `(ℓ/n, y)`
  let θF : Fin 1 → L := fun _ => ℓ / n
  let ρF : Fin 1 → L := fun _ => y
  have hρF : ∀ j, ρF j ≠ 0 := fun _ => hy0
  have hθD : (ℓ / n)′ = ι fl / n := by
    rw [div_eq_mul_inv, Derivation.leibniz, show ((n : L)⁻¹)′ = 0 by
      rw [show ((n : L)⁻¹) = ((((n : ℚ))⁻¹ : ℚ) : L) by push_cast; rfl]
      exact derivation_ratCast _ _, smul_zero, zero_add, smul_eq_mul, hℓ, div_eq_mul_inv]
    ring
  have hDF : ∀ j, (ρF j)′ = (θF j)′ * ρF j := by
    intro j
    show y′ = (ℓ / n)′ * y
    rw [hθD, hydef, hιD]
    have h := congrArg ι hfly
    rw [map_mul, map_mul, map_natCast] at h
    rw [div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ hn0]
  have hw : ∀ k : Fin 1 → ℤ, (zcomb k θF)′ = 0 → k = 0 := by
    intro k hk0
    have hz : zcomb k θF = (k 0 : L) * (ℓ / n) := by
      simp [zcomb, θF]
    rw [hz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hθD,
      show ((k 0 : ℤ) : L)′ = 0 from deriv_intCast _, mul_zero, add_zero] at hk0
    funext j
    fin_cases j
    have hfl' : ι fl / n ≠ 0 := div_ne_zero ((map_ne_zero ι).mpr hfl0) hn0
    rcases mul_eq_zero.mp hk0 with h | h
    · have : k 0 = 0 := by exact_mod_cast h
      simpa using this
    · exact absurd h hfl'
  have hθi := zcomb_injective_of hw
  have hρi := zprod_injective_of hρF hDF hw
  let S : ExpLog L := ofFamilies θF ρF hρF hDF hθi hρi
  have hynP : y ^ n ∈ S.P := by
    have := ofFamilies_mem_P (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single 0 (n : ℤ))
    rwa [zprod_single, zpow_natCast] at this
  have hynLg : S.Lg (y ^ n) = (n : L) * θF 0 := by
    have := ofFamilies_Lg (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single 0 (n : ℤ))
    rwa [zcomb_single, zprod_single, zpow_natCast, Int.cast_natCast] at this
  have hKA : ∀ K : ℤ, (K : L) * θF 0 ∈ S.A ∧ S.E ((K : L) * θF 0) = y ^ K := fun K => by
    have h1 := ofFamilies_mem_A (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single 0 K)
    have h2 := ofFamilies_E (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single 0 K)
    rw [zcomb_single] at h1 h2
    rw [zprod_single] at h2
    exact ⟨h1, h2⟩
  have hnθ : (n : L) * θF 0 = ℓ := by
    show (n : L) * (ℓ / n) = ℓ
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn0]
  -- the maps into `L`
  let ρL : LvlK (QF o.d) 0 →+* L := ι.comp φ
  have hρX : ρL o.w.X = X := rfl
  have hρY : ρL o.w.Y = y := rfl
  let evQ : Lvl 0 →+* L := ι.comp (ev.comp ofQHom)
  have hevQx : evQ (Lvl.x 0) = X := by
    change ι (ev (ofQHom (Lvl.x 0))) = X
    rw [ofQHom_x, hevx]
  have hevQa : evQ av = y ^ n := by
    change ι (ev (ofQHom av)) = y ^ n
    rw [ofQHom_apply, ← hy₀n, map_pow]
  obtain ⟨haD, hav'⟩ := plain_defined S X evQ hevQx a av hav
  have hay : a.eval S X = y ^ n := by rw [hav', hevQa]
  -- every subterm reached by the translation: defined, with the realization's value
  have hchild : ∀ (t t' : Expr), t' ∈ t.children → sizeOf t' < sizeOf t := by
    intro t t' h; cases t <;> simp [Expr.children] at h <;> (try rcases h with rfl | rfl) <;>
      simp <;> omega
  have claim : ∀ (N : ℕ) (t : Expr), sizeOf t < N → t ∈ e.subterms → ∀ v w,
      tr env t = some v → toTK o.w v = some w → t.Defined S X ∧ t.eval S X = ρL w := by
    intro N
    induction N with
    | zero => intro t h; omega
    | succ N ih =>
      intro t hsz ht v w htr htoT
      have ihc : ∀ t' ∈ t.children, ∀ v w, tr env t' = some v → toTK o.w v = some w →
          t'.Defined S X ∧ t'.eval S X = ρL w := fun t' h' =>
        ih t' (by have := hchild t t' h'; omega)
          (ExprSub.mem_trans ht (ExprSub.child_mem h'))
      unfold tr at htr
      split at htr
      · next v' hv' =>
        cases htr
        rcases List.mem_append.mp (lookup_mem hv') with hm | hm
        · -- a radical atom
          obtain ⟨t', -, cc, hrc, hq⟩ := mem_radAtoms hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
          have ht' := radNode?_eq hrc
          subst ht'
          have hdv : cc.den ∣ n := by
            by_cases h1' : cc.den = 1
            · rw [h1']; exact one_dvd _
            · exact (hdvd _ ht cc a hrc h1').2
          have hK : (((cc * n).num : ℤ) : L) = (cc : L) * n := by
            have := congrArg (fun r : ℚ => (r : L)) (num_mul_of_den_dvd hdv); push_cast at this
            exact this
          have harg : (Expr.mul (.rat cc) (.log a)).eval S X =
              (((cc * n).num : ℤ) : L) * θF 0 := by
            simp only [Expr.eval]; rw [hay, hynLg, hK]; ring
          obtain ⟨hKA', hKE⟩ := hKA (cc * n).num
          refine ⟨⟨⟨trivial, haD, hay ▸ hynP⟩, harg ▸ hKA'⟩, ?_⟩
          show S.E ((Expr.mul (.rat cc) (.log a)).eval S X) = ρL w
          rw [harg, hKE, ← toTK_eval ρL hρX hρY (fun _ => 0) htoT, zpowXY_eval]; rfl
        · -- a step node: a generator, which `toTK` refuses
          obtain ⟨⟨t', l⟩, -, hq⟩ := List.mem_map.mp hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
          cases htoT
      · next hnone =>
        cases t with
        | x => cases htr; cases htoT; exact ⟨trivial, hρX.symm⟩
        | rat q => cases htr; cases htoT; simp [Expr.eval, Expr.Defined]
        | add a1 a2 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', v2, h2', rfl⟩ := htr
          simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          obtain ⟨d2, e2⟩ := ihc a2 (by simp [Expr.children]) v2 w2 h2' hw2
          exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
        | mul a1 a2 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', v2, h2', rfl⟩ := htr
          simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          obtain ⟨d2, e2⟩ := ihc a2 (by simp [Expr.children]) v2 w2 h2' hw2
          exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
        | neg a1 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          exact ⟨d1, by simp [Expr.eval, e1]⟩
        | inv a1 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at htoT
          obtain ⟨w1, hw1, htoT⟩ := htoT
          split_ifs at htoT with h0
          cases htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          refine ⟨⟨d1, ?_⟩, by simp [Expr.eval, e1, map_inv₀]⟩
          rw [e1]; exact (map_ne_zero ρL).mpr h0
        | zpow a1 k =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          unfold zpowXY at htoT
          split_ifs at htoT with hk0
          · simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at htoT
            obtain ⟨w1, hw1, rfl⟩ := htoT
            obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
            refine ⟨⟨d1, fun h => absurd h (by omega)⟩, ?_⟩
            simp only [Expr.eval, e1, map_pow]
            rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
          · simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at htoT
            obtain ⟨wp, hwp, htoT⟩ := htoT
            simp only [Option.some.injEq] at hwp
            obtain ⟨w1, hw1, rfl⟩ := hwp
            split_ifs at htoT with h0
            cases htoT
            obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
            have hw10 : w1 ≠ 0 := fun h => h0 (by rw [h, zero_pow (by omega)])
            refine ⟨⟨d1, fun _ => by rw [e1]; exact (map_ne_zero ρL).mpr hw10⟩, ?_⟩
            simp only [Expr.eval, e1, map_inv₀, map_pow]
            rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
        | exp a1 => cases htr
        | log a1 => cases htr
  obtain ⟨hdef, -⟩ := claim (sizeOf e + 1) e (by omega) (ExprSub.mem_self e) f o.s.f hf htk
  -- generation
  have : CharZero L := inferInstanceAs (CharZero (MonomialExt L₀ (Polynomial.C fl)))
  set Fd := IntermediateField.adjoin C (insert X {z | ∃ t ∈ e.subterms, z = t.eval S X})
  have hsubF : ∀ z ∈ subField S X e, z ∈ Fd := by
    intro z hz
    have hle : subField S X e ≤ Fd.toSubfield := by
      unfold subField
      rw [Subfield.closure_le]
      rintro w (rfl | hw')
      · exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ hw')
    exact hle hz
  have hXF : X ∈ Fd := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hyF : y ∈ Fd := by
    obtain ⟨-, -, hy, -⟩ := y_facts S X hdef hr
    have : S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) = y := by
      rw [hay, hynLg, show ((((n : ℚ)⁻¹ : ℚ) : L)) * ((n : L) * θF 0) = (1 : ℤ) * θF 0 by
        push_cast; rw [← mul_assoc, inv_mul_cancel₀ hn0], (hKA 1).2, zpow_one]
    exact hsubF _ (this ▸ hy)
  have hℓF : ℓ ∈ Fd := by
    have : (Expr.log a).eval S X = ℓ := by
      show S.Lg (a.eval S X) = ℓ
      rw [hay, hynLg, hnθ]
    exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨_, hlogS, this.symm⟩)
  have hcF : ∀ c : C, algebraMap C L c ∈ Fd := fun c => Fd.algebraMap_mem c
  have hevF : ∀ g, ι (ev g) ∈ Fd.toSubfield := by
    refine lvlK_mem (ι.comp ev) Fd.toSubfield (fun c => ?_) ?_
    · show ι (ev (LvlK.const c)) ∈ Fd
      rw [hevc, ← hιC]; exact hcF _
    · show ι (ev (LvlK.x 0)) ∈ Fd
      rw [hevx]; exact hXF
  have hρLF : ∀ g, ρL g ∈ Fd.toSubfield := by
    refine lvlK_mem ρL Fd.toSubfield (fun c => ?_) ?_
    · show ι (φ (LvlK.const c)) ∈ Fd
      rw [hφc, ← hιC]; exact hcF _
    · show ι (φ (LvlK.x 0)) ∈ Fd
      rw [hcoord₀, map_list_sum, List.map_map]
      refine list_sum_mem fun z hz => ?_
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hz
      show ι (ev q.1 * φ o.w.Y ^ q.2) ∈ Fd
      rw [map_mul, map_pow]
      exact Fd.mul_mem (hevF _) (pow_mem hyF _)
  have hL₀F : ∀ z : L₀, ι z ∈ Fd := by
    have h := subfield_eq_top_of_C_X (Fd.toSubfield.comap (ι.comp (Scaled.toS W⁻¹)))
      (fun c => by
        show ι (Scaled.toS W⁻¹ (RatFunc.C c)) ∈ Fd
        rw [← RatFunc.algebraMap_eq_C]
        exact hcF c)
      (by
        show ι (Scaled.toS W⁻¹ RatFunc.X) ∈ Fd
        have : Scaled.toS W⁻¹ RatFunc.X = φ (LvlK.x 0) := by
          change _ = Scaled.toS W⁻¹ (ratFuncMap σ (toRK (LvlK.x 0)))
          rw [toRK_x, ratFuncMap_X]
        rw [this]; exact hρLF _)
    intro z
    have : z.val ∈ Fd.toSubfield.comap (ι.comp (Scaled.toS W⁻¹)) := h ▸ Subfield.mem_top _
    exact this
  have htop : Fd = ⊤ := by
    have h := subfield_eq_top_of_C_X (K := L₀) (show Subfield (RatFunc L₀) from Fd.toSubfield)
      (fun k => hL₀F k) hℓF
    apply IntermediateField.toSubfield_injective
    rw [IntermediateField.top_toSubfield]
    exact h
  exact ⟨L, inferInstance, inferInstance, inferInstance, S, X, hX1', hconstL, hCL, htop, hdef⟩

/-- **N7 (models, G0K; non-vacuity).** For a checked G0K input built from a computed problem,
there is a model of E2E's hypotheses in which `e` is defined (constants `AlgebraicClosure ℚ`). -/
theorem routed_model_g0k {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (hc : checkParamK (p.toG0K o.s) o.w = true)
    (hs : checkSrcK (p.toG0K o.s) o.w = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X := by
  exact routed_model_g0k_of (AlgebraicClosure ℚ) hp hk o hc hs

end N7

end Risch.Route

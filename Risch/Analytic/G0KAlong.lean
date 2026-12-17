import Risch.Analytic.SqAlong

/-!
# ADR 0069 §31: form (b) for the G0K route, with separate `d > 0` and `d < 0` headlines

G0K's `integral` answer (ADR 0012/0017: a parametrization over `k = ℚ(√d)` and Phase 1's certificate in `t`) read
along a branch `Y` of `yⁿ = a`, through an embedding `σ : k → ℂ` and the coordinate `τ = Σ coordᵢ^σ(x)·Yⁱ` (the τ
step's τ-HK). For `d > 0` the embeddings are real, the log coefficients real, and the real reading has no jumps
(G0K-R⁺); for `d < 0` the complex form and its real reading with jumps (G0K-R⁻).

Definitions and statements signed off by the lead (ADR 0069 §31.10, 2026-12-17).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route
  Risch.G0 Risch.Sqrt Risch.Interval Risch.Analytic.Tau Risch.HypK Risch.G0K Risch.Trig

/-! ## Definitions (§31.2) -/

/-- **D-GA.** `Y` is a branch of `yⁿ = P` continued along `J` (`HypAlong` is the case `n = 2`). -/
def PowAlong (n : ℕ) (P : Lvl 0) (J : Set ℝ) (Y : ℂ → ℂ) : Prop :=
  ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ n = lvlFn P z

/-- **D-GS.** The source integrand along `Y` (`OrigRealizationK.srcVal`, read along `Y`). -/
def g0kSrcFn {k : Type} [Field k] [DecidableEq k] [CharZero k] (inp : G0KInput k) (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  inp.src.f.eval z (Y z) (fun _ => 0)

/-- **D-GT.** The coordinate `τ = Σ coord[i]·yⁱ` along `Y`, constants through `σ`. -/
def g0kTau {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k) (Y : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  (inp.coord.zipIdx.map fun p => lvlKFn σ p.1 z * Y z ^ p.2).sum

/-- **D-GV, D-GL.** The certificate's log form read at `τ`: `v(τ)` and the terms `(σ cᵢ, Gᵢ(τ))`. -/
def g0kV {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k)
    (ic : IntegralCert k) (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlKFn σ (ofRatFnK ic.v) (g0kTau σ inp Y z)

def g0kTerms {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k)
    (ic : IntegralCert k) (Y : ℂ → ℂ) : LTerms :=
  ic.logs.map fun cG => (σ cG.1, fun z => lvlKFn σ (ofPolyK cG.2) (g0kTau σ inp Y z))

/-- **D-GX.** The hypothesis G0K's bridge sibling meets, for a fixed embedding `σ` of the constants. -/
def SibG0K {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k) (e : Expr) : Prop :=
  ∀ {L : Type} [Field L] [Differential L] [Algebra ℂ L], (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ → e.Defined S X →
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK inp ℂ K, ((R.ev (LvlK.x 0) : K) : L) = X ∧
        ((R.srcVal inp.src.f : K) : L) = e.eval S X ∧ ∀ c : k, ((R.ρ (LvlK.const c) : K) : L) = algebraMap ℂ L (σ c)

/-- **D-GE.** The common conclusion of G0K-E′. -/
def G0KEAlong {k : Type} [Field k] [DecidableEq k] [CharZero k] (inp : G0KInput k) (e : Expr) (J : Set ℝ) : Prop :=
  ∃ Y : ℂ → ℂ, PowAlong inp.n inp.a J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
    g0kSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)

/-! ## The realization `ℂ(X, y)` for any embedding `σ` (the G0K bridge's construction, generalized) -/

section Real

variable {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {L : Type} [Field L] [Differential L] [Algebra ℂ L]

/-- **The realization** (`g0k_bridge`'s construction, with `σ`, `ψ`, `ev` and `y` given): in any differential field
over `ℂ` with constants `ℂ`, a hom `ψ : ℂ(x) → L` reading `x` as `X` (`X′ = 1`), a differential `ev` agreeing with it
on `ℚ(x)`, and `y` with `yⁿ = a(X)` give a `D`-stable `K = ℂ(X, y)` and a G0K realization in `K` whose `ev` reads `x`
as `X`, whose `y` is `y`, and whose constants are read through `σ`. -/
theorem g0kReal_of {inp : G0KInput k} {w : G0KWitness k} (hc : checkParamK inp w = true)
    (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range)
    (σ : k →+* ℂ) (ψ : RatFunc ℂ →+* L) (X : L) (hψX : ψ RatFunc.X = X)
    (hψC : ∀ c, ψ (RatFunc.C c) = algebraMap ℂ L c) (hX : X′ = 1) (ev : Lvl 0 →+* L)
    (hevD : ∀ a, ev ((Tower.base : Tower 0).D a) = (ev a)′) (hevψ : ∀ a, ev a = ψ (iota a))
    (y : L) (hrad : y ^ inp.n = ψ (iota inp.a)) :
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK inp ℂ K, ((R.ev (LvlK.x 0) : K) : L) = X ∧ ((R.y : K) : L) = y ∧
        (∀ c : k, ((R.ρ (LvlK.const c) : K) : L) = algebraMap ℂ L (σ c)) ∧
        (∀ g : LvlK k 0, ((R.ev g : K) : L) = ψ (ratFuncMap σ (toRK g))) ∧
        ((R.ρ (LvlK.x 0) : K) : L) = (inp.coord.zipIdx.map fun p => ψ (ratFuncMap σ (toRK p.1)) * y ^ p.2).sum := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hn : 1 ≤ inp.n := (checkParamK_iff.mp hc).1
  let ev' : RatFunc k →+* L := ψ.comp (ratFuncMap σ)
  have hev'a : ev' (toRK (ofQ inp.a)) = ψ (iota inp.a) := by
    rw [← rhoS_ofQ_univ ℂ σ inp.a]; rfl
  have hev'X : ev' RatFunc.X = X := by simp [ev', ratFuncMap_X, hψX]
  obtain ⟨g, hgX, hgY, hgt, hgC⟩ := exists_paramK_hom (inp := inp) hc ev' y (hrad.trans hev'a.symm)
  let _ : Differential ℂ := ⟨0⟩
  have : DifferentialAlgebra ℂ L := ⟨fun c => by
    change (algebraMap ℂ L c)′ = algebraMap ℂ L ((0 : Derivation ℤ ℂ ℂ) c)
    rw [hconst, Derivation.zero_apply, map_zero]⟩
  have hevx : ev (Lvl.x 0) = X := by rw [hevψ, iota_x, hψX]
  set K := IntermediateField.adjoin ℂ ({X, y} : Set L) with hKdef
  have hXK : X ∈ K := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hyK : y ∈ K := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hevK : ∀ a, ev a ∈ K := ev_mem ev K.toSubfield (by rw [hevx]; exact hXK)
  have hy' : y′ ∈ K := by
    by_cases hy0 : y = 0
    · rw [hy0, map_zero]; exact K.zero_mem
    have hea0 : ev inp.a ≠ 0 := by rw [hevψ, ← hrad]; exact pow_ne_zero _ hy0
    have hyd : y′ = ev (Tower.base.D inp.a) * y / (inp.n * ev inp.a) := by
      have hd := congrArg (fun z => z′) (hrad.trans (hevψ inp.a).symm)
      change (y ^ inp.n)′ = (ev inp.a)′ at hd
      rw [Derivation.leibniz_pow, ← hevD, nsmul_eq_mul, smul_eq_mul] at hd
      have hpow : y ^ inp.n = y ^ (inp.n - 1) * y := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      have hn0 : (inp.n : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [eq_div_iff (mul_ne_zero hn0 hea0),
        show ev inp.a = y ^ (inp.n - 1) * y by rw [hevψ, ← hrad, hpow], ← hd]
      ring
    rw [hyd]
    exact K.div_mem (K.mul_mem (hevK _) hyK) (K.mul_mem (K.natCast_mem _) (hevK _))
  have hK : ∀ z ∈ K, z′ ∈ K := adjoin_deriv_mem _ (by
    rintro z (rfl | hz)
    · rw [hX]; exact K.one_mem
    · simp only [Set.mem_singleton_iff] at hz
      subst hz
      exact hy')
  let _ : Differential K := restrictDifferential K hK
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
  let ρK : LvlK k 0 →+* K := (g.comp toRK).codRestrict K (fun z => hgK _)
  let evK : LvlK k 0 →+* K := (ev'.comp toRK).codRestrict K (fun z => hev'K _)
  let yK : K := ⟨y, hyK⟩
  have hρK : ∀ z, ((ρK z : K) : L) = g (toRK z) := fun _ => rfl
  have hevK' : ∀ z, ((evK z : K) : L) = ev' (toRK z) := fun _ => rfl
  have hevKx : ((evK (LvlK.x 0) : K) : L) = X := by rw [hevK', toRK_x, hev'X]
  have hgenK : IntermediateField.adjoin ℂ (Set.range ρK) = ⊤ := by
    apply top_le_iff.mp
    intro z _
    have hz : (z : L) ∈ IntermediateField.map K.val (IntermediateField.adjoin ℂ (Set.range ρK)) := by
      rw [IntermediateField.adjoin_map]
      have hsub : K ≤ IntermediateField.adjoin ℂ (K.val '' Set.range ρK) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro w' (rfl | hw)
        · exact IntermediateField.subset_adjoin ℂ _
            ⟨ρK w.X, ⟨_, rfl⟩, by simp [hρK, hgX, hev'X]⟩
        · simp only [Set.mem_singleton_iff] at hw; subst hw
          exact IntermediateField.subset_adjoin ℂ _ ⟨ρK w.Y, ⟨_, rfl⟩, by simp [hρK, hgY]⟩
      exact hsub z.2
    obtain ⟨w', hw, hwz⟩ := hz
    have : w' = z := Subtype.ext hwz
    rw [← this]; exact hw
  refine ⟨K, hK,
    { ρ := ρK
      ev := evK
      y := yK
      x_deriv := Subtype.ext (by
        change ((evK (LvlK.x 0) : K) : L)′ = 1
        rw [hevKx, hX])
      rad := Subtype.ext (by
        change y ^ inp.n = ev' (toRK (ofQ inp.a))
        rw [hev'a]; exact hrad)
      coord := Subtype.ext (by
        change g (toRK (LvlK.x 0)) = K.val (List.sum _)
        rw [toRK_x, hgt, coordVal_toRK, map_list_sum, List.map_map]
        rfl)
      agree := fun c => Subtype.ext (by
        change g (toRK (LvlK.const c)) = ev' (toRK (LvlK.const c))
        rw [toRK_const, hgC])
      const := fun c' => Subtype.ext (by
        change (algebraMap ℂ L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK }, hevKx, rfl, fun c => ?_, fun g' => rfl, ?_⟩
  · change g (toRK (LvlK.const c)) = _
    rw [toRK_const, hgC]
    simp [ev', ratFuncMap_C, hψC]
  · change g (toRK (LvlK.x 0)) = _
    rw [toRK_x, hgt, coordVal_toRK]
    rfl

end Real

/-! ## The realization along a branch, at a point -/

/-- `ℂ(x) → M z`, `x ↦ X` (`X` is not constant, so no nonzero polynomial vanishes at it). -/
def psiGerm (z : ℂ) : RatFunc ℂ →+* M z :=
  RatFunc.liftRingHom (eval₂RingHom (algebraMap ℂ (M z)) (Analytic.X z)) fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, coe_eval₂RingHom] at hp ⊢
    exact eval₂_ne_zero (fun ⟨c, hc⟩ => Analytic.X_not_const z ⟨c, hc⟩) hp

theorem psiGerm_alg (z : ℂ) (p : ℂ[X]) :
    psiGerm z (algebraMap ℂ[X] (RatFunc ℂ) p) = p.eval₂ (algebraMap ℂ (M z)) (Analytic.X z) := by
  rw [psiGerm, ← div_one (algebraMap ℂ[X] (RatFunc ℂ) p), ← map_one (algebraMap ℂ[X] (RatFunc ℂ)),
    RatFunc.liftRingHom_apply_div]
  simp

theorem psiGerm_X (z : ℂ) : psiGerm z RatFunc.X = Analytic.X z := by
  rw [← RatFunc.algebraMap_X, psiGerm_alg, eval₂_X]

theorem psiGerm_C (z : ℂ) (c : ℂ) : psiGerm z (RatFunc.C c) = algebraMap ℂ (M z) c := by
  rw [← RatFunc.algebraMap_C, psiGerm_alg, eval₂_C]

/-- Two ring homs out of `ℚ(x)` agreeing on `x` agree. -/
theorem lvl0_hom_ext {L : Type*} [Field L] (φ ψ : Lvl 0 →+* L) (h : φ (Lvl.x 0) = ψ (Lvl.x 0)) (a : Lvl 0) :
    φ a = ψ a := by
  refine RingHom.mem_eqLocusField.1 (Lvl.mem_of_gens (RingHom.eqLocusField φ ψ) (fun i => ?_) a)
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  rw [hi, Lvl.gens_zero, RingHom.mem_eqLocusField, h]

section Germ

variable {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- **The realization along `Y` at `z`, for an embedding `σ`.** -/
theorem g0kReal_germ {inp : G0KInput k} {w : G0KWitness k} (hc : checkParamK inp w = true) (σ : k →+* ℂ) {z : ℂ}
    {Y : ℂ → ℂ} (hY : AnalyticAt ℂ Y z ∧ ∀ᶠ u in 𝓝 z, Y u ^ inp.n = lvlFn inp.a u) :
    ∃ (K : IntermediateField ℂ (M z)) (hK : ∀ u ∈ K, u′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK inp ℂ K, ((R.ev (LvlK.x 0) : K) : M z) = Analytic.X z ∧
        ((R.y : K) : M z) = mk z Y hY.1.meromorphicAt ∧
        (∀ c : k, ((R.ρ (LvlK.const c) : K) : M z) = algebraMap ℂ (M z) (σ c)) ∧
        GermOf z (g0kTau σ inp Y) ((R.ρ (LvlK.x 0) : K) : M z) := by
  obtain ⟨ev, hevD, hevx⟩ := exists_base (Analytic.X z) (X_deriv z)
  have hevψ : ∀ a, ev a = psiGerm z (iota a) := lvl0_hom_ext ev ((psiGerm z).comp iota)
    (by rw [hevx, RingHom.comp_apply, iota_x, psiGerm_X])
  have hrad : (mk z Y hY.1.meromorphicAt) ^ inp.n = psiGerm z (iota inp.a) := by
    rw [← hevψ]
    have h1 : GermOf z (fun u => Y u ^ inp.n) (mk z Y hY.1.meromorphicAt ^ inp.n) :=
      (GermOf.of_analytic hY.1).pow inp.n
    obtain ⟨hm, h2⟩ := germ_lvlFn ev hevx inp.a
    obtain ⟨hm1, h1⟩ := h1
    rw [h1, h2, mk_eq_mk]
    exact hY.2.filter_mono nhdsWithin_le_nhds
  obtain ⟨K, hK, R, h1, h2, h3, h4, h5⟩ := g0kReal_of hc (const_deriv z)
    (fun u hu => by obtain ⟨c, hc⟩ := constants z u hu; exact ⟨c, hc⟩) σ (psiGerm z) (Analytic.X z)
    (psiGerm_X z) (psiGerm_C z) (X_deriv z) ev hevD hevψ _ hrad
  refine ⟨K, hK, R, h1, h2, h3, ?_⟩
  rw [h5]
  exact GermOf.list_sum _ fun p _ =>
    (germ_lvlKFn σ (psiGerm z) (psiGerm_X z) (psiGerm_C z) p.1).mul ((GermOf.of_analytic hY.1).pow p.2)

/-- A ring hom out of `k(x)` reading the constants and `x` as constants reads everything as a constant. -/
theorem allConst_of_x_const {z : ℂ} (ψ : LvlK k 0 →+* M z)
    (hc : ∀ c : k, ψ (LvlK.const c) ∈ (algebraMap ℂ (M z)).range) (hx : ψ (LvlK.x 0) ∈ (algebraMap ℂ (M z)).range)
    (a : LvlK k 0) : ψ a ∈ (algebraMap ℂ (M z)).range := by
  let e : LvlK k 0 ≃+* RatFunc k := Frac.toRFEquiv
  let S : Subfield (M z) := (algebraMap ℂ (M z)).fieldRange
  have h := subfield_eq_top_of_C_X (S.comap (ψ.comp e.symm.toRingHom))
    (fun c => by
      show ψ (e.symm (RatFunc.C c)) ∈ S
      rw [e.symm_apply_eq.2 (Frac.toRF_C c).symm]
      exact hc c)
    (by
      show ψ (e.symm RatFunc.X) ∈ S
      rw [e.symm_apply_eq.2 (Frac.toRF_X).symm]
      exact hx)
  have : e a ∈ S.comap (ψ.comp e.symm.toRingHom) := h ▸ Subfield.mem_top _
  simpa [S] using this

/-- `τ` is not constant: `ρ X = x` (`checkParamK_sound`), and `x` is not constant. -/
theorem tau_nonconst {inp : G0KInput k} {w : G0KWitness k} (hc : checkParamK inp w = true) {z : ℂ}
    {K : IntermediateField ℂ (M z)} (hK : ∀ u ∈ K, u′ ∈ K) {σ : k →+* ℂ} :
    letI : Differential K := restrictDifferential K hK
    ∀ R : OrigRealizationK inp ℂ K, ((R.ev (LvlK.x 0) : K) : M z) = Analytic.X z →
      (∀ c : k, ((R.ρ (LvlK.const c) : K) : M z) = algebraMap ℂ (M z) (σ c)) →
      ((R.ρ (LvlK.x 0) : K) : M z) ∉ (algebraMap ℂ (M z)).range := by
  let _ : Differential K := restrictDifferential K hK
  intro R hx hρc hτ
  have hX := (checkParamK_sound hc R).1
  apply Analytic.X_not_const z
  rw [← hx, ← hX]
  have := allConst_of_x_const (K.val.toRingHom.comp R.ρ) (fun c => ⟨σ c, (hρc c).symm⟩) hτ w.X
  obtain ⟨c, hc'⟩ := this
  exact ⟨c, hc'⟩

end Germ

/-! ## The identity at a point, G0K-Z, G0K-H -/

section Along

variable {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem toPoly_ne_zero' {K : Type} [Field K] [DecidableEq K] {p : Poly K} (hp : p ≠ 0) :
    CompPoly.CPolynomial.toPoly p ≠ 0 := fun h => hp (CompPoly.CPolynomial.ringEquiv.injective (by
  rw [CompPoly.CPolynomial.ringEquiv_apply, h, map_zero]))

/-- `lvlKFn σ a` agrees with a quotient of polynomials (nonzero denominator) off the denominator's zeros. -/
theorem lvlKFn_rational (σ : k →+* ℂ) (a : LvlK k 0) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → lvlKFn σ a z = p.eval z / q.eval z :=
  ⟨(CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).map σ,
    (CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).map σ,
    (Polynomial.map_ne_zero_iff σ.injective).2 (toPoly_ne_zero' (show Frac k from a).1.den_ne_zero),
    fun z _ => by simp only [lvlKFn, Polynomial.eval_map]⟩

/-- **The germs at a point** (G0K's identity read through the realization along `Y`). -/
theorem g0k_germs {inp : G0KInput k} {w : G0KWitness k} (hc : checkParamK inp w = true)
    (hs : checkSrcK inp w = true) {ic : IntegralCert k}
    (hi : checkIntegral (show Frac k from gOfK inp w).1 ic = true) (σ : k →+* ℂ) {z : ℂ} {Y : ℂ → ℂ}
    (hY : AnalyticAt ℂ Y z ∧ ∀ᶠ u in 𝓝 z, Y u ^ inp.n = lvlFn inp.a u) :
    MeromorphicAt (g0kV σ inp ic Y) z ∧
      g0kSrcFn inp Y =ᶠ[𝓝[≠] z] fun u => deriv (g0kV σ inp ic Y) u +
        ((g0kTerms σ inp ic Y).map fun cu => cu.1 * logDeriv cu.2 u).sum := by
  obtain ⟨K, hK, R, hx, hy, hρc, hτ⟩ := g0kReal_germ hc σ hY
  let _ : Differential K := restrictDifferential K hK
  have hι : ∀ a : K, K.val a′ = (K.val a)′ := fun _ => rfl
  set ψ : LvlK k 0 →+* M z := K.val.toRingHom.comp R.ρ with hψ
  have hψc : ∀ c : k, ψ (LvlK.const c) = algebraMap ℂ (M z) (σ c) := hρc
  have hV : GermOf z (g0kV σ inp ic Y) (ψ (ofRatFnK ic.v)) := germ_lvlKFn_comp σ ψ hψc hτ _
  have hT : GermOf z (fun u => ((g0kTerms σ inp ic Y).map fun cu => cu.1 * logDeriv cu.2 u).sum)
      ((ic.logs.map fun cG => algebraMap ℂ (M z) (σ cG.1) * Differential.logDeriv (ψ (ofPolyK cG.2))).sum) :=
    (GermOf.list_sum ic.logs fun cG _ => (GermOf.const (σ cG.1)).mul
      (germ_lvlKFn_comp σ ψ hψc hτ (ofPolyK cG.2)).logDeriv).congr fun u => by
        simp only [g0kTerms, List.map_map, Function.comp_def]
  obtain ⟨-, -, hid⟩ := holds_integral hc hs hi R
  have hsrc : GermOf z (g0kSrcFn inp Y) (K.val (R.srcVal inp.src.f)) := by
    have h1 := Risch.Route.eval_map K.val.toRingHom (R.ev (LvlK.x 0)) R.y (fun _ => 0) inp.src.f
    have h2 : K.val (R.srcVal inp.src.f) = inp.src.f.eval (Analytic.X z) (mk z Y hY.1.meromorphicAt) (fun _ => 0) := by
      show K.val.toRingHom (inp.src.f.eval (R.ev (LvlK.x 0)) R.y (fun _ => 0)) = _
      rw [← h1]
      simp only [map_zero]
      congr 1
    rw [h2]; exact germ_src (GermOf.of_analytic hY.1) inp.src.f
  refine ⟨hV.mero, hsrc.eventuallyEq ((hV.deriv.add hT).congr_val ?_)⟩
  rw [hid, map_add, hι, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun cG _ => ?_
  simp only [Function.comp_apply, map_mul, Risch.Analytic.Alg.map_logDeriv K.val hι]
  rw [show K.val (R.ρ (LvlK.const cG.1)) = algebraMap ℂ (M z) (σ cG.1) from hρc cG.1]
  rfl

/-- **G0K-Z.** -/
theorem g0k_hnz {inp : G0KInput k}
    {w : G0KWitness k} (hc : checkParamK inp w = true) {ic : IntegralCert k}
    (hi : checkIntegral (show Frac k from gOfK inp w).1 ic = true) (σ : k →+* ℂ) {t : ℂ} {Y : ℂ → ℂ}
    (hY : AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 t, Y z ^ inp.n = lvlFn inp.a z) :
    ∀ cu ∈ g0kTerms σ inp ic Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 := by
  obtain ⟨K, hK, R, hx, hy, hρc, hτ⟩ := g0kReal_germ hc σ hY
  have hnc := nonConst_of_germ hτ (tau_nonconst hc hK R hx hρc)
  intro cu hcu
  obtain ⟨cG, hcG, rfl⟩ := List.mem_map.1 hcu
  have hG : cG.2 ≠ 0 := by
    simp only [checkIntegral, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hi
    exact hi.1 cG hcG
  refine ⟨lvlKFn_comp_mero σ _ hτ.mero, (comp_hnz' hτ.mero hnc (lvlKFn_rational σ _) ⟨t, ?_⟩).frequently⟩
  -- `Gᵢ^σ` is not identically zero near `t`: its germ is `ρS σ (ofPolyK G) ≠ 0` through `psiGerm`
  refine (germ_lvlKFn σ (psiGerm t) (psiGerm_X t) (psiGerm_C t) (ofPolyK cG.2)).frequently_ne ?_
  rw [_root_.map_ne_zero_iff _ (psiGerm t).injective, ρS, RingHom.comp_apply, toRK_ofPolyK,
    _root_.map_ne_zero_iff _ (ratFuncMap σ).injective]
  exact (RatFunc.algebraMap_ne_zero (toPoly_ne_zero' hG))

/-- **G0K-H.** -/
theorem g0k_along {inp : G0KInput k}
    {w : G0KWitness k} (hc : checkParamK inp w = true) (hs : checkSrcK inp w = true) {ic : IntegralCert k}
    (hi : checkIntegral (show Frac k from gOfK inp w).1 ic = true) (σ : k →+* ℂ) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : PowAlong inp.n inp.a J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (g0kSrcFn inp Y) t) :
    FormB J (g0kSrcFn inp Y) (g0kV σ inp ic Y) (g0kTerms σ inp ic Y) :=
  logForm_along hJo hJc hsrc (fun t ht => (g0k_germs hc hs hi σ (hY t ht)).1)
    (fun cu hcu t ht => ⟨(g0k_hnz hc hi σ (hY t ht) cu hcu).1,
      order_ne_top_of_frequently (g0k_hnz hc hi σ (hY t ht) cu hcu).1 (g0k_hnz hc hi σ (hY t ht) cu hcu).2⟩)
    (fun t ht => (g0k_germs hc hs hi σ (hY t ht)).2)

end Along

/-! ## G0K-X: the bridge sibling, for every embedding -/

section Sibling

variable {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Two ring homs out of `k(x)` agreeing on the constants and on `x` agree. -/
theorem lvlK_hom_ext {L : Type*} [Field L] (φ ψ : LvlK k 0 →+* L) (hc : ∀ c, φ (LvlK.const c) = ψ (LvlK.const c))
    (hx : φ (LvlK.x 0) = ψ (LvlK.x 0)) (a : LvlK k 0) : φ a = ψ a := by
  let e : LvlK k 0 ≃+* RatFunc k := Frac.toRFEquiv
  have h := subfield_eq_top_of_C_X (RingHom.eqLocusField (φ.comp e.symm.toRingHom) (ψ.comp e.symm.toRingHom))
    (fun c => by
      show φ (e.symm (RatFunc.C c)) = ψ (e.symm (RatFunc.C c))
      rw [e.symm_apply_eq.2 (Frac.toRF_C c).symm]; exact hc c)
    (by
      show φ (e.symm RatFunc.X) = ψ (e.symm RatFunc.X)
      rw [e.symm_apply_eq.2 (Frac.toRF_X).symm]; exact hx)
  have : e a ∈ RingHom.eqLocusField (φ.comp e.symm.toRingHom) (ψ.comp e.symm.toRingHom) := h ▸ Subfield.mem_top _
  simpa using this

/-- **G0K-X (amended, §31.11).** `g0k_bridge`'s existence half, for every embedding `σ`, reading `x` as `X`: for any
witness passing `checkParamK` **and** `checkSrcK` (the source check makes the source free of generators; without it
the statement is false, `Test/Adr69G0K.lean`'s `ctl_bridge_without_src`). -/
theorem g0k_bridge_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    {w : G0KWitness (QF o.d)} (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (σ : QF o.d →+* ℂ) : SibG0K σ (p.toG0K o.s) e := by
  intro L _ _ _ hconst hC S X hX _ hdef
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  obtain ⟨y, θ, hradK, -, -, -, hf, -, -⟩ := toXY_sound e p hp S X hdef
  obtain ⟨ev, hevD, hevx⟩ := exists_base X hX
  have htr : Transcendental ℂ X := transcendental_of_deriv_eq_one hconst hX
  have hψX : psiAt X htr RatFunc.X = X := psiAt_X X htr
  have hevψ : ∀ a, ev a = psiAt X htr (iota a) := lvl0_hom_ext ev ((psiAt X htr).comp iota)
    (by rw [hevx, RingHom.comp_apply, iota_x, hψX])
  have hrad : y ^ (p.toG0K o.s).n = psiAt X htr (iota (p.toG0K o.s).a) :=
    hradK ((psiAt X htr).comp iota) (by rw [hk]; show psiAt X htr (iota (Lvl.x 0)) = X; rw [iota_x, hψX])
  obtain ⟨K, hK, R, hRx, hRy, hRc, -, -⟩ := g0kReal_of hc hconst hC σ (psiAt X htr) X hψX (psiAt_C X htr) hX ev
    hevD hevψ y hrad
  let _ : Differential K := restrictDifferential K hK
  have htk : toTK w p.src.f = some o.s.f := by
    simp only [checkSrcK, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.2
  have hnog : ∀ g, ¬ p.src.f.Mentions g := hasGen_false_mentions _ (toTK_hasGen htk)
  refine ⟨K, hK, R, hRx, ?_, hRc⟩
  have h1 := Risch.Route.eval_map K.val.toRingHom (R.ev (LvlK.x 0)) R.y (fun _ => 0) p.src.f
  calc ((R.srcVal (p.toG0K o.s).src.f : K) : L)
      = K.val.toRingHom (p.src.f.eval (R.ev (LvlK.x 0)) R.y (fun _ => 0)) := rfl
    _ = p.src.f.eval (K.val.toRingHom (R.ev (LvlK.x 0))) (K.val.toRingHom R.y)
          (fun _ => K.val.toRingHom 0) := h1.symm
    _ = p.src.f.eval X y θ := by
        rw [show K.val.toRingHom (R.ev (LvlK.x 0)) = X from hRx, show K.val.toRingHom R.y = y from hRy]
        exact eval_congr (k := 0) (fun g hg => absurd hg (Nat.not_lt_zero _)) _
          (fun g hg => absurd hg (hnog g))
    _ = e.eval S X := hf

/-- At a real point with `e`'s conditions, a sibling gives a germ `y` with `yⁿ = a` whose source value is `e`'s. -/
theorem germ_y_of_sibG0K {σ : k →+* ℂ} {inp : G0KInput k} {e : Expr} (hsib : SibG0K σ inp e) {t : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t) :
    ∃ y : M (t : ℂ), GermOf t (lvlFn inp.a) (y ^ inp.n) ∧
      GermOf t (cval (toK e)) (inp.src.f.eval (Analytic.X (t : ℂ)) y (fun _ => 0)) := by
  obtain ⟨-, -, hdef, hge⟩ := real_facts e hcond
  obtain ⟨hFs, hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := valField_germ e t (cSDom t).toExpLog hdef
  let _ := restrictDifferential (valField ℂ (cSDom t).toExpLog (Analytic.X (t : ℂ)) e) hFs
  obtain ⟨K', hK', R, hx, hval, hρc⟩ := hsib hcF hCF _ _ hXF hgenF hdefF
  let _ := restrictDifferential K' hK'
  set ι := embOf t (valField ℂ (cSDom t).toExpLog (Analytic.X (t : ℂ)) e) K'
  have hιx : ι (R.ev (LvlK.x 0)) = Analytic.X (t : ℂ) := congrArg Subtype.val hx
  -- `ι ∘ R.ev` is `psiGerm ∘ ρS σ` (both read the constants through `σ` and `x` as `X`)
  have hev : ∀ g, ι (R.ev g) = psiGerm t (ρS ℂ σ g) := lvlK_hom_ext (ι.toRingHom.comp R.ev)
    ((psiGerm t).comp (ρS ℂ σ))
    (fun c => by
      show ι (R.ev (LvlK.const c)) = psiGerm t (ρS ℂ σ (LvlK.const c))
      rw [← R.agree c, ρS, RingHom.comp_apply, toRK_const, ratFuncMap_C, psiGerm_C]
      exact congrArg Subtype.val (hρc c))
    (by
      show ι (R.ev (LvlK.x 0)) = psiGerm t (ρS ℂ σ (LvlK.x 0))
      rw [hιx, ρS, RingHom.comp_apply, toRK_x, ratFuncMap_X, psiGerm_X])
  refine ⟨ι R.y, ?_, ?_⟩
  · have h := germ_lvlFn ((psiGerm t).comp iota) (by rw [RingHom.comp_apply, iota_x, psiGerm_X]) inp.a
    refine h.congr_val ?_
    rw [RingHom.comp_apply, ← rhoS_ofQ_univ ℂ σ inp.a, ← hev, ← map_pow, R.rad]
  · have h1 := Risch.Route.eval_map ι.toRingHom (R.ev (LvlK.x 0)) R.y (fun _ => 0) inp.src.f
    have h2 : ι (R.srcVal inp.src.f) = e.eval (cSDom t).toExpLog (Analytic.X (t : ℂ)) := by
      rw [← hevF]; exact congrArg Subtype.val hval
    refine hge.congr_val ?_
    rw [← h2]
    show ι.toRingHom (inp.src.f.eval (R.ev (LvlK.x 0)) R.y (fun _ => 0)) = _
    rw [← h1]
    show inp.src.f.eval (ι (R.ev (LvlK.x 0))) _ _ = _
    rw [hιx]
    simp only [map_zero]
    rfl

end Sibling

/-! ## G0K-E′: the root of unity, fixed at one point -/

/-- **A branch of `yⁿ = P` continues along `J`** where `P` is analytic and nonzero (`branch_exists` for any `n ≥ 1`). -/
theorem branch_exists_pow {n : ℕ} (hn : 1 ≤ n) {P : Lvl 0} {J : Set ℝ} (hJc : IsPreconnected J)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn P) t ∧ lvlFn P t ≠ 0) : ∃ Y : ℂ → ℂ, PowAlong n P J Y := by
  rcases J.eq_empty_or_nonempty with hJe | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => by rw [hJe] at ht; exact absurd ht (Set.notMem_empty t)⟩
  choose q hq using lvlFn_real P
  have hcont : ContinuousOn q J := fun t ht => by
    have h1 : ContinuousAt (fun s : ℝ => lvlFn P s) t :=
      (hP t ht).1.continuousAt.comp Complex.continuous_ofReal.continuousAt
    have h2 : (fun s : ℝ => lvlFn P s) = fun s => (q s : ℂ) := funext hq
    rw [h2] at h1
    exact (Complex.continuous_re.continuousAt.comp h1).continuousWithinAt.congr (fun s _ => by simp)
      (by simp)
  have hq0 : ∀ t ∈ J, q t ≠ 0 := fun t ht h => (hP t ht).2 (by rw [hq, h]; simp)
  have hpos : ∀ t ∈ J, 0 < q t / q t₀ := by
    intro t ht
    by_contra hneg
    push Not at hneg
    have hlt : q t / q t₀ < 0 := lt_of_le_of_ne hneg (div_ne_zero (hq0 t ht) (hq0 t₀ ht₀))
    rcases div_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨s, hs, hs0⟩ := hJc.intermediate_value ht₀ ht hcont ⟨h2.le, h1.le⟩
      exact hq0 s hs hs0
    · obtain ⟨s, hs, hs0⟩ := hJc.intermediate_value ht ht₀ hcont ⟨h1.le, h2.le⟩
      exact hq0 s hs hs0
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set c := Complex.exp (Complex.log (lvlFn P t₀) / n)
  have hc : c ^ n = lvlFn P t₀ := by
    rw [← Complex.exp_nat_mul, show (n : ℂ) * (Complex.log (lvlFn P t₀) / n) = Complex.log (lvlFn P t₀) by
      field_simp, Complex.exp_log (hP t₀ ht₀).2]
  refine ⟨fun z => c * Complex.exp (Complex.log (lvlFn P z / lvlFn P t₀) / n), fun t ht => ?_⟩
  have hW : AnalyticAt ℂ (fun z => lvlFn P z / lvlFn P t₀) t := (hP t ht).1.div_const
  have hWs : lvlFn P t / lvlFn P t₀ ∈ Complex.slitPlane := by
    rw [hq, hq, ← Complex.ofReal_div]
    exact Complex.ofReal_mem_slitPlane.2 (hpos t ht)
  refine ⟨analyticAt_const.mul ((hW.clog hWs).div_const).cexp, ?_⟩
  filter_upwards [hW.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hWs)] with z hz
  rw [mul_pow, hc, ← Complex.exp_nat_mul, show (n : ℂ) * (Complex.log (lvlFn P z / lvlFn P t₀) / n) =
    Complex.log (lvlFn P z / lvlFn P t₀) by field_simp, Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  field_simp [(hP t₀ ht₀).2]

section ELevel

variable {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- **G0K-E′'s core.** -/
theorem g0k_e_along_core {σ : k →+* ℂ} {inp : G0KInput k} {e : Expr} (hsib : SibG0K σ inp e) (hn : 1 ≤ inp.n)
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn inp.a) t ∧ lvlFn inp.a t ≠ 0) : G0KEAlong inp e J := by
  classical
  obtain ⟨Y, hY⟩ := branch_exists_pow hn hJc hP
  rcases J.eq_empty_or_nonempty with hJe | ⟨t₀, ht₀⟩
  · exact ⟨Y, hY, fun t ht => by rw [hJe] at ht; exact absurd ht (Set.notMem_empty t)⟩
  obtain ⟨y, hy2, hysrc⟩ := germ_y_of_sibG0K hsib (hcond t₀ ht₀)
  set Yg := mk (t₀ : ℂ) Y (hY t₀ ht₀).1.meromorphicAt
  have hYn : GermOf t₀ (lvlFn inp.a) (Yg ^ inp.n) := by
    obtain ⟨hm, h⟩ := (GermOf.of_analytic (hY t₀ ht₀).1).pow inp.n
    exact ⟨lvlFn_mero _ _, h.trans ((mk_eq_mk _ _ _).2 ((hY t₀ ht₀).2.filter_mono nhdsWithin_le_nhds))⟩
  have hyn : y ^ inp.n = Yg ^ inp.n := hy2.unique hYn
  -- `Yg ≠ 0`: else `a` would vanish near `t₀`
  have hYg0 : Yg ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hYn
    have hev := hYn.eventuallyEq GermOf.zero
    have h1 : Tendsto (lvlFn inp.a) (𝓝[≠] (t₀ : ℂ)) (𝓝 (lvlFn inp.a t₀)) :=
      (hP t₀ ht₀).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (lvlFn inp.a) (𝓝[≠] (t₀ : ℂ)) (𝓝 0) := tendsto_const_nhds.congr' hev.symm
    exact (hP t₀ ht₀).2 (tendsto_nhds_unique h1 h2)
  -- `y / Yg` is a constant `n`-th root of unity
  set ζ := y / Yg
  have hζn : ζ ^ inp.n = 1 := by rw [div_pow, hyn, div_self (pow_ne_zero _ hYg0)]
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hζn; exact zero_ne_one hζn
  have hζ' : ζ′ = 0 := by
    have hd := congrArg (fun u => u′) hζn
    simp only [Derivation.leibniz_pow, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at hd
    have hn0 : ((inp.n : ℕ) : M (t₀ : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rcases mul_eq_zero.1 hd with h | h
    · exact absurd h hn0
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (pow_ne_zero _ hζ0)
      · exact h
  obtain ⟨c, hc⟩ := constants (t₀ : ℂ) ζ hζ'
  have hcn : c ^ inp.n = 1 := (algebraMap ℂ (M (t₀ : ℂ))).injective (by rw [map_pow, hc, hζn, map_one])
  set Y' : ℂ → ℂ := fun z => c * Y z
  have hY' : PowAlong inp.n inp.a J Y' := fun t ht =>
    ⟨analyticAt_const.mul (hY t ht).1, (hY t ht).2.mono fun z hz => by simp only [Y', mul_pow, hcn, one_mul, hz]⟩
  have hY'g : GermOf t₀ Y' y := by
    refine ((GermOf.const c).mul (GermOf.of_analytic (hY t₀ ht₀).1)).congr_val ?_
    rw [hc]; exact div_mul_cancel₀ y hYg0
  have h0 : g0kSrcFn inp Y' =ᶠ[𝓝[≠] (t₀ : ℂ)] cval (toK e) := (germ_src hY'g inp.src.f).eventuallyEq hysrc
  have hall := punct_eq_of_one hJc
    (fun t ht => (germ_src (GermOf.of_analytic (hY' t ht).1) inp.src.f).mero)
    (fun t ht => (real_facts e (hcond t ht)).1.meromorphicAt) ht₀ h0
  exact ⟨Y', hY', fun t ht => ⟨(real_facts e (hcond t ht)).1, hall t ht, (real_facts e (hcond t ht)).2.1⟩⟩

end ELevel

/-- For `d > 0`, every embedding of `ℚ(√d)` into `ℂ` is real. -/
theorem qf_real_of_pos {d : ℚ} [Fact (¬ IsSquare d)] (hd : 0 < d) (σ : QF d →+* ℂ) (c : QF d) : (σ c).im = 0 := by
  set w := σ QuadraticAlgebra.omega
  have hw : w * w = (d : ℂ) := by
    rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have hwim : w.im = 0 := by
    have h1 := congrArg Complex.im hw
    have h2 := congrArg Complex.re hw
    simp only [Complex.mul_im, Complex.mul_re, Complex.ratCast_im, Complex.ratCast_re] at h1 h2
    by_contra hne
    have hre : w.re = 0 := by
      have : 2 * w.re * w.im = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hne
    rw [hre] at h2
    have : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith [sq_nonneg w.im]
  have hc : c = algebraMap ℚ (QF d) c.re + c.im • QuadraticAlgebra.omega := by
    rw [← QuadraticAlgebra.mk_eq_add_smul_omega]
  have hq : ∀ q : ℚ, σ (algebraMap ℚ (QF d) q) = (q : ℂ) := fun q => by
    rw [show σ (algebraMap ℚ (QF d) q) = (σ.comp (algebraMap ℚ (QF d))) q from rfl,
      RingHom.ext_rat (σ.comp (algebraMap ℚ (QF d))) (algebraMap ℚ ℂ)]
    simp
  rw [hc, map_add, Algebra.smul_def, map_mul, hq, hq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re, zero_mul, zero_add]
  rw [show (σ QuadraticAlgebra.omega).im = 0 from hwim, mul_zero, add_zero]

/-- Real coefficients give jumps with zero real part. -/
theorem jumpLF_re_zero {T : LTerms} (hT : ∀ cu ∈ T, cu.1.im = 0) : ∀ j ∈ jumpLF T, j.re = 0 := by
  intro j hj
  induction hj using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨cu, hcu, rfl⟩ := hw
    simp [Complex.mul_re, hT cu hcu]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | neg a _ ha => simp [ha]

/-! ## The headlines -/

section Headlines

open Risch.G0F.Route Risch.GCRoute

/-- A6e-C for `cval (toK e)` along a G0K branch: the log form of the certificate. -/
theorem g0k_formB_of_eAlong {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {inp : G0KInput k} {e : Expr} {w : G0KWitness k} (hc : checkParamK inp w = true) (hs : checkSrcK inp w = true)
    {ic : IntegralCert k} (hi : checkIntegral (show Frac k from gOfK inp w).1 ic = true) (σ : k →+* ℂ)
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : PowAlong inp.n inp.a J Y)
    (hE : ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧ g0kSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e)) :
    FormB J (cval (toK e)) (g0kV σ inp ic Y) (g0kTerms σ inp ic Y) :=
  logForm_along hJo hJc (fun t ht => (hE t ht).1) (fun t ht => (g0k_germs hc hs hi σ (hY t ht)).1)
    (fun cu hcu t ht => ⟨(g0k_hnz hc hi σ (hY t ht) cu hcu).1,
      order_ne_top_of_frequently (g0k_hnz hc hi σ (hY t ht) cu hcu).1 (g0k_hnz hc hi σ (hY t ht) cu hcu).2⟩)
    (fun t ht => (hE t ht).2.symm.trans (g0k_germs hc hs hi σ (hY t ht)).2)

/-- **G0K-E′.** -/
theorem g0k_e_along (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0) :
    G0KEAlong (p.toG0K o.s) e J :=
  have _hr := hr
  g0k_e_along_core (σ := (IsAlgClosed.lift : QF o.d →ₐ[ℚ] ℂ).toRingHom)
    (g0k_bridge_evX hp hk o hc hs _) (checkParamK_iff.mp hc).1 hJc hcond hP

/-- **G0K-R⁺ (`d > 0`).** The embedding is real, so the log coefficients are real: one real antiderivative `F` on
all of `J`, equal to the real log form `Re v(τ) + Σ σ(cᵢ)·log|Gᵢ(τ)|` up to **one** constant on `J \ Z` (no
jumps). -/
theorem g0k_e_real_pos (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    (hd : 0 < o.d) (σ : QF o.d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0) :
    ∃ Y : ℂ → ℂ, PowAlong p.n p.a J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧ ∃ C : ℝ,
        ∀ t ∈ J \ exclLF (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) J,
          F t = (g0kV σ (p.toG0K o.s) ic Y t).re +
            ((g0kTerms σ (p.toG0K o.s) ic Y).map fun cu => cu.1.re * Real.log ‖cu.2 t‖).sum + C := by
  obtain ⟨Y, hY, hE⟩ := g0k_e_along pr pr2 prF prG e p hp hk o w hc hs ic hi hr hJc hcond hP
  have hB := g0k_formB_of_eAlong hc hs hi σ hJo hJc hY fun t ht => ⟨(hE t ht).1, (hE t ht).2.1⟩
  have hreal : ∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ) := fun t ht => (hE t ht).2.2
  refine ⟨Y, hY, hreal, hB, ?_⟩
  set V := g0kV σ (p.toG0K o.s) ic Y
  set T := g0kTerms σ (p.toG0K o.s) ic Y
  obtain ⟨-, F, hF, hrest⟩ := formRe_of_formB hB hreal
  obtain ⟨ℓ, hℓ⟩ := contLogLF_exists hJo V T
  obtain ⟨-, hjump⟩ := hrest ℓ hℓ
  have hT : ∀ cu ∈ T, cu.1.im = 0 := fun cu hcu => by
    obtain ⟨cG, -, rfl⟩ := List.mem_map.1 hcu
    exact qf_real_of_pos hd σ cG.1
  -- `Re antiLF` is the real log form
  have hre : ∀ t ∈ J \ exclLF V T J, (antiLF V T ℓ t).re =
      (V t).re + (T.map fun cu => cu.1.re * Real.log ‖cu.2 t‖).sum := by
    intro t ht
    rw [antiLF, Complex.add_re, Complex.re_sum, list_sum_range T]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hexp := (hℓ i hi').2 t ht
    rw [Complex.mul_re, hT _ (getD_mem hi'), zero_mul, sub_zero, ← hexp, Complex.norm_exp, Real.log_exp]
  refine ⟨F, hF, ?_⟩
  rcases (J \ exclLF V T J).eq_empty_or_nonempty with hE0 | ⟨t₁, ht₁⟩
  · exact ⟨0, fun t ht => by rw [hE0] at ht; exact absurd ht (Set.notMem_empty t)⟩
  refine ⟨F t₁ - (antiLF V T ℓ t₁).re, fun t ht => ?_⟩
  obtain ⟨j, hj, hjeq⟩ := hjump t₁ ht₁ t ht
  rw [jumpLF_re_zero hT j hj] at hjeq
  rw [← hre t ht]
  linarith

/-- **G0K-R⁻ (`d < 0`).** The embedding is not real: the complex form, and its real reading with jumps
`−2π·Im σ(c)`. -/
theorem g0k_e_formRe_neg (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    (hd : o.d < 0) (σ : QF o.d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0) :
    ∃ Y : ℂ → ℂ, PowAlong p.n p.a J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) ∧
      FormRe J (fun t => realValAt t e) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) := by
  have _hd := hd
  obtain ⟨Y, hY, hE⟩ := g0k_e_along pr pr2 prF prG e p hp hk o w hc hs ic hi hr hJc hcond hP
  have hB := g0k_formB_of_eAlong hc hs hi σ hJo hJc hY fun t ht => ⟨(hE t ht).1, (hE t ht).2.1⟩
  have hreal : ∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ) := fun t ht => (hE t ht).2.2
  exact ⟨Y, hY, hreal, hB, formRe_of_formB hB hreal⟩

end Headlines

end Risch.Analytic.A6e

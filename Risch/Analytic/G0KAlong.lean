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

end Risch.Analytic.A6e

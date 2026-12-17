import Risch.Analytic.HypAlong
import Risch.Sqrt.Defs

/-!
# ADR 0069 §28: the τ step, certificates read through a meromorphic coordinate

v1's certificates **in `t`** (Sq's `g0` components, G0K's answers) read at a coordinate `τ(x)`: A6e-1's germ layer
(`germ_lvlFn`, `germ_rootFn`, `germ_certVal`, read at `x`) with `x` replaced by a meromorphic `τ`.

* **D-τN** `NonConstAt`, **D-τT** `termsComp`.
* **τ-M** meromorphy of the compositions; **τ-H/HK** their germs through a ring hom reading `x` as `τ`'s germ;
  **τ-E/T/NC** Sq's `evalAt` at a non-constant germ is such a hom; **τ-C** `certValAt` at `τ`'s germ;
  **τ-N** composed log arguments are eventually nonzero.

Every composed function is rational in `τ`, so meromorphy comes from field operations alone: no
meromorphic-after-meromorphic composition is needed (§28.1).

Definitions and statements signed off by the lead (ADR 0069 §28.8, 2026-12-16).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.Tau

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6e Risch.G0

/-! ## Definitions -/

/-- **D-τN.** `τ` is not eventually constant on a punctured neighbourhood of `s`. -/
def NonConstAt (s : ℂ) (τ : ℂ → ℂ) : Prop := ∀ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c

/-- **D-τT.** A log form's terms read through `τ`. -/
def termsComp (T : LTerms) (τ : ℂ → ℂ) : LTerms := T.map fun cu => (cu.1, fun w => cu.2 (τ w))

/-! ## Polynomials and `ℚ(x)` read through `τ` -/

/-- `ℚ(x)`'s representation as Mathlib's `RatFunc ℚ`. -/
abbrev eRF : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv

theorem eRF_x : eRF (Lvl.x 0) = RatFunc.X := Frac.toRF_X

/-- `lvlFn a` is `a`'s reduced numerator over its denominator, through `ℚ → ℂ`. -/
theorem lvlFn_eq (a : Lvl 0) (z : ℂ) :
    lvlFn a z = ((eRF a).num.map (algebraMap ℚ ℂ)).eval z / ((eRF a).denom.map (algebraMap ℚ ℂ)).eval z := rfl

/-- A polynomial over `ℂ` composed with `τ` has the germ `p(t)`, for `t` the germ of `τ`. -/
theorem germ_polyC_comp {s : ℂ} {τ : ℂ → ℂ} {t : M s} (hτ : GermOf s τ t) (p : ℂ[X]) :
    GermOf s (fun w => p.eval (τ w)) (p.eval₂ (algebraMap ℂ (M s)) t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (GermOf.finset_sum _ fun i _ => (GermOf.const (p.coeff i)).mul (hτ.pow i)).congr fun w => ?_
  rw [Polynomial.eval_eq_sum_range]

/-- A polynomial over `ℚ` composed with `τ` has the germ `p(t)`. -/
theorem germ_polyQ_comp {s : ℂ} {τ : ℂ → ℂ} {t : M s} (hτ : GermOf s τ t) (p : ℚ[X]) :
    GermOf s (fun w => (p.map (algebraMap ℚ ℂ)).eval (τ w)) (p.eval₂ (algebraMap ℚ (M s)) t) := by
  refine (germ_polyC_comp hτ _).congr_val ?_
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext_rat _ _

/-- A polynomial over `ℂ` composed with a meromorphic `τ` is meromorphic. -/
theorem polyC_comp_mero {s : ℂ} {τ : ℂ → ℂ} (hτ : MeromorphicAt τ s) (p : ℂ[X]) :
    MeromorphicAt (fun w => p.eval (τ w)) s := by
  have h : (fun w => p.eval (τ w)) = fun w => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * τ w ^ i := by
    funext w; rw [Polynomial.eval_eq_sum_range]
  rw [h]
  exact MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ s).mul (hτ.pow i)

/-- Through `φ`, `a` is its reduced numerator over its denominator, read at `φ x`. -/
theorem hom_eq_eval₂ {L : Type*} [Field L] [CharZero L] (φ : Lvl 0 →+* L) (a : Lvl 0) :
    φ a = (eRF a).num.eval₂ (algebraMap ℚ L) (φ (Lvl.x 0)) / (eRF a).denom.eval₂ (algebraMap ℚ L) (φ (Lvl.x 0)) := by
  let F : RatFunc ℚ →+* L := φ.comp eRF.symm.toRingHom
  have hA : ∀ b : Lvl 0, φ b = F (eRF b) := fun b => by simp [F]
  have hB : F.comp (algebraMap ℚ[X] (RatFunc ℚ)) = eval₂RingHom (algebraMap ℚ L) (φ (Lvl.x 0)) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim ((F.comp (algebraMap ℚ[X] (RatFunc ℚ))).comp
        Polynomial.C) ((eval₂RingHom (algebraMap ℚ L) (φ (Lvl.x 0))).comp Polynomial.C))
    · rw [RingHom.comp_apply, RatFunc.algebraMap_X, coe_eval₂RingHom, eval₂_X, hA, eRF_x]
  rw [hA, ← RatFunc.num_div_denom (eRF a), map_div₀]
  rw [show F (algebraMap ℚ[X] (RatFunc ℚ) (eRF a).num) = _ from congrArg (· (eRF a).num) hB,
    show F (algebraMap ℚ[X] (RatFunc ℚ) (eRF a).denom) = _ from congrArg (· (eRF a).denom) hB]
  simp only [coe_eval₂RingHom, RatFunc.num_div_denom]

/-! ## τ-H: germs of compositions, through a ring hom reading `x` as `τ`'s germ -/

/-- **τ-H** (`lvlFn`). -/
theorem germ_lvlFn_comp {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0)))
    (a : Lvl 0) : GermOf s (fun w => lvlFn a (τ w)) (φ a) := by
  rw [hom_eq_eval₂]
  exact ((germ_polyQ_comp hτ _).div (germ_polyQ_comp hτ _)).congr fun w => (lvlFn_eq a (τ w)).symm

/-- **τ-H** (`rootFn`). -/
theorem germ_rootFn_comp {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0)))
    (rs : RootSumX 0) (α : ℂ) : GermOf s (fun w => rootFn rs α (τ w)) (rootArg s φ rs α) := by
  set Q := CompPoly.CPolynomial.toPoly rs.S
  rw [rootArg, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  refine GermOf.finset_sum _ fun i _ => ?_
  rw [Polynomial.coeff_map]
  exact (germ_lvlFn_comp φ hτ _).mul ((GermOf.const α).pow i)

/-! ## τ-M: meromorphy of compositions -/

/-- **τ-M** (`lvlFn`). -/
theorem lvlFn_comp_mero (a : Lvl 0) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) :
    MeromorphicAt (fun w => lvlFn a (τ w)) s :=
  ((polyC_comp_mero hτ _).div (polyC_comp_mero hτ _)).congr (Eventually.of_forall fun w => (lvlFn_eq a (τ w)).symm)

/-- **τ-M** (`rootFn`). -/
theorem rootFn_comp_mero (rs : RootSumX 0) (α : ℂ) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) :
    MeromorphicAt (fun w => rootFn rs α (τ w)) s :=
  MeromorphicAt.fun_sum fun _ _ => (lvlFn_comp_mero _ hτ).mul (MeromorphicAt.const _ s)

/-- **τ-M** (`lvlKFn`). -/
theorem lvlKFn_comp_mero {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0)
    {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) :
    MeromorphicAt (fun w => lvlKFn σ a (τ w)) s :=
  ((polyC_comp_mero hτ ((CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).map σ)).div
    (polyC_comp_mero hτ ((CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).map σ))).congr
    (Eventually.of_forall fun w => by simp only [Pi.div_apply, lvlKFn, Polynomial.eval_map])

/-- `termsComp`'s members. -/
theorem mem_termsComp {T : LTerms} {τ : ℂ → ℂ} {cu : ℂ × (ℂ → ℂ)} :
    cu ∈ termsComp T τ ↔ ∃ cv ∈ T, cu = (cv.1, fun w => cv.2 (τ w)) := by
  simp only [termsComp, List.mem_map]
  exact ⟨fun ⟨cv, h, e⟩ => ⟨cv, h, e.symm⟩, fun ⟨cv, h, e⟩ => ⟨cv, h, e.symm⟩⟩

/-- **τ-M** (`baseTerms`). -/
theorem baseTerms_comp_mero {g : Lvl 0} (c : TowerIntegralCert Tower.base g) {τ : ℂ → ℂ} {s : ℂ}
    (hτ : MeromorphicAt τ s) : ∀ cu ∈ termsComp (baseTerms c) τ, MeromorphicAt cu.2 s := by
  intro cu hcu
  obtain ⟨cv, hcv, rfl⟩ := mem_termsComp.1 hcu
  rcases mem_baseTerms.1 hcv with ⟨cw, -, rfl⟩ | ⟨rs, -, α, -, rfl⟩
  · exact lvlFn_comp_mero _ hτ
  · exact rootFn_comp_mero rs α hτ

/-- At a non-constant germ, no nonzero polynomial over `ℂ` vanishes (`ℂ` is algebraically closed). -/
theorem eval₂_ne_zero {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) {q : ℂ[X]} (hq : q ≠ 0) :
    q.eval₂ (algebraMap ℂ (M s)) t ≠ 0 := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := q))]
  rw [eval₂_mul, eval₂_C, eval₂_multiset_prod]
  refine mul_ne_zero ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hq)) (Multiset.prod_ne_zero ?_)
  simp only [Multiset.map_map, Function.comp_apply, Multiset.mem_map, not_exists, not_and]
  intro r _ h0
  rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at h0
  exact ht ⟨r, h0.symm⟩

/-! ## τ-HK: G0K's reading over `k` -/

section K

variable {k : Type} [Field k] [DecidableEq k] [CharZero k]

/-- **τ-HK.** -/
theorem germ_lvlKFn_comp (σ : k →+* ℂ) {s : ℂ}
    {τ : ℂ → ℂ} (ψ : LvlK k 0 →+* M s) (hc : ∀ c : k, ψ (LvlK.const c) = algebraMap ℂ (M s) (σ c))
    (hτ : GermOf s τ (ψ (LvlK.x 0))) (a : LvlK k 0) : GermOf s (fun w => lvlKFn σ a (τ w)) (ψ a) := by
  let e : LvlK k 0 ≃+* RatFunc k := Frac.toRFEquiv
  let F : RatFunc k →+* M s := ψ.comp e.symm.toRingHom
  have hA : ∀ b : LvlK k 0, ψ b = F (e b) := fun b => by simp [F]
  have hB : F.comp (algebraMap k[X] (RatFunc k)) =
      eval₂RingHom ((algebraMap ℂ (M s)).comp σ) (ψ (LvlK.x 0)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, RatFunc.algebraMap_C, coe_eval₂RingHom, eval₂_C,
        RingHom.comp_apply, ← hc]
      show ψ (e.symm (RatFunc.C c)) = _
      rw [e.symm_apply_eq.2 (Frac.toRF_C c).symm]
      rfl
    · rw [RingHom.comp_apply, RatFunc.algebraMap_X, coe_eval₂RingHom, eval₂_X]
      show ψ (e.symm RatFunc.X) = _
      rw [e.symm_apply_eq.2 (Frac.toRF_X (K := k)).symm]
      rfl
  have hea : e a = algebraMap k[X] (RatFunc k) (CompPoly.CPolynomial.toPoly (show Frac k from a).1.num) /
      algebraMap k[X] (RatFunc k) (CompPoly.CPolynomial.toPoly (show Frac k from a).1.den) := rfl
  have hB' := fun p => DFunLike.congr_fun hB p
  simp only [RingHom.comp_apply, coe_eval₂RingHom] at hB'
  rw [hA, hea, map_div₀, hB', hB', ← Polynomial.eval₂_map, ← Polynomial.eval₂_map]
  exact ((germ_polyC_comp hτ _).div (germ_polyC_comp hτ _)).congr fun w => by
    simp only [lvlKFn, Polynomial.eval_map]

/-- Non-vacuity of τ-HK: for a non-constant germ `t` and any `σ`, the hom `k(x) → M s`, `x ↦ t`, constants through
`σ`, exists. -/
theorem homAtK_hyp (σ : k →+* ℂ) {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) :
    nonZeroDivisors k[X] ≤
      Submonoid.comap (eval₂RingHom ((algebraMap ℂ (M s)).comp σ) t) (nonZeroDivisors (M s)) := fun p hp => by
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, coe_eval₂RingHom, ← Polynomial.eval₂_map]
  exact eval₂_ne_zero ht ((Polynomial.map_ne_zero_iff σ.injective).2 (nonZeroDivisors.ne_zero hp))

/-- The hom `k(x) → M s`, `x ↦ t`, constants through `σ`. -/
def homAtK (σ : k →+* ℂ) {s : ℂ} (t : M s) (ht : t ∉ (algebraMap ℂ (M s)).range) : LvlK k 0 →+* M s :=
  (RatFunc.liftRingHom (eval₂RingHom ((algebraMap ℂ (M s)).comp σ) t) (homAtK_hyp σ ht)).comp
    (Frac.toRFEquiv : LvlK k 0 ≃+* RatFunc k).toRingHom

theorem homAtK_apply (σ : k →+* ℂ) {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) (a : LvlK k 0) :
    homAtK σ t ht a = RatFunc.liftRingHom (eval₂RingHom ((algebraMap ℂ (M s)).comp σ) t) (homAtK_hyp σ ht)
      (Frac.toRF (show Frac k from a)) := rfl

theorem homAtK_x (σ : k →+* ℂ) {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) :
    homAtK σ t ht (LvlK.x 0) = t := by
  rw [homAtK_apply, show (show Frac k from LvlK.x 0) = Frac.X from rfl, Frac.toRF_X, ← RatFunc.algebraMap_X, ← div_one (algebraMap k[X] (RatFunc k) Polynomial.X),
    ← map_one (algebraMap k[X] (RatFunc k)), RatFunc.liftRingHom_apply_div]
  simp

theorem homAtK_const (σ : k →+* ℂ) {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) (c : k) :
    homAtK σ t ht (LvlK.const c) = algebraMap ℂ (M s) (σ c) := by
  rw [homAtK_apply, show (show Frac k from LvlK.const c) = Frac.C c from rfl, Frac.toRF_C, ← RatFunc.algebraMap_C, ← div_one (algebraMap k[X] (RatFunc k) (Polynomial.C c)),
    ← map_one (algebraMap k[X] (RatFunc k)), RatFunc.liftRingHom_apply_div]
  simp

end K

/-! ## τ-E, τ-T, τ-NC: Sq's `evalAt` at a non-constant germ is a ring hom -/

/-- The same over `ℚ`. -/
theorem eval₂Q_ne_zero {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) {q : ℚ[X]} (hq : q ≠ 0) :
    q.eval₂ (algebraMap ℚ (M s)) t ≠ 0 := by
  have h := eval₂_ne_zero ht ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hq)
  rwa [Polynomial.eval₂_map, show (algebraMap ℂ (M s)).comp (algebraMap ℚ ℂ) = algebraMap ℚ (M s) from
    RingHom.ext_rat _ _] at h

theorem homAt_hyp {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) :
    nonZeroDivisors ℚ[X] ≤ Submonoid.comap (eval₂RingHom (algebraMap ℚ (M s)) t) (nonZeroDivisors (M s)) :=
  fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact eval₂Q_ne_zero ht (nonZeroDivisors.ne_zero hp)

/-- The ring hom `ℚ(x) → M s`, `x ↦ t`, for a non-constant germ `t`. -/
def homAt {s : ℂ} (t : M s) (ht : t ∉ (algebraMap ℂ (M s)).range) : Lvl 0 →+* M s :=
  (RatFunc.liftRingHom (eval₂RingHom (algebraMap ℚ (M s)) t) (homAt_hyp ht)).comp eRF.toRingHom

theorem homAt_apply {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) (g : Lvl 0) :
    homAt t ht g = RatFunc.liftRingHom (eval₂RingHom (algebraMap ℚ (M s)) t) (homAt_hyp ht) (eRF g) := rfl

/-- **τ-E.** -/
theorem evalAt_eq_hom {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) :
    ∃ φ : Lvl 0 →+* M s, φ (Lvl.x 0) = t ∧ ∀ g : Lvl 0, Risch.Sqrt.evalAt ℂ t g = φ g := by
  have hc : (algebraMap ℂ (M s)).comp (algebraMap ℚ ℂ) = algebraMap ℚ (M s) := RingHom.ext_rat _ _
  refine ⟨homAt t ht, ?_, fun g => ?_⟩
  · rw [homAt_apply, eRF_x, ← RatFunc.algebraMap_X, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X),
      ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), RatFunc.liftRingHom_apply_div]
    simp
  · rw [homAt_apply, show eRF g = algebraMap ℚ[X] (RatFunc ℚ) (CompPoly.CPolynomial.toPoly (show Frac ℚ from g).1.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (CompPoly.CPolynomial.toPoly (show Frac ℚ from g).1.den) from rfl,
      RatFunc.liftRingHom_apply_div]
    simp only [Risch.Sqrt.evalAt, CompPoly.CPolynomial.eval₂_toPoly, hc, coe_eval₂RingHom]

/-- **τ-T.** -/
theorem not_const_of_param {s : ℂ} {t : M s} (X : Lvl 0) (h : Risch.Sqrt.evalAt ℂ t X = Analytic.X s) :
    t ∉ (algebraMap ℂ (M s)).range := by
  rintro ⟨c, rfl⟩
  apply Analytic.X_not_const s
  rw [← h]
  have hc : ∀ p : ℚ[X], p.eval₂ ((algebraMap ℂ (M s)).comp (algebraMap ℚ ℂ)) (algebraMap ℂ (M s) c) =
      algebraMap ℂ (M s) (p.eval₂ (algebraMap ℚ ℂ) c) := fun p => by
    rw [Polynomial.hom_eval₂]
  refine ⟨(CompPoly.CPolynomial.toPoly (show Frac ℚ from X).1.num).eval₂ (algebraMap ℚ ℂ) c /
    (CompPoly.CPolynomial.toPoly (show Frac ℚ from X).1.den).eval₂ (algebraMap ℚ ℂ) c, ?_⟩
  simp only [Risch.Sqrt.evalAt, CompPoly.CPolynomial.eval₂_toPoly, hc, map_div₀]

/-- **τ-NC.** -/
theorem nonConst_of_germ {s : ℂ} {τ : ℂ → ℂ} {t : M s} (h : GermOf s τ t)
    (ht : t ∉ (algebraMap ℂ (M s)).range) : NonConstAt s τ := by
  intro c
  by_contra hc
  rw [Filter.not_frequently] at hc
  apply ht
  refine ⟨c, GermOf.unique ⟨h.mero, ?_⟩ h⟩
  obtain ⟨hc', e⟩ := GermOf.const (z := s) c
  rw [e]
  exact (mk_eq_mk s _ _).2 (hc.mono fun w hw => (not_not.1 hw).symm)

/-! ## τ-C: Sq's `certValAt` at `τ`'s germ -/

/-- A level-0 certificate's log terms read through `τ`: their germ is the certificate's value through `φ` minus
`(φ v)′`. -/
theorem germ_certVal_comp {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0))) {g : Lvl 0}
    (c : TowerIntegralCert Tower.base g) :
    GermOf s (fun w => ((termsComp (baseTerms c) τ).map fun cu => cu.1 * logDeriv cu.2 w).sum)
      (certVal ℂ φ c - (φ c.v)′) := by
  classical
  have hval : certVal ℂ φ c - (φ c.v)′ =
      (c.logs.map fun cu => ((cu.1 : ℚ) : M s) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M s) α * Differential.logDeriv (rootArg s φ rs α)).sum := by
    rw [certVal]; abel_nf; rfl
  rw [hval]
  refine (GermOf.add (GermOf.list_sum c.logs fun cv _ =>
      (GermOf.ratCast (z := s) cv.1).mul (germ_lvlFn_comp φ hτ cv.2).logDeriv)
    (GermOf.list_sum c.roots fun rs _ => GermOf.finset_sum (rootsC rs) fun α _ =>
      (GermOf.const α).mul (germ_rootFn_comp φ hτ rs α).logDeriv)).congr fun w => ?_
  simp only [termsComp, baseTerms, List.map_append, List.sum_append, List.map_map, List.flatMap, List.map_flatten,
    List.sum_flatten, Function.comp_def]
  congr 1
  congr 1
  refine List.map_congr_left fun rs _ => ?_
  exact (Finset.sum_map_toList (rootsC rs) _).symm

/-- Sq's `certValAt` through a ring hom agreeing with `evalAt` is F3's `certVal`. -/
theorem certValAt_eq_certVal {s : ℂ} {t : M s} (φ : Lvl 0 →+* M s) (hev : ∀ g, Risch.Sqrt.evalAt ℂ t g = φ g)
    (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)) :
    Risch.Sqrt.certValAt ℂ t v logs roots = certVal ℂ φ (⟨v, logs, roots⟩ : TowerIntegralCert Tower.base 0) := by
  simp only [Risch.Sqrt.certValAt, certVal, hev, map_ratCast, Polynomial.eval_map, Polynomial.eval₂_eq_sum]

/-- **τ-C.** -/
theorem germ_certValAt_comp {s : ℂ} {τ : ℂ → ℂ} {t : M s} (hτ : GermOf s τ t)
    (ht : t ∉ (algebraMap ℂ (M s)).range) (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)) :
    GermOf s (fun w => deriv (fun u => lvlFn v (τ u)) w +
        ((termsComp (baseTerms (g := 0) ⟨v, logs, roots⟩) τ).map fun cu => cu.1 * logDeriv cu.2 w).sum)
      (Risch.Sqrt.certValAt ℂ t v logs roots) := by
  obtain ⟨φ, hφx, hev⟩ := evalAt_eq_hom ht
  have hτ' : GermOf s τ (φ (Lvl.x 0)) := hφx ▸ hτ
  refine ((germ_lvlFn_comp φ hτ' v).deriv.add (germ_certVal_comp φ hτ' ⟨v, logs, roots⟩)).congr_val ?_
  rw [certValAt_eq_certVal φ hev]
  abel

/-! ## τ-N: composed terms are not identically zero (discharges `hnz`) -/

/-- A nonzero polynomial composed with a non-constant meromorphic `τ` is eventually nonzero. -/
theorem poly_comp_eventually_ne {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ)
    {r : ℂ[X]} (hr : r ≠ 0) : ∀ᶠ w in 𝓝[≠] s, r.eval (τ w) ≠ 0 := by
  classical
  have hc : ∀ c ∈ r.roots.toFinset, ∀ᶠ w in 𝓝[≠] s, τ w ≠ c := fun c _ => by
    rcases (hτ.sub (MeromorphicAt.const c s)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨w, hw1, hw2⟩ := ((hnc c).and_eventually h).exists
      exact absurd (sub_eq_zero.1 hw2) hw1
    · exact h.mono fun w hw => sub_ne_zero.1 hw
  exact ((Filter.eventually_all_finset _).2 hc).mono fun w hw h0 =>
    hw (τ w) (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hr).2 h0)) rfl

/-- **τ-N** (`comp_eventually_ne`). -/
theorem comp_eventually_ne {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ)
    {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∀ᶠ w in 𝓝[≠] s, p.eval (τ w) / q.eval (τ w) ≠ 0 :=
  ((poly_comp_eventually_ne hτ hnc hp).and (poly_comp_eventually_ne hτ hnc hq)).mono fun _ h => div_ne_zero h.1 h.2

/-- `id` is non-constant everywhere. -/
theorem nonConstAt_id (z₀ : ℂ) : NonConstAt z₀ id := nonConst_of_germ GermOf.X (Analytic.X_not_const z₀)

/-- τ-N for `U` agreeing with `p/q` off the zeros of `q` (the form `rootFn` has; see `rootFn_rational'`). -/
theorem comp_hnz' {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {U : ℂ → ℂ}
    (hU : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → U z = p.eval z / q.eval z)
    (h0 : ∃ z₀, ∃ᶠ w in 𝓝[≠] z₀, U w ≠ 0) :
    ∀ᶠ w in 𝓝[≠] s, U (τ w) ≠ 0 := by
  obtain ⟨p, q, hq, hpq⟩ := hU
  have hp : p ≠ 0 := by
    rintro rfl
    obtain ⟨z₀, hz⟩ := h0
    obtain ⟨w, hw1, hw2⟩ := (hz.and_eventually
      (poly_comp_eventually_ne (MeromorphicAt.id z₀) (nonConstAt_id z₀) hq)).exists
    exact hw1 (by rw [hpq w hw2]; simp)
  exact ((poly_comp_eventually_ne hτ hnc hq).and (comp_eventually_ne hτ hnc hp hq)).mono fun w h => by
    rw [hpq _ h.1]; exact h.2

/-- **τ-N** (`comp_hnz`). -/
theorem comp_hnz {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {U : ℂ → ℂ}
    (hU : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, U z = p.eval z / q.eval z) (h0 : ∃ z₀, ∃ᶠ w in 𝓝[≠] z₀, U w ≠ 0) :
    ∀ᶠ w in 𝓝[≠] s, U (τ w) ≠ 0 :=
  let ⟨p, q, hq, h⟩ := hU
  comp_hnz' hτ hnc ⟨p, q, hq, fun z _ => h z⟩ h0

/-- **τ-N** (`lvlFn_rational`). -/
theorem lvlFn_rational (a : Lvl 0) : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, lvlFn a z = p.eval z / q.eval z :=
  ⟨_, _, (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 (RatFunc.denom_ne_zero _), lvlFn_eq a⟩

/-- `p/q` off the zeros of `q`: closed under sums and constant multiples. -/
theorem ratOff_add {U V : ℂ → ℂ} (hU : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → U z = p.eval z / q.eval z)
    (hV : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → V z = p.eval z / q.eval z) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → U z + V z = p.eval z / q.eval z := by
  obtain ⟨p₁, q₁, hq₁, h₁⟩ := hU
  obtain ⟨p₂, q₂, hq₂, h₂⟩ := hV
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, fun z hz => ?_⟩
  rw [eval_mul] at hz
  rw [h₁ z (left_ne_zero_of_mul hz), h₂ z (right_ne_zero_of_mul hz), div_add_div _ _ (left_ne_zero_of_mul hz)
    (right_ne_zero_of_mul hz)]
  simp only [eval_add, eval_mul]
  ring

theorem ratOff_sum {ι : Type*} (S : Finset ι) {U : ι → ℂ → ℂ}
    (hU : ∀ i ∈ S, ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → U i z = p.eval z / q.eval z) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → ∑ i ∈ S, U i z = p.eval z / q.eval z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, fun z _ => by simp⟩
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ratOff_add (hU i (Finset.mem_insert_self i S)) (ih fun j hj => hU j (Finset.mem_insert_of_mem hj))

/-- `rootFn rs α` agrees with a ratio `p/q` off the zeros of `q`. (The pointwise form, `rootFn_rational`, is
false: at a pole of one coefficient `lvlFn` reads `0` there while the sum's reduced form has a pole; §28.9.) -/
theorem rootFn_rational' (rs : RootSumX 0) (α : ℂ) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → rootFn rs α z = p.eval z / q.eval z := by
  refine ratOff_sum _ fun k _ => ?_
  obtain ⟨p, q, hq, h⟩ := lvlFn_rational ((CompPoly.CPolynomial.toPoly rs.S).coeff k)
  exact ⟨p * Polynomial.C (α ^ k), q, hq, fun z _ => by rw [h z, eval_mul, eval_C, div_mul_eq_mul_div]⟩

/-- **τ-N′, the denominator made explicit** (§28.10, condition 1). The `q` of `rootFn_rational'` can be taken as the
**unreduced** common denominator `Q = ∏ₖ den(cₖ)` of `S`'s coefficients `cₖ` (each reduced, through `ℚ → ℂ`), not the
reduced denominator of the sum: `Q ≠ 0`, and `rootFn rs α` is `p/Q` wherever `Q ≠ 0`. -/
theorem rootFn_rational_den (rs : RootSumX 0) (α : ℂ) :
    let N := (CompPoly.CPolynomial.toPoly rs.S).natDegree
    let D := fun k => ((eRF ((CompPoly.CPolynomial.toPoly rs.S).coeff k)).denom.map (algebraMap ℚ ℂ))
    (∏ k ∈ Finset.range (N + 1), D k) ≠ 0 ∧ ∃ p : ℂ[X], ∀ z, (∏ k ∈ Finset.range (N + 1), D k).eval z ≠ 0 →
      rootFn rs α z = p.eval z / (∏ k ∈ Finset.range (N + 1), D k).eval z := by
  intro N D
  set c := fun k => (CompPoly.CPolynomial.toPoly rs.S).coeff k
  set Nm := fun k => ((eRF (c k)).num.map (algebraMap ℚ ℂ))
  have hD : ∀ k, D k ≠ 0 := fun k =>
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 (RatFunc.denom_ne_zero _)
  refine ⟨Finset.prod_ne_zero_iff.2 fun k _ => hD k, ∑ k ∈ Finset.range (N + 1),
    Nm k * Polynomial.C (α ^ k) * ∏ j ∈ (Finset.range (N + 1)).erase k, D j, fun z hz => ?_⟩
  rw [Polynomial.eval_prod] at hz
  have hz' : ∀ k ∈ Finset.range (N + 1), (D k).eval z ≠ 0 := fun k hk => (Finset.prod_ne_zero_iff.1 hz) k hk
  rw [rootFn, Polynomial.eval_finsetSum, Polynomial.eval_prod, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [lvlFn_eq, ← Finset.mul_prod_erase _ _ hk, eval_mul, eval_mul, eval_C, Polynomial.eval_prod]
  have h1 := hz' k hk
  have h2 : ∏ j ∈ (Finset.range (N + 1)).erase k, (D j).eval z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj => hz' j (Finset.mem_of_mem_erase hj)
  change (Nm k).eval z / (D k).eval z * α ^ k = _
  field_simp

end Risch.Analytic.Tau

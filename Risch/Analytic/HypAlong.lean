import Risch.Analytic.LogForm
import Risch.Analytic.Coverage2P
import Risch.Analytic.Coverage2b
import Risch.Analytic.TrigGerm2
import Risch.Route.BridgeHypK

/-!
# ADR 0069 stage A6e-1: form (b) for the Hyp, HypB and HypK routes

The interval reading ("form (b)") of A7's pointwise answers for the three hyperelliptic families, in complex form
(ADR 0069 §2.2 item 4, as AC-2a): along any branch `Y` of `y² = P` continued over an open preconnected `J ⊆ ℝ` where
the source integrand is analytic, the complete certificate's antiderivative is one antiderivative on all of `J` up to
locally constant jumps in `span_ℤ {2πi·c}` across a closed discrete excluded set (A6e-C, `LogForm.lean`).

* **D-F** (`lvlFn`, `lvlKFn`, `rootFn`, `baseTerms`): level-0 elements and root-sum terms as functions.
* **D-HB** `HypAlong`, **D-HS** `hypSrcFn`, **D-HF** (`hypV`, `hypTerms`, `hypBV`, `hypBTerms`, `hypKV`, `hypKTerms`).
* **A6e-H/B/K** `hyp_along`, `hypB_along`, `hypK_along`: the family statements, for every continued branch (and for
  HypK every embedding `σ` of `ℚ(√d)`).
* The hypothesis `hnz` discharged for every run answer (the lead's §18.11 item 1): `hyp_hnz`, `hypB_hnz`, `hypK_hnz`
  (from `checkTowerIntegral`'s `uᵢ ≠ 0` and `rootOkG`, and from `checkCurve`: A7's `logArg_ne_zero`,
  `rootArg_ne_zero`, `hypB_pair_ne_zero`, `hypK_pair_ne_zero`).

The proofs read the families' structure forms (S-E7d: `rischHyp_fullCert` and its siblings) in a realization along
the branch: at each `t ∈ J`, `ℂ(X, Y_t)` inside the germ field `M t` (`hypReal_of`, the bridge's construction).

Definitions and statements signed off by the lead (ADR 0069 §18.11, 2026-12-15).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route
  Risch.G0 Risch.HypK Risch.G0K Risch.Interval Risch.Trig

/-! ## D-F: level-0 elements and root-sum terms as functions -/

/-- **D-F0.** A level-0 element as a function of `z` (AC-1's `ratFnC`). -/
def lvlFn (a : Lvl 0) : ℂ → ℂ := AC1.ratFnC (show Frac ℚ from a).1

/-- **D-FK.** A level-0 element over `k` as a function of `z`, coefficients through `σ : k →+* ℂ`. -/
def lvlKFn {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0) (z : ℂ) : ℂ :=
  (CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).eval₂ σ z /
    (CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).eval₂ σ z

/-- **D-FR.** The root-sum term `S_rs(α)` as a function of `z` (A5a's `rootArg`, read along `z`). -/
def rootFn (rs : RootSumX 0) (α : ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ((CompPoly.CPolynomial.toPoly rs.S).natDegree + 1),
    lvlFn ((CompPoly.CPolynomial.toPoly rs.S).coeff k) z * α ^ k

/-- **D-FB.** A level-0 certificate's log terms as functions (AC-2b's `certTerms`, read along `z`). -/
def baseTerms {g : Lvl 0} (c : TowerIntegralCert Tower.base g) : LTerms :=
  c.logs.map (fun cu => (((cu.1 : ℚ) : ℂ), lvlFn cu.2)) ++
    c.roots.flatMap fun rs => (rootsC rs).toList.map fun α => (α, rootFn rs α)

/-! ## D-H: branches, the source integrand, the families' log forms -/

/-- **D-HB.** `Y` is a branch of `y² = P` continued along `J`: analytic at every point of `J`, with `Y² = P` near it. -/
def HypAlong (P : Lvl 0) (J : Set ℝ) (Y : ℂ → ℂ) : Prop :=
  ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = lvlFn P z

/-- **D-HS.** The source integrand along `Y` (`HypRealization.srcVal`, generators read as `0`). -/
def hypSrcFn (inp : HypInput) (Y : ℂ → ℂ) (z : ℂ) : ℂ := inp.src.eval z (Y z) (fun _ => 0)

/-- **D-HF (Hyp).** `∫A + (h + b)·Y` (A7's D-AH) as a log form along `Y`. -/
def hypV {inp : HypInput} (f : HypFull inp) (Y : ℂ → ℂ) (z : ℂ) : ℂ := lvlFn f.base.v z + lvlFn f.odd z * Y z

def hypTerms {inp : HypInput} (f : HypFull inp) : LTerms := baseTerms f.base

/-- **D-HF (HypB).** `∫A + w·Y + Σ c·(log(a + bY) − log(a − bY))` (A7's D-AB). -/
def hypBV {inp : HypInput} (f : HypBFull inp) (Y : ℂ → ℂ) (z : ℂ) : ℂ := lvlFn f.base.v z + lvlFn f.w z * Y z

def hypBTerms {inp : HypInput} (f : HypBFull inp) (Y : ℂ → ℂ) : LTerms :=
  baseTerms f.base ++ (nzB f.logs).flatMap fun l =>
    [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * Y z),
     (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)]

/-- **D-HF (HypK).** As HypB over `k(x)`, through `σ : k →+* ℂ` (A7's D-AK). -/
def hypKV {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput} (f : HypKFull k inp)
    (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlFn f.base.v z + lvlKFn σ f.w z * Y z

def hypKTerms {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput} (f : HypKFull k inp)
    (Y : ℂ → ℂ) : LTerms :=
  baseTerms f.base ++ (nzK f.logs).flatMap fun l =>
    [(σ l.c, fun z => lvlKFn σ l.a z + lvlKFn σ l.b z * Y z),
     (-σ l.c, fun z => lvlKFn σ l.a z - lvlKFn σ l.b z * Y z)]

/-! ## Germs of functions -/

/-- `a` is the germ at `z` of the function `f` (meromorphic there). -/
def GermOf (z : ℂ) (f : ℂ → ℂ) (a : M z) : Prop := ∃ h : MeromorphicAt f z, a = mk z f h

namespace GermOf

variable {z : ℂ} {f g : ℂ → ℂ} {a b : M z}

theorem mero (h : GermOf z f a) : MeromorphicAt f z := h.1

theorem of_analytic (hf : AnalyticAt ℂ f z) : GermOf z f (mk z f hf.meromorphicAt) := ⟨_, rfl⟩

theorem const (c : ℂ) : GermOf z (fun _ => c) (algebraMap ℂ (M z) c) := ⟨MeromorphicAt.const c z, rfl⟩

theorem ratCast (q : ℚ) : GermOf z (fun _ => (q : ℂ)) (q : M z) := by
  have h := const (z := z) (q : ℂ)
  rwa [map_ratCast] at h

theorem X : GermOf z id (Analytic.X z) := ⟨MeromorphicAt.id z, rfl⟩

theorem zero : GermOf z (fun _ => 0) (0 : M z) := ⟨MeromorphicAt.const 0 z, rfl⟩

theorem add (ha : GermOf z f a) (hb : GermOf z g b) : GermOf z (fun w => f w + g w) (a + b) := by
  obtain ⟨hf, rfl⟩ := ha; obtain ⟨hg, rfl⟩ := hb; exact ⟨hf.add hg, mk_add z hf hg⟩

theorem mul (ha : GermOf z f a) (hb : GermOf z g b) : GermOf z (fun w => f w * g w) (a * b) := by
  obtain ⟨hf, rfl⟩ := ha; obtain ⟨hg, rfl⟩ := hb; exact ⟨hf.mul hg, mk_mul z hf hg⟩

theorem neg (ha : GermOf z f a) : GermOf z (fun w => -f w) (-a) := by
  obtain ⟨hf, rfl⟩ := ha; exact ⟨hf.neg, mk_neg z hf⟩

theorem sub (ha : GermOf z f a) (hb : GermOf z g b) : GermOf z (fun w => f w - g w) (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

theorem pow (ha : GermOf z f a) (n : ℕ) : GermOf z (fun w => f w ^ n) (a ^ n) := by
  obtain ⟨hf, rfl⟩ := ha; exact ⟨hf.pow n, mk_pow z hf n⟩

theorem inv (ha : GermOf z f a) : GermOf z (fun w => (f w)⁻¹) a⁻¹ := by
  obtain ⟨hf, rfl⟩ := ha; exact ⟨hf.inv, A6.mk_inv' hf⟩

theorem div (ha : GermOf z f a) (hb : GermOf z g b) : GermOf z (fun w => f w / g w) (a / b) := by
  simpa [div_eq_mul_inv] using ha.mul hb.inv

theorem deriv (ha : GermOf z f a) : GermOf z (_root_.deriv f) (a′) := by
  obtain ⟨hf, rfl⟩ := ha; exact ⟨hf.deriv, deriv_mk z f hf⟩

theorem logDeriv (ha : GermOf z f a) : GermOf z (_root_.logDeriv f) (Differential.logDeriv a) := by
  obtain ⟨hf, rfl⟩ := ha; exact ⟨hf.logDeriv, A6c.logDeriv_mk hf⟩

theorem congr (ha : GermOf z f a) (hfg : ∀ w, f w = g w) : GermOf z g a := by
  obtain ⟨hf, rfl⟩ := ha
  exact ⟨hf.congr (Eventually.of_forall hfg), (mk_eq_mk z _ _).2 (Eventually.of_forall hfg)⟩

theorem congr_val (ha : GermOf z f a) (hab : a = b) : GermOf z f b := hab ▸ ha

theorem list_sum {α : Type*} (l : List α) {F : α → ℂ → ℂ} {A : α → M z}
    (h : ∀ x ∈ l, GermOf z (F x) (A x)) :
    GermOf z (fun w => (l.map fun x => F x w).sum) (l.map A).sum := by
  induction l with
  | nil => simpa using (zero (z := z))
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {A : ι → M z}
    (h : ∀ i ∈ s, GermOf z (F i) (A i)) :
    GermOf z (fun w => ∑ i ∈ s, F i w) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (z := z))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Two functions with the same germ agree on a punctured neighbourhood. -/
theorem eventuallyEq (ha : GermOf z f a) (hb : GermOf z g a) : f =ᶠ[𝓝[≠] z] g := by
  obtain ⟨hf, h1⟩ := ha; obtain ⟨hg, h2⟩ := hb
  exact (mk_eq_mk z hf hg).1 (h1.symm.trans h2)

/-- A nonzero germ's function is not identically zero near `z`. -/
theorem frequently_ne (ha : GermOf z f a) (h0 : a ≠ 0) : ∃ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  obtain ⟨hf, rfl⟩ := ha
  exact (AC2.ev_ne_of_mk_ne hf h0).frequently

/-- The germ of a function analytic at `z` determines its value there. -/
theorem eventually_nhds (ha : GermOf z f a) (hb : GermOf z g a) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    ∀ᶠ w in 𝓝 z, f w = g w := by
  obtain ⟨hf', h1⟩ := ha; obtain ⟨hg', h2⟩ := hb
  exact A6b.eq_nhds_of_mk hf hg (h1.symm.trans h2)

end GermOf

/-- `lvlFn` is meromorphic everywhere. -/
theorem lvlFn_mero (a : Lvl 0) (z : ℂ) : MeromorphicAt (lvlFn a) z := AC1.ratFnC_mero _ z

/-- Every ring hom out of `ℚ(x)` reading `x` as `z` reads `a` as the germ of `lvlFn a`. -/
theorem germ_lvlFn {z : ℂ} (φ : Lvl 0 →+* M z) (hx : φ (Lvl.x 0) = Analytic.X z) (a : Lvl 0) :
    GermOf z (lvlFn a) (φ a) := by
  have hext : φ = (AC1.Φ z).comp Frac.toRFHom := by
    apply RingHom.ext; intro b
    refine RingHom.mem_eqLocusField.1
      (Lvl.mem_of_gens (RingHom.eqLocusField φ ((AC1.Φ z).comp Frac.toRFHom)) (fun i => ?_) b)
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi, Lvl.gens_zero, RingHom.mem_eqLocusField, hx]
    show Analytic.X z = AC1.Φ z (Frac.toRF Frac.X)
    rw [Frac.toRF_X, ← RatFunc.algebraMap_X, AC1.Φ_alg]
    simp [AC1.φQ]
  rw [hext]
  exact ⟨lvlFn_mero a z, (AC1.mk_ratFnC z a.1).symm⟩

/-- Through such a `φ`, the root-sum term `S_rs(α)` is the germ of `rootFn rs α`. -/
theorem germ_rootFn {z : ℂ} (φ : Lvl 0 →+* M z) (hx : φ (Lvl.x 0) = Analytic.X z) (rs : RootSumX 0) (α : ℂ) :
    GermOf z (rootFn rs α) (rootArg z φ rs α) := by
  set Q := CompPoly.CPolynomial.toPoly rs.S
  rw [rootArg, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  refine GermOf.finset_sum _ fun i _ => ?_
  rw [Polynomial.coeff_map]
  exact (germ_lvlFn φ hx _).mul ((GermOf.const α).pow i)

/-- The source expression along `Y`: its germ is the expression read at `(X, Y)`. -/
theorem germ_src {z : ℂ} {Y : ℂ → ℂ} {y : M z} (hY : GermOf z Y y) (v : XYExpr) :
    GermOf z (fun w => v.eval w (Y w) (fun _ => 0)) (v.eval (Analytic.X z) y (fun _ => 0)) := by
  induction v with
  | x => exact GermOf.X
  | y => exact hY
  | gen _ => exact GermOf.zero
  | rat q => exact GermOf.ratCast q
  | add a b iha ihb => exact iha.add ihb
  | neg a iha => exact iha.neg
  | mul a b iha ihb => exact iha.mul ihb
  | inv a iha => exact iha.inv
  | pow a n iha => exact iha.pow n

/-- `baseTerms`'s members: the log terms and the root-sum terms. -/
theorem mem_baseTerms {g : Lvl 0} {c : TowerIntegralCert Tower.base g} {cu : ℂ × (ℂ → ℂ)} :
    cu ∈ baseTerms c ↔ (∃ cv ∈ c.logs, cu = (((cv.1 : ℚ) : ℂ), lvlFn cv.2)) ∨
      ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, cu = (α, rootFn rs α) := by
  simp only [baseTerms, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList]
  constructor
  · rintro (⟨cv, hcv, rfl⟩ | ⟨rs, hrs, α, hα, rfl⟩)
    · exact Or.inl ⟨cv, hcv, rfl⟩
    · exact Or.inr ⟨rs, hrs, α, hα, rfl⟩
  · rintro (⟨cv, hcv, rfl⟩ | ⟨rs, hrs, α, hα, rfl⟩)
    · exact Or.inl ⟨cv, hcv, rfl⟩
    · exact Or.inr ⟨rs, hrs, α, hα, rfl⟩

/-- A level-0 certificate's value through `φ` (reading `x` as `z`): `(φ v)′` plus the germ of the log terms' sum
`Σ c·U′/U` over `baseTerms`. -/
theorem germ_certVal {z : ℂ} (φ : Lvl 0 →+* M z) (hx : φ (Lvl.x 0) = Analytic.X z) {g : Lvl 0}
    (c : TowerIntegralCert Tower.base g) :
    GermOf z (fun w => ((baseTerms c).map fun cu => cu.1 * logDeriv cu.2 w).sum) (certVal ℂ φ c - (φ c.v)′) := by
  classical
  have hval : certVal ℂ φ c - (φ c.v)′ =
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M z) α * Differential.logDeriv (rootArg z φ rs α)).sum := by
    rw [certVal]; abel_nf; rfl
  rw [hval]
  refine (GermOf.add (GermOf.list_sum c.logs fun cv _ =>
      (GermOf.ratCast (z := z) cv.1).mul (germ_lvlFn φ hx cv.2).logDeriv)
    (GermOf.list_sum c.roots fun rs _ => GermOf.finset_sum (rootsC rs) fun α _ =>
      (GermOf.const α).mul (germ_rootFn φ hx rs α).logDeriv)).congr fun w => ?_
  simp only [baseTerms, List.map_append, List.sum_append, List.map_map, List.flatMap, List.map_flatten,
    List.sum_flatten, Function.comp_def]
  congr 1
  congr 1
  refine List.map_congr_left fun rs _ => ?_
  exact (Finset.sum_map_toList (rootsC rs) _).symm

/-- `baseTerms`'s functions are meromorphic everywhere. -/
theorem baseTerms_mero {g : Lvl 0} (c : TowerIntegralCert Tower.base g) :
    ∀ cu ∈ baseTerms c, ∀ z, MeromorphicAt cu.2 z := by
  intro cu hcu z
  rcases mem_baseTerms.1 hcu with ⟨cv, -, rfl⟩ | ⟨rs, -, α, -, rfl⟩
  · exact lvlFn_mero _ z
  · exact MeromorphicAt.fun_sum fun k _ => (lvlFn_mero _ z).mul (MeromorphicAt.const _ z)

/-! ## The realization along a branch -/

section Real

variable {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
  [CharZero L]

/-- **The realization `C(X, y)`** (the bridge's construction, `hyp_bridge`): in any differential field over `C` with
constants `C`, a differential `ev : ℚ(x) → L` reading `x` as `X` (`X′ = 1`) and `y` with `y² = ev P` give a
`D`-stable `K = C(X, y)` and a Hyp realization in `K` with `ev` and `y`. -/
theorem hypReal_of (inp : HypInput) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (ev : Lvl 0 →+* L)
    (hevD : ∀ a, ev ((Tower.base : Tower 0).D a) = (ev a)′) (X : L) (hevx : ev (Lvl.x 0) = X) (hX : X′ = 1)
    (y : L) (hrad : y ^ 2 = ev inp.P) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, (∀ a, ((R.ev a : K) : L) = ev a) ∧ ((R.y : K) : L) = y := by
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C L := ⟨fun c => by
    change (algebraMap C L c)′ = algebraMap C L ((0 : Derivation ℤ C C) c)
    rw [hconst, Derivation.zero_apply, map_zero]⟩
  set K := IntermediateField.adjoin C ({X, y} : Set L) with hKdef
  have hXK : X ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hyK : y ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hevK : ∀ a, ev a ∈ K := ev_mem ev K.toSubfield (by rw [hevx]; exact hXK)
  have hy' : y′ ∈ K := by
    by_cases hy0 : y = 0
    · rw [hy0, map_zero]; exact K.zero_mem
    have hyd : y′ = ev (Tower.base.D inp.P) / (2 * y) := by
      have hd := congrArg (fun z => z′) hrad
      rw [pow_two, Derivation.leibniz, smul_eq_mul, ← hevD] at hd
      have h2 : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy0
      field_simp
      linear_combination hd
    rw [hyd]
    exact K.div_mem (hevK _) (K.mul_mem (by simp) hyK)
  have hK : ∀ z ∈ K, z′ ∈ K := adjoin_deriv_mem _ (by
    rintro z (rfl | hz)
    · rw [hX]; exact K.one_mem
    · simp only [Set.mem_singleton_iff] at hz
      subst hz
      exact hy')
  let _ : Differential K := restrictDifferential K hK
  let evK : Lvl 0 →+* K := ev.codRestrict K hevK
  let yK : K := ⟨y, hyK⟩
  have hevK' : ∀ a, ((evK a : K) : L) = ev a := fun _ => rfl
  have hgenK : IntermediateField.adjoin C (Set.range evK ∪ {yK}) = ⊤ := by
    apply top_le_iff.mp
    intro z _
    have hz : (z : L) ∈ IntermediateField.map K.val (IntermediateField.adjoin C (Set.range evK ∪ {yK})) := by
      rw [IntermediateField.adjoin_map]
      have hsub : K ≤ IntermediateField.adjoin C (K.val '' (Set.range evK ∪ {yK})) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro w (rfl | hw)
        · exact IntermediateField.subset_adjoin C _ ⟨evK (Lvl.x 0), Or.inl ⟨_, rfl⟩, by simp [hevK', hevx]⟩
        · simp only [Set.mem_singleton_iff] at hw; subst hw
          exact IntermediateField.subset_adjoin C _ ⟨yK, Or.inr rfl, rfl⟩
      exact hsub z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw
  exact ⟨K, hK,
    { ev := evK
      y := yK
      x_deriv := Subtype.ext (by
        change (ev (Lvl.x 0))′ = 1
        rw [hevx, hX])
      rad := Subtype.ext (by
        change y ^ 2 = ev inp.P
        exact hrad)
      const := fun c' => Subtype.ext (by
        change (algebraMap C L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK }, fun _ => rfl, rfl⟩

end Real

/-- **The realization along a branch, at a point.** For `Y` analytic at `z` with `Y² = P` near `z`: a `D`-stable
`K ⊆ M z` and a Hyp realization in `K` reading `x` as `X` (through a differential `ev`) and `y` as `Y`'s germ. -/
theorem hypReal_germ (inp : HypInput) {z : ℂ} {Y : ℂ → ℂ} (hYa : AnalyticAt ℂ Y z)
    (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w) :
    ∃ ev : Lvl 0 →+* M z, ev (Lvl.x 0) = Analytic.X z ∧
    ∃ (K : IntermediateField ℂ (M z)) (hK : ∀ w ∈ K, w′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp ℂ K, (∀ a, ((R.ev a : K) : M z) = ev a) ∧
        ((R.y : K) : M z) = mk z Y hYa.meromorphicAt := by
  obtain ⟨ev, hevD, hevx⟩ := exists_base (Analytic.X z) (X_deriv z)
  have hrad : (mk z Y hYa.meromorphicAt) ^ 2 = ev inp.P := by
    have h1 : GermOf z (fun w => Y w ^ 2) (mk z Y hYa.meromorphicAt ^ 2) := (GermOf.of_analytic hYa).pow 2
    obtain ⟨hm, h2⟩ := germ_lvlFn ev hevx inp.P
    obtain ⟨hm1, h1⟩ := h1
    rw [h1, h2, mk_eq_mk]
    exact hsq.filter_mono nhdsWithin_le_nhds
  obtain ⟨K, hK, R, hRev, hRy⟩ := hypReal_of inp (const_deriv z)
    (fun w hw => by obtain ⟨c, hc⟩ := constants z w hw; exact ⟨c, hc⟩) ev hevD (Analytic.X z) hevx
    (X_deriv z) _ hrad
  exact ⟨ev, hevx, K, hK, R, hRev, hRy⟩

/-! ## A6e-H: the Hyp family -/

/-- The Hyp identity along a branch, at any point where it is analytic: `g = V′ + Σ c·U′/U` on a punctured
neighbourhood (S-E7d read through the realization along the branch). -/
theorem hyp_hid (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) {z : ℂ} {Y : ℂ → ℂ} (hYa : AnalyticAt ℂ Y z)
    (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w) :
    hypSrcFn inp Y =ᶠ[𝓝[≠] z] fun w => deriv (hypV f Y) w + ((hypTerms f).map fun cu => cu.1 * logDeriv cu.2 w).sum := by
  obtain ⟨ev, hevx, K, hK, R, hRev, hRy⟩ := hypReal_germ inp hYa hsq
  let _ : Differential K := restrictDifferential K hK
  have hι : ∀ a : K, K.val a′ = (K.val a)′ := fun _ => rfl
  have hcomp : K.val.toRingHom.comp R.ev = ev := RingHom.ext hRev
  have hY := GermOf.of_analytic hYa
  -- the source's germ
  have hsrc : GermOf z (hypSrcFn inp Y) (K.val R.srcVal) := by
    have h1 := eval_map K.val.toRingHom (R.ev (Lvl.x 0)) R.y (fun _ => 0) inp.src
    have h2 : K.val R.srcVal = inp.src.eval (Analytic.X z) (mk z Y hYa.meromorphicAt) (fun _ => 0) := by
      show K.val.toRingHom (inp.src.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)) = _
      rw [← h1]
      simp only [map_zero]
      congr 1
      · show ((R.ev (Lvl.x 0) : K) : M z) = _; rw [hRev, hevx]
    rw [h2]; exact germ_src hY inp.src
  -- the right side's germ
  have hrhs : GermOf z (fun w => deriv (hypV f Y) w + ((hypTerms f).map fun cu => cu.1 * logDeriv cu.2 w).sum)
      (K.val R.srcVal) := by
    have hV : GermOf z (hypV f Y) (ev f.base.v + ev f.odd * mk z Y hYa.meromorphicAt) :=
      (germ_lvlFn ev hevx _).add ((germ_lvlFn ev hevx _).mul hY)
    refine (hV.deriv.add (germ_certVal ev hevx f.base)).congr_val ?_
    rw [rischHyp_fullCert prod inp R hf, HypFull.val, map_add K.val, certVal_map K.val hι, hcomp, hι, map_mul,
      show K.val (R.ev f.odd) = ev f.odd from hRev _, show K.val R.y = mk z Y hYa.meromorphicAt from hRy, map_add]
    ring
  exact hsrc.eventuallyEq hrhs

/-- A function meromorphic at `t` and not identically zero near it has order `≠ ⊤`. -/
theorem order_ne_top_of_frequently {U : ℂ → ℂ} {t : ℂ} (hU : MeromorphicAt U t) (h : ∃ᶠ w in 𝓝[≠] t, U w ≠ 0) :
    meromorphicOrderAt U t ≠ ⊤ := by
  rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero hU]
  rcases hU.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact absurd h0 (by simpa [Filter.not_eventually] using h)
  · exact h0

/-- **A6e-H.** For `rischHyp`'s complete certificate `f`, any open preconnected `J`, any branch `Y` of `y² = P`
continued along `J` on which the source integrand is analytic, and log arguments not identically zero: A6e-C's
conclusion for `hypSrcFn inp Y` and the log form `(hypV f Y, hypTerms f)`. -/
theorem hyp_along (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    let Z := exclLF (hypV f Y) (hypTerms f) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypTerms f) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypV f Y) (hypTerms f) ℓ y = F t - antiLF (hypV f Y) (hypTerms f) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypV f Y) (hypTerms f) ℓ t₂) - (F t₁ - antiLF (hypV f Y) (hypTerms f) ℓ t₁) ∈
            jumpLF (hypTerms f) :=
  logForm_along hJo hJc hsrc
    (fun t ht => ((lvlFn_mero _ _).add ((lvlFn_mero _ _).mul (hY t ht).1.meromorphicAt)))
    (fun cu hcu t ht => ⟨baseTerms_mero f.base cu hcu t,
      order_ne_top_of_frequently (baseTerms_mero f.base cu hcu t) (hnz cu hcu t ht)⟩)
    (fun t ht => hyp_hid prod inp hf (hY t ht).1 (hY t ht).2)

/-! ## `hnz` for run answers (the lead's §18.11 item 1) -/

/-- The even part's log terms are never identically zero, at any point: `checkTowerIntegral`'s `uᵢ ≠ 0` and
`rootOkG` (`baseInt_ne_zero`), read through the germ map. -/
theorem base_hnz (A : Lvl 0) : ∀ cu ∈ baseTerms (baseInt A), ∀ z : ℂ, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 := by
  intro cu hcu z
  obtain ⟨ev, -, hevx⟩ := exists_base (Analytic.X z) (X_deriv z)
  obtain ⟨hl, hr⟩ := baseInt_ne_zero z A ev
  rcases mem_baseTerms.1 hcu with ⟨cv, hcv, rfl⟩ | ⟨rs, hrs, α, hα, rfl⟩
  · exact (germ_lvlFn ev hevx cv.2).frequently_ne (hl cv hcv)
  · exact (germ_rootFn ev hevx rs α).frequently_ne (hr rs hrs α hα)

/-- **`hnz` for every Hyp run answer** (no hypothesis on the branch): A6e-H's `hnz` holds at every point. -/
theorem hyp_hnz (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) :
    ∀ cu ∈ hypTerms f, ∀ z : ℂ, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 := by
  rw [hypTerms, HypResult.fullCert_base _ hf]
  exact base_hnz inp.A

/-- **A6e-H without `hnz`** (the discharge applied). -/
theorem hyp_along' (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t) :
    let Z := exclLF (hypV f Y) (hypTerms f) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypTerms f) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypV f Y) (hypTerms f) ℓ y = F t - antiLF (hypV f Y) (hypTerms f) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypV f Y) (hypTerms f) ℓ t₂) - (F t₁ - antiLF (hypV f Y) (hypTerms f) ℓ t₁) ∈
            jumpLF (hypTerms f) :=
  hyp_along prod inp hf hJo hJc hY hsrc fun cu hcu t _ => hyp_hnz prod inp hf cu hcu t

/-! ## A6e-B: the HypB family -/

/-- The pair terms' sum: `Σ_{nzB} c·(U⁺′/U⁺ − U⁻′/U⁻)`, as a list sum over `flatMap`. -/
theorem pair_sum_eq {τ : Type*} (l : List τ) (c : τ → ℂ) (u v : τ → ℂ → ℂ) (w : ℂ) :
    ((l.flatMap fun x => [(c x, u x), (-c x, v x)]).map fun cu => cu.1 * logDeriv cu.2 w).sum =
      (l.map fun x => c x * (logDeriv (u x) w - logDeriv (v x) w)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil]
    ring

/-- The HypB identity along a branch, at a point. -/
theorem hypB_hid (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {z : ℂ} {Y : ℂ → ℂ}
    (hYa : AnalyticAt ℂ Y z) (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w) :
    hypSrcFn inp Y =ᶠ[𝓝[≠] z] fun w => deriv (hypBV f Y) w +
      ((hypBTerms f Y).map fun cu => cu.1 * logDeriv cu.2 w).sum := by
  obtain ⟨ev, hevx, K, hK, R, hRev, hRy⟩ := hypReal_germ inp hYa hsq
  let _ : Differential K := restrictDifferential K hK
  have hι : ∀ a : K, K.val a′ = (K.val a)′ := fun _ => rfl
  have hcomp : K.val.toRingHom.comp R.ev = ev := RingHom.ext hRev
  have hY := GermOf.of_analytic hYa
  set y := mk z Y hYa.meromorphicAt
  have hRev' : ∀ a, K.val (R.ev a) = ev a := hRev
  have hRy' : K.val R.y = y := hRy
  have hsrc : GermOf z (hypSrcFn inp Y) (K.val R.srcVal) := by
    have h1 := eval_map K.val.toRingHom (R.ev (Lvl.x 0)) R.y (fun _ => 0) inp.src
    have h2 : K.val R.srcVal = inp.src.eval (Analytic.X z) y (fun _ => 0) := by
      show K.val.toRingHom (inp.src.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)) = _
      rw [← h1]
      simp only [map_zero]
      congr 1
      · show ((R.ev (Lvl.x 0) : K) : M z) = _; rw [hRev, hevx]
    rw [h2]; exact germ_src hY inp.src
  have hpair : GermOf z (fun w => ((nzB f.logs).map fun l => ((l.c : ℚ) : ℂ) *
        (logDeriv (fun z => lvlFn l.a z + lvlFn l.b z * Y z) w -
          logDeriv (fun z => lvlFn l.a z - lvlFn l.b z * Y z) w)).sum)
      ((nzB f.logs).map fun l => ((l.c : ℚ) : M z) *
        (Differential.logDeriv (ev l.a + ev l.b * y) - Differential.logDeriv (ev l.a - ev l.b * y))).sum :=
    GermOf.list_sum _ fun l _ => (GermOf.ratCast l.c).mul
      (((germ_lvlFn ev hevx l.a).add ((germ_lvlFn ev hevx l.b).mul hY)).logDeriv.sub
        ((germ_lvlFn ev hevx l.a).sub ((germ_lvlFn ev hevx l.b).mul hY)).logDeriv)
  have hrhs : GermOf z (fun w => deriv (hypBV f Y) w +
      ((hypBTerms f Y).map fun cu => cu.1 * logDeriv cu.2 w).sum) (K.val R.srcVal) := by
    have hV : GermOf z (hypBV f Y) (ev f.base.v + ev f.w * y) :=
      (germ_lvlFn ev hevx _).add ((germ_lvlFn ev hevx _).mul hY)
    refine ((hV.deriv.add ((germ_certVal ev hevx f.base).add hpair)).congr fun w => ?_).congr_val ?_
    · simp only [hypBTerms, List.map_append, List.sum_append]
      rw [pair_sum_eq]
    · rw [rischHypB_fullCert prodA prodL inp R hf, HypBFull.val, map_add K.val, map_add K.val, certVal_map K.val hι, hcomp,
        hι, map_mul, hRev', hRy', map_list_sum, List.map_map,
        sum_map_filter_of_zero f.logs
          (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
          have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
          rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq])]
      have hterm : ∀ l : LogTerm, (K.val ∘ fun l : LogTerm => ((l.c : ℚ) : K) *
          (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) - Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))) l =
          ((l.c : ℚ) : M z) * (Differential.logDeriv (ev l.a + ev l.b * y) -
            Differential.logDeriv (ev l.a - ev l.b * y)) := fun l => by
        simp only [Function.comp_apply, map_mul, map_ratCast, map_sub, map_logDeriv K.val hι, map_add, hRev', hRy']
      rw [List.map_congr_left fun l _ => hterm l, map_add]
      simp only [nzB]
      ring
  exact hsrc.eventuallyEq hrhs

/-- `hypBTerms`'s functions are meromorphic at every point where `Y` is analytic. -/
theorem hypBTerms_mero {inp : HypInput} (f : HypBFull inp) {Y : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z) :
    ∀ cu ∈ hypBTerms f Y, MeromorphicAt cu.2 z := by
  intro cu hcu
  rcases List.mem_append.1 hcu with h | h
  · exact baseTerms_mero f.base cu h z
  · obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact (lvlFn_mero _ z).add ((lvlFn_mero _ z).mul hY.meromorphicAt)
    · exact (lvlFn_mero _ z).sub ((lvlFn_mero _ z).mul hY.meromorphicAt)

/-- **A6e-B.** As A6e-H for `rischHypB`'s complete certificate. -/
theorem hypB_along (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    let Z := exclLF (hypBV f Y) (hypBTerms f Y) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypBTerms f Y) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypBV f Y) (hypBTerms f Y) ℓ y = F t - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₂) -
            (F t₁ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₁) ∈ jumpLF (hypBTerms f Y) :=
  logForm_along hJo hJc hsrc
    (fun t ht => ((lvlFn_mero _ _).add ((lvlFn_mero _ _).mul (hY t ht).1.meromorphicAt)))
    (fun cu hcu t ht => ⟨hypBTerms_mero f (hY t ht).1 cu hcu,
      order_ne_top_of_frequently (hypBTerms_mero f (hY t ht).1 cu hcu) (hnz cu hcu t ht)⟩)
    (fun t ht => hypB_hid prodA prodL inp hf (hY t ht).1 (hY t ht).2)

/-- **`hnz` for every HypB run answer**, at every point where `Y` is a branch: the even part's terms
(`base_hnz`) and the pair terms (`hypB_pair_ne_zero`: `a ± b·y ≠ 0` from the answer's `checkCurve`). -/
theorem hypB_hnz (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {Y : ℂ → ℂ} {z : ℂ}
    (hYa : AnalyticAt ℂ Y z) (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w) :
    ∀ cu ∈ hypBTerms f Y, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 := by
  intro cu hcu
  rcases List.mem_append.1 hcu with h | h
  · rw [HypBResult.fullCert_base _ hf] at h
    exact base_hnz inp.A cu h z
  · obtain ⟨ev, hevx, K, hK, R, hRev, hRy⟩ := hypReal_germ inp hYa hsq
    let _ : Differential K := restrictDifferential K hK
    have hY := GermOf.of_analytic hYa
    obtain ⟨l, hl, hcu'⟩ := List.mem_flatMap.1 h
    obtain ⟨hp, hm⟩ := hypB_pair_ne_zero _ hf R l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu'
    rcases hcu' with rfl | rfl
    · refine ((germ_lvlFn ev hevx l.a).add ((germ_lvlFn ev hevx l.b).mul hY)).frequently_ne ?_
      have := emb_ne_zero z K.val hp
      simpa [map_add, map_mul, hRev, hRy] using this
    · refine ((germ_lvlFn ev hevx l.a).sub ((germ_lvlFn ev hevx l.b).mul hY)).frequently_ne ?_
      have := emb_ne_zero z K.val hm
      simpa [map_sub, map_mul, hRev, hRy] using this

/-- **A6e-B without `hnz`** (the discharge applied). -/
theorem hypB_along' (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t) :
    let Z := exclLF (hypBV f Y) (hypBTerms f Y) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypBTerms f Y) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypBV f Y) (hypBTerms f Y) ℓ y = F t - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₂) -
            (F t₁ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₁) ∈ jumpLF (hypBTerms f Y) :=
  hypB_along prodA prodL inp hf hJo hJc hY hsrc fun cu hcu t ht =>
    hypB_hnz prodA prodL inp hf (hY t ht).1 (hY t ht).2 cu hcu

/-! ## A6e-K: the HypK family -/

section K

variable {k : Type} [Field k] [DecidableEq k] [CharZero k]

/-- `lvlKFn` is meromorphic everywhere. -/
theorem lvlKFn_mero (σ : k →+* ℂ) (a : LvlK k 0) (z : ℂ) : MeromorphicAt (lvlKFn σ a) z := by
  have h : lvlKFn σ a = fun w => ((CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).map σ).eval w /
      ((CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).map σ).eval w := by
    funext w; simp only [lvlKFn, Polynomial.eval_map]
  rw [h]
  exact ((Polynomial.differentiable _).analyticAt z).meromorphicAt.div
    ((Polynomial.differentiable _).analyticAt z).meromorphicAt

/-- A polynomial over `ℂ` through a ring hom out of `ℂ(X)` reading `X` as `z` and constants as constants. -/
theorem germ_poly {z : ℂ} (ψ : RatFunc ℂ →+* M z) (hX : ψ RatFunc.X = Analytic.X z)
    (hC : ∀ c, ψ (RatFunc.C c) = algebraMap ℂ (M z) c) (p : ℂ[X]) :
    GermOf z (fun w => p.eval w) (ψ (algebraMap ℂ[X] (RatFunc ℂ) p)) := by
  induction p using Polynomial.induction_on with
  | C c => rw [RatFunc.algebraMap_C, hC]; exact (GermOf.const c).congr fun w => by simp
  | add p q hp hq => rw [map_add, map_add]; exact (hp.add hq).congr fun w => by simp
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X, hX]
    exact (h.mul GermOf.X).congr fun w => by simp [mul_assoc]

/-- Through such a `ψ`, `ρS ℂ σ a` (the level-0 element over `k`, coefficients through `σ`) is the germ of
`lvlKFn σ a`. -/
theorem germ_lvlKFn {z : ℂ} (σ : k →+* ℂ) (ψ : RatFunc ℂ →+* M z) (hX : ψ RatFunc.X = Analytic.X z)
    (hC : ∀ c, ψ (RatFunc.C c) = algebraMap ℂ (M z) c) (a : LvlK k 0) :
    GermOf z (lvlKFn σ a) (ψ (ρS ℂ σ a)) := by
  rw [ρS, RingHom.comp_apply, toRK_eq, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap, map_div₀]
  exact ((germ_poly ψ hX hC _).div (germ_poly ψ hX hC _)).congr fun w => by
    simp only [lvlKFn, Polynomial.eval_map]

/-- **The realization along a branch over `k`, at a point**, for an embedding `σ : k →+* ℂ`: `evK` reads `k(x)`
through `σ`, and `evK a` is the germ of `lvlKFn σ a`. -/
theorem hypRealK_germ (σ : k →+* ℂ) (inp : HypInput) {z : ℂ} {Y : ℂ → ℂ} (hYa : AnalyticAt ℂ Y z)
    (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w) :
    ∃ ev : Lvl 0 →+* M z, ev (Lvl.x 0) = Analytic.X z ∧
    ∃ (K : IntermediateField ℂ (M z)) (hK : ∀ w ∈ K, w′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK k inp ℂ K, (∀ a, ((R.ev a : K) : M z) = ev a) ∧
        ((R.y : K) : M z) = mk z Y hYa.meromorphicAt ∧ (∀ a, GermOf z (lvlKFn σ a) ((R.evK a : K) : M z)) ∧
        ∀ c, ((R.evK (LvlK.const c) : K) : M z) = algebraMap ℂ (M z) (σ c) := by
  obtain ⟨ev, hevx, K, hK, R, hRev, hRy⟩ := hypReal_germ inp hYa hsq
  let _ : Differential K := restrictDifferential K hK
  let RK : HypRealizationK k inp ℂ K :=
    { R with
      evK := R.psi.comp (ρS ℂ σ)
      agree := fun g => by rw [RingHom.comp_apply, rhoS_ofQ_univ ℂ σ g, R.ev_eq] }
  have hX : (K.val.toRingHom.comp R.psi) RatFunc.X = Analytic.X z := by
    rw [RingHom.comp_apply, R.psi_X, HypRealization.x]
    show ((R.ev (Lvl.x 0) : K) : M z) = _
    rw [hRev, hevx]
  have hC : ∀ c, (K.val.toRingHom.comp R.psi) (RatFunc.C c) = algebraMap ℂ (M z) c := fun c => by
    rw [RingHom.comp_apply, R.psi_C]; exact K.val.commutes c
  refine ⟨ev, hevx, K, hK, RK, hRev, hRy, fun a => germ_lvlKFn σ _ hX hC a, fun c => ?_⟩
  show (K.val.toRingHom.comp R.psi) (ρS ℂ σ (LvlK.const c)) = _
  rw [ρS, RingHom.comp_apply (ratFuncMap σ), toRK_const, ratFuncMap_C, hC]

end K

/-- The HypK identity along a branch, at a point, for an embedding `σ`. -/
theorem hypK_hid {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput)
    {f : HypKFull (QF d) inp} (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ)
    {z : ℂ} {Y : ℂ → ℂ} (hYa : AnalyticAt ℂ Y z) (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w) :
    hypSrcFn inp Y =ᶠ[𝓝[≠] z] fun w => deriv (hypKV σ f Y) w +
      ((hypKTerms σ f Y).map fun cu => cu.1 * logDeriv cu.2 w).sum := by
  obtain ⟨ev, hevx, K, hK, R, hRev, hRy, hRK, hRc⟩ := hypRealK_germ σ inp hYa hsq
  let _ : Differential K := restrictDifferential K hK
  have hι : ∀ a : K, K.val a′ = (K.val a)′ := fun _ => rfl
  have hcomp : K.val.toRingHom.comp R.ev = ev := RingHom.ext hRev
  have hY := GermOf.of_analytic hYa
  set y := mk z Y hYa.meromorphicAt
  have hRev' : ∀ a, K.val (R.ev a) = ev a := hRev
  have hRy' : K.val R.y = y := hRy
  have hsrc : GermOf z (hypSrcFn inp Y) (K.val R.srcVal) := by
    have h1 := eval_map K.val.toRingHom (R.ev (Lvl.x 0)) R.y (fun _ => 0) inp.src
    have h2 : K.val R.srcVal = inp.src.eval (Analytic.X z) y (fun _ => 0) := by
      show K.val.toRingHom (inp.src.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)) = _
      rw [← h1]
      simp only [map_zero]
      congr 1
      · show ((R.ev (Lvl.x 0) : K) : M z) = _; rw [hRev, hevx]
    rw [h2]; exact germ_src hY inp.src
  set eK : LvlK (QF d) 0 → M z := fun a => ((R.evK a : K) : M z)
  have hpair : GermOf z (fun w => ((nzK f.logs).map fun l => σ l.c *
        (logDeriv (fun z => lvlKFn σ l.a z + lvlKFn σ l.b z * Y z) w -
          logDeriv (fun z => lvlKFn σ l.a z - lvlKFn σ l.b z * Y z) w)).sum)
      ((nzK f.logs).map fun l => algebraMap ℂ (M z) (σ l.c) *
        (Differential.logDeriv (eK l.a + eK l.b * y) - Differential.logDeriv (eK l.a - eK l.b * y))).sum :=
    GermOf.list_sum _ fun l _ => (GermOf.const (σ l.c)).mul
      (((hRK l.a).add ((hRK l.b).mul hY)).logDeriv.sub ((hRK l.a).sub ((hRK l.b).mul hY)).logDeriv)
  have hrhs : GermOf z (fun w => deriv (hypKV σ f Y) w +
      ((hypKTerms σ f Y).map fun cu => cu.1 * logDeriv cu.2 w).sum) (K.val R.srcVal) := by
    have hV : GermOf z (hypKV σ f Y) (ev f.base.v + eK f.w * y) :=
      (germ_lvlFn ev hevx _).add ((hRK f.w).mul hY)
    refine ((hV.deriv.add ((germ_certVal ev hevx f.base).add hpair)).congr fun w => ?_).congr_val ?_
    · simp only [hypKTerms, List.map_append, List.sum_append]
      rw [pair_sum_eq]
    · rw [rischHypK_fullCert prodA prodL prodK inp R hf, HypKFull.val, map_add K.val, map_add K.val, certVal_map K.val hι,
        hcomp, hι, map_mul, hRy', show K.val (R.evK f.w) = eK f.w from rfl, map_list_sum, List.map_map,
        sum_map_filter_of_zero f.logs
          (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
          have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
          rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq])]
      have hterm : ∀ l : LogTermK (QF d), (K.val ∘ fun l : LogTermK (QF d) => R.evK (LvlK.const l.c) *
          (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
            Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))) l =
          algebraMap ℂ (M z) (σ l.c) * (Differential.logDeriv (eK l.a + eK l.b * y) -
            Differential.logDeriv (eK l.a - eK l.b * y)) := fun l => by
        simp only [Function.comp_apply, map_mul, map_sub, map_logDeriv K.val hι, map_add, hRy']
        rw [show K.val (R.evK (LvlK.const l.c)) = _ from hRc l.c]
        rfl
      rw [List.map_congr_left fun l _ => hterm l, map_add]
      simp only [nzK]
      ring
  exact hsrc.eventuallyEq hrhs

/-- `hypKTerms`'s functions are meromorphic at every point where `Y` is analytic. -/
theorem hypKTerms_mero {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput}
    (f : HypKFull k inp) {Y : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z) :
    ∀ cu ∈ hypKTerms σ f Y, MeromorphicAt cu.2 z := by
  have hK : ∀ a : LvlK k 0, MeromorphicAt (lvlKFn σ a) z := fun a => lvlKFn_mero σ a z
  intro cu hcu
  rcases List.mem_append.1 hcu with h | h
  · exact baseTerms_mero f.base cu h z
  · obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact (hK _).add ((hK _).mul hY.meromorphicAt)
    · exact (hK _).sub ((hK _).mul hY.meromorphicAt)

/-- **A6e-K.** As A6e-B for `rischHypK`'s complete certificate over `ℚ(√d)`, for **every** embedding
`σ : ℚ(√d) →+* ℂ`. -/
theorem hypK_along {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput) {f : HypKFull (QF d) inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    let Z := exclLF (hypKV σ f Y) (hypKTerms σ f Y) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypKTerms σ f Y) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ y = F t - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₂) -
            (F t₁ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₁) ∈ jumpLF (hypKTerms σ f Y) :=
  logForm_along hJo hJc hsrc
    (fun t ht => ((lvlFn_mero _ _).add ((lvlKFn_mero σ _ _).mul (hY t ht).1.meromorphicAt)))
    (fun cu hcu t ht => ⟨hypKTerms_mero σ f (hY t ht).1 cu hcu,
      order_ne_top_of_frequently (hypKTerms_mero σ f (hY t ht).1 cu hcu) (hnz cu hcu t ht)⟩)
    (fun t ht => hypK_hid prodA prodL prodK inp hf σ (hY t ht).1 (hY t ht).2)

/-- **`hnz` for every HypK run answer and every embedding `σ`**, at every point where `Y` is a branch
(`base_hnz`; `hypK_pair_ne_zero`). -/
theorem hypK_hnz {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput)
    {f : HypKFull (QF d) inp} (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ)
    {Y : ℂ → ℂ} {z : ℂ} (hYa : AnalyticAt ℂ Y z) (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w) :
    ∀ cu ∈ hypKTerms σ f Y, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 := by
  intro cu hcu
  rcases List.mem_append.1 hcu with h | h
  · rw [HypKResult.fullCert_base _ hf] at h
    exact base_hnz inp.A cu h z
  · obtain ⟨ev, hevx, K, hK, R, hRev, hRy, hRK, -⟩ := hypRealK_germ σ inp hYa hsq
    let _ : Differential K := restrictDifferential K hK
    have hY := GermOf.of_analytic hYa
    obtain ⟨l, hl, hcu'⟩ := List.mem_flatMap.1 h
    obtain ⟨hp, hm⟩ := hypK_pair_ne_zero _ hf R l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu'
    rcases hcu' with rfl | rfl
    · refine ((hRK l.a).add ((hRK l.b).mul hY)).frequently_ne ?_
      have := emb_ne_zero z K.val hp
      simpa [map_add, map_mul, hRy] using this
    · refine ((hRK l.a).sub ((hRK l.b).mul hY)).frequently_ne ?_
      have := emb_ne_zero z K.val hm
      simpa [map_sub, map_mul, hRy] using this

/-- **A6e-K without `hnz`** (the discharge applied). -/
theorem hypK_along' {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput)
    {f : HypKFull (QF d) inp} (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ)
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t) :
    let Z := exclLF (hypKV σ f Y) (hypKTerms σ f Y) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypKTerms σ f Y) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ y = F t - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₂) -
            (F t₁ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₁) ∈ jumpLF (hypKTerms σ f Y) :=
  hypK_along prodA prodL prodK inp hf σ hJo hJc hY hsrc fun cu hcu t ht =>
    hypK_hnz prodA prodL prodK inp hf σ (hY t ht).1 (hY t ht).2 cu hcu

/-! ## A6e-R: the six route headlines at `routeExpr6` -/

section Routes

open Risch.G0F.Route Risch.GCRoute

/-- A6e-C's conclusion for an integrand `g` and a log form `(V, T)` on `J`, as one proposition (to shorten the six
headlines; unfolded it is A6e-H's conclusion). -/
def FormB (J : Set ℝ) (g V : ℂ → ℂ) (T : LTerms) : Prop :=
  let Z := exclLF V T J
  (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
  ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
    ∀ ℓ, ContLogLF T J Z ℓ →
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T

/-- Provenance of `routeExpr6`'s normalized `.hyp` answer: `rischHyp` with the route's producer. -/
theorem hyp6_prov (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r)))) :
    ∃ c, r = rischHyp (fun _ => some c) (nq.q.toHyp s) := by
  have h3 := A5b.routeExpr5_base_base_eq pr pr2 prF e _ (routeExpr6_base_eq pr pr2 prF prG e hr).symm
  obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 e p hp nq hq s r h3
  exact ⟨c, hrc⟩

theorem hypB6_prov (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r)))) :
    ∃ ca cl, r = rischHypB (fun _ => ca) (fun _ => some cl) (nq.q.toHyp s) := by
  have h3 := A5b.routeExpr5_base_base_eq pr pr2 prF e _ (routeExpr6_base_eq pr pr2 prF prG e hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 e p hp nq hq s r h3
  exact ⟨ca, cl, hrc⟩

theorem hypK6_prov (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r)))) :
    r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (nq.q.toHyp s) := by
  have h3 := A5b.routeExpr5_base_base_eq pr pr2 prF e _ (routeExpr6_base_eq pr pr2 prF prG e hr).symm
  exact (routeExpr3_hypK pr pr2 e p hp nq hq s o r h3).2.2.1

theorem hyp6_base_prov (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r)))))) :
    ∃ c, r = rischHyp (fun _ => some c) (p.toHyp s) := by
  have h3 := A5b.routeExpr5_base_base_eq pr pr2 prF e _ (routeExpr6_base_eq pr pr2 prF prG e hr).symm
  have h2 := (routeExpr3_base_eq pr pr2 e _ h3).symm
  have h1 := (routeExpr2_base_eq pr pr2 e _ h2).symm
  obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr e p hp hk' hn s r h1
  exact ⟨c, hrc⟩

theorem hypB6_base_prov (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r))))) :
    ∃ ca cl, r = rischHypB (fun _ => ca) (fun _ => some cl) (p.toHyp s) := by
  have h3 := A5b.routeExpr5_base_base_eq pr pr2 prF e _ (routeExpr6_base_eq pr pr2 prF prG e hr).symm
  have h2 := (routeExpr3_base_eq pr pr2 e _ h3).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 e p hp hk' hn s r h2
  exact ⟨ca, cl, hrc⟩

theorem hypK6_base_prov (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r))))) :
    r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) := by
  have h3 := A5b.routeExpr5_base_base_eq pr pr2 prF e _ (routeExpr6_base_eq pr pr2 prF prG e hr).symm
  have h2 := (routeExpr3_base_eq pr pr2 e _ h3).symm
  exact (routeExpr2_hypK pr pr2 e p hp hk' hn s o r h2).2.2.1

/-- **A6e-R (Hyp, normalized).** `routeExpr6`'s `.hyp` answer, complete certificate `f`. -/
theorem hyp_along6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypV f Y) (hypTerms f) := by
  obtain ⟨c, rfl⟩ := hyp6_prov pr pr2 prF prG e p hp nq hq s r hr
  exact hyp_along _ _ hf hJo hJc hY hsrc hnz

/-- **A6e-R (HypB, normalized).** -/
theorem hypB_along6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypBV f Y) (hypBTerms f Y) := by
  obtain ⟨ca, cl, rfl⟩ := hypB6_prov pr pr2 prF prG e p hp nq hq s r hr
  exact hypB_along _ _ _ hf hJo hJc hY hsrc hnz

/-- **A6e-R (HypK, normalized).** For every embedding `σ` of `ℚ(√d)`. -/
theorem hypK_along6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y) := by
  rw [hypK6_prov pr pr2 prF prG e p hp nq hq s o r hr] at hf
  exact hypK_along _ _ _ _ hf σ hJo hJc hY hsrc hnz

/-- **A6e-R (Hyp, unnormalized: ADR 0014's `.hyp`).** -/
theorem hyp_along6_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (p.toHyp s) Y) (hypV f Y) (hypTerms f) := by
  obtain ⟨c, rfl⟩ := hyp6_base_prov pr pr2 prF prG e p hp hk' hn s r hr
  exact hyp_along _ _ hf hJo hJc hY hsrc hnz

/-- **A6e-R (HypB, unnormalized: ADR 0017's `.hypB`).** -/
theorem hypB_along6_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (p.toHyp s) Y) (hypBV f Y) (hypBTerms f Y) := by
  obtain ⟨ca, cl, rfl⟩ := hypB6_base_prov pr pr2 prF prG e p hp hk' hn s r hr
  exact hypB_along _ _ _ hf hJo hJc hY hsrc hnz

/-- **A6e-R (HypK, unnormalized: ADR 0017's `.hypK`).** -/
theorem hypK_along6_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (p.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y) := by
  rw [hypK6_base_prov pr pr2 prF prG e p hp hk' hn s o r hr] at hf
  exact hypK_along _ _ _ _ hf σ hJo hJc hY hsrc hnz

end Routes

/-! ## A6e-X: the `ev x = X` siblings of the bridges -/

section Siblings

variable {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

set_option linter.unusedSectionVars false in
/-- **A6e-X (`hyp_bridge`'s sibling).** As `hyp_bridge`'s existence half, with the realization reading `x` as `X`. -/
theorem hyp_bridge_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (p.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X := by
  have _hgen := hgen
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨y, θ, hradK, -, -, -, hf, -, -⟩ := toXY_sound e p hp S X hdef
  obtain ⟨ev, hevD, hevx⟩ := exists_base X hX
  have hrad' : y ^ 2 = ev (p.toHyp s).P := hn ▸ hradK ev (by rw [hk]; exact hevx)
  obtain ⟨K, hK, R, hRev, hRy⟩ := hypReal_of (p.toHyp s) hconst hC ev hevD X hevx hX y hrad'
  let _ : Differential K := restrictDifferential K hK
  have hnog : ∀ g, ¬ (p.toHyp s).src.Mentions g := hasGen_false_mentions _ (checkSrcH_hasGen hsrc)
  refine ⟨K, hK, R, by rw [hRev, hevx], ?_⟩
  have h1 := eval_map K.val.toRingHom (R.ev (Lvl.x 0)) R.y (fun _ => 0) (p.toHyp s).src
  calc ((R.srcVal : K) : L)
      = K.val.toRingHom ((p.toHyp s).src.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)) := rfl
    _ = (p.toHyp s).src.eval (K.val.toRingHom (R.ev (Lvl.x 0))) (K.val.toRingHom R.y)
          (fun _ => K.val.toRingHom 0) := h1.symm
    _ = (p.toHyp s).src.eval X y θ := by
        rw [show K.val.toRingHom (R.ev (Lvl.x 0)) = X from (hRev _).trans hevx,
          show K.val.toRingHom R.y = y from hRy]
        exact eval_congr (k := 0) (fun g hg => absurd hg (Nat.not_lt_zero _)) _
          (fun g hg => absurd hg (hnog g))
    _ = e.eval S X := hf

/-- **A6e-X (`hyp_bridge_norm`'s sibling).** -/
theorem hyp_bridge_norm_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (nq.q.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
        ((R.srcVal : K) : L) = e.eval S X := by
  obtain ⟨hk, hn, -⟩ := normXY_spec hq
  have hsrc' : checkSrcH (p.toHyp ⟨s.A, s.B / nq.g⟩) = true := by
    rw [← checkSrcH_norm hq s]; exact hsrc
  obtain ⟨K, hK, R, hx, hval⟩ := hyp_bridge_evX hp hk hn ⟨s.A, s.B / nq.g⟩ hsrc' hconst hC S X hX hgen hdef
  let _ : Differential K := restrictDifferential K hK
  obtain ⟨R', hev, -, hR'⟩ := hypRealization_norm hq s.A (s.B / nq.g) s.A s.B R
  refine ⟨K, hK, R', by rw [hev]; exact hx, ?_⟩
  exact (congrArg (fun z : K => (z : L)) hR').trans hval

/-- **A6e-X (`hypK_bridge`'s sibling).** -/
theorem hypK_bridge_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (p.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
        ((R.srcVal : K) : L) = e.eval S X := by
  obtain ⟨K, hK, R, hx, hval⟩ := hyp_bridge_evX hp hk hn s hsrc hconst hC S X hX hgen hdef
  let _ : Differential K := restrictDifferential K hK
  let σ : QF o.d →+* C := (IsAlgClosed.lift : QF o.d →ₐ[ℚ] C).toRingHom
  exact ⟨K, hK, { R with
    evK := R.psi.comp (ρS C σ)
    agree := fun g => by rw [RingHom.comp_apply, rhoS_ofQ_univ C σ g, R.ev_eq] }, hx, hval⟩

/-- **A6e-X (`hypK_bridge_norm`'s sibling).** -/
theorem hypK_bridge_norm_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)
    (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (nq.q.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
        ((R.srcVal : K) : L) = e.eval S X := by
  obtain ⟨K, hK, R, hx, hval⟩ := hyp_bridge_norm_evX hp hq s hsrc hconst hC S X hX hgen hdef
  let _ : Differential K := restrictDifferential K hK
  let σ : QF o.d →+* C := (IsAlgClosed.lift : QF o.d →ₐ[ℚ] C).toRingHom
  exact ⟨K, hK, { R with
    evK := R.psi.comp (ρS C σ)
    agree := fun g => by rw [RingHom.comp_apply, rhoS_ofQ_univ C σ g, R.ev_eq] }, hx, hval⟩

end Siblings

/-! ## A6e-E′ and A6e-RE: the e-level corollary (amended, ADR 0069 §19.3, signed off §19.5) -/

section ELevel

/-- A complete Hyp certificate comes from an answer whose source check passed. -/
theorem HypResult.src_of_full {inp : HypInput} (r : HypResult inp) {f : HypFull inp} (hf : r.fullCert = some f) :
    checkSrcH inp = true := by
  cases r with
  | integral c h _ => simp only [Bool.and_eq_true] at h; exact h.1.1.1.2
  | notElementary _ _ _ => simp [HypResult.fullCert] at hf
  | refused _ => simp [HypResult.fullCert] at hf

theorem HypBResult.src_of_full {inp : HypInput} (r : HypBResult inp) {f : HypBFull inp} (hf : r.fullCert = some f) :
    checkSrcH inp = true := by
  rcases r with (⟨c, h, _⟩ | ⟨⟩ | ⟨⟩) | ⟨c, h⟩ | ⟨⟩ | ⟨⟩ <;>
    simp only [HypBResult.fullCert, reduceCtorEq] at hf
  · simp only [Bool.and_eq_true] at h; exact h.1.1.1.2
  · simp only [Bool.and_eq_true] at h; exact h.1.2

theorem HypKResult.src_of_full {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (r : HypKResult k inp) {f : HypKFull k inp} (hf : r.fullCert = some f) : checkSrcH inp = true := by
  cases r with
  | base r =>
    simp only [HypKResult.fullCert, Option.map_eq_some_iff] at hf
    obtain ⟨g, hg, -⟩ := hf
    exact HypBResult.src_of_full r hg
  | integralLogK c h => simp only [Bool.and_eq_true] at h; exact h.1.2
  | refused _ _ _ => simp [HypKResult.fullCert] at hf

/-- At a real point where ADR 0026's conditions for `e` hold: `cval (toK e)` is analytic there, equals `e`'s real
value there, `e` is defined in `cSDom t`'s structure, and its value there is `cval (toK e)`'s germ (A5a's `kbridge`
at the principal branches). -/
theorem real_facts (e : Expr) {t : ℝ} (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t) :
    AnalyticAt ℂ (cval (toK e)) t ∧ cval (toK e) t = (realValAt t e : ℂ) ∧
    e.Defined (cSDom t).toExpLog (Analytic.X (t : ℂ)) ∧
    GermOf t (cval (toK e)) (e.eval (cSDom t).toExpLog (Analytic.X (t : ℂ))) := by
  have hloc := realLocal_of_conditions t hcond
  obtain ⟨hL, hnz, hexp, hlogA⟩ := real_principal_hyps t e hloc
  obtain ⟨hdefK, hF, hev⟩ := kbridge (t : ℂ) Lprin (cSDom t) (toK e) hL hnz hexp hlogA
  obtain ⟨hA, hR⟩ := cval_toK_real t e hloc
  refine ⟨hA, hR.self_of_nhds, (toK_defined (σZ t) _ _ e).1 hdefK, ?_⟩
  refine (GermOf.congr ⟨hF.meromorphicAt, ?_⟩ fun w => by rw [cvalL_Lprin]).congr_val rfl
  rw [← toK_eval (σZ t), hev]

/-- The hypothesis every entry point's bridge sibling meets (A6e-X): realizations reading `x` as `X` with source value
`e`'s, in any model of `e`. -/
def SibHyp (inp : HypInput) (e : Expr) : Prop :=
  ∀ {L : Type} [Field L] [Differential L] [Algebra ℂ L], (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ → e.Defined S X →
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp ℂ K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X

/-- At a real point with `e`'s conditions, a sibling gives a germ `y` with `y² = P` whose source value is `e`'s. -/
theorem germ_y_of_sib {inp : HypInput} {e : Expr} (hsib : SibHyp inp e) {t : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t) :
    ∃ y : M (t : ℂ), GermOf t (lvlFn inp.P) (y ^ 2) ∧
      GermOf t (cval (toK e)) (inp.src.eval (Analytic.X (t : ℂ)) y (fun _ => 0)) := by
  obtain ⟨-, -, hdef, hge⟩ := real_facts e hcond
  obtain ⟨hFs, hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := valField_germ e t (cSDom t).toExpLog hdef
  let _ := restrictDifferential (valField ℂ (cSDom t).toExpLog (Analytic.X (t : ℂ)) e) hFs
  obtain ⟨K', hK', R, hx, hval⟩ := hsib hcF hCF _ _ hXF hgenF hdefF
  let _ := restrictDifferential K' hK'
  set ι := embOf t (valField ℂ (cSDom t).toExpLog (Analytic.X (t : ℂ)) e) K'
  have hιx : ι (R.ev (Lvl.x 0)) = Analytic.X (t : ℂ) := congrArg Subtype.val hx
  have hφ := germ_lvlFn (ι.toRingHom.comp R.ev) hιx
  refine ⟨ι R.y, ?_, ?_⟩
  · have h := hφ inp.P
    rwa [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← R.rad, map_pow] at h
  · have h1 := eval_map ι.toRingHom (R.ev (Lvl.x 0)) R.y (fun _ => 0) inp.src
    have h2 : ι R.srcVal = e.eval (cSDom t).toExpLog (Analytic.X (t : ℂ)) := by
      rw [← hevF]; exact congrArg Subtype.val hval
    have h3 : ι R.srcVal = inp.src.eval (ι (R.ev (Lvl.x 0))) (ι R.y) (fun _ => ι 0) := h1.symm
    refine hge.congr_val ?_
    rw [← h2, h3, hιx, map_zero]

/-- `lvlFn` takes real values at real points. -/
theorem lvlFn_real (a : Lvl 0) (t : ℝ) : ∃ r : ℝ, lvlFn a t = r := by
  have hp : ∀ q : ℚ[X], AC1.polyQ q (t : ℂ) = (((q.map (algebraMap ℚ ℝ)).eval t : ℝ) : ℂ) := fun q => by
    rw [AC1.polyQ, Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.aeval_def, ← Polynomial.aeval_def]
    exact Polynomial.aeval_algebraMap_apply ℂ t q
  refine ⟨((show Frac ℚ from a).1.toRatFunc.num.map (algebraMap ℚ ℝ)).eval t /
    ((show Frac ℚ from a).1.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t, ?_⟩
  rw [lvlFn, AC1.ratFnC, hp, hp, ← Complex.ofReal_div]

/-- **A branch continues along `J`** where `P` is analytic and nonzero: `Y = c·exp(log(P/P(t₀))/2)` with `c² = P(t₀)`
(`P/P(t₀)` is positive on `J`: real, nonzero, `J` preconnected). -/
theorem branch_exists {P : Lvl 0} {J : Set ℝ} (hJc : IsPreconnected J)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn P) t ∧ lvlFn P t ≠ 0) : ∃ Y : ℂ → ℂ, HypAlong P J Y := by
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
  set c := Complex.exp (Complex.log (lvlFn P t₀) / 2)
  have hc : c ^ 2 = lvlFn P t₀ := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (lvlFn P t₀) / 2) = Complex.log (lvlFn P t₀) by
      push_cast; ring, Complex.exp_log (hP t₀ ht₀).2]
  refine ⟨fun z => c * Complex.exp (Complex.log (lvlFn P z / lvlFn P t₀) / 2), fun t ht => ?_⟩
  have hW : AnalyticAt ℂ (fun z => lvlFn P z / lvlFn P t₀) t := (hP t ht).1.div_const
  have hWs : lvlFn P t / lvlFn P t₀ ∈ Complex.slitPlane := by
    rw [hq, hq, ← Complex.ofReal_div]
    exact Complex.ofReal_mem_slitPlane.2 (hpos t ht)
  refine ⟨analyticAt_const.mul ((hW.clog hWs).div_const).cexp, ?_⟩
  filter_upwards [hW.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hWs)] with z hz
  rw [mul_pow, hc, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (lvlFn P z / lvlFn P t₀) / 2) =
    Complex.log (lvlFn P z / lvlFn P t₀) by push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  field_simp [(hP t₀ ht₀).2]

/-- A property holding on a punctured neighbourhood: the set of real points where it does is open. -/
theorem isOpen_punct (Q : ℂ → Prop) : IsOpen {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), Q z} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have h1 : ∀ᶠ w in 𝓝 (t : ℂ), ∀ᶠ z in 𝓝[≠] w, Q z := by
    have h0 : ∀ᶠ z in 𝓝 (t : ℂ), z ≠ (t : ℂ) → Q z := eventually_nhdsWithin_iff.1 ht
    filter_upwards [eventually_eventually_nhds.2 h0] with w hw
    by_cases hwt : w = t
    · subst hwt; exact ht
    · refine nhdsWithin_le_nhds ?_
      filter_upwards [hw, continuousAt_id.eventually_ne hwt] with z h1 h2 using h1 h2
  exact Complex.continuous_ofReal.continuousAt.preimage_mem_nhds h1

/-- `GermOf` determines the germ. -/
theorem GermOf.unique {z : ℂ} {f : ℂ → ℂ} {a b : M z} (ha : GermOf z f a) (hb : GermOf z f b) : a = b := by
  obtain ⟨h1, rfl⟩ := ha; obtain ⟨h2, rfl⟩ := hb; rfl

/-- **The sign argument.** If at every point of `J` some germ `y` with `y² = P` carries the source to `cval (toK e)`'s
germ, then a branch `Y` continued along `J` does so at every point of `J` (`Y` or `−Y` of `branch_exists`: the set
where `hypSrcFn Y` and `hypSrcFn (−Y)` agree near the point is open and closed in `J`). -/
theorem e_along_core (inp : HypInput) (e : Expr) {J : Set ℝ} (hJc : IsPreconnected J)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn inp.P) t ∧ lvlFn inp.P t ≠ 0)
    (hgerm : ∀ t ∈ J, ∃ y : M (t : ℂ), GermOf t (lvlFn inp.P) (y ^ 2) ∧
      GermOf t (cval (toK e)) (inp.src.eval (Analytic.X (t : ℂ)) y (fun _ => 0))) :
    ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ ∀ t ∈ J, hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) := by
  classical
  obtain ⟨Y, hY⟩ := branch_exists hJc hP
  have hYn : HypAlong inp.P J (fun z => -Y z) := fun t ht =>
    ⟨(hY t ht).1.neg, (hY t ht).2.mono fun z hz => by rw [neg_sq]; exact hz⟩
  -- at each point, `Y` or `−Y`
  have hpt : ∀ t ∈ J, hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∨
      hypSrcFn inp (fun z => -Y z) =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) := by
    intro t ht
    obtain ⟨y, hy2, hysrc⟩ := hgerm t ht
    have hYg := GermOf.of_analytic (hY t ht).1
    have hY2 : GermOf t (lvlFn inp.P) (mk (t : ℂ) Y (hY t ht).1.meromorphicAt ^ 2) := by
      obtain ⟨hm, h⟩ := hYg.pow 2
      exact ⟨lvlFn_mero _ _, h.trans ((mk_eq_mk _ _ _).2 ((hY t ht).2.filter_mono nhdsWithin_le_nhds))⟩
    have hsq := hy2.unique hY2
    have hfac : (y - mk (t : ℂ) Y (hY t ht).1.meromorphicAt) * (y + mk (t : ℂ) Y (hY t ht).1.meromorphicAt) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hfac with h | h
    · left
      rw [sub_eq_zero] at h
      exact (germ_src hYg inp.src).eventuallyEq (by rw [← h]; exact hysrc)
    · right
      have hy : y = -mk (t : ℂ) Y (hY t ht).1.meromorphicAt := by linear_combination h
      exact (germ_src hYg.neg inp.src).eventuallyEq (by rw [← hy]; exact hysrc)
  -- the sets
  set D : ℂ → ℂ := fun z => hypSrcFn inp Y z - hypSrcFn inp (fun z => -Y z) z
  set A := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), hypSrcFn inp Y z = cval (toK e) z}
  set B := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), hypSrcFn inp (fun z => -Y z) z = cval (toK e) z}
  set Cz := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), D z = 0}
  set V := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), D z ≠ 0}
  have hAB : J ⊆ A ∪ B := fun t ht => hpt t ht
  have hCV : J ⊆ Cz ∪ V := fun t ht => by
    have hm : MeromorphicAt D t :=
      (germ_src (GermOf.of_analytic (hY t ht).1) inp.src).mero.sub
        (germ_src (GermOf.of_analytic (hY t ht).1).neg inp.src).mero
    exact hm.eventually_eq_zero_or_eventually_ne_zero
  have hdisj : Disjoint Cz V := Set.disjoint_left.2 fun s h1 h2 => by
    have h1' : ∀ᶠ z in 𝓝[≠] (s : ℂ), D z = 0 := h1
    have h2' : ∀ᶠ z in 𝓝[≠] (s : ℂ), D z ≠ 0 := h2
    obtain ⟨z, hz1, hz2⟩ := (h1'.and h2').exists
    exact hz2 hz1
  rcases (J ∩ Cz).eq_empty_or_nonempty with hJC | hJC
  · -- `D` is nowhere identically zero on `J`: one sign on all of `J`
    have hJV : J ⊆ V := fun t ht => ((hCV ht).resolve_left fun h => (Set.eq_empty_iff_forall_notMem.1 hJC) t ⟨ht, h⟩)
    have hd2 : Disjoint (A ∩ V) (B ∩ V) := Set.disjoint_left.2 fun s h1 h2 => by
      have ha' : ∀ᶠ z in 𝓝[≠] (s : ℂ), hypSrcFn inp Y z = cval (toK e) z := h1.1
      have hb' : ∀ᶠ z in 𝓝[≠] (s : ℂ), hypSrcFn inp (fun z => -Y z) z = cval (toK e) z := h2.1
      have hv' : ∀ᶠ z in 𝓝[≠] (s : ℂ), D z ≠ 0 := h1.2
      obtain ⟨z, ⟨ha, hb⟩, hv⟩ := ((ha'.and hb').and hv').exists
      exact hv (by simp only [D]; rw [ha, hb, sub_self])
    have hcov : J ⊆ (A ∩ V) ∪ (B ∩ V) := fun t ht => (hAB ht).elim (fun h => Or.inl ⟨h, hJV ht⟩)
      (fun h => Or.inr ⟨h, hJV ht⟩)
    have hoA : IsOpen (A ∩ V) := (isOpen_punct _).inter (isOpen_punct _)
    have hoB : IsOpen (B ∩ V) := (isOpen_punct _).inter (isOpen_punct _)
    rcases (J ∩ (A ∩ V)).eq_empty_or_nonempty with hJA | hJA
    · refine ⟨fun z => -Y z, hYn, fun t ht => ?_⟩
      rcases hcov ht with h | h
      · exact absurd (Set.mem_inter ht h) (by rw [hJA]; exact Set.notMem_empty _)
      · exact h.1
    · exact ⟨Y, hY, fun t ht => (hJc.subset_left_of_subset_union hoA hoB hd2 hcov hJA ht).1⟩
  · -- `D` is identically zero near every point of `J`: `Y` works
    have hJC' : J ⊆ Cz := hJc.subset_left_of_subset_union (isOpen_punct _) (isOpen_punct _) hdisj hCV hJC
    refine ⟨Y, hY, fun t ht => ?_⟩
    rcases hpt t ht with h | h
    · exact h
    · filter_upwards [hJC' ht, h] with z hz1 hz2
      simp only [D, sub_eq_zero] at hz1
      rw [hz1, hz2]

/-- The common conclusion of A6e-E′. -/
def EAlong (inp : HypInput) (e : Expr) (J : Set ℝ) : Prop :=
  ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
    hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)

theorem eAlong_of_sib {inp : HypInput} {e : Expr} (hsib : SibHyp inp e) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn inp.P) t ∧ lvlFn inp.P t ≠ 0) : EAlong inp e J := by
  obtain ⟨Y, hY, hsrc⟩ := e_along_core inp e hJc hP fun t ht => germ_y_of_sib hsib (hcond t ht)
  exact ⟨Y, hY, fun t ht => ⟨(real_facts e (hcond t ht)).1, hsrc t ht, (real_facts e (hcond t ht)).2.1⟩⟩

end ELevel

section ERoutes

open Risch.G0F.Route Risch.GCRoute

/-- **A6e-E′ (Hyp, normalized).** -/
theorem hyp_e_along (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    EAlong (nq.q.toHyp s) e J :=
  have _hr := hr
  eAlong_of_sib (fun hc hC S X hX hg hd => hyp_bridge_norm_evX hp hq s (HypResult.src_of_full r hf) hc hC S X hX hg hd)
    hJc hcond hP

/-- **A6e-E′ (HypB, normalized).** -/
theorem hypB_e_along (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    EAlong (nq.q.toHyp s) e J :=
  have _hr := hr
  eAlong_of_sib (fun hc hC S X hX hg hd => hyp_bridge_norm_evX hp hq s (HypBResult.src_of_full r hf) hc hC S X hX hg hd)
    hJc hcond hP

/-- **A6e-E′ (HypK, normalized).** -/
theorem hypK_e_along (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    EAlong (nq.q.toHyp s) e J :=
  have _hr := hr
  eAlong_of_sib (fun hc hC S X hX hg hd => hyp_bridge_norm_evX hp hq s (HypKResult.src_of_full r hf) hc hC S X hX hg hd)
    hJc hcond hP

/-- **A6e-E′ (Hyp, unnormalized).** -/
theorem hyp_e_along_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    EAlong (p.toHyp s) e J :=
  have _hr := hr
  eAlong_of_sib (fun hc hC S X hX hg hd => hyp_bridge_evX hp hk' hn s (HypResult.src_of_full r hf) hc hC S X hX hg hd)
    hJc hcond hP

/-- **A6e-E′ (HypB, unnormalized).** -/
theorem hypB_e_along_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    EAlong (p.toHyp s) e J :=
  have _hr := hr
  eAlong_of_sib (fun hc hC S X hX hg hd => hyp_bridge_evX hp hk' hn s (HypBResult.src_of_full r hf) hc hC S X hX hg hd)
    hJc hcond hP

/-- **A6e-E′ (HypK, unnormalized).** -/
theorem hypK_e_along_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    EAlong (p.toHyp s) e J :=
  have _hr := hr
  eAlong_of_sib (fun hc hC S X hX hg hd => hyp_bridge_evX hp hk' hn s (HypKResult.src_of_full r hf) hc hC S X hX hg hd)
    hJc hcond hP

/-- A6e-C for `cval (toK e)` along an `EAlong` branch, from the family's identity (`hid`) and `hnz`. -/
theorem formB_of_eAlong {inp : HypInput} {e : Expr} {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hE : ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧ hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e))
    {V : ℂ → ℂ} {T : LTerms} (hV : ∀ t ∈ J, MeromorphicAt V t)
    (hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t ∧ ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0)
    (hid : ∀ t ∈ J, hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] fun z => deriv V z + (T.map fun cu => cu.1 * logDeriv cu.2 z).sum) :
    FormB J (cval (toK e)) V T :=
  have _hY := hY
  logForm_along hJo hJc (fun t ht => (hE t ht).1) hV
    (fun cu hcu t ht => ⟨(hU cu hcu t ht).1, order_ne_top_of_frequently (hU cu hcu t ht).1 (hU cu hcu t ht).2⟩)
    (fun t ht => (hE t ht).2.symm.trans (hid t ht))

/-- The common conclusion of A6e-RE: a branch along `J`, `cval (toK e)` the real integrand on `J`, and A6e-C's
conclusion for it with the family's log form. -/
def RAlong (inp : HypInput) (e : Expr) (J : Set ℝ) (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms) : Prop :=
  ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
    FormB J (cval (toK e)) (VT Y).1 (VT Y).2

/-- **A6e-RE (Hyp, normalized).** -/
theorem hyp_e_formB (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    RAlong (nq.q.toHyp s) e J fun Y => (hypV f Y, hypTerms f) := by
  obtain ⟨Y, hY, hE⟩ := hyp_e_along pr pr2 prF prG e p hp nq hq s r hr hf hJc hcond hP
  obtain ⟨c, rfl⟩ := hyp6_prov pr pr2 prF prG e p hp nq hq s r hr
  refine ⟨Y, hY, fun t ht => (hE t ht).2.2, formB_of_eAlong hJo hJc hY (fun t ht => ⟨(hE t ht).1, (hE t ht).2.1⟩)
    (fun t ht => (lvlFn_mero _ _).add ((lvlFn_mero _ _).mul (hY t ht).1.meromorphicAt))
    (fun cu hcu t _ => ⟨baseTerms_mero f.base cu hcu t, hyp_hnz _ _ hf cu hcu t⟩)
    (fun t ht => hyp_hid _ _ hf (hY t ht).1 (hY t ht).2)⟩

/-- **A6e-RE (HypB, normalized).** -/
theorem hypB_e_formB (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    RAlong (nq.q.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) := by
  obtain ⟨Y, hY, hE⟩ := hypB_e_along pr pr2 prF prG e p hp nq hq s r hr hf hJc hcond hP
  obtain ⟨ca, cl, rfl⟩ := hypB6_prov pr pr2 prF prG e p hp nq hq s r hr
  refine ⟨Y, hY, fun t ht => (hE t ht).2.2, formB_of_eAlong hJo hJc hY (fun t ht => ⟨(hE t ht).1, (hE t ht).2.1⟩)
    (fun t ht => (lvlFn_mero _ _).add ((lvlFn_mero _ _).mul (hY t ht).1.meromorphicAt))
    (fun cu hcu t ht => ⟨hypBTerms_mero f (hY t ht).1 cu hcu, hypB_hnz _ _ _ hf (hY t ht).1 (hY t ht).2 cu hcu⟩)
    (fun t ht => hypB_hid _ _ _ hf (hY t ht).1 (hY t ht).2)⟩

/-- **A6e-RE (HypK, normalized).** For every embedding `σ` of `ℚ(√d)`. -/
theorem hypK_e_formB (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    RAlong (nq.q.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) := by
  obtain ⟨Y, hY, hE⟩ := hypK_e_along pr pr2 prF prG e p hp nq hq s o r hr hf hJc hcond hP
  rw [hypK6_prov pr pr2 prF prG e p hp nq hq s o r hr] at hf
  refine ⟨Y, hY, fun t ht => (hE t ht).2.2, formB_of_eAlong hJo hJc hY (fun t ht => ⟨(hE t ht).1, (hE t ht).2.1⟩)
    (fun t ht => (lvlFn_mero _ _).add ((lvlKFn_mero σ _ _).mul (hY t ht).1.meromorphicAt))
    (fun cu hcu t ht => ⟨hypKTerms_mero σ f (hY t ht).1 cu hcu,
      hypK_hnz _ _ _ _ hf σ (hY t ht).1 (hY t ht).2 cu hcu⟩)
    (fun t ht => hypK_hid _ _ _ _ hf σ (hY t ht).1 (hY t ht).2)⟩

/-- **A6e-RE (Hyp, unnormalized).** -/
theorem hyp_e_formB_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    RAlong (p.toHyp s) e J fun Y => (hypV f Y, hypTerms f) := by
  obtain ⟨Y, hY, hE⟩ := hyp_e_along_base pr pr2 prF prG e p hp hk' hn s r hr hf hJc hcond hP
  obtain ⟨c, rfl⟩ := hyp6_base_prov pr pr2 prF prG e p hp hk' hn s r hr
  refine ⟨Y, hY, fun t ht => (hE t ht).2.2, formB_of_eAlong hJo hJc hY (fun t ht => ⟨(hE t ht).1, (hE t ht).2.1⟩)
    (fun t ht => (lvlFn_mero _ _).add ((lvlFn_mero _ _).mul (hY t ht).1.meromorphicAt))
    (fun cu hcu t _ => ⟨baseTerms_mero f.base cu hcu t, hyp_hnz _ _ hf cu hcu t⟩)
    (fun t ht => hyp_hid _ _ hf (hY t ht).1 (hY t ht).2)⟩

/-- **A6e-RE (HypB, unnormalized).** -/
theorem hypB_e_formB_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    RAlong (p.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) := by
  obtain ⟨Y, hY, hE⟩ := hypB_e_along_base pr pr2 prF prG e p hp hk' hn s r hr hf hJc hcond hP
  obtain ⟨ca, cl, rfl⟩ := hypB6_base_prov pr pr2 prF prG e p hp hk' hn s r hr
  refine ⟨Y, hY, fun t ht => (hE t ht).2.2, formB_of_eAlong hJo hJc hY (fun t ht => ⟨(hE t ht).1, (hE t ht).2.1⟩)
    (fun t ht => (lvlFn_mero _ _).add ((lvlFn_mero _ _).mul (hY t ht).1.meromorphicAt))
    (fun cu hcu t ht => ⟨hypBTerms_mero f (hY t ht).1 cu hcu, hypB_hnz _ _ _ hf (hY t ht).1 (hY t ht).2 cu hcu⟩)
    (fun t ht => hypB_hid _ _ _ hf (hY t ht).1 (hY t ht).2)⟩

/-- **A6e-RE (HypK, unnormalized).** For every embedding `σ`. -/
theorem hypK_e_formB_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    RAlong (p.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) := by
  obtain ⟨Y, hY, hE⟩ := hypK_e_along_base pr pr2 prF prG e p hp hk' hn s o r hr hf hJc hcond hP
  rw [hypK6_base_prov pr pr2 prF prG e p hp hk' hn s o r hr] at hf
  refine ⟨Y, hY, fun t ht => (hE t ht).2.2, formB_of_eAlong hJo hJc hY (fun t ht => ⟨(hE t ht).1, (hE t ht).2.1⟩)
    (fun t ht => (lvlFn_mero _ _).add ((lvlKFn_mero σ _ _).mul (hY t ht).1.meromorphicAt))
    (fun cu hcu t ht => ⟨hypKTerms_mero σ f (hY t ht).1 cu hcu,
      hypK_hnz _ _ _ _ hf σ (hY t ht).1 (hY t ht).2 cu hcu⟩)
    (fun t ht => hypK_hid _ _ _ _ hf σ (hY t ht).1 (hY t ht).2)⟩

end ERoutes

end Risch.Analytic.A6e

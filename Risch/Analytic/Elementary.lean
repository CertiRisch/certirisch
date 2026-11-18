import Risch.Analytic.Real
import Risch.Structure.Switch
import Risch.DifferentialAlgebra.Restrict
import Risch.DifferentialAlgebra.Elementary
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# ADR 0037 stage A1, draft v2: elementary germs (D2) and the `notElementary` transfer

Against stage A2 as built (`Risch.Analytic`). The review's resolutions:
* H-1: `X_not_elemOver_bot` (`z` is not elementary over `ℂ`), proved; it fails under mutant P2.
* M-2: the positive tests `elem_exp_exp` (a two-step tower; fails under R1), `elem_log_one`
  (a log step), `elem_sqrt` (an algebraic step), proved.
* M-3: T7 in the hom form (`risch_notElementary_germ`); the `Realization`/`K` form is the lemma
  `risch_notElementary_germ_of_realization`. Condition (a), `gen`, is without loss of generality.
* M-1: NV2 is the Gaussian tower's germ realization (`gaussian_germ_realization`), and NV1 is the
  corollary of T7, NV2 and the library's kernel-proved `gaussian_risch`, kept in hypothesis form
  (`hg`). At the build both go in `Risch/Analytic/`; only NV1's instantiation by `gaussian_risch`
  goes in `Test/Kernel/ExitExamples.lean` (re-review M-1, the lead 2026-11-17).
* Re-review M-1: T6 (`ratZ_le_of_deriv_one`) proved (the reviewer's proof); it catches P3 by
  meaning.
* L-1: the conclusion has content where `ρ f` is analytic (C1 at such points).
-/

open Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic

open Risch

/-! ## D2: elementary germs (definitions for sign-off) -/

section Elementary

variable (z₀ : ℂ)

/-- **D-A1.** `g` is **elementary over `K`** inside the germ field: finitely many germs
`t₀, …, tₙ₋₁`, each elementary (the library's `IsElementaryOver`, Bronstein Def. 5.1.3: algebraic,
a logarithm, or an exponential) over `K⟮t₀, …, tᵢ₋₁⟯`, with `g ∈ K⟮t₀, …, tₙ₋₁⟯`. -/
def ElemOver (K : IntermediateField ℂ (M z₀)) (g : M z₀) : Prop :=
  ∃ (n : ℕ) (t : Fin n → M z₀),
    (∀ i, IsElementaryOver (IntermediateField.adjoin K (t '' Set.Iio i)) (t i)) ∧
    g ∈ IntermediateField.adjoin K (Set.range t)

/-- **D-A2.** `ℂ(z)` inside the germ field at `z₀`. -/
def ratZ : IntermediateField ℂ (M z₀) := IntermediateField.adjoin ℂ {X z₀}

/-- **D-A3 (decision D2).** An **elementary germ** at `z₀`: elementary over `ℂ(z)`. -/
def IsElementaryGerm (g : M z₀) : Prop := ElemOver z₀ (ratZ z₀) g

end Elementary

/-! ## D2's sanity tests (proved): too wide (H-1), too narrow (M-2), degenerate -/

/-- An element algebraic over a field of constants is a constant (char 0). -/
theorem deriv_eq_zero_of_isAlgebraic_const {F₀ L : Type*} [Field F₀] [Field L] [CharZero L]
    [Differential L] [Algebra F₀ L] (F : IntermediateField F₀ L) (hF : ∀ x ∈ F, x′ = 0)
    {t : L} (ht : IsAlgebraic F t) : t′ = 0 := by
  have hint : IsIntegral F t := ht.isIntegral
  set p := minpoly F t
  set pL : Polynomial L := p.map (algebraMap F L)
  have h0 := Differential.deriv_aeval_eq (A := L) t pL
  have hpL : Polynomial.aeval t pL = 0 := by
    simp only [pL, Polynomial.aeval_map_algebraMap]; exact minpoly.aeval F t
  rw [hpL, Derivation.map_zero] at h0
  have hmc : Differential.mapCoeffs pL = 0 := by
    ext n
    rw [Differential.coeff_mapCoeffs]
    simp only [pL, Polynomial.coeff_map, Polynomial.coeff_zero]
    exact hF _ (p.coeff n).2
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hd : Polynomial.aeval t (Polynomial.derivative p) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval F t)
  have hdL : Polynomial.aeval t (Polynomial.derivative pL) =
      Polynomial.aeval t (Polynomial.derivative p) := by
    simp [pL, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  rw [hmc, map_zero, zero_add, hdL] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left hd

/-- The field generated over the constants `⊥` by constants consists of constants. -/
theorem deriv_eq_zero_of_mem_adjoin_bot {z₀ : ℂ} (S : Set (M z₀)) (hS : ∀ s ∈ S, s′ = 0) :
    ∀ x ∈ IntermediateField.adjoin (⊥ : IntermediateField ℂ (M z₀)) S, x′ = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap k =>
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp k.2
    show ((k : M z₀))′ = 0
    rw [← hc]; exact const_deriv z₀ c
  | add x y _ _ hx hy => rw [Derivation.map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx =>
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero, Derivation.map_zero]
    · have h1 : (x * x⁻¹)′ = 0 := by rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero]
      rw [Derivation.leibniz, hx, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hx0

/-- **H-1: `z` is not elementary over `ℂ`.** Every generator of a tower over the constants is a
constant (algebraic: `deriv_eq_zero_of_isAlgebraic_const`; log: `t′ = u′/u = 0`; exp:
`t′ = t·u′ = 0`), so the generated field consists of constants, and `X′ = 1`. -/
theorem X_not_elemOver_bot (z₀ : ℂ) : ¬ ElemOver z₀ ⊥ (X z₀) := by
  rintro ⟨n, t, ht, hg⟩
  have key : ∀ k, ∀ i : Fin n, i.val = k → (t i)′ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have hF : ∀ x ∈ IntermediateField.adjoin (⊥ : IntermediateField ℂ (M z₀)) (t '' Set.Iio i),
          x′ = 0 :=
        deriv_eq_zero_of_mem_adjoin_bot _ (by
          rintro _ ⟨j, hj, rfl⟩
          exact ih j.val (hik ▸ hj) j rfl)
      rcases ht i with halg | ⟨u, hu, hlog⟩ | ⟨ht0, u, hexp⟩
      · exact deriv_eq_zero_of_isAlgebraic_const _ hF halg
      · rw [hlog, Differential.logDeriv, hF _ u.2, zero_div]
      · rw [hF _ u.2, Differential.logDeriv, div_eq_zero_iff] at hexp
        exact hexp.resolve_right ht0
  have h := deriv_eq_zero_of_mem_adjoin_bot _ (by
    rintro _ ⟨i, rfl⟩; exact key i.val i rfl) _ hg
  rw [X_deriv] at h
  exact one_ne_zero h

theorem X_mem_ratZ (z₀ : ℂ) : X z₀ ∈ ratZ z₀ := IntermediateField.subset_adjoin _ _ rfl

theorem X_ne_zero (z₀ : ℂ) : X z₀ ≠ 0 := fun h => by
  have := X_deriv z₀; rw [h, Derivation.map_zero] at this; exact zero_ne_one this

/-- The exponential germ. -/
def expG (z₀ : ℂ) : M z₀ := mk z₀ Complex.exp analyticAt_cexp.meromorphicAt

theorem expG_deriv (z₀ : ℂ) : (expG z₀)′ = expG z₀ := by
  rw [expG, deriv_mk]; simp only [Complex.deriv_exp]

theorem expG_ne_zero (z₀ : ℂ) : expG z₀ ≠ 0 :=
  mk_ne_zero z₀ analyticAt_cexp (Complex.exp_ne_zero _)

/-- `e^{e^z}`. -/
def expExpG (z₀ : ℂ) : M z₀ :=
  mk z₀ (Complex.exp ∘ Complex.exp) (analyticAt_cexp.comp analyticAt_cexp).meromorphicAt

/-- **Test (M-2, a two-step tower; catches R1):** `e^{e^z}` is an elementary germ: `t₀ = e^z` over
`ℂ(z)`, then `t₁ = e^{t₀}` over `ℂ(z)(t₀)` (its `u = t₀` lies only in the second field). -/
theorem elem_exp_exp (z₀ : ℂ) : IsElementaryGerm z₀ (expExpG z₀) := by
  have h1 : (expExpG z₀)′ = expExpG z₀ * expG z₀ := by
    rw [expExpG, expG, deriv_mk, mk_mul, mk_eq_mk]
    refine Filter.Eventually.of_forall fun z => ?_
    exact ((Complex.hasDerivAt_exp (Complex.exp z)).comp z (Complex.hasDerivAt_exp z)).deriv
  have h10 : expExpG z₀ ≠ 0 := mk_ne_zero z₀ (analyticAt_cexp.comp analyticAt_cexp)
    (Complex.exp_ne_zero _)
  refine ⟨2, ![expG z₀, expExpG z₀], fun i => ?_, IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩⟩
  fin_cases i
  · refine Or.inr (Or.inr ⟨expG_ne_zero z₀, ⟨X z₀, IntermediateField.algebraMap_mem _
      (⟨X z₀, X_mem_ratZ z₀⟩ : ↥(ratZ z₀))⟩, ?_⟩)
    show (expG z₀)′ / expG z₀ = (X z₀)′
    rw [expG_deriv, X_deriv, div_self (expG_ne_zero z₀)]
  · refine Or.inr (Or.inr ⟨h10, ⟨expG z₀, IntermediateField.subset_adjoin _ _
      ⟨0, by simp, rfl⟩⟩, ?_⟩)
    show (expExpG z₀)′ / expExpG z₀ = (expG z₀)′
    rw [h1, expG_deriv, mul_div_cancel_left₀ _ h10]

/-- The germ of the principal `log` at `1`. -/
def logG : M (1 : ℂ) :=
  mk 1 Complex.log (analyticAt_clog (by simp [Complex.mem_slitPlane_iff])).meromorphicAt

/-- **Test (M-2, a log step):** `log z` at `z₀ = 1` is an elementary germ (`t′ = X′/X`). -/
theorem elem_log_one : IsElementaryGerm 1 logG := by
  have hX0 := X_ne_zero (1 : ℂ)
  have hd : logG′ * X 1 = 1 := by
    rw [logG, deriv_mk, X, mk_mul, mk_one, mk_eq_mk]
    have hs : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff])
    filter_upwards [nhdsWithin_le_nhds hs] with z hz
    simp only [Pi.mul_apply, id]
    rw [(Complex.hasDerivAt_log hz).deriv, inv_mul_cancel₀ (Complex.slitPlane_ne_zero hz)]
  refine ⟨1, ![logG], fun i => ?_, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  fin_cases i
  refine Or.inr (Or.inl ⟨⟨X 1, IntermediateField.algebraMap_mem _
    (⟨X 1, X_mem_ratZ 1⟩ : ↥(ratZ 1))⟩, fun h => hX0 (congrArg Subtype.val h), ?_⟩)
  show logG′ = (X 1)′ / X 1
  rw [X_deriv, eq_div_iff hX0, hd]

/-- `√(1 + z²)` near `0`, as `exp(log(1 + z²)/2)`. -/
def sqrtF (z : ℂ) : ℂ := Complex.exp (Complex.log (1 + z ^ 2) * (1 / 2))

theorem sqrtF_analytic : AnalyticAt ℂ sqrtF 0 := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => 1 + z ^ 2) 0 := by fun_prop
  have h2 := h1.clog (by simp [Complex.mem_slitPlane_iff])
  exact (h2.mul analyticAt_const).cexp

/-- **Test (M-2, an algebraic step):** `√(1 + z²)` at `z₀ = 0` is an elementary germ: a root of
`T² − (1 + z²)` over `ℂ(z)`. -/
theorem elem_sqrt : IsElementaryGerm 0 (mk 0 sqrtF sqrtF_analytic.meromorphicAt) := by
  set t := mk 0 sqrtF sqrtF_analytic.meromorphicAt
  have hc : (1 + X (0 : ℂ) ^ 2) ∈ ratZ 0 :=
    add_mem (one_mem _) (pow_mem (X_mem_ratZ 0) 2)
  have hsq : t ^ 2 = 1 + X 0 ^ 2 := by
    rw [mk_pow, X, mk_pow, mk_one, mk_add, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + z ^ 2 ≠ 0 :=
      (show ContinuousAt (fun z : ℂ => 1 + z ^ 2) 0 by fun_prop).eventually_ne (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp only [Pi.pow_apply, Pi.add_apply, id, sqrtF]
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (1 + z ^ 2) * (1 / 2)) =
      Complex.log (1 + z ^ 2) by ring, Complex.exp_log hz]
  refine ⟨1, ![t], fun i => ?_, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  fin_cases i
  let F := IntermediateField.adjoin (↥(ratZ (0 : ℂ)))
    ((![t] : Fin 1 → M (0 : ℂ)) '' Set.Iio (0 : Fin 1))
  let c : F := ⟨1 + X (0 : ℂ) ^ 2, IntermediateField.algebraMap_mem F
    (⟨1 + X (0 : ℂ) ^ 2, hc⟩ : ↥(ratZ (0 : ℂ)))⟩
  refine Or.inl ⟨Polynomial.X ^ 2 - Polynomial.C c, Polynomial.X_pow_sub_C_ne_zero (by norm_num) c,
    ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  show t ^ 2 - (1 + X (0 : ℂ) ^ 2) = 0
  rw [hsq, sub_self]

/-- Degenerate base: over the whole germ field every germ is "elementary" (no steps). -/
theorem elemOver_top (z₀ : ℂ) (g : M z₀) : ElemOver z₀ ⊤ g :=
  ⟨0, Fin.elim0, fun i => i.elim0,
    (IntermediateField.adjoin _ _).algebraMap_mem
      (⟨g, trivial⟩ : ↥(⊤ : IntermediateField ℂ (M z₀)))⟩

/-! ## The transfer -/

section Transfer

variable {z₀ : ℂ}

/-- **T1** (prototyped, `AlgClosed.lean`). An algebraic adjunction to a `′`-closed intermediate
field keeps `t′` in `F⟮t⟯`: differentiate the minimal polynomial; it is separable (char 0). -/
theorem deriv_mem_adjoin_of_isAlgebraic {F₀ L : Type*} [Field F₀] [Field L] [CharZero L]
    [Differential L] [Algebra F₀ L] (F : IntermediateField F₀ L) (hF : ∀ x ∈ F, x′ ∈ F)
    {t : L} (ht : IsAlgebraic F t) : t′ ∈ IntermediateField.adjoin F {t} := by
  have hint : IsIntegral F t := ht.isIntegral
  set p := minpoly F t
  set pL : Polynomial L := p.map (algebraMap F L)
  have h0 := Differential.deriv_aeval_eq (A := L) t pL
  have hpL : Polynomial.aeval t pL = 0 := by
    simp only [pL, Polynomial.aeval_map_algebraMap]; exact minpoly.aeval F t
  rw [hpL, Derivation.map_zero] at h0
  have hlift : Differential.mapCoeffs pL ∈ Polynomial.lifts (algebraMap F L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Differential.coeff_mapCoeffs]
    simp only [pL, Polynomial.coeff_map]
    exact ⟨⟨_, hF _ (p.coeff n).2⟩, rfl⟩
  obtain ⟨q, hq⟩ := hlift
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hd : Polynomial.aeval t (Polynomial.derivative p) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval F t)
  have hdL : Polynomial.aeval t (Polynomial.derivative pL) =
      Polynomial.aeval t (Polynomial.derivative p) := by
    simp [pL, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have hqL : Polynomial.aeval t (Differential.mapCoeffs pL) = Polynomial.aeval t q := by
    rw [← hq]; simp [Polynomial.aeval_map_algebraMap]
  have hmem : ∀ q : Polynomial F, Polynomial.aeval t q ∈ IntermediateField.adjoin F {t} :=
    fun q => IntermediateField.algebra_adjoin_le_adjoin F {t}
      (Polynomial.aeval_mem_adjoin_singleton F t)
  have ht' : t′ = -(Polynomial.aeval t q) / Polynomial.aeval t (Polynomial.derivative p) := by
    rw [hdL, hqL] at h0
    rw [eq_div_iff hd]
    linear_combination -h0
  rw [ht']
  exact div_mem (neg_mem (hmem q)) (hmem _)

/-- A field generated over a `′`-closed `K` by elements whose derivatives lie in it is `′`-closed
(the library's `adjoin_deriv_mem`, with `K`'s restricted derivation unfolded). -/
theorem adjoin_closed (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) (S : Set (M z₀))
    (hS : ∀ s ∈ S, s′ ∈ IntermediateField.adjoin K S) :
    ∀ x ∈ IntermediateField.adjoin K S, x′ ∈ IntermediateField.adjoin K S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap k => exact IntermediateField.algebraMap_mem _ (⟨_, hK _ k.2⟩ : K)
  | add x y _ _ hx hy => rw [Derivation.map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx

/-- The same over `ℂ` (whose elements are constants of the germ field). -/
theorem adjoin_closed_C (S : Set (M z₀)) (hS : ∀ s ∈ S, s′ ∈ IntermediateField.adjoin ℂ S) :
    ∀ x ∈ IntermediateField.adjoin ℂ S, x′ ∈ IntermediateField.adjoin ℂ S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap k => rw [const_deriv]; exact zero_mem _
  | add x y _ _ hx hy => rw [Derivation.map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx

/-- Enlarging the base enlarges the generated field. -/
theorem adjoin_subset_adjoin_of_le {K K' : IntermediateField ℂ (M z₀)} (h : K ≤ K')
    (S : Set (M z₀)) :
    ((IntermediateField.adjoin K S : IntermediateField K (M z₀)) : Set (M z₀)) ⊆
      IntermediateField.adjoin K' S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
  | algebraMap k => exact IntermediateField.algebraMap_mem _ (⟨k, h k.2⟩ : K')
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy
  | inv x _ hx => exact inv_mem hx

/-- The generators of `F⟮range t⟯`, as elements of it, generate it. -/
theorem adjoin_range_eq_top {F E ι : Type*} [Field F] [Field E] [Algebra F E] (t : ι → E)
    (gen : ι → IntermediateField.adjoin F (Set.range t)) (hgen : ∀ i, (gen i : E) = t i) :
    IntermediateField.adjoin F (Set.range gen) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : E) ∈ (IntermediateField.adjoin F (Set.range gen)).map (IntermediateField.val _) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    have : (⇑(IntermediateField.val _) ∘ gen) = t := funext hgen
    rw [this]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

/-- Each generator's derivative lies in the field generated up to it (T2's induction). -/
theorem elemOver_step_deriv (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) {n : ℕ}
    {t : Fin n → M z₀}
    (ht : ∀ i, IsElementaryOver (IntermediateField.adjoin K (t '' Set.Iio i)) (t i)) :
    ∀ i : Fin n, (t i)′ ∈ IntermediateField.adjoin K (t '' Set.Iic i) := by
  have key : ∀ k, ∀ i : Fin n, i.val = k →
      (t i)′ ∈ IntermediateField.adjoin K (t '' Set.Iic i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have hFle : IntermediateField.adjoin K (t '' Set.Iio i) ≤
          IntermediateField.adjoin K (t '' Set.Iic i) :=
        IntermediateField.adjoin.mono _ _ _ (Set.image_mono Set.Iio_subset_Iic_self)
      have hF : ∀ x ∈ IntermediateField.adjoin K (t '' Set.Iio i),
          x′ ∈ IntermediateField.adjoin K (t '' Set.Iio i) := adjoin_closed K hK _ (by
        rintro _ ⟨j, hj, rfl⟩
        have := ih j.val (hik ▸ hj) j rfl
        exact IntermediateField.adjoin.mono _ _ _
          (Set.image_mono fun l (hl : l ≤ j) => (lt_of_le_of_lt hl hj : l < i)) this)
      rcases ht i with halg | ⟨u, hu, hlog⟩ | ⟨ht0, u, hexp⟩
      · have h1 := deriv_mem_adjoin_of_isAlgebraic _ hF halg
        have h2 : (t i)′ ∈ IntermediateField.restrictScalars K
            (IntermediateField.adjoin (IntermediateField.adjoin K (t '' Set.Iio i)) {t i}) :=
          (IntermediateField.mem_restrictScalars _).mpr h1
        rw [IntermediateField.adjoin_adjoin_left] at h2
        refine IntermediateField.adjoin.mono _ _ _ ?_ h2
        rintro _ (h | h)
        · exact Set.image_mono Set.Iio_subset_Iic_self h
        · rw [Set.mem_singleton_iff.mp h]; exact ⟨i, le_refl i, rfl⟩
      · rw [hlog, Differential.logDeriv]
        exact hFle (div_mem (hF _ u.2) u.2)
      · have h1 : (t i)′ = t i * (u : M z₀)′ := by
          rw [← hexp, Differential.logDeriv, mul_div_cancel₀ _ ht0]
        rw [h1]
        exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨i, le_refl i, rfl⟩) (hFle (hF _ u.2))
  exact fun i => key i.val i rfl

/-- **T2.** The field an elementary germ tower generates over a `′`-closed `K` is `′`-closed.
*Plan: induction on `i`; exp and log steps by their equations, algebraic steps by T1; then the
library's `adjoin_deriv_mem`.* -/
theorem elemOver_closed (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) {n : ℕ}
    {t : Fin n → M z₀}
    (ht : ∀ i, IsElementaryOver (IntermediateField.adjoin K (t '' Set.Iio i)) (t i)) :
    ∀ x ∈ IntermediateField.adjoin K (Set.range t),
      x′ ∈ IntermediateField.adjoin K (Set.range t) :=
  adjoin_closed K hK _ (by
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _)
      (elemOver_step_deriv K hK ht i))

/-- **Transport of `IsElementaryOver`** from `E` down to a `′`-closed intermediate field `B`
(with the restricted derivation): a converse of the library's `IsElementaryOver.map` along `B.val`. -/
theorem isElementaryOver_of_val {F E : Type*} [Field F] [Field E] [Algebra F E] [Differential E]
    (B : IntermediateField F E) (hB : ∀ x ∈ B, x′ ∈ B) (S : Set B) (x : B)
    (h : IsElementaryOver (IntermediateField.adjoin F (B.val '' S)) (x : E)) :
    letI := restrictDifferential B hB
    IsElementaryOver (IntermediateField.adjoin F S) x := by
  letI := restrictDifferential B hB
  have hmap : (IntermediateField.adjoin F S).map B.val =
      IntermediateField.adjoin F (B.val '' S) :=
    IntermediateField.adjoin_map _ _ _
  have hmem : ∀ y ∈ IntermediateField.adjoin F (B.val '' S),
      ∃ z : IntermediateField.adjoin F S, ((z : B) : E) = y := fun y hy => by
    rw [← hmap] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨⟨z, hz⟩, rfl⟩
  let f : IntermediateField.adjoin F S →+* IntermediateField.adjoin F (B.val '' S) :=
    { toFun := fun z => ⟨((z : B) : E), by rw [← hmap]; exact ⟨z, z.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hd : ∀ y : B, ((y′ : B) : E) = (y : E)′ := fun y => rfl
  have hld : ∀ y : B, ((Differential.logDeriv y : B) : E) = Differential.logDeriv (y : E) :=
    fun y => by
      rw [Differential.logDeriv, Differential.logDeriv, ← hd]
      push_cast
      rfl
  rcases h with halg | ⟨u, hu, hlog⟩ | ⟨ht0, u, hexp⟩
  · refine Or.inl (IsAlgebraic.of_ringHom_of_comp_eq (a := x) f B.val halg ?_ B.val.injective ?_)
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz⟩ := hmem y hy
      exact ⟨z, Subtype.ext hz⟩
    · ext z; rfl
  · obtain ⟨u', hu'⟩ := hmem u u.2
    refine Or.inr (Or.inl ⟨u', fun h0 => hu (Subtype.ext ?_), Subtype.ext ?_⟩)
    · rw [← hu', h0]; rfl
    · rw [hld, hu', hd]; exact hlog
  · obtain ⟨u', hu'⟩ := hmem u u.2
    refine Or.inr (Or.inr ⟨fun h0 => ht0 (by rw [h0]; rfl), u', Subtype.ext ?_⟩)
    rw [hld, hd, hu']; exact hexp

/-- **T3.** An elementary germ antiderivative of `a ∈ K` gives the formal statement.
*Plan: `L := K⟮t⟯` with `restrictDifferential` (T2), `DifferentialAlgebra K L`
(`differentialAlgebra_restrict` pattern), the tower `gen i := ⟨tᵢ, _⟩`, each step transported from
`M` to `L` along the inclusion (a converse of the library's `IsElementaryOver.map`), `top` by
`IntermediateField.adjoin` on the preimage.* -/
theorem hasElemAny_of_elemOver (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) (a : K)
    (h : ∃ g : M z₀, ElemOver z₀ K g ∧ g′ = (a : M z₀)) :
    letI := restrictDifferential K hK
    HasElementaryIntegralAnyConstants K a := by
  letI := restrictDifferential K hK
  obtain ⟨g, ⟨n, t, ht, hg⟩, hga⟩ := h
  have hB := elemOver_closed K hK ht
  letI : Differential (IntermediateField.adjoin K (Set.range t)) := restrictDifferential _ hB
  haveI : DifferentialAlgebra K (IntermediateField.adjoin K (Set.range t)) :=
    ⟨fun c => Subtype.ext rfl⟩
  let gen : Fin n → IntermediateField.adjoin K (Set.range t) := fun i =>
    ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨IntermediateField.adjoin K (Set.range t), inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨⟨n, gen, fun i => ?_, adjoin_range_eq_top t gen fun _ => rfl⟩⟩,
    ⟨⟨g, hg⟩, Subtype.ext hga⟩⟩
  have himg : (IntermediateField.val (IntermediateField.adjoin K (Set.range t))) ''
      (gen '' Set.Iio i) = t '' Set.Iio i := by
    rw [Set.image_image]; rfl
  have hi := ht i
  rw [← himg] at hi
  exact isElementaryOver_of_val _ hB _ (gen i) hi

/-- **T4 (the transfer).** A formal non-elementarity statement over a `′`-closed subfield `K` of
the germ field rules out every elementary germ antiderivative over `K`. -/
theorem not_elemOver_of_formal (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) (a : K)
    (h : letI := restrictDifferential K hK
      ¬ HasElementaryIntegralAnyConstants K a) :
    ¬ ∃ g : M z₀, ElemOver z₀ K g ∧ g′ = (a : M z₀) :=
  fun hg => h (hasElemAny_of_elemOver K hK a hg)

/-- **T5 (monotonicity).** *Plan: the same generators; `IsElementaryOver.mono`.* -/
theorem elemOver_mono {K K' : IntermediateField ℂ (M z₀)} (hle : K ≤ K') {g : M z₀}
    (hg : ElemOver z₀ K g) : ElemOver z₀ K' g := by
  obtain ⟨n, t, ht, hg⟩ := hg
  exact ⟨n, t, fun i => (ht i).mono (adjoin_subset_adjoin_of_le hle _),
    adjoin_subset_adjoin_of_le hle _ hg⟩

/-- **T6.** A subfield containing an element with derivative `1` contains `ℂ(z)`.
`y − X` has derivative 0, so it is a constant (`constants`); `X = y − c ∈ K`. (The re-review's
proof, `ProbeT6.lean`.) Under P3 (`ratZ = ⊤`) the statement is false (take `K = ℂ⟮X⟯`). -/
theorem ratZ_le_of_deriv_one (K : IntermediateField ℂ (M z₀)) {y : M z₀} (hy : y ∈ K)
    (hy' : y′ = 1) : ratZ z₀ ≤ K := by
  have h0 : (y - X z₀)′ = 0 := by rw [Derivation.map_sub, hy', X_deriv, sub_self]
  obtain ⟨c, hc⟩ := constants z₀ _ h0
  have hX : X z₀ = y - algebraMap ℂ (M z₀) c := by rw [hc]; ring
  rw [ratZ, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  rw [hX]
  exact sub_mem hy (K.algebraMap_mem c)


/-- `x′ = 1` at every level. -/
theorem tower_D_x : {n : ℕ} → (T : Tower n) → T.D (Lvl.x n) = 1
  | _, .base => Tower.D_base_x
  | _, .snoc T s => by rw [Lvl.x_succ, Tower.D_up, tower_D_x T, map_one]

/-- **T7′ (the `Realization`/`K` form; a lemma).** If `risch` answers `notElementary`, then for
every realization of the tower in a `′`-closed subfield `K` of the germ field, no elementary germ
has derivative `ρ f`. *Plan: `risch_sound`; `ρ(x)′ = 1` and T6 give `ℂ(z) ≤ K`; T5; T4.* -/
theorem risch_notElementary_germ_of_realization {n : ℕ} (T : Tower n) (f : Lvl n)
    (hr : risch T f = .notElementary) (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) :
    letI := restrictDifferential K hK
    ∀ ρ : Realization T ℂ K,
      ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = ((ρ.ρ f : K) : M z₀) := by
  letI := restrictDifferential K hK
  rintro ρ ⟨g, hge, hg'⟩
  have hs : (risch T f).Holds ρ := risch_sound T f ρ
  rw [hr] at hs
  refine hs (hasElemAny_of_elemOver K hK _ ⟨g, elemOver_mono ?_ hge, hg'⟩)
  refine ratZ_le_of_deriv_one K (ρ.ρ (Lvl.x n)).2 ?_
  have h1 := congrArg Subtype.val (ρ.deriv (Lvl.x n))
  rw [tower_D_x, map_one] at h1
  exact h1.symm

/-- **T7 (A1 headline; the hom form, review M-3).** If `risch T f = .notElementary`, then for every
differential ring hom `ρ` from the tower's field into the germ field at `z₀`, no **elementary germ**
has derivative `ρ f`. The conditions: (b) constants `ℂ` and (c) D2 are in the statement; (a)
`gen` is without loss of generality (`K` := the field `ℂ` and `range ρ` generate is `′`-closed,
its constants are `ℂ` by `constants`, and `gen` holds by construction); (d) a `ρ` exists for the
Gaussian (NV2). The conclusion has content where `ρ f` is analytic: there a primitive germ exists
(C1). At a pole with nonzero residue of `ρ f` no primitive germ exists, so the conclusion is
trivially true there (review L-1). *Plan: `K := ℂ⟮range ρ⟯`, `hK` by `adjoin_deriv_mem`, the
realization (`ρ` corestricted to `K`; `deriv` from `hρ`; `const` by `const_deriv`; `constants` by
`constants`; `gen` by the adjoin of the preimage), then T7′.* -/
theorem risch_notElementary_germ {n : ℕ} (T : Tower n) (f : Lvl n)
    (hr : risch T f = .notElementary) (ρ : Lvl n →+* M z₀) (hρ : ∀ a, ρ (T.D a) = (ρ a)′) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = ρ f := by
  let K := IntermediateField.adjoin ℂ (Set.range ρ)
  have hK : ∀ x ∈ K, x′ ∈ K := adjoin_closed_C _ (by
    rintro _ ⟨a, rfl⟩
    rw [← hρ]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  letI := restrictDifferential K hK
  let ρK : Lvl n →+* K := ρ.codRestrict K fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  let R : Realization T ℂ K :=
    { ρ := ρK
      deriv := fun a => Subtype.ext (hρ a)
      const := fun c => Subtype.ext (const_deriv z₀ c)
      constants := fun y hy => by
        obtain ⟨c, hc⟩ := constants z₀ (y : M z₀) (congrArg Subtype.val hy)
        exact ⟨c, Subtype.ext hc⟩
      gen := adjoin_range_eq_top ρ ρK fun _ => rfl }
  exact risch_notElementary_germ_of_realization T f hr K hK R

end Transfer

/-! ## The control C1 (review M-3, L-1) -/

/-- **Control C1 (what it shows, review M-3).** In the whole germ field every analytic germ has an
antiderivative, so `HasElementaryIntegralAnyConstants (M z₀) a` holds for every analytic `a`: the
formal meaning cannot be read in `M z₀` itself. That is why T4 is applied at a subfield `K`, and
why D2's restriction to elementary germs is essential. It also says where T7's conclusion has
content: at a point where `ρ f` is analytic (L-1). *Plan: `DifferentiableOn.isExactOn_ball` on a
disc around `z₀`.* -/
theorem exists_primitive_germ (z₀ : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    ∃ g : M z₀, g′ = mk z₀ f hf.meromorphicAt := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (Metric.ball z₀ r) := fun z hz =>
    (hball z hz).differentiableAt.differentiableWithinAt
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  have hFa : AnalyticAt ℂ F z₀ := by
    have : DifferentiableOn ℂ F (Metric.ball z₀ r) := fun z hz =>
      (hF z hz).differentiableAt.differentiableWithinAt
    exact this.analyticAt (Metric.ball_mem_nhds z₀ hr)
  refine ⟨mk z₀ F hFa.meromorphicAt, ?_⟩
  rw [deriv_mk, mk_eq_mk]
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr)] with z hz
  exact (hF z hz).deriv

end Risch.Analytic

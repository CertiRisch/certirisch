import Risch.Analytic.Cross
import Risch.Analytic.TrigGerm2

/-!
# ADR 0066, stage A6d-1a: the trig route's `direct` answers on whole intervals

`routeTrig3`'s `direct` `integral` answers on `ℚ(x)` (ADR 0066 §17–§18): the chart `τ_q = tan(qz/2)` as a
function (D-τ `tauq`, `tGerm_eq`); A6c's crossing and assembly for any coherent family (`*_gen`); the trig family
from A5b-TD at every point of an interval, chart points included (A6d-F `trig_family_exists`); the ∀ form, the ∃
form and the lattice (A6d-R∀/R∃), the unconditional corollary (A6d-U) and its composition from `KHypsK` alone
(A6d-C `trig_cross_of_hyps`); and the real pullback identity (A6d-P `trig_pullback`). A6d-1b (the explicit
floor-and-period formula) is not here.
-/

open Filter Topology

namespace Risch.Analytic.A6d

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c
open Risch.Analytic.A5b Risch.Build Risch.Trig
open scoped Differential

/-! ## The chart `t = tan(qz/2)` as a function -/

/-- `τ_q(z) = −i·(e^{iqz} − 1)/(e^{iqz} + 1)`, which is `tan(qz/2)` (`tOf` of `u = e^{iqz}`). -/
noncomputable def tauq (q : ℚ) (z : ℂ) : ℂ :=
  -Complex.I * (Complex.exp (Complex.I * q * z) - 1) / (Complex.exp (Complex.I * q * z) + 1)

theorem tauq_mero (q : ℚ) (z₀ : ℂ) : MeromorphicAt (tauq q) z₀ := by
  have he : AnalyticAt ℂ (fun z => Complex.exp (Complex.I * q * z)) z₀ :=
    (analyticAt_const.mul analyticAt_id).cexp
  exact ((MeromorphicAt.const _ z₀).mul (he.meromorphicAt.sub (MeromorphicAt.const 1 z₀))).div
    (he.meromorphicAt.add (MeromorphicAt.const 1 z₀))

/-- **A6d-T (`tGerm` is a fixed function's germ).** At any `z₀` and for any exp domain, A5b's
`tGerm D q` is the germ of `τ_q`. -/
theorem tGerm_eq {z₀ : ℂ} (D : ExpDomain z₀) (q : ℚ) :
    tGerm D q = mk z₀ (tauq q) (tauq_mero q z₀) := by
  have hl : AnalyticAt ℂ (fun z => Complex.I * q * z) z₀ := analyticAt_const.mul analyticAt_id
  have hu : uOf (σZ z₀) D.toExpLog (X z₀) q =
      mk z₀ (fun z => Complex.exp (Complex.I * q * z)) hl.cexp.meromorphicAt := by
    show expAn z₀ (σZ z₀ (ι * (q : QI)) * X z₀) = _
    have h1 : σZ z₀ (ι * (q : QI)) * X z₀ = mk z₀ (fun z => Complex.I * q * z) hl.meromorphicAt := by
      show algebraMap ℂ (M z₀) (σC (ι * (q : QI))) * X z₀ = _
      rw [map_mul σC, σC_ι, map_ratCast]
      show mk z₀ _ (MeromorphicAt.const _ z₀) * mk z₀ id (MeromorphicAt.id z₀) = _
      rw [mk_mul, mk_eq_mk]
      exact Eventually.of_forall fun z => by simp
    rw [h1, expAn_mk hl]
    rfl
  show tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) q) = _
  rw [tOf, hu]
  have hI : σZ z₀ ι = mk z₀ (fun _ => Complex.I) (MeromorphicAt.const _ z₀) := by
    show algebraMap ℂ (M z₀) (σC ι) = _
    rw [σC_ι]; rfl
  rw [hI, div_eq_mul_inv]
  have hm : MeromorphicAt (fun z => Complex.exp (Complex.I * q * z) + 1) z₀ :=
    hl.cexp.meromorphicAt.add (MeromorphicAt.const 1 z₀)
  rw [show mk z₀ (fun z => Complex.exp (Complex.I * q * z)) hl.cexp.meromorphicAt + 1 =
      mk z₀ _ hm from by rw [mk_one, mk_add]; rfl, mk_inv' hm, mk_one]
  rw [show mk z₀ (fun z => Complex.exp (Complex.I * q * z)) hl.cexp.meromorphicAt -
      mk z₀ (fun _ => (1 : ℂ)) (MeromorphicAt.const 1 z₀) =
      mk z₀ _ (hl.cexp.meromorphicAt.sub (MeromorphicAt.const 1 z₀)) from by
        rw [sub_eq_add_neg, mk_neg, mk_add, mk_eq_mk]
        exact Eventually.of_forall fun z => by simp [sub_eq_add_neg]]
  rw [mk_neg, mk_mul, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z => by simp [tauq, div_eq_mul_inv]


/-! ## Coherence with a meromorphic generator -/

/-- **A6d-G (A6-G with poles).** A family of ring homs on `I` reading every generator as the germ
of a fixed function **meromorphic** there reads every element coherently (the proof of A6a's
`coherent_of_gens`: the coherent elements are a subfield). -/
theorem coherent_of_gens_mero {n : ℕ} (I : Set ℝ) (φ : ∀ s : ℝ, s ∈ I → (Lvl n →+* M (s : ℂ)))
    (g : Fin (n + 1) → ℂ → ℂ)
    (hg : ∀ i s (hs : s ∈ I), ∃ h : MeromorphicAt (g i) s, φ s hs (Lvl.gens n i) = mk (s : ℂ) (g i) h)
    (a : Lvl n) : CohF I fun s hs => φ s hs a := by
  refine Lvl.mem_of_gens (cohSub I φ) (fun i r hr => ?_) a
  exact ⟨g i, Eventually.of_forall fun s hs => hg i s hs⟩

/-! ## The certificate's identity behind a scaled embedding -/

open Classical in
/-- **A6d-I (the identity at a point, scaled).** Behind a scaled embedding `ι` (`ι a′ = w·(ι a)′`,
`w ≠ 0`) and a differential map `ψ` of the tower, if the top value reads as `w·F`, then `F` is
the certificate's derivative read through `φ = ι ∘ ψ`, in `M z₀`'s own derivation (`w` cancels).
This is the structure-form identity of A5b-DS, with no branches. (`hw` is not needed: with `w = 0`, `hι`
forces `ι((ψ x)′) = 0` while `(ψ x)′ = 1`, so the hypotheses are inconsistent; review N-1 and its `S1_true`. It is
kept because A5b-TD supplies it.) -/
theorem scaled_identity {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true) {z₀ : ℂ} {K : Type} [Field K] [Differential K]
    [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀) (hw : w ≠ 0) (hι : ∀ a : K, ι a′ = w * (ι a)′)
    (ψ : Lvl n →+* K) (hψ : ∀ a, ψ (T.D a) = (ψ a)′) (F : M z₀) (htop : ι (ψ f₀) = w * F) :
    F = ((ι.toRingHom.comp ψ) c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) *
        Differential.logDeriv ((ι.toRingHom.comp ψ) cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α *
        Differential.logDeriv (rootArg z₀ (ι.toRingHom.comp ψ) rs α)).sum := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have hconst : ∀ a : ℂ, (algebraMap ℂ K a)′ = 0 := fun a => hinj (by
    rw [hι, AlgHom.commutes, const_deriv, mul_zero, map_zero])
  have hlog : ∀ a : K, ι (Differential.logDeriv a) = w * Differential.logDeriv (ι a) := fun a => by
    simp only [Differential.logDeriv, map_div₀, hι, mul_div_assoc]
  have hev : ∀ (p : Polynomial (Lvl n)) (y : K),
      ι ((p.map ψ).eval y) = (p.map (ι.toRingHom.comp ψ)).eval (ι y) := fun p y => by
    rw [Polynomial.eval_map, Polynomial.eval_map]
    exact Polynomial.hom_eval₂ p ψ ι.toRingHom y
  have hlogs : ι ((c.logs.map fun cu => ((cu.1 : ℚ) : K) * Differential.logDeriv (ψ cu.2)).sum) =
      w * (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) *
        Differential.logDeriv ((ι.toRingHom.comp ψ) cu.2)).sum := by
    rw [map_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun cu _ => ?_
    simp only [Function.comp_apply, map_mul, map_ratCast, hlog, RingHom.coe_comp,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  have hroots : ι ((c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ K α *
        Differential.logDeriv (((CompPoly.CPolynomial.toPoly rs.S).map ψ).eval (algebraMap ℂ K α))).sum) =
      w * (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α *
        Differential.logDeriv (rootArg z₀ (ι.toRingHom.comp ψ) rs α)).sum := by
    rw [map_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun rs _ => ?_
    simp only [Function.comp_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, AlgHom.commutes, hlog, hev, AlgHom.commutes]
    simp only [rootArg]
    ring
  have hs0 := checkTowerIntegral_sound_gen T c hc ψ hψ (C := ℂ) hconst
  have key : w * F = w * (((ι.toRingHom.comp ψ) c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) *
        Differential.logDeriv ((ι.toRingHom.comp ψ) cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α *
        Differential.logDeriv (rootArg z₀ (ι.toRingHom.comp ψ) rs α)).sum) := by
    rw [← htop, hs0, map_add, map_add, hι]
    erw [hlogs, hroots]
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply]
    ring
  exact mul_left_cancel₀ hw key


/-! ## The generic local step -/

section Gen

open Classical

/-- **A6d-L (the local step, generic).** At a real `t`, for any ring hom `φ` of the tower into
`M t` and any function `Fc` analytic at `t` whose germ is the certificate's derivative read through
`φ` (`hid`), with representatives near `t` (values nonzero at `t`) and continuous arguments near `t`:
the real form has derivative `Re Fc(t)` at `t`. (ADR 0050's `realForm_hasDerivAt_at` with its run
replaced by `hid`.) -/
theorem realForm_hasDerivAt_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (t : ℝ) (φ : Lvl n →+* M (t : ℂ)) (Fc : ℂ → ℂ) (hF : AnalyticAt ℂ Fc t)
    (hid : mk (t : ℂ) Fc hF.meromorphicAt = (φ c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M (t : ℂ)) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M (t : ℂ)) α * Differential.logDeriv (rootArg (t : ℂ) φ rs α)).sum)
    (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ)
    (hV : ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ c.v = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s)
    (hU : ∀ cu ∈ c.logs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, U cu.2 s = g s)
    (hU0 : ∀ cu ∈ c.logs, U cu.2 t ≠ 0)
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      rootArg (t : ℂ) φ rs α = mk (t : ℂ) g hg.meromorphicAt ∧
        ∀ᶠ s : ℝ in 𝓝 t, S rs α s = g s)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, S rs α t ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContinuousAt (θ rs α) t ∧
      ∀ᶠ s : ℝ in 𝓝 t, S rs α s = (‖S rs α s‖ : ℂ) * Complex.exp (θ rs α s * Complex.I)) :
    HasDerivAt (realForm c V U S θ) (Fc t).re t := by
  classical
  obtain ⟨gV, hgV, hVe, hVev⟩ := hV
  -- the chosen local logarithms, keyed by argument
  let Lf : Lvl n → ℂ → ℂ := fun a =>
    if h : ∃ L, LogRep t (φ a) (U a) L then h.choose else fun _ => 0
  have hLf : ∀ a, AnalyticAt ℂ (Lf a) t := fun a => by
    by_cases h : ∃ L, LogRep t (φ a) (U a) L
    · simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Lf, h, ↓reduceDIte]; exact analyticAt_const
  have hLrep : ∀ cu ∈ c.logs, LogRep t (φ cu.2) (U cu.2) (Lf cu.2) := fun cu hcu => by
    obtain ⟨g, hg, he, hev⟩ := hU cu hcu
    have h : ∃ L, LogRep t (φ cu.2) (U cu.2) L := logRep_exists hg he hev (hU0 cu hcu)
    simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec
  let Pf : RootSumX n → ℂ → ℂ → ℂ := fun rs α =>
    if h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P then h.choose
    else fun _ => 0
  have hPf : ∀ rs α, AnalyticAt ℂ (Pf rs α) t := fun rs α => by
    by_cases h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P
    · simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Pf, h, ↓reduceDIte]; exact analyticAt_const
  have hPrep : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α (Pf rs α) := fun rs hrs α hα => by
    obtain ⟨g, hg, he, hev⟩ := hS rs hrs α hα
    have h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P :=
      rootRep_exists α hg he hev (hS0 rs hrs α hα) (hθ rs hrs α hα)
    simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec
  -- the branches they give
  let ℓ : Lvl n → M (t : ℂ) := fun a => mk (t : ℂ) (Lf a) (hLf a).meromorphicAt
  let ρ : RootSumX n → ℂ → M (t : ℂ) := fun rs α => mk (t : ℂ) (Pf rs α) (hPf rs α).meromorphicAt
  have hℓ : LogBranches (t : ℂ) φ c ℓ := fun cu hcu =>
    ⟨⟨_, hLf cu.2, rfl⟩, (hLrep cu hcu).choose_spec.1⟩
  have hρ : RootBranches (t : ℂ) φ c ρ := fun rs hrs α hα =>
    ⟨⟨_, hPf rs α, rfl⟩, (hPrep rs hrs α hα).choose_spec.1⟩
  -- the complex antiderivative near `t`
  let Gc : ℂ → ℂ := fun z => gV z + (c.logs.map fun cu => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsC rs, α * Pf rs α z).sum
  obtain ⟨hA1, e1⟩ := mk_list_sum (t : ℂ) c.logs (fun cu z => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z)
    (fun cu => analyticAt_const.mul (hLf cu.2))
  have hA2' : ∀ rs : RootSumX n, ∃ h : AnalyticAt ℂ (fun z => ∑ α ∈ rootsC rs, α * Pf rs α z) t,
      ∑ α ∈ rootsC rs, mk (t : ℂ) (fun z => α * Pf rs α z)
        (analyticAt_const.mul (hPf rs α)).meromorphicAt = mk (t : ℂ) _ h.meromorphicAt :=
    fun rs => mk_finset_sum (t : ℂ) (rootsC rs) (fun α z => α * Pf rs α z)
      (fun α => analyticAt_const.mul (hPf rs α))
  obtain ⟨hA3, e3⟩ := mk_list_sum (t : ℂ) c.roots
    (fun rs z => ∑ α ∈ rootsC rs, α * Pf rs α z) (fun rs => (hA2' rs).1)
  have hGc : AnalyticAt ℂ Gc t := (hgV.add hA1).add hA3
  have hmk : antiGerm (t : ℂ) φ c ℓ ρ = mk (t : ℂ) Gc hGc.meromorphicAt := by
    have l1 : (c.logs.map fun cu => ((cu.1 : ℚ) : M (t : ℂ)) * ℓ cu.2) =
        c.logs.map fun cu => mk (t : ℂ) (fun z => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z)
          (analyticAt_const.mul (hLf cu.2)).meromorphicAt := by
      refine List.map_congr_left fun cu _ => ?_
      rw [← map_ratCast (algebraMap ℂ (M (t : ℂ)))]
      exact mk_mul (t : ℂ) (MeromorphicAt.const _ _) (hLf cu.2).meromorphicAt
    have l2 : (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M (t : ℂ)) α * ρ rs α) =
        c.roots.map fun rs => mk (t : ℂ) (fun z => ∑ α ∈ rootsC rs, α * Pf rs α z)
          (hA2' rs).1.meromorphicAt := by
      refine List.map_congr_left fun rs _ => ?_
      rw [← (hA2' rs).2]
      exact Finset.sum_congr rfl fun α _ =>
        mk_mul (t : ℂ) (MeromorphicAt.const α _) (hPf rs α).meromorphicAt
    simp only [antiGerm]
    rw [l1, l2, e1, e3, hVe, mk_add, mk_add]
    rfl
  -- its derivative is `Fc` near `t`
  have hder : (antiGerm (t : ℂ) φ c ℓ ρ)′ = mk (t : ℂ) Fc hF.meromorphicAt := by
    rw [antiGerm_deriv (t : ℂ) φ c ℓ ρ hℓ hρ, hid]
  rw [hmk, deriv_mk, mk_eq_mk] at hder
  have hdt : deriv Gc t = Fc t :=
    eq_of_punctured (t : ℂ) hGc.deriv.continuousAt hF.continuousAt hder
  have hGd : HasDerivAt Gc (Fc t) t := by
    rw [← hdt]; exact hGc.differentiableAt.hasDerivAt
  have hRe : HasDerivAt (fun s : ℝ => (Gc s).re) (Fc t).re t := hGd.real_of_complex
  -- the real form is `Re Gc` plus a constant near `t`
  let K : ℝ := (c.roots.map fun rs => ∑ α ∈ rootsC rs,
    (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)).sum
  have hlogEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ cu ∈ c.logs, Real.log ‖U cu.2 s‖ = (Lf cu.2 s).re :=
    (eventually_all_finite c.logs.finite_toSet).2 fun cu hcu => (hLrep cu hcu).choose_spec.2
  have hrootEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s - (α * Pf rs α s).re =
        α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re :=
    (eventually_all_finite c.roots.finite_toSet).2 fun rs hrs =>
      (eventually_all_finite (rootsC rs).finite_toSet).2 fun α hα =>
        (hPrep rs hrs α hα).choose_spec.2
  have hEq : realForm c V U S θ =ᶠ[𝓝 t] fun s => (Gc s).re + K := by
    filter_upwards [hVev, hlogEv, hrootEv] with s hv hl hrt
    simp only [realForm, Gc, K, Complex.add_re, re_list_sum, Complex.re_sum]
    rw [hv]
    have el : (c.logs.map fun cu => ((cu.1 : ℚ) : ℝ) * Real.log ‖U cu.2 s‖) =
        c.logs.map fun cu => (((cu.1 : ℚ) : ℂ) * Lf cu.2 s).re :=
      List.map_congr_left fun cu hcu => by
        rw [hl cu hcu, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
    have er : (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        (α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s)) =
        c.roots.map fun rs => ∑ α ∈ rootsC rs, ((α * Pf rs α s).re +
          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)) :=
      List.map_congr_left fun rs hrs => Finset.sum_congr rfl fun α hα => by
        have := hrt rs hrs α hα; linarith
    rw [el, er]
    simp only [Finset.sum_add_distrib, List.sum_map_add]
    ring
  exact (hRe.add_const K).congr_of_eventuallyEq hEq



/-- `fun_identity` (ADR 0066 A6c) with the identity given for `Fe`'s germ directly. -/
theorem fun_identity' {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀) {z : ℂ}
    (φ : Lvl n →+* M z) {Fe : ℂ → ℂ} (hFe : MeromorphicAt Fe z)
    (hid : mk z Fe hFe = (φ c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M z) α * Differential.logDeriv (rootArg z φ rs α)).sum)
    {Av : ℂ → ℂ} (hAv : MeromorphicAt Av z)
    (A : Slot c → ℂ → ℂ) (hA : ∀ i, MeromorphicAt (A i) z)
    (eAv : mk z Av hAv = φ c.v)
    (eA : ∀ i, mk z (A i) (hA i) = slotFun c (fun u => φ u) (rootArg z φ) i) :
    Fe =ᶠ[𝓝[≠] z] fun w => deriv Av w + ∑ i ∈ slots c, coef c i * logDeriv (A i) w := by
  rw [add_assoc, germ_slots] at hid
  have hterm : ∀ i, algebraMap ℂ (M z) (coef c i) *
      Differential.logDeriv (slotFun c (fun u => φ u) (rootArg z φ) i) =
      mk z (fun w => coef c i * logDeriv (A i) w) ((MeromorphicAt.const _ z).mul (hA i).logDeriv) := by
    intro i
    rw [← eA i, logDeriv_mk]
    rfl
  simp only [hterm] at hid
  rw [mk_sum_mero z (slots c) (fun i w => coef c i * logDeriv (A i) w)
    (fun i => (MeromorphicAt.const _ z).mul (hA i).logDeriv), ← eAv, deriv_mk, mk_add,
    mk_eq_mk] at hid
  exact hid



/-- A6d-L on `J \ Z`: the generic local step at every point of the open set `J \ Z`. -/
theorem realForm_hasDerivAt_gen_on {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (J : Set ℝ) (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M (s : ℂ)) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArg (s : ℂ) (φ s hs) rs α)).sum)
    (Z : Set ℝ)
    (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α))
    (hJZo : IsOpen (J \ Z)) :
    ∀ t ∈ J \ Z, HasDerivAt (realForm c V U S θ) (Fc t).re t := by
  intro t ht
  have hJt : J \ Z ∈ 𝓝 t := hJZo.mem_nhds ht
  refine realForm_hasDerivAt_gen c t (φ t ht.1) Fc (hF t ht.1) (hid t ht.1) V U S θ
    (hV t ht) (fun cu hcu => hU cu hcu t ht) (fun cu hcu => hU0 cu hcu t ht)
    (fun rs hrs α hα => hS rs hrs α hα t ht) (fun rs hrs α hα => hS0 rs hrs α hα t ht)
    (fun rs hrs α hα him => ?_)
  obtain ⟨hθc, hθe⟩ := hθ rs hrs α hα him
  exact ⟨hθc.continuousAt hJt, Filter.mem_of_superset hJt fun s hs => hθe s hs⟩

/-- **A6d-S∀ (A6c-S∀ for any coherent family with the certificate's identity).** For a checked
certificate, an open interval `J`, a family of ring homs `φ s` of the tower into `M s` (`s ∈ J`) that
read every element coherently, and a function `Fc` analytic at every point of `J` whose germ is the
certificate's derivative read through `φ s` at every `s ∈ J`: with `Z` closed and discrete in `J` and
representatives and continuous arguments on `J \ Z`, `Re Fc` has an antiderivative `F` on all of `J`,
`F − G_ℝ` is locally constant on `J \ Z`, and its changes lie in `jumpLattice c`. -/
theorem realForm_cross_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (hcoh : ∀ a : Lvl n, CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M (s : ℂ)) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArg (s : ℂ) (φ s hs) rs α)).sum)
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
        F y - realForm c V U S θ y = F t - realForm c V U S θ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
        (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁) ∈ jumpLattice c := by
  have hJZo := open_diff hJo hZd
  -- off `Z`: A6b-S on the open set `J \ Z`
  have hR : ∀ t ∈ J \ Z, HasDerivAt (realForm c V U S θ) (Fc t).re t :=
    realForm_hasDerivAt_gen_on c J φ Fc hF hid Z V U S θ hV hU hS hU0 hS0 hθ (open_diff hJo hZd)
  -- the jumps at the points of `Z` in `J`
  have hjump : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto (realForm c V U S θ) (𝓝[<] z) (𝓝 Lm) ∧
      Tendsto (realForm c V U S θ) (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ (lamHom c).range := by
    intro z hzJ _
    -- the coherent functions at `z`
    obtain ⟨Av, hAvm, eAv, hAvn⟩ := coh_at (hcoh c.v) hzJ
    have hslot : ∀ i : Slot c, CohF J fun s hs =>
        slotFun c (fun u => φ s hs u) (rootArg (s : ℂ) (φ s hs)) i := by
      rintro (i | x)
      · exact hcoh _
      · exact rootArg_coherent J φ hcoh x.1 x.2
    choose A hAm eA hAn using fun i => coh_at (hslot i) hzJ
    have hFe := hF z hzJ
    -- the identity at `z` as functions
    have hid' := fun_identity' c (φ z hzJ) hFe.meromorphicAt (hid z hzJ) hAvm A hAm eAv.symm
      (fun i => (eA i).symm)
    -- finite orders
    have hord : ∀ i ∈ slots c, MeromorphicAt (A i) z ∧ meromorphicOrderAt (A i) z ≠ ⊤ := by
      intro i hi
      refine ⟨hAm i, fun htop' => ?_⟩
      have h0 : mk (z : ℂ) (A i) (hAm i) = 0 :=
        (mk_eq_mk (z : ℂ) (hAm i) (MeromorphicAt.const 0 _)).2 (meromorphicOrderAt_eq_top_iff.1 htop')
      rw [← eA i] at h0
      rcases i with i | x
      · exact logArg_ne_zero c hc (φ z hzJ) _ (List.get_mem _ _) h0
      · rcases Finset.mem_disjSum.1 hi with ⟨a, -, ha⟩ | ⟨x', hx', hxx⟩
        · cases ha
        · obtain rfl := Sum.inr_injective hxx
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx'
          exact rootArg_ne_zero (z : ℂ) c hc (φ z hzJ) x'.1 (List.mem_toFinset.1 h1) x'.2 h2 h0
    -- a punctured interval around `z` inside `J \ Z`
    have hpd := punct_mem_diff hJo hZd hzJ
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hpd)
    have hIl : Set.Ioo (z - ε) z ⊆ J \ Z := fun t ht =>
      hεP (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.2.ne
    have hIr : Set.Ioo z (z + ε) ⊆ J \ Z := fun t ht =>
      hεP (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.1.ne'
    -- the real representatives agree with the coherent functions near `z`
    have hVr : ∀ᶠ t : ℝ in 𝓝[≠] z, V t = Av t := by
      filter_upwards [rep_agree Set.sdiff_subset hAvm hAvn hV, hpd] with t h1 h2 using h1 h2
    have hUr : ∀ i ∈ slots c, ∀ᶠ t : ℝ in 𝓝[≠] z, slotFun c U S i t = A i t := by
      rintro (i | x) hi
      · filter_upwards [rep_agree Set.sdiff_subset (hAm (Sum.inl i)) (hAn (Sum.inl i))
          (hU (c.logs.get i) (List.get_mem _ _)), hpd] with t h1 h2 using h1 h2
      · rcases Finset.mem_disjSum.1 hi with ⟨a, -, ha⟩ | ⟨x', hx', hxx⟩
        · cases ha
        · obtain rfl := Sum.inr_injective hxx
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx'
          filter_upwards [rep_agree Set.sdiff_subset (hAm (Sum.inr x')) (hAn (Sum.inr x'))
            (hS x'.1 (List.mem_toFinset.1 h1) x'.2 h2), hpd] with t h1 h2 using h1 h2
    -- continuous arguments on each side
    have hθs : ∀ I ⊆ J \ Z, ∀ i ∈ slots c, (coef c i).im ≠ 0 →
        ContArg I (slotFun c U S i) (slotFun c (fun _ _ => 0) θ i) := by
      rintro I hI (i | x) hi him
      · exact absurd (by simp [coef]) him
      · rcases Finset.mem_disjSum.1 hi with ⟨a, -, ha⟩ | ⟨x', hx', hxx⟩
        · cases ha
        · obtain rfl := Sum.inr_injective hxx
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx'
          have hα : x'.2.im ≠ 0 := by
            intro h0; apply him; simp [coef, Complex.mul_im, h0]
          have := hθ x'.1 (List.mem_toFinset.1 h1) x'.2 h2 hα
          exact ⟨this.1.mono hI, fun t ht => this.2 t (hI ht)⟩
    obtain ⟨Lm, Lp, hLm, hLp, k, hk⟩ := cross_real (slots c) (coef c) hFe hAvm hord hid' V hVr
      (slotFun c U S) hUr (slotFun c (fun _ _ => 0) θ) (show z - ε < z by linarith)
      (show z < z + ε by linarith) (hθs _ hIl) (hθs _ hIr)
    have hRe : realForm c V U S θ = fun t => (V t).re + ∑ i ∈ slots c, ((coef c i).re *
        Real.log ‖slotFun c U S i t‖ - (coef c i).im * slotFun c (fun _ _ => 0) θ i t) :=
      funext (realForm_slots c V U S θ)
    exact ⟨Lm, Lp, hRe ▸ hLm, hRe ▸ hLp, k, hk.symm⟩
  obtain ⟨F, hF', hFΛ⟩ := cross_global hJo hJc (show ContinuousOn (fun t : ℝ => (Fc t).re) J from
    fun t ht => (Complex.continuous_re.continuousAt.comp
      ((hF t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt) hZd hR
    (lamHom c).range hjump
  refine ⟨F, hF', fun t ht => const_near hJZo (fun y hy => by
    have := (hF' y hy.1).sub (hR y hy); rwa [sub_self] at this) ht, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  obtain ⟨k, hk⟩ := hFΛ t₁ ht₁ t₂ ht₂
  refine ⟨fun rs α => k (Sum.inr ⟨rs, α⟩), ?_⟩
  rw [← hk]
  show _ = -(2 * Real.pi) * ∑ i ∈ slots c, (k i : ℝ) * (coef c i).im
  rw [jump_slots]
  rfl



/-- **A6d-S∃ (A6c-S∃ for any coherent family with the certificate's identity).** With the
hypotheses of `realForm_cross_gen`: continuous arguments `θ'` on `J \ Z` (the given ones shifted by
`2π·(integer step functions)`) make `G_ℝ` the restriction to `J \ Z` of one antiderivative of `Re Fc`
on `J`. -/
theorem realForm_cross_exists_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (hcoh : ∀ a : Lvl n, CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M (s : ℂ)) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArg (s : ℂ) (φ s hs) rs α)).sum)
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
        ∀ t ∈ J \ Z, F t = realForm c V U S θ' t := by
  have hJZo := open_diff hJo hZd
  obtain ⟨F, hF', -, hΛ⟩ := realForm_cross_gen c hc J hJo hJc φ hcoh Fc hF hid Z hZd V U S θ
    hV hU hS hU0 hS0 hθ
  set R := realForm c V U S θ
  have hR : ∀ t ∈ J \ Z, HasDerivAt R (Fc t).re t :=
    realForm_hasDerivAt_gen_on c J φ Fc hF hid Z V U S θ hV hU hS hU0 hS0 hθ hJZo
  have hFR : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - R y = F t - R t := fun t ht =>
    const_near hJZo (fun y hy => by
      have := (hF' y hy.1).sub (hR y hy); rwa [sub_self] at this) ht
  obtain ⟨nn, C, hnn, hnF⟩ := cross_exists_shift (slots c) (coef c) hFR fun t₁ ht₁ t₂ ht₂ => by
    obtain ⟨k, hk⟩ := hΛ t₁ ht₁ t₂ ht₂
    exact ⟨Sum.elim (fun _ => 0) (fun x => k x.1 x.2), by rw [← hk, jump_slots]; rfl⟩
  set θ' : RootSumX n → ℂ → ℝ → ℝ := fun rs α t => θ rs α t + 2 * Real.pi * nn t (Sum.inr ⟨rs, α⟩)
  refine ⟨θ', fun rs hrs α hα him => ?_, fun t => F t - C, fun t ht => (hF' t ht).sub_const C,
    fun t ht => ?_⟩
  · obtain ⟨hc1, hc2⟩ := hθ rs hrs α hα him
    refine ⟨hc1.add (continuousOn_const.mul ?_), fun t ht => ?_⟩
    · intro t ht
      refine ((continuousAt_const (y := ((nn t (Sum.inr ⟨rs, α⟩) : ℤ) : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [hnn t ht] with y hy
      rw [hy]
    · have h1 : Complex.exp (2 * Real.pi * (nn t (Sum.inr ⟨rs, α⟩) : ℂ) * Complex.I) = 1 := by
        rw [show 2 * (Real.pi : ℂ) * (nn t (Sum.inr ⟨rs, α⟩) : ℂ) * Complex.I =
          (nn t (Sum.inr ⟨rs, α⟩) : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I _
      have hE : Complex.exp ((θ' rs α t : ℂ) * Complex.I) =
          Complex.exp ((θ rs α t : ℂ) * Complex.I) := by
        show Complex.exp (((θ rs α t + 2 * Real.pi * nn t (Sum.inr ⟨rs, α⟩) : ℝ) : ℂ) *
          Complex.I) = _
        push_cast
        rw [add_mul, Complex.exp_add, h1, mul_one]
      rw [hE]
      exact hc2 t ht
  · show F t - C = _
    rw [hnF t ht, realForm_slots, show R t = _ from realForm_slots c V U S θ t, add_sub_assoc]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with i | x
    · simp [coef, slotFun]
    · simp only [slotFun, Sum.elim_inr, θ']
      ring



/-- A6c-E1 for any coherent family: the excluded set is closed and discrete in `J`. -/
theorem exclSet_discrete_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true) (J : Set ℝ) (hJo : IsOpen J)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (hcoh : ∀ a : Lvl n, CohF J fun s hs => φ s hs a) :
    ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c := by
  have hlog : ∀ cu ∈ c.logs, {s : ℝ | ∀ hs : s ∈ J,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2} ∈ codiscreteWithin J := fun cu hcu =>
    branch_codiscrete J hJo (hcoh cu.2) (fun s hs => logArg_ne_zero c hc (φ s hs) cu hcu)
  have hroot : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, {s : ℝ | ∀ hs : s ∈ J,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α} ∈ codiscreteWithin J :=
    fun rs hrs α hα => branch_codiscrete J hJo (rootArg_coherent J φ hcoh rs α)
      (fun s hs => rootArg_ne_zero (s : ℂ) c hc (φ s hs) rs hrs α hα)
  intro x hx
  have hl : ∀ᶠ t in 𝓝[≠] x, ∀ cu ∈ c.logs.toFinset, t ∈ J →
      ∀ hs : t ∈ J, ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = φ t hs cu.2 := by
    refine (Filter.eventually_all_finset _).2 fun cu hcu => ?_
    have := (mem_codiscreteWithin.1 (hlog cu (List.mem_toFinset.1 hcu)) x hx)
    filter_upwards [Filter.disjoint_principal_right.1 this] with t ht htJ
    by_contra hne
    exact ht ⟨htJ, hne⟩
  have hr : ∀ᶠ t in 𝓝[≠] x, ∀ rs ∈ c.roots.toFinset, ∀ α ∈ rootsC rs, t ∈ J →
      ∀ hs : t ∈ J, ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = rootArg (t : ℂ) (φ t hs) rs α := by
    refine (Filter.eventually_all_finset _).2 fun rs hrs => ?_
    refine (Filter.eventually_all_finset _).2 fun α hα => ?_
    have := (mem_codiscreteWithin.1 (hroot rs (List.mem_toFinset.1 hrs) α hα) x hx)
    filter_upwards [Filter.disjoint_principal_right.1 this] with t ht htJ
    by_contra hne
    exact ht ⟨htJ, hne⟩
  filter_upwards [hl, hr] with t hl hr
  rintro ⟨htJ, (⟨cu, hcu, hne⟩ | ⟨rs, hrs, α, hα, hne⟩)⟩
  · exact hne (hl cu (List.mem_toFinset.2 hcu) htJ htJ)
  · exact hne (hr rs (List.mem_toFinset.2 hrs) α hα htJ htJ)


/-- A6c-E for any coherent family with the certificate's identity: representatives and continuous
arguments on `J \ Z` exist, `Z` the excluded set. -/
theorem cross_reps_exist_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true) (J : Set ℝ) (hJo : IsOpen J)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (hcoh : ∀ a : Lvl n, CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M (s : ℂ)) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArg (s : ℂ) (φ s hs) rs α)).sum) :
    ∃ (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
      (θ : RootSumX n → ℂ → ℝ → ℝ),
      RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
      (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
        (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J \ exclSet J φ c, U cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ exclSet J φ c, S rs α s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) := by
  classical
  set Z := exclSet J φ c
  have hJZ : IsOpen (J \ Z) := open_diff hJo (exclSet_discrete_gen c hc J hJo φ hcoh)
  -- off `Z` every term has a branch
  have hlb : ∀ s (hs : s ∈ J \ Z), ∀ cu ∈ c.logs,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs.1 cu.2 := fun s hs cu hcu => by
    by_contra hne; exact hs.2 ⟨hs.1, .inl ⟨cu, hcu, hne⟩⟩
  have hrb : ∀ s (hs : s ∈ J \ Z), ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs.1) rs α :=
    fun s hs rs hrs α hα => by
      by_contra hne; exact hs.2 ⟨hs.1, .inr ⟨rs, hrs, α, hα, hne⟩⟩
  have hfree : ∀ s (hs : s ∈ J \ Z), ∃ (ℓ : Lvl n → M (s : ℂ)) (ρ : RootSumX n → ℂ → M (s : ℂ)),
      LogBranches (s : ℂ) (φ s hs.1) c ℓ ∧ RootBranches (s : ℂ) (φ s hs.1) c ρ := fun s hs => by
    refine ⟨fun a => if h : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs.1 a then h.choose else 0,
      fun rs α => if h : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs.1) rs α
        then h.choose else 0, fun cu hcu => ?_, fun rs hrs α hα => ?_⟩
    · have h := hlb s hs cu hcu
      simp only [h, ↓reduceDIte]; exact h.choose_spec
    · have h := hrb s hs rs hrs α hα
      simp only [h, ↓reduceDIte]; exact h.choose_spec
  have hvA : ∀ s (hs : s ∈ J \ Z), φ s hs.1 c.v ∈ AnG (s : ℂ) := fun s hs => by
    obtain ⟨ℓ, ρ, hℓ, hρ⟩ := hfree s hs
    have hd : (antiGerm (s : ℂ) (φ s hs.1) c ℓ ρ)′ = mk (s : ℂ) Fc (hF s hs.1).meromorphicAt := by
      rw [antiGerm_deriv (s : ℂ) (φ s hs.1) c ℓ ρ hℓ hρ, hid s hs.1]
    exact v_mem_AnG c (φ s hs.1) ℓ ρ hℓ hρ (anG_of_deriv _ (hF s hs.1) hd)
  have hlogA : ∀ cu ∈ c.logs, ∀ s (hs : s ∈ J \ Z), φ s hs.1 cu.2 ∈ AnG (s : ℂ) :=
    fun cu hcu s hs => by
      obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 (hlb s hs cu hcu)
      exact ⟨g, hg, he⟩
  have hrootA : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s (hs : s ∈ J \ Z),
      rootArg (s : ℂ) (φ s hs.1) rs α ∈ AnG (s : ℂ) := fun rs hrs α hα s hs => by
    obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 (hrb s hs rs hrs α hα)
    exact ⟨g, hg, he⟩
  obtain ⟨V, hV⟩ := realRep_exists (J \ Z) hJZ _ (CohF.restrict (hcoh c.v)) hvA
  let U : Lvl n → ℝ → ℂ := fun a =>
    if h : ∃ U', RealRep (J \ Z) (fun s hs => φ s hs.1 a) U' then h.choose else fun _ => 0
  have hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2) := fun cu hcu => by
    have h : ∃ U', RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) U' :=
      realRep_exists (J \ Z) hJZ _ (CohF.restrict (hcoh cu.2)) (hlogA cu hcu)
    simp only [U, h, ↓reduceDIte]; exact h.choose_spec
  let S : RootSumX n → ℂ → ℝ → ℂ := fun rs α =>
    if h : ∃ S', RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) S' then h.choose
    else fun _ => 0
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α) := fun rs hrs α hα => by
    have h : ∃ S', RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) S' :=
      realRep_exists (J \ Z) hJZ _ (CohF.restrict (rootArg_coherent J φ hcoh rs α))
        (hrootA rs hrs α hα)
    simp only [S, h, ↓reduceDIte]; exact h.choose_spec
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0 := fun cu hcu s hs =>
    (hU cu hcu).ne_zero hs (hlb s hs cu hcu)
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0 := fun rs hrs α hα s hs =>
    (hS rs hrs α hα).ne_zero hs (hrb s hs rs hrs α hα)
  let θ : RootSumX n → ℂ → ℝ → ℝ := fun rs α =>
    if h : ∃ θ', ContArg (J \ Z) (S rs α) θ' then h.choose else fun _ => 0
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (J \ Z) (S rs α) (θ rs α) :=
    fun rs hrs α hα => by
      have h : ∃ θ', ContArg (J \ Z) (S rs α) θ' :=
        contArg_exists_open _ hJZ _ (hS rs hrs α hα).continuousOn (hS0 rs hrs α hα)
      simp only [θ, h, ↓reduceDIte]; exact h.choose_spec
  exact ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩


end Gen

/-! ## The trig instance (A5b-TD's family) -/

section Trig

open Classical
open Risch.Analytic.Alg Risch.G0 Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.M2I
open Risch.Interval

/-- The identity's right-hand side, as a function of the map. -/
noncomputable abbrev certRHS {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    {z : ℂ} (φ : Lvl n →+* M z) : M z :=
  (φ c.v)′ + (c.logs.map fun cu => ((cu.1 : ℚ) : M z) * Differential.logDeriv (φ cu.2)).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsC rs,
      algebraMap ℂ (M z) α * Differential.logDeriv (rootArg z φ rs α)).sum

/-- **A6d-F (the trig family exists).** For `routeTrig3`'s `direct` `integral` answer, on any `J ⊆ ℝ`
with `kbridge`'s hypotheses at every point: `e`'s reading `cvalL L e` is analytic on `J`, and there
are ring homs `φ s` of the run's tower into `M s` (A5b-TD's `ι ∘ ψ`) reading `x` as the germ of
`τ_q = tan(qz/2)` and satisfying the certificate's identity with `e`'s germ, at every `s ∈ J`
(chart points included). -/
theorem trig_family_exists (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (J : Set ℝ) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s ∈ J, KHypsK e s L (D s)) :
    ∃ hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s,
    ∃ φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s)) ∧
      ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs) := by
  have hR : ∀ s (hs : s ∈ J), TrigDirectReads e p.q o c s L (D s) := fun s hs =>
    trig_direct_germ pr pr2 e p hp rc o h c hc hr s L (D s) (hk s hs)
  have hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s := fun s hs => (hR s hs).2.1
  have hex : ∀ s (hs : s ∈ J), ∃ φ' : Lvl o.n →+* M (s : ℂ),
      φ' (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s) ∧
      mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c φ' := by
    intro s hs
    obtain ⟨-, hF', ⟨K, _, _, _, ι, w, hw, -, hι, ψ, hψ, hx, htop⟩, -⟩ := hR s hs
    refine ⟨ι.toRingHom.comp ψ, ?_, ?_⟩
    · show ι (ψ (Lvl.x o.n)) = _
      rw [hx, tGerm_eq]
    · exact scaled_identity c hc ι w hw hι ψ hψ _ htop
  choose φ hφx hφid using hex
  exact ⟨hF, φ, hφx, hφid⟩

/-- The trig family is coherent (the run's tower is `ℚ(x)`, `x` read as `τ_q`). -/
theorem trig_coherent {o : RepOut} (ho : o.n = 0) (q : ℚ) (J : Set ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq q) (tauq_mero q s)) :
    ∀ a : Lvl o.n, CohF J fun s hs => φ s hs a :=
  coherent_of_gens_mero J φ (fun _ => tauq q) fun i s hs => by
    have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    exact ⟨tauq_mero q s, by rw [hi, Lvl.gens_zero, hx s hs]⟩

/-- **A6d-R∀ (the trig `direct` answers, the ∀ form).** For `routeTrig3`'s `direct` `integral` answer
on a tower `ℚ(x)` (`o.n = 0`), an open interval `J` and **any** family of ring homs reading `x` as
`τ_q` with the certificate's identity for `e`'s reading (A6d-F gives one), any `Z` closed and discrete
in `J` and representatives and continuous arguments on `J \ Z`: `Re (cvalL L e)` has an antiderivative
`F` on all of `J`, chart points included; `F − G_ℝ` is locally constant on `J \ Z` and its changes lie
in `jumpLattice c`.

The run's data (`hp`, `rc`, `h`, `hr`) are not used by the proof (review L-1): the statement holds for any checked
certificate and any family with `hx` and `hid`. The tie to the run is A6d-F (`trig_family_exists`, which uses `hr`)
and the composed corollary `trig_cross_of_hyps`. -/
theorem trig_cross (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s))
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
        F y - realForm c V U S θ y = F t - realForm c V U S θ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
        (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁) ∈ jumpLattice c := by
  have _ := hr
  have _ := hp
  exact realForm_cross_gen c hc J hJo hJc φ (trig_coherent ho p.q J φ hx) (cvalL L e) hF hid Z hZd
    V U S θ hV hU hS hU0 hS0 hθ

/-- **A6d-R∃ (the trig `direct` answers, the ∃ form).** With the hypotheses of `trig_cross`: some
continuous arguments `θ'` on `J \ Z` make `G_ℝ` the restriction to `J \ Z` of one antiderivative of
`Re (cvalL L e)` on the whole interval `J`.

The run's data (`hp`, `rc`, `h`, `hr`) are not used by the proof (review L-1): the statement holds for any checked
certificate and any family with `hx` and `hid`. The tie to the run is A6d-F (`trig_family_exists`, which uses `hr`)
and the composed corollary `trig_cross_of_hyps`. -/
theorem trig_cross_exists (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s))
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
        ∀ t ∈ J \ Z, F t = realForm c V U S θ' t := by
  have _ := hr
  have _ := hp
  exact realForm_cross_exists_gen c hc J hJo hJc φ (trig_coherent ho p.q J φ hx) (cvalL L e) hF hid
    Z hZd V U S θ hV hU hS hU0 hS0 hθ

/-- **A6d-U (the trig unconditional corollary).** With A6d-F's data: for any family as in
`trig_cross`, the excluded set is closed and discrete in `J`, and representatives and continuous
arguments on `J \ Z` exist so that `G_ℝ` is the restriction to `J \ Z` of one antiderivative of
`Re (cvalL L e)` on all of `J`, chart points included.

The run's data (`hp`, `rc`, `h`, `hr`) are not used by the proof (review L-1): the statement holds for any checked
certificate and any family with `hx` and `hid`. The tie to the run is A6d-F (`trig_family_exists`, which uses `hr`)
and the composed corollary `trig_cross_of_hyps`. -/
theorem trig_cross_unconditional (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s))
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs)) :
    (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c) ∧
    ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ),
      RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
      (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
        (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
        ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
        ∀ t ∈ J \ exclSet J φ c, F t = realForm c V U S θ t := by
  have hcoh := trig_coherent ho p.q J φ hx
  have hZd := exclSet_discrete_gen c hc J hJo φ hcoh
  obtain ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩ :=
    cross_reps_exist_gen c hc J hJo φ hcoh (cvalL L e) hF hid
  obtain ⟨θ', hθ', F, hF', hFR⟩ := trig_cross_exists pr pr2 e p hp rc o h c hc hr ho J hJo hJc L hF
    φ hx hid _ hZd V U S θ hV hU hS hU0 hS0 fun rs hrs α hα _ => hθ rs hrs α hα
  exact ⟨hZd, V, U, S, θ', hV, hU, hS, hθ', F, hF', hFR⟩


/-! ## The real pullback identity -/

theorem exp_sq_add_one (θ : ℂ) :
    Complex.exp (θ * Complex.I) ^ 2 + 1 = 2 * Complex.cos θ * Complex.exp (θ * Complex.I) := by
  have hE := Complex.exp_ne_zero (θ * Complex.I)
  rw [Complex.cos, show -θ * Complex.I = -(θ * Complex.I) by ring, Complex.exp_neg]
  field_simp

theorem tan_exp (θ : ℂ) (hc : Complex.cos θ ≠ 0) :
    Complex.tan θ = -Complex.I * (Complex.exp (θ * Complex.I) ^ 2 - 1) /
      (Complex.exp (θ * Complex.I) ^ 2 + 1) := by
  have hE := Complex.exp_ne_zero (θ * Complex.I)
  have hden : Complex.exp (θ * Complex.I) ^ 2 + 1 ≠ 0 := by
    rw [exp_sq_add_one]; exact mul_ne_zero (mul_ne_zero two_ne_zero hc) hE
  rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos,
    show -θ * Complex.I = -(θ * Complex.I) by ring, Complex.exp_neg]
  field_simp
  ring_nf

theorem tauq_eq_tan (q : ℚ) (z : ℂ) (hc : Complex.cos (q * z / 2) ≠ 0) :
    tauq q z = Complex.tan (q * z / 2) := by
  rw [tan_exp _ hc, ← Complex.exp_nat_mul]
  simp only [tauq]
  congr 2 <;> ring_nf

theorem tauq_real (q : ℚ) {x : ℝ} (hcos : Real.cos (q * x / 2) ≠ 0) :
    AnalyticAt ℂ (tauq q) x ∧ tauq q x = (Real.tan (q * x / 2) : ℂ) ∧
      HasDerivAt (tauq q) ((q / 2 * (1 + Real.tan (q * x / 2) ^ 2) : ℝ) : ℂ) x := by
  have hc : Complex.cos (q * (x : ℂ) / 2) ≠ 0 := by
    rw [show (q : ℂ) * (x : ℂ) / 2 = ((q * x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
    exact_mod_cast hcos
  have hev : ∀ᶠ z in 𝓝 (x : ℂ), Complex.cos (q * z / 2) ≠ 0 :=
    ((Complex.continuous_cos.comp (continuous_const.mul continuous_id |>.div_const 2)).continuousAt
      (x := (x : ℂ))).eventually_ne hc
  have heq : (fun z => Complex.tan (q * z / 2)) =ᶠ[𝓝 (x : ℂ)] tauq q := by
    filter_upwards [hev] with z hz using (tauq_eq_tan q z hz).symm
  have hd : HasDerivAt (fun z => Complex.tan (q * z / 2)) (1 / Complex.cos (q * x / 2) ^ 2 * (q / 2)) x := by
    have h1 : HasDerivAt (fun z : ℂ => q * z / 2) (q / 2) x := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul (q : ℂ)).div_const 2
    exact (Complex.hasDerivAt_tan hc).comp (x : ℂ) h1
  have hA : AnalyticAt ℂ (tauq q) x := by
    have he : AnalyticAt ℂ (fun z => Complex.exp (Complex.I * q * z)) x :=
      (analyticAt_const.mul analyticAt_id).cexp
    have hne : Complex.exp (Complex.I * q * x) + 1 ≠ 0 := by
      have h2 := exp_sq_add_one ((q : ℂ) * x / 2)
      rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((q : ℂ) * x / 2 * Complex.I) =
        Complex.I * q * x by push_cast; ring] at h2
      rw [h2]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (Complex.exp_ne_zero _)
    exact (analyticAt_const.mul (he.sub analyticAt_const)).div (he.add analyticAt_const) hne
  refine ⟨hA, ?_, ?_⟩
  · rw [tauq_eq_tan q x hc, Complex.ofReal_tan]; push_cast; ring_nf
  · refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    have hc' : Complex.cos ((q * x / 2 : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_cos]; exact_mod_cast hcos
    rw [show (q : ℂ) * (x : ℂ) / 2 = ((q * x / 2 : ℝ) : ℂ) by push_cast; ring]
    push_cast
    rw [Complex.tan_eq_sin_div_cos]
    field_simp
    rw [Complex.cos_sq_add_sin_sq, mul_one]


/-- **Composition along an analytic map.** For ring homs `φ` into `M w` and `χ` into `M z`, and `g`
analytic at `z` with `g z = w`: the elements read by `φ` as the germ of some `A` and by `χ` as the germ
of `A ∘ g` form a subfield; so if the generators are such, every element is. (`hg` and `hgz` are not needed:
the carrier already carries `MeromorphicAt (A ∘ g) z`; review N-1 and its `K1_true`. They are kept as the
use site's data.) -/
theorem comp_all {n : ℕ} {z w : ℂ} (φ : Lvl n →+* M w) (χ : Lvl n →+* M z) (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g z) (hgz : g z = w)
    (hgen : ∀ i, ∃ A : ℂ → ℂ, ∃ hA : MeromorphicAt A w, φ (Lvl.gens n i) = mk w A hA ∧
      ∃ h' : MeromorphicAt (A ∘ g) z, χ (Lvl.gens n i) = mk z (A ∘ g) h') (a : Lvl n) :
    ∃ A : ℂ → ℂ, ∃ hA : MeromorphicAt A w, φ a = mk w A hA ∧
      ∃ h' : MeromorphicAt (A ∘ g) z, χ a = mk z (A ∘ g) h' := by
  have hc : ∀ {A : ℂ → ℂ}, MeromorphicAt A w → MeromorphicAt (A ∘ g) z := fun {A} hA =>
    (hgz ▸ hA : MeromorphicAt A (g z)).comp_analyticAt hg
  let P : Subfield (Lvl n) :=
    { carrier := {a | ∃ A : ℂ → ℂ, ∃ hA : MeromorphicAt A w, φ a = mk w A hA ∧
        ∃ h' : MeromorphicAt (A ∘ g) z, χ a = mk z (A ∘ g) h'}
      zero_mem' := ⟨fun _ => 0, MeromorphicAt.const 0 w, by rw [map_zero]; rfl,
        MeromorphicAt.const 0 z, by rw [map_zero]; rfl⟩
      one_mem' := ⟨fun _ => 1, MeromorphicAt.const 1 w, by rw [map_one]; rfl,
        MeromorphicAt.const 1 z, by rw [map_one]; rfl⟩
      add_mem' := by
        rintro a b ⟨A, hA, eA, _hA', eA'⟩ ⟨B, hB, eB, _hB', eB'⟩
        exact ⟨A + B, hA.add hB, by rw [map_add, eA, eB, mk_add], hc (hA.add hB),
          by rw [map_add, eA', eB', mk_add]; rfl⟩
      mul_mem' := by
        rintro a b ⟨A, hA, eA, _hA', eA'⟩ ⟨B, hB, eB, _hB', eB'⟩
        exact ⟨A * B, hA.mul hB, by rw [map_mul, eA, eB, mk_mul], hc (hA.mul hB),
          by rw [map_mul, eA', eB', mk_mul]; rfl⟩
      neg_mem' := by
        rintro a ⟨A, hA, eA, _hA', eA'⟩
        exact ⟨-A, hA.neg, by rw [map_neg, eA, mk_neg], hc hA.neg, by rw [map_neg, eA', mk_neg]; rfl⟩
      inv_mem' := by
        rintro a ⟨A, hA, eA, h', eA'⟩
        exact ⟨A⁻¹, hA.inv, by rw [map_inv₀, eA, mk_inv'], hc hA.inv,
          by rw [map_inv₀, eA', mk_inv' h']; rfl⟩ }
  exact Lvl.mem_of_gens P (fun i => hgen i) a

/-- **A6d-P (the real pullback identity).** For `routeTrig3`'s `direct` `integral` answer on `ℚ(x)`,
at a real `x` with `kbridge`'s hypotheses, `cos(qx/2) ≠ 0`, and ADR 0026's conditions for `e_t` at
`t = tan(qx/2)`: `e`'s reading at `x` is `e_t(t)·(q/2)·(1 + t²)`, a real number. -/
theorem trig_pullback (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) {x : ℝ} (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2))) :
    cvalL L e x = ((realValAt (Real.tan (p.q * x / 2)) p.et *
      (p.q / 2 * (1 + Real.tan (p.q * x / 2) ^ 2)) : ℝ) : ℂ) := by
  obtain ⟨hτA, hτv, hτd⟩ := tauq_real p.q hcos
  set t : ℝ := Real.tan (p.q * x / 2) with ht
  -- the `x` side: A5b-TD's map
  obtain ⟨-, hF, ⟨K, _, _, _, ι, w, hw, hwd, hι, ψ, hψ, hxψ, htop⟩, -⟩ :=
    trig_direct_germ pr pr2 e p hp rc o h c hc hr x L D hk
  -- the `t` side: the run's map at the real point `t`
  have hloc := realLocal_of_conditions t hcond
  obtain ⟨hL, hnz, hexp, hlogA⟩ := real_principal_hyps t p.et hloc
  obtain ⟨hdefK, -, -⟩ := kbridge (t : ℂ) Lprin (cSDom t) (toK p.et) hL hnz hexp hlogA
  have hdef := (toK_defined (σZ t) _ _ p.et).1 hdefK
  obtain ⟨φt, hφt, htopt⟩ := rep_exists p.et rc o h t _ hdef
  obtain ⟨hFt, evt, hvt⟩ := integrand_real p.et hcond
  -- every element: germ of `A` at `t`, of `A ∘ τ` at `x`
  have hall := comp_all φt (ι.toRingHom.comp ψ) (tauq p.q) hτA hτv (fun i => by
    have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    refine ⟨id, MeromorphicAt.id _, by rw [hi, Lvl.gens_zero]; exact hφt.2.1, ?_⟩
    refine ⟨(MeromorphicAt.id _).comp_analyticAt hτA, ?_⟩
    show ι (ψ (Lvl.gens o.n i)) = _
    rw [hi, Lvl.gens_zero, hxψ, tGerm_eq]
    rfl)
  obtain ⟨A, hA, eA, h', eA'⟩ := hall o.top
  -- `A = cval e_t` near `t`, so `A ∘ τ = cval e_t ∘ τ` near `x`
  have hAt : A =ᶠ[𝓝[≠] (t : ℂ)] cval (toK p.et) :=
    (mk_eq_mk (t : ℂ) hA hFt.meromorphicAt).1 (eA.symm.trans (htopt.trans evt))
  -- `q ≠ 0`: otherwise `τ ≡ 0` and the scale `w = (τ′)⁻¹` would vanish
  have hq : (p.q : ℝ) ≠ 0 := by
    intro hq0
    have hq0' : (p.q : ℂ) = 0 := by exact_mod_cast hq0
    have hτ0 : tauq p.q = fun _ => 0 := funext fun z => by simp [tauq, hq0']
    have h0 : mk (x : ℂ) (tauq p.q) (tauq_mero p.q x) = 0 :=
      ((mk_eq_mk (x : ℂ) (tauq_mero p.q x) (MeromorphicAt.const 0 _)).2
        (Filter.Eventually.of_forall fun z => by rw [hτ0])).trans rfl
    exact hw (by rw [hwd, tGerm_eq, h0, map_zero, inv_zero])
  have hd0 : ((p.q / 2 * (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (div_ne_zero hq two_ne_zero) (by positivity)
  have hτt : Tendsto (tauq p.q) (𝓝[≠] (x : ℂ)) (𝓝[≠] (t : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hτv]; exact hτA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hτd.eventually_ne (c := (t : ℂ)) hd0] with z hz using hz
  have hcomp : (A ∘ tauq p.q) =ᶠ[𝓝[≠] (x : ℂ)] (cval (toK p.et) ∘ tauq p.q) := hτt.eventually hAt
  have hFt' : AnalyticAt ℂ (cval (toK p.et) ∘ tauq p.q) x :=
    (show AnalyticAt ℂ (cval (toK p.et)) (tauq p.q x) by rw [hτv]; exact hFt).comp hτA
  have hdτ : AnalyticAt ℂ (deriv (tauq p.q)) x := hτA.deriv
  -- `w·(e's germ) = (cval e_t ∘ τ)`'s germ and `w = (τ′)⁻¹`
  have hY : ι (ψ o.top) = mk (x : ℂ) (cval (toK p.et) ∘ tauq p.q) hFt'.meromorphicAt := by
    exact (show ι (ψ o.top) = _ from eA').trans ((mk_eq_mk (x : ℂ) _ _).2 hcomp)
  have hmd : mk (x : ℂ) (deriv (tauq p.q)) hdτ.meromorphicAt * w = 1 := by
    rw [hwd, tGerm_eq, deriv_mk]
    exact mul_inv_cancel₀ (by rintro h0; apply hw; rw [hwd, tGerm_eq, deriv_mk]; erw [h0, inv_zero])
  have hgerm : mk (x : ℂ) (cvalL L e) hF.meromorphicAt =
      mk (x : ℂ) (fun z => deriv (tauq p.q) z * (cval (toK p.et) ∘ tauq p.q) z)
        (hdτ.mul hFt').meromorphicAt := by
    have h1 := htop.symm.trans hY
    calc mk (x : ℂ) (cvalL L e) hF.meromorphicAt
        = (mk (x : ℂ) (deriv (tauq p.q)) hdτ.meromorphicAt * w) *
            mk (x : ℂ) (cvalL L e) hF.meromorphicAt := by rw [hmd, one_mul]
      _ = mk (x : ℂ) (deriv (tauq p.q)) hdτ.meromorphicAt *
            mk (x : ℂ) (cval (toK p.et) ∘ tauq p.q) hFt'.meromorphicAt := by rw [mul_assoc, h1]
      _ = _ := mk_mul _ _ _
  have hval := eq_of_punctured (z₀ := (x : ℂ)) hF.continuousAt (hdτ.mul hFt').continuousAt
    ((mk_eq_mk (x : ℂ) _ _).1 hgerm)
  rw [hval]
  show deriv (tauq p.q) x * cval (toK p.et) (tauq p.q x) = _
  rw [hτd.deriv, hτv, hvt]
  push_cast
  ring


/-- **A6d-C (the composed corollary; review M-2).** For `routeTrig3`'s `direct` `integral` answer on
`ℚ(x)` (`o.n = 0`) and an open interval `J` with A5b's `KHypsK e s L (D s)` at **every** `s ∈ J` (chart
points included), and nothing else: `e`'s reading is analytic on `J`; a family of maps reading `x` as
`τ_q`, with the certificate's identity at every point, exists; its excluded set is closed and discrete in
`J`; and representatives, continuous arguments and one antiderivative `F` of `Re (cvalL L e)` on all of `J`
exist, with `F = G_ℝ` on `J \ exclSet`. Composed from A6d-F (which uses `hr`) and A6d-U. -/
theorem trig_cross_of_hyps (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (D : ∀ s : ℝ, ExpDomain (s : ℂ)) (hk : ∀ s ∈ J, KHypsK e s L (D s)) :
    ∃ hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s,
    ∃ φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s)) ∧
      (∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs)) ∧
      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c) ∧
      ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
        (θ : RootSumX o.n → ℂ → ℝ → ℝ),
        RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
        (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
          (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
          ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
          ∀ t ∈ J \ exclSet J φ c, F t = realForm c V U S θ t := by
  obtain ⟨hF, φ, hx, hid⟩ := trig_family_exists pr pr2 e p hp rc o h c hc hr J L D hk
  exact ⟨hF, φ, hx, hid, trig_cross_unconditional pr pr2 e p hp rc o h c hc hr ho J hJo hJc L hF φ hx
    hid⟩

/-- **A6d-P′ (realness; review L-4).** Under A6d-P's hypotheses, `e`'s reading at `x` is real. -/
theorem trig_real (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) {x : ℝ} (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2))) :
    (cvalL L e x).im = 0 := by
  rw [trig_pullback pr pr2 e p hp rc o h c hc hr ho L D hk hcos hcond, Complex.ofReal_im]

end Trig

end Risch.Analytic.A6d


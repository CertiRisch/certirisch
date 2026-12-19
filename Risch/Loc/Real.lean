import Risch.Loc.Excl
import Risch.Analytic.Coverage3c

/-!
# Localization route, layer R: the real reading on an interval (ADR 0073)

* R2: coherence of the specialized values along an interval, from coherent generators (`LC`,
  `lc_frac`, `lc_specT`, `cohF_specT`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology

noncomputable section

namespace Risch.Loc
open Risch Risch.FF Risch.Analytic Risch.S2 Polynomial
open Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.AC3
open scoped Differential

/-! ## R2: local coherence of partial homs along an interval -/

/-- A germ nonzero at `r` is nonzero at the real points near `r` (for the same function). -/
theorem germ_ne_near {r : ℝ} {Q : ℂ → ℂ} (hQ : MeromorphicAt Q (r : ℂ))
    (h0 : mk (r : ℂ) Q hQ ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 r, ∀ h : MeromorphicAt Q (s : ℂ), mk (s : ℂ) Q h ≠ 0 := by
  rcases hQ.eventually_eq_zero_or_eventually_ne_zero with hz | hne
  · exfalso; apply h0
    have : mk (r : ℂ) Q hQ = mk (r : ℂ) (fun _ => 0) (MeromorphicAt.const 0 _) :=
      (mk_eq_mk (r : ℂ) _ _).2 hz
    rw [this]; rfl
  refine real_near (P := fun z => ∀ h : MeromorphicAt Q z, mk z Q h ≠ 0) ?_ fun _ => h0
  filter_upwards [hne, hQ.eventually_analyticAt] with z hz ha h
  exact mk_ne_zero z ha hz

/-- Germs of a finite sum of meromorphic functions. -/
theorem mk_sum_of {z : ℂ} {ι : Type*} (t : Finset ι) (F : ι → ℂ → ℂ) (x : ι → M z)
    (hx : ∀ i ∈ t, ∃ h : MeromorphicAt (F i) z, x i = mk z (F i) h) :
    ∃ h : MeromorphicAt (fun w => ∑ i ∈ t, F i w) z, ∑ i ∈ t, x i = mk z _ h := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨by simp only [Finset.sum_empty]; exact MeromorphicAt.const 0 z, by simp only [Finset.sum_empty]; rfl⟩
  | insert a t ha ih =>
    obtain ⟨h1, e1⟩ := hx a (Finset.mem_insert_self a t)
    obtain ⟨h2, e2⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have e : (fun w => ∑ i ∈ insert a t, F i w) = F a + fun w => ∑ i ∈ t, F i w := by
      funext w; simp [Finset.sum_insert ha]
    rw [e]
    exact ⟨h1.add h2, by rw [Finset.sum_insert ha, e1, e2, mk_add]⟩

variable {J : Set ℝ} {K : Type} [Field K] [DecidableEq K]

/-- **Local coherence** of a family of partial homs along `J`: an element regular at `r` is regular
near `r`, with germs of one function there. -/
def LC (J : Set ℝ) (Reg : ∀ s : ℝ, s ∈ J → K → Prop) (sp : ∀ s : ℝ, s ∈ J → K → M (s : ℂ)) : Prop :=
  ∀ x r (hr : r ∈ J), Reg r hr x → ∃ A : ℂ → ℂ, ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ J,
    Reg s hs x ∧ ∃ h : MeromorphicAt A (s : ℂ), sp s hs x = mk (s : ℂ) A h

/-- A polynomial with locally coherent regular coefficients, read at a coherent generator, is one
function's germs near `r`. -/
theorem lc_evalF {Reg : ∀ s : ℝ, s ∈ J → K → Prop} {sp : ∀ s : ℝ, s ∈ J → K → M (s : ℂ)}
    (hP : ∀ s hs, IsPHom (Reg s hs) (sp s hs)) (hL : LC J Reg sp)
    {g : ∀ s : ℝ, s ∈ J → M (s : ℂ)} (hg : CohF J g) {r : ℝ} (hr : r ∈ J) {p : K[X]}
    (hp : ∀ i, Reg r hr (p.coeff i)) :
    ∃ P : ℂ → ℂ, ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ J,
      (∀ i, Reg s hs (p.coeff i)) ∧ ∃ h : MeromorphicAt P (s : ℂ), evalF (sp s hs) p (g s hs) = mk (s : ℂ) P h := by
  classical
  set N := p.natDegree + 1
  have hc : ∀ i, ∃ A : ℂ → ℂ, ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ J,
      Reg s hs (p.coeff i) ∧ ∃ h : MeromorphicAt A (s : ℂ), sp s hs (p.coeff i) = mk (s : ℂ) A h :=
    fun i => hL _ r hr (hp i)
  choose A hA using hc
  obtain ⟨G, hG⟩ := hg r hr
  refine ⟨fun z => ∑ i ∈ Finset.range N, A i z * G z ^ i, ?_⟩
  have hall : ∀ᶠ s : ℝ in 𝓝 r, ∀ i ∈ Finset.range N, ∀ hs : s ∈ J,
      Reg s hs (p.coeff i) ∧ ∃ h : MeromorphicAt (A i) (s : ℂ), sp s hs (p.coeff i) = mk (s : ℂ) (A i) h :=
    (Filter.eventually_all_finset _).2 fun i _ => hA i
  filter_upwards [hall, hG] with s hs1 hs2 hs
  have hreg : ∀ i, Reg s hs (p.coeff i) := fun i => by
    by_cases hi : i < N
    · exact (hs1 i (Finset.mem_range.2 hi) hs).1
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact (hP s hs).zero.1
  refine ⟨hreg, ?_⟩
  obtain ⟨hGm, eG⟩ := hs2 hs
  have hm : ∀ i ∈ Finset.range N, ∃ h : MeromorphicAt (fun z => A i z * G z ^ i) (s : ℂ),
      sp s hs (p.coeff i) * g s hs ^ i = mk (s : ℂ) (fun z => A i z * G z ^ i) h := fun i hi => by
    obtain ⟨hAm, eA⟩ := (hs1 i hi hs).2
    exact ⟨hAm.mul (hGm.pow i), by rw [eA, eG, mk_pow, mk_mul]; rfl⟩
  obtain ⟨hsm, esum⟩ := mk_sum_of (Finset.range N) (fun i z => A i z * G z ^ i) _ hm
  refine ⟨hsm, ?_⟩
  rw [(hP s hs).evalF_range _ (show p.natDegree < N by omega)]
  exact esum

/-- **R2 step.** One `Frac` level preserves local coherence, with a coherent generator. -/
theorem lc_frac {Reg : ∀ s : ℝ, s ∈ J → K → Prop} {sp : ∀ s : ℝ, s ∈ J → K → M (s : ℂ)}
    (hP : ∀ s hs, IsPHom (Reg s hs) (sp s hs)) (hL : LC J Reg sp)
    {g : ∀ s : ℝ, s ∈ J → M (s : ℂ)} (hg : CohF J g) :
    LC J (fun s hs => fracReg (Reg s hs) (sp s hs) (g s hs))
      (fun s hs => fracSp (Reg s hs) (sp s hs) (g s hs)) := by
  intro z r hr hz
  obtain ⟨p, q, hp, hq, h0, he, -⟩ := fracReg.rep (hP r hr) hz
  obtain ⟨Pf, hPf⟩ := lc_evalF hP hL hg hr hp
  obtain ⟨Qf, hQf⟩ := lc_evalF hP hL hg hr hq
  obtain ⟨-, hQm, eQ⟩ := (hQf.self_of_nhds) hr
  have hQ0 : mk (r : ℂ) Qf hQm ≠ 0 := by rw [← eQ]; exact h0
  refine ⟨Pf / Qf, ?_⟩
  filter_upwards [hPf, hQf, germ_ne_near hQm hQ0] with s h1 h2 h3 hs
  obtain ⟨hps, hPm, eP⟩ := h1 hs
  obtain ⟨hqs, hQm', eQ'⟩ := h2 hs
  have hne : evalF (sp s hs) q (g s hs) ≠ 0 := by rw [eQ']; exact h3 hQm'
  obtain ⟨hreg, hval⟩ := fracSp_eq (hP s hs) (g s hs) hps hqs hne he
  refine ⟨hreg, hPm.div hQm', ?_⟩
  rw [hval, eP, eQ', div_eq_mul_inv, mk_inv', mk_mul]
  rfl

variable {k n : ℕ}

/-- Constants read at `a₀` are locally coherent (constant functions). -/
theorem lc_base (a₀ : Fin (k + 1) → ℂ) :
    LC J (fun _ _ => RegAt a₀) (fun s _ (c : FQ k) => algebraMap ℂ (M (s : ℂ)) (evalAt a₀ c)) :=
  fun c _ _ hc => ⟨fun _ => evalAt a₀ c, Eventually.of_forall fun _ _ => ⟨hc, MeromorphicAt.const _ _, rfl⟩⟩

/-- **R2.** The specialized tower along `J` is locally coherent when its generators are coherent. -/
theorem lc_specT (a₀ : Fin (k + 1) → ℂ) (T : TowerK (FQ k) n) (g : ∀ s : ℝ, s ∈ J → Fin (n + 1) → M (s : ℂ))
    (hg : ∀ i, CohF J fun s hs => g s hs i) :
    LC J (fun s hs => (specT a₀ (s : ℂ) T (g s hs)).1) (fun s hs => (specT a₀ (s : ℂ) T (g s hs)).2) := by
  induction T with
  | base => exact lc_frac (fun s _ => base_isPHom a₀ (s : ℂ)) (lc_base a₀) (hg 0)
  | snoc T _ ih =>
    exact lc_frac (fun s hs => specT_isPHom (a₀ := a₀) (z₀ := (s : ℂ)) T (Fin.init (g s hs)))
      (ih (fun s hs => Fin.init (g s hs)) fun i => hg i.castSucc) (hg (Fin.last _))

/-- **R2, coherence.** An element regular at every point of `J` has coherent specialized germs. -/
theorem cohF_specT (a₀ : Fin (k + 1) → ℂ) (T : TowerK (FQ k) n) (g : ∀ s : ℝ, s ∈ J → Fin (n + 1) → M (s : ℂ))
    (hg : ∀ i, CohF J fun s hs => g s hs i) {x : LvlK (FQ k) n}
    (hx : ∀ (s : ℝ) (hs : s ∈ J), (specT a₀ (s : ℂ) T (g s hs)).1 x) :
    CohF J fun s hs => (specT a₀ (s : ℂ) T (g s hs)).2 x := fun r hr => by
  obtain ⟨A, hA⟩ := lc_specT a₀ T g hg x r hr (hx r hr)
  exact ⟨A, hA.mono fun s h hs => (h hs).2⟩

/-! ## R3 helpers: the certificate's terms at `a₀` -/

section Terms
variable {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ}

/-- A checked root sum's term `S(α)` is nonzero at every root of `R` read at `a₀` (`S·A − B = R·Q`,
`B` nonzero at `a₀`): `rootArgK_ne_zero` through the partial specialization. -/
theorem rootArgAt_ne_zero (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀)
    {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true)
    {rs : RootSumC (FQ k) (LvlK (FQ k) n)} (hrs : rs ∈ c.roots)
    (hR : ∀ i, RegAt a₀ ((CompPoly.CPolynomial.toPoly rs.R).coeff i))
    (hlc : evalAt a₀ (CompPoly.CPolynomial.toPoly rs.R).leadingCoeff ≠ 0)
    (hB : (specT a₀ z₀ T g).1 rs.B) (hB0 : (specT a₀ z₀ T g).2 rs.B ≠ 0)
    (hS : ∀ i, (specT a₀ z₀ T g).1 ((CompPoly.CPolynomial.toPoly rs.S).coeff i))
    (hA : ∀ i, (specT a₀ z₀ T g).1 ((CompPoly.CPolynomial.toPoly rs.A).coeff i))
    (hQ : ∀ i, (specT a₀ z₀ T g).1 ((CompPoly.CPolynomial.toPoly rs.Q).coeff i))
    {α : ℂ} (hα : α ∈ rootsAt a₀ rs) : rootArgAt (a₀ := a₀) T g rs α ≠ 0 := by
  classical
  let _ : Differential (LvlK (FQ k) n) := ⟨T.D⟩
  have h := specT_isPHom (a₀ := a₀) (z₀ := z₀) T g
  simp only [checkTowerIntegralK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have hok := hc.1.2 rs hrs
  simp only [rootOkC, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hinv⟩, -⟩ := hok
  set RC := specPoly a₀ (CompPoly.CPolynomial.toPoly rs.R)
  have hRC0 : RC ≠ 0 := fun h0 => by
    have : RC.coeff (CompPoly.CPolynomial.toPoly rs.R).natDegree = _ :=
      specPoly_coeff a₀ (CompPoly.CPolynomial.toPoly rs.R) (CompPoly.CPolynomial.toPoly rs.R).natDegree
    rw [h0, coeff_zero] at this; exact hlc this.symm
  have hιR : ∀ i, (specT a₀ z₀ T g).1
        ((CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.mapRingHom (LvlK.cst n) rs.R)).coeff i) ∧
      (specT a₀ z₀ T g).2
        ((CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.mapRingHom (LvlK.cst n) rs.R)).coeff i) =
        algebraMap ℂ (M z₀) (RC.coeff i) := fun i => by
    rw [CompPoly.CPolynomial.toPoly_mapRingHom, coeff_map, specPoly_coeff]
    exact specT_cst T g (hR i)
  set a := algebraMap ℂ (M z₀) α
  have hr : evalF (specT a₀ z₀ T g).2
      (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.mapRingHom (LvlK.cst n) rs.R)) a = 0 := by
    have hαr : α ∈ RC.roots := by
      have := hα; simp only [rootsAt] at this; exact Multiset.mem_toFinset.1 this
    rw [h.evalF_read (fun i => (hιR i).2) α, ((mem_roots hRC0).mp hαr).eq_zero, map_zero]
  have h1 := congrArg (fun p => evalF (specT a₀ z₀ T g).2 (CompPoly.CPolynomial.toPoly p) a) hinv
  simp only [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.C_toPoly] at h1
  rw [h.evalF_sub a (h.regP_mul hS hA) (h.regP_C hB), h.evalF_mul a hS hA, h.evalF_C a hB,
    h.evalF_mul a (fun i => (hιR i).1) hQ, hr, zero_mul] at h1
  have hSA := sub_eq_zero.mp h1
  intro h0
  apply hB0
  rw [← hSA]
  have : evalF (specT a₀ z₀ T g).2 (CompPoly.CPolynomial.toPoly rs.S) a = rootArgAt (a₀ := a₀) T g rs α := rfl
  rw [this, h0, zero_mul]

end Terms

/-! ## R1: AC-3c's real form over germ data (no ring homs)

AC-3c's argument (`Risch/Analytic/Coverage3c.lean`) with the ring homs `φ s` replaced by data: `sp` (the
values of the tower's elements), `rA` (the root-sum terms), `κ` (the coefficients' values) and `roots`
(the roots of each `R`). -/

section Gen
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {T : TowerK K₀ n} {f : LvlK K₀ n}

/-- The real form over data: `Re V + Σ Re κ(cᵢ)·log‖Uᵢ‖ + Σ_rs Σ_{α ∈ roots rs} (Re α·log‖S_α‖ − Im α·θ_α)`
(`realFormK` with `κ'` and `rootsCK κ'` replaced by `κ` and `roots`). -/
def realFormG (κ : K₀ → ℂ) (roots : RootSumC K₀ (LvlK K₀ n) → Finset ℂ) (c : TowerIntegralCertK T f)
    (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ)
    (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ) (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (V t).re + (c.logs.map fun cu => (κ cu.1).re * Real.log ‖U cu.2 t‖).sum +
    (c.roots.map fun rs => ∑ α ∈ roots rs,
      (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum

/-- The antiderivative germ over data, with chosen local logarithms. -/
def antiGermG {z₀ : ℂ} (κ : K₀ → ℂ) (roots : RootSumC K₀ (LvlK K₀ n) → Finset ℂ)
    (c : TowerIntegralCertK T f) (sp : LvlK K₀ n → M z₀) (ℓ : LvlK K₀ n → M z₀)
    (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) : M z₀ :=
  sp c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ cu.1) * ℓ cu.2).sum +
    (c.roots.map fun rs => ∑ α ∈ roots rs, algebraMap ℂ (M z₀) α * ρ rs α).sum

/-- **R1a (the local step over data).** At a real `t`: if for every choice of local logarithms of the
log arguments and root-sum terms the antiderivative germ differentiates to `Fc`'s germ, then with
representatives near `t` (nonzero at `t`) and continuous arguments, the real form has derivative
`Re Fc(t)` at `t`. (AC-3c's `realForm_hasDerivAt_genK` over data.) -/
theorem realFormG_hasDerivAt (κ : K₀ → ℂ) (roots : RootSumC K₀ (LvlK K₀ n) → Finset ℂ)
    (c : TowerIntegralCertK T f) (hκ : ∀ cu ∈ c.logs, (κ cu.1).im = 0)
    (t : ℝ) (sp : LvlK K₀ n → M (t : ℂ)) (rA : RootSumC K₀ (LvlK K₀ n) → ℂ → M (t : ℂ))
    (Fc : ℂ → ℂ) (hF : AnalyticAt ℂ Fc t)
    (hgerm : ∀ (ℓ : LvlK K₀ n → M (t : ℂ)) (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M (t : ℂ)),
      (∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG (t : ℂ) ∧ expAn (t : ℂ) (ℓ cu.2) = sp cu.2) →
      (∀ rs ∈ c.roots, ∀ α ∈ roots rs, ρ rs α ∈ AnG (t : ℂ) ∧ expAn (t : ℂ) (ρ rs α) = rA rs α) →
      (antiGermG κ roots c sp ℓ ρ)′ = mk (t : ℂ) Fc hF.meromorphicAt)
    (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ)
    (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ)
    (hV : ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      sp c.v = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s)
    (hU : ∀ cu ∈ c.logs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      sp cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, U cu.2 s = g s)
    (hU0 : ∀ cu ∈ c.logs, U cu.2 t ≠ 0)
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      rA rs α = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, S rs α s = g s)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, S rs α t ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, α.im ≠ 0 → ContinuousAt (θ rs α) t ∧
      ∀ᶠ s : ℝ in 𝓝 t, S rs α s = (‖S rs α s‖ : ℂ) * Complex.exp (θ rs α s * Complex.I)) :
    HasDerivAt (realFormG κ roots c V U S θ) (Fc t).re t := by
  classical
  obtain ⟨gV, hgV, hVe, hVev⟩ := hV
  let Lf : LvlK K₀ n → ℂ → ℂ := fun a =>
    if h : ∃ L, LogRep t (sp a) (U a) L then h.choose else fun _ => 0
  have hLf : ∀ a, AnalyticAt ℂ (Lf a) t := fun a => by
    by_cases h : ∃ L, LogRep t (sp a) (U a) L
    · simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Lf, h, ↓reduceDIte]; exact analyticAt_const
  have hLrep : ∀ cu ∈ c.logs, LogRep t (sp cu.2) (U cu.2) (Lf cu.2) := fun cu hcu => by
    obtain ⟨g, hg, he, hev⟩ := hU cu hcu
    have h : ∃ L, LogRep t (sp cu.2) (U cu.2) L := logRep_exists hg he hev (hU0 cu hcu)
    simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec
  let Pf : RootSumC K₀ (LvlK K₀ n) → ℂ → ℂ → ℂ := fun rs α =>
    if h : ∃ P, RootRep t (rA rs α) (S rs α) (θ rs α) α P then h.choose
    else fun _ => 0
  have hPf : ∀ rs α, AnalyticAt ℂ (Pf rs α) t := fun rs α => by
    by_cases h : ∃ P, RootRep t (rA rs α) (S rs α) (θ rs α) α P
    · simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Pf, h, ↓reduceDIte]; exact analyticAt_const
  have hPrep : ∀ rs ∈ c.roots, ∀ α ∈ roots rs,
      RootRep t (rA rs α) (S rs α) (θ rs α) α (Pf rs α) := fun rs hrs α hα => by
    obtain ⟨g, hg, he, hev⟩ := hS rs hrs α hα
    have h : ∃ P, RootRep t (rA rs α) (S rs α) (θ rs α) α P :=
      rootRep_exists α hg he hev (hS0 rs hrs α hα) (hθ rs hrs α hα)
    simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec
  let ℓ : LvlK K₀ n → M (t : ℂ) := fun a => mk (t : ℂ) (Lf a) (hLf a).meromorphicAt
  let ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M (t : ℂ) := fun rs α => mk (t : ℂ) (Pf rs α) (hPf rs α).meromorphicAt
  have hℓ : ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG (t : ℂ) ∧ expAn (t : ℂ) (ℓ cu.2) = sp cu.2 := fun cu hcu =>
    ⟨⟨_, hLf cu.2, rfl⟩, (hLrep cu hcu).choose_spec.1⟩
  have hρ : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, ρ rs α ∈ AnG (t : ℂ) ∧ expAn (t : ℂ) (ρ rs α) = rA rs α :=
    fun rs hrs α hα => ⟨⟨_, hPf rs α, rfl⟩, (hPrep rs hrs α hα).choose_spec.1⟩
  let Gc : ℂ → ℂ := fun z => gV z + (c.logs.map fun cu => κ cu.1 * Lf cu.2 z).sum +
    (c.roots.map fun rs => ∑ α ∈ roots rs, α * Pf rs α z).sum
  obtain ⟨hA1, e1⟩ := mk_list_sum (t : ℂ) c.logs (fun cu z => κ cu.1 * Lf cu.2 z)
    (fun cu => analyticAt_const.mul (hLf cu.2))
  have hA2' : ∀ rs : RootSumC K₀ (LvlK K₀ n), ∃ h : AnalyticAt ℂ (fun z => ∑ α ∈ roots rs, α * Pf rs α z) t,
      ∑ α ∈ roots rs, mk (t : ℂ) (fun z => α * Pf rs α z)
        (analyticAt_const.mul (hPf rs α)).meromorphicAt = mk (t : ℂ) _ h.meromorphicAt :=
    fun rs => mk_finset_sum (t : ℂ) (roots rs) (fun α z => α * Pf rs α z)
      (fun α => analyticAt_const.mul (hPf rs α))
  obtain ⟨hA3, e3⟩ := mk_list_sum (t : ℂ) c.roots
    (fun rs z => ∑ α ∈ roots rs, α * Pf rs α z) (fun rs => (hA2' rs).1)
  have hGc : AnalyticAt ℂ Gc t := (hgV.add hA1).add hA3
  have hmk : antiGermG κ roots c sp ℓ ρ = mk (t : ℂ) Gc hGc.meromorphicAt := by
    have l1 : (c.logs.map fun cu => algebraMap ℂ (M (t : ℂ)) (κ cu.1) * ℓ cu.2) =
        c.logs.map fun cu => mk (t : ℂ) (fun z => κ cu.1 * Lf cu.2 z)
          (analyticAt_const.mul (hLf cu.2)).meromorphicAt := by
      refine List.map_congr_left fun cu _ => ?_
      exact mk_mul (t : ℂ) (MeromorphicAt.const _ _) (hLf cu.2).meromorphicAt
    have l2 : (c.roots.map fun rs => ∑ α ∈ roots rs, algebraMap ℂ (M (t : ℂ)) α * ρ rs α) =
        c.roots.map fun rs => mk (t : ℂ) (fun z => ∑ α ∈ roots rs, α * Pf rs α z)
          (hA2' rs).1.meromorphicAt := by
      refine List.map_congr_left fun rs _ => ?_
      rw [← (hA2' rs).2]
      exact Finset.sum_congr rfl fun α _ =>
        mk_mul (t : ℂ) (MeromorphicAt.const α _) (hPf rs α).meromorphicAt
    simp only [antiGermG]
    rw [l1, l2, e1, e3, hVe, mk_add, mk_add]
    rfl
  have hder : (antiGermG κ roots c sp ℓ ρ)′ = mk (t : ℂ) Fc hF.meromorphicAt := hgerm ℓ ρ hℓ hρ
  rw [hmk, deriv_mk, mk_eq_mk] at hder
  have hdt : deriv Gc t = Fc t :=
    eq_of_punctured (t : ℂ) hGc.deriv.continuousAt hF.continuousAt hder
  have hGd : HasDerivAt Gc (Fc t) t := by
    rw [← hdt]; exact hGc.differentiableAt.hasDerivAt
  have hRe : HasDerivAt (fun s : ℝ => (Gc s).re) (Fc t).re t := hGd.real_of_complex
  let K : ℝ := (c.roots.map fun rs => ∑ α ∈ roots rs,
    (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)).sum
  have hlogEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ cu ∈ c.logs, Real.log ‖U cu.2 s‖ = (Lf cu.2 s).re :=
    (eventually_all_finite c.logs.finite_toSet).2 fun cu hcu => (hLrep cu hcu).choose_spec.2
  have hrootEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ rs ∈ c.roots, ∀ α ∈ roots rs,
      α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s - (α * Pf rs α s).re =
        α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re :=
    (eventually_all_finite c.roots.finite_toSet).2 fun rs hrs =>
      (eventually_all_finite (roots rs).finite_toSet).2 fun α hα =>
        (hPrep rs hrs α hα).choose_spec.2
  have hEq : realFormG κ roots c V U S θ =ᶠ[𝓝 t] fun s => (Gc s).re + K := by
    filter_upwards [hVev, hlogEv, hrootEv] with s hv hl hrt
    simp only [realFormG, Gc, K, Complex.add_re, re_list_sum, Complex.re_sum]
    rw [hv]
    have el : (c.logs.map fun cu => (κ cu.1).re * Real.log ‖U cu.2 s‖) =
        c.logs.map fun cu => (κ cu.1 * Lf cu.2 s).re :=
      List.map_congr_left fun cu hcu => by
        rw [hl cu hcu, Complex.mul_re, hκ cu hcu, zero_mul, sub_zero]
    have er : (c.roots.map fun rs => ∑ α ∈ roots rs,
        (α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s)) =
        c.roots.map fun rs => ∑ α ∈ roots rs, ((α * Pf rs α s).re +
          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)) :=
      List.map_congr_left fun rs hrs => Finset.sum_congr rfl fun α hα => by
        have := hrt rs hrs α hα; linarith
    rw [el, er]
    simp only [Finset.sum_add_distrib, List.sum_map_add]
    ring
  exact (hRe.add_const K).congr_of_eventuallyEq hEq

/-- The excluded set over data: points of `J` where a log argument or root-sum term has no local
logarithm (AC-3c's `exclSetK`). -/
def exclSetG (roots : RootSumC K₀ (LvlK K₀ n) → Finset ℂ) (c : TowerIntegralCertK T f) (J : Set ℝ)
    (sp : ∀ s : ℝ, s ∈ J → LvlK K₀ n → M (s : ℂ))
    (rA : ∀ s : ℝ, s ∈ J → RootSumC K₀ (LvlK K₀ n) → ℂ → M (s : ℂ)) : Set ℝ :=
  {s | ∃ hs : s ∈ J,
    (∃ cu ∈ c.logs, ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = sp s hs cu.2) ∨
    (∃ rs ∈ c.roots, ∃ α ∈ roots rs, ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rA s hs rs α)}

/-- **R1b.** The excluded set is closed and discrete in `J` (coherent, nonzero terms). -/
theorem exclSetG_discrete (roots : RootSumC K₀ (LvlK K₀ n) → Finset ℂ) (c : TowerIntegralCertK T f)
    (J : Set ℝ) (hJo : IsOpen J) (sp : ∀ s : ℝ, s ∈ J → LvlK K₀ n → M (s : ℂ))
    (rA : ∀ s : ℝ, s ∈ J → RootSumC K₀ (LvlK K₀ n) → ℂ → M (s : ℂ))
    (hcl : ∀ cu ∈ c.logs, CohF J fun s hs => sp s hs cu.2)
    (hcr : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, CohF J fun s hs => rA s hs rs α)
    (hnu : ∀ cu ∈ c.logs, ∀ s (hs : s ∈ J), sp s hs cu.2 ≠ 0)
    (hnr : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, ∀ s (hs : s ∈ J), rA s hs rs α ≠ 0) :
    ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSetG roots c J sp rA := by
  classical
  have hlog : ∀ cu ∈ c.logs, {s : ℝ | ∀ hs : s ∈ J,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = sp s hs cu.2} ∈ codiscreteWithin J := fun cu hcu =>
    branch_codiscrete J hJo (hcl cu hcu) (fun s hs => hnu cu hcu s hs)
  have hroot : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, {s : ℝ | ∀ hs : s ∈ J,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rA s hs rs α} ∈ codiscreteWithin J :=
    fun rs hrs α hα => branch_codiscrete J hJo (hcr rs hrs α hα) (fun s hs => hnr rs hrs α hα s hs)
  intro x hx
  have hl : ∀ᶠ t in 𝓝[≠] x, ∀ cu ∈ c.logs.toFinset, t ∈ J →
      ∀ hs : t ∈ J, ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = sp t hs cu.2 := by
    classical
    refine (Filter.eventually_all_finset _).2 fun cu hcu => ?_
    have := (mem_codiscreteWithin.1 (hlog cu (List.mem_toFinset.1 hcu)) x hx)
    filter_upwards [Filter.disjoint_principal_right.1 this] with t ht htJ
    by_contra hne
    exact ht ⟨htJ, hne⟩
  have hr : ∀ᶠ t in 𝓝[≠] x, ∀ rs ∈ c.roots.toFinset, ∀ α ∈ roots rs, t ∈ J →
      ∀ hs : t ∈ J, ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = rA t hs rs α := by
    classical
    refine (Filter.eventually_all_finset _).2 fun rs hrs => ?_
    refine (Filter.eventually_all_finset _).2 fun α hα => ?_
    have := (mem_codiscreteWithin.1 (hroot rs (List.mem_toFinset.1 hrs) α hα) x hx)
    filter_upwards [Filter.disjoint_principal_right.1 this] with t ht htJ
    by_contra hne
    exact ht ⟨htJ, hne⟩
  filter_upwards [hl, hr] with t hl hr
  rintro ⟨htJ, (⟨cu, hcu, hne⟩ | ⟨rs, hrs, α, hα, hne⟩)⟩
  · classical exact hne (hl cu (List.mem_toFinset.2 hcu) htJ htJ)
  · classical exact hne (hr rs (List.mem_toFinset.2 hrs) α hα htJ htJ)

/-- **R1c (AC-3c-S over data).** A checked certificate's data along an open preconnected `J`:
coherent, nonzero log arguments and root-sum terms, `v` coherent, real coefficients, and the germ
identity at every point. Then there is a closed discrete `Z` in `J`, representatives and continuous
arguments on `J \ Z`, and an antiderivative `F` of `Re Fc` on all of `J` with `F − G_ℝ` locally
constant on `J \ Z`. -/
theorem realFormG_cross (κ : K₀ → ℂ) (roots : RootSumC K₀ (LvlK K₀ n) → Finset ℂ)
    (c : TowerIntegralCertK T f) (hκ : ∀ cu ∈ c.logs, (κ cu.1).im = 0)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (sp : ∀ s : ℝ, s ∈ J → LvlK K₀ n → M (s : ℂ))
    (rA : ∀ s : ℝ, s ∈ J → RootSumC K₀ (LvlK K₀ n) → ℂ → M (s : ℂ))
    (hcv : CohF J fun s hs => sp s hs c.v)
    (hcl : ∀ cu ∈ c.logs, CohF J fun s hs => sp s hs cu.2)
    (hcr : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, CohF J fun s hs => rA s hs rs α)
    (hnu : ∀ cu ∈ c.logs, ∀ s (hs : s ∈ J), sp s hs cu.2 ≠ 0)
    (hnr : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, ∀ s (hs : s ∈ J), rA s hs rs α ≠ 0)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hgerm : ∀ s (hs : s ∈ J) (ℓ : LvlK K₀ n → M (s : ℂ)) (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M (s : ℂ)),
      (∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG (s : ℂ) ∧ expAn (s : ℂ) (ℓ cu.2) = sp s hs cu.2) →
      (∀ rs ∈ c.roots, ∀ α ∈ roots rs, ρ rs α ∈ AnG (s : ℂ) ∧ expAn (s : ℂ) (ρ rs α) = rA s hs rs α) →
      (antiGermG κ roots c (sp s hs) ℓ ρ)′ = mk (s : ℂ) Fc (hF s hs).meromorphicAt) :
    ∃ Z : Set ℝ, (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ)
        (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ),
        RealRep (J \ Z) (fun s hs => sp s hs.1 c.v) V ∧
        (∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => sp s hs.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ roots rs, RealRep (J \ Z) (fun s hs => rA s hs.1 rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ roots rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
          ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - realFormG κ roots c V U S θ y =
            F t - realFormG κ roots c V U S θ t := by
  classical
  set Z := exclSetG roots c J sp rA
  have hZd := exclSetG_discrete roots c J hJo sp rA hcl hcr hnu hnr
  have hJZ := open_diff hJo hZd
  have hlb : ∀ s (hs : s ∈ J \ Z), ∀ cu ∈ c.logs,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = sp s hs.1 cu.2 := fun s hs cu hcu => by
    by_contra hne; exact hs.2 ⟨hs.1, .inl ⟨cu, hcu, hne⟩⟩
  have hrb : ∀ s (hs : s ∈ J \ Z), ∀ rs ∈ c.roots, ∀ α ∈ roots rs,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rA s hs.1 rs α :=
    fun s hs rs hrs α hα => by
      by_contra hne; exact hs.2 ⟨hs.1, .inr ⟨rs, hrs, α, hα, hne⟩⟩
  -- `v` is analytic off `Z`
  have hvA : ∀ s (hs : s ∈ J \ Z), sp s hs.1 c.v ∈ AnG (s : ℂ) := fun s hs => by
    let ℓ : LvlK K₀ n → M (s : ℂ) := fun a =>
      if h : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = sp s hs.1 a then h.choose else 0
    let ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M (s : ℂ) := fun rs α =>
      if h : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rA s hs.1 rs α then h.choose else 0
    have hℓ : ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG (s : ℂ) ∧ expAn (s : ℂ) (ℓ cu.2) = sp s hs.1 cu.2 :=
      fun cu hcu => by
        have h := hlb s hs cu hcu
        simp only [ℓ, h, ↓reduceDIte]; exact h.choose_spec
    have hρ : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, ρ rs α ∈ AnG (s : ℂ) ∧ expAn (s : ℂ) (ρ rs α) = rA s hs.1 rs α :=
      fun rs hrs α hα => by
        have h := hrb s hs rs hrs α hα
        simp only [ρ, h, ↓reduceDIte]; exact h.choose_spec
    have hA : antiGermG κ roots c (sp s hs.1) ℓ ρ ∈ AnG (s : ℂ) :=
      anG_of_deriv _ (hF s hs.1) (hgerm s hs.1 ℓ ρ hℓ hρ)
    have hl : (c.logs.map fun cu => algebraMap ℂ (M (s : ℂ)) (κ cu.1) * ℓ cu.2).sum ∈ anSub (s : ℂ) := by
      refine (anSub (s : ℂ)).list_sum_mem fun x hx => ?_
      obtain ⟨cu, hcu, rfl⟩ := List.mem_map.1 hx
      exact const_mul_mem _ (hℓ cu hcu).1
    have hr : (c.roots.map fun rs => ∑ α ∈ roots rs, algebraMap ℂ (M (s : ℂ)) α * ρ rs α).sum ∈
        anSub (s : ℂ) := by
      refine (anSub (s : ℂ)).list_sum_mem fun x hx => ?_
      obtain ⟨rs, hrs, rfl⟩ := List.mem_map.1 hx
      exact (anSub (s : ℂ)).sum_mem fun α hα => const_mul_mem _ (hρ rs hrs α hα).1
    have e : sp s hs.1 c.v = antiGermG κ roots c (sp s hs.1) ℓ ρ -
        (c.logs.map fun cu => algebraMap ℂ (M (s : ℂ)) (κ cu.1) * ℓ cu.2).sum -
        (c.roots.map fun rs => ∑ α ∈ roots rs, algebraMap ℂ (M (s : ℂ)) α * ρ rs α).sum := by
      simp only [antiGermG]; ring
    rw [e]
    exact (anSub (s : ℂ)).sub_mem ((anSub (s : ℂ)).sub_mem hA hl) hr
  have hlogA : ∀ cu ∈ c.logs, ∀ s (hs : s ∈ J \ Z), sp s hs.1 cu.2 ∈ AnG (s : ℂ) :=
    fun cu hcu s hs => by
      obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 (hlb s hs cu hcu)
      exact ⟨g, hg, he⟩
  have hrootA : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, ∀ s (hs : s ∈ J \ Z),
      rA s hs.1 rs α ∈ AnG (s : ℂ) := fun rs hrs α hα s hs => by
    obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 (hrb s hs rs hrs α hα)
    exact ⟨g, hg, he⟩
  obtain ⟨V, hV⟩ := realRep_exists (J \ Z) hJZ _ (CohF.restrict hcv) hvA
  let U : LvlK K₀ n → ℝ → ℂ := fun a =>
    if h : ∃ U', RealRep (J \ Z) (fun s hs => sp s hs.1 a) U' then h.choose else fun _ => 0
  have hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => sp s hs.1 cu.2) (U cu.2) := fun cu hcu => by
    have h : ∃ U', RealRep (J \ Z) (fun s hs => sp s hs.1 cu.2) U' :=
      realRep_exists (J \ Z) hJZ _ (CohF.restrict (hcl cu hcu)) (hlogA cu hcu)
    simp only [U, h, ↓reduceDIte]; exact h.choose_spec
  let S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ := fun rs α =>
    if h : ∃ S', RealRep (J \ Z) (fun s hs => rA s hs.1 rs α) S' then h.choose else fun _ => 0
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, RealRep (J \ Z) (fun s hs => rA s hs.1 rs α) (S rs α) :=
    fun rs hrs α hα => by
      have h : ∃ S', RealRep (J \ Z) (fun s hs => rA s hs.1 rs α) S' :=
        realRep_exists (J \ Z) hJZ _ (CohF.restrict (hcr rs hrs α hα)) (hrootA rs hrs α hα)
      simp only [S, h, ↓reduceDIte]; exact h.choose_spec
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0 := fun cu hcu s hs =>
    (hU cu hcu).ne_zero hs (hlb s hs cu hcu)
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, ∀ s ∈ J \ Z, S rs α s ≠ 0 := fun rs hrs α hα s hs =>
    (hS rs hrs α hα).ne_zero hs (hrb s hs rs hrs α hα)
  let θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ := fun rs α =>
    if h : ∃ θ', ContArg (J \ Z) (S rs α) θ' then h.choose else fun _ => 0
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ roots rs, ContArg (J \ Z) (S rs α) (θ rs α) :=
    fun rs hrs α hα => by
      have h : ∃ θ', ContArg (J \ Z) (S rs α) θ' :=
        contArg_exists_open _ hJZ _ (hS rs hrs α hα).continuousOn (hS0 rs hrs α hα)
      simp only [θ, h, ↓reduceDIte]; exact h.choose_spec
  -- the local step on `J \ Z`
  have hR : ∀ t ∈ J \ Z, HasDerivAt (realFormG κ roots c V U S θ) (Fc t).re t := by
    intro t ht
    have hJt : J \ Z ∈ 𝓝 t := hJZ.mem_nhds ht
    refine realFormG_hasDerivAt κ roots c hκ t (sp t ht.1) (rA t ht.1) Fc (hF t ht.1)
      (hgerm t ht.1) V U S θ (hV t ht) (fun cu hcu => hU cu hcu t ht) (fun cu hcu => hU0 cu hcu t ht)
      (fun rs hrs α hα => hS rs hrs α hα t ht) (fun rs hrs α hα => hS0 rs hrs α hα t ht)
      (fun rs hrs α hα _ => ?_)
    obtain ⟨hθc, hθe⟩ := hθ rs hrs α hα
    exact ⟨hθc.continuousAt hJt, Filter.mem_of_superset hJt fun s hs => hθe s hs⟩
  -- an antiderivative of `Re Fc` on `J` (the FTC)
  have hfc : ContinuousOn (fun t : ℝ => (Fc t).re) J := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((hF t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → ℝ, ∀ t ∈ J, HasDerivAt F (Fc t).re t := by
    rcases J.eq_empty_or_nonempty with hJe | ⟨b₀, hb₀⟩
    · exact ⟨0, fun t ht => by simp [hJe] at ht⟩
    have hoc : J.OrdConnected := hJc.ordConnected
    exact ⟨fun u => ∫ x in b₀..u, (Fc x).re, fun t ht =>
      intervalIntegral.integral_hasDerivAt_right
        ((hfc.mono (hoc.uIcc_subset hb₀ ht)).intervalIntegrable)
        (hfc.stronglyMeasurableAtFilter hJo t ht) (hfc.continuousAt (hJo.mem_nhds ht))⟩
  refine ⟨Z, hZd, V, U, S, θ, hV, hU, hS, fun rs hrs α hα _ => hθ rs hrs α hα, F, hFd, fun t ht => ?_⟩
  exact const_near hJZ (fun y hy => by
    have := (hFd y hy.1).sub (hR y hy); rwa [sub_self] at this) ht

end Gen

/-! ## R3: the real reading at a real parameter value -/

section R3
variable {a₀ : Fin (k + 1) → ℂ}

/-- Integer polynomials at a real point are real. -/
theorem evPoly_real (ha : ∀ i, (a₀ i).im = 0) (r : R k) : (evPoly a₀ r).im = 0 := by
  have e : evPoly a₀ r = Complex.ofRealHom (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (a₀ i).re) r) := by
    rw [MvPolynomial.eval₂_comp_left, evPoly, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext i; exact Complex.ext (by simp) (by simp [ha i])
  rw [e]; exact Complex.ofReal_im _

/-- **R3a.** At a real parameter value every evaluation is real. -/
theorem evalAt_real (ha : ∀ i, (a₀ i).im = 0) (x : FQ k) : (evalAt a₀ x).im = 0 := by
  by_cases hx : RegAt a₀ x
  · obtain ⟨y, hy⟩ := hx
    rw [evalAt_of a₀ y hy]
    obtain ⟨r, s, -, e⟩ := rep a₀ y
    have hs := evPoly_ne_zero s
    have : evLoc a₀ y = evPoly a₀ r / evPoly a₀ s := by rw [← e, mul_div_assoc, div_self hs, mul_one]
    rw [this, Complex.div_im, evPoly_real ha, evPoly_real ha]; simp
  · simp only [evalAt, hx, ↓reduceDIte, Complex.zero_im]

/-- Root-sum terms of coherent generators are coherent (`rootArgK_coherent` at `a₀`). -/
theorem cohF_rootArgAt (T : TowerK (FQ k) n) (g : ∀ s : ℝ, s ∈ J → Fin (n + 1) → M (s : ℂ))
    (hg : ∀ i, CohF J fun s hs => g s hs i) (rs : RootSumC (FQ k) (LvlK (FQ k) n))
    (hS : ∀ (s : ℝ) (hs : s ∈ J) i, (specT a₀ (s : ℂ) T (g s hs)).1 ((CompPoly.CPolynomial.toPoly rs.S).coeff i))
    (α : ℂ) : CohF J fun s hs => rootArgAt (a₀ := a₀) T (g s hs) rs α := by
  let P := CompPoly.CPolynomial.toPoly rs.S
  have hrw : ∀ s (hs : s ∈ J), rootArgAt (a₀ := a₀) T (g s hs) rs α =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        (specT a₀ (s : ℂ) T (g s hs)).2 (P.coeff i) * algebraMap ℂ (M (s : ℂ)) α ^ i := fun s hs =>
    (specT_isPHom (a₀ := a₀) (z₀ := (s : ℂ)) T (g s hs)).evalF_range _ (Nat.lt_succ_self _)
  have := CohF.sum (I := J) (Finset.range (P.natDegree + 1))
    (p := fun i s hs => (specT a₀ (s : ℂ) T (g s hs)).2 (P.coeff i) * algebraMap ℂ (M (s : ℂ)) α ^ i)
    (fun i _ => (cohF_specT a₀ T g hg (fun s hs => hS s hs i)).mul ((CohF.const α).pow i))
  intro r hr
  obtain ⟨A, eA⟩ := this r hr
  refine ⟨A, ?_⟩
  filter_upwards [eA] with s e hs
  rw [hrw s hs]; exact e hs

/-- **D-R `realFormAt` (approved in principle).** The real form at `a₀`: AC-3c's `realFormK` with the
coefficients read by `evalAt a₀` and the root sums over the roots of `R` read at `a₀`. -/
def realFormAt (a₀ : Fin (k + 1) → ℂ) {T : TowerK (FQ k) n} {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (V : ℝ → ℂ) (U : LvlK (FQ k) n → ℝ → ℂ)
    (S : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℂ)
    (θ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℝ) : ℝ → ℝ :=
  realFormG (evalAt a₀) (rootsAt a₀) c V U S θ

/-- **LOC-R (headline, for sign-off).** A checked parametric certificate with a checked `D`, at a
real parameter value `a₀` outside `D`'s zeros, along an open preconnected `J` carrying generators
that realize the tower at `a₀` at every point (coherently), for an integrand `Fc` analytic on `J`
whose germs are the specialized `f`: there is a closed discrete `Z` in `J`, representatives and
continuous arguments on `J \ Z`, and an antiderivative `F` of `Re Fc` on all of `J` such that
`F − realFormAt` is locally constant on `J \ Z`. -/
theorem loc_real {D : List (R k)} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hDc : DAll D T f c)
    (hreal : ∀ i, (a₀ i).im = 0) (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (g : ∀ s : ℝ, s ∈ J → Fin (n + 1) → M (s : ℂ)) (hg : ∀ (s : ℝ) (hs : s ∈ J), GensOK a₀ (s : ℂ) T (g s hs))
    (hcoh : ∀ i, CohF J fun s hs => g s hs i)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (htop : ∀ (s : ℝ) (hs : s ∈ J), (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt) :
    ∃ Z : Set ℝ, (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK (FQ k) n → ℝ → ℂ) (S : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℂ)
        (θ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℝ),
        RealRep (J \ Z) (fun s hs => (specT a₀ (s : ℂ) T (g s hs.1)).2 c.v) V ∧
        (∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => (specT a₀ (s : ℂ) T (g s hs.1)).2 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs,
          RealRep (J \ Z) (fun s hs => rootArgAt (a₀ := a₀) T (g s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
          ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - realFormAt a₀ c V U S θ y = F t - realFormAt a₀ c V U S θ t := by
  have hr : ∀ (s : ℝ) (hs : s ∈ J), AllReg (a₀ := a₀) (z₀ := (s : ℂ)) T (g s hs) f c := fun s hs =>
    dAll_sound hD T (g s hs) (hg s hs) c hDc
  refine realFormG_cross (evalAt a₀) (rootsAt a₀) c (fun cu _ => evalAt_real hreal cu.1) J hJo hJc
    (fun s hs => (specT a₀ (s : ℂ) T (g s hs)).2) (fun s hs => rootArgAt (a₀ := a₀) T (g s hs))
    (cohF_specT a₀ T g hcoh fun s hs => (hr s hs).2.1)
    (fun cu hcu => cohF_specT a₀ T g hcoh fun s hs => ((hr s hs).2.2.1 cu hcu).2.1)
    (fun rs hrs α _ => cohF_rootArgAt T g hcoh rs (fun s hs => ((hr s hs).2.2.2 rs hrs).2.2.2.2.2.2.2.2.1) α)
    (fun cu hcu s hs => ((hr s hs).2.2.1 cu hcu).2.2)
    (fun rs hrs α hα s hs => by
      obtain ⟨hR, -, -, hlc, -, -, hB, hB0, hS, hA, hQ, -, -⟩ := (hr s hs).2.2.2 rs hrs
      exact rootArgAt_ne_zero T (g s hs) c hc hrs hR hlc hB hB0 hS hA hQ hα)
    Fc hF (fun s hs ℓ ρ hℓ hρ => ?_)
  rw [← htop s hs]
  exact loc_germ T (g s hs) c hc (hg s hs) (hr s hs) ℓ ρ hℓ hρ

end R3

/-! ## R4: non-vacuity — realizations exist (ADR checklist item 10) -/

section R4
variable {a₀ : Fin (k + 1) → ℂ}

/-- Germs of one function along `J` are coherent. -/
theorem cohF_mk {J : Set ℝ} (G : ℂ → ℂ) (hG : ∀ s ∈ J, MeromorphicAt G (s : ℂ)) :
    CohF J fun s hs => mk (s : ℂ) G (hG s hs) :=
  fun _ _ => ⟨G, Eventually.of_forall fun s hs => ⟨hG s hs, rfl⟩⟩

/-- A real point near `r` where `A` is analytic (and nonzero if `A`'s germ at `r` is nonzero), and
near which a property eventually true near `r` holds. -/
theorem good_point {r : ℝ} {A : ℂ → ℂ} (hA : MeromorphicAt A (r : ℂ)) {P : ℝ → Prop}
    (hP : ∀ᶠ s in 𝓝 r, P s) :
    ∃ y : ℝ, AnalyticAt ℂ A y ∧ (mk (r : ℂ) A hA ≠ 0 → A y ≠ 0) ∧ ∀ᶠ s in 𝓝 y, P s := by
  have hnz : ∀ᶠ z in 𝓝[≠] (r : ℂ), mk (r : ℂ) A hA ≠ 0 → A z ≠ 0 := by
    by_cases hne : mk (r : ℂ) A hA ≠ 0
    · rcases hA.eventually_eq_zero_or_eventually_ne_zero with hz | hnz
      · exfalso; apply hne
        have : mk (r : ℂ) A hA = mk (r : ℂ) (fun _ => 0) (MeromorphicAt.const 0 _) :=
          (mk_eq_mk (r : ℂ) _ _).2 hz
        rw [this]; rfl
      · exact hnz.mono fun z hz _ => hz
    · exact Eventually.of_forall fun z h => absurd h hne
  have h1 : ∀ᶠ y : ℝ in 𝓝[≠] r, AnalyticAt ℂ A y ∧ (mk (r : ℂ) A hA ≠ 0 → A y ≠ 0) :=
    (tendsto_ofReal_punct r).eventually (hA.eventually_analyticAt.and hnz)
  have h2 : ∀ᶠ y : ℝ in 𝓝[≠] r, ∀ᶠ s in 𝓝 y, P s := nhdsWithin_le_nhds (eventually_eventually_nhds.2 hP)
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  exact ⟨y, hy1.1, hy1.2, hy2⟩

/-- An open interval inside `Ioo l u` on which a property eventually true near `y ∈ Ioo l u` holds. -/
theorem sub_interval {l u y : ℝ} (hy : y ∈ Set.Ioo l u) {P : ℝ → Prop} (hP : ∀ᶠ s in 𝓝 y, P s) :
    ∃ l' u', Set.Ioo l' u' ⊆ Set.Ioo l u ∧ l' < u' ∧ ∀ s ∈ Set.Ioo l' u', P s := by
  obtain ⟨l', u', hy', hsub⟩ := (hP.and (isOpen_Ioo.mem_nhds hy)).exists_Ioo_subset
  exact ⟨l', u', fun s hs => (hsub hs).2, hy'.1.trans hy'.2, fun s hs => (hsub hs).1⟩

/-- Real points near a real `y` where `A` is analytic. -/
theorem ev_analytic_real {A : ℂ → ℂ} {y : ℝ} (hA : AnalyticAt ℂ A y) :
    ∀ᶠ s : ℝ in 𝓝 y, AnalyticAt ℂ A s :=
  (Complex.continuous_ofReal.tendsto y).eventually hA.eventually_analyticAt

/-- **R4 (non-vacuity, option (b)).** For a tower certified by `D` (`DTower`), at any `a₀` outside
`D`'s zeros, every nonempty open interval contains a nonempty open interval carrying generators that
realize the tower at `a₀` at each point: germs of fixed functions `G i`, analytic there (so coherent).
Exp generators are `exp ∘ B` for a function `B` of the specialized argument; log generators a branch
`log (U / U(y)) + log U(y)` near a point `y` where the specialized argument `U` is analytic and nonzero. -/
theorem realization_dense {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
    (hT : DTower D T) (a b : ℝ) (hab : a < b) :
    ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧ ∃ G : Fin (n + 1) → ℂ → ℂ,
      ∃ hG : ∀ s ∈ Set.Ioo l u, ∀ i, AnalyticAt ℂ (G i) (s : ℂ),
        ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T fun i => mk (s : ℂ) (G i) (hG s hs i).meromorphicAt := by
  induction T with
  | base =>
    exact ⟨a, b, subset_rfl, hab, fun _ => id, fun _ _ _ => analyticAt_id, fun _ _ => rfl⟩
  | @snoc n T st ih =>
    have hT' : DTower D T := by cases st <;> exact hT.1
    obtain ⟨l, u, hsub, hlu, G, hG, hgo⟩ := ih hT'
    set J := Set.Ioo l u
    let g : ∀ s : ℝ, s ∈ J → Fin (n + 1) → M (s : ℂ) := fun s hs i => mk (s : ℂ) (G i) (hG s hs i).meromorphicAt
    have hcoh : ∀ i, CohF J fun s hs => g s hs i := fun i => cohF_mk (G i) fun s hs => (hG s hs i).meromorphicAt
    set r := (l + u) / 2
    have hr : r ∈ J := ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
    have H := fun s (hs : s ∈ J) => dRegT_sound hD T (g s hs) (hgo s hs)
    -- the new generator's argument, as one function near `r`
    have key : ∀ x : LvlK (FQ k) n, (∀ (s : ℝ) (hs : s ∈ J), (specT a₀ (s : ℂ) T (g s hs)).1 x) →
        ∃ A : ℂ → ℂ, ∃ y : ℝ, y ∈ J ∧ AnalyticAt ℂ A y ∧
          ((specT a₀ (r : ℂ) T (g r hr)).2 x ≠ 0 → A y ≠ 0) ∧ ∀ᶠ s in 𝓝 y, s ∈ J ∧
          ∀ hs : s ∈ J, ∃ h : MeromorphicAt A (s : ℂ), (specT a₀ (s : ℂ) T (g s hs)).2 x = mk (s : ℂ) A h := by
      intro x hx
      obtain ⟨A, hA⟩ := lc_specT a₀ T g hcoh x r hr (hx r hr)
      obtain ⟨-, hAr, eAr⟩ := hA.self_of_nhds hr
      obtain ⟨y, hy1, hy2, hy3⟩ := good_point hAr ((isOpen_Ioo.eventually_mem hr).and
        (hA.mono fun s h hs => (h hs).2))
      exact ⟨A, y, hy3.self_of_nhds.1, hy1, fun h0 => hy2 (by rw [← eAr]; exact h0), hy3⟩
    cases st with
    | exp bb =>
      have hb := hT.2
      obtain ⟨A, y, hyJ, hyA, -, hev⟩ := key bb (fun s hs => (H s hs).1 bb hb)
      obtain ⟨l', u', hsub', hlu', hP⟩ := sub_interval hyJ (hev.and (ev_analytic_real hyA))
      have hG' : ∀ s ∈ Set.Ioo l' u', ∀ i, AnalyticAt ℂ (Fin.snoc (α := fun _ => ℂ → ℂ) G (Complex.exp ∘ A) i) (s : ℂ) := by
        intro s hs i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact (hP s hs).2.cexp
        · rw [Fin.snoc_castSucc]; exact hG s ((hP s hs).1.1) j
      refine ⟨l', u', hsub'.trans hsub, hlu', Fin.snoc (α := fun _ => ℂ → ℂ) G (Complex.exp ∘ A), hG', fun s hs => ?_⟩
      obtain ⟨⟨hsJ, hsp⟩, hsA⟩ := hP s hs
      obtain ⟨hAm, eA⟩ := hsp hsJ
      have hinit : Fin.init (fun i => mk (s : ℂ) (Fin.snoc (α := fun _ => ℂ → ℂ) G (Complex.exp ∘ A) i)
          (hG' s hs i).meromorphicAt) = g s hsJ := by
        funext j; simp only [Fin.init, g, Fin.snoc_castSucc]
      have hlast : mk (s : ℂ) (Fin.snoc (α := fun _ => ℂ → ℂ) G (Complex.exp ∘ A) (Fin.last (n + 1)))
          (hG' s hs (Fin.last (n + 1))).meromorphicAt = expAn (s : ℂ) (mk (s : ℂ) A hsA.meromorphicAt) := by
        rw [expAn_mk hsA]; simp only [Fin.snoc_last]
      have hAn : mk (s : ℂ) A hsA.meromorphicAt ∈ AnG (s : ℂ) := ⟨A, hsA, rfl⟩
      have eA' : (specT a₀ (s : ℂ) T (g s hsJ)).2 bb = mk (s : ℂ) A hsA.meromorphicAt := eA
      set g' : Fin (n + 2) → M (s : ℂ) := fun i => mk (s : ℂ) (Fin.snoc (α := fun _ => ℂ → ℂ) G (Complex.exp ∘ A) i)
          (hG' s hs i).meromorphicAt
      show GensOK a₀ (s : ℂ) T (Fin.init g') ∧ (specT a₀ (s : ℂ) T (Fin.init g')).1 bb ∧ g' (Fin.last _) ≠ 0 ∧
        (g' (Fin.last _))′ = ((specT a₀ (s : ℂ) T (Fin.init g')).2 bb)′ * g' (Fin.last _)
      rw [hinit]
      simp only [g']
      rw [hlast, eA']
      refine ⟨hgo s hsJ, (H s hsJ).1 bb hb, expAn_ne_zero hAn, ?_⟩
      have hl := logDeriv_expAn (s : ℂ) hAn
      rw [Differential.logDeriv, div_eq_iff (expAn_ne_zero hAn)] at hl
      exact hl
    | log uu hu =>
      have hu2 := hT.2
      obtain ⟨A, y, hyJ, hyA, hy0, hev⟩ := key uu (fun s hs => ((H s hs).2 uu hu2).1)
      have hAy : A y ≠ 0 := hy0 ((H r hr).2 uu hu2).2
      let L : ℂ → ℂ := fun z => Complex.log (A z / A y) + Complex.log (A y)
      have hev2 : ∀ᶠ s : ℝ in 𝓝 y, AnalyticAt ℂ A s ∧ A s / A y ∈ Complex.slitPlane ∧ A s ≠ 0 := by
        have hc : ∀ᶠ z in 𝓝 (y : ℂ), AnalyticAt ℂ A z ∧ A z / A y ∈ Complex.slitPlane ∧ A z ≠ 0 :=
          hyA.eventually_analyticAt.and (((hyA.continuousAt.div_const (A y)).eventually_mem
            (Complex.isOpen_slitPlane.mem_nhds (by rw [div_self hAy]; exact Complex.one_mem_slitPlane))).and
            (hyA.continuousAt.eventually_ne hAy))
        exact (Complex.continuous_ofReal.tendsto y).eventually hc
      obtain ⟨l', u', hsub', hlu', hP⟩ := sub_interval hyJ (hev.and hev2)
      have hLa : ∀ s ∈ Set.Ioo l' u', AnalyticAt ℂ L (s : ℂ) := fun s hs =>
        (((hP s hs).2.1.div_const (c := A y)).clog (hP s hs).2.2.1).add analyticAt_const
      have hG' : ∀ s ∈ Set.Ioo l' u', ∀ i, AnalyticAt ℂ (Fin.snoc (α := fun _ => ℂ → ℂ) G L i) (s : ℂ) := by
        intro s hs i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact hLa s hs
        · rw [Fin.snoc_castSucc]; exact hG s ((hP s hs).1.1) j
      refine ⟨l', u', hsub'.trans hsub, hlu', Fin.snoc (α := fun _ => ℂ → ℂ) G L, hG', fun s hs => ?_⟩
      obtain ⟨⟨hsJ, hsp⟩, hsA, -, hs0⟩ := hP s hs
      obtain ⟨hAm, eA⟩ := hsp hsJ
      have hinit : Fin.init (fun i => mk (s : ℂ) (Fin.snoc (α := fun _ => ℂ → ℂ) G L i)
          (hG' s hs i).meromorphicAt) = g s hsJ := by
        funext j; simp only [Fin.init, g, Fin.snoc_castSucc]
      have hlast : mk (s : ℂ) (Fin.snoc (α := fun _ => ℂ → ℂ) G L (Fin.last (n + 1)))
          (hG' s hs (Fin.last (n + 1))).meromorphicAt = mk (s : ℂ) L (hLa s hs).meromorphicAt := by
        simp only [Fin.snoc_last]
      have hexp : expAn (s : ℂ) (mk (s : ℂ) L (hLa s hs).meromorphicAt) = mk (s : ℂ) A hsA.meromorphicAt := by
        rw [expAn_mk (hLa s hs), mk_eq_mk]
        have hne : ∀ᶠ z in 𝓝 (s : ℂ), A z ≠ 0 := hsA.continuousAt.eventually_ne hs0
        filter_upwards [nhdsWithin_le_nhds hne] with z hz
        simp only [Function.comp_apply, L, Complex.exp_add, Complex.exp_log (div_ne_zero hz hAy),
          Complex.exp_log hAy]
        field_simp
      have eA' : (specT a₀ (s : ℂ) T (g s hsJ)).2 uu = mk (s : ℂ) A hsA.meromorphicAt := eA
      set g' : Fin (n + 2) → M (s : ℂ) := fun i => mk (s : ℂ) (Fin.snoc (α := fun _ => ℂ → ℂ) G L i)
          (hG' s hs i).meromorphicAt
      show GensOK a₀ (s : ℂ) T (Fin.init g') ∧ (specT a₀ (s : ℂ) T (Fin.init g')).1 uu ∧
        (specT a₀ (s : ℂ) T (Fin.init g')).2 uu ≠ 0 ∧
        (g' (Fin.last _))′ = ((specT a₀ (s : ℂ) T (Fin.init g')).2 uu)′ / (specT a₀ (s : ℂ) T (Fin.init g')).2 uu
      rw [hinit]
      refine ⟨hgo s hsJ, ((H s hsJ).2 uu hu2).1, ((H s hsJ).2 uu hu2).2, ?_⟩
      simp only [g']
      rw [hlast, eA']
      have hl := logDeriv_expAn (s : ℂ) (⟨L, hLa s hs, rfl⟩ : mk (s : ℂ) L (hLa s hs).meromorphicAt ∈ AnG (s : ℂ))
      rw [hexp, Differential.logDeriv] at hl
      exact hl.symm

/-- **R4, at a given `a₀`.** For a checked certificate with a checked `D` and any `a₀` outside
`D`'s zeros, every nonempty open interval contains a nonempty open interval `J` with generators
realizing the tower at `a₀` at each point of `J` (coherently) and a function `Fc`, analytic on `J`,
whose germs are the specialized integrand: every hypothesis of `loc_real` beyond `a₀` real holds. -/
theorem loc_real_nonvacuous_at {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
    {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (hDc : DAll D T f c) (a b : ℝ) (hab : a < b) :
    ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧
      ∃ (g : ∀ s : ℝ, s ∈ Set.Ioo l u → Fin (n + 1) → M (s : ℂ))
        (_ : ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T (g s hs))
        (_ : ∀ i, CohF (Set.Ioo l u) fun s hs => g s hs i)
        (Fc : ℂ → ℂ) (hF : ∀ s ∈ Set.Ioo l u, AnalyticAt ℂ Fc s),
        ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u),
          (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt := by
  obtain ⟨l, u, hsub, hlu, G, hG, hgo⟩ := realization_dense hD T hDc.1 a b hab
  set J := Set.Ioo l u
  let g : ∀ s : ℝ, s ∈ J → Fin (n + 1) → M (s : ℂ) := fun s hs i => mk (s : ℂ) (G i) (hG s hs i).meromorphicAt
  have hcoh : ∀ i, CohF J fun s hs => g s hs i := fun i => cohF_mk (G i) fun s hs => (hG s hs i).meromorphicAt
  set r := (l + u) / 2
  have hr : r ∈ J := ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hf : ∀ (s : ℝ) (hs : s ∈ J), (specT a₀ (s : ℂ) T (g s hs)).1 f := fun s hs =>
    (dAll_sound hD T (g s hs) (hgo s hs) c hDc).1
  obtain ⟨A, hA⟩ := lc_specT a₀ T g hcoh f r hr (hf r hr)
  obtain ⟨-, hAr, -⟩ := hA.self_of_nhds hr
  obtain ⟨y, hyA, -, hy⟩ := good_point hAr ((isOpen_Ioo.eventually_mem hr).and (hA.mono fun s h hs => (h hs).2))
  obtain ⟨l', u', hsub', hlu', hP⟩ := sub_interval hy.self_of_nhds.1 (hy.and (ev_analytic_real hyA))
  refine ⟨l', u', hsub'.trans hsub, hlu', fun s hs => g s (hsub' hs), fun s hs => hgo s (hsub' hs),
    fun i r' hr' => ?_, A, fun s hs => (hP s hs).2, fun s hs => ?_⟩
  · obtain ⟨B, hB⟩ := hcoh i r' (hsub' hr')
    exact ⟨B, hB.mono fun s h hs => h (hsub' hs)⟩
  · obtain ⟨hm, e⟩ := (hP s hs).1.2 (hsub' hs)
    exact e

/-- `evPoly` at a real point, as a real evaluation. -/
theorem evPoly_ofReal (x : Fin (k + 1) → ℝ) (r : R k) :
    evPoly (fun i => (x i : ℂ)) r =
      ((MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) r) : ℝ) : ℂ) := by
  rw [MvPolynomial.eval_map, ← Complex.ofRealHom_eq_coe, MvPolynomial.eval₂_comp_left, evPoly,
    MvPolynomial.coe_eval₂Hom]
  congr 1

/-- **R4a.** Finitely many nonzero integer polynomials have a common real non-zero. -/
theorem exists_real_avoid (D : List (R k)) (hD : ∀ d ∈ D, d ≠ 0) :
    ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ ∀ d ∈ D, evPoly a₀ d ≠ 0 := by
  classical
  let P : MvPolynomial (Fin (k + 1)) ℝ := (D.map (MvPolynomial.map (Int.castRingHom ℝ))).prod
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin (k + 1)) (Int.castRingHom ℝ)) :=
    MvPolynomial.map_injective _ Int.cast_injective
  have hP : P ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨d, hd, e⟩ := List.mem_map.1 h0
    exact hD d hd (hinj (e.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ : ∃ x : Fin (k + 1) → ℝ, MvPolynomial.eval x P ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  refine ⟨fun i => (x i : ℂ), fun i => Complex.ofReal_im _, fun d hd => ?_⟩
  rw [evPoly_ofReal, Complex.ofReal_ne_zero]
  intro h0
  apply hx
  rw [map_list_prod, List.prod_eq_zero_iff]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, h0⟩

/-- **R4, non-vacuity of LOC-R (all hypotheses).** For a checked certificate with a `D` accepted by
`checkDAll` (so no factor of `D` is zero): there is a real `a₀` outside `D`'s zeros, and every nonempty
open interval contains a nonempty open interval `J` with generators realizing the tower at `a₀` at
each point of `J` (coherently) and a function `Fc`, analytic on `J`, whose germs are the specialized
integrand: every hypothesis of `loc_real` holds. -/
theorem loc_real_nonvacuous {D : List (R k)} (hD0 : ∀ d ∈ D, d ≠ 0) (T : TowerK (FQ k) n)
    {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (hDc : DAll D T f c) :
    ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ (∀ d ∈ D, evPoly a₀ d ≠ 0) ∧
      ∀ a b : ℝ, a < b → ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧
        ∃ (g : ∀ s : ℝ, s ∈ Set.Ioo l u → Fin (n + 1) → M (s : ℂ))
          (_ : ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T (g s hs))
          (_ : ∀ i, CohF (Set.Ioo l u) fun s hs => g s hs i)
          (Fc : ℂ → ℂ) (hF : ∀ s ∈ Set.Ioo l u, AnalyticAt ℂ Fc s),
          ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u),
            (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt := by
  obtain ⟨a₀, hre, hD⟩ := exists_real_avoid D hD0
  exact ⟨a₀, hre, hD, fun a b hab => loc_real_nonvacuous_at hD T c hDc a b hab⟩

/-- The same from the checker: `checkDAll`'s witness gives `D` with no zero factor. -/
theorem loc_real_nonvacuous_of_check (w : DWit k) (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (h : checkDAll w T f c = true) :
    ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ (∀ d ∈ w.DR, evPoly a₀ d ≠ 0) ∧
      ∀ a b : ℝ, a < b → ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧
        ∃ (g : ∀ s : ℝ, s ∈ Set.Ioo l u → Fin (n + 1) → M (s : ℂ))
          (_ : ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T (g s hs))
          (_ : ∀ i, CohF (Set.Ioo l u) fun s hs => g s hs i)
          (Fc : ℂ → ℂ) (hF : ∀ s ∈ Set.Ioo l u, AnalyticAt ℂ Fc s),
          ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u),
            (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt := by
  obtain ⟨hDc, hnz⟩ := checkDAll_sound w T c h
  refine loc_real_nonvacuous (fun d hd => ?_) T c hDc
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
  exact hnz d' hd'

end R4

end Risch.Loc

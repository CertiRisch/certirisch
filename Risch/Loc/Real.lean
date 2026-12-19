import Risch.Loc.Excl
import Risch.Analytic.Coverage3c

/-!
# Localization route, layer R: the real reading on an interval (draft)

* R2: coherence of the specialized values along an interval, from coherent generators (`LC`,
  `lc_frac`, `lc_specT`, `cohF_specT`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology

noncomputable section

namespace Risch.Loc
open Risch Risch.FF Risch.Analytic Risch.S2 Polynomial
open Risch.Analytic.A6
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

end Risch.Loc

import Risch.Analytic.Antideriv
import Risch.Tower.Uniqueness
import Risch.Build.EndToEnd

/-!
# ADR 0049 (stage A6a): gluing the run's per-point maps on real intervals

Signed off by the lead (2026-11-21) as draft v2 (`notes/decisions/0049-analytic-a6a.md`); the body
below is the signed-off draft's. Definitions for sign-off: D-C `CohF`, D-Π `periods`. Tests:
`Test/Adr49.lean`, `Test/Kernel/Adr49Atan.lean`, `Test/Kernel/Adr49K1.lean`; statement check
`Test/Adr49Statements.lean` (`scripts/test_adr49_statements.py`).

From ADR 0042 (A5a), whose excluded points, their discreteness, the existence of non-excluded
points (review M-1(c)) and branch independence (decision 5) are assigned to A6; and from the A6
scoping report (`~/scratch/a6-scope/REPORT.md`), whose `Glue.lean` prototype this extends.

* **D-C `CohF`** (coherence of a family of germs on a set `I ⊆ ℝ`): near each `r ∈ I`, the germs
  `p s` at the real points `s` are those of **one** function meromorphic at `r`.
* **A6-G** `coherent_of_gens`; **A6-G′** `run_gens`, `run_coherent`: the run's maps, one per point
  of an open `I` where ADR 0026's conditions hold, read every tower element coherently.
* **A6-Z** `branch_codiscrete`; `run_branches_codiscrete`: the branch layer's excluded points (no
  local logarithm of a log argument or a root-sum term) form a discrete set in `I`.
* **A6-NV** `run_branches_exist`, `integral_germ_real_nonvacuous`: every `integral` answer with a
  real point where ADR 0026's conditions hold has a punctured neighbourhood of it at **every**
  point of which every hypothesis of A5a-R holds, branches included, and its whole conclusion.
* **A6-B** `antiGerm_sub_mem_periods`: two branch choices give antiderivative germs differing by a
  constant in `2πi·(Σ ℤ·cᵢ + Σ ℤ·α)`; `sub_antiGerm_const`: any germ with the same derivative
  differs from the certificate's by a constant.
* **A6-C** `integrateC_hasDerivAt_all`: `integrateC`'s `integral` answer gives `G′ = e` at every
  real point where `e`'s and `G`'s conditions hold, not only on the certified interval.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic.A6

open Risch Risch.Analytic Risch.Build Risch.Interval Risch.M2I Risch.Trig
open scoped Differential

/-! ## Helpers on germs at real points -/

/-- The inverse of a meromorphic germ is the germ of the pointwise inverse (the library's
`mk_inv` needs analytic and nonzero). -/
theorem mk_inv' {z₀ : ℂ} {A : ℂ → ℂ} (h : MeromorphicAt A z₀) :
    (mk z₀ A h)⁻¹ = mk z₀ A⁻¹ h.inv := by
  rcases h.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · have e1 : mk z₀ A h = 0 := by
      show mk z₀ A h = mk z₀ (fun _ => 0) (MeromorphicAt.const 0 z₀)
      exact (mk_eq_mk z₀ _ _).2 h0
    have e2 : mk z₀ A⁻¹ h.inv = 0 := by
      show mk z₀ A⁻¹ h.inv = mk z₀ (fun _ => 0) (MeromorphicAt.const 0 z₀)
      refine (mk_eq_mk z₀ _ _).2 ?_
      filter_upwards [h0] with z hz
      simp [hz]
    rw [e1, e2, inv_zero]
  · apply inv_eq_of_mul_eq_one_right
    rw [mk_mul, mk_one, mk_eq_mk]
    filter_upwards [hne] with z hz
    simp [hz]

/-- The real punctured neighbourhood maps into the complex one. -/
theorem tendsto_ofReal_punct (r : ℝ) :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] r) (𝓝[≠] (r : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Complex.continuous_ofReal.tendsto r).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with s hs
        exact fun h => hs (Complex.ofReal_injective h))

/-! ## D-C: coherent families of germs -/

/-- **D-C (for sign-off; v2).** A family of germs `p s hs ∈ M s`, one at each real point `s` of
`I`, is **coherent on `I`** if near each `r ∈ I` the germs `p s` (`s ∈ I` near `r`, **`r` itself
included**) are those of **one** function `A`. That `A` is meromorphic at `r` follows (take
`s = r`); v1 stated it as a separate conjunct (review L-1). The full neighbourhood `𝓝 r`, not
`𝓝[≠] r`, is what makes the germ at `r` itself the glued function's (review M-1: the punctured
form accepts an isolated wrong germ, `not_coh_iso`). -/
def CohF (I : Set ℝ) (p : ∀ s : ℝ, s ∈ I → M (s : ℂ)) : Prop :=
  ∀ r (_ : r ∈ I), ∃ A : ℂ → ℂ,
    ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A s, p s hs = mk (s : ℂ) A h

section CohF

variable {I : Set ℝ}

theorem CohF.const (c : ℂ) : CohF I fun s _ => algebraMap ℂ (M (s : ℂ)) c :=
  fun _ _ => ⟨fun _ => c, Eventually.of_forall fun _ _ => ⟨MeromorphicAt.const c _, rfl⟩⟩

theorem CohF.add {p q : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) (hq : CohF I q) :
    CohF I fun s hs => p s hs + q s hs := fun r hr => by
  obtain ⟨A, eA⟩ := hp r hr
  obtain ⟨B, eB⟩ := hq r hr
  refine ⟨A + B, ?_⟩
  filter_upwards [eA, eB] with s e1 e2 hs
  obtain ⟨h1, e1⟩ := e1 hs
  obtain ⟨h2, e2⟩ := e2 hs
  exact ⟨h1.add h2, by rw [e1, e2, mk_add]⟩

theorem CohF.mul {p q : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) (hq : CohF I q) :
    CohF I fun s hs => p s hs * q s hs := fun r hr => by
  obtain ⟨A, eA⟩ := hp r hr
  obtain ⟨B, eB⟩ := hq r hr
  refine ⟨A * B, ?_⟩
  filter_upwards [eA, eB] with s e1 e2 hs
  obtain ⟨h1, e1⟩ := e1 hs
  obtain ⟨h2, e2⟩ := e2 hs
  exact ⟨h1.mul h2, by rw [e1, e2, mk_mul]⟩

theorem CohF.neg {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) :
    CohF I fun s hs => -p s hs := fun r hr => by
  obtain ⟨A, eA⟩ := hp r hr
  refine ⟨-A, ?_⟩
  filter_upwards [eA] with s e1 hs
  obtain ⟨h1, e1⟩ := e1 hs
  exact ⟨h1.neg, by rw [e1, mk_neg]⟩

theorem CohF.inv {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) :
    CohF I fun s hs => (p s hs)⁻¹ := fun r hr => by
  obtain ⟨A, eA⟩ := hp r hr
  refine ⟨A⁻¹, ?_⟩
  filter_upwards [eA] with s e1 hs
  obtain ⟨h1, e1⟩ := e1 hs
  exact ⟨h1.inv, by rw [e1, mk_inv']⟩

theorem CohF.pow {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) (k : ℕ) :
    CohF I fun s hs => p s hs ^ k := by
  induction k with
  | zero =>
    have := CohF.const (I := I) 1
    simp only [map_one] at this
    simpa only [pow_zero] using this
  | succ k ih => simpa only [pow_succ] using ih.mul hp

theorem CohF.sum {ι : Type*} (t : Finset ι) {p : ι → ∀ s : ℝ, s ∈ I → M (s : ℂ)}
    (hp : ∀ i ∈ t, CohF I (p i)) : CohF I fun s hs => ∑ i ∈ t, p i s hs := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := CohF.const (I := I) 0
    simp only [map_zero] at this
    simpa only [Finset.sum_empty] using this
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self a t)).add (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

end CohF

/-! ## A6-G: coherence from the generators -/

section Family

variable {n : ℕ} (I : Set ℝ) (φ : ∀ s : ℝ, s ∈ I → (Lvl n →+* M (s : ℂ)))

/-- The coherent elements of the tower form a subfield. -/
def cohSub : Subfield (Lvl n) where
  carrier := {a | CohF I fun s hs => φ s hs a}
  zero_mem' := by
    have := CohF.const (I := I) 0
    simp only [map_zero] at this
    simpa only [Set.mem_ofPred_eq, map_zero] using this
  one_mem' := by
    have := CohF.const (I := I) 1
    simp only [map_one] at this
    simpa only [Set.mem_ofPred_eq, map_one] using this
  add_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_add] using CohF.add ha hb
  mul_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_mul] using CohF.mul ha hb
  neg_mem' := fun {a} ha => by simpa only [Set.mem_ofPred_eq, map_neg] using CohF.neg ha
  inv_mem' := fun a ha => by simpa only [Set.mem_ofPred_eq, map_inv₀] using CohF.inv ha

/-- **A6-G.** If every generator `x, t₁, …, tₙ` is read at every `s ∈ I` as the germ of a fixed
function `g i` analytic there, every element of the tower is read coherently on `I` (open). -/
theorem coherent_of_gens (g : Fin (n + 1) → ℂ → ℂ)
    (hg : ∀ i s (hs : s ∈ I), ∃ h : AnalyticAt ℂ (g i) s,
      φ s hs (Lvl.gens n i) = mk (s : ℂ) (g i) h.meromorphicAt)
    (a : Lvl n) : CohF I fun s hs => φ s hs a := by
  refine Lvl.mem_of_gens (cohSub I φ) (fun i r hr => ?_) a
  refine ⟨g i, Eventually.of_forall fun s hs => ?_⟩
  obtain ⟨h, e⟩ := hg i s hs
  exact ⟨h.meromorphicAt, e⟩

/-- Root-sum terms of coherent maps are coherent: `S_rs(α)` read through `φ s` is a polynomial
in `α` with coherent coefficients. -/
theorem rootArg_coherent (hφ : ∀ a : Lvl n, CohF I fun s hs => φ s hs a) (rs : RootSumX n)
    (α : ℂ) : CohF I fun s hs => rootArg (s : ℂ) (φ s hs) rs α := by
  let P := CompPoly.CPolynomial.toPoly rs.S
  have hrw : ∀ s (hs : s ∈ I), rootArg (s : ℂ) (φ s hs) rs α =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        φ s hs (P.coeff i) * algebraMap ℂ (M (s : ℂ)) α ^ i := by
    intro s hs
    show (P.map (φ s hs)).eval _ = _
    rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp only [Polynomial.coeff_map]
  have := CohF.sum (I := I) (Finset.range (P.natDegree + 1))
    (p := fun i s hs => φ s hs (P.coeff i) * algebraMap ℂ (M (s : ℂ)) α ^ i)
    (fun i _ => (hφ _).mul ((CohF.const α).pow i))
  intro r hr
  obtain ⟨A, eA⟩ := this r hr
  refine ⟨A, ?_⟩
  filter_upwards [eA] with s e hs
  rw [hrw s hs]; exact e hs

end Family

/-! ## A6-Z: the excluded points are discrete -/

section Z

variable (I : Set ℝ)

/-- **A6-Z (eventual form).** A coherent family of germs, nonzero on the open `I`, has a local
logarithm (`branch_exists_iff`) at every real point of a punctured neighbourhood of each `r ∈ I`. -/
theorem branch_eventually {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hI : IsOpen I) (hp : CohF I p)
    (hne : ∀ s (hs : s ∈ I), p s hs ≠ 0) {r : ℝ} (hr : r ∈ I) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ hs : s ∈ I, ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = p s hs := by
  obtain ⟨A, eA⟩ := hp r hr
  obtain ⟨hA, -⟩ := eA.self_of_nhds hr
  have hI' : ∀ᶠ s : ℝ in 𝓝 r, s ∈ I := hI.mem_nhds hr
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · -- `A ≡ 0` near `r` would make `p s = 0` at points of `I`: impossible
    exfalso
    have h0' : ∀ᶠ z : ℂ in 𝓝 (r : ℂ), z ≠ (r : ℂ) → A z = 0 := eventually_nhdsWithin_iff.1 h0
    have hnear : ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 0 := by
      have h2 := (Complex.continuous_ofReal.tendsto r).eventually h0'.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with s hs hsr
      have hsr' : (s : ℂ) ≠ r := fun h => hsr (Complex.ofReal_injective h)
      filter_upwards [nhdsWithin_le_nhds hs, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hsr')]
        with w hw hwr
      exact hw hwr
    obtain ⟨s, ⟨e, hsI⟩, hz⟩ :=
      (((eA.and hI').filter_mono nhdsWithin_le_nhds).and hnear).exists
    obtain ⟨hm, e⟩ := e hsI
    apply hne s hsI
    rw [e]
    show mk (s : ℂ) A hm = mk (s : ℂ) (fun _ => 0) (MeromorphicAt.const 0 _)
    exact (mk_eq_mk _ _ _).2 hz
  · have h2 := (tendsto_ofReal_punct r).eventually (h1.and hA.eventually_analyticAt)
    filter_upwards [h2, nhdsWithin_le_nhds eA] with s ⟨hnz, han⟩ e hs
    obtain ⟨hm, e⟩ := e hs
    refine (branch_exists_iff (s : ℂ) (p s hs)).2 ⟨A, han, hnz, ?_⟩
    rw [e]

/-- **A6-Z.** The points of `I` where a coherent, nonzero family has a local logarithm form a
set in `codiscreteWithin I`: the excluded points are discrete (and closed) in `I`. -/
theorem branch_codiscrete {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hI : IsOpen I) (hp : CohF I p)
    (hne : ∀ s (hs : s ∈ I), p s hs ≠ 0) :
    {s : ℝ | ∀ hs : s ∈ I, ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = p s hs} ∈
      codiscreteWithin I := by
  rw [mem_codiscreteWithin]
  intro r hr
  rw [Filter.disjoint_principal_right]
  filter_upwards [branch_eventually I hI hp hne hr] with s hs
  exact fun h => h.2 hs

end Z

/-! ## The run's own maps -/

/-- A subterm of `e`, at a real `r` with ADR 0026's conditions, is read in `cSDom r` as the germ
of the one function `cval (toK s)` (the same for every `r`). -/
theorem sub_eval_real (e : Expr) (r : ℝ) (hloc : ∀ s ∈ e.subterms, RealLocal r s) (s : Expr)
    (hs : s ∈ e.subterms) : ∃ hA : AnalyticAt ℂ (cval (toK s)) r,
      s.eval (cSDom r).toExpLog (X (r : ℂ)) = mk (r : ℂ) (cval (toK s)) hA.meromorphicAt := by
  have hloc' := realLocal_sub hloc hs
  obtain ⟨hL, hnz, hexp, hlogA⟩ := real_principal_hyps r s hloc'
  obtain ⟨-, hF, hev⟩ := kbridge (r : ℂ) Lprin (cSDom r) (toK s) hL hnz hexp hlogA
  have he : cvalL Lprin (toK s) = cval (toK s) := cvalL_Lprin _
  revert hF hev; rw [he]; intro hF hev
  exact ⟨hF, by rw [← toK_eval (σZ (r : ℂ)), hev]⟩

/-- **A6-G′ (the run's generator functions).** For an `ok` representation there are fixed
functions `g i` such that at **every** real `r` with ADR 0026's conditions and for **every** map
`φ` with `IsRep` in `cSDom r`, `φ` reads generator `i` as the germ of `g i`, analytic at `r`
(`g 0 = id`; for `i ≠ 0`, `g i = cval (toK sub)` for the subterm whose visited value is `tᵢ`,
`GenInv`). Since a ring hom out of `Lvl n` is fixed by its values on the generators
(`ringHom_eq_of_adjoin`, `Lvl.adjoin_gens`), the `IsRep` map at `r` is unique. -/
theorem run_gens (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) :
    ∃ g : Fin (o.n + 1) → ℂ → ℂ, ∀ i (r : ℝ), (∀ cd ∈ e.conditions, cd.RealHoldsAt r) →
      ∀ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ →
        ∃ hA : AnalyticAt ℂ (g i) r, φ (Lvl.gens o.n i) = mk (r : ℂ) (g i) hA.meromorphicAt := by
  obtain ⟨s, hw, -, -, v, -, rfl⟩ := repOf_ok h
  have hgi : GenInv s := walk_induction' GenInv GenInv.init (fun _ _ _ _ hv h => h.visit hv) hw
  have hpos : PosInv e.subterms s :=
    walk_induction' (PosInv e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
      (fun _ _ _ hn hv h => h.visit hn hv) hw
  classical
  let p : Fin (s.n + 1) → ℕ := fun i => if hi : i = 0 then 0 else (hgi i hi).choose
  refine ⟨fun i => if i = 0 then id else cval (toK (e.subterms.getD (p i) .x)), ?_⟩
  intro i r hcond φ hφ
  have hloc := realLocal_of_conditions r hcond
  by_cases hi : i = 0
  · subst hi
    refine ⟨by simpa using analyticAt_id, ?_⟩
    simp only [ite_true]
    rw [Lvl.gens_zero]; exact hφ.2.1
  · simp only [hi, ite_false]
    have hp : (p i, Lvl.gens s.n i) ∈ s.val := by
      simp only [p, hi, dite_false]; exact (hgi i hi).choose_spec
    have hlt : p i < e.subterms.length := hpos.2 _ (List.mem_map.mpr ⟨_, hp, rfl⟩)
    have hmem : e.subterms.getD (p i) .x ∈ e.subterms := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨hA, ev⟩ := sub_eval_real e r hloc _ hmem
    exact ⟨hA, (hφ.2.2 _ hp).trans ev⟩

/-- **A6-G′.** Any family of the run's maps on an open `I` where ADR 0026's conditions hold (one
map at each `s ∈ I`, `IsRep` in `cSDom s`) reads every tower element coherently on `I`. -/
theorem run_coherent (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (I : Set ℝ) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (a : Lvl o.n) : CohF I fun s hs => φ s hs a := by
  obtain ⟨g, hg⟩ := run_gens e rc o h
  exact coherent_of_gens I φ g (fun i s hs => hg i s (hcond s hs) (φ s hs) (hφ s hs)) a

/-- **A6-Z for the run.** For a checked certificate, an open `I` with ADR 0026's conditions
throughout, and any family of the run's maps on `I`: for every log argument and every root-sum
term, the points of `I` where it has a local logarithm form a set in `codiscreteWithin I`. -/
theorem run_branches_codiscrete (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (I : Set ℝ) (hI : IsOpen I) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) :
    (∀ cu ∈ c.logs, {s : ℝ | ∀ hs : s ∈ I,
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2} ∈ codiscreteWithin I) ∧
    (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, {s : ℝ | ∀ hs : s ∈ I,
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α} ∈
          codiscreteWithin I) := by
  have hcoh := run_coherent e rc o h I hcond φ hφ
  refine ⟨fun cu hcu => branch_codiscrete I hI (hcoh cu.2)
      (fun s hs => logArg_ne_zero c hc (φ s hs) cu hcu), fun rs hrs α hα => ?_⟩
  exact branch_codiscrete I hI (rootArg_coherent I φ hcoh rs α)
    (fun s hs => rootArg_ne_zero (s : ℂ) c hc (φ s hs) rs hrs α hα)

/-! ## A6-NV: non-excluded points exist -/

/-- **A6-NV (on an open set).** With the hypotheses of `run_branches_codiscrete`, every `r ∈ I`
has, in each of its punctured neighbourhoods, points `s ∈ I` where **every** log argument and
every root-sum term has a local logarithm: there `LogBranches` and `RootBranches` are met. -/
theorem run_branches_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (I : Set ℝ) (hI : IsOpen I) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    {r : ℝ} (hr : r ∈ I) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, ∃ hs : s ∈ I,
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) (φ s hs) c ℓ ∧ RootBranches (s : ℂ) (φ s hs) c ρ := by
  have hcoh := run_coherent e rc o h I hcond φ hφ
  have hlog : ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ cu ∈ c.logs, ∀ hs : s ∈ I,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2 :=
    (eventually_all_finite c.logs.finite_toSet).2 fun cu hcu =>
      branch_eventually I hI (hcoh cu.2) (fun s hs => logArg_ne_zero c hc (φ s hs) cu hcu) hr
  have hroot : ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ hs : s ∈ I,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α :=
    (eventually_all_finite c.roots.finite_toSet).2 fun rs hrs =>
      (eventually_all_finite (rootsC rs).finite_toSet).2 fun α hα =>
        branch_eventually I hI (rootArg_coherent I φ hcoh rs α)
          (fun s hs => rootArg_ne_zero (s : ℂ) c hc (φ s hs) rs hrs α hα) hr
  filter_upwards [hlog, hroot,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hI.mem_nhds hr : ∀ᶠ s in 𝓝 r, s ∈ I)]
    with s hl hrt hs
  classical
  refine ⟨hs, fun u => if hu : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs u then hu.choose
      else 0,
    fun rs α => if hra : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α then
      hra.choose else 0,
    fun cu hcu => ?_, fun rs hrs α hα => ?_⟩
  · have hu := hl cu hcu hs
    dsimp only
    split_ifs
    exact hu.choose_spec
  · have hu := hrt rs hrs α hα hs
    dsimp only
    split_ifs
    exact hu.choose_spec

/-! ## A6-NV for the answer: from a single point -/

theorem subterms_child {e s a : Expr} (hs : s ∈ e.subterms) (ha : a ∈ s.children) :
    a ∈ e.subterms :=
  Expr.mem_subterms.2 (Expr.allSub_trans (Expr.child_mem_allSub ha) (Expr.mem_subterms.1 hs))

/-- The argument of a condition of `e` is a subterm of `e`, and the condition is one of three
shapes. -/
theorem cond_shape {e : Expr} {cd : Expr.Cond} (hcd : cd ∈ e.conditions) :
    ∃ a ∈ e.subterms, cd = .nonzero a ∨ cd = .logArg a ∨ cd = .expArg a := by
  rw [Expr.conditions_eq, List.mem_filterMap] at hcd
  obtain ⟨s, hs, hsc⟩ := hcd
  match s, hsc with
  | .inv a, hsc =>
    exact ⟨a, subterms_child hs (List.mem_singleton_self a), .inl (Option.some.inj hsc).symm⟩
  | .zpow a k, hsc =>
    refine ⟨a, subterms_child hs (List.mem_singleton_self a), .inl ?_⟩
    have h' : (if k < 0 then some (Expr.Cond.nonzero a) else none) = some cd := hsc
    split_ifs at h'
    exact (Option.some.inj h').symm
  | .exp a, hsc =>
    exact ⟨a, subterms_child hs (List.mem_singleton_self a), .inr (.inr (Option.some.inj hsc).symm)⟩
  | .log a, hsc =>
    exact ⟨a, subterms_child hs (List.mem_singleton_self a), .inr (.inl (Option.some.inj hsc).symm)⟩

/-- ADR 0026's conditions at a real `r` hold at every real point near `r`. -/
theorem conditions_eventually (e : Expr) {r : ℝ} (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    ∀ᶠ t : ℝ in 𝓝 r, ∀ cd ∈ e.conditions, cd.RealHoldsAt t := by
  have hloc := realLocal_of_conditions r hcond
  have hcont : ∀ a ∈ e.subterms, ContinuousAt (fun t => realValAt t a) r := by
    intro a ha
    obtain ⟨han, hev⟩ := cval_toK_real r a (realLocal_sub hloc ha)
    have h1 : ContinuousAt (fun t : ℝ => (cval (toK a) (t : ℂ)).re) r :=
      Complex.continuous_re.continuousAt.comp
        (han.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    refine h1.congr ?_
    filter_upwards [hev] with t ht
    rw [ht, Complex.ofReal_re]
  refine (eventually_all_finite e.conditions.finite_toSet).2 fun cd hcd => ?_
  have hr := hcond cd hcd
  obtain ⟨a, ha, h | h | h⟩ := cond_shape hcd <;> subst h
  · exact (hcont a ha).eventually_ne hr
  · exact (hcont a ha).eventually (lt_mem_nhds hr)
  · exact Eventually.of_forall fun _ => trivial


/-- **A6-NV (the answer).** If `integrateExpr e` answers `integral` and ADR 0026's conditions hold
at a real `r`, then at **every** real point `s ≠ r` of a punctured neighbourhood of `r`, **every**
hypothesis of A5a-R holds (the conditions, the run's map `φ` in `cSDom s`, branches `ℓ`, `ρ`
meeting `LogBranches` and `RootBranches`), and so does its whole conclusion: the antiderivative
germ has derivative the germ of `cval (toK e)`, which is the real integrand `t ↦ realValAt t e`
on `ℝ` near `s` (v2, review L-5). This is ADR 0042's M-1(c): non-excluded points exist for each answer with a real
point where ADR 0026's conditions hold. -/
theorem integral_germ_real_nonvacuous (e : Expr) (rc : RepCert) (o : RepOut)
    (h : repOf e rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) {r : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, (∀ cd ∈ e.conditions, cd.RealHoldsAt s) ∧
      ∃ φ : Lvl o.n →+* M (s : ℂ),
        IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
        φ o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) ∧
        ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
          LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧
          ∃ hF : AnalyticAt ℂ (cval (toK e)) s,
            (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK e)) hF.meromorphicAt ∧
            ∀ᶠ t : ℝ in 𝓝 s, cval (toK e) t = (realValAt t e : ℂ) := by
  let I : Set ℝ := interior {t | ∀ cd ∈ e.conditions, cd.RealHoldsAt t}
  have hI : IsOpen I := isOpen_interior
  have hrI : r ∈ I := mem_interior_iff_mem_nhds.2 (conditions_eventually e hcond)
  have hcI : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => interior_subset hs
  have hex : ∀ s (hs : s ∈ I), ∃ φ : Lvl o.n →+* M (s : ℂ),
      IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
        φ o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) :=
    fun s hs => (integral_germ_real e rc o h c hc hr s (hcI s hs)).2.1
  let φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)) := fun s hs => (hex s hs).choose
  have hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs) :=
    fun s hs => (hex s hs).choose_spec.1
  filter_upwards [run_branches_exist e rc o h c hc I hI hcI φ hφ hrI] with s ⟨hs, ℓ, ρ, hℓ, hρ⟩
  have htop := (hex s hs).choose_spec.2
  obtain ⟨hF, hg, hreal⟩ := (integral_germ_real e rc o h c hc hr s (hcI s hs)).2.2 (φ s hs)
    (hφ s hs) htop ℓ ρ hℓ hρ
  exact ⟨hcI s hs, φ s hs, hφ s hs, htop, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩

/-! ## A6-B: branch independence at a point -/

section Branch

variable (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n}

/-- **D-Π (for sign-off).** The periods of a certificate: the additive subgroup of `ℂ` generated by
`2πi·cᵢ` for its log terms and `2πi·α` for the roots `α` of its root sums.

**An upper bound, exact for distinct arguments** (review L-3). Branches are keyed by argument
(`LogBranches`, `RootBranches`), so log terms with the same argument `u` change together, and the
differences actually reached are `2πik·Σ_{cu.2 = u} cu.1`. When the arguments (and the `(rs, α)`
pairs) are distinct, every element of `periods c` is reached; when a certificate repeats one, it is
larger (for `log x − log x`, every two choices give equal germs while `periods = 2πiℤ`). To be
tightened (generators per distinct argument) before A6c, whose jump statements use this lattice. -/
def periods (c : TowerIntegralCert T f) : AddSubgroup ℂ :=
  AddSubgroup.closure ({p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ)} ∪
    {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = 2 * Real.pi * Complex.I * α})

/-- Two local logarithms of one germ differ by `2πik`. -/
theorem log_sub_log {a b : M z₀} (ha : a ∈ AnG z₀) (hb : b ∈ AnG z₀)
    (h : expAn z₀ a = expAn z₀ b) :
    ∃ k : ℤ, a - b = algebraMap ℂ (M z₀) (k * (2 * Real.pi * Complex.I)) := by
  have hab : a - b ∈ AnG z₀ := (anSub z₀).sub_mem ha hb
  have h1 : expAn z₀ (a - b) * expAn z₀ b = expAn z₀ b := by
    rw [← expAn_add hab hb, sub_add_cancel, h]
  have h2 : expAn z₀ (a - b) = 1 :=
    mul_eq_right₀ (expAn_ne_zero hb) |>.1 h1
  exact (expAn_eq_one_iff z₀ hab).1 h2

/-- **A6-B (branch independence at a point).** For the same map `φ`, two choices of branches give
antiderivative germs that differ by a constant in the certificate's periods: changing a branch of
`log uᵢ` changes the germ by `2πik·cᵢ`, of `log S(α)` by `2πik·α`. -/
theorem antiGerm_sub_mem_periods (c : TowerIntegralCert T f) (φ : Lvl n →+* M z₀)
    (ℓ ℓ' : Lvl n → M z₀) (ρ ρ' : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hℓ' : LogBranches z₀ φ c ℓ')
    (hρ : RootBranches z₀ φ c ρ) (hρ' : RootBranches z₀ φ c ρ') :
    ∃ p ∈ periods c, antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ c ℓ' ρ' = algebraMap ℂ (M z₀) p := by
  let K : AddSubgroup (M z₀) := (periods c).map (algebraMap ℂ (M z₀)).toAddMonoidHom
  suffices H : antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ c ℓ' ρ' ∈ K by
    obtain ⟨p, hp, e⟩ := AddSubgroup.mem_map.1 H
    exact ⟨p, hp, e.symm⟩
  have gen : ∀ (k : ℤ) (g : ℂ), g ∈ periods c →
      algebraMap ℂ (M z₀) (k * g) ∈ K := fun k g hg =>
    AddSubgroup.mem_map.2 ⟨k * g, by rw [← zsmul_eq_mul]; exact (periods c).zsmul_mem hg k, rfl⟩
  -- the log part
  have hlogs : ∀ L : List (ℚ × Lvl n), (∀ cu ∈ L, cu ∈ c.logs) →
      (L.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum -
        (L.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ' cu.2).sum ∈ K := by
    intro L hL
    induction L with
    | nil => simp
    | cons cu L ih =>
      have hcu := hL cu List.mem_cons_self
      obtain ⟨k, hk⟩ := log_sub_log z₀ (hℓ cu hcu).1 (hℓ' cu hcu).1
        ((hℓ cu hcu).2.trans (hℓ' cu hcu).2.symm)
      have e1 : ((cu.1 : ℚ) : M z₀) * ℓ cu.2 - ((cu.1 : ℚ) : M z₀) * ℓ' cu.2 =
          algebraMap ℂ (M z₀) (k * (2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ))) := by
        rw [← mul_sub, hk, ← map_ratCast (algebraMap ℂ (M z₀)), ← map_mul]; ring_nf
      have hmem : algebraMap ℂ (M z₀) (k * (2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ))) ∈ K :=
        gen k _ (AddSubgroup.subset_closure (.inl ⟨cu, hcu, rfl⟩))
      have := K.add_mem hmem (ih fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      rw [← e1] at this
      convert this using 1; ring
  -- the root-sum part
  have hroots : ∀ R : List (RootSumX n), (∀ rs ∈ R, rs ∈ c.roots) →
      (R.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum -
        (R.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ' rs α).sum ∈ K := by
    intro R hR
    induction R with
    | nil => simp
    | cons rs R ih =>
      have hrs := hR rs List.mem_cons_self
      have hone : ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α -
          ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ' rs α ∈ K := by
        rw [← Finset.sum_sub_distrib]
        refine K.sum_mem fun α hα => ?_
        obtain ⟨k, hk⟩ := log_sub_log z₀ (hρ rs hrs α hα).1 (hρ' rs hrs α hα).1
          ((hρ rs hrs α hα).2.trans (hρ' rs hrs α hα).2.symm)
        rw [← mul_sub, hk, ← map_mul]
        have := gen k _ (AddSubgroup.subset_closure (.inr ⟨rs, hrs, α, hα, rfl⟩))
        convert this using 2; ring
      have := K.add_mem hone (ih fun x hx => hR x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      convert this using 1; ring
  have := K.add_mem (hlogs c.logs fun _ h => h) (hroots c.roots fun _ h => h)
  simp only [antiGerm]
  convert this using 1; ring

/-- Any germ with the certificate's derivative differs from its antiderivative germ by a
constant (the germ field's constants are `ℂ`, ADR 0037's `constants`). -/
theorem sub_antiGerm_const (c : TowerIntegralCert T f) (φ : Lvl n →+* M z₀)
    (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀) (g : M z₀)
    (hg : g′ = (antiGerm z₀ φ c ℓ ρ)′) :
    ∃ C : ℂ, g = antiGerm z₀ φ c ℓ ρ + algebraMap ℂ (M z₀) C := by
  obtain ⟨C, hC⟩ := constants z₀ (g - antiGerm z₀ φ c ℓ ρ) (by rw [map_sub, hg, sub_self])
  exact ⟨C, by rw [hC, add_sub_cancel]⟩

end Branch

/-! ## A6-C: `integrateC`'s answer at every point where the conditions hold -/

open Risch.Const in
/-- **A6-C.** If `integrateC` answers `integral`, then at **every** real `r` where ADR 0026's real
readings of `e`'s and `G`'s conditions hold (not only within `2^{-p}` of the sample point, as
A2-H), the real reading of `G` has derivative the real reading of `e`. -/
theorem integrateC_hasDerivAt_all (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam}
    {p : ℕ} {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) (r : ℝ)
    (hr : ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r) :
    HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  refine hasDerivAt_of_formal r e G (fun L _ _ _ S X hX he hG => ?_) hr
  have h := integrateC_sound e G x₀ S X hX he
  rw [hint] at h
  have hc := (Expr.defined_iff_conditions S X G).mp hG
  exact h (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)
    (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)

end Risch.Analytic.A6

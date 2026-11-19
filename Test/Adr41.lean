import Risch.Analytic.Branch

/-! # ADR 0041 (stage A4): tests and sanity checks

ADR 0041's tests (signed off as draft v2, with v1.1 and v2's additions), ported unchanged:
`cvalL_principal`, `cSDom_E`, the negative controls `no_domain_iPi` and `negDom_not_real`,
`negF_half_sq`, the corpus links `eNeg_192` to `eNeg_211` with the `toTrig` `#guard`, v1.1's
`exists_domain_iff` controls, and v2's `γ ∈ ℤ` (`eNeg_one_toTrig`, by the kernel), `A ≡ −1` and
`ofClosure` checks. Also the mutation spec's test body (`notes/decisions/0041-mutants.json`). -/

noncomputable section

namespace Risch.Analytic.TestsA4

open Risch.Analytic Risch.Build Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## D-K sanity: `cval` is the principal choice of `cvalL` -/

/-- The principal branches: `log a ↦ Complex.log ∘ cval a`. -/
def Lprin : ExprK QI → ℂ → ℂ := fun a z => Complex.log (cval a z)

theorem cvalL_principal (e : ExprK QI) : cvalL Lprin e = cval e := by
  induction e with
  | x => rfl
  | cst c => rfl
  | add a b iha ihb => funext z; simp [cvalL, cval, iha, ihb]
  | mul a b iha ihb => funext z; simp [cvalL, cval, iha, ihb]
  | neg a ih => funext z; simp [cvalL, cval, ih]
  | inv a ih => funext z; simp [cvalL, cval, ih]
  | zpow a k ih => funext z; simp [cvalL, cval, ih]
  | exp a ih => funext z; simp [cvalL, cval, ih]
  | log a _ => funext z; simp [cvalL, cval, Lprin]

/-! ## D-F sanity: ADR 0040's `cS r` is a domain with the same exponential -/

theorem cSDom_E (r : ℝ) (a : M (r : ℂ)) (ha : a ∈ Ac r) : (cSDom r).toExpLog.E a = (cS r).E a := by
  obtain ⟨f, hf, u, hu, hfu, rfl⟩ := ha
  show expAn _ _ = Ec r _
  rw [expAn_mk hf, Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩]

/-! ## Negative controls -/

/-- **Negative control 1 (the κ rule in germs):** no domain contains the constant `iπ` (so
`log(−1)` is defined under no choice of branch): it would contain `2πi`. -/
theorem no_domain_iPi (z₀ : ℂ) (D : ExpDomain z₀) :
    algebraMap ℂ (M z₀) (Real.pi * Complex.I) ∉ D.A := by
  intro h
  apply not_inj_twoPiI z₀ D.A _ D.inj
  have := D.A.zsmul_mem h 2
  rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M z₀)), ← map_mul] at this
  convert this using 2
  push_cast; ring

theorem logOneCos_analytic (r : ℝ) :
    AnalyticAt ℂ (fun z => Complex.log (1 + Complex.cos z ^ 2)) r :=
  (analyticAt_const.add (Complex.analyticAt_cos.fun_pow 2)).clog (one_add_cos_sq_slit r)

/-- **Negative control 2:** adding the real logarithm `log(1 + cos²)` to the negative-radicand domain
breaks injectivity (it would contain `ℓ − log(1 + cos²) = iπ`): no fixed domain containing the real
model hosts the four entries (ADR 0040 H-1). -/
theorem negDom_not_real (r : ℝ) (D : ExpDomain (r : ℂ))
    (h1 : mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt ∈ D.A)
    (h2 : mk (r : ℂ) (fun z => Complex.log (1 + Complex.cos z ^ 2))
      (logOneCos_analytic r).meromorphicAt ∈ D.A) : False := by
  apply no_domain_iPi (r : ℂ) D
  have hmem := D.A.sub_mem (D.A.zsmul_mem h1 2) h2
  have heq : (2 : ℤ) • mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt -
      mk (r : ℂ) (fun z => Complex.log (1 + Complex.cos z ^ 2))
        (logOneCos_analytic r).meromorphicAt =
      algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I) := by
    rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M (r : ℂ))), sub_eq_add_neg, mk_neg]
    show mk _ _ _ * mk _ _ _ + mk _ _ _ = mk _ _ _
    rw [mk_mul, mk_add, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [ellNeg]; ring
  rw [heq] at hmem
  exact hmem

/-! ## Honest controls -/

-- `toTrig` accepts the four entries (interpreted).
#guard (toTrig (eNeg (1/2))).isSome && (toTrig (eNeg (3/2))).isSome &&
  (toTrig (eNeg (-1/2))).isSome && (toTrig (eNeg (-3/2))).isSome

/-- The value at entry 192 is a branch of `√(−1 − cos² t)` on `ℝ`: its square is the radicand. -/
theorem negF_half_sq (t : ℝ) : negF (1/2) t ^ 2 = -1 - Complex.cos t ^ 2 := by
  have hne : (1 + Complex.cos (t : ℂ) ^ 2) ≠ 0 := Complex.slitPlane_ne_zero (one_add_cos_sq_slit t)
  rw [negF, ← Complex.exp_nat_mul, ellNeg]
  push_cast
  rw [show (2 : ℂ) * (1 / 2 * (Complex.log (1 + Complex.cos t ^ 2) + Real.pi * Complex.I)) =
    Complex.log (1 + Complex.cos t ^ 2) + Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_log hne, Complex.exp_pi_mul_I]
  ring

/-! ## The four entries are `Test/RouteNorm0{2,3}.lean`'s (helpers and entry lines copied verbatim;
`scripts/test_adr41_statements.py` checks the copy at build) -/

abbrev EK := Risch.M2I.ExprK Risch.Trig.QI
def xK : EK := .x
def iK : EK := .cst Risch.Trig.ι
def qK (r : ℚ) : EK := .cst ((r : ℚ) : Risch.Trig.QI)
def eK192 : EK := (.exp (.mul (qK (1/2)) (.log (.add (qK (-1)) (.neg (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2)))))))
def eK197 : EK := (.exp (.mul (qK (3/2)) (.log (.add (qK (-1)) (.neg (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2)))))))
def eK206 : EK := (.exp (.mul (qK (-1/2)) (.log (.add (qK (-1)) (.neg (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2)))))))
def eK211 : EK := (.exp (.mul (qK (-3/2)) (.log (.add (qK (-1)) (.neg (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2)))))))

theorem eNeg_192 : eNeg (1/2) = eK192 := rfl
theorem eNeg_197 : eNeg (3/2) = eK197 := rfl
theorem eNeg_206 : eNeg (-1/2) = eK206 := rfl
theorem eNeg_211 : eNeg (-3/2) = eK211 := rfl

/-! ### Addendum v1.1: `exists_domain_iff` on both sides -/

/-- **Positive control:** the four entries' generators meet the condition (from `negDom`). -/
theorem negGens_cond (r : ℝ) (n : ℤ)
    (h : algebraMap ℂ (M (r : ℂ)) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure (negGens r)) : n = 0 := by
  have hS : negGens r ⊆ AnG (r : ℂ) := by
    rintro _ (rfl | rfl)
    · exact ⟨_, iX_analytic r, rfl⟩
    · exact ⟨_, halfEll_analytic r, rfl⟩
  exact (exists_domain_iff (r : ℂ) (negGens r) hS).1
    ⟨negDom r, AddSubgroup.subset_closure⟩ n h

/-- **Negative control (the κ rule through the iff):** `{iπ}` fails the condition at `n = 1`
(`2πi = 2·iπ`), so no domain contains `iπ`, recovering `no_domain_iPi`. -/
theorem iPi_cond_fails (z₀ : ℂ) :
    ¬ ∃ D : ExpDomain z₀, ({algebraMap ℂ (M z₀) (Real.pi * Complex.I)} : Set (M z₀)) ⊆ D.A := by
  rw [exists_domain_iff z₀ _ (by
    rintro _ rfl; exact ⟨fun _ => Real.pi * Complex.I, analyticAt_const, rfl⟩)]
  intro h
  have h1 := h 1 (by
    have := (AddSubgroup.closure
      ({algebraMap ℂ (M z₀) (Real.pi * Complex.I)} : Set (M z₀))).zsmul_mem
      (AddSubgroup.subset_closure rfl) 2
    rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M z₀)), ← map_mul] at this
    convert this using 2
    push_cast; ring)
  exact one_ne_zero h1

/-- **`expAn`'s kernel, non-vacuity:** `2πi` is in it, `iπ` is not. -/
theorem expAn_kernel_controls (z₀ : ℂ) :
    expAn z₀ (algebraMap ℂ (M z₀) (2 * Real.pi * Complex.I)) = 1 ∧
      expAn z₀ (algebraMap ℂ (M z₀) (Real.pi * Complex.I)) ≠ 1 := by
  have hA : ∀ c : ℂ, algebraMap ℂ (M z₀) c ∈ AnG z₀ := fun c => ⟨fun _ => c, analyticAt_const, rfl⟩
  refine ⟨(expAn_eq_one_iff z₀ (hA _)).2 ⟨1, by simp⟩, fun h => ?_⟩
  obtain ⟨n, hn⟩ := (expAn_eq_one_iff z₀ (hA _)).1 h
  have hn' := (algebraMap ℂ (M z₀)).injective hn
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (1 : ℂ) = 2 * n := by
    apply mul_right_cancel₀ hpi
    linear_combination hn'
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-! ### v2 (the review of `08318b0b`): L-3's `γ ∈ ℤ` row, M-1's `A ≡ −1` record, L-4 -/

/-- **L-3: `γ ∈ ℤ`.** `toTrig` rejects `eNeg 1` and `eNeg (−1)` (`radNodeK?` takes no integer
exponent), so `routeTrig3` answers `noRoute` and `hv` is false for every producer. -/
theorem eNeg_one_toTrig : (toTrig (eNeg 1)).isNone = true := by decide +kernel

theorem eNeg_one_verdict (pr : Risch.Route.Producers) (pr2 : Risch.Route.Producers2) :
    (routeTrig3 pr pr2 (eNeg 1)).verdict = none := by
  have h : toTrig (eNeg 1) = none := Option.isNone_iff_eq_none.1 eNeg_one_toTrig
  unfold routeTrig3
  split
  · rfl
  · simp_all

#guard (toTrig (eNeg 1)).isNone && (toTrig (eNeg (-1))).isNone && (toTrig (eNeg 2)).isNone

/-- `cos` as the corpus writes it. -/
def cosK : ExprK QI :=
  .mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x)))) (.inv (.cst ((2 : ℚ) : QI)))

/-- **M-1's exclusion `A ≡ −1`:** `(−1)^{1/2}·cos x`. `toTrig` accepts it with radicand `aT = −1`,
so `e_t` contains `log(−1)`; `integrateExpr`'s answer on `e_t` is a report that does not route, so
the producers are never consulted (`Route/Run.lean` `routeExpr`, `Run2.lean`, `Run3.lean`: each
asks `routable` first) and `routeTrig3`'s verdict is `none` for every producer. -/
def eMinusOne : ExprK QI :=
  .mul (.exp (.mul (.cst ((1/2 : ℚ) : QI)) (.log (.cst ((-1 : ℚ) : QI))))) cosK

def pr0 : Risch.Route.Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Risch.Route.Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

#guard (match toTrig eMinusOne with
  | some p => decide (p.aT = (-1 : Risch.Lvl 0)) && !(Risch.Route.routable (integrateExpr p.et))
  | none => false)
#guard (routeTrig3 pr0 pr20 eMinusOne).verdict == none

/-- **L-4:** `negDom`'s generators through `ExpDomain.ofClosure` (the condition from `negGens_cond`). -/
theorem negDom_ofClosure (r : ℝ) :
    (ExpDomain.ofClosure (r : ℂ) (negGens r) (by
      rintro _ (rfl | rfl)
      · exact ⟨_, iX_analytic r, rfl⟩
      · exact ⟨_, halfEll_analytic r, rfl⟩) (negGens_cond r)).A = (negDom r).A := rfl

end Risch.Analytic.TestsA4

#print axioms Risch.Analytic.ExpDomain.toExpLog
#print axioms Risch.Analytic.kbridge
#print axioms Risch.Analytic.negDom_inj
#print axioms Risch.Analytic.eNeg_defined_eval
#print axioms Risch.Analytic.negRad_not_elementary
#print axioms Risch.Analytic.TestsA4.cvalL_principal
#print axioms Risch.Analytic.TestsA4.no_domain_iPi
#print axioms Risch.Analytic.TestsA4.negDom_not_real
#print axioms Risch.Analytic.TestsA4.eNeg_192
#print axioms Risch.Analytic.TestsA4.negF_half_sq
#print axioms Risch.Analytic.exists_domain_iff
#print axioms Risch.Analytic.TestsA4.negGens_cond
#print axioms Risch.Analytic.TestsA4.iPi_cond_fails
#print axioms Risch.Analytic.TestsA4.expAn_kernel_controls
#print axioms Risch.Analytic.TestsA4.eNeg_one_verdict
#print axioms Risch.Analytic.ExpDomain.ofClosure
#print axioms Risch.Analytic.negRad_not_elementary_branch

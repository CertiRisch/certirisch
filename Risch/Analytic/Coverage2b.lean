import Risch.Analytic.Coverage2

/-!
# ADR 0068, stage AC-2b: the routed algebraic `integral` answers as germs, form (a)

D-LF `logFormGerm` (signed off, ADR 0068 §10.7): a value germ plus logarithm germs read with chosen local
logarithms. AC-2b-L `logFormGerm_deriv`: with local logarithms of every log argument, it differentiates to
`logFormVal`. For each route, the statement AC-2b-k gives a realization of the routed problem in a differential field
embedded in `M z₀` (constructed by the route's soundness at the values field; for G0-F, whose meaning has no existence
clause, by its `exists_reads`), says that **the realization sends the integrand to `e`'s germ at `z₀`** (the lead's
condition, §10.7), and that the certificate's antiderivative germ has derivative `e`'s germ:
`g0_germ6`, `sub_germ6`, `g0f_germ6`, `g0k_germ6`, `sq_germ6`, `g0x_germ6`, `gc_germ6` (GI5b) and `gc5a_germ6` (GI5a).
The route value germs and log-argument lists (`certTerms`, `g0xValue`/`g0xTerms`, `gcTerms`, `g0kTerms`,
`sqValue`/`sqTerms`) fill the template's `valueGerm_k`/`logTerms_k`.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section
/-! ## AC-2b: the routed algebraic `integral` answers, form (a) -/

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.G0

section LogForm

variable {z₀ : ℂ}

/-- **D-LF.** A value germ plus logarithm germs: `V + Σ_{(c, u)} c·ℓ u`, read with chosen local logarithms `ℓ`. -/
def logFormGerm (V : M z₀) (terms : List (ℂ × M z₀)) (ℓ : M z₀ → M z₀) : M z₀ :=
  V + (terms.map fun cu => algebraMap ℂ (M z₀) cu.1 * ℓ cu.2).sum

/-- Local logarithms of every log argument of `terms`. -/
def LogBranchesK (terms : List (ℂ × M z₀)) (ℓ : M z₀ → M z₀) : Prop :=
  ∀ cu ∈ terms, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = cu.2

/-- The derivative a log form certifies: `V′ + Σ c·logDeriv u`. -/
def logFormVal (V : M z₀) (terms : List (ℂ × M z₀)) : M z₀ :=
  V′ + (terms.map fun cu => algebraMap ℂ (M z₀) cu.1 * Differential.logDeriv cu.2).sum

/-- **AC-2b-L.** With local logarithms of every log argument, the log form's germ differentiates to the value it
certifies. -/
theorem logFormGerm_deriv (V : M z₀) (terms : List (ℂ × M z₀)) (ℓ : M z₀ → M z₀) (hℓ : LogBranchesK terms ℓ) :
    (logFormGerm V terms ℓ)′ = logFormVal V terms := by
  rw [logFormGerm, logFormVal, map_add, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun cu hcu => ?_
  obtain ⟨hA, hE⟩ := hℓ cu hcu
  have hl := logDeriv_expAn z₀ hA
  rw [hE] at hl
  simp only [Function.comp_apply, Derivation.leibniz, smul_eq_mul, const_deriv, mul_zero, add_zero]
  rw [hl, mul_comm]

theorem logFormVal_append (V W : M z₀) (t₁ t₂ : List (ℂ × M z₀)) :
    logFormVal (V + W) (t₁ ++ t₂) = logFormVal V t₁ + logFormVal W t₂ := by
  simp only [logFormVal, map_add, List.map_append, List.sum_append]
  ring

/-- The certificate's log arguments along `ψ`: its log terms and its root-sum terms. -/
def certTerms {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* M z₀) (ic : TowerIntegralCert T g) :
    List (ℂ × M z₀) :=
  ic.logs.map (fun cu => (((cu.1 : ℚ) : ℂ), ψ cu.2)) ++
    ic.roots.flatMap fun rs => (rootsC rs).toList.map fun α => (α, rootArg z₀ ψ rs α)

/-- `certVal` is the log form of `(ψ v, certTerms)`. -/
theorem certVal_logForm {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* M z₀) (ic : TowerIntegralCert T g) :
    certVal ℂ ψ ic = logFormVal (ψ ic.v) (certTerms ψ ic) := by
  have h : certVal ℂ ψ ic = (ψ ic.v)′ +
      (ic.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * Differential.logDeriv (ψ cu.2)).sum +
      (ic.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M z₀) α * Differential.logDeriv (rootArg z₀ ψ rs α)).sum := by
    rw [certVal]; rfl
  rw [h, logFormVal, certTerms, List.map_append, List.sum_append, List.map_map, add_assoc]
  congr 2
  · congr 1
    refine List.map_congr_left fun cu _ => ?_
    simp [map_ratCast]
  · rw [List.map_flatMap, sum_flatMap']
    congr 1
    refine List.map_congr_left fun rs _ => ?_
    rw [List.map_map, ← Finset.sum_map_toList]
    rfl

end LogForm

end Risch.Analytic.AC2

/-! ## AC-2b-k: the routes -/

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Route Risch.G0 Risch.G0.Sub Risch.G0F.Route
  Risch.GCRoute Risch.Trig

/-- The values field at `z₀`, its restricted derivation, and `routeExpr6`'s meaning there. -/
theorem holds6_at (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr) (z₀ : ℂ)
    (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ hF : ∀ z ∈ valField ℂ S (X z₀) e, z′ ∈ valField ℂ S (X z₀) e,
      letI := restrictDifferential (valField ℂ S (X z₀) e) hF
      ((e.eval (restrictExpLog S _ hF) ⟨X z₀, mem_valField_X S (X z₀) e⟩ : valField ℂ S (X z₀) e) : M z₀) =
        e.eval S (X z₀) ∧
      (routeExpr6 pr pr2 prF prG e).Holds ℂ (restrictExpLog S _ hF) ⟨X z₀, mem_valField_X S (X z₀) e⟩ := by
  obtain ⟨hF, hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := Risch.Analytic.Alg.valField_germ e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  exact ⟨hF, hevF, routeExpr6_sound ℂ pr pr2 prF prG e hcF hCF _ _ hXF hgenF hdefF⟩

/-- **AC-2b-g0.** A routed G0 `integral` answer (`routeExpr6`'s `.base` tower down to ADR 0014's `.g0`), read at
any germ field where `e` is defined: a realization of the routed problem in a differential field embedded in `M z₀`
exists (constructed by the route's soundness at the values field), **it sends the integrand to `e`'s germ at
`z₀`**, and for any local logarithms of the certificate's log arguments, the certificate's antiderivative germ has
derivative `e`'s germ. -/
theorem g0_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealization (p.toG0 s) ℂ K,
        ι (R.srcVal (p.toG0 s).src.f) = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (certTerms (ι.toRingHom.comp R.ρ) ic) ℓ →
          (logFormGerm (ι (R.ρ ic.v)) (certTerms (ι.toRingHom.comp R.ρ) ic) ℓ)′ = e.eval S (X z₀) := by
  obtain ⟨hF, hev, h⟩ := holds6_at pr pr2 prF prG e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  rw [hr] at h
  obtain ⟨⟨R, hR⟩, hall⟩ := h
  have hι : ∀ a : valField ℂ S (X z₀) e, (valField ℂ S (X z₀) e).val a′ = ((valField ℂ S (X z₀) e).val a)′ :=
    fun _ => rfl
  refine ⟨_, _, _, _, (valField ℂ S (X z₀) e).val, hι, R, ?_, fun ℓ hℓ => ?_⟩
  · rw [hR]; exact hev
  · have hid : R.srcVal (p.toG0 s).src.f = certVal ℂ R.ρ ic := hall R hR
    rw [logFormGerm_deriv _ _ ℓ hℓ]
    refine (certVal_logForm ((valField ℂ S (X z₀) e).val.toRingHom.comp R.ρ) ic).symm.trans ?_
    rw [← Risch.Analytic.Alg.certVal_map _ hι, ← hid, hR]
    exact hev

/-- **AC-2b-sub.** As AC-2b-g0, for ADR 0014's `.sub` route. -/
theorem sub_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (k : SubKind) (hp : toXY e = some p) (hk : p.kind = .sub k) (s : G0Stored) (c : ParamCert)
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (ic : TowerIntegralCert (p.toSub k s).T (gOfS (p.toSub k s) c))
    (hic : checkTowerIntegral (p.toSub k s).T (gOfS (p.toSub k s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.sub p k hp hk s (.answer c hc hs (.integral ic hic))))))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : SubRealization (p.toSub k s) ℂ K,
        ι (R.srcVal (p.toSub k s).src.f) = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (certTerms (ι.toRingHom.comp R.ρ) ic) ℓ →
          (logFormGerm (ι (R.ρ ic.v)) (certTerms (ι.toRingHom.comp R.ρ) ic) ℓ)′ = e.eval S (X z₀) := by
  obtain ⟨hF, hev, h⟩ := holds6_at pr pr2 prF prG e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  rw [hr] at h
  obtain ⟨⟨R, hR⟩, hall⟩ := h
  have hι : ∀ a : valField ℂ S (X z₀) e, (valField ℂ S (X z₀) e).val a′ = ((valField ℂ S (X z₀) e).val a)′ :=
    fun _ => rfl
  refine ⟨_, _, _, _, (valField ℂ S (X z₀) e).val, hι, R, ?_, fun ℓ hℓ => ?_⟩
  · rw [hR]; exact hev
  · have hid : R.srcVal (p.toSub k s).src.f = certVal ℂ R.ρ ic := hall R hR
    rw [logFormGerm_deriv _ _ ℓ hℓ]
    refine (certVal_logForm ((valField ℂ S (X z₀) e).val.toRingHom.comp R.ρ) ic).symm.trans ?_
    rw [← Risch.Analytic.Alg.certVal_map _ hι, ← hid, hR]
    exact hev

end Risch.Analytic.AC2

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Route Risch.G0 Risch.G0F.Route Risch.GCRoute
  Risch.Trig Risch.NLM

section G0X

variable {z₀ : ℂ}

/-- The log arguments of a G0X complete certificate along `ψ`: `(c₀, ψ t)` and the base certificate's terms. -/
def g0xTerms (ψ : Lvl 1 →+* M z₀) (f : G0XFull) : List (ℂ × M z₀) :=
  [(((f.c₀ : ℚ) : ℂ), ψ (Lvl.t 0))] ++ certTerms (ψ.comp Lvl.up) f.base

/-- The value germ of a G0X complete certificate along `ψ`: `ψ v + ψ(base.v)`. -/
def g0xValue (ψ : Lvl 1 →+* M z₀) (f : G0XFull) : M z₀ := ψ f.v + ψ (Lvl.up f.base.v)

theorem g0xVal_logForm (ψ : Lvl 1 →+* M z₀) (f : G0XFull) :
    G0XFull.val ℂ ψ f = logFormVal (g0xValue ψ f) (g0xTerms ψ f) := by
  rw [g0xValue, g0xTerms, logFormVal_append, G0XFull.val, certVal_logForm]
  simp only [logFormVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_ratCast]
  rfl

end G0X

/-- **AC-2b-g0x.** A routed G0X `integral` answer (ADR 0028, `routeExpr4`'s `.g0x`), read at any germ field where
`e` is defined: a realization `ρ` of the model `ℚ(x)(t)` in a differential field embedded in `M z₀` exists, **it
sends the problem's integrand `F` to `e`'s germ at `z₀`** and `x` to `z`, and for any local logarithms of the
complete certificate's log arguments, its antiderivative germ has derivative `e`'s germ. -/
theorem g0x_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (P : G0XProblem) (hP : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.g0x (.integral P hP v c₀ w))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ ρ : Lvl 1 →+* K,
        ι (ρ P.F) = e.eval S (X z₀) ∧ ι (ρ (Lvl.x 1)) = X z₀ ∧
        ∀ ℓ, LogBranchesK (g0xTerms (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩) ℓ →
          (logFormGerm (g0xValue (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩)
            (g0xTerms (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩) ℓ)′ = e.eval S (X z₀) := by
  obtain ⟨hF, hev, h⟩ := holds6_at pr pr2 prF prG e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  rw [hr] at h
  obtain ⟨-, ρ, hx, -, -, hsrc, hid⟩ := h
  have hι : ∀ a : valField ℂ S (X z₀) e, (valField ℂ S (X z₀) e).val a′ = ((valField ℂ S (X z₀) e).val a)′ := fun _ => rfl
  refine ⟨_, _, _, _, (valField ℂ S (X z₀) e).val, hι, ρ, ?_, ?_, fun ℓ hℓ => ?_⟩
  · rw [← hsrc]; exact hev
  · rw [hx]; rfl
  · rw [logFormGerm_deriv _ _ ℓ hℓ, ← g0xVal_logForm, ← hev, hid]
    show _ = (valField ℂ S (X z₀) e).val (G0XFull.val ℂ ρ _)
    rw [G0XFull.val, G0XFull.val, map_add, map_add, map_mul, map_ratCast, hι,
      Risch.Analytic.Alg.map_logDeriv (valField ℂ S (X z₀) e).val hι,
      Risch.Analytic.Alg.certVal_map (valField ℂ S (X z₀) e).val hι]
    rfl

end Risch.Analytic.AC2

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
  Risch.GCRoute Risch.Trig

/-- **AC-2b-g0f.** A routed G0-F `integral` answer (ADR 0031, `routeExpr5`'s `.g0f`), read at any germ field where
`e` is defined: a realization of the routed input in a differential field embedded in `M z₀` exists (G0-F's
`exists_reads` at the values field: its meaning has no existence clause), **it sends the integrand to `e`'s germ at
`z₀`** and `x` to `z`; and for one answered factor and its `ρ` (the clause that holds there), for any local
logarithms of the certificate's log arguments, the antiderivative germ has derivative `e`'s germ. -/
theorem g0f_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (inp : G0FInput) (c : G0FCert) (hc : checkG0F inp c = true) (ics : List (Σ fa : Factor, CheckedIC fa))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.g0f inp (.integral c hc ics)))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : G0FRealization inp ℂ K,
        ι R.srcVal = e.eval S (X z₀) ∧ ι (R.ev (Lvl.x 0)) = X z₀ ∧
        ∃ q ∈ ics, ∃ ρ : Lvl 0 →+* K, ρ q.1.W = R.srcVal ∧
          ∀ ℓ, LogBranchesK (certTerms (ι.toRingHom.comp ρ) q.2.1) ℓ →
            (logFormGerm (ι (ρ q.2.1.v)) (certTerms (ι.toRingHom.comp ρ) q.2.1) ℓ)′ = e.eval S (X z₀) := by
  obtain ⟨hF, hcF, hCF, hXF, hgenF, hdefF, hev⟩ := Risch.Analytic.Alg.valField_germ e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  have h := routeExpr6_sound ℂ pr pr2 prF prG e hcF hCF _ _ hXF hgenF hdefF
  rw [hr] at h
  have h5 := routeExpr6_base_eq pr pr2 prF prG e hr
  obtain ⟨-, -, ht, -⟩ := routeExpr5_g0f pr pr2 prF e inp _ h5.symm
  haveI : CharZero (valField ℂ S (X z₀) e) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (valField ℂ S (X z₀) e)).injective
  obtain ⟨R, hx, hsrc⟩ := exists_reads (C := ℂ) _ _ hcF hCF hXF ht hdefF
  obtain ⟨q, hq, -, ρ, -, hW, hid⟩ := h.2 R hx hsrc
  have hι : ∀ a : valField ℂ S (X z₀) e, (valField ℂ S (X z₀) e).val a′ = ((valField ℂ S (X z₀) e).val a)′ :=
    fun _ => rfl
  refine ⟨_, _, _, _, (valField ℂ S (X z₀) e).val, hι, R, ?_, ?_, q, hq, ρ, hW, fun ℓ hℓ => ?_⟩
  · rw [hsrc]; exact hev
  · rw [hx]; rfl
  · rw [logFormGerm_deriv _ _ ℓ hℓ]
    refine (certVal_logForm ((valField ℂ S (X z₀) e).val.toRingHom.comp ρ) q.2.1).symm.trans ?_
    rw [← Risch.Analytic.Alg.certVal_map _ hι, ← hid, hsrc]
    exact hev

end Risch.Analytic.AC2

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Route Risch.GC Risch.GCInt Risch.G0F.Route
  Risch.GCRoute Risch.Trig

section GC

variable {z₀ : ℂ} {inp : GInput} {K : Type} [Field K] [Differential K] [Algebra ℂ K] [CharZero K]

/-- The log arguments of a GC `integral` answer along `ι`: `(a, u)` for its log terms and `(α/e, u(α))` for its root
terms. -/
def gcTerms (ι : K →ₐ[ℂ] M z₀) (R : GReal inp ℂ K) (c : GCert) (ts : List (ℚ × PCert)) (rts : List RootTerm) :
    List (ℂ × M z₀) :=
  ts.map (fun t => (((t.1 : ℚ) : ℂ), ι (R.uVal c.B c.s t.2))) ++
    rts.flatMap fun rt => (rootsZ ℂ rt.R).toList.map fun α => (((rt.e : ℚ) : ℂ)⁻¹ * α, ι (R.uValZ c.B c.s rt α))

theorem map_ratCast_alg (ι : K →ₐ[ℂ] M z₀) (q : ℚ) : ι (algebraMap ℚ K q) = algebraMap ℂ (M z₀) (q : ℂ) := by
  rw [eq_ratCast, map_ratCast, map_ratCast]

theorem gc_logForm (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = (ι a)′) (R : GReal inp ℂ K) (c : GCert)
    (ts : List (ℚ × PCert)) (rts : List RootTerm) :
    ι ((R.antider c)′ + R.logPart c ts + (rts.map (R.rootPart c)).sum) =
      logFormVal (ι (R.antider c)) (gcTerms ι R c ts rts) := by
  rw [gcTerms, logFormVal, List.map_append, List.sum_append, map_add, map_add, hι, add_assoc]
  congr 2
  · simp only [GReal.logPart]
    rw [map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, map_mul, map_ratCast_alg, Risch.Analytic.Alg.map_logDeriv ι hι]
  · rw [map_list_sum, List.map_map, List.map_flatMap, sum_flatMap']
    refine congrArg List.sum (List.map_congr_left fun rt _ => ?_)
    simp only [Function.comp_apply, List.map_map, GReal.rootPart]
    rw [map_mul, map_inv₀, map_ratCast_alg, map_sum, Finset.sum_map_toList, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, map_mul, map_inv₀, AlgHom.commutes, Risch.Analytic.Alg.map_logDeriv ι hι]
    ring

end GC

/-- **AC-2b-gc.** A routed GC `integral` answer of GI5b (ADR 0032, `routeExpr6`'s `.gc`), read at any germ field where
`e` is defined: a realization of the routed curve input in a differential field embedded in `M z₀` exists
(constructed by the route's soundness at the values field), **it sends the integrand `g` to `e`'s germ at `z₀`**,
and for any local logarithms of the answer's log arguments, its antiderivative germ has derivative `e`'s germ. -/
theorem gc_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (c : GCert) (ts : List (ℚ × PCert))
    (rts : List RootTerm) (hr : routeExpr6 pr pr2 prF prG e = .gc p hp st (.integral c ts rts))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (_ : CharZero K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : GReal (inpOf p st) ℂ K,
        ι R.gVal = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (gcTerms ι R c ts rts) ℓ →
          (logFormGerm (ι (R.antider c)) (gcTerms ι R c ts rts) ℓ)′ = e.eval S (X z₀) := by
  obtain ⟨hF, hev, h⟩ := holds6_at pr pr2 prF prG e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  rw [hr] at h
  obtain ⟨⟨K', hK', R, hR⟩, hall⟩ := h
  let _ := restrictDifferential K' hK'
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℂ K').injective
  have hι : ∀ a : K', Risch.Analytic.Alg.embOf z₀ _ K' a′ = (Risch.Analytic.Alg.embOf z₀ _ K' a)′ := fun _ => rfl
  refine ⟨_, _, _, _, _, Risch.Analytic.Alg.embOf z₀ _ K', hι, R, ?_, fun ℓ hℓ => ?_⟩
  · rw [← hev, ← hR]; rfl
  · obtain ⟨-, -, hid⟩ := hall K' hK' R hR
    rw [logFormGerm_deriv _ _ ℓ hℓ, ← gc_logForm _ hι, ← hid, ← hev, ← hR]
    rfl

/-- **AC-2b-gc5a.** As AC-2b-gc, for GI5a's `integral` (no root terms). -/
theorem gc5a_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (c : GCert) (ts : List (ℚ × PCert))
    (hr : routeExpr6 pr pr2 prF prG e = .gc p hp st (.gi5a (.integral c ts)))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (_ : CharZero K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : GReal (inpOf p st) ℂ K,
        ι R.gVal = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (gcTerms ι R c ts []) ℓ →
          (logFormGerm (ι (R.antider c)) (gcTerms ι R c ts []) ℓ)′ = e.eval S (X z₀) := by
  obtain ⟨hF, hev, h⟩ := holds6_at pr pr2 prF prG e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  rw [hr] at h
  obtain ⟨⟨K', hK', R, hR⟩, hall⟩ := h
  let _ := restrictDifferential K' hK'
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℂ K').injective
  have hι : ∀ a : K', Risch.Analytic.Alg.embOf z₀ _ K' a′ = (Risch.Analytic.Alg.embOf z₀ _ K' a)′ := fun _ => rfl
  refine ⟨_, _, _, _, _, Risch.Analytic.Alg.embOf z₀ _ K', hι, R, ?_, fun ℓ hℓ => ?_⟩
  · rw [← hev, ← hR]; rfl
  · obtain ⟨-, hid⟩ := hall K' hK' R hR
    rw [logFormGerm_deriv _ _ ℓ hℓ, ← gc_logForm _ hι, List.map_nil, List.sum_nil, add_zero, ← hid, ← hev, ← hR]
    rfl

end Risch.Analytic.AC2

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Route Risch.G0 Risch.G0K Risch.G0F.Route
  Risch.GCRoute Risch.Trig

section G0K

variable {z₀ : ℂ} {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {inp : G0KInput k}
  {K : Type} [Field K] [Differential K] [Algebra ℂ K] [CharZero K]

/-- A G0K log coefficient `c ∈ k` read in a realization: a constant, so the image of a complex number. -/
noncomputable def g0kCoef (R : OrigRealizationK inp ℂ K) (c : k) : ℂ :=
  (R.constants _ (Risch.G0K.deriv_const_eq_zero R.ρ c)).choose

theorem g0kCoef_spec (R : OrigRealizationK inp ℂ K) (c : k) :
    algebraMap ℂ K (g0kCoef R c) = R.ρ (LvlK.const c) :=
  (R.constants _ (Risch.G0K.deriv_const_eq_zero R.ρ c)).choose_spec

/-- The log arguments of a G0K certificate along `ι`. -/
def g0kTerms (ι : K →ₐ[ℂ] M z₀) (R : OrigRealizationK inp ℂ K) (ic : IntegralCert k) : List (ℂ × M z₀) :=
  ic.logs.map fun cG => (g0kCoef R cG.1, ι (R.ρ (ofPolyK cG.2)))

end G0K

/-- **AC-2b-g0k.** A routed G0K `integral` answer (ADR 0017, `routeExpr2`'s `.g0k`, over `ℚ(√d)`), read at any germ
field where `e` is defined: a realization in a differential field embedded in `M z₀` exists (constructed by the
route's soundness at the values field), **it sends the integrand to `e`'s germ at `z₀`**, and for any local
logarithms of the certificate's log arguments, its antiderivative germ has derivative `e`'s germ. -/
theorem g0k_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (_ : CharZero K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealizationK (p.toG0K o.s) ℂ K,
        ι (R.srcVal (p.toG0K o.s).src.f) = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (g0kTerms ι R ic) ℓ →
          (logFormGerm (ι (R.ρ (ofRatFnK ic.v))) (g0kTerms ι R ic) ℓ)′ = e.eval S (X z₀) := by
  obtain ⟨hF, hev, h⟩ := holds6_at pr pr2 prF prG e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  rw [hr] at h
  obtain ⟨⟨K', hK', R, hR⟩, hall⟩ := h
  let _ := restrictDifferential K' hK'
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℂ K').injective
  have hι : ∀ a : K', Risch.Analytic.Alg.embOf z₀ _ K' a′ = (Risch.Analytic.Alg.embOf z₀ _ K' a)′ := fun _ => rfl
  refine ⟨_, _, _, _, inferInstance, Risch.Analytic.Alg.embOf z₀ _ K', hι, R, ?_, fun ℓ hℓ => ?_⟩
  · rw [← hev, ← hR]; rfl
  · obtain ⟨-, -, hid⟩ := hall K' hK' R hR
    rw [logFormGerm_deriv _ _ ℓ hℓ, ← hev, ← hR]
    show _ = Risch.Analytic.Alg.embOf z₀ _ K' (R.srcVal _)
    rw [hid, map_add, hι, logFormVal, map_list_sum, List.map_map, g0kTerms, List.map_map]
    congr 2
    refine List.map_congr_left fun cG _ => ?_
    simp only [Function.comp_apply, map_mul, ← g0kCoef_spec R cG.1, AlgHom.commutes,
      Risch.Analytic.Alg.map_logDeriv _ hι]

end Risch.Analytic.AC2

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Route Risch.G0 Risch.Sqrt Risch.Hyp Risch.G0F.Route
  Risch.GCRoute Risch.Trig

section Sq

variable {z₀ : ℂ} {inp : SqInput} {K : Type} [Field K] [Differential K] [Algebra ℂ K]

theorem map_evalAt (ι : K →ₐ[ℂ] M z₀) (z : K) (g : Lvl 0) : ι (evalAt ℂ z g) = evalAt ℂ (ι z) g := by
  simp only [evalAt, CompPoly.CPolynomial.eval₂_toPoly, map_div₀]
  have h : ∀ p : Polynomial ℚ, ι (p.eval₂ ((algebraMap ℂ K).comp (algebraMap ℚ ℂ)) z) =
      p.eval₂ ((algebraMap ℂ (M z₀)).comp (algebraMap ℚ ℂ)) (ι z) := fun p => by
    rw [show ι (p.eval₂ ((algebraMap ℂ K).comp (algebraMap ℚ ℂ)) z) =
      (ι : K →+* M z₀) (p.eval₂ ((algebraMap ℂ K).comp (algebraMap ℚ ℂ)) z) from rfl, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_rat _ _
  rw [h, h]

/-- The genus-0 component's coordinate `t = Σ coord[i]·y_Sⁱ` in `K`. -/
def sqCoord (R : SqRealization inp ℂ K) (n : ℕ) (coord : List (Lvl 0)) : K :=
  (coord.zipIdx.map fun p => R.ev p.1 * R.yS n ^ p.2).sum

/-- A component's value germ along `ι`. -/
def compValue (ι : K →ₐ[ℂ] M z₀) (R : SqRealization inp ℂ K) (n : ℕ) : CompCert → M z₀
  | .zero => 0
  | .rat v _ _ => ι (R.ev v)
  | .log w _ => ι (R.ev w * R.yS n)
  | .g0 _ _ coord v _ _ => ι (evalAt ℂ (sqCoord R n coord) v)

/-- A component's log arguments along `ι`. -/
def compTerms (ι : K →ₐ[ℂ] M z₀) (R : SqRealization inp ℂ K) (n : ℕ) : CompCert → List (ℂ × M z₀)
  | .zero => []
  | .rat v logs roots => certTerms (ι.toRingHom.comp R.ev) (⟨v, logs, roots⟩ : TowerIntegralCert Tower.base 0)
  | .log _ logs => logs.flatMap fun l =>
      [(((l.c : ℚ) : ℂ), ι (R.ev l.a + R.ev l.b * R.yS n)), (-((l.c : ℚ) : ℂ), ι (R.ev l.a - R.ev l.b * R.yS n))]
  | .g0 _ _ coord _ logs roots =>
      letI := Classical.decEq ℂ
      logs.map (fun cu => (((cu.1 : ℚ) : ℂ), ι (evalAt ℂ (sqCoord R n coord) cu.2))) ++
        roots.flatMap fun rs => ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ)).roots.toFinset.toList.map
          fun α => (α, ι ((CompPoly.CPolynomial.toPoly rs.S).sum fun j a =>
            evalAt ℂ (sqCoord R n coord) a * algebraMap ℂ K α ^ j))

/-- An Sq answer's value germ: the sum of its components'. -/
def sqValue (ι : K →ₐ[ℂ] M z₀) (R : SqRealization inp ℂ K) (c : SqCert) : M z₀ :=
  (c.comps.zipIdx.map fun p => compValue ι R p.2 p.1).sum

/-- An Sq answer's log arguments: all its components'. -/
def sqTerms (ι : K →ₐ[ℂ] M z₀) (R : SqRealization inp ℂ K) (c : SqCert) : List (ℂ × M z₀) :=
  c.comps.zipIdx.flatMap fun p => compTerms ι R p.2 p.1

theorem compVal_logForm (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = (ι a)′) (R : SqRealization inp ℂ K) (n : ℕ)
    (cc : CompCert) : ι (R.compVal n cc) = logFormVal (compValue ι R n cc) (compTerms ι R n cc) := by
  cases cc with
  | zero => simp [SqRealization.compVal, compValue, compTerms, logFormVal]
  | rat v logs roots =>
    rw [SqRealization.compVal, compValue, compTerms, Risch.Analytic.Alg.certVal_map ι hι, certVal_logForm]
    rfl
  | log w logs =>
    simp only [SqRealization.compVal, compValue, compTerms, logFormVal, map_add, hι, map_list_sum, List.map_map,
      List.map_flatMap, sum_flatMap']
    congr 2
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, map_mul, map_sub, map_add, map_ratCast, Risch.Analytic.Alg.map_logDeriv ι hι,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_neg]
    ring
  | g0 X Y coord v logs roots =>
    classical
    show ι (certValAt ℂ (sqCoord R n coord) v logs roots) = _
    simp only [certValAt, compValue, compTerms, logFormVal, map_add, hι, map_list_sum,
      List.map_map, List.map_append, List.sum_append, List.map_flatMap, sum_flatMap', map_evalAt ι]
    rw [add_assoc]
    congr 2
    · refine congrArg List.sum (List.map_congr_left fun cu _ => ?_)
      simp only [Function.comp_apply, map_mul, AlgHom.commutes, Risch.Analytic.Alg.map_logDeriv ι hι, map_evalAt ι]
    · refine congrArg List.sum (List.map_congr_left fun rs _ => ?_)
      simp only [Function.comp_apply, map_sum, List.map_map]
      rw [Finset.sum_map_toList]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Function.comp_apply, map_mul, AlgHom.commutes, Risch.Analytic.Alg.map_logDeriv ι hι]

theorem sq_logForm (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = (ι a)′) (R : SqRealization inp ℂ K) (c : SqCert) :
    ι ((c.comps.zipIdx.map fun p => R.compVal p.2 p.1).sum) = logFormVal (sqValue ι R c) (sqTerms ι R c) := by
  rw [sqValue, sqTerms, map_list_sum, List.map_map]
  induction c.comps.zipIdx with
  | nil => simp [logFormVal]
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.flatMap_cons, ih, logFormVal_append,
      Function.comp_apply, compVal_logForm ι hι]

end Sq

/-- **AC-2b-sq.** A routed Sq `integral` answer (`routeExpr2`'s `.sq`), read at any germ field where `e` is
defined: a realization in a differential field embedded in `M z₀` exists (constructed by the route's soundness at
the values field), **it sends the integrand to `e`'s germ at `z₀`**, and for any local logarithms of the components'
log arguments, the antiderivative germ has derivative `e`'s germ. -/
theorem sq_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : SqRealization (p.toSq s) ℂ K,
        ι R.srcVal = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (sqTerms ι R c) ℓ →
          (logFormGerm (sqValue ι R c) (sqTerms ι R c) ℓ)′ = e.eval S (X z₀) := by
  obtain ⟨hF, hev, h⟩ := holds6_at pr pr2 prF prG e z₀ S hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  rw [hr] at h
  obtain ⟨⟨K', hK', R, hR⟩, hall⟩ := h
  let _ := restrictDifferential K' hK'
  have hι : ∀ a : K', Risch.Analytic.Alg.embOf z₀ _ K' a′ = (Risch.Analytic.Alg.embOf z₀ _ K' a)′ := fun _ => rfl
  refine ⟨_, _, _, _, Risch.Analytic.Alg.embOf z₀ _ K', hι, R, ?_, fun ℓ hℓ => ?_⟩
  · rw [← hev, ← hR]; rfl
  · have hid : R.srcVal = (c.comps.zipIdx.map fun p => R.compVal p.2 p.1).sum := hall K' hK' R hR
    rw [logFormGerm_deriv _ _ ℓ hℓ, ← sq_logForm _ hι, ← hid, ← hev, ← hR]
    rfl

end Risch.Analytic.AC2

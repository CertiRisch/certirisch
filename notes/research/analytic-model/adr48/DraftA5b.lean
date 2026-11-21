import Risch

/-!
# A5b draft (scratch; ADR 0048): the trig route's `integral` answers, composed on A5a and A7

The trig route reads `e_t`'s answer in the scaled field `Scaled L w` (`w = (t′)⁻¹`) at
`t = tan(qz/2)` (ADR 0022's T7, `TrigRouted3.Holds`). A realization there lives in a field `K` whose
embedding `ι` into the germ field `M z₀` scales the derivation: `ι (a′) = w · (ι a)′`. **A5b-E:**
A7's structure forms hold with that scale (`w · (antiderivative)′ = ι srcVal`), and with
`ι srcVal = w · (e's germ)` (`scaled_setup`: `e_t = w·e`) the antiderivative germ, read through
`φ = ι ∘ R.ev` (so at `x ↦ t(z)`: the pullback), has derivative `e`'s germ.
-/

noncomputable section

namespace Risch.Analytic.A5b

open Risch Risch.Analytic Risch.Analytic.Alg Risch.Build Risch.G0 Risch.Hyp Risch.HypK
open Risch.Hyp.EvenPart Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology

/-! ## A5b-E: realizations in a field embedded with a scaled derivation -/

section Embed

variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
include hι

/-- **A5b-E0.** A scaled embedding scales `logDeriv`. -/
theorem map_logDeriv_w (a : K) : ι (Differential.logDeriv a) = w * Differential.logDeriv (ι a) := by
  simp only [Differential.logDeriv, map_div₀, hι, mul_div_assoc]

/-- **A5b-E1.** `certVal` through a scaled embedding is `w` times `certVal` through `ι ∘ ψ`. -/
theorem certVal_map_w {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* K)
    (ic : TowerIntegralCert T g) :
    ι (certVal ℂ ψ ic) = w * certVal ℂ (ι.toRingHom.comp ψ) ic := by
  classical
  simp only [certVal, map_add, hι, map_list_sum, List.map_map, mul_add]
  congr 1
  congr 1
  · rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun cu _ => ?_
    simp [map_logDeriv_w ι w hι]
    ring
  · rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun rs _ => ?_
    simp only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_logDeriv_w ι w hι,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hev : ι (Polynomial.eval ((algebraMap ℂ K) α) (Polynomial.map ψ ↑rs.S)) =
        Polynomial.eval ((algebraMap ℂ (M z₀)) α) (Polynomial.map (ι.toRingHom.comp ψ) ↑rs.S) := by
      rw [Polynomial.eval_map, Polynomial.eval_map, ← AlgHom.commutes ι α]
      exact Polynomial.hom_eval₂ _ ψ ι.toRingHom _
    rw [hev]
    ring

end Embed

/-! ## A5b-S: A7's structure forms with a scale -/

section Struct

variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
include hι

/-- **A5b-G0S.** A7-G0-S with a scale: `w · (antiGerm …)′ = ι (R.srcVal f)`. -/
theorem g0_germ_struct_w (inp : G0Input) (c : ParamCert) (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (R : OrigRealization inp ℂ K)
    (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ) :
    w * (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = ι (R.srcVal inp.src.f) := by
  rw [integral_identity hc hs R ic hic, certVal_map_w ι w hι,
    certVal_eq_antiGerm_deriv z₀ _ ic ℓ ρ hℓ hρ]

/-- **A5b-HS.** A7-H-S with a scale. -/
theorem hyp_germ_struct_w (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    w * (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  rw [rischHyp_fullCert prod inp R hf, HypFull.val, map_add, certVal_map_w ι w hι, hι, map_mul,
    antiHyp, map_add, certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ, mul_add]
  rfl

/-- **A5b-BS.** A7-B-S with a scale. -/
theorem hypB_germ_struct_w (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm) :
    w * (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ = ι R.srcVal := by
  rw [rischHypB_fullCert prodA prodL inp R hf, HypBFull.val, map_add, map_add,
    certVal_map_w ι w hι, hι, map_mul, antiHypB, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ,
    pairSum_deriv z₀ (nzB f.logs) _ _ _ lp lm (fun l _ => ratCast_deriv z₀ l.c) hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
      have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
      rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq]),
    mul_add, mul_add, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, map_mul, map_sub, map_ratCast, map_logDeriv_w ι w hι]
  ring

/-- **A5b-KS.** A7-K-S with a scale (every realization over `k`). -/
theorem hypK_germ_struct_w {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm) :
    w * (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
      ι R.srcVal := by
  have hc : ∀ l ∈ nzK f.logs, ((ι.toRingHom.comp R.evK) (LvlK.const l.c))′ = 0 := fun l _ => by
    exact Risch.deriv_eq_zero_of_isAlgebraic (L := M z₀)
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l.c).algHom
        (((ι.toRingHom.comp R.evK).comp LvlK.const).toRatAlgHom))
  rw [rischHypK_fullCert prodA prodL prodK inp R hf, HypKFull.val, map_add, map_add,
    certVal_map_w ι w hι, hι, map_mul, antiHypK, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ, pairSum_deriv z₀ (nzK f.logs) _ _ _ lp lm hc hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
      have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
      rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq]),
    mul_add, mul_add, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, map_mul, map_sub, map_logDeriv_w ι w hι, AlgHom.toRingHom_eq_coe,
    RingHom.coe_comp, RingHom.coe_coe]
  ring

end Struct

/-! ## A5b-T: the trig route -/

section Trig

/-- `Scaled L w → L` as a `C`-algebra map (`Scaled.ringEquiv`). -/
def valAlg {L : Type} [Field L] (w : L) {C : Type} [Field C] [Algebra C L] :
    Scaled L w →ₐ[C] L :=
  { (Scaled.ringEquiv w).toRingHom with commutes' := fun _ => rfl }

/-- **A5b-E2.** A realization's field `K' ⊆ Scaled F w` (`F ⊆ M z₀`, the trig meaning's subfields)
embedded in `M z₀`: `ι = F.val ∘ val ∘ K'.val`. -/
def embS {z₀ : ℂ} (F : IntermediateField ℂ (M z₀)) (w : F)
    (K' : IntermediateField ℂ (Scaled F w)) : K' →ₐ[ℂ] M z₀ :=
  F.val.comp ((valAlg w).comp K'.val)

/-- **A5b-E2.** It scales the derivation by `w`. -/
theorem embS_deriv {z₀ : ℂ} (F : IntermediateField ℂ (M z₀)) (hF : ∀ z ∈ F, z′ ∈ F) (w : F) :
    let _ := restrictDifferential F hF
    ∀ (K' : IntermediateField ℂ (Scaled F w)) (hK' : ∀ z ∈ K', z′ ∈ K'),
    let _ := restrictDifferential K' hK'
    ∀ a : K', embS F w K' a′ = (w : M z₀) * (embS F w K' a)′ := fun _ _ _ => rfl

/-- **D-KK.** `kbridge`'s four hypotheses on an `ExprK ℚ(i)` expression (A5a's `KHyps` for `toK e`,
here for `e` itself: the trig integrands are `ExprK`). -/
structure KHypsK (e : ExprK QI) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop where
  hL : ∀ a, ExprK.log a ∈ e.subterms →
    AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z
  hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalL L a z₀ ≠ 0
  hexp : ∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
    mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A
  hlogA : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
    mk z₀ (L a) h.meromorphicAt ∈ D.A

/-- **D-TG0.** The trig G0 headline's conclusion: `e` is defined in `D`'s structure (constants
read by `σZ z₀`) and its reading is analytic at `z₀`; a realization of the routed problem in a
differential field `K` embedded in `M z₀` with a scaled derivation (`ι (a′) = w · (ι a)′`,
`w ≠ 0`) and source value `w ·` `e`'s germ exists (`w = (t′)⁻¹`); and through **every** such
realization, scale and branch choice, the antiderivative germ (read through `φ = ι ∘ R.ρ`, so at
`t(z)`) has derivative `e`'s germ. -/
def TrigG0Reads (e : ExprK QI) (inp : G0Input) {g : Lvl inp.m} (ic : TowerIntegralCert inp.T g)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ ∃ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ → RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ →
          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TH.** As D-TG0 for a Hyp complete certificate (A7's `antiHyp`). -/
def TrigHypReads (e : ExprK QI) (inp : HypInput) (f : HypFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TB.** As D-TH for a HypB complete certificate (pair branches over the contributing terms). -/
def TrigHypBReads (e : ExprK QI) (inp : HypInput) (f : HypBFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm →
          (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TK.** As D-TB over `k` (every realization over `k`). -/
def TrigHypKReads {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : ExprK QI)
    (inp : HypInput) (f : HypKFull k inp) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ ∃ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm →
          (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt

/-- **A5b-M (the trig model at `z₀`).** Under `KHypsK`, `e` is defined in `D`'s structure; at the
values field `F` (`valFieldK`), the trig route's `true` meaning holds in `Scaled F w` at `t`
(`routeTrig3_integral`), `w ≠ 0`, and `e_t`'s value there is `w ·` `e`'s, whose germ is
`cvalL L e`'s. -/
theorem trig_model (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (hv : (routeExpr3 pr pr2 p.et).verdict = some true) {z₀ : ℂ}
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    ∃ (F : IntermediateField ℂ (M z₀)) (hFs : ∀ z ∈ F, z′ ∈ F),
      let _ := restrictDifferential F hFs
      ∃ (σF : QI →+* F) (SF : ExpLog F) (XF : F),
        wOf σF SF XF p.q ≠ 0 ∧
        trueReads3 ℂ (SF.scale (wOf σF SF XF p.q)) (Scaled.of (tOf σF (uOf σF SF XF p.q)))
          (routeExpr3 pr pr2 p.et) ∧
        (((p.et.eval (SF.scale (wOf σF SF XF p.q)) (Scaled.of (tOf σF (uOf σF SF XF p.q)))).val :
          F) : M z₀) = ((wOf σF SF XF p.q : F) : M z₀) * mk z₀ (cvalL L e) hF.meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := kbridge z₀ L D e hk.hL hk.hnz hk.hexp hk.hlogA
  have hFs := valFieldK_stable (C := ℂ) (const_deriv z₀) (σZ z₀) (σZ_const z₀) D.toExpLog
    (X z₀) (X_deriv z₀) e hdef
  obtain ⟨hcF, hCF, hσF, hXF, hgenF, hdefF, hevF⟩ :=
    valFieldK_model (C := ℂ) (const_deriv z₀) (constants_range z₀) (σZ z₀) (σZ_const z₀)
      D.toExpLog (X z₀) (X_deriv z₀) e hdef
  let _ := restrictDifferential (valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) hFs
  obtain ⟨hw, -, -, hevM, -⟩ := scaled_setup hCF _ hσF _ _ hXF e hdefF p hp
  refine ⟨hdef, hF, _, hFs, _, _, _, hw,
    routeTrig3_integral (C := ℂ) pr pr2 e hcF hCF _ hσF _ _ hXF hgenF hdefF p hp hv, ?_⟩
  rw [hevM]
  change (((_ : valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) * _ : valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) : M z₀) = _
  rw [IntermediateField.coe_mul, hevF, hev]

/-- **A5b-TG0 (the trig G0 headline).** If `routeTrig3` routes `e` through `toTrig` (`hp`) and
`routeExpr3` answers G0 `integral` on `e_t`, then at any `z₀` and every `(L, D)` meeting
`kbridge`'s hypotheses on `e`, `TrigG0Reads` holds. -/
theorem trig_g0_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (s : G0Stored) (c : ParamCert) (hc : checkParam (pE.toG0 s) c = true)
    (hs : checkSrc (pE.toG0 s) c = true) (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))
    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 p.et =
      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigG0Reads e (pE.toG0 s) ic z₀ L D := by
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · have h := g0_germ_struct_w ι w hι _ c hc hs ic hic R ℓ ρ hℓ hρ
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TH (the trig Hyp headline, `routeExpr3`'s normalized route).** -/
theorem trig_hyp_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r)
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypReads e (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; cases r with
    | integral _ _ _ => rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
      let _ := restrictDifferential K' hK'
      refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
      · exact fun h => hw (Subtype.ext (by simpa using h))
      · rw [← hval, ← hR]; rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  · subst hrc
    have h := hyp_germ_struct_w ι w hι _ _ hf R ℓ ρ hℓ hρ
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- Through `routeExpr3`, HypK's run has empty stage-2a and `ℚ`-log producers, so `rischHypB`
refuses and the answer is never `.base` (it is `False` in `Routed3.Holds`). -/
theorem rischHypK_none_ne_base {k : Type} [Field k] [DecidableEq k] [CharZero k]
    (prodK : HypInput → Option (HypLogCertK k)) (inp : HypInput) (r' : HypBResult inp) :
    rischHypK (fun _ => none) (fun _ => none) prodK inp ≠ .base r' := by
  have hB : rischHypB (fun _ => none) (fun _ => none) inp = .refused .noCertificate .noCertificate := by
    simp [rischHypB, rischHyp]
  unfold rischHypK
  rw [hB]
  dsimp only
  split
  · exact fun h => by cases h
  · split_ifs <;> exact fun h => by cases h

/-- **A5b-TB (the trig HypB headline, normalized route).** -/
theorem trig_hypB_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReads e (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (nq.q.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · subst hrc
    have h := hypB_germ_struct_w ι w hι _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TK (the trig HypK headline, normalized route).** -/
theorem trig_hypK_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReads e (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 p.et pE hpE nq hq s o r hr
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_w ι w hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TH0 (the trig Hyp headline, unnormalized: `routeExpr3`'s `.base (.base (.hyp …))`).** -/
theorem trig_hyp_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.hyp pE hpE hk' hn s r)))
    {f : HypFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypReads e (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 p.et _ h2).symm
  obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr p.et pE hpE hk' hn s r h1
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; cases r with
    | integral _ _ _ => rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
      let _ := restrictDifferential K' hK'
      refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
      · exact fun h => hw (Subtype.ext (by simpa using h))
      · rw [← hval, ← hR]; rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  · subst hrc
    have h := hyp_germ_struct_w ι w hι _ _ hf R ℓ ρ hℓ hρ
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TB0 (the trig HypB headline, unnormalized: `.base (.hypB …)`).** -/
theorem trig_hypB_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r))
    {f : HypBFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReads e (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 p.et pE hpE hk' hn s r h2
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (pE.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · subst hrc
    have h := hypB_germ_struct_w ι w hι _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TK0 (the trig HypK headline, unnormalized: `.base (.hypK …)`).** -/
theorem trig_hypK_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r))
    {f : HypKFull (QF o.d) (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReads e (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 p.et pE hpE hk' hn s o r h2
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_w ι w hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

end Trig

/-! ## A5b-L: the lifts above `routeExpr3` (ADR 0046's review L-6) -/

section Lifts

/-- `routeExpr4`'s `.base` answer is `routeExpr3`'s. -/
theorem routeExpr4_base_eq (pr : Producers) (pr2 : Producers2) (e : Expr) (r : Routed3 e)
    (h : routeExpr4 pr pr2 e = .base r) : routeExpr3 pr pr2 e = r := by
  unfold routeExpr4 at h
  split_ifs at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

/-- **A5b-L.** `routeExpr5`'s `.base (.base r)` answer is `routeExpr3`'s (`G0F.base_eq`, then
`routeExpr4_base_eq`): every A7 headline (and every statement about `routeExpr3`'s answers) lifts. -/
theorem routeExpr5_base_base_eq (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF)
    (e : Expr) (r : Routed3 e) (h : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base r)) :
    routeExpr3 pr pr2 e = r :=
  routeExpr4_base_eq pr pr2 e r (G0F.Route.base_eq h).symm

/-- **A5b-L (A7-H lifted).** -/
theorem hyp_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hyp p hp nq hq s r)))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (nq.q.toHyp s) f L D :=
  hyp_germ3 z₀ pr pr2 e p hp nq hq s r (routeExpr5_base_base_eq pr pr2 prF e _ hr) hf L D hk

/-- **A5b-L (A7-B lifted).** -/
theorem hypB_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hypB p hp nq hq s r)))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (nq.q.toHyp s) f L D :=
  hypB_germ3 z₀ pr pr2 e p hp nq hq s r (routeExpr5_base_base_eq pr pr2 prF e _ hr) hf L D hk

/-- **A5b-L (A7-K lifted).** -/
theorem hypK_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hypK p hp nq hq s o r)))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (nq.q.toHyp s) f L D :=
  hypK_germ3 z₀ pr pr2 e p hp nq hq s o r (routeExpr5_base_base_eq pr pr2 prF e _ hr) hf L D hk

/-- **A5b-L (A7-G0-3 lifted).** -/
theorem g0_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : G0F.Route.routeExpr5 pr pr2 prF e =
      .base (.base (.base (.base (.g0 p hp hk' s (.answer c hc hs (.integral ic hic)))))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D :=
  g0_germ3 pr pr2 e p hp hk' s c hc hs ic hic (routeExpr5_base_base_eq pr pr2 prF e _ hr) z₀ L D hk

end Lifts

end Risch.Analytic.A5b

import Risch.Analytic.Algebraic
import Risch.Analytic.TrigTransfer
import Risch.Trig.Run3
import Risch.Trig.Sound
import Risch.Route.Run4
import Risch.G0F.Route
import Risch.Build.Rep

/-!
# ADR 0048 (A5b): the trig route's `integral` answers, composed on A5a and A7

Signed off by the lead (2026-11-21) as ADR 0048 draft v2 (statements: Appendix A), with the
re-review's Lows folded in at the build: `pair_to_ratio` (L-2) and `trig_direct_germ`'s docstring
(L-3).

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

/-! ## A5b-R (v2, review M-1 (a)): the ratio form of the pair layer -/

section Ratio

variable (z₀ : ℂ)

/-- **D-PR.** One local logarithm `λ l` per term of the **ratio** `u l / v l` of its conjugate
arguments (beside A7's D-P, unchanged). At a point where both conjugates have poles of the same
order (generically where `cos(qz₀/2) = 0`), the ratio can stay analytic and nonzero. -/
def RatioBranches {τ : Type} (logs : List τ) (u v lam : τ → M z₀) : Prop :=
  ∀ l ∈ logs, lam l ∈ AnG z₀ ∧ expAn z₀ (lam l) = u l / v l

/-- **D-ABR (HypB, ratio form).** `∫A + w·Y + Σ c·λ`. -/
def antiHypBr {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypBFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * lam l).sum

/-- **D-AKR (HypK, ratio form).** -/
def antiHypKr {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (φ : Lvl 0 →+* M z₀) (φk : LvlK k 0 →+* M z₀) (Y : M z₀) (f : HypKFull k inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φk f.w * Y +
    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * lam l).sum

/-- The ratio sum's derivative: `Σ c·(logDeriv u − logDeriv v)`, for nonzero conjugates. -/
theorem ratioSum_deriv {τ : Type} (logs : List τ) (c u v lam : τ → M z₀)
    (hc : ∀ l ∈ logs, (c l)′ = 0) (huv : ∀ l ∈ logs, u l ≠ 0 ∧ v l ≠ 0)
    (h : RatioBranches z₀ logs u v lam) :
    ((logs.map fun l => c l * lam l).sum)′ =
      (logs.map fun l => c l * (Differential.logDeriv (u l) - Differential.logDeriv (v l))).sum := by
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨hA, hE⟩ := h l hl
  simp only [Function.comp_apply, Derivation.leibniz, hc l hl, smul_eq_mul]
  have hd : Differential.logDeriv (u l / v l) =
      Differential.logDeriv (u l) - Differential.logDeriv (v l) := by
    unfold Differential.logDeriv
    have hu := (huv l hl).1
    have hv := (huv l hl).2
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul, inv_pow]
    field_simp
  rw [← logDeriv_expAn z₀ hA, hE, hd]
  ring

/-- **(A5b-b, re-review L-2.)** The ratio form is no weaker than the pair form: where A7's pair
branches exist, `lp − lm` is a ratio branch (`AnG` is an additive subgroup and `expAn` is additive
on it). So the ratio headlines' silent set is contained in the pair headlines', and the two
antiderivatives differ by a constant. -/
theorem pair_to_ratio {τ : Type} (logs : List τ) (u v lp lm : τ → M z₀)
    (h : PairBranches z₀ logs u v lp lm) :
    RatioBranches z₀ logs u v (fun l => lp l - lm l) := by
  intro l hl
  obtain ⟨hp, hu, hm, hv⟩ := h l hl
  have hd : lp l - lm l ∈ AnG z₀ := (anSub z₀).sub_mem hp hm
  refine ⟨hd, ?_⟩
  have he : expAn z₀ (lp l - lm l) * expAn z₀ (lm l) = u l := by
    rw [← expAn_add hd hm, sub_add_cancel, hu]
  rw [← hv]
  exact eq_div_of_mul_eq (expAn_ne_zero hm) he

end Ratio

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

/-- **A5b-BSR (v2, M-1 (a)).** A5b-BS in the ratio form. -/
theorem hypB_germ_struct_wr (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : RatioBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lam) :
    w * (antiHypBr z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lam)′ = ι R.srcVal := by
  rw [rischHypB_fullCert prodA prodL inp R hf, HypBFull.val, map_add, map_add,
    certVal_map_w ι w hι, hι, map_mul, antiHypBr, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ,
    ratioSum_deriv z₀ (nzB f.logs) _ _ _ lam (fun l _ => ratCast_deriv z₀ l.c) (fun l hl =>
      ⟨emb_ne_zero z₀ ι (hypB_pair_ne_zero _ hf R l hl).1,
        emb_ne_zero z₀ ι (hypB_pair_ne_zero _ hf R l hl).2⟩) hp,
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

/-- **A5b-KSR (v2, M-1 (a)).** A5b-KS in the ratio form. -/
theorem hypK_germ_struct_wr {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : RatioBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lam) :
    w * (antiHypKr z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lam)′ =
      ι R.srcVal := by
  have hc : ∀ l ∈ nzK f.logs, ((ι.toRingHom.comp R.evK) (LvlK.const l.c))′ = 0 := fun l _ => by
    exact Risch.deriv_eq_zero_of_isAlgebraic (L := M z₀)
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l.c).algHom
        (((ι.toRingHom.comp R.evK).comp LvlK.const).toRatAlgHom))
  rw [rischHypK_fullCert prodA prodL prodK inp R hf, HypKFull.val, map_add, map_add,
    certVal_map_w ι w hι, hι, map_mul, antiHypKr, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ, ratioSum_deriv z₀ (nzK f.logs) _ _ _ lam hc (fun l hl =>
      ⟨emb_ne_zero z₀ ι (hypK_pair_ne_zero _ hf R l hl).1,
        emb_ne_zero z₀ ι (hypK_pair_ne_zero _ hf R l hl).2⟩) hp,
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

/-- **A5b-DS (v2, review L-3).** A5a's structure form with a scale: for any v1 certificate that
`checkTowerIntegral` accepts on `(T, f)`, any differential field `K` with a scaled embedding
`ι : K →ₐ[ℂ] M z₀` and any `ψ : Lvl n →+* K` commuting with the tower's derivation, and any
branches at `φ = ι ∘ ψ`: `w · (antiGerm …)′ = ι (ψ f)`. -/
theorem integral_germ_struct_w {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) {z₀ : ℂ} {K : Type} [Field K] [Differential K]
    [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
    (ψ : Lvl n →+* K) (hψ : ∀ a, ψ (T.D a) = (ψ a)′) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) (hℓ : LogBranches z₀ (ι.toRingHom.comp ψ) c ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp ψ) c ρ) :
    w * (antiGerm z₀ (ι.toRingHom.comp ψ) c ℓ ρ)′ = ι (ψ f) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hK : ∀ a : ℂ, (algebraMap ℂ K a)′ = 0 := fun a => by
    apply (map_eq_zero ι).mp
    rw [hι, AlgHom.commutes, const_deriv, mul_zero]
  have h := checkTowerIntegral_sound_gen T c hc ψ hψ (C := ℂ) hK
  rw [show ψ f = certVal ℂ ψ c from h.trans rfl, certVal_map_w ι w hι,
    certVal_eq_antiGerm_deriv z₀ _ c ℓ ρ hℓ hρ]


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

/-- **D-T (v2, review L-2).** The germ of `t = tan(qz/2)` at `z₀` in `D`'s structure:
`−i(u − 1)/(u + 1)` with `u = expAn (i·q·z)` (`D.toExpLog`'s `E` is `expAn`). -/
def tGerm {z₀ : ℂ} (D : ExpDomain z₀) (q : ℚ) : M z₀ :=
  tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) q)

/-- **(v2, review L-2.)** Behind a scaled embedding with `w = (t′)⁻¹`, an element with derivative `1`
is mapped to `t` plus a constant: the realization's `x` is read at `t(z) + c`. -/
theorem ev_x_offset {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    (ι : K →ₐ[ℂ] M z₀) (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′) (t : M z₀)
    (hw : w = (t′)⁻¹) (x : K) (hx : x′ = 1) :
    ∃ c : ℂ, ι x = t + algebraMap ℂ (M z₀) c := by
  have h := hι x
  rw [hx, map_one] at h
  have hd : (ι x)′ = t′ := by
    have h1 : (ι x)′ = w⁻¹ := eq_inv_of_mul_eq_one_right h.symm
    rw [h1, hw, inv_inv]
  obtain ⟨c, hc⟩ := constants z₀ (ι x - t) (by rw [map_sub, hd, sub_self])
  exact ⟨c, by rw [hc]; ring⟩

/-- **(v2, L-2.)** In a `D`-stable subfield `F ⊆ M z₀` with the restricted structure, the scale
`wOf` computed in `F` is `(tGerm′)⁻¹`, when `F` holds `u`'s exponential (as `scaled_setup`'s
`σ(i·q)·X ∈ S.A` gives for the restricted structure). -/
theorem coe_wOf {z₀ : ℂ} (D : ExpDomain z₀) (F : IntermediateField ℂ (M z₀))
    (hF : ∀ z ∈ F, z′ ∈ F) (σF : QI →+* F) (hσ : ∀ c, (σF c : M z₀) = σZ z₀ c) (XF : F)
    (hX : (XF : M z₀) = X z₀) (q : ℚ)
    (hmem : D.toExpLog.E ((σF (ι * (q : QI)) * XF : F) : M z₀) ∈ F) :
    let _ := restrictDifferential F hF
    ((wOf σF (restrictExpLog D.toExpLog F hF) XF q : F) : M z₀) = ((tGerm D q)′)⁻¹ := by
  let _ := restrictDifferential F hF
  have hu := restrictExpLog_E D.toExpLog F hF _ hmem
  have ht : F.val (tOf σF (uOf σF (restrictExpLog D.toExpLog F hF) XF q)) = tGerm D q := by
    simp only [tOf, uOf, tGerm, map_div₀, map_mul, map_neg, map_sub, map_add, map_one]
    change -((σF ι : F) : M z₀) * (((restrictExpLog D.toExpLog F hF).E _ : F) - 1) /
      (((restrictExpLog D.toExpLog F hF).E _ : F) + 1) = _
    rw [show σF ι * σF (q : QI) * XF = σF (ι * (q : QI)) * XF by rw [map_mul], hu]
    simp [hσ, hX]
  change F.val ((tOf σF (uOf σF (restrictExpLog D.toExpLog F hF) XF q))′)⁻¹ = _
  rw [map_inv₀, show F.val ((tOf σF (uOf σF (restrictExpLog D.toExpLog F hF) XF q))′) =
    (F.val (tOf σF (uOf σF (restrictExpLog D.toExpLog F hF) XF q)))′ from rfl, ht]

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
def TrigG0Reads (e : ExprK QI) (q : ℚ) (inp : G0Input) {g : Lvl inp.m} (ic : TowerIntegralCert inp.T g)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : OrigRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ → RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ →
          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TH.** As D-TG0 for a Hyp complete certificate (A7's `antiHyp`). -/
def TrigHypReads (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TB.** As D-TH for a HypB complete certificate (pair branches over the contributing terms). -/
def TrigHypBReads (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypBFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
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
def TrigHypKReads {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : ExprK QI) (q : ℚ)
    (inp : HypInput) (f : HypKFull k inp) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealizationK k inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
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

/-- **D-TBR (v2, M-1 (a)).** D-TB in the ratio form (one branch per term, of `u⁺/u⁻`). -/
def TrigHypBReadsR (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypBFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          RatioBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lam →
          (antiHypBr z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lam)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TKR (v2, M-1 (a)).** D-TK in the ratio form. -/
def TrigHypKReadsR {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : ExprK QI) (q : ℚ)
    (inp : HypInput) (f : HypKFull k inp) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealizationK k inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          RatioBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lam →
          (antiHypKr z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lam)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt


/-- **D-TD (v2, review L-3).** The trig `direct` headline's conclusion, for the run's
representation `o` of `e_t` and its v1 certificate `c`: as D-TG0, with the run's map `ψ` of `o`'s
tower (commuting with the derivation) in place of a realization; in the existence half `ψ` reads
`x` as `t` exactly (`ι (ψ x) = tGerm`). -/
def TrigDirectReads (e : ExprK QI) (q : ℚ) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ ψ : Lvl o.n →+* K, (∀ a, ψ (o.T.D a) = (ψ a)′) ∧ ι (ψ (Lvl.x o.n)) = tGerm D q ∧
          ι (ψ o.top) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ ψ : Lvl o.n →+* K, (∀ a, ψ (o.T.D a) = (ψ a)′) →
        ι (ψ o.top) = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl o.n → M z₀) (ρ : RootSumX o.n → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp ψ) c ℓ → RootBranches z₀ (ι.toRingHom.comp ψ) c ρ →
          (antiGerm z₀ (ι.toRingHom.comp ψ) c ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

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
          F) : M z₀) = ((wOf σF SF XF p.q : F) : M z₀) * mk z₀ (cvalL L e) hF.meromorphicAt ∧
        ((wOf σF SF XF p.q : F) : M z₀) = ((tGerm D p.q)′)⁻¹ := by
  obtain ⟨hdef, hF, hev⟩ := kbridge z₀ L D e hk.hL hk.hnz hk.hexp hk.hlogA
  have hFs := valFieldK_stable (C := ℂ) (const_deriv z₀) (σZ z₀) (σZ_const z₀) D.toExpLog
    (X z₀) (X_deriv z₀) e hdef
  obtain ⟨hcF, hCF, hσF, hXF, hgenF, hdefF, hevF⟩ :=
    valFieldK_model (C := ℂ) (const_deriv z₀) (constants_range z₀) (σZ z₀) (σZ_const z₀)
      D.toExpLog (X z₀) (X_deriv z₀) e hdef
  let _ := restrictDifferential (valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) hFs
  obtain ⟨hw, -, -, hevM, -, hA, -⟩ := scaled_setup hCF _ hσF _ _ hXF e hdefF p hp
  refine ⟨hdef, hF, _, hFs, _, _, _, hw,
    routeTrig3_integral (C := ℂ) pr pr2 e hcF hCF _ hσF _ _ hXF hgenF hdefF p hp hv, ?_, ?_⟩
  · rw [hevM]
    change (((_ : valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) * _ :
      valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) : M z₀) = _
    rw [IntermediateField.coe_mul, hevF, hev]
  · exact coe_wOf D _ hFs _ (fun _ => rfl) _ rfl p.q hA.2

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
    TrigG0Reads e p.q (pE.toG0 s) ic z₀ L D := by
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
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
    TrigHypReads e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; cases r with
    | integral _ _ _ => rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
      let _ := restrictDifferential K' hK'
      refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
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
    TrigHypBReads e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (nq.q.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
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
    TrigHypKReads e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 p.et pE hpE nq hq s o r hr
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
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
    TrigHypReads e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 p.et _ h2).symm
  obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr p.et pE hpE hk' hn s r h1
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; cases r with
    | integral _ _ _ => rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
      let _ := restrictDifferential K' hK'
      refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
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
    TrigHypBReads e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 p.et pE hpE hk' hn s r h2
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (pE.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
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
    TrigHypKReads e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 p.et pE hpE hk' hn s o r h2
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_w ι w hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-! ### The ratio headlines (v2, review M-1 (a)) -/

/-- **A5b-TBR.** A5b-TB in the ratio form. -/
theorem trig_hypB_germR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReadsR e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lam hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (nq.q.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · subst hrc
    have h := hypB_germ_struct_wr ι w hι _ _ _ hf R ℓ ρ lam hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TKR.** A5b-TK in the ratio form. -/
theorem trig_hypK_germR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReadsR e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 p.et pE hpE nq hq s o r hr
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lam hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_wr ι w hι _ _ _ _ hf R ℓ ρ lam hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h
/-- **A5b-TB0R.** A5b-TB0 in the ratio form. -/
theorem trig_hypB_germ_baseR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r))
    {f : HypBFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReadsR e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 p.et pE hpE hk' hn s r h2
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lam hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (pE.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · subst hrc
    have h := hypB_germ_struct_wr ι w hι _ _ _ hf R ℓ ρ lam hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TK0R.** A5b-TK0 in the ratio form. -/
theorem trig_hypK_germ_baseR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r))
    {f : HypKFull (QF o.d) (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReadsR e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 p.et pE hpE hk' hn s o r h2
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lam hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_wr ι w hι _ _ _ _ hf R ℓ ρ lam hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TD (v2, review L-3; the trig `direct` headline).** If `routeExpr3` answers `integral`
on `e_t` through `integrateExpr` (radical-free inputs, e.g. `sec x`, `cos x`), then at any `z₀` and
every `(L, D)` meeting `kbridge`'s hypotheses on `e`, `TrigDirectReads` holds. The existence half is
the run's own representation in `Scaled (M z₀) w` at `t` (`repOf_sound`, `scaled_setup`).

`hr` documents which answer is read; the proof does not use it (ADR 0042's decision 3: `hr` is
passed through only). The statement holds for any checked `(rc, o, h, c)`, as rule 9c asks
(re-review L-3). -/
theorem trig_direct_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigDirectReads e p.q o c z₀ L D := by
  have _ := hr
  obtain ⟨hdef, hF, hev⟩ := kbridge z₀ L D e hk.hL hk.hnz hk.hexp hk.hlogA
  obtain ⟨hw, ht1, hdefM, hevM, -⟩ :=
    scaled_setup (C := ℂ) (constants_range z₀) (σZ z₀) (σZ_const z₀) D.toExpLog (X z₀)
      (X_deriv z₀) e hdef p hp
  set w₀ := wOf (σZ z₀) D.toExpLog (X z₀) p.q
  have : CharZero (Scaled (M z₀) w₀) := (Scaled.ringEquiv w₀).toRingHom.charZero
  obtain ⟨φ, hφ, htop⟩ := (repOf_sound p.et rc o h).2.2 (D.toExpLog.scale w₀)
    (Scaled.of (tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) p.q))) ht1 hdefM
  refine ⟨hdef, hF, ⟨Scaled (M z₀) w₀, _, _, _, valAlg w₀, w₀, hw, rfl, fun _ => rfl, φ, hφ.1,
    ?_, ?_⟩, fun K _ _ _ ι w hw' hι ψ hψ hR ℓ ρ hℓ hρ => ?_⟩
  · change (φ (Lvl.x o.n)).val = _
    rw [hφ.2.1]; rfl
  · change (φ o.top).val = _
    rw [htop, hevM, ← hev]
  · have h' := integral_germ_struct_w c hc ι w hι ψ hψ ℓ ρ hℓ hρ
    rw [hR] at h'
    exact mul_left_cancel₀ hw' h'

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

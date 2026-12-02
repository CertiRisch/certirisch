import Risch.S2b.K1.Residue
import Risch.S2b.K1.Levels
import Risch.S2b.B1K
import Risch.QLog.Stages
import Risch.QLog.Headline
import Risch.S2b.Total

/-!
# E1b-K2 (ii): the run with a complete finder emits no root sum on a `K₀`-log-form input

`runXE (RunParamsE.dynOrc F orc)` (any oracle, `F` complete) on a regular tower: what each stage
leaves (the IPP remainder at a log level, the Laurent `t⁰` coefficient at an exp level) is again in
`K₀`-log form one level down (`k0log_log_descent`, `k0log_laurent_coeff0`), and each stage emits no
root sum (`logStageK_dynR_roots_nil`, `expLogStageK_dynR_roots_nil`). The port of K1's
`runUW_roots_nil`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.S2b.K1

open Polynomial Risch.Roots Risch.S2 Risch.Run Risch.QLog Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

section Gen
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

theorem k0log_logSumF (ι : K₀ →+* K) (tp : Poly K) (logs : List (K₀ × Frac K)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    IsK₀LogForm (Frac.C.comp ι) (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum := by
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  induction logs with
  | nil => simpa using IsK₀LogForm.deriv (ι := Frac.C.comp ι) (0 : Frac K)
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (IsK₀LogForm.cmul_logDeriv (ιK := Frac.C.comp ι) a.1 a.2).add ih

theorem k0log_ippNextX (ι : K₀ →+* K) (η₀ : K) (p : Poly K) (b c : K)
    (hp : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      IsK₀LogForm (Frac.C.comp ι) (Frac.mk (RatFn.ofPoly p))) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
    IsK₀LogForm (Frac.C.comp ι) (Frac.mk (RatFn.ofPoly (ippNextX η₀ p b c))) := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  unfold ippNextX
  change IsK₀LogForm _ (Run.ofP _)
  rw [Exp.OracleSpec.ofP_sub', Exp.ofP_polyDM'']
  exact hp.sub (IsK₀LogForm.deriv _)

theorem ippLoop_k0log [ToRat K] [FastResultant K] (ι : K₀ →+* K) (η₀ : K) (LI : K → LIAnswer K) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K) (a₀ : K) (acc' : Frac K),
      ippLoop η₀ LI fuel p acc = .done a₀ acc' →
      (letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩;
        IsK₀LogForm (Frac.C.comp ι) (Frac.mk (RatFn.ofPoly p))) →
      (letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩;
        IsK₀LogForm (Frac.C.comp ι) (Frac.C a₀))
  | 0, _, _, _, _, h, _ => by cases h
  | fuel + 1, p, acc, a₀, acc', h, hp => by
    unfold ippLoop at h
    split_ifs at h with h0
    · cases h
      rw [← ofP_natDegree_zero p h0]; exact hp
    · split at h
      · split_ifs at h
        exact ippLoop_k0log ι η₀ LI fuel _ _ a₀ acc' h (k0log_ippNextX ι η₀ p _ _ hp)
      · cases h
      · cases h

/-- What a log stage's checked `ok` without root sums leaves is in the form. -/
theorem checkOkK_rem_k0log (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    {p : Poly K} (h : checkOkK ι η₀ f v₀ logs [] = some p)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      IsK₀LogForm (Frac.C.comp ι) f) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
    IsK₀LogForm (Frac.C.comp ι) (Frac.mk (RatFn.ofPoly p)) := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  obtain ⟨-, e⟩ := checkOkK_eq ι η₀ f v₀ logs [] h
  have hp : Frac.mk (RatFn.ofPoly p) =
      f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum := by
    rw [e, List.map_nil, List.sum_nil]; ring
  rw [hp]
  exact (hf.sub (IsK₀LogForm.deriv v₀)).sub (k0log_logSumF ι _ logs)

/-- What an exp stage's checked `ok` without root sums leaves (its Laurent part) is in the form. -/
theorem checkOkEK_rem_k0log (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    {s : Finset ℤ} {a : ℤ → K} (h : checkOkEK ι η₀ f v₀ logs [] = some (s, a))
    (hf : letI : Differential (Frac K) :=
        ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩
      IsK₀LogForm (Frac.C.comp ι) f) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩
    IsK₀LogForm (Frac.C.comp ι) (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i) := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩
  obtain ⟨-, e, -⟩ := checkOkEK_eq ι η₀ f v₀ logs [] h
  have hp : ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i =
      f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum := by
    rw [e, List.map_nil, List.sum_nil]; ring
  rw [hp]
  exact (hf.sub (IsK₀LogForm.deriv v₀)).sub (k0log_logSumF ι _ logs)

end Gen

end Risch.S2b.K1

namespace Risch.S2b.E1b
open Polynomial Risch.Roots Risch.S2 Risch.Run Risch.QLog Risch.Exp Risch.S2b.K1
open CompPoly (CPolynomial)
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

section RunRoots
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **E1b-K2 (ii). No root sum on a `K₀`-log-form input**: `runXE (dynOrc F orc)`, any oracle,
`F` complete, on a regular tower (the port of `runUW_roots_nil`). -/
theorem runXE_dynOrc_roots_nil (F : RootFinder K₀) (hF : F.Complete) (orc : ElemOracleFamK K₀) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → ∀ f : LvlK K₀ n,
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      ∀ v logs roots, runXE (RunParamsE.dynOrc F orc) T f = .int v logs roots → roots = []
  | 0, .base, _, f, hf, v, logs, roots, h => by
    letI : Differential K₀ := ⟨0⟩
    change baseRunK (fun f => logStageK (RingHom.id K₀)
      (@FactorProducer.dynR K₀ _ _ K₀ _ _ (selfConst K₀) F) 1 f) f = _ at h
    unfold baseRunK at h
    split at h
    · rename_i v₀ logs₀ roots₀ hs
      split at h
      · cases h
        exact @logStageK_dynR_roots_nil K₀ _ _ _ K₀ _ _ _ _ (selfConst K₀) (RingHom.id K₀)
          selfConst_lawful F hF 1 f hf _ _ _ hs
      · cases h
    · cases h
    · cases h
  | _, .snoc T (.log u hu), hreg, f, hf, v, logs, roots, h => by
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    have hT := IsRegularTowerK.of_snoc hreg
    obtain ⟨v₀, logs₀, roots₀, p, a₀, acc, v', logs', roots', hs, hc, hip, hd, -, -, rfl⟩ :=
      stepRunK_int _ _ _ _ _ _ h
    have hr0 := logStageK_dynR_roots_nil (lvlToConst_lawful _) F hF _ (ofLK f) hf hs
    subst hr0
    have hp := checkOkK_rem_k0log _ _ _ _ _ hc hf
    have ha := ippLoop_k0log _ _ _ _ _ _ _ _ hip hp
    have ha' := k0log_log_descent T u hu hreg a₀ ha
    rw [runXE_dynOrc_roots_nil F hF orc T hT a₀ ha' v' logs' roots' hd]
    rfl
  | _, .snoc T (.exp b0), hreg, f, hf, v, logs, roots, h => by
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    have hT := IsRegularTowerK.of_snoc hreg
    obtain ⟨v₀, logs₀, roots₀, s, a, v', logs', roots', y, hs, hc, hd, -, -, -, rfl⟩ :=
      stepExpK_int _ _ _ _ _ _ h
    have hr0 := expLogStageK_dynR_roots_nil (lvlToConst_lawful _) F hF _ (ofLK f) hf hs
    subst hr0
    have hL := checkOkEK_rem_k0log _ _ _ _ _ hc hf
    have ha := k0log_laurent_coeff0 (LvlK.cst _) (hιK T) (T.D b0) (IsK₀LogForm.deriv b0) s a hL
    rw [runXE_dynOrc_roots_nil F hF orc T hT (a 0) ha v' logs' roots' hd]
    rfl

end RunRoots

end Risch.S2b.E1b

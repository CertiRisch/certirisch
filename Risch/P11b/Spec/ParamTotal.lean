import Risch.P11b.Spec.ExpTotal
import Risch.P11b.Spec.ExpLI
import Risch.Exp.Spec.LogLevelDriverSpec

/-!
# P11b: the parametric drivers answer (S2, `drvs_param_ne_none`)

* `viaWeak_isSome`: weak normalization answers when its inner solver does (with checked
  answers), for `q ≠ 0` (`check_divQ`).
* `paramExpX0_isSome`, `paramExpX_isSome`: the exp level answers, given a level below that
  answers with checked answers.
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open scoped Differential

set_option linter.unusedSectionVars false

/-- **Weak normalization answers** when the inner solver always does, with checked answers. -/
theorem viaWeak_isSome {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}
    (tp q : Poly K) (hq : q ≠ 0)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (hsolve : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
      ∀ (f' : Frac K) (m : ℕ) (g' : Fin m → Frac K), ∃ a qs, solve f' g' = some (a, qs) ∧
        ansCheckX f' g' a = true)
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∃ a qs, viaWeak tp q solve f g = some (a, qs) ∧ ansCheckX f g a = true := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have hqf : (Run.ofP q : Frac K) ≠ 0 := fun h0 =>
    hq (ofP_injective'' (by rw [h0, OracleSpec.ofP_zero']))
  unfold viaWeak
  dsimp only
  simp only [hqf, ↓reduceIte]
  by_cases h1 : q = 1
  · simp only [h1, ↓reduceIte]
    exact hsolve f m g
  · simp only [h1, ↓reduceIte]
    obtain ⟨a, qs, ha, hc⟩ := hsolve (f - Frac.derivation tp (Run.ofP q) / Run.ofP q) m
      (fun i => Run.ofP q * g i)
    rw [ha]
    dsimp only
    have hchk : ansCheckX f g ⟨a.r, fun j => a.f j / Run.ofP q, a.s, a.A,
        fun l => a.W l / Run.ofP q⟩ = true :=
      (ansCheckX_iff _ _ _).mpr (check_divQ f g _ hqf a ((ansCheckX_iff _ _ _).mp hc))
    simp only [hchk, ↓reduceIte]
    exact ⟨_, _, rfl, hchk⟩

section Exp

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- **The exp level's front end and core answer** (S2 at an exp level, before weak
normalization), given a level below that answers with checked answers. -/
theorem paramExpX0_isSome (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (below : BelowP T')
    (hbelow : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    ∃ r, paramExpX0 orc T' b0 below f g = some r := by
  classical
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨F, hF⟩ := expND_isSome T' b0 f g
  obtain ⟨⟨nS, qs₁⟩, hsd⟩ := sdStage_isSome T' b0 orc hc hreg F
  obtain ⟨⟨nD, qs₂⟩, hbd⟩ := bdStage_isSome T' b0 orc hc hreg (expBD T' b0 F nS)
  let C := AlgebraicClosure ℚ
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hD : ∀ x, emb C n (T'.D x) = (emb C n x)′ := fun x => emb_D C T' x
  have hηm := not_isLogDerivRadical_emb T' b0 hreg C
  have hpη : pm (emb C n) (Kind.exp.tp (T'.D b0)) = Polynomial.C (emb C n (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  have hnc : ModelNoNewConstants (pm (emb C n) (Kind.exp.tp (T'.D b0))) := by
    rw [hpη]; exact modelNoNewConstants_of_hyperexp _ hηm
  have hback := expFront_back T' b0 (emb C n) hD orc f g F hF hsd nD.toNat
  obtain ⟨hD0, -, hh0, -, -⟩ := expND_facts T' b0 (emb C n) f g F hF
  obtain ⟨-, -, -, -, haF, -, -⟩ := expND_eq_some T' b0 f g F hF
  obtain ⟨hA, -, -, hH, -⟩ := expBD_fields T' b0 F nS
  have ha0 : (expBD T' b0 F nS).A ≠ 0 := by
    intro h0
    have h1 := congrArg (pm (emb C n)) h0
    rw [hA, haF, pm_mul, pm_mul, pm_pow, pm_X, pm_zero] at h1
    exact mul_ne_zero (mul_ne_zero hD0 hh0) (pow_ne_zero _ X_ne_zero) h1
  have hH0 : (expBD T' b0 F nS).H ≠ 0 := by
    intro h0
    have h1 := congrArg (pm (emb C n)) h0
    rw [hH, pm_mul, pm_pow, pm_X, pm_zero] at h1
    exact mul_ne_zero hh0 (pow_ne_zero _ X_ne_zero) h1
  obtain ⟨r, hr⟩ := coreG_isSome (emb C n) hD Kind.exp (T'.D b0) below hbelow hnc (ofL f)
    (fun i => ofL (g i)) _ hback ha0 hH0
  refine ⟨(r.1, qs₁ ++ qs₂ ++ r.2.map (PLDQ.lift (.exp b0))), ?_⟩
  unfold paramExpX0
  rw [hF]
  dsimp only
  rw [hsd]
  dsimp only
  rw [hbd]
  dsimp only
  rw [hr]
  rfl

/-- **S2 at an exp level** (`paramExpX`: weak normalization, then `paramExpX0`), with checked
answers. -/
theorem paramExpX_isSome (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (below : BelowP T')
    (hbelow : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
    ∃ a qs, paramExpX orc T' b0 below f g = some (a, qs) ∧
      ansCheckX (ofL f) (fun i => ofL (g i)) a = true := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hq0 : (weakNormWit (T'.D b0) (ofL f)).1 ≠ 0 :=
    weakNormWitG_fst_ne_zero _ _ (fun d hd h0 => by
      have := (Risch.Exp.splitWitExp_check (T'.D b0) hη d hd).2.1
      rw [h0, CompPoly.CPolynomial.toPoly_zero] at this
      exact this (dvd_zero _)) _
  have hsolve : letI : Differential (Frac (Lvl n)) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)⟩
      ∀ (f' : Frac (Lvl n)) (M : ℕ) (g' : Fin M → Frac (Lvl n)), ∃ a qs,
        paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i)) = some (a, qs) ∧
          ansCheckX f' g' a = true := by
    intro f' M g'
    obtain ⟨⟨a, qs⟩, ha⟩ := paramExpX0_isSome T' b0 orc hc hreg below hbelow (toL f')
      (fun i => toL (g' i))
    exact ⟨a, qs, ha, paramExpX0_ansCheck T' b0 orc below _ _ a qs ha⟩
  rw [paramExpX_eq]
  exact viaWeak_isSome (Q := PLDQ (T'.snoc (.exp b0))) _ _ hq0
    (fun f' _ g' => paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i))) hsolve (ofL f) _

end Exp

end Risch.P11b

import Risch.S2b.K1.Drv
import Risch.S2b.K1.Front
import Risch.P11b.Spec.BaseTotal
import Risch.P11b.Spec.LogDeriv3Total
import Risch.P11b.Spec.RunWAll

/-!
# E1b-T2: the drivers over `K₀` answer, first pieces (ports of `Risch.P11b`'s `BaseTotal`,
`LogDeriv3Total` and the structural checks of `RunWAll`)

* `weakNormWitGK_fst_ne_zero`: the weak normalizer's `q` is nonzero (the only fact about it the
  drivers' totality uses; no completeness of `ops.posIntRoots`, no N4).
* `baseParamXK_isSome`, `baseParamWK_isSome`: the base level answers, with checked answers.
* `logDeriv3K_yes`, `logDeriv3K_ne_none`: P9b's `yes` is exact, and P9b answers on a regular tower,
  given a correct oracle and lawful readers.
-/

namespace Risch.S2b.K1

open Polynomial Risch.Rde Risch.Run Risch.Exp Risch.P11b
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## The weak normalizer's `q` is nonzero -/

section WN

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]

/-- **The weak normalizer's `q` over `K₀` is nonzero** (`weakNormWitG_fst_ne_zero` with `ops`):
a product of powers of nonzero gcds, for any `ops` (whatever roots `ops.posIntRoots` lists). -/
theorem weakNormWitGK_fst_ne_zero (ops : Risch.S2b.ExpOps K₀ K) (tp : Poly K)
    (split : Poly K → SplitEvX K) (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).dn ≠ 0) (f : Frac K) :
    (Risch.S2b.weakNormWitGK ops tp split f).1 ≠ 0 := by
  -- the generic `Poly` lemmas below carry an unused `ToRat` argument
  let _ : ToRat K := ⟨fun _ => none⟩
  have hd1 : (Risch.S2b.weakNormEvForGK ops tp split f).g2.qa ≠ 0 := by
    show (gcdWit (gcdWit (split f.1.den).dn (Poly.polyDM tp (split f.1.den).dn)).qa
      (gcdWit (split f.1.den).dn (Poly.polyDM tp (split f.1.den).dn)).g).qa ≠ 0
    have hdn := hsplit _ f.1.den_ne_zero
    have h1 := (gcdWit_check (split f.1.den).dn (Poly.polyDM tp (split f.1.den).dn)).1
    simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h1
    have h2 := (gcdWit_check (gcdWit (split f.1.den).dn (Poly.polyDM tp (split f.1.den).dn)).qa
      (gcdWit (split f.1.den).dn (Poly.polyDM tp (split f.1.den).dn)).g).1
    simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h2
    intro h0
    apply hdn
    rw [h1.1.1, h2.1.1, h0, mul_zero, mul_zero]
  unfold Risch.S2b.weakNormWitGK
  simp only
  split_ifs
  · exact one_ne_zero
  · exact foldl_mul_ne_zero (fun n : ℚ => CompPoly.CPolynomial.gcdU
      ((Risch.S2b.weakNormEvForGK ops tp split f).a - CompPoly.CPolynomial.C (n : K) *
        Poly.polyDM tp (Risch.S2b.weakNormEvForGK ops tp split f).g2.qa)
        (Risch.S2b.weakNormEvForGK ops tp split f).g2.qa ^ n.num.toNat)
      (fun n => poly_pow_ne_zero (gcdU_ne_zero_of_right hd1) _) _ _
      one_ne_zero

end WN

/-! ## The base level -/

section Base

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]

set_option maxHeartbeats 1600000 in
/-- **The base level answers** (`baseParamXK`, any `f`), with a checked answer (the port of
`baseParamX_isSome`). -/
theorem baseParamXK_isSome {m : ℕ} (f : Frac K₀) (g : Fin m → Frac K₀) :
    letI : Differential K₀ := ⟨0⟩
    letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
    ∃ a, baseParamXK f g = some a ∧ ansCheckX f g a = true := by
  let _ : Differential K₀ := ⟨0⟩
  let _ : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  have hh := monicP_ne_zero (pm_hExecG (RingHom.id K₀) f.1.den (lcmL fun i => (g i).1.den)
    f.1.den_ne_zero (lcmL_ne_zero _)).1
  unfold baseParamXK
  dsimp only
  split_ifs with h0 hE hchk
  · exact absurd h0 hh
  · exact absurd hE (lcmL_ne_zero _)
  · exact ⟨_, rfl, hchk⟩
  · exfalso
    apply hchk
    rw [ansCheckX_iff]
    refine ⟨fun l j => ?_, fun j => ?_⟩
    · show Frac.derivation _ (Frac.C _) = 0
      rw [Frac.derivation_C]
      show Frac.C ((0 : Derivation ℤ K₀ K₀) _) = 0
      rw [Derivation.zero_apply, map_zero]
    · exact coeffRows_sum _ _ j

/-- **The base level answers after weak normalization** (`baseParamWK`, any `ops`), with a checked
answer. -/
theorem baseParamWK_isSome (ops0 : Risch.S2b.ExpOps K₀ K₀) {m : ℕ} (f : Frac K₀)
    (g : Fin m → Frac K₀) :
    letI : Differential K₀ := ⟨0⟩
    letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
    ∃ a, baseParamWK ops0 f g = some a ∧ ansCheckX f g a = true := by
  let _ : Differential K₀ := ⟨0⟩
  have hq0 : (Risch.S2b.weakNormWitGK ops0 (CPolynomial.C 1) (splitWit (CPolynomial.C 1)) f).1 ≠ 0 :=
    weakNormWitGK_fst_ne_zero _ _ _ (fun _ hd => hd) _
  have hsolve : letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
      ∀ (f' : Frac K₀) (M : ℕ) (g' : Fin M → Frac K₀), ∃ a qs,
        (baseParamXK f' g').map (fun a => (a, ([] : List Unit))) = some (a, qs) ∧
          ansCheckX f' g' a = true := by
    intro f' M g'
    obtain ⟨a, ha, hc⟩ := baseParamXK_isSome f' g'
    exact ⟨a, [], by rw [ha]; rfl, hc⟩
  obtain ⟨a, qs, ha, hc⟩ := viaWeak_isSome (Q := Unit) _ _ hq0
    (fun f' _ g' => (baseParamXK f' g').map fun a => (a, [])) hsolve f g
  refine ⟨a, ?_, hc⟩
  unfold baseParamWK
  dsimp only
  rw [ha]
  rfl

end Base

/-! ## P9b over `K₀` -/

section LD

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

/-- **P9b's `yes` is exact** (structural: every `yes` is re-checked; any oracle). -/
theorem logDeriv3K_yes (orc : ElemOracleFamK K₀) : ∀ {n : ℕ} (T : TowerK K₀ n) (α z : LvlK K₀ n)
    (qs : List (PLDQ T)), logDeriv3K orc T α = some (.yes z, qs) → z ≠ 0 ∧ α = T.D z / z
  | 0, .base, α, z, qs, h => by
    simp only [logDeriv3K] at h
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    simp only [logDerivOK] at ha
    split at ha
    · split_ifs at ha with h1 h2
      · cases ha
      · cases ha
        exact h2
    · cases ha
    · cases ha
  | _, .snoc T' (.log u hu), α, z, qs, h => by
    simp only [logDeriv3K] at h
    split at h
    · split_ifs at h with hd
      · cases h
      split at h
      · split_ifs at h with hc
        cases h
        exact hc
      · cases h
      · cases h
    · cases h
    · cases h
  | _, .snoc T' (.exp b0), α, z, qs, h => by
    simp only [logDeriv3K] at h
    split at h
    · split_ifs at h with hd
      · cases h
      split at h
      · split_ifs at h with hc
        cases h
        exact hc
      · cases h
      · cases h
    · cases h
    · cases h

/-- **P9b answers on a regular tower over `K₀`** (S8b over `K₀`; the port of `logDeriv3_ne_none`),
given a correct oracle and lawful readers. -/
theorem logDeriv3K_ne_none (orc : ElemOracleFamK K₀) (hc : Risch.S2b.E1b.OracleCorrectAllK orc)
    (hL0 : OracleSpec.ToRatLawful K₀) (hL : ∀ n, OracleSpec.ToRatLawful (LvlK K₀ n)) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → ∀ α : LvlK K₀ n, logDeriv3K orc T α ≠ none
  | 0, .base, _, α => by
    let _ : Differential K₀ := ⟨0⟩
    have hs := stripG_ne_none hL0 (CompPoly.CPolynomial.C 1) (ofL0K α)
    have e : strip0K α = stripG (CompPoly.CPolynomial.C 1) (ofL0K α) := rfl
    simp only [logDeriv3K, logDerivOK, e]
    rcases h : stripG (CompPoly.CPolynomial.C 1) (ofL0K α) with _ | _ | ⟨z₁, r⟩
    · exact absurd h hs
    · simp
    · obtain ⟨hz₁, hr⟩ := OracleSpec.stripG_some _ h
      dsimp only
      split_ifs with hr0 hcond
      · simp
      · simp
      · exfalso
        apply hcond
        refine ⟨hz₁, ?_⟩
        rw [not_not.mp hr0, OracleSpec.ofP_zero', sub_eq_zero] at hr
        exact hr
  | _, .snoc T' (.log u hu), hreg, α => by
    let _ : Differential (LvlK K₀ _) := ⟨T'.D⟩
    have hreg' := hreg.of_snoc
    have e : stripLK T' (CompPoly.CPolynomial.C (T'.D u / u)) α =
        stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofLK α) := rfl
    have hs := stripG_ne_none (hL _) (CompPoly.CPolynomial.C (T'.D u / u)) (ofLK α)
    simp only [logDeriv3K, e]
    rcases h : stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofLK α) with _ | _ | ⟨z₁, r⟩
    · exact absurd h hs
    · simp
    · dsimp only
      by_cases hd : r.natDegree ≠ 0
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        have ih := logDeriv3K_ne_none orc hc hL0 hL T' hreg' (r.coeff 0)
        rcases hb : logDeriv3K orc T' (r.coeff 0) with _ | ⟨ans, qs⟩
        · exact absurd hb ih
        cases ans with
        | yes z₀ =>
          obtain ⟨hz₀, hrz⟩ := logDeriv3K_yes orc T' _ z₀ qs hb
          obtain ⟨hz₁, hr'⟩ := OracleSpec.stripG_some _ h
          have hck := ld_log_check (CompPoly.CPolynomial.C (T'.D u / u)) (ofLK α) z₁ r hz₁ hr'
            (by omega) z₀ hz₀ hrz
          dsimp only
          split_ifs with hcond
          · simp
          · exact absurd hck hcond
        | no => simp
  | _, .snoc T' (.exp b0), hreg, α => by
    let _ : Differential (LvlK K₀ _) := ⟨T'.D⟩
    have hreg' := hreg.of_snoc
    have hη := not_radical_of_regular_expK T' b0 hreg
    have e : stripLK T' (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) α =
        stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofLK α) := rfl
    have hs := stripG_ne_none (hL _)
      (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofLK α)
    simp only [logDeriv3K, e]
    rcases h : stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofLK α) with
      _ | _ | ⟨z₁, r⟩
    · exact absurd h hs
    · simp
    · dsimp only
      by_cases hd : r.natDegree ≠ 0
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        have hco := hc T' hreg' (T'.D b0) (r.coeff 0) hη
        dsimp only at hco
        rcases hans : orc T' (T'.D b0) (r.coeff 0) with ⟨s, w⟩ | _ | _
        · rw [hans] at hco
          obtain ⟨hw, hrw⟩ := hco
          obtain ⟨hz₁, hr'⟩ := OracleSpec.stripG_some _ h
          have hck := ld_exp_check (T'.D b0) (ofLK α) z₁ r hz₁ hr' (by omega) s w hw hrw
          dsimp only
          split_ifs with hcond
          · simp
          · exact absurd hck hcond
        · simp
        · simp

end LD

end Risch.S2b.K1

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.S2 Risch.S2b

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- **`lvlToRatK` is lawful** (sound and complete on `ℚ`), from `lvlToConst_lawful` and
`spanToRat_lawful`. -/
theorem lvlToRatK_lawful (n : ℕ) :
    @Risch.Exp.OracleSpec.ToRatLawful (LvlK K₀ n) _ _ (lvlToRatK n) := by
  let _ := spanToRatInst K₀
  let _ := lvlToRatK (K₀ := K₀) n
  refine ⟨fun x q h => ?_, fun q => ?_⟩
  · obtain ⟨c, hc, hq⟩ := Option.bind_eq_some_iff.mp h
    have hx := (lvlToConst_lawful (K₀ := K₀) n).sound x c hc
    have hcq : c = (q : K₀) := (spanToRat_lawful (K₀ := K₀)).sound c q hq
    rw [hx, hcq, map_ratCast]
  · show (ToConst.toConst? (q : LvlK K₀ n) : Option K₀).bind spanToRat = some q
    rw [← map_ratCast (LvlK.cst (K := K₀) n) q, (lvlToConst_lawful (K₀ := K₀) n).complete]
    exact (spanToRat_lawful (K₀ := K₀)).ratCast q

/-- **`spanToRat` is lawful** in `OracleSpec`'s form. -/
theorem spanToRat_lawful' : @Risch.Exp.OracleSpec.ToRatLawful K₀ _ _ (spanToRatInst K₀) := by
  let _ := spanToRatInst K₀
  exact (toRatLawful_iff K₀).mp (spanToRat_lawful (K₀ := K₀))

end Risch.S2b.E1b

import Risch.P11b.Spec.PrimFront
import Risch.Run.ToRatSpec

/-!
# P11b: the log level's parametric driver satisfies its contract (S1 at a log level)

* `weakNorm_total_log'`, `wn_model_log`: weak normalization at a log level, in the model.
* `intLimFrom_correct`: the bound's LimitedIntegrate answers are correct in the model (a checked
  `sol`; a non-integer `c` is a true "no" since `t` is primitive; a "no" whose questions fail).
* `ldAns_correct`: P9b's answers are correct in the model (L-2 with `η = 0`).
-/

namespace Risch.P11b

open Polynomial Risch Risch.Exp Risch.Run Risch.Rde WithZero
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

universe u

/-- P11a's `weakNorm_total_log` without its unused `IsLogTower` hypothesis. -/
theorem weakNorm_total_log' {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (weakNormWitG (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u)))
      (ofL f)).2.check (CPolynomial.C (T'.D u / u))
      (ofL f - ofP (Poly.polyDM (CPolynomial.C (T'.D u / u)) (weakNormWitG
        (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u))) (ofL f)).1) /
        ofP (weakNormWitG (CPolynomial.C (T'.D u / u))
          (splitWit (CPolynomial.C (T'.D u / u))) (ofL f)).1) = true := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hnc := OracleSpec.hnc_of_regular T' (.log u hu) hreg (CPolynomial.C (T'.D u / u))
    (fun f => rfl)
  rw [CPolynomial.C_toPoly] at hnc
  exact WN.weakNorm_total_gen _ _
    (fun d hd => splitWit_check (RingHom.id (Lvl n)) (fun _ => rfl) (T'.D u / u) hnc d hd)
    (WN.lvl_hsome T' (IsRegularTower.of_snoc hreg)) (WN.lvl_hsound n) (ofL f)

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0) (C : Type u) [Field C] [IsAlgClosed C]
  [CharZero C]

local notation "φk" => algebraMap (MO C n)[X] (RatFunc (MO C n))

theorem MD_log_eq : MD C (T'.snoc (.log u hu)) =
    (letI : Differential (MO C n) := ⟨MD C T'⟩
    monomialDerivation (φk (pm (emb C n) (Kind.prim.tp (T'.D u / u))))) := by
  letI : Differential (MO C n) := ⟨MD C T'⟩
  show monomialDerivation (RatFunc.C (emb C n (T'.D u / u))) = _
  congr 1
  simp [Kind.tp, pm_C, RatFunc.algebraMap_C]

/-- **Weak normalization at a log level, in the model.** -/
theorem wn_model_log (hreg : IsRegularTower (T'.snoc (.log u hu))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (MO C n) := ⟨MD C T'⟩
    IsWeaklyNormalized (Polynomial.C (emb C n (T'.D u / u)))
      (psiF (emb C n) (ofL f - ofP (Poly.polyDM (CPolynomial.C (T'.D u / u))
        (weakNormWitG (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u)))
          (ofL f)).1) / ofP (weakNormWitG (CPolynomial.C (T'.D u / u))
            (splitWit (CPolynomial.C (T'.D u / u))) (ofL f)).1)) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hc := weakNorm_total_log' T' u hu hreg f
  have hM := weakNormCheck_sound _ _ _
    (WeakNormEvX.check_map (emb C n) (fun x => emb_D C T' x) _ _ _ hc)
  simpa [pm_C, psiF_apply] using hM

/-- The LimitedIntegrate contract (signed off with `paramPrimX_spec`, statements v4). -/
def LiSpec (li : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T'))) : Prop :=
  ∀ f w, letI : Differential (Lvl n) := ⟨T'.D⟩; letI : Differential (MO C n) := ⟨MD C T'⟩
    match li f w with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True

/-- **The bound's LimitedIntegrate answers are correct in the model.** -/
theorem intLimFrom_correct (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (li : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T'))) (hli : LiSpec T' C li)
    (α : Lvl n) (ans : IntLimAns (Lvl n)) (qs : List (PLDQ T'))
    (h : intLimFrom li α (T'.D u / u) = some (ans, qs)) (hq : ∀ q ∈ qs, ¬ q.Holds) :
    letI : Differential (MO C n) := ⟨MD C T'⟩
    (ans.mapR (emb C n)).Correct (emb C n α) (emb C n (T'.D u / u)) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hreg' := IsRegularTower.of_snoc hreg
  have hη₀ := MO_log_not_deriv hreg C
  have hl := hli α (T'.D u / u)
  unfold intLimFrom at h
  split at h
  · rename_i z c qs' hlic
    rw [hlic] at hl
    obtain ⟨hc0, hαz⟩ := hl
    obtain ⟨q, hqc⟩ := hreg' c hc0
    have hrat : ToRat.toRat? c = some q := by
      rw [hqc]; exact lvlToRat_ratCast n q
    rw [hrat] at h
    dsimp only at h
    split_ifs at h with hden
    · cases h
      show emb C n α = ((q.num : ℤ) : MO C n) * emb C n (T'.D u / u) + (emb C n z)′
      have hqn : (q : Lvl n) = ((q.num : ℤ) : Lvl n) := by
        conv_lhs => rw [← (Rat.den_eq_one_iff q).mp hden]
        push_cast; rfl
      rw [hαz, hqc, hqn, map_add, map_mul, map_intCast,
        show emb C n (z′) = (emb C n z)′ from emb_D C T' z]
      ring
    · cases h
      rintro ⟨mm, w, hw⟩
      apply hden
      -- `φα = q·φη₀ + (φz)′ = m·φη₀ + w′`: if `q ≠ m`, `φη₀` is a derivative
      have h1 : emb C n α = (q : MO C n) * emb C n (T'.D u / u) + (emb C n z)′ := by
        show _ = _ + MD C T' (emb C n z)
        rw [hαz, hqc, map_add, map_mul, map_ratCast, ← emb_D]; ring
      by_contra hne
      have hqm : (q : MO C n) - mm ≠ 0 := by
        intro h0
        have : (q : MO C n) = ((mm : ℚ) : MO C n) := by rw [sub_eq_zero.mp h0]; push_cast; rfl
        have hq' : q = mm := Rat.cast_injective this
        exact hne (by rw [hq']; rfl)
      apply hη₀ ((w - emb C n z) / ((q : MO C n) - mm))
      have hcq : ((q : MO C n) - mm)′ = 0 := by
        rw [Derivation.map_sub]
        show MD C T' (q : MO C n) - MD C T' (mm : MO C n) = 0
        rw [derivation_ratCast, Derivation.map_intCast, sub_zero]
      show MD C T' ((w - emb C n z) / ((q : MO C n) - mm)) = _
      have hcq' : MD C T' ((q : MO C n) - mm) = 0 := hcq
      rw [Derivation.leibniz_div_const (MD C T') _ _ hcq', smul_eq_mul, Derivation.map_sub]
      have hw' : MD C T' w = emb C n α - mm * emb C n (T'.D u / u) := by
        have : w′ = emb C n α - mm * emb C n (T'.D u / u) := by rw [hw]; ring
        exact this
      have hz' : MD C T' (emb C n z) = emb C n α - q * emb C n (T'.D u / u) := by
        have : (emb C n z)′ = emb C n α - q * emb C n (T'.D u / u) := by rw [h1]; ring
        exact this
      rw [hw', hz']
      field_simp
      ring
  · rename_i qs' hlino
    rw [hlino] at hl
    cases h
    rintro ⟨mm, w, hw⟩
    exact hl hq ⟨w, (mm : MO C n), Derivation.map_intCast _ mm, by rw [hw]; ring⟩
  · cases h
  · cases h

/-- The P9b contract (S8's form, statements v4 `logDeriv3_spec`). -/
def LdSpec (ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T'))) : Prop :=
  ∀ α, letI : Differential (Lvl n) := ⟨T'.D⟩
    match ld α with
    | some (.yes z, _) => z ≠ 0 ∧ α = T'.D z / z
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ z : Lvl n, z ≠ 0 ∧ α = T'.D z / z
    | none => True

/-- **P9b's answers are correct in the model** (a `no` descends by L-2 with `η = 0`). -/
theorem ldAns_correct (hreg' : IsRegularTower T')
    (ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T'))) (hld : LdSpec T' ld)
    (α : Lvl n) (ans : LogDerivAns (Lvl n)) (qs : List (PLDQ T'))
    (h : ld α = some (ans, qs)) (hq : ∀ q ∈ qs, ¬ q.Holds) :
    letI : Differential (MO C n) := ⟨MD C T'⟩
    (ans.mapR (emb C n)).Correct (emb C n α) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have hl := hld α
  rw [h] at hl
  cases ans with
  | yes z =>
    obtain ⟨hz, hα⟩ := hl
    refine ⟨(_root_.map_ne_zero _).mpr hz, ?_⟩
    show emb C n α = MD C T' (emb C n z) / emb C n z
    rw [← emb_D, ← map_div₀, hα]
  | no =>
    rintro ⟨z, hz, hα⟩
    have hm : IsExpLogDerivElt (emb C n 0) (emb C n α) := ⟨0, z, hz, by rw [hα]; simp; rfl⟩
    obtain ⟨mm, w, hw, hαw⟩ := (isExpLogDerivElt_emb_iff T' hreg' C 0 α).mp hm
    exact hl hq ⟨w, hw, by rw [hαw]; simp⟩

end Risch.P11b

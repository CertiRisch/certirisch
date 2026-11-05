import Risch.P11b.Spec.DrvsQs
import Risch.P11b.Spec.DrvsTotal
import Risch.Run.RischSound

/-!
# P11b: the run's log step over a non-log level (`stepLogW`), sound

* `ippLoop3_spec`: P10's `ippLoop_spec` for the 3-valued IPP. A `no` (LimitedIntegrate's
  unconditional `no`) is `ipp_no`; an `undecided qs` (a conditional `no`) is sound when every
  cited question fails; a `done a₀` remainder is elementary iff `p` is.
* `stepLogW_sound`: `stepLogW`'s `no` and `undecided` are sound, given LimitedIntegrate's `no`
  and `down`'s `no`/`undecided` (Thm 5.8.1 with the 3-valued IPP).
-/

universe u

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  {k : Type u} [Field k] [CharZero k] [Differential k] [DecidableEq k]

/-- **The 3-valued IPP loop is sound.** -/
theorem ippLoop3_spec (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hη₀ : ∀ v : k, v′ ≠ φ η₀) (hnc : ModelNoNewConstants (C (φ η₀))) (hC : ConstantsAlgClosed k)
    (hCF : letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩;
      ConstantsAlgClosed (RatFunc k))
    (Good : Q → Prop) (LI : K → Option (LIAnswer K × List Q))
    (hLI : ∀ lc qs, LI lc = some (.no, qs) → (∀ q ∈ qs, Good q) →
      ¬ ∃ b c : k, c′ = 0 ∧ φ lc = b′ + c * φ η₀) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K),
      letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
      (ippLoop3 η₀ LI fuel p acc = .no →
        ¬ HasElementaryIntegralAnyConstants (RatFunc k) (algebraMap k[X] (RatFunc k) (pm φ p))) ∧
      (∀ qs, ippLoop3 η₀ LI fuel p acc = .undecided qs → qs ≠ [] ∧ ((∀ q ∈ qs, Good q) →
        ¬ HasElementaryIntegralAnyConstants (RatFunc k) (algebraMap k[X] (RatFunc k) (pm φ p)))) ∧
      (∀ a₀ acc', ippLoop3 η₀ LI fuel p acc = .done a₀ acc' →
        (HasElementaryIntegralAnyConstants (RatFunc k) (algebraMap k[X] (RatFunc k) (pm φ p)) ↔
          HasElementaryIntegralAnyConstants (RatFunc k) (RatFunc.C (φ a₀)))) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  intro fuel
  induction fuel with
  | zero => intro p acc; simp [ippLoop3]
  | succ fuel ih =>
    intro p acc
    unfold ippLoop3
    split_ifs with hdeg
    · refine ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun a₀ acc' h => ?_⟩
      cases h
      have h0 : (pm φ p).natDegree = 0 := by rw [natDegree_pm]; exact hdeg
      rw [eq_C_of_natDegree_eq_zero h0, coeff_pm, RatFunc.algebraMap_C]
    · have hm : 0 < (pm φ p).natDegree := by rw [natDegree_pm]; omega
      have hno : ∀ qs, LI p.leadingCoeff = some (.no, qs) → (∀ q ∈ qs, Good q) →
          ¬ HasElementaryIntegralAnyConstants (RatFunc k)
            (algebraMap k[X] (RatFunc k) (pm φ p)) := fun qs hli hg hint => by
        have hli' : ¬ ∃ b c : k, c′ = 0 ∧ (pm φ p).leadingCoeff = b′ + c * φ η₀ := by
          rw [leadingCoeff_pm]; exact hLI _ qs hli hg
        exact ipp_no (φ η₀) hη₀ hC hnc (pm φ p) hm hli'
          ((hasElemAny_monomialExt_iff (φ η₀) hCF _).mp hint)
      rcases hli : LI p.leadingCoeff with _ | ⟨⟨b, c⟩ | _ | _, qs⟩
      · exact ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · dsimp only
        split_ifs with hchk
        · obtain ⟨ih1, ih2, ih3⟩ := ih (ippNextX η₀ p b c)
            (acc + Frac.mk (RatFn.ofPoly (ippQ0 p b c)))
          have hstep : HasElementaryIntegralAnyConstants (RatFunc k)
              (algebraMap k[X] (RatFunc k) (pm φ (ippNextX η₀ p b c))) ↔
              HasElementaryIntegralAnyConstants (RatFunc k)
                (algebraMap k[X] (RatFunc k) (pm φ p)) := by
            rw [ippNextX_agree φ hD, map_sub, ← monomialDerivation_algebraMap_eq_implicitDeriv,
              RatFunc.algebraMap_C]
            exact hasElemAny_sub_deriv _ _
          exact ⟨fun h hint => ih1 h (hstep.mpr hint),
            fun qs h => ⟨(ih2 qs h).1, fun hg hint => (ih2 qs h).2 hg (hstep.mpr hint)⟩,
            fun a₀ acc' h => hstep.symm.trans (ih3 a₀ acc' h)⟩
        · exact ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases qs with _ | ⟨q, qs⟩
        · exact ⟨fun _ => hno [] hli (by simp), fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · refine ⟨fun h => (nomatch h), fun qs' h => ?_, fun _ _ h => (nomatch h)⟩
          cases h
          exact ⟨List.cons_ne_nil _ _, hno _ hli⟩
      · exact ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

end Generic

section Step

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)

set_option maxHeartbeats 4000000 in
/-- What `stepLogW` answering `no` means. -/
theorem stepLogW_no_cases (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')))
    (down : Lvl n → RunResU T') (f : Lvl (n + 1)) (h : stepLogW T' u hu LI down f = .no) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    logStage (T'.D u / u) (ofL f) = .no ∨ ∃ v₀ logs roots p,
      logStage (T'.D u / u) (ofL f) = .ok v₀ logs roots p ∧
      (ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 = .no ∨
        ∃ a₀ acc, ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 =
          .done a₀ acc ∧ down a₀ = .no) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  cases hs : logStage (T'.D u / u) (ofL f) with
  | no => exact Or.inl rfl
  | err => unfold stepLogW at h; simp only [hs] at h; cases h
  | ok v₀ logs roots p =>
    right
    refine ⟨v₀, logs, roots, p, rfl, ?_⟩
    unfold stepLogW at h
    simp only [hs] at h
    cases hip : ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 with
    | no => exact Or.inl rfl
    | err => simp only [hip] at h; cases h
    | undecided qs => simp only [hip] at h; cases h
    | done a₀ acc =>
      simp only [hip] at h
      refine Or.inr ⟨a₀, acc, rfl, ?_⟩
      cases hd : down a₀ <;> simp only [hd] at h <;> first | rfl | cases h

set_option maxHeartbeats 4000000 in
/-- What `stepLogW` answering `undecided` means. -/
theorem stepLogW_undec_cases (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')))
    (down : Lvl n → RunResU T') (f : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.log u hu))))
    (h : stepLogW T' u hu LI down f = .undecided qs) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ∃ v₀ logs roots p, logStage (T'.D u / u) (ofL f) = .ok v₀ logs roots p ∧ ∃ qs₀,
      qs = qs₀.map (PLDQ.lift (.log u hu)) ∧
      (ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 =
          .undecided qs₀ ∨
        ∃ a₀ acc, ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 =
          .done a₀ acc ∧ down a₀ = .undecided qs₀) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  cases hs : logStage (T'.D u / u) (ofL f) with
  | no => unfold stepLogW at h; simp only [hs] at h; cases h
  | err => unfold stepLogW at h; simp only [hs] at h; cases h
  | ok v₀ logs roots p =>
    refine ⟨v₀, logs, roots, p, rfl, ?_⟩
    unfold stepLogW at h
    simp only [hs] at h
    cases hip : ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 with
    | no => simp only [hip] at h; cases h
    | err => simp only [hip] at h; cases h
    | undecided qs₀ =>
      simp only [hip] at h
      cases h
      exact ⟨qs₀, rfl, Or.inl rfl⟩
    | done a₀ acc =>
      simp only [hip] at h
      cases hd : down a₀ with
      | undecided qd =>
        simp only [hd] at h
        cases h
        exact ⟨qd, rfl, Or.inr ⟨a₀, acc, rfl, hd⟩⟩
      | _ => simp only [hd] at h; cases h

variable (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

set_option maxHeartbeats 1600000 in
/-- **`stepLogW`'s `no` and `undecided` are sound** (Thm 5.8.1 with the 3-valued IPP), given
LimitedIntegrate's `no` and `down`'s `no`/`undecided` one level down. -/
theorem stepLogW_sound (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')))
    (hLI : ∀ α qs, LI α (T'.D u / u) = some (.no, qs) → (∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n (T'.D u / u))
    (down : Lvl n → RunResU T')
    (hdno : ∀ a, down a = .no → letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a))
    (hdund : ∀ a qs, down a = .undecided qs → qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)))
    (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.log u hu))⟩
    (stepLogW T' u hu LI down f = .no →
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)) ∧
    (∀ qs, stepLogW T' u hu LI down f = .undecided qs → qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))) := by
  classical
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  let _ : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  let _ : Differential (RatFunc (MO C n)) :=
    ⟨monomialDerivation (RatFunc.C (emb C n (T'.D u / u)))⟩
  have hD : ∀ x, emb C n x′ = (emb C n x)′ := fun x => emb_D C T' x
  have hCF := constantsAlgClosed_MO hreg C
  have hspecG := ippLoop3_spec (emb C n) hD (T'.D u / u) (MO_log_not_deriv hreg C)
    (MO_log_noNewConstants hreg C) (constantsAlgClosed_MO hreg.of_snoc C) hCF
    (fun q : PLDQ T' => ¬ q.Holds) (fun lc => LI lc (T'.D u / u)) (fun lc qs h hg => hLI lc qs h hg)
  have hdown : ∀ a₀, letI : Differential (MO C n) := ⟨MD C T'⟩
      (HasElementaryIntegralAnyConstants (RatFunc (MO C n)) (RatFunc.C (emb C n a₀)) ↔
        HasElementaryIntegralAnyConstants (MO C n) (emb C n a₀)) :=
    fun a₀ => down_iff hreg C (emb C n a₀)
  show (stepLogW T' u hu LI down f = .no →
      ¬ HasElementaryIntegralAnyConstants (RatFunc (MO C n)) (psiF (emb C n) (ofL f))) ∧
    (∀ qs, stepLogW T' u hu LI down f = .undecided qs → qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      ¬ HasElementaryIntegralAnyConstants (RatFunc (MO C n)) (psiF (emb C n) (ofL f))))
  refine ⟨fun h => ?_, fun qs h => ?_⟩
  · rcases stepLogW_no_cases T' u hu LI down f h with hls | ⟨v₀, logs, roots, p, hls, hip⟩
    · exact logStage_no (emb C n) hD (T'.D u / u) (MO_log_noNewConstants hreg C)
        (constantsAlgClosed_MO hreg.of_snoc C) hCF (ofL f) hls
    · have hok := logStage_ok (emb C n) hD (T'.D u / u) hCF (ofL f) hls
      have hsp := hspecG (p.natDegree + 1) p 0
      rw [hok]
      rcases hip with hip | ⟨a₀, acc, hip, hd⟩
      · exact hsp.1 hip
      · rw [hsp.2.2 a₀ acc hip, hdown]
        exact hdno a₀ hd
  · obtain ⟨v₀, logs, roots, p, hls, qs₀, rfl, hip⟩ := stepLogW_undec_cases T' u hu LI down f qs h
    have hok := logStage_ok (emb C n) hD (T'.D u / u) hCF (ofL f) hls
    have hsp := hspecG (p.natDegree + 1) p 0
    have hlift : (∀ q ∈ qs₀.map (PLDQ.lift (.log u hu)), ¬ q.Holds) → ∀ q ∈ qs₀, ¬ q.Holds :=
      fun hq q hq' => by
        have := hq (q.lift (.log u hu)) (List.mem_map_of_mem hq')
        rwa [PLDQ.lift_holds] at this
    rcases hip with hip | ⟨a₀, acc, hip, hd⟩
    · obtain ⟨hne, hcond⟩ := hsp.2.1 qs₀ hip
      refine ⟨fun h0 => hne (List.map_eq_nil_iff.mp h0), fun hq => ?_⟩
      rw [hok]
      exact hcond (hlift hq)
    · obtain ⟨hne, hcond⟩ := hdund a₀ qs₀ hd
      refine ⟨fun h0 => hne (List.map_eq_nil_iff.mp h0), fun hq => ?_⟩
      rw [hok, hsp.2.2 a₀ acc hip, hdown]
      exact hcond (hlift hq)

end Step

end Risch.P11b

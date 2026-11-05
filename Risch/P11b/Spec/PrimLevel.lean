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

/-- **The primitive front end with the core: spanning for `paramPrimX0`.** -/
theorem paramPrimX0_spans (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (li : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T'))) (hli : LiSpec T' C li)
    (ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T'))) (hld : LdSpec T' ld)
    (below : BelowP T') (hb : BelowSpec T' C below) {M : ℕ} (f : Frac (Lvl n))
    (g : Fin M → Frac (Lvl n)) (a : ParamRdeAns (Frac (Lvl n)) M) (qs : List (PLDQ T'))
    (h : letI : Differential (Lvl n) := ⟨T'.D⟩
      paramPrimX0 (T'.D u / u) li ld below f g = some (a, qs))
    (hwn : letI : Differential (MO C n) := ⟨MD C T'⟩
      IsWeaklyNormalized (Polynomial.C (emb C n (T'.D u / u))) (psiF (emb C n) f))
    (hq : ∀ q ∈ qs, ¬ q.Holds) :
    letI : Differential (MO C n) := ⟨MD C T'⟩
    letI : Differential (RatFunc (MO C n)) :=
      ⟨monomialDerivation (φk (pm (emb C n) (Kind.prim.tp (T'.D u / u))))⟩
    (ParamRdeAns.map (psiF (emb C n)) a).Spans (psiF (emb C n) f)
      (fun i => psiF (emb C n) (g i)) := by
  classical
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hD : ∀ x, emb C n (T'.D x) = (emb C n x)′ := fun x => emb_D C T' x
  have hreg' := IsRegularTower.of_snoc hreg
  have hnc := MO_log_noNewConstants hreg C
  have hη₀ := MO_log_not_deriv hreg C
  have hpη : pm (emb C n) (Kind.prim.tp (T'.D u / u)) = Polynomial.C (emb C n (T'.D u / u)) := by
    simp [Kind.tp, pm_C]
  obtain ⟨hh, ans1, q1, ansL, qL, ans2, q2, r, h1, hL, h2, hr, rfl, rfl⟩ :=
    paramPrimX0_eq_some (T'.D u / u) f g li ld below a qs h
  have hq1 : ∀ q ∈ q1, ¬ q.Holds := fun q hq' => hq q (by simp [hq'])
  have hqL : ∀ q ∈ qL, ¬ q.Holds := fun q hq' => hq q (by simp [hq'])
  have hq2 : ∀ q ∈ q2, ¬ q.Holds := fun q hq' => hq q (by simp [hq'])
  have hqr : ∀ q ∈ r.2, ¬ q.Holds := fun q hq' => hq q (by simp [hq'])
  have hfront := primFront_spec (emb C n) hD (T'.D u / u) hnc hη₀ li ld f g hwn hh ans1 ansL ans2
    (fun hb0 hdeg => by
      unfold ppO1 at h1
      rw [if_pos ⟨hb0, hdeg⟩] at h1
      exact intLimFrom_correct T' u hu C hreg li hli _ ans1 q1 h1 hq1)
    (fun hb0 hdeg => by
      unfold ppOL at hL
      rw [if_pos ⟨hb0, hdeg⟩] at hL
      exact ldAns_correct T' C hreg' ld hld _ ansL qL hL hqL)
    (fun hb0 hdeg z hz => by
      subst hz
      simp only [ppO2] at h2
      split_ifs at h2 with hck
      exact intLimFrom_correct T' u hu C hreg li hli _ ans2 q2 h2 hq2)
  exact coreG_spans (emb C n) hD Kind.prim (T'.D u / u) below (fun q => ¬ q.Holds)
    (fun b' M' rhs a' qs' hbe hg' => (hb b' M' rhs a' qs' hbe).2 hg')
    (by rw [hpη]; exact degree_implicitDeriv_C_le _) (by rw [hpη]; exact hnc)
    f g _ hfront r.1 r.2 hr hqr

/-- `paramPrimX0`'s answers pass `ansCheckX`. -/
theorem coreG_ansCheck_prim (li : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')))
    (ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T'))) (below : BelowP T') {M : ℕ}
    (f : Frac (Lvl n)) (g : Fin M → Frac (Lvl n)) (a : ParamRdeAns (Frac (Lvl n)) M)
    (qs : List (PLDQ T'))
    (h : letI : Differential (Lvl n) := ⟨T'.D⟩
      paramPrimX0 (T'.D u / u) li ld below f g = some (a, qs)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation (Kind.prim.tp (T'.D u / u))⟩
    ansCheckX f g a = true := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hx := paramPrimX0_eq_some (T'.D u / u) f g li ld below a qs h
  obtain ⟨-, ans1, q1, ansL, qL, ans2, q2, r, -, -, -, hr, ha, -⟩ := hx
  rw [ha]
  exact coreG_ansCheck Kind.prim (T'.D u / u) _ below f g r.1 r.2 hr

set_option maxHeartbeats 1600000 in
/-- **S1 at a log level**, with P9b abstracted (`hld`; the signed-off `paramPrimX_spec` takes
`logDeriv3`, whose contract is S8). -/
theorem paramPrimX_spec' (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (li : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T'))) (hli : LiSpec T' C li)
    (ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T'))) (hld : LdSpec T' ld)
    (below : BelowP T') (hb : BelowSpec T' C below) :
    BelowSpec (T'.snoc (.log u hu)) C (fun f _ g =>
      letI : Differential (Lvl n) := ⟨T'.D⟩
      (paramPrimX (T'.D u / u) li ld below (ofL f) (fun i => ofL (g i))).map
        fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) := by
  classical
  intro f M g a qs h
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩
  letI : Differential (RatFunc (MO C n)) :=
    ⟨monomialDerivation (φk (pm (emb C n) (Kind.prim.tp (T'.D u / u))))⟩
  have hψD : ∀ x : Frac (Lvl n), psiF (emb C n) (x′) = (psiF (emb C n) x)′ :=
    fun x => psiF_derivG (emb C n) (fun y => emb_D C T' y) _ x
  suffices H : ∀ (a' : ParamRdeAns (Frac (Lvl n)) M) (qs' : List (PLDQ T')),
      paramPrimX (T'.D u / u) li ld below (ofL f) (fun i => ofL (g i)) = some (a', qs') →
      (ParamRdeAns.map (psiF (emb C n)) a').Check (psiF (emb C n) (ofL f)) (fun i => psiF (emb C n) (ofL (g i))) ∧
      ((∀ q ∈ qs', ¬ q.Holds) →
        (ParamRdeAns.map (psiF (emb C n)) a').Spans (psiF (emb C n) (ofL f)) (fun i => psiF (emb C n) (ofL (g i)))) by
    have hMD := MD_log_eq T' u hu C
    obtain ⟨⟨a', qs'⟩, hr, hre⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨H1, H2⟩ := H a' qs' hr
    simp only [Prod.mk.injEq] at hre
    obtain ⟨rfl, rfl⟩ := hre
    simp only [BelowSpec] at *
    rw [hMD]
    refine ⟨H1, fun hq => H2 fun q hq' => ?_⟩
    have := hq (q.lift (.log u hu)) (List.mem_map_of_mem hq')
    rwa [PLDQ.lift_holds] at this
  intro a qs hP
  set q := (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
    (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofL f)).1 with hqdef
  have hpsiP : ∀ p : Poly (Lvl n), psiF (emb C n) (ofP p) = φk (pm (emb C n) p) := fun p => by
    rw [ofP, psiF_mk, rm_ofPoly]
  have hderP : ∀ p : Poly (Lvl n), psiF (emb C n) ((ofP p)′) =
      psiF (emb C n) (ofP (Poly.polyDM (Kind.prim.tp (T'.D u / u)) p)) := fun p => by
    rw [hψD, hpsiP, hpsiP, pm_polyDM (emb C n) (fun y => emb_D C T' y),
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    rfl
  have hwnq := wn_model_log T' u hu C hreg f
  have hx := viaWeak_some (K := Lvl n) (Q := PLDQ T') (CompPoly.CPolynomial.C (T'.D u / u)) q
    (fun f' _ g' => paramPrimX0 (T'.D u / u) li ld below f' g') (ofL f)
    (fun i => ofL (g i)) a qs hP
  dsimp only at hx
  obtain ⟨hq0, hcase⟩ := hx
  rcases hcase with ⟨hq1, hP1⟩ | ⟨hq1, a₀, hinner, ha, hchk⟩
  · have hwn : IsWeaklyNormalized (Polynomial.C (emb C n (T'.D u / u))) (psiF (emb C n) (ofL f)) := by
      have hz : ofP (0 : Poly (Lvl n)) / ofP 1 = (0 : Frac (Lvl n)) := by
        apply Frac.toRF_injective
        rw [Frac.toRF_div, toRF_ofP, toRF_ofP]
        simp
      rw [← hqdef, hq1, polyDM_one, hz, sub_zero] at hwnq
      exact hwnq
    refine ⟨?_, fun hq => paramPrimX0_spans T' u hu C hreg li hli ld hld below hb _ _ a qs hP1
      hwn hq⟩
    have h1 := coreG_ansCheck_prim T' u li ld below (ofL f) (fun i => ofL (g i)) a qs hP1
    exact (ParamRdeAns.check_map_iff (psiF (emb C n)) hψD _ _ a).mpr ((ansCheckX_iff _ _ _).mp h1)
  · refine ⟨(ParamRdeAns.check_map_iff (psiF (emb C n)) hψD _ _ _).mpr ((ansCheckX_iff _ _ _).mp hchk),
      fun hq => ?_⟩
    subst ha
    have hqf : psiF (emb C n) (Run.ofP q : Frac (Lvl n)) ≠ 0 := (_root_.map_ne_zero _).mpr hq0
    have hwn : IsWeaklyNormalized (Polynomial.C (emb C n (T'.D u / u)))
        (psiF (emb C n) (ofL f - Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))
          (Run.ofP q) / (Run.ofP q : Frac (Lvl n)))) := by
      have e : psiF (emb C n) (ofL f - Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))
          (Run.ofP q) / (Run.ofP q : Frac (Lvl n))) =
          psiF (emb C n) (ofL f - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D u / u)) q) / ofP q) := by
        rw [map_sub, map_sub, map_div₀, map_div₀]
        congr 2
        exact hderP q
      rw [e]; exact hwnq
    have hsp := paramPrimX0_spans T' u hu C hreg li hli ld hld below hb _ _ a₀ qs hinner hwn hq
    have e1 : psiF (emb C n) (ofL f - Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))
          (Run.ofP q) / (Run.ofP q : Frac (Lvl n))) =
        psiF (emb C n) (ofL f) - (psiF (emb C n) (Run.ofP q : Frac (Lvl n)))′ /
          psiF (emb C n) (Run.ofP q : Frac (Lvl n)) := by
      rw [map_sub, map_div₀]
      congr 2
      exact hψD _
    have e2 : (fun i => psiF (emb C n) ((Run.ofP q : Frac (Lvl n)) * ofL (g i))) =
        fun i => psiF (emb C n) (Run.ofP q : Frac (Lvl n)) * psiF (emb C n) (ofL (g i)) := funext fun i => by
      rw [map_mul]
    rw [e1, e2] at hsp
    have hdq := spans_divQ (psiF (emb C n) (ofL f)) (fun i => psiF (emb C n) (ofL (g i)))
      (psiF (emb C n) (Run.ofP q : Frac (Lvl n))) hqf _ hsp
    have hmap : ParamRdeAns.map (psiF (emb C n)) ⟨a₀.r, fun j => a₀.f j / (Run.ofP q : Frac (Lvl n)),
        a₀.s, a₀.A, fun l => a₀.W l / (Run.ofP q : Frac (Lvl n))⟩ =
        divQ (psiF (emb C n) (Run.ofP q : Frac (Lvl n))) (ParamRdeAns.map (psiF (emb C n)) a₀) := by
      simp only [ParamRdeAns.map, divQ, map_div₀]
    rw [hmap]
    exact hdq

end Risch.P11b

import Risch.QLog.Exp
import Risch.P11b.Exec

/-!
# ℚ-log form of every cited question: K1-S1–S3 (ADR 0007, Conjecture K1)

For **any** oracle family on a regular tower, every question `runUW` cites at the sites
specialDenom, degreeBound and cancel has ℚ-log form, for every `f` (`runUW_qlog_specialDenom`,
`runUW_qlog_degreeBound`, `runUW_qlog_cancel`; signed off 2026-11-08). These sites arise only from
P11a's `rdeXWith`, whose coefficients in the run are `i·Db₀` (ℚ-log form); log levels cite nothing
(`rdeLog_NU`, `derivLog_NU`), and P11b's drivers ask only at the `p*` and `.logDeriv` sites
(`drvs_ps`). Chain: `rdeExp_qlog_full` → `rdeDWith_qlog` → `runUcoreWith_qlog`, then `runUW_ga`.

Proved in K3 (ADR 0007, "K3: L1–L3 and S1–S3 proved"). Controls: `Test/QLogControls.lean`
(semantic) and `scripts/test_qlog_controls.py` (without `hreg`, without `hf`).
-/

namespace Risch.QLog

open scoped Differential
open Risch.Exp Risch.Run Risch.Rde

set_option linter.unusedSectionVars false

/-! ## Part 12 (K3): S1–S3, the run-level invariant -/

/-! ### Restricted generic stage lemmas: `rde` is only trusted on coefficients satisfying `R` -/

section GenR
variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q' : Type} (P' : Q' → Prop)
  (R : K → Prop)

theorem cancelExpLoopX_QR (η₀ b : K) (rde : K → K → Ans3 K Q')
    (hR : ∀ k : ℕ, R (b + (k : K) * η₀)) (hr : ∀ x, R x → ∀ y, AllQ P' (rde x y)) :
    ∀ fuel c n acc, AllS P' (cancelExpLoopX η₀ b rde fuel c n acc)
  | 0, c, n, acc, qs, h => by simp [cancelExpLoopX] at h
  | fuel + 1, c, n, acc, qs, h => by
    unfold cancelExpLoopX at h
    split_ifs at h
    split at h
    · split_ifs at h
      exact cancelExpLoopX_QR η₀ b rde hR hr fuel _ _ _ _ h
    · cases h
    · cases h; exact hr _ (hR _) _ _ ‹_›

theorem cancelExpStageX_QR (ask : K → Q') (η₀ b : K) (ansb : ExpLogDerivAns K)
    (hb : ansb = .undecided → P' (ask b))
    (intAns : Ans3 (Poly K) Q') (rde : K → K → Ans3 K Q') (c : Poly K) (n : ℤ)
    (hi : AllQ P' intAns) (hR : ∀ k : ℕ, R (b + (k : K) * η₀))
    (hr : ∀ x, R x → ∀ y, AllQ P' (rde x y)) :
    AllS P' (cancelExpStageX ask η₀ b ansb intAns rde c n) := by
  intro qs h
  unfold cancelExpStageX at h
  split at h
  · split_ifs at h
    split at h
    · split_ifs at h
    · cases h
    · cases h; exact hi _ rfl
  · exact cancelExpLoopX_QR P' R η₀ b rde hR hr _ _ _ _ _ h
  · have hl := cancelExpLoopX_QR P' R η₀ b rde hR hr (c.natDegree + 2) c n 0
    generalize cancelExpLoopX η₀ b rde (c.natDegree + 2) c n 0 = o at h hl
    cases o with
    | no => cases h; intro q hq; rw [List.mem_singleton] at hq; subst hq; exact hb rfl
    | undecided qs' =>
      cases h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hb rfl
      · exact hl _ rfl q hq
    | sol q => cases h
    | reject => cases h

theorem intExpX_QR (η₀ b : K) (m : ℤ) (z : K) (rde : K → K → Ans3 K Q') (deriv : K → Ans3 K Q')
    (c : Poly K) (n : ℤ) (hR : ∀ i : ℤ, R ((i : K) * η₀))
    (hr : ∀ x, R x → ∀ y, AllQ P' (rde x y)) (hd : ∀ x, AllQ P' (deriv x)) :
    AllQ P' (intExpX η₀ b m z rde deriv c n) := by
  intro qs h
  unfold intExpX at h
  extract_lets coef at h
  split at h
  · extract_lets q at h; split_ifs at h
  · cases h
  · cases h
    refine all_Q P' _ ?_ _ ‹_›
    intro x hx qs' hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [coef] at hq
    split_ifs at hq
    · exact hd _ _ hq
    · exact hr _ (hR _) _ _ hq

theorem cancelExpZeroX_QR (η₀ : K) (rde : K → K → Ans3 K Q') (deriv : K → Ans3 K Q')
    (c : Poly K) (n : ℤ) (hR : ∀ i : ℕ, R ((i : K) * η₀))
    (hr : ∀ x, R x → ∀ y, AllQ P' (rde x y)) (hd : ∀ x, AllQ P' (deriv x)) :
    AllS P' (cancelExpZeroX η₀ rde deriv c n) := by
  intro qs h
  unfold cancelExpZeroX at h
  split_ifs at h
  extract_lets coef at h
  split at h
  · extract_lets q at h; split_ifs at h
  · cases h
  · cases h
    refine all_Q P' _ ?_ _ ‹_›
    intro x hx qs' hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [coef] at hq
    split_ifs at hq
    · exact hd _ _ hq
    · exact hr _ (hR _) _ _ hq

end GenR

/-! ### ℚ-log form of questions under `lift` -/

theorem qlog_lift {n : ℕ} {T : Tower n} (s : Step n) (q : PLDQ T) :
    (q.lift s).QLog ↔ q.QLog := by
  unfold PLDQ.QLog PLDQ.lift
  simp only
  rw [Tower.prefix_snoc_of_le T s q.j (by have := q.hj; omega)]

/-- All questions of a driver answer have ℚ-log form. -/
def RdeQ {n : ℕ} {T : Tower n} (o : RdeOutX T) : Prop := ∀ qs, o = .undecided qs → ∀ q ∈ qs, q.QLog

theorem rdeAns_QL {n : ℕ} {T : Tower n} (s : Step n) (o : RdeOutX T) (ho : RdeQ o) :
    AllQ PLDQ.QLog (rdeAns s o) := by
  intro qs h
  cases o <;> simp [rdeAns] at h
  subst h
  intro q hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  exact (qlog_lift s q₀).mpr (ho _ rfl q₀ hq₀)

theorem derivAns_QL {n : ℕ} {T : Tower n} (s : Step n) (o : Ans3 (Lvl n) (PLDQ T))
    (ho : AllQ PLDQ.QLog o) : AllQ PLDQ.QLog (derivAns s o) := by
  intro qs h
  cases o <;> simp [derivAns] at h
  subst h
  intro q hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  exact (qlog_lift s q₀).mpr (ho _ rfl q₀ hq₀)

/-- Integer multiples of `Db0` have ℚ-log form. -/
theorem qlog_int_mul_deriv {k : Type*} [Field k] [CharZero k] [Differential k] (i : ℤ) (b0 : k) :
    IsQLogForm ((i : k) * b0′) := by
  have := IsQLogForm.qsmul (i : ℚ) (IsQLogForm.deriv b0)
  simpa using this


/-! ### `rdeExp` and `derivExp`: every question, at every level, has ℚ-log form -/

section ExpFull
variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

set_option maxHeartbeats 8000000 in
/-- **`rdeExp`, all questions**: its own (L1–L3) and the lifted ones of its recursive calls,
whose coefficients (`i·η₀`, `β + k·η₀`) have ℚ-log form. -/
theorem rdeExp_qlog_full (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (hr : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ x, IsQLogForm x → ∀ y, RdeQ (rdeBelow x y))
    (hd : ∀ x, AllQ PLDQ.QLog (derivBelow x)) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f) :
    RdeQ (rdeExp T' b0 (orc T') rdeBelow derivBelow f g) := by
  intro qs h
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hη₀ : IsQLogForm (T'.D b0) := IsQLogForm.deriv b0
  have hr' : ∀ x, IsQLogForm x → ∀ y, AllQ PLDQ.QLog (rdeAns (.exp b0) (rdeBelow x y)) :=
    fun x hx y => rdeAns_QL _ _ (hr x hx y)
  have hd' := fun x => derivAns_QL (.exp b0) _ (hd x)
  have hnat : ∀ i : ℕ, IsQLogForm ((i : Lvl n) * T'.D b0) := fun i => by
    have := qlog_int_mul_deriv (k := Lvl n) (i : ℤ) b0
    rw [Int.cast_natCast] at this
    exact this
  have hint : ∀ i : ℤ, IsQLogForm ((i : Lvl n) * T'.D b0) := fun i => qlog_int_mul_deriv i b0
  have hpend1 : ∀ (q₀ dn hh : Poly (Lvl n)) (B : ℤ) (u : Bool),
      (let tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X
       let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
       let b : Frac (Lvl n) := ofP (dn * hh) * fb - ofP (dn * Poly.polyDM tp hh)
       (decide (b ≠ 0 ∧ ordTX b = 0) && u) = true →
       (askAt T' b0 (alphaSDX (dn * hh) b) .specialDenom B).QLog) := by
    intro q₀ dn hh B u
    dsimp only
    intro hu
    rw [qlog_askAt]
    exact qlog_alphaSDX T' b0 hreg f hf q₀ dn hh (Bool.and_eq_true _ _ ▸ hu).1
  have hpend2 : ∀ (q₀ dn hh : Poly (Lvl n)) (c : Frac (Lvl n)) (ans : ExpLogDerivAns (Lvl n))
      (a' : Poly (Lvl n)) (b' c' : Frac (Lvl n)) (nsd : ℤ) (bP : Poly (Lvl n)) (B : ℤ) inst (u : Bool),
      (let tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X
       let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
       let b : Frac (Lvl n) := ofP (dn * hh) * fb - ofP (dn * Poly.polyDM tp hh)
       specialDenomExpX (T'.D b0) (dn * hh) b c ans = some (a', b', c', nsd) →
       asPoly b' = some bP →
       (decide (bP ≠ 0 ∧ a'.natDegree = bP.natDegree) && u) = true →
       (askAt T' b0 (-bP.leadingCoeff / a'.leadingCoeff) .degreeBound B inst).QLog) := by
    intro q₀ dn hh c ans a' b' c' nsd bP B inst u
    dsimp only
    intro hsd hbP hu
    rw [qlog_askAt]
    exact qlog_alphaDB T' b0 hreg f hf q₀ dn hh c ans a' b' c' nsd bP hsd hbP
      (Bool.and_eq_true _ _ ▸ hu).1
  have hβ : ∀ (b : Poly (Lvl n)), PolQ (T'.D b0) b → b.natDegree = 0 →
      IsQLogForm (b.coeff 0) := fun b hb hdeg => qlog_beta (T'.D b0) hη hη₀ b hb hdeg
  have hcan : ∀ (b : Poly (Lvl n)) (m : ℤ), PolQ (T'.D b0) b → b.natDegree = 0 →
      (askAt T' b0 (b.coeff 0) .cancel m).QLog := by
    intro b m hb hdeg
    rw [qlog_askAt]
    exact hβ b hb hdeg
  have hβk : ∀ (b : Poly (Lvl n)), PolQ (T'.D b0) b → b.natDegree = 0 →
      ∀ k : ℕ, IsQLogForm (b.coeff 0 + (k : Lvl n) * T'.D b0) :=
    fun b hb hdeg k => (hβ b hb hdeg).add (hnat k)
  unfold rdeExp at h
  iterate 30 (all_goals (try cq_step h))
  all_goals
    cases h
    rename_i hfin
    refine finishWith_Q PLDQ.QLog _ ?_ _ ?_ _ hfin
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      all_goals
        simp +zetaDelta only at hq
        first
          | exact (List.not_mem_nil hq).elim
          | (rw [List.mem_singleton] at hq; subst hq; exact hpend1 _ _ _ _ _ ‹_›)
          | (rw [List.mem_singleton] at hq; subst hq
             exact hpend2 _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_›)
    refine spdeLoop_inv PLDQ.QLog _ _ (RatQ (T'.D b0)) (PolQ (T'.D b0))
      (fun a b c hI hc hd => ratQ_step (T'.D b0) a b c hI hc hd)
      (fun a b c hI hc hd => polQ_term (T'.D b0) a b c hI hc hd) ?_ _ _ _ _ _
      (qlog_ratioDB T' b0 hreg f hf _ _ _ _ _ _ _ _ _ _ ‹_› ‹_›)
    intro b c m hJ qs hq
    try simp +zetaDelta only at hq
  iterate 12 (all_goals (try cq_step hq))
  all_goals first
    | exact cancelExpZeroX_QR PLDQ.QLog IsQLogForm _ _ _ _ _ hnat hr' hd' _ hq
    | (refine cancelExpStageX_QR PLDQ.QLog IsQLogForm _ _ _ _ ?_ _ _ _ _
        (intExpX_QR PLDQ.QLog IsQLogForm _ _ _ _ _ _ _ _ hint hr' hd') (hβk _ hJ ‹_›) hr' _ hq
       intro _; exact hcan _ _ hJ ‹_›)
    | (refine cancelExpStageX_QR PLDQ.QLog IsQLogForm _ _ _ _ ?_ _ _ _ _ (by intro qs h; cases h)
        (hβk _ hJ ‹_›) hr' _ hq
       intro _; exact hcan _ _ hJ ‹_›)

/-- **`derivExp`, all questions** (its calls below: `i·η₀` and `derivBelow`). -/
theorem derivExp_qlog (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (hr : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ x, IsQLogForm x → ∀ y, RdeQ (rdeBelow x y))
    (hd : ∀ x, AllQ PLDQ.QLog (derivBelow x)) (γ : Lvl (n + 1)) :
    AllQ PLDQ.QLog (derivExp T' b0 rdeBelow derivBelow γ) := by
  intro qs h
  letI : Differential (Lvl n) := ⟨T'.D⟩
  unfold derivExp at h
  simp only at h
  split at h
  · refine map_Q _ _ _ (all_Q _ _ ?_) _ h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact map_Q _ _ _ (rdeAns_QL _ _ (hr _ (qlog_int_mul_deriv i b0) _))
    · rw [List.mem_singleton] at hx
      subst hx
      exact map_Q _ _ _ (derivAns_QL _ _ (hd _))
  · cases h
  · cases h
  · cases h

end ExpFull

/-! ### The induction over `rdeDWith` (log levels cite nothing: `rdeLog_NU`, `derivLog_NU`) -/

section Drivers
variable (orc : ElemOracleFam)

/-- **The RDE driver on a regular tower**: for a coefficient of ℚ-log form, every cited question
has ℚ-log form; the derivative oracle's questions always do. -/
theorem rdeDWith_qlog : ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
    (letI : Differential (Lvl n) := ⟨T.D⟩
      ∀ f, IsQLogForm f → ∀ g, RdeQ (rdeXWith orc T f g)) ∧
    (∀ γ, AllQ PLDQ.QLog (derivXWith orc T γ))
  | 0, .base, _ => ⟨fun f _ g qs h => absurd h (rdeBase_spec.2 f g qs), fun γ qs h => by
      simp only [derivXWith, rdeDWith] at h
      split at h <;> cases h⟩
  | _, .snoc T' (.exp b0), hreg =>
    have ih := rdeDWith_qlog T' hreg.of_snoc
    ⟨fun f hf g => rdeExp_qlog_full T' b0 hreg orc _ _ ih.1 ih.2 f g hf,
      fun γ => derivExp_qlog T' b0 _ _ ih.1 ih.2 γ⟩
  | _, .snoc T' (.log u hu), _ =>
    ⟨fun f _ g qs h => absurd h (rdeLog_NU T' u hu _ f g qs),
      fun γ qs h => absurd h (derivLog_NU T' u hu _ γ qs)⟩

set_option maxHeartbeats 4000000 in
/-- **P11a's run on a regular tower: every cited question has ℚ-log form**, for every `f` (the
RDEs it solves have the coefficients `i·Db0`). -/
theorem runUcoreWith_qlog : ∀ {n : ℕ} (T : Tower n), IsRegularTower T → ∀ (f : Lvl n)
    (qs : List (PLDQ T)), runUcoreWith orc T f = .undecided qs → ∀ q ∈ qs, q.QLog
  | 0, .base, _, f, qs, h => absurd h (ofRunResG_NU _ _)
  | _, .snoc T' (.log u hu), _, f, qs, h => by
    simp only [runUcoreWith] at h
    split_ifs at h
    exact absurd h (ofRunResG_NU _ _)
  | _, .snoc T' (.exp b0), hreg, f, qs, h => by
    rw [runUcoreWith_exp] at h
    letI : Differential (Lvl _) := ⟨T'.D⟩
    unfold stepExpUWith at h
    simp only at h
    split at h
    · cases h
    · cases h
    rename_i v₀ logs roots s a _
    have hrs : ∀ r ∈ (s.sort (· ≤ ·)).map (fun (i : ℤ) =>
        (i, rdeXWith orc T' (((i : ℤ) : Lvl _) * T'.D b0) (a i))), RdeQ r.2 := by
      intro r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      exact (rdeDWith_qlog orc T' hreg.of_snoc).1 _ (qlog_int_mul_deriv i b0) _
    have hflat : ∀ q ∈ ((s.sort (· ≤ ·)).map (fun (i : ℤ) =>
        (i, rdeXWith orc T' (((i : ℤ) : Lvl _) * T'.D b0) (a i)))).flatMap (fun r =>
          match r.2 with | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []),
        q.QLog := by
      intro q hq
      obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
      revert hqr
      have hc := hrs r hr
      generalize r.2 = o at hc
      cases o with
      | undecided qsi =>
        intro hqr
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hqr
        exact (qlog_lift _ q₀).mpr (hc _ rfl q₀ hq₀)
      | _ => intro hqr; cases hqr
    split at h
    · cases h
    cases hd : runUcoreWith orc T' (a 0) with
    | internalError => rw [hd] at h; cases h
    | notYetImplemented => rw [hd] at h; cases h
    | no => rw [hd] at h; cases h
    | undecided qd =>
      rw [hd] at h
      simp only at h
      split_ifs at h
      cases h
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hflat q hq
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact (qlog_lift _ q₀).mpr (runUcoreWith_qlog T' hreg.of_snoc (a 0) qd hd q₀ hq₀)
    | int v' logs' roots' =>
      rw [hd] at h
      simp only at h
      split_ifs at h
      cases h
      exact hflat

end Drivers

/-! ### P11b's drivers ask only at the `p*` and `.logDeriv` sites -/

section PSites
open Risch.P11b
open CompPoly (CPolynomial)

/-- A P11b site. -/
def PS {n : ℕ} {T : Tower n} (q : PLDQ T) : Prop :=
  q.site = .pSpecialDenom ∨ q.site = .pDegreeBound ∨ q.site = .logDeriv

variable {n : ℕ} (orc : ElemOracleFam)

theorem paramExpX0_ps (T' : Tower n) (b0 : Lvl n) (below : BelowP T') (hb : BelowQs PS below)
    (f : Lvl (n + 1)) {M : ℕ} (g : Fin M → Lvl (n + 1)) (a : ParamRdeAns (Frac (Lvl n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0)))) (h : paramExpX0 orc T' b0 below f g = some (a, qs)) :
    ∀ q ∈ qs, PS q := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold paramExpX0 at h
  split at h
  · cases h
  rename_i F hF
  split at h
  · cases h
  rename_i nS qs₁ hsd
  dsimp only at h
  split at h
  · cases h
  rename_i nD qs₂ hbd
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  cases hre
  have hcore := coreG_qs PS Kind.exp (T'.D b0) below hb _ _ _ r.1 r.2 hr
  intro q hq
  simp only [List.mem_append, List.mem_map] at hq
  rcases hq with (hq | hq) | ⟨q₀, hq₀, rfl⟩
  · obtain ⟨α, -, -, rfl⟩ := sdStage_questions orc T' b0 F hsd q hq
    exact Or.inl rfl
  · obtain ⟨α, -, -, rfl⟩ := bdStage_questions orc T' b0 _ hbd q hq
    exact Or.inr (Or.inl rfl)
  · exact hcore q₀ hq₀

/-- The drivers' questions at a tower are at P11b sites. -/
def AllPS {n : ℕ} (T : Tower n) : Prop :=
  (∀ f M g a qs, (drvs orc T).param f M g = some (a, qs) → ∀ q ∈ qs, PS q) ∧
    (∀ f w r qs, (drvs orc T).li f w = some (r, qs) → ∀ q ∈ qs, PS q) ∧
    (∀ α r qs, logDeriv3 orc T α = some (r, qs) → ∀ q ∈ qs, PS q)

set_option maxHeartbeats 4000000 in
theorem drvs_ps : ∀ {n : ℕ} (T : Tower n), AllPS orc T
  | 0, .base => by
    refine ⟨fun f M g a qs h => ?_, fun f w r qs h => ?_, fun α r qs h => ?_⟩
    · obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
    · cases h; simp
    · simp only [logDeriv3] at h
      obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
  | _, .snoc T' (.log u hu) => by
    obtain ⟨ih1, ih2, ih3⟩ := drvs_ps T'
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    have hparam : ∀ f M g a qs, (drvs orc (T'.snoc (.log u hu))).param f M g = some (a, qs) →
        ∀ q ∈ qs, PS q := by
      intro f M g a qs h
      have h' : (paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
          (ofL f) (fun i => ofL (g i))).map (fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) =
            some (a, qs) := h
      obtain ⟨⟨ra, rq⟩, hr, hfr⟩ := Option.map_eq_some_iff.mp h'
      have hqs : qs = rq.map (PLDQ.lift (.log u hu)) := (congrArg Prod.snd hfr).symm
      subst hqs
      have e : paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
          (ofL f) (fun i => ofL (g i)) = viaWeak (CPolynomial.C (T'.D u / u))
            (weakNormWitG (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u)))
              (ofL f)).1
            (fun f' _ g' => paramPrimX0 (T'.D u / u) (drvs orc T').li (logDeriv3 orc T')
              (drvs orc T').param f' g') (ofL f) (fun i => ofL (g i)) := rfl
      rw [e] at hr
      intro q hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      change PS q₀
      refine viaWeak_qs PS _ _ _ (fun f' m g' a' qs' h'' => ?_) _ _ ra rq hr q₀ hq₀
      exact paramPrimX0_qs PS _ _ (fun α β r qs h q hq => ih2 α β r qs h q hq)
        _ (fun α r qs h q hq => ih3 α r qs h q hq) _
        (fun b' M rhs a qs h q hq => ih1 b' M rhs a qs h q hq) f' g' a' qs' h''
    refine ⟨hparam, fun f w r qs h => ?_, fun α r qs h => ?_⟩
    · by_cases hL : T'.isLogB = true
      · have h' : (if T'.isLogB then some (limitedIntegrateX (T'.snoc (.log u hu)) f w, [])
            else liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
              some (r, qs) := h
        rw [_root_.if_pos hL] at h'
        cases h'; simp
      · have h' : liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) =
            some (r, qs) := by
          have h'' : (if T'.isLogB then some (limitedIntegrateX (T'.snoc (.log u hu)) f w, [])
              else liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
                some (r, qs) := h
          rwa [_root_.if_neg hL] at h''
        rcases liFromParam_qs _ r qs h' with rfl | ⟨a, ha⟩
        · simp
        · exact hparam 0 2 _ a qs ha
    · simp only [logDeriv3] at h
      split at h
      · split_ifs at h
        · cases h; simp
        · split at h
          · split_ifs at h; cases h; simp
          · rename_i qs' hb
            cases h
            intro q hq
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            exact ih3 _ _ _ hb q₀ hq₀
          · cases h
      · cases h; simp
      · cases h
  | _, .snoc T' (.exp b0) => by
    have ih1 := (drvs_ps T').1
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    have hb : BelowQs PS (drvs orc T').param :=
      fun b' M rhs a qs h q hq => ih1 b' M rhs a qs h q hq
    refine ⟨fun f M g a qs h => ?_, fun f w r qs h => ?_, fun α r qs h => ?_⟩
    · have h' : paramExpX orc T' b0 (drvs orc T').param f g = some (a, qs) := h
      rw [paramExpX_eq] at h'
      intro q hq
      refine viaWeak_qs PS _ _ _ (fun f' m g' a' qs' h'' => ?_) _ _ a qs h' q hq
      intro q' hq'
      have := paramExpX0_ps orc T' b0 _ hb _ _ a' qs' h'' q' hq'
      exact this
    · have h' : liFromParam (n := _ + 1)
          ((paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w]).map
            fun r => (r.1, r.2.map (PLDQ.lift (.exp b0)))) = some (r, qs) := h
      rcases liFromParam_qs _ r qs h' with rfl | ⟨a, ha⟩
      · simp
      · intro q hq
        rcases hx : paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w] with
          _ | ⟨a', qs'⟩
        · rw [hx] at ha; cases ha
        · rw [hx] at ha
          have hqs : qs = qs'.map (PLDQ.lift (.exp b0)) :=
            (congrArg Prod.snd (Option.some.inj ha)).symm
          subst hqs
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact coreG_qs PS Kind.exp (T'.D b0) _ hb _ _ _ a' qs' hx q₀ hq₀
    · intro q hq
      obtain ⟨α₀, -, -, rfl⟩ := logDeriv3_exp_questions orc T' b0 α r qs h q hq
      exact Or.inr (Or.inr rfl)

end PSites

/-! ### The run: K1-S1, S2, S3 -/

section RunS
open Risch.P11b

/-- At a P11a site, a question has ℚ-log form. -/
def GA {n : ℕ} {T : Tower n} (q : PLDQ T) : Prop :=
  q.site = .specialDenom ∨ q.site = .degreeBound ∨ q.site = .cancel → q.QLog

theorem ga_of_ps {n : ℕ} {T : Tower n} {q : PLDQ T} (h : PS q) : GA q := by
  intro hs
  rcases h with h | h | h <;> rcases hs with hs | hs | hs <;> rw [h] at hs <;> cases hs

theorem ga_lift {n : ℕ} {T : Tower n} (s : Step n) (q : PLDQ T) (h : GA q) : GA (q.lift s) :=
  fun hs => (qlog_lift s q).mpr (h hs)

set_option maxHeartbeats 4000000 in
/-- **The run on a regular tower: every question at a P11a site has ℚ-log form**, for every `f`. -/
theorem runUW_ga (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
    ∀ (f : Lvl n) (qs : List (PLDQ T)), runUW orc T f = .undecided qs → ∀ q ∈ qs, GA q
  | 0, .base, _, f, qs, h => absurd h (ofRunResG_NU _ _)
  | _, .snoc T' (.log u hu), hreg, f, qs, h => by
    have h' : (if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f)
        else stepLogW T' u hu (drvs orc T').li (runUW orc T') f) = .undecided qs := h
    split_ifs at h' with hL
    · exact absurd h' (ofRunResG_NU _ _)
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    obtain ⟨v₀, logs, roots, p, -, qs₀, rfl, hip⟩ :=
      stepLogW_undec_cases T' u hu (drvs orc T').li (runUW orc T') f qs h'
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    refine ga_lift _ q₀ ?_
    rcases hip with hip | ⟨a₀, acc, -, hd⟩
    · obtain ⟨lc, hlc⟩ := ippLoop3_qs _ _ _ _ _ qs₀ hip
      exact ga_of_ps ((drvs_ps orc T').2.1 _ _ _ _ hlc q₀ hq₀)
    · exact runUW_ga orc T' hreg.of_snoc a₀ qs₀ hd q₀ hq₀
  | _, .snoc T' (.exp b0), hreg, f, qs, h => by
    have h' : (if (T'.snoc (.exp b0)).isLogBelowExpB then runUcoreWith orc (T'.snoc (.exp b0)) f
        else stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f) =
          .undecided qs := h
    split_ifs at h' with hL
    · exact fun q hq _ => runUcoreWith_qlog orc _ hreg f qs h' q hq
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    have hrc : ∀ (g g' : Lvl _) qsi, rdeFromParam (drvs orc T').param g g' = .undecided qsi →
        ∀ q ∈ qsi, PS q := by
      intro g g' qsi hqsi
      obtain ⟨-, a, ha⟩ := rdeFromParam_qs _ g g' qsi hqsi
      exact (drvs_ps orc T').1 _ _ _ _ _ ha
    unfold stepExpR at h'
    simp only at h'
    split at h'
    · cases h'
    · cases h'
    rename_i v₀ logs roots s a _
    have hflat : ∀ q ∈ ((s.sort (· ≤ ·)).map (fun (i : ℤ) =>
        (i, rdeFromParam (drvs orc T').param (((i : ℤ) : Lvl _) * T'.D b0) (a i)))).flatMap
          (fun r => match r.2 with | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []),
        GA q := by
      intro q hq
      obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      revert hqr
      generalize hro : rdeFromParam (drvs orc T').param (((i : ℤ) : Lvl _) * T'.D b0) (a i) = o
      cases o with
      | undecided qsi =>
        intro hqr
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hqr
        exact ga_lift _ q₀ (ga_of_ps (hrc _ _ qsi hro q₀ hq₀))
      | _ => intro hqr; cases hqr
    split at h'
    · cases h'
    cases hd : runUW orc T' (a 0) with
    | internalError => rw [hd] at h'; cases h'
    | notYetImplemented => rw [hd] at h'; cases h'
    | no => rw [hd] at h'; cases h'
    | undecided qd =>
      rw [hd] at h'
      simp only at h'
      split_ifs at h'
      cases h'
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hflat q hq
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact ga_lift _ q₀ (runUW_ga orc T' hreg.of_snoc (a 0) qd hd q₀ hq₀)
    | int v' logs' roots' =>
      rw [hd] at h'
      simp only at h'
      split_ifs at h'
      cases h'
      exact hflat

end RunS

/-! ### K1-S1–S3, the signed-off texts -/

section Run
open Risch.P11b

variable (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
  (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs)

include hreg h

/-- **K1-S1.** -/
theorem runUW_qlog_specialDenom : ∀ q ∈ qs, q.site = .specialDenom → q.QLog :=
  fun q hq hs => runUW_ga orc T hreg f qs h q hq (Or.inl hs)
/-- **K1-S2.** -/
theorem runUW_qlog_degreeBound : ∀ q ∈ qs, q.site = .degreeBound → q.QLog :=
  fun q hq hs => runUW_ga orc T hreg f qs h q hq (Or.inr (Or.inl hs))
/-- **K1-S3.** -/
theorem runUW_qlog_cancel : ∀ q ∈ qs, q.site = .cancel → q.QLog :=
  fun q hq hs => runUW_ga orc T hreg f qs h q hq (Or.inr (Or.inr hs))

end Run

end Risch.QLog

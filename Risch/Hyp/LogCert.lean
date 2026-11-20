import Risch.Hyp.Indep

/-!
# ADR 0013 (signed off 2026-11-10): stage 2b-1, log-part certificates over `ℚ` on `y² = P`

Definitions F1–F6, verbatim from ADR 0013's Appendix A, and the statements G1, G2, G9 (S1); G3–G8
and G10 are in `Risch/Hyp/LogSound.lean` (S2). Stage 2a (`rischHyp`, ADR 0011) answers integrands
whose odd part has no residues and refuses the rest. This stage answers odd parts **with
residues** whose log part has coefficients in `ℚ`:
- `integralLog`, from a Liouville form of the odd part,
  `B·y = (w·y)′ + Σⱼ cⱼ·((log uⱼ)′ − (log σuⱼ)′)`, `uⱼ = aⱼ + bⱼ·y`, `σ : y ↦ −y`, checked as one
  identity in `ℚ(x)` (`checkLog`);
- `notElementaryLog`, when the identity fails but stage 2a's checks refute the remainder
  `B − w′ − w·P′/(2P) − Σ c·logOdd` (`remInput`, computed by the run) with an inconsistency vector.

There is no new theorem: soundness is H3's derivation, Liouville's converse
(`hasElementaryIntegral_of_liouville`), H4, and (for `notElementaryLog`) H8's argument on the
remainder with `liouville_anyConstants`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## F1–F2: the certificate -/

/-- **F1.** A log term `c·(log u − log σu)`, `u = a + b·y`, `c ∈ ℚ`. -/
structure LogTerm where
  c : ℚ
  a : Lvl 0
  b : Lvl 0

/-- **F1.** The certificate: a Bézout pair for the curve (as stage 2a's), the algebraic part
`w·y`, and the log terms. Witnesses only (rule 9c): the identity is computed by the run from the
stored integrand. -/
structure HypLogCert where
  s : Lvl 0
  t : Lvl 0
  w : Lvl 0
  logs : List LogTerm

/-- The curve part of a log certificate, as a stage-2a certificate (`checkCurve` reads only
`s`, `t`). -/
def HypLogCert.toCert (c : HypLogCert) : HypCert := ⟨c.s, c.t, 0, .sol 0⟩

/-- **F2.** The odd part of `(log u)′ − (log σu)′`, divided by `y`:
`2·(a·(b′ + b·P′/(2P)) − a′·b)/(a² − b²P)` (`0` when `a = b = 0`). -/
def logOdd (P : Lvl 0) (l : LogTerm) : Lvl 0 :=
  2 * (l.a * (D0 l.b + l.b * D0 P / (2 * P)) - D0 l.a * l.b) / (l.a ^ 2 - l.b ^ 2 * P)

/-- **F2.** The checked identity: `B = w′ + w·P′/(2P) + Σ c·logOdd`. -/
def checkLog (inp : HypInput) (c : HypLogCert) : Bool :=
  decide (inp.B = D0 c.w + c.w * D0 inp.P / (2 * inp.P) +
    (c.logs.map fun l => (l.c : Lvl 0) * logOdd inp.P l).sum)

/-! ## F6: the remainder (v2) -/

/-- **F6.** The remainder of the stored odd part after the certificate's algebraic and log parts,
as a stage-2a problem: `B − (w′ + w·P′/(2P)) − Σ c·logOdd`, same curve and source. Computed by the
run from the input and the witness (rule 9c); stage 2a's checks on it read only `P` and `B`. -/
def remInput (inp : HypInput) (c : HypLogCert) : HypInput :=
  { inp with B := inp.B - (D0 c.w + c.w * D0 inp.P / (2 * inp.P)) -
      (c.logs.map fun l => (l.c : Lvl 0) * logOdd inp.P l).sum }

/-- **F6.** Stage 2a's checks (H8's, except the source check) on the remainder, with a stage-2a
certificate for it. -/
def checkRem (inp : HypInput) (c : HypLogCert) (c₂ : HypCert) : Bool :=
  let r := remInput inp c
  checkCurve r c₂ && isPoly (crOf r c₂) && checkInf r c₂ && checkLin r c₂

/-! ## F3–F4: the answer and the run -/

/-- **F3.** Why the log check refused (it claims nothing). `identityFails`: the identity fails, and
no checked stage-2a inconsistency vector for the remainder was produced. -/
inductive HypLogRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | identityFails
  deriving DecidableEq, Repr

/-- **F3.** The answer of stage 2b-1: stage 2a's answer when it gives one, else an `integral`
from a checked log certificate, else a `notElementary` from a log certificate and a checked
stage-2a inconsistency vector on its remainder, else a refusal with both reasons. -/
inductive HypBResult (inp : HypInput) where
  | stage2a (r : HypResult inp)
  | integralLog (c : HypLogCert)
      (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
  | notElementaryLog (c : HypLogCert) (c₂ : HypCert)
      (h : checkCurve inp c.toCert && checkSrcH inp && checkRem inp c c₂ = true)
      (hl : ∃ lam, c₂.lin = .incons lam)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse)

/-- **F4.** The run: stage 2a first (unchanged), then the log certificate on stage 2a's refusals:
the identity, else stage 2a's producer on the remainder (an inconsistency vector). -/
def rischHypB (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (inp : HypInput) : HypBResult inp :=
  match rischHyp prodA inp with
  | .refused why =>
    match prodL inp with
    | none => .refused why .noCertificate
    | some c =>
      if hcur : checkCurve inp c.toCert = true then
        if hsrc : checkSrcH inp = true then
          if hl : checkLog inp c = true then .integralLog c (by simp [hcur, hsrc, hl])
          else
            match prodA (remInput inp c) with
            | some c₂ =>
              if hr : checkRem inp c c₂ = true then
                match hc : c₂.lin with
                | .incons lam => .notElementaryLog c c₂ (by simp [hcur, hsrc, hr]) ⟨lam, hc⟩
                | .sol _ => .refused why .identityFails
              else .refused why .identityFails
            | none => .refused why .identityFails
        else .refused why .sourceMismatch
      else .refused why .notCurve
  | r => .stage2a r

/-! ## F5: meaning -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **F5.** The log part's value in a realization: `Σ c·((log u)′ − (log σu)′)`. -/
def HypLogCert.logVal {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) : L :=
  (c.logs.map fun l => ((l.c : ℚ) : L) *
    (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
      Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum

/-- **D-E2 (HypB)** (ADR 0011 amendment A, signed off 2026-11-20). The complete certificate of
a HypB `integral`-kind answer: `∫A + w·y + Σ c·(log(a + b y) − log(a − b y))`. -/
structure EvenPart.HypBFull (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  w : Lvl 0
  logs : List LogTerm

/-- **D-E2** (amendment A). A HypB answer's complete certificate (`integral`-kind answers only;
`stage2a`'s `integral` as an empty log part). -/
def HypBResult.fullCert {inp : HypInput} : HypBResult inp → Option (EvenPart.HypBFull inp)
  | .stage2a (.integral c ..) => some ⟨EvenPart.baseInt inp.A, c.h + c.lin.solVal, []⟩
  | .integralLog c .. => some ⟨EvenPart.baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2** (amendment A). `(∫A)′ + (w·y)′ + Σ c·((log u)′ − (log σu)′)`. -/
noncomputable def EvenPart.HypBFull.val {inp : HypInput} (R : HypRealization inp C L)
    (f : EvenPart.HypBFull inp) : L :=
  certVal C R.ev f.base + (R.ev f.w * R.y)′ +
    (f.logs.map fun l => ((l.c : ℚ) : L) *
      (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
        Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum

/-- **F5** (amended by ADR 0011 amendment A, D-E3, signed off 2026-11-20, in its `integralLog`
clause). What an answer means: stage 2a's meaning for its answers (`HypResult.Holds`); for
`integralLog`, the complete certificate's antiderivative `∫A + w·y + log part`, differentiated
in the realization (`HypBFull.val`; before amendment A the even part was left as an integrand:
`HoldsOdd`; `HasElementaryIntegral` is the corollary G2, G10); for
`notElementaryLog`, both certificates read through the realization (cf. ADR 0012 review H-1 and
its E9):
1. the source is the even part, the remainder, the algebraic part and the log part (`c`);
2. the remainder is `c₂`'s Hermite part plus `c_r/y` (`c₂`);
3. `c_r/y` has no elementary integral, with any constants (`c₂`);
4. the source has none.
Both clauses begin with "the source has no generator" (`inp.src.hasGen = false`; Amendment F5-gen,
signed off 2026-11-10), as E7's (F3's L-3) and ADR 0012's E9: `srcVal` reads generators as `0`, so
without it a run accepting a source with generators would still satisfy G3
(`Test/HypLogGenControl.lean`). The run guarantees it (`checkSrcH_hasGen`).
Refusals claim nothing. -/
def HypBResult.Holds {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
  | .stage2a r => r.Holds R
  | .integralLog c .. =>
      inp.src.hasGen = false ∧ R.srcVal = EvenPart.HypBFull.val R ⟨EvenPart.baseInt inp.A, c.w, c.logs⟩
  | .notElementaryLog c c₂ .. =>
      inp.src.hasGen = false ∧
      R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-- F5's body as signed off before amendment A (2026-11-10): the even part `A` left as an
integrand. Kept for the equivalence S-E3 (`HypBResult.holds_iff_holdsOdd`) and the proofs. -/
def HypBResult.HoldsOdd {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
  | .stage2a r => r.HoldsOdd R
  | .integralLog c .. =>
      inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R
  | .notElementaryLog c c₂ .. =>
      inp.src.hasGen = false ∧
      R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True


/-! ## G1, G2, G9 (S1) -/

section Identities

variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
include hc

/-- `u·σu ≠ 0` unless `a = b = 0`: `y` is not in `C(x)` (H1). -/
lemma HypRealization.norm_ev_ne_zero {a b : Lvl 0} (hab : ¬ (a = 0 ∧ b = 0)) :
    (R.ev a + R.ev b * R.y) * (R.ev a - R.ev b * R.y) ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · apply hab; refine ⟨?_, hb⟩
    rw [hb, map_zero, zero_mul, add_zero, sub_zero, mul_self_eq_zero] at h
    exact (map_eq_zero R.ev).mp h
  · have hbe : R.ev b ≠ 0 := (map_ne_zero R.ev).mpr hb
    have h2 : (R.y - R.ev (a / b)) * (R.y + R.ev (a / b)) = 0 := by
      rw [map_div₀]; field_simp; linear_combination -h
    rcases mul_eq_zero.mp h2 with h1 | h1
    · exact R.y_ne_psi hc (iota (a / b)) (by rw [← R.ev_eq]; linear_combination h1)
    · exact R.y_ne_psi hc (iota (-(a / b))) (by rw [← R.ev_eq, map_neg]; linear_combination h1)

/-- The paired log's odd part: `(log u)′ − (log σu)′ = logOdd·y` (both sides `0` when
`a = b = 0`). -/
lemma HypRealization.logDeriv_pair (l : LogTerm) :
    Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
      Differential.logDeriv (R.ev l.a - R.ev l.b * R.y) = R.ev (logOdd inp.P l) * R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  by_cases hab : l.a = 0 ∧ l.b = 0
  · obtain ⟨ha, hb⟩ := hab
    simp [logOdd, ha, hb, Differential.logDeriv]
  · have hN := R.norm_ev_ne_zero hc hab
    have hu : R.ev l.a + R.ev l.b * R.y ≠ 0 := left_ne_zero_of_mul hN
    have hs : R.ev l.a - R.ev l.b * R.y ≠ 0 := right_ne_zero_of_mul hN
    have hP := P_ne_zero hc
    have hPe : R.ev inp.P ≠ 0 := (map_ne_zero R.ev).mpr hP
    have hy := R.y_ne_zero hc
    obtain ⟨ha, hy'⟩ := R.deriv hP l.a
    have hb := (R.deriv hP l.b).1
    have hNe : R.ev (l.a ^ 2 - l.b ^ 2 * inp.P) ≠ 0 := by
      rw [map_sub, map_mul, map_pow, map_pow, ← R.rad]; intro h0; apply hN; linear_combination h0
    unfold Differential.logDeriv
    rw [div_sub_div _ _ hu hs, div_eq_iff (mul_ne_zero hu hs)]
    simp only [Derivation.map_add, Derivation.map_sub, Derivation.leibniz, smul_eq_mul, ha, hb, hy',
      logOdd]
    simp only [map_div₀, map_mul, map_sub, map_add, map_pow, map_ofNat] at hNe ⊢
    rw [← R.rad] at hNe ⊢
    field_simp
    ring

end Identities

/-- The log part's value is the odd part's sum, mapped by `ev`, times `y`. -/
lemma HypLogCert.logVal_eq {inp : HypInput} {c' : HypCert} (hc : checkCurve inp c' = true)
    (R : HypRealization inp C L) (c : HypLogCert) :
    c.logVal R = R.ev ((c.logs.map fun l => (l.c : Lvl 0) * logOdd inp.P l).sum) * R.y := by
  unfold HypLogCert.logVal
  induction c.logs with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, map_add, add_mul, ih, map_mul, map_ratCast]
    rw [R.logDeriv_pair hc l]; ring

/-- **G1 (the Liouville form)** (ADR 0013, signed off). With a checked curve and a checked
identity, in every realization the odd part is `(w·y)′ + Σ c·((log u)′ − (log σu)′)`. -/
theorem checkLog_liouville {inp : HypInput} {c : HypLogCert}
    (hc : checkCurve inp c.toCert = true) (hl : checkLog inp c = true)
    (R : HypRealization inp C L) :
    R.ev inp.B * R.y = (R.ev c.w * R.y)′ + c.logVal R := by
  simp only [checkLog, decide_eq_true_eq] at hl
  rw [R.deriv_mul_y hc, c.logVal_eq hc R, ← add_mul, ← map_add, hl]

/-- A sum of Liouville forms is one. -/
lemma hasLF_list_sum {α : Type*} (l : List α) (f : α → L) (h : ∀ a ∈ l, HasLF L (f a)) :
    HasLF L (l.map f).sum := by
  induction l with
  | nil => exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, 0, by simp⟩
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact HasLF.add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- The log part is a Liouville form (rational coefficients are constants). -/
lemma HypLogCert.hasLF_logVal {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) :
    HasLF L (c.logVal R) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  apply hasLF_list_sum
  intro l _
  refine ⟨Bool, inferInstance, fun b => if b then ((l.c : ℚ) : L) else -((l.c : ℚ) : L),
    fun b => ?_, fun b => if b then R.ev l.a + R.ev l.b * R.y else R.ev l.a - R.ev l.b * R.y, 0,
    ?_⟩
  · cases b <;> simp [Risch.G0.derivation_ratCast]
  · simp; ring

/-- **G2 (soundness of the log certificate)** (ADR 0013, signed off). A checked curve, source and
identity give an elementary integral of the source, in every realization. -/
theorem checkLog_sound {inp : HypInput} {c : HypLogCert}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
    (R : HypRealization inp C L) : HasElementaryIntegral L R.srcVal := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hc, hs⟩, hl⟩ := h
  rw [R.srcVal_eq hc hs]
  refine (hasElementaryIntegral_odd_iff hc R).1.mpr (hasElementaryIntegral_of_hasLF ?_)
  rw [checkLog_liouville hc hl R, add_comm]
  exact HasLF.add (c.hasLF_logVal R)
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, R.ev c.w * R.y, by simp⟩

/-- **G9 (`integralLog`'s meaning)** (ADR 0013, signed off). A checked curve, source and identity
give the source as the even part plus the certificate's antiderivative, differentiated, in every
realization. -/
theorem checkLog_srcVal {inp : HypInput} {c : HypLogCert}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
    (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hc, hs⟩, hl⟩ := h
  rw [R.srcVal_eq hc hs, checkLog_liouville hc hl R, add_assoc]

end Risch.Hyp

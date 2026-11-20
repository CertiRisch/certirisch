import Risch.Route.Run3
import Risch.HypK.Run
import Risch.Hyp.LogSound
import Risch.G0F.Total

/-!
# ADR 0011 amendment A (draft v1): the Hyp-family routes integrate the even part

The Hyp, HypB and HypK entry points (ADRs 0011, 0013, 0015), and the routes that call them
(ADR 0014's `routeExpr`, ADR 0017's `routeExpr2`, ADR 0024's normalized `routeExpr3`), certify an
antiderivative of the odd part `B·y` only: every `integral` meaning reads
`srcVal = ev A + (odd part's antiderivative)′`, with the even part `A ∈ ℚ(x)` left as an
integrand. This amendment integrates `A` by v1's `risch` on the base tower (always `integral`:
`G0F.risch_base_integral`) and makes its certificate part of the answer's certificate, so the
amended meaning is `srcVal = (∫A + odd part's antiderivative)′`, with no `ev A` left.

- **D-E1** `baseInt A`: `risch Tower.base A`'s certificate (canonical: a function of `A`, which is
  problem data computed from `e`; rule 9c).
- **D-E2** the full certificates `HypFull`, `HypBFull`, `HypKFull` and the projections `fullCert`
  (the answer's complete certificate), with their values `fullVal`.
- **D-E3** the amended meanings `HoldsA` (at build: the bodies of the signed-off `Holds`,
  names kept).
- **S-E1** `baseInt_check`; **S-E2** `certVal_baseInt`; **S-E3** `holdsA_iff` (×3: the amended
  meaning is equivalent to the signed-off one in every realization); **S-E4** the entry points'
  soundness under the amended meaning; **S-E5** W5 on the original curve, amended;
  **S-E6** the routed readings (`hypReads`, `hypBReads`, `hypKReads`) unchanged up to `↔`.
-/

universe u

namespace Risch.Hyp.EvenPart

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Route
open scoped Differential

/-! ## D-E1: the even part's certificate -/

/-- **D-E1.** The even part's antiderivative certificate: v1's `risch` on the base tower `ℚ(x)`.
It always answers `integral` (`baseInt_check`); the other branches are unreachable and give the
empty certificate. -/
def baseInt (A : Lvl 0) : TowerIntegralCert Tower.base A :=
  match risch Tower.base A with
  | .integral ic _ => ic
  | _ => ⟨0, [], []⟩

/-- **S-E1.** `baseInt A` passes v1's check, for every `A`. -/
theorem baseInt_check (A : Lvl 0) : checkTowerIntegral Tower.base A (baseInt A) = true := by
  obtain ⟨ic, h, hr⟩ := Risch.G0F.risch_base_integral A
  unfold baseInt
  rw [hr]
  exact h

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S-E2.** For any ring hom `ev : ℚ(x) → L` with `(ev x)′ = 1` into a differential field whose
`C` is constant, the even part's certificate value is `ev A`: `(∫A)′ = A`. -/
theorem certVal_baseInt (ev : Lvl 0 →+* L) (hx : (ev (Lvl.x 0))′ = 1)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (A : Lvl 0) :
    certVal C ev (baseInt A) = ev A := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hψ : ∀ a, ev (Tower.base.D a) = (ev a)′ := fun a => by
    rw [chain_rule0 ev a, hx, mul_one]
  rw [checkTowerIntegral_sound_gen (C := C) Tower.base (baseInt A) (baseInt_check A) ev hψ hconst]
  unfold certVal
  congr

/-! ## D-E2: the answers' complete certificates -/

/-- **D-E2 (Hyp).** The complete certificate of a Hyp `integral` answer: the even part's
certificate and the odd part's antiderivative coefficient `h + b` (the antiderivative is
`∫A + (h + b)·y`). -/
structure HypFull (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  odd : Lvl 0

/-- **D-E2 (HypB).** `∫A + w·y + Σ c·(log(a + b y) − log(a − b y))`. -/
structure HypBFull (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  w : Lvl 0
  logs : List LogTerm

/-- **D-E2 (HypK).** As HypB over `K(x)`. -/
structure HypKFull (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  w : LvlK K 0
  logs : List (LogTermK K)

/-- **D-E2.** A Hyp answer's complete certificate (`integral` only). -/
def _root_.Risch.Hyp.HypResult.fullCert {inp : HypInput} : HypResult inp → Option (HypFull inp)
  | .integral c .. => some ⟨baseInt inp.A, c.h + c.lin.solVal⟩
  | _ => none

/-- **D-E2.** A HypB answer's complete certificate (`integral`-kind answers only; `stage2a`'s
`integral` as an empty log part). -/
def _root_.Risch.Hyp.HypBResult.fullCert {inp : HypInput} : HypBResult inp → Option (HypBFull inp)
  | .stage2a (.integral c ..) => some ⟨baseInt inp.A, c.h + c.lin.solVal, []⟩
  | .integralLog c .. => some ⟨baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2.** A HypK answer's complete certificate (`integralLogK` only; `.base` is HypB's). -/
def _root_.Risch.HypK.HypKResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} :
    HypKResult K inp → Option (HypKFull K inp)
  | .integralLogK c .. => some ⟨baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2.** The value in a realization of a complete certificate's antiderivative,
differentiated: `(∫A)′ + ((h + b)·y)′`. -/
noncomputable def HypFull.val {inp : HypInput} (R : HypRealization inp C L) (f : HypFull inp) : L :=
  certVal C R.ev f.base + (R.ev f.odd * R.y)′

/-- **D-E2.** `(∫A)′ + (w·y)′ + Σ c·((log u)′ − (log σu)′)`. -/
noncomputable def HypBFull.val {inp : HypInput} (R : HypRealization inp C L) (f : HypBFull inp) : L :=
  certVal C R.ev f.base + (R.ev f.w * R.y)′ +
    (f.logs.map fun l => ((l.c : ℚ) : L) *
      (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
        Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum

/-- **D-E2.** As `HypBFull.val`, with `evK`. -/
noncomputable def HypKFull.val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : HypKFull K inp) : L :=
  certVal C R.ev f.base + (R.evK f.w * R.y)′ +
    (f.logs.map fun l => R.evK (LvlK.const l.c) *
      (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
        Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum

/-! ## D-E3: the amended meanings -/

/-- **D-E3 (Hyp; at build, the body of `HypResult.Holds`).** `integral`: the source names no
generator, and it is the derivative of the complete certificate's antiderivative. -/
def _root_.Risch.Hyp.HypResult.HoldsA {inp : HypInput} (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-- **D-E3 (HypB; at build, the body of `HypBResult.Holds`).** `notElementaryLog` unchanged. -/
def _root_.Risch.Hyp.HypBResult.HoldsA {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
  | .stage2a r => r.HoldsA R
  | .integralLog c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypBFull.val R ⟨baseInt inp.A, c.w, c.logs⟩
  | .notElementaryLog c c₂ .. =>
      inp.src.hasGen = false ∧
      R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-- **D-E3 (HypK; at build, the body of `HypKResult.Holds`).** -/
def _root_.Risch.HypK.HypKResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) : HypKResult K inp → Prop
  | .base r => r.HoldsA R.toHypRealization
  | .integralLogK c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypKFull.val R ⟨baseInt inp.A, c.w, c.logs⟩
  | .refused .. => True

/-! ## S-E3: equivalent to the signed-off meanings -/

/-- **S-E3 (Hyp).** In every realization, the amended meaning is the signed-off one. -/
theorem HypResult.holdsA_iff {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp) :
    r.HoldsA R ↔ r.Holds R := by
  cases r with
  | integral c h hb =>
    simp only [HypResult.HoldsA, HypResult.Holds, HypFull.val, map_add,
      certVal_baseInt R.ev R.x_deriv R.const]
  | notElementary c h hl => exact Iff.rfl
  | refused why => exact Iff.rfl

/-- **S-E3 (HypB).** -/
theorem HypBResult.holdsA_iff {inp : HypInput} (R : HypRealization inp C L)
    (r : HypBResult inp) : r.HoldsA R ↔ r.Holds R := by
  cases r with
  | stage2a r => exact HypResult.holdsA_iff R r
  | integralLog c h =>
    simp only [HypBResult.HoldsA, HypBResult.Holds, HypBFull.val, HypLogCert.logVal,
      certVal_baseInt R.ev R.x_deriv R.const]
  | notElementaryLog c c₂ h hl => exact Iff.rfl
  | refused why whyLog => exact Iff.rfl

/-- **S-E3 (HypK).** -/
theorem HypKResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypKResult K inp) : r.HoldsA R ↔ r.Holds R := by
  cases r with
  | base r => exact HypBResult.holdsA_iff R.toHypRealization r
  | integralLogK c h =>
    simp only [HypKResult.HoldsA, HypKResult.Holds, HypKFull.val, HypLogCertK.logValK,
      certVal_baseInt R.ev R.x_deriv R.const]
  | refused why whyLog whyK => exact Iff.rfl

/-! ## S-E4: the entry points, under the amended meaning -/

/-- **S-E4 (H8 amended).** -/
theorem rischHyp_soundA (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) : (rischHyp prod inp).HoldsA R :=
  (HypResult.holdsA_iff R _).2 (rischHyp_sound prod inp R)

/-- **S-E4 (G3 amended).** -/
theorem rischHypB_soundA (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L) :
    (rischHypB prodA prodL inp).HoldsA R :=
  (HypBResult.holdsA_iff R _).2 (rischHypB_sound prodA prodL inp R)

/-- **S-E4 (M4 amended).** -/
theorem rischHypK_soundA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischHypK prodA prodL prodK inp).HoldsA R :=
  (HypKResult.holdsA_iff R _).2 (rischHypK_sound prodA prodL prodK inp R)

/-- **S-E4 (the answer's certificate is complete).** On an `integral` answer, `fullCert` is
`some`, and the source value is its value's derivative form. -/
theorem rischHyp_fullCert (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) (hv : ∃ c h hb, rischHyp prod inp = .integral c h hb) :
    ∃ f, (rischHyp prod inp).fullCert = some f ∧ R.srcVal = HypFull.val R f := by
  obtain ⟨c, h, hb, hr⟩ := hv
  have hs := rischHyp_soundA prod inp R
  rw [hr] at hs ⊢
  exact ⟨_, rfl, hs.2⟩

/-! ## S-E5: W5 on the original curve, amended -/

/-- **S-E5 (W5 amended).** Hyp's normalized answer read on the original curve `y² = a`: the
antiderivative `∫A + ((h + b)/g)·y`. -/
theorem rischHyp_norm_origA {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prod : HypInput → Option HypCert) (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C L) :
    match rischHyp prod (nq.q.toHyp s) with
    | .integral c .. => p.src.f.hasGen = false ∧
        R.srcVal = certVal C R.ev (baseInt s.A) +
          (((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′
    | .notElementary .. => p.src.f.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
    | .refused _ => True := by
  have h := rischHyp_norm_orig (C := C) hq prod s s₀ R
  rw [certVal_baseInt R.ev R.x_deriv R.const]
  exact h

/-! ## S-E6: the routed readings -/

variable (C) in
/-- `hypReads` with the amended meaning. -/
def hypReadsA (inp : HypInput) (r : HypResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0014's F6, ADR 0024's Q6).** The routed Hyp reading is unchanged up to `↔`. -/
theorem hypReads_iff (inp : HypInput) (r : HypResult inp) (v : L) :
    hypReadsA C inp r v ↔ hypReads C inp r v := by
  unfold hypReadsA hypReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypResult.holdsA_iff R r

variable (C) in
/-- `hypBReads` with the amended meaning. -/
def hypBReadsA (inp : HypInput) (r : HypBResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0017's E7, ADR 0024's Q6).** -/
theorem hypBReads_iff (inp : HypInput) (r : HypBResult inp) (v : L) :
    hypBReadsA C inp r v ↔ hypBReads C inp r v := by
  unfold hypBReadsA hypBReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypBResult.holdsA_iff R r

variable (C) in
/-- `hypKReads` with the amended meaning. -/
def hypKReadsA (o : HypKOffer) (inp : HypInput) (r : HypKResult (QF o.d) inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0017's E7, ADR 0024's Q6).** -/
theorem hypKReads_iff (o : HypKOffer) (inp : HypInput) (r : HypKResult (QF o.d) inp) (v : L) :
    hypKReadsA C o inp r v ↔ hypKReads C o inp r v := by
  unfold hypKReadsA hypKReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypKResult.holdsA_iff R r

end Risch.Hyp.EvenPart

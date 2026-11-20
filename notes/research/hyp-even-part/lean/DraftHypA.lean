import Risch.Route.Run3
import Risch.HypK.Run
import Risch.Hyp.LogSound
import Risch.G0F.Total
import Risch.Tor.Run
import Risch.Jac.Sound
import Risch.JacK.SoundK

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

/-- **D-E2 (v2, review M-1).** HypB's complete certificate read over `K(x)`: `w` and the log
terms' `a`, `b` by `ofQ`, the rational coefficients cast into `K`. -/
def HypBFull.toK {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (f : HypBFull inp) : HypKFull K inp :=
  ⟨f.base, Risch.G0K.ofQ f.w, f.logs.map fun l => ⟨((l.c : ℚ) : K), Risch.G0K.ofQ l.a, Risch.G0K.ofQ l.b⟩⟩

/-- **D-E2 (v2, review M-1).** A HypK answer's complete certificate: on `.base r` (HypB's answer,
reachable from `rischHypK` with stage-2a or `ℚ`-log producers) HypB's, read over `K(x)`; on
`integralLogK` its own. -/
def _root_.Risch.HypK.HypKResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} :
    HypKResult K inp → Option (HypKFull K inp)
  | .base r => r.fullCert.map HypBFull.toK
  | .integralLogK c .. => some ⟨baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2 (v2, review M-1).** Tor's (ADR 0020): its `integral` answers are HypK's (`.base`). -/
def _root_.Risch.Tor.TorResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.Tor.TorResult K inp → Option (HypKFull K inp)
  | .base r => r.fullCert
  | _ => none

/-- **D-E2 (v2, review M-1).** Jac's (ADR 0023): its `integral` answers are Tor's (`.base`). -/
def _root_.Risch.Jac.JacResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.Jac.JacResult K inp → Option (HypKFull K inp)
  | .base r => r.fullCert
  | _ => none

/-- **D-E2 (v2, review M-1).** JacK's (ADR 0027): its `integral` answers are Jac's (`.jac`). -/
def _root_.Risch.JacK.KResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.JacK.KResult K inp → Option (HypKFull K inp)
  | .jac r => r.fullCert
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

/-! ## D-E3′/S-E3′ (v2, review L-1): Tor, Jac, JacK, whose `integral` answers are HypK's -/

/-- **D-E3′ (Tor's T7, ADR 0020; at build its text is unchanged: `.base` cites `HypKResult.Holds`).** -/
def _root_.Risch.Tor.TorResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (R : HypRealizationK K inp C L) : Risch.Tor.TorResult K inp → Prop
  | .base r => r.HoldsA R
  | .notElementaryTor .. => inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-- **S-E3′ (Tor).** -/
theorem TorResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : Risch.Tor.TorResult K inp) : r.HoldsA R ↔ r.Holds R := by
  cases r with
  | base r => exact HypKResult.holdsA_iff R r
  | notElementaryTor c h => exact Iff.rfl
  | refused why whyLog whyK whyT => exact Iff.rfl

section TypeZero

variable {C₀ L₀ : Type} [Field C₀] [IsAlgClosed C₀] [CharZero C₀] [Field L₀] [Differential L₀]
  [Algebra C₀ L₀]

/-- **D-E3′ (Jac's J12, ADR 0023; at build unchanged in text).** -/
def _root_.Risch.Jac.JacResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (R : HypRealizationK K inp C₀ L₀) : Risch.Jac.JacResult K inp → Prop
  | .base r => r.HoldsA R
  | .notElementaryJac .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L₀ R.srcVal
  | .refused .. => True

/-- **S-E3′ (Jac).** -/
theorem JacResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.Jac.JacResult K inp) :
    r.HoldsA R ↔ r.Holds R := by
  cases r with
  | base r => exact TorResult.holdsA_iff R r
  | notElementaryJac c h => exact Iff.rfl
  | refused r whyJ => exact Iff.rfl

/-- **D-E3′ (JacK's K11, ADR 0027; at build unchanged in text).** -/
def _root_.Risch.JacK.KResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (R : HypRealizationK K inp C₀ L₀) : Risch.JacK.KResult K inp → Prop
  | .jac r => r.HoldsA R
  | .notElementaryK .. => inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L₀ R.srcVal
  | .refused .. => True

/-- **S-E3′ (JacK).** -/
theorem KResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.JacK.KResult K inp) :
    r.HoldsA R ↔ r.Holds R := by
  cases r with
  | jac r => exact JacResult.holdsA_iff R r
  | notElementaryK c h => exact Iff.rfl
  | refused r why => exact Iff.rfl

end TypeZero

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

/-! ## S-E7 (v2, review M-1(c)): the complete certificates, for every family -/

omit [IsAlgClosed C] in
/-- **S-E7a.** `toK` keeps the value: HypB's complete certificate read over `K(x)` has, in a
realization over `K`, the value it has over `ℚ(x)`. -/
theorem HypBFull.val_toK {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : HypBFull inp) :
    HypKFull.val R (f.toK (K := K)) = HypBFull.val R.toHypRealization f := by
  simp only [HypKFull.val, HypBFull.val, HypBFull.toK, R.agree, List.map_map]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, R.agree, map_ratCast]

omit [IsAlgClosed C] in
/-- **S-E7b (Hyp).** Wherever the amended meaning holds, a complete certificate's value is the
source: `fullCert r = some f → srcVal = (∫A + (h + b)·y)′`. -/
theorem HypResult.fullCert_val {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp)
    (h : r.HoldsA R) {f : HypFull inp} (hf : r.fullCert = some f) : R.srcVal = HypFull.val R f := by
  cases r with
  | integral c hc hb =>
    simp only [HypResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | notElementary c hc hl => simp [HypResult.fullCert] at hf
  | refused why => simp [HypResult.fullCert] at hf

omit [IsAlgClosed C] in
/-- **S-E7b (HypB).** -/
theorem HypBResult.fullCert_val {inp : HypInput} (R : HypRealization inp C L) (r : HypBResult inp)
    (h : r.HoldsA R) {f : HypBFull inp} (hf : r.fullCert = some f) :
    R.srcVal = HypBFull.val R f := by
  cases r with
  | stage2a r =>
    cases r with
    | integral c hc hb =>
      simp only [HypBResult.fullCert, Option.some.injEq] at hf
      subst hf
      rw [show HypBFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal, []⟩ =
          HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩ by
        simp [HypBFull.val, HypFull.val]]
      exact h.2
    | notElementary c hc hl => simp [HypBResult.fullCert] at hf
    | refused why => simp [HypBResult.fullCert] at hf
  | integralLog c hc =>
    simp only [HypBResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | notElementaryLog c c₂ hc hl => simp [HypBResult.fullCert] at hf
  | refused why whyLog => simp [HypBResult.fullCert] at hf

omit [IsAlgClosed C] in
/-- **S-E7b (HypK).** Including `.base` (HypB's certificate, read over `K(x)`). -/
theorem HypKResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypKResult K inp) (h : r.HoldsA R) {f : HypKFull K inp}
    (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r =>
    simp only [HypKResult.fullCert, Option.map_eq_some_iff] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [HypBFull.val_toK]
    exact HypBResult.fullCert_val R.toHypRealization r h hg
  | integralLogK c hc =>
    simp only [HypKResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | refused why whyLog whyK => simp [HypKResult.fullCert] at hf

omit [IsAlgClosed C] in
/-- **S-E7b (Tor).** -/
theorem TorResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : Risch.Tor.TorResult K inp) (h : r.HoldsA R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r => exact HypKResult.fullCert_val R r h hf
  | notElementaryTor c hc => simp [Risch.Tor.TorResult.fullCert] at hf
  | refused why whyLog whyK whyT => simp [Risch.Tor.TorResult.fullCert] at hf

/-- **S-E7c.** `fullCert` is `some` exactly on the `integral`-kind answers (Hyp). -/
theorem HypResult.fullCert_isSome_iff {inp : HypInput} (r : HypResult inp) :
    r.fullCert.isSome ↔ ∃ c hc hb, r = .integral c hc hb := by
  cases r with
  | integral c hc hb => exact ⟨fun _ => ⟨c, hc, hb, rfl⟩, fun _ => rfl⟩
  | notElementary c hc hl => simp [HypResult.fullCert]
  | refused why => simp [HypResult.fullCert]

/-- **S-E7c (HypB).** -/
theorem HypBResult.fullCert_isSome_iff {inp : HypInput} (r : HypBResult inp) :
    r.fullCert.isSome ↔
      (∃ c hc hb, r = .stage2a (.integral c hc hb)) ∨ ∃ c hc, r = .integralLog c hc := by
  rcases r with ((c | c | why) | c | c | why)
  · exact ⟨fun _ => .inl ⟨c, ‹_›, ‹_›, rfl⟩, fun _ => rfl⟩
  · simp [HypBResult.fullCert]
  · simp [HypBResult.fullCert]
  · exact ⟨fun _ => .inr ⟨c, ‹_›, rfl⟩, fun _ => rfl⟩
  · simp [HypBResult.fullCert]
  · simp [HypBResult.fullCert]

/-- **S-E7c (HypK).** -/
theorem HypKResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : HypKResult K inp) :
    r.fullCert.isSome ↔
      (∃ r', r = .base r' ∧ r'.fullCert.isSome) ∨ ∃ c hc, r = .integralLogK c hc := by
  cases r with
  | base r => simp [HypKResult.fullCert]
  | integralLogK c hc => exact ⟨fun _ => .inr ⟨c, hc, rfl⟩, fun _ => rfl⟩
  | refused why whyLog whyK => simp [HypKResult.fullCert]

/-- **S-E7c (Tor).** -/
theorem TorResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.Tor.TorResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .base r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.Tor.TorResult.fullCert]

/-- **S-E7c (Jac).** -/
theorem JacResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.Jac.JacResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .base r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.Jac.JacResult.fullCert]

/-- **S-E7c (JacK).** -/
theorem KResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.JacK.KResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .jac r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.JacK.KResult.fullCert]

/-- **S-E7d (entry points: Hyp).** For any producers and in every realization, a complete
certificate of `rischHyp`'s answer has the source as its value. -/
theorem rischHyp_fullCert (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) {f : HypFull inp} (hf : (rischHyp prod inp).fullCert = some f) :
    R.srcVal = HypFull.val R f :=
  HypResult.fullCert_val R _ (rischHyp_soundA prod inp R) hf

/-- **S-E7d (HypB).** -/
theorem rischHypB_fullCert (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) :
    R.srcVal = HypBFull.val R f :=
  HypBResult.fullCert_val R _ (rischHypB_soundA prodA prodL inp R) hf

/-- **S-E7d (HypK).** -/
theorem rischHypK_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) {f : HypKFull K inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) : R.srcVal = HypKFull.val R f :=
  HypKResult.fullCert_val R _ (rischHypK_soundA prodA prodL prodK inp R) hf

/-- **S-E7d (Tor).** -/
theorem rischTor_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (inp : HypInput) (R : HypRealizationK K inp C L)
    {f : HypKFull K inp} (hf : (Risch.Tor.rischTor prodA prodL prodK prodT inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  TorResult.fullCert_val R _
    ((TorResult.holdsA_iff R _).2 (Risch.Tor.rischTor_sound prodA prodL prodK prodT inp R)) hf

section TypeZero'

variable {C₀ L₀ : Type} [Field C₀] [IsAlgClosed C₀] [CharZero C₀] [Field L₀] [Differential L₀]
  [Algebra C₀ L₀]

omit [IsAlgClosed C₀] in
/-- **S-E7b (Jac).** -/
theorem JacResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.Jac.JacResult K inp) (h : r.HoldsA R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r => exact TorResult.fullCert_val R r h hf
  | notElementaryJac c hc => simp [Risch.Jac.JacResult.fullCert] at hf
  | refused r whyJ => simp [Risch.Jac.JacResult.fullCert] at hf

omit [IsAlgClosed C₀] in
/-- **S-E7b (JacK).** -/
theorem KResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.JacK.KResult K inp) (h : r.HoldsA R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | jac r => exact JacResult.fullCert_val R r h hf
  | notElementaryK c hc => simp [Risch.JacK.KResult.fullCert] at hf
  | refused r why => simp [Risch.JacK.KResult.fullCert] at hf

/-- **S-E7d (Jac).** -/
theorem rischJac_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (prodR : HypInput → Option Risch.Tor.TorCert)
    (b : Risch.Jac.SearchBounds) (inp : HypInput) (R : HypRealizationK K inp C₀ L₀)
    {f : HypKFull K inp}
    (hf : (Risch.Jac.rischJac prodA prodL prodK prodT prodR b inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  JacResult.fullCert_val R _
    ((JacResult.holdsA_iff R _).2 (Risch.Jac.rischJac_sound prodA prodL prodK prodT prodR b inp R)) hf

/-- **S-E7d (JacK).** -/
theorem rischK_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (prodR : HypInput → Option Risch.Tor.TorCert)
    (b : Risch.Jac.SearchBounds) (bK : Risch.JacK.KBounds) (inp : HypInput)
    (R : HypRealizationK K inp C₀ L₀) {f : HypKFull K inp}
    (hf : (Risch.JacK.rischK prodA prodL prodK prodT prodR b bK inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  KResult.fullCert_val R _
    ((KResult.holdsA_iff R _).2
      (Risch.JacK.rischK_sound prodA prodL prodK prodT prodR b bK inp R)) hf

end TypeZero'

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

import Risch.S2b.E2.ModelSpec
import Risch.S2b.E2.WeakNormModel
import Risch.S2b.E2.Descent
import Risch.S2b.E2.LogDeriv3K
import Risch.Const.RunNoK
import Risch.P11b.Spec.PrimLevel

/-!
# ADR 0051 (S2b), stage E2-d1: the log level's parametric driver over `K₀` (`paramPrimXK`)

`K₀` copies of `Risch.P11b`'s `MD_log_eq`, `intLimFrom_correct`, `ldAns_correct`,
`paramPrimX0_spans`, `coreG_ansCheck_prim` and `paramPrimX_spec'`
(`Risch/P11b/Spec/PrimLevel.lean`), in the model `MO C n` (`MDK C κ`, `embK C κ`), with the
contracts `LiSpecK`, `LdSpecK`, `BelowSpecK` (E2-a). The generic layers (`primFront_spec`,
`coreG_spans`, `viaWeak_some`, `spans_divQ`) are used unchanged; weak normalization is E2-c's
`wn_model_logK` (lawful `ops`).

**The one change in reasoning** (`intLimFromK_correct`, the scoping report's note): the bound's
LimitedIntegrate gives `α = Dz + c·η₀` with `c` a constant, now possibly in `K₀ ∖ ℚ`. Its `no`
exits (`c` read as a non-integer, or not read at all) are sound by the uniqueness of `c`: in the
model, `α = m·η₀ + Dw` with `m ∈ ℤ` forces `c = m`, since `η₀ = Du/u` is not a derivative there
(`MOK_log_not_deriv`); and then the reader, complete on `ℚ`, reads `c` as the integer `m`. The ℚ
proof's step `hreg' c` (every constant is rational) is not used: no `no` depends on every constant
reading as a rational.

* `paramPrimXK_spec'`: S1 at a log level, P9b abstracted (`LdSpecK`).
* `paramPrimXK_spec`: the same with `ld = logDeriv3K orc T'` (`ldSpecK_logDeriv3K`).
-/

namespace Risch.S2b

open Polynomial Risch Risch.S2 Risch.Exp Risch.Run Risch.Rde Risch.P11b WithZero
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]
variable {n : ℕ} (T' : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (C : Type u) [Field C]
  [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C)

local notation "φk" => algebraMap (MO C n)[X] (RatFunc (MO C n))

theorem MDK_log_eq : MDK C κ (T'.snoc (.log u hu)) =
    (letI : Differential (MO C n) := ⟨MDK C κ T'⟩
    monomialDerivation (φk (pm (embK C κ n) (Kind.prim.tp (T'.D u / u))))) := by
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  show monomialDerivation (RatFunc.C (embK C κ n (T'.D u / u))) = _
  congr 1
  simp [Kind.tp, pm_C, RatFunc.algebraMap_C]

/-- **The bound's LimitedIntegrate answers are correct in the model over `K₀`**
(`intLimFrom_correct`): a `no` holds by the uniqueness of `c` (`MOK_log_not_deriv`) and the
reader's completeness on `ℚ`, not by every constant being rational. -/
theorem intLimFromK_correct (hL : OracleSpec.ToRatLawful (LvlK K₀ n))
    (hreg : IsRegularTowerK (T'.snoc (.log u hu)))
    (li : LvlK K₀ n → LvlK K₀ n → Option (LIAnswer (LvlK K₀ n) × List (PLDQ T')))
    (hli : LiSpecK T' C κ li)
    (α : LvlK K₀ n) (ans : IntLimAns (LvlK K₀ n)) (qs : List (PLDQ T'))
    (h : intLimFrom li α (T'.D u / u) = some (ans, qs)) (hq : ∀ q ∈ qs, ¬ q.HoldsK) :
    letI : Differential (MO C n) := ⟨MDK C κ T'⟩
    (ans.mapR (embK C κ n)).Correct (embK C κ n α) (embK C κ n (T'.D u / u)) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hη₀ := MOK_log_not_deriv C κ hreg
  have hl := hli α (T'.D u / u)
  unfold intLimFrom at h
  split at h
  · rename_i z c qs' hlic
    rw [hlic] at hl
    obtain ⟨hc0, hαz⟩ := hl
    have h1 : embK C κ n α = embK C κ n c * embK C κ n (T'.D u / u) + (embK C κ n z)′ := by
      show _ = _ + MDK C κ T' (embK C κ n z)
      rw [hαz, map_add, map_mul, ← embK_D, add_comm]; rfl
    -- uniqueness of `c`: a model solution with `m ∈ ℤ` forces `c = m`
    have huniq : ∀ (mm : ℤ) (w : MO C n),
        embK C κ n α = (mm : MO C n) * embK C κ n (T'.D u / u) + w′ → c = (mm : LvlK K₀ n) := by
      intro mm w hw
      by_contra hne
      have hcm : embK C κ n c - mm ≠ 0 := by
        intro h0
        apply hne
        apply (embK C κ n).injective
        rw [map_intCast]; exact sub_eq_zero.mp h0
      have hcq : MDK C κ T' (embK C κ n c - mm) = 0 := by
        rw [Derivation.map_sub, ← embK_D, show T'.D c = c′ from rfl, hc0, map_zero,
          Derivation.map_intCast, sub_zero]
      apply hη₀ ((w - embK C κ n z) / (embK C κ n c - mm))
      show MDK C κ T' ((w - embK C κ n z) / (embK C κ n c - mm)) = _
      rw [Derivation.leibniz_div_const (MDK C κ T') _ _ hcq, smul_eq_mul, Derivation.map_sub]
      have hw' : MDK C κ T' w = embK C κ n α - mm * embK C κ n (T'.D u / u) := by
        have : w′ = embK C κ n α - mm * embK C κ n (T'.D u / u) := by rw [hw]; ring
        exact this
      have hz' : MDK C κ T' (embK C κ n z) =
          embK C κ n α - embK C κ n c * embK C κ n (T'.D u / u) := by
        have : (embK C κ n z)′ = embK C κ n α - embK C κ n c * embK C κ n (T'.D u / u) := by
          rw [h1]; ring
        exact this
      rw [hw', hz']
      field_simp
      ring
    -- if a model solution exists, the reader reads `c` as that integer
    have hread : ∀ (mm : ℤ) (w : MO C n),
        embK C κ n α = (mm : MO C n) * embK C κ n (T'.D u / u) + w′ →
          ToRat.toRat? c = some (mm : ℚ) := fun mm w hw => by
      rw [huniq mm w hw, show ((mm : LvlK K₀ n)) = ((mm : ℚ) : LvlK K₀ n) by push_cast; rfl]
      exact hL.2 _
    rcases hrat : ToRat.toRat? c with _ | q
    · rw [hrat] at h
      cases h
      rintro ⟨mm, w, hw⟩
      rw [hread mm w hw] at hrat; cases hrat
    · rw [hrat] at h
      dsimp only at h
      have hqc : c = (q : LvlK K₀ n) := hL.1 c q hrat
      split_ifs at h with hden
      · cases h
        show embK C κ n α = ((q.num : ℤ) : MO C n) * embK C κ n (T'.D u / u) + (embK C κ n z)′
        have hqn : (q : LvlK K₀ n) = ((q.num : ℤ) : LvlK K₀ n) := by
          conv_lhs => rw [← (Rat.den_eq_one_iff q).mp hden]
          push_cast; rfl
        rw [h1, hqc, hqn, map_intCast]
      · cases h
        rintro ⟨mm, w, hw⟩
        rw [hread mm w hw] at hrat
        cases hrat
        exact hden rfl
  · rename_i qs' hlino
    rw [hlino] at hl
    cases h
    rintro ⟨mm, w, hw⟩
    exact hl hq ⟨w, (mm : MO C n), Derivation.map_intCast _ mm, by rw [hw]; ring⟩
  · cases h
  · cases h

/-- **P9b's answers are correct in the model over `K₀`** (`ldAns_correct`; a `no` descends by
`isExpLogDerivElt_embK_iff` with `η = 0`). -/
theorem ldAnsK_correct (hreg' : IsRegularTowerK T')
    (ld : LvlK K₀ n → Option (LogDerivAns (LvlK K₀ n) × List (PLDQ T'))) (hld : LdSpecK T' ld)
    (α : LvlK K₀ n) (ans : LogDerivAns (LvlK K₀ n)) (qs : List (PLDQ T'))
    (h : ld α = some (ans, qs)) (hq : ∀ q ∈ qs, ¬ q.HoldsK) :
    letI : Differential (MO C n) := ⟨MDK C κ T'⟩
    (ans.mapR (embK C κ n)).Correct (embK C κ n α) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have hl := hld α
  rw [h] at hl
  cases ans with
  | yes z =>
    obtain ⟨hz, hα⟩ := hl
    refine ⟨(_root_.map_ne_zero _).mpr hz, ?_⟩
    show embK C κ n α = MDK C κ T' (embK C κ n z) / embK C κ n z
    rw [← embK_D, ← map_div₀, hα]
  | no =>
    rintro ⟨z, hz, hα⟩
    have hm : IsExpLogDerivElt (embK C κ n 0) (embK C κ n α) := ⟨0, z, hz, by rw [hα]; simp; rfl⟩
    obtain ⟨mm, w, hw, hαw⟩ := (isExpLogDerivElt_embK_iff C κ T' hreg' 0 α).mp hm
    exact hl hq ⟨w, hw, by rw [hαw]; simp⟩

/-- **The primitive front end with the core over `K₀`: spanning for `paramPrimX0`**
(`paramPrimX0_spans`). -/
theorem paramPrimX0K_spans (hL : OracleSpec.ToRatLawful (LvlK K₀ n))
    (hreg : IsRegularTowerK (T'.snoc (.log u hu)))
    (li : LvlK K₀ n → LvlK K₀ n → Option (LIAnswer (LvlK K₀ n) × List (PLDQ T')))
    (hli : LiSpecK T' C κ li)
    (ld : LvlK K₀ n → Option (LogDerivAns (LvlK K₀ n) × List (PLDQ T'))) (hld : LdSpecK T' ld)
    (below : BelowP T') (hb : BelowSpecK T' C κ below) {M : ℕ} (f : Frac (LvlK K₀ n))
    (g : Fin M → Frac (LvlK K₀ n)) (a : ParamRdeAns (Frac (LvlK K₀ n)) M) (qs : List (PLDQ T'))
    (h : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      paramPrimX0 (T'.D u / u) li ld below f g = some (a, qs))
    (hwn : letI : Differential (MO C n) := ⟨MDK C κ T'⟩
      IsWeaklyNormalized (Polynomial.C (embK C κ n (T'.D u / u))) (psiF (embK C κ n) f))
    (hq : ∀ q ∈ qs, ¬ q.HoldsK) :
    letI : Differential (MO C n) := ⟨MDK C κ T'⟩
    letI : Differential (RatFunc (MO C n)) :=
      ⟨monomialDerivation (φk (pm (embK C κ n) (Kind.prim.tp (T'.D u / u))))⟩
    (ParamRdeAns.map (psiF (embK C κ n)) a).Spans (psiF (embK C κ n) f)
      (fun i => psiF (embK C κ n) (g i)) := by
  classical
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hD : ∀ x, embK C κ n (T'.D x) = (embK C κ n x)′ := fun x => embK_D C κ T' x
  have hreg' := IsRegularTowerK.of_snoc hreg
  have hnc := MOK_log_noNewConstants C κ hreg
  have hη₀ := MOK_log_not_deriv C κ hreg
  have hpη : pm (embK C κ n) (Kind.prim.tp (T'.D u / u)) =
      Polynomial.C (embK C κ n (T'.D u / u)) := by
    simp [Kind.tp, pm_C]
  obtain ⟨hh, ans1, q1, ansL, qL, ans2, q2, r, h1, hL', h2, hr, rfl, rfl⟩ :=
    paramPrimX0_eq_some (T'.D u / u) f g li ld below a qs h
  have hq1 : ∀ q ∈ q1, ¬ q.HoldsK := fun q hq' => hq q (by simp [hq'])
  have hqL : ∀ q ∈ qL, ¬ q.HoldsK := fun q hq' => hq q (by simp [hq'])
  have hq2 : ∀ q ∈ q2, ¬ q.HoldsK := fun q hq' => hq q (by simp [hq'])
  have hqr : ∀ q ∈ r.2, ¬ q.HoldsK := fun q hq' => hq q (by simp [hq'])
  have hfront := primFront_spec (embK C κ n) hD (T'.D u / u) hnc hη₀ li ld f g hwn hh ans1 ansL
    ans2
    (fun hb0 hdeg => by
      unfold ppO1 at h1
      rw [if_pos ⟨hb0, hdeg⟩] at h1
      exact intLimFromK_correct T' u hu C κ hL hreg li hli _ ans1 q1 h1 hq1)
    (fun hb0 hdeg => by
      unfold ppOL at hL'
      rw [if_pos ⟨hb0, hdeg⟩] at hL'
      exact ldAnsK_correct T' C κ hreg' ld hld _ ansL qL hL' hqL)
    (fun hb0 hdeg z hz => by
      subst hz
      simp only [ppO2] at h2
      split_ifs at h2 with hck
      exact intLimFromK_correct T' u hu C κ hL hreg li hli _ ans2 q2 h2 hq2)
  exact coreG_spans (embK C κ n) hD Kind.prim (T'.D u / u) below (fun q => ¬ q.HoldsK)
    (fun b' M' rhs a' qs' hbe hg' => (hb b' M' rhs a' qs' hbe).2 hg')
    (by rw [hpη]; exact degree_implicitDeriv_C_le _) (by rw [hpη]; exact hnc)
    f g _ hfront r.1 r.2 hr hqr

/-- `paramPrimX0`'s answers pass `ansCheckX` over `K₀` (`coreG_ansCheck_prim`). -/
theorem coreG_ansCheck_primK
    (li : LvlK K₀ n → LvlK K₀ n → Option (LIAnswer (LvlK K₀ n) × List (PLDQ T')))
    (ld : LvlK K₀ n → Option (LogDerivAns (LvlK K₀ n) × List (PLDQ T'))) (below : BelowP T')
    {M : ℕ} (f : Frac (LvlK K₀ n)) (g : Fin M → Frac (LvlK K₀ n))
    (a : ParamRdeAns (Frac (LvlK K₀ n)) M) (qs : List (PLDQ T'))
    (h : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      paramPrimX0 (T'.D u / u) li ld below f g = some (a, qs)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    letI : Differential (Frac (LvlK K₀ n)) := ⟨Frac.derivation (Kind.prim.tp (T'.D u / u))⟩
    ansCheckX f g a = true := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hx := paramPrimX0_eq_some (T'.D u / u) f g li ld below a qs h
  obtain ⟨-, ans1, q1, ansL, qL, ans2, q2, r, -, -, -, hr, ha, -⟩ := hx
  rw [ha]
  exact coreG_ansCheck Kind.prim (T'.D u / u) _ below f g r.1 r.2 hr

set_option maxHeartbeats 1600000 in
/-- **S1 at a log level over `K₀`** (`paramPrimX_spec'`), with P9b abstracted (`hld`): the log
level's driver, exactly as `drvsK` builds it, meets `BelowSpecK` when the level below's
LimitedIntegrate, P9b and parametric driver meet `LiSpecK`, `LdSpecK`, `BelowSpecK`, for lawful
`ops` and a lawful reader of the level below. -/
theorem paramPrimXK_spec' (hreg : IsRegularTowerK (T'.snoc (.log u hu)))
    (ops : ExpOps K₀ (LvlK K₀ n))
    (hl : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; WN.OpsLawful ops (LvlK.cst n))
    (hL : OracleSpec.ToRatLawful (LvlK K₀ n))
    (li : LvlK K₀ n → LvlK K₀ n → Option (LIAnswer (LvlK K₀ n) × List (PLDQ T')))
    (hli : LiSpecK T' C κ li)
    (ld : LvlK K₀ n → Option (LogDerivAns (LvlK K₀ n) × List (PLDQ T'))) (hld : LdSpecK T' ld)
    (below : BelowP T') (hb : BelowSpecK T' C κ below) :
    BelowSpecK (T'.snoc (.log u hu)) C κ (fun f _ g =>
      letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      (paramPrimXK ops (T'.D u / u) li ld below (ofLK f) (fun i => ofLK (g i))).map
        fun r => (r.1, r.2.map (PLDQ.liftK (.log u hu)))) := by
  classical
  intro f M g a qs h
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  letI : Differential (Frac (LvlK K₀ n)) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩
  letI : Differential (RatFunc (MO C n)) :=
    ⟨monomialDerivation (φk (pm (embK C κ n) (Kind.prim.tp (T'.D u / u))))⟩
  have hψD : ∀ x : Frac (LvlK K₀ n), psiF (embK C κ n) (x′) = (psiF (embK C κ n) x)′ :=
    fun x => psiF_derivG (embK C κ n) (fun y => embK_D C κ T' y) _ x
  suffices H : ∀ (a' : ParamRdeAns (Frac (LvlK K₀ n)) M) (qs' : List (PLDQ T')),
      paramPrimXK ops (T'.D u / u) li ld below (ofLK f) (fun i => ofLK (g i)) = some (a', qs') →
      (ParamRdeAns.map (psiF (embK C κ n)) a').Check (psiF (embK C κ n) (ofLK f))
        (fun i => psiF (embK C κ n) (ofLK (g i))) ∧
      ((∀ q ∈ qs', ¬ q.HoldsK) →
        (ParamRdeAns.map (psiF (embK C κ n)) a').Spans (psiF (embK C κ n) (ofLK f))
          (fun i => psiF (embK C κ n) (ofLK (g i)))) by
    have hMD := MDK_log_eq T' u hu C κ
    obtain ⟨⟨a', qs'⟩, hr, hre⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨H1, H2⟩ := H a' qs' hr
    simp only at hre
    obtain ⟨rfl, rfl⟩ := hre
    rw [hMD]
    refine ⟨H1, fun hq => H2 fun q hq' => ?_⟩
    have := hq (q.liftK (.log u hu)) (List.mem_map_of_mem hq')
    rwa [PLDQ.liftK_holdsK] at this
  intro a qs hP
  set q := (weakNormWitGK ops (CompPoly.CPolynomial.C (T'.D u / u))
    (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofLK f)).1 with hqdef
  have hpsiP : ∀ p : Poly (LvlK K₀ n), psiF (embK C κ n) (ofP p) = φk (pm (embK C κ n) p) :=
    fun p => by rw [ofP, psiF_mk, rm_ofPoly]
  have hderP : ∀ p : Poly (LvlK K₀ n), psiF (embK C κ n) ((ofP p)′) =
      psiF (embK C κ n) (ofP (Poly.polyDM (Kind.prim.tp (T'.D u / u)) p)) := fun p => by
    rw [hψD, hpsiP, hpsiP, pm_polyDM (embK C κ n) (fun y => embK_D C κ T' y),
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    rfl
  have hwnq := wn_model_logK C κ T' u hu hreg ops hl f
  have hx := viaWeak_some (K := LvlK K₀ n) (Q := PLDQ T') (CompPoly.CPolynomial.C (T'.D u / u)) q
    (fun f' _ g' => paramPrimX0 (T'.D u / u) li ld below f' g') (ofLK f)
    (fun i => ofLK (g i)) a qs hP
  dsimp only at hx
  obtain ⟨hq0, hcase⟩ := hx
  rcases hcase with ⟨hq1, hP1⟩ | ⟨hq1, a₀, hinner, ha, hchk⟩
  · have hwn : IsWeaklyNormalized (Polynomial.C (embK C κ n (T'.D u / u)))
        (psiF (embK C κ n) (ofLK f)) := by
      have hz : ofP (0 : Poly (LvlK K₀ n)) / ofP 1 = (0 : Frac (LvlK K₀ n)) := by
        apply Frac.toRF_injective
        rw [Frac.toRF_div, toRF_ofP, toRF_ofP]
        simp
      rw [← hqdef, hq1, polyDM_one, hz, sub_zero] at hwnq
      exact hwnq
    refine ⟨?_, fun hq => paramPrimX0K_spans T' u hu C κ hL hreg li hli ld hld below hb _ _ a qs
      hP1 hwn hq⟩
    have h1 := coreG_ansCheck_primK T' u li ld below (ofLK f) (fun i => ofLK (g i)) a qs hP1
    exact (ParamRdeAns.check_map_iff (psiF (embK C κ n)) hψD _ _ a).mpr
      ((ansCheckX_iff _ _ _).mp h1)
  · refine ⟨(ParamRdeAns.check_map_iff (psiF (embK C κ n)) hψD _ _ _).mpr
      ((ansCheckX_iff _ _ _).mp hchk), fun hq => ?_⟩
    subst ha
    have hqf : psiF (embK C κ n) (Run.ofP q : Frac (LvlK K₀ n)) ≠ 0 :=
      (_root_.map_ne_zero _).mpr hq0
    have hwn : IsWeaklyNormalized (Polynomial.C (embK C κ n (T'.D u / u)))
        (psiF (embK C κ n) (ofLK f - Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))
          (Run.ofP q) / (Run.ofP q : Frac (LvlK K₀ n)))) := by
      have e : psiF (embK C κ n) (ofLK f - Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))
          (Run.ofP q) / (Run.ofP q : Frac (LvlK K₀ n))) =
          psiF (embK C κ n) (ofLK f - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D u / u)) q) /
            ofP q) := by
        rw [map_sub, map_sub, map_div₀, map_div₀]
        congr 2
        exact hderP q
      rw [e]; exact hwnq
    have hsp := paramPrimX0K_spans T' u hu C κ hL hreg li hli ld hld below hb _ _ a₀ qs hinner
      hwn hq
    have e1 : psiF (embK C κ n) (ofLK f - Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))
          (Run.ofP q) / (Run.ofP q : Frac (LvlK K₀ n))) =
        psiF (embK C κ n) (ofLK f) - (psiF (embK C κ n) (Run.ofP q : Frac (LvlK K₀ n)))′ /
          psiF (embK C κ n) (Run.ofP q : Frac (LvlK K₀ n)) := by
      rw [map_sub, map_div₀]
      congr 2
      exact hψD _
    have e2 : (fun i => psiF (embK C κ n) ((Run.ofP q : Frac (LvlK K₀ n)) * ofLK (g i))) =
        fun i => psiF (embK C κ n) (Run.ofP q : Frac (LvlK K₀ n)) *
          psiF (embK C κ n) (ofLK (g i)) := funext fun i => by
      rw [map_mul]
    rw [e1, e2] at hsp
    have hdq := spans_divQ (psiF (embK C κ n) (ofLK f)) (fun i => psiF (embK C κ n) (ofLK (g i)))
      (psiF (embK C κ n) (Run.ofP q : Frac (LvlK K₀ n))) hqf _ hsp
    have hmap : ParamRdeAns.map (psiF (embK C κ n)) ⟨a₀.r,
        fun j => a₀.f j / (Run.ofP q : Frac (LvlK K₀ n)), a₀.s, a₀.A,
        fun l => a₀.W l / (Run.ofP q : Frac (LvlK K₀ n))⟩ =
        divQ (psiF (embK C κ n) (Run.ofP q : Frac (LvlK K₀ n)))
          (ParamRdeAns.map (psiF (embK C κ n)) a₀) := by
      simp only [ParamRdeAns.map, divQ, map_div₀]
    rw [hmap]
    exact hdq

/-- **S1 at a log level over `K₀`** with P9b as `logDeriv3K` (the shape of `paramPrimX_spec`,
statements v4): `drvsK`'s log-level driver meets `BelowSpecK`, given the level below's
LimitedIntegrate and parametric driver contracts, a correct oracle and lawful readers. -/
theorem paramPrimXK_spec (hL0 : OracleSpec.ToRatLawful K₀)
    (hLs : ∀ n, OracleSpec.ToRatLawful (LvlK K₀ n)) (orc : ElemOracleFamK K₀)
    (hc : E1b.OracleCorrectAllK orc) (hreg : IsRegularTowerK (T'.snoc (.log u hu)))
    (ops : ExpOps K₀ (LvlK K₀ n))
    (hl : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; WN.OpsLawful ops (LvlK.cst n))
    (li : LvlK K₀ n → LvlK K₀ n → Option (LIAnswer (LvlK K₀ n) × List (PLDQ T')))
    (hli : LiSpecK T' C κ li) (below : BelowP T') (hb : BelowSpecK T' C κ below) :
    BelowSpecK (T'.snoc (.log u hu)) C κ (fun f _ g =>
      letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      (paramPrimXK ops (T'.D u / u) li (logDeriv3K orc T') below (ofLK f)
        (fun i => ofLK (g i))).map fun r => (r.1, r.2.map (PLDQ.liftK (.log u hu)))) :=
  paramPrimXK_spec' T' u hu C κ hreg ops hl (hLs n) li hli (logDeriv3K orc T')
    (ldSpecK_logDeriv3K hL0 hLs orc hc T' (IsRegularTowerK.of_snoc hreg)) below hb

end Risch.S2b

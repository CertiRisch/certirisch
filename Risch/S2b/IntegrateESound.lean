import Risch.S2b.IntegrateE
import Risch.S2b.Sound
import Risch.S2b.RanRel
import Risch.S2b.RanRelInt
import Risch.TB.Sound3

/-!
# ADR 0051 S2b-C2: C-S7, the run is sound

**C-S7 `integrateE_sound`** (the signed text, moved verbatim from the draft and proved): for any run
parameters meeting B-S1, any relation proposer, zero-log rebuild, point proposer and `kummer`, every
builder and representative, `integrateE` is sound on every input (`ExpSound`). By the answer's
origin (`AnsSound`, one input's soundness):
* `viaP`: ADR 0044's `repOfS_sound` realizes the checked tower; B-S2 `rischK₀E_sound`;
* `ranAbs`: TB-S2 (`repOfC_specialize_full`) realizes the descended tower; B-S2;
* `ranGen`: TB-S1 (`repOfC_sound`) at the answer's `κ'`; B-S2;
* `ranAbsW`, `ranGenW`: never given (`runCert` refuses `c.hasW`, the lead's decision (1));
* `ranRel`: `relRoute` refuses `c.hasW` (decision (a)), so C1's `ranRel_notElementary_sound` and
  C2's `ranRel_integral_sound` apply to the candidate the route found;
* `refused`: claims nothing.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

/-- One input's soundness: `ExpSound`'s body at `e₀` (C-D8a). -/
def AnsSound {rep : FQRep} {e₀ : ExprK (FQ k)} (r : ResultE rep e₀) : Prop :=
  ∀ (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (κ : FQ k →+* C), (∀ c : C, (algebraMap C L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
    e₀.Defined ((algebraMap C L).comp κ) S X → r.Hyp κ S → r.Holds κ S X

theorem ansSound_refused {rep : FQRep} {e₀ : ExprK (FQ k)} (w : RefuseE) :
    AnsSound (ResultE.refused (rep := rep) (e₀ := e₀) w) := by
  intro C L _ _ _ _ _ _ κ _ _ S X _ _ _ _
  trivial

/-- The subterms' values generate `L`: any embedding whose image's field contains them is onto
(as in TB-S3). -/
theorem adjoin_top_of_sub {C L : Type} [Field C] [Field L] [Algebra C L] [Differential L]
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* C) (S : ExpLog L) (X : L)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    {n : ℕ} (φ : LvlK (FQ k) n →+* L) (hx : φ (LvlK.x n) = X)
    (hsub : ∀ p < e₀.subterms.length, (e₀.subterms.getD p .x).eval ((algebraMap C L).comp κ) S X ∈
        (IntermediateField.adjoin C (Set.range φ)).toSubfield) :
    IntermediateField.adjoin C (Set.range φ) = ⊤ := by
  refine eq_top_iff.2 (hgen ▸ IntermediateField.adjoin_le_iff.mpr ?_)
  rintro y (rfl | ⟨s, hs, rfl⟩)
  · rw [← hx]; exact IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hs
    have := hsub p hp
    rwa [List.getD_eq_getElem _ _ hp] at this

variable (P : (m : ℕ) → RunParamsE (FQ m)) (hP : ∀ m, (P m).SoundE.{0} checkTowerS)

include hP

/-- **`viaP`** (ADR 0044's producer; any tower, exp steps included). -/
theorem ansSound_viaP (rep : FQRep) (e₀ : ExprK (FQ k)) (c : RepCertK) (o : RepOutK (FQ k))
    (h : repOfS e₀ c = .ok o) :
    AnsSound (ResultE.viaP (rep := rep) c o h (rischK₀E (P k) checkTowerS o.T o.top)) := by
  intro C L _ _ _ _ _ _ κ hconst hC S X hX hgen hdef _
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  set σ : FQ k →+* L := (algebraMap C L).comp κ
  have hσ : ∀ c, (σ c)′ = 0 := fun c => hconst (κ c)
  obtain ⟨-, hcov, hrep⟩ := repOfS_sound (L := L) e₀ c o h
  obtain ⟨φ, hφ, htop⟩ := hrep σ hσ S X hX hdef
  let ρ : RealizationK o.T C L :=
    { ρ := φ, κ := κ, cst := hφ.2.2.1, deriv := hφ.1, const := hconst, constants := hC,
      gen := adjoin_range_of_isRepS σ e₀ o hcov S X φ hφ hgen }
  have hs := rischK₀E_sound (P k) checkTowerS (hP k) o.T o.top ρ
  have hρ : ρ.ρ o.top = e₀.eval σ S X := htop
  show ResultE.Holds κ S X (ResultE.viaP c o h (rischK₀E (P k) checkTowerS o.T o.top))
  generalize rischK₀E (P k) checkTowerS o.T o.top = r at hs ⊢
  cases r with
  | integral a b => simpa [ResultE.Holds, RischResultK.Holds, hρ] using hs
  | notElementary => simpa [ResultE.Holds, RischResultK.Holds, hρ] using hs
  | invalidTower w => simpa [ResultE.Holds, RischResultK.Holds] using hs
  | unknown => trivial

/-- **`ranAbs`** (TB-S2's realization of the descended tower). -/
theorem ansSound_ranAbs (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀))
    (hW : c.hasW = false) :
    AnsSound (ResultE.ranAbs c o h T₀ top₀ hd (rischK₀E (P k) checkTowerS T₀ top₀)) := by
  intro C L _ _ _ _ _ _ κ hconst hC S X hX hgen hdef hyp
  obtain ⟨hLD, s, hs, hA⟩ := hyp
  obtain ⟨-, ρ, hD, hx, hc, htop, hsub⟩ := repOfC_specialize_full (cfFQ rep k (nEL e₀)).ι
    (liftHom k (nEL e₀)) rfl (nEL e₀) (cfFQ rep k (nEL e₀)).σ e₀ c o h T₀ top₀ hd hW κ hconst S X
    hX hLD s hs hA hdef
  let ρR : RealizationK T₀ C L :=
    { ρ := ρ, κ := κ, cst := hc, deriv := hD, const := hconst, constants := hC,
      gen := adjoin_top_of_sub e₀ κ S X hgen ρ hx hsub }
  have hs' := rischK₀E_sound (P k) checkTowerS (hP k) T₀ top₀ ρR
  have hρ : ρR.ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X := htop
  show ResultE.Holds κ S X (ResultE.ranAbs c o h T₀ top₀ hd (rischK₀E (P k) checkTowerS T₀ top₀))
  generalize rischK₀E (P k) checkTowerS T₀ top₀ = r at hs' ⊢
  cases r with
  | integral a b => simpa [ResultE.Holds, RischResultK.Holds, hρ] using hs'
  | notElementary => simpa [ResultE.Holds, RischResultK.Holds, hρ] using hs'
  | invalidTower w => simpa [ResultE.Holds, RischResultK.Holds] using hs'
  | unknown => trivial

/-- **`ranGen`** (TB-S1's realization at the answer's `κ'`). -/
theorem ansSound_ranGen (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (hd : o.descent = none) (hW : c.hasW = false) :
    AnsSound (ResultE.ranGen c o h hd (rischK₀E (P (k + nEL e₀)) checkTowerS o.T o.top)) := by
  intro C L _ _ _ _ _ _ κ hconst hC S X hX hgen hdef hyp
  obtain ⟨κ', hκι, hLC, hA⟩ := hyp
  set ι := (cfFQ rep k (nEL e₀)).ι
  have hιi : Function.Injective ι := (liftHom k (nEL e₀)).injective
  obtain ⟨-, hcov, hmain⟩ := repOfC_sound (C := C) (L := L) ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
    (e₀.mapC ι) c o h hd hW
  have hcomp : ((algebraMap C L).comp κ').comp (liftHom k (nEL e₀)) = (algebraMap C L).comp κ :=
    RingHom.ext fun c₀ => by
      simp only [RingHom.comp_apply]; rw [show liftHom k (nEL e₀) c₀ = ι c₀ from rfl, hκι]
  have hdef' : (e₀.mapC ι).Defined ((algebraMap C L).comp κ') S X := by
    rw [show ι = ⇑(liftHom k (nEL e₀)) from rfl, Risch.TB.ExprK.defined_mapC, hcomp]; exact hdef
  obtain ⟨φ, hrep, htop⟩ := hmain κ' (fun c => hconst _) S X hX κ hκι hA hLC hdef'
  have hevalm : ∀ s₀ : ExprK (FQ k), (s₀.mapC ι).eval ((algebraMap C L).comp κ') S X =
      s₀.eval ((algebraMap C L).comp κ) S X := by
    intro s₀; rw [show ι = ⇑(liftHom k (nEL e₀)) from rfl, Risch.TB.ExprK.eval_mapC, hcomp]
  have hgenφ : IntermediateField.adjoin C (Set.range φ) = ⊤ := by
    refine eq_top_iff.2 (hgen ▸ IntermediateField.adjoin_le_iff.mpr ?_)
    rintro y (rfl | ⟨s₀, hs₀, rfl⟩)
    · rw [← hrep.2.1]; exact IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hs₀
      have hp' : p < (e₀.mapC ι).subterms.length := by
        rw [subterms_mapC hιi, List.length_map]; exact hp
      obtain ⟨v, hv⟩ := hcov p hp'
      have hφv := hrep.2.2.2 _ hv
      rw [subterms_mapC hιi, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hp),
        List.getElem_map, hevalm] at hφv
      rw [← hφv]; exact IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
  let ρR : RealizationK o.T C L :=
    { ρ := φ, κ := κ', cst := hrep.2.2.1, deriv := hrep.1, const := hconst,
      constants := hC, gen := hgenφ }
  have hs' := rischK₀E_sound (P (k + nEL e₀)) checkTowerS (hP _) o.T o.top ρR
  have hρ : ρR.ρ o.top = e₀.eval ((algebraMap C L).comp κ) S X := by
    change φ o.top = _; rw [htop, hevalm]
  show ResultE.Holds κ S X (ResultE.ranGen c o h hd
    (rischK₀E (P (k + nEL e₀)) checkTowerS o.T o.top))
  generalize rischK₀E (P (k + nEL e₀)) checkTowerS o.T o.top = r at hs' ⊢
  cases r with
  | integral a b => simpa [ResultE.Holds, RischResultK.Holds, hρ] using hs'
  | notElementary => simpa [ResultE.Holds, RischResultK.Holds, hρ] using hs'
  | invalidTower w => simpa [ResultE.Holds, RischResultK.Holds] using hs'
  | unknown => trivial

/-- **The relation route** (`ranRel`, both halves; any proposer, any `kummer`). -/
theorem ansSound_relRoute (rel : RelProp) (pp : PtProp) (kummer : Bool) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) :
    AnsSound (integrateE.relRoute P rel pp kummer rep e₀ c o h hd) := by
  cases hW : c.hasW with
  | true => rw [relRoute_hasW P rel pp kummer rep e₀ c o h hd hW]; exact ansSound_refused _
  | false =>
    unfold integrateE.relRoute
    simp only [hW, Bool.or_false]
    split
    · exact ansSound_refused _
    · split
      · exact ansSound_refused _
      · next rc sc pt hfind =>
        have hok := List.find?_some hfind
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨⟨⟨hrc, hirr⟩, hsc⟩, htf⟩, -⟩ := hok
        intro C L _ _ _ _ _ _ κ hconst hC S X hX hgen hdef hyp
        refine ⟨fun hall => ?_, fun hne => ?_⟩
        · exact ranRel_integral_sound P hP rep e₀ c o h hd hW rc sc hrc hsc htf κ hconst hC S X
            hX hdef hyp hall
        · exact ranRel_notElementary_sound P hP rep e₀ c o h hd hW rc sc pt hrc hirr hsc htf κ
            hconst hC S X hX hgen hdef hyp hne

/-- **A checked certificate, run** (`runCert`): sound whenever its `onNotFree` is. -/
theorem ansSound_runCert (pp : PtProp) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (onNotFree : o.descent = none → ResultE rep e₀) (hnf : ∀ hd, AnsSound (onNotFree hd)) :
    AnsSound (integrateE.runCert P pp rep e₀ c o h onNotFree) := by
  cases hW : c.hasW with
  | true => rw [runCert_hasW P pp rep e₀ c o h onNotFree hW]; exact ansSound_refused _
  | false =>
    unfold integrateE.runCert
    simp only [hW, Bool.false_eq_true, ↓reduceIte]
    split
    · next T₀ top₀ hd => exact ansSound_ranAbs P hP rep e₀ c o h T₀ top₀ hd hW
    · next hd =>
      split
      · exact ansSound_ranGen P hP rep e₀ c o h hd hW
      · exact hnf hd

/-- **The builder route** (`fromBuilder`, the zero-log hook included: any proposer `zr`). -/
theorem ansSound_fromBuilder (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) :
    AnsSound (integrateE.fromBuilder P rel zr pp kummer B rep e₀) := by
  unfold integrateE.fromBuilder
  dsimp only
  cases B.build rep e₀ with
  | error w => exact ansSound_refused _
  | ok c =>
    dsimp only
    split
    · exact ansSound_refused _
    · next o h =>
      refine ansSound_runCert P hP pp rep e₀ c o h _ fun hd => ?_
      split
      · split
        · next _ c' _ _ o' h' =>
          split
          · exact ansSound_runCert P hP pp rep e₀ c' o' h' _ fun hd' =>
              ansSound_relRoute P hP rel pp kummer rep e₀ c' o' h' hd'
          · exact ansSound_relRoute P hP rel pp kummer rep e₀ c o h hd
        · exact ansSound_relRoute P hP rel pp kummer rep e₀ c o h hd
      · exact ansSound_relRoute P hP rel pp kummer rep e₀ c o h hd

omit hP in
/-- **C-S7 (goal; v3, re-review N-6, rule 9c). The run is sound for any run parameters meeting
B-S1, any relation proposer, any zero-log rebuild and either `kummer`**, every builder and
representative (as ADR 0039's `rischK₀_sound` for any `P`): every witness and proposal that passes
the run's checks gives a true answer. C-S2's `sound` is this at `dyn` (B-S6). -/
theorem integrateE_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (B : TowerBuilderFQ k) (rep : FQRep) : ExpSound (integrateE P rel zr pp kummer B rep) := by
  intro e₀
  show AnsSound (integrateE P rel zr pp kummer B rep e₀)
  unfold integrateE
  split
  · split
    · next c _ o h =>
      exact ansSound_viaP P hP rep e₀ c o h
    · exact ansSound_fromBuilder P hP rel zr pp kummer B rep e₀
  · exact ansSound_fromBuilder P hP rel zr pp kummer B rep e₀

end Risch.S2b

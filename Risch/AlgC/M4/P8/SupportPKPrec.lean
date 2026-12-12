import Risch.AlgC.M4.P8.PrecNPK
import Risch.AlgC.M4.P7.SupportPrecP
import Risch.GC.K.Rep
import Risch.GC.K.PrinComplete

/-!
# ADR 0062 P8-S4 (part): `supportPK`'s divisor does not depend on the precision (internal)

P7's `supportP_prec` over `Kᵢ`. Only a ℚ-place's `ys`, `M` and `z0` depend on `N` (`placeP`); `sepFK` reads the
places' `μ`, `α`, `resgen` and the ℚ-fibre's `π` and `sep`, which do not. So every fibre of `supportPK N` has the same
`π` and `sep` as `supportPK 0`'s, i.e. `supportPK N = repS (supportPK 0) r` (`supportPK_repS`), and C0's
`wdivFun_repS_of`/`checkMults_repS_of` give the same divisor and the same multiplicity check (`supportPK_prec`).
`rbFactorP` searches on `supportPK … 0` and certifies on `supportPK` at `precNPK`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField

section Skel

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-- A place without its `N`-dependent fields. -/
def skP (w : Risch.GC.K.PlaceWK K W) : Risch.GC.K.PlaceWK K W := { w with ys := [], M := 0, z0 := 0 }

/-- A ℚ-fibre with multiplicities, without its places' `N`-dependent fields. -/
def skF {W₀ : Type} (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) : Risch.GC.K.FibreWK ℚ W₀ × List ℤ :=
  (⟨z.1.π, z.1.places.map skP, z.1.sep⟩, z.2)

lemma getD_map_skP_resgen {W₀ : Type} [Inhabited W₀] (l : List (Risch.GC.K.PlaceWK ℚ W₀)) (i : ℕ) :
    ((l.map skP).getD i default).resgen = (l.getD i default).resgen := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]; rfl
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]

end Skel

section SepK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K]

lemma plK_skF (Fs : FactorSystem K) {W₀ : Type} (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) :
    plK Fs (skF z) πj = plK Fs z πj := by
  unfold plK skF
  dsimp only
  rw [List.zip_map_left, List.zipIdx_map, List.flatMap_map]
  rfl

lemma sepFK_skF (Fs : FactorSystem K) (n : ℕ) (mc : MaxCert K) {W₀ : Type} [Inhabited W₀]
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) :
    sepFK Fs n mc (skF z) πj = sepFK Fs n mc z πj := by
  unfold sepFK
  rw [plK_skF]
  dsimp only
  refine List.map_congr_left fun ab _ => ?_
  simp only [skF, List.length_map, getD_map_skP_resgen]

end SepK

section Run

variable (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀)

lemma placeQP_skP (C : Curve ℚ) (π : PQ) (N N' : ℕ) (ge : PQ × ℕ) :
    skP (placeQP S₀ C π N ge) = skP (placeQP S₀ C π N' ge) := by
  unfold placeQP; split_ifs <;> rfl

lemma fibreQP_skF (C : Curve ℚ) (π : PQ) (N N' : ℕ) (ms : List ℤ) :
    skF (fibreQP S₀ C π N, ms) = skF (fibreQP S₀ C π N', ms) := by
  simp only [skF, fibreQP, List.map_map]
  congr 3
  funext ge; exact placeQP_skP S₀ C π N N' ge

lemma fibreP_skF (C : Curve ℚ) (π : PQ) (N N' : ℕ) (ms : List ℤ) :
    skF (fibreP F S₀ C π N, ms) = skF (fibreP F S₀ C π N', ms) := by
  unfold fibreP
  split_ifs
  · exact fibreQP_skF S₀ C π N N' ms
  · unfold fibreNFP
    split_ifs
    · simp only [skF, List.map_map]; rfl
    · rfl

lemma supportP_skF (inp : AlgInput) (N N' : ℕ) :
    ((supportP F S₀ inp N).fins.zip (zeroOnK (supportP F S₀ inp N)).fin).map skF =
      ((supportP F S₀ inp N').fins.zip (zeroOnK (supportP F S₀ inp N')).fin).map skF := by
  simp only [zeroOnK, zip_map_self, List.map_map]
  simp only [supportP, List.map_map]
  congr 1; funext πe
  simp only [Function.comp_apply]
  have h := fibreP_skF F S₀ inp.C πe.1 N N' []
  have hl : (fibreP F S₀ inp.C πe.1 N).places.length = (fibreP F S₀ inp.C πe.1 N').places.length := by
    have := congrArg (fun z => z.1.places.length) h
    simpa [skF] using this
  have hz : (fibreP F S₀ inp.C πe.1 N).places.map (fun _ => (0 : ℤ)) =
      (fibreP F S₀ inp.C πe.1 N').places.map (fun _ => (0 : ℤ)) := by
    simp only [List.map_const', hl]
  simp only [skF] at h ⊢
  rw [hz]
  simpa using h

end Run

section RunK

variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)

lemma supportP_inf_skF (N N' : ℕ) :
    skF ((supportP F S₀ inp N).inf, (zeroOnK (supportP F S₀ inp N)).inf) =
      skF ((supportP F S₀ inp N').inf, (zeroOnK (supportP F S₀ inp N')).inf) := by
  have h := fibreQP_skF S₀ inp.C.atInf pX N N' []
  have hl : (fibreQP S₀ inp.C.atInf pX N).places.length = (fibreQP S₀ inp.C.atInf pX N').places.length := by
    have := congrArg (fun z => z.1.places.length) h
    simpa [skF] using this
  simp only [zeroOnK, supportP, skF] at h ⊢
  rw [List.map_const', List.map_const', hl]
  simpa using h

/-- Each finite fibre's `π` and `sep` do not depend on `N`. -/
lemma supportPK_πsep (N N' : ℕ) :
    (supportPK F P S₀ inp N).fins.map (fun fw => (fw.π, fw.sep)) =
      (supportPK F P S₀ inp N').fins.map (fun fw => (fw.π, fw.sep)) := by
  have h : ∀ N, (supportPK F P S₀ inp N).fins.map (fun fw => (fw.π, fw.sep)) =
      (((supportP F S₀ inp N).fins.zip (zeroOnK (supportP F S₀ inp N)).fin).map skF).flatMap fun z =>
        (b2_facs (F P) (mapP z.1.π)).map fun πj => (πj, sepFK (F P) inp.C.n (MaxCert.bc (mcPowP inp.C)) z πj) := by
    intro N
    unfold supportPK b2_G
    dsimp only
    rw [List.map_map, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun z _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun πj _ => ?_
    simp only [Function.comp_apply, sepFK_skF]
  rw [h N, h N', supportP_skF F S₀ inp N N']

lemma supportPK_inf_π (N N' : ℕ) : (supportPK F P S₀ inp N).inf.π = (supportPK F P S₀ inp N').inf.π := rfl

lemma supportPK_inf_sep (N N' : ℕ) : (supportPK F P S₀ inp N).inf.sep = (supportPK F P S₀ inp N').inf.sep := by
  unfold supportPK
  dsimp only
  rw [← sepFK_skF, supportP_inf_skF F S₀ inp N N', sepFK_skF]
  rfl

/-- **`supportPK N` is a replacement of `supportPK 0`'s places.** -/
lemma supportPK_repS (N N' : ℕ) :
    supportPK F P S₀ inp N' = Risch.GC.K.repS (supportPK F P S₀ inp N)
      ⟨(supportPK F P S₀ inp N').fins.map (some ·.places), some (supportPK F P S₀ inp N').inf.places⟩ := by
  have hπs := supportPK_πsep F P S₀ inp N N'
  have hlen : (supportPK F P S₀ inp N').fins.length = (supportPK F P S₀ inp N).fins.length := by
    simpa using (congrArg List.length hπs).symm
  set s := supportPK F P S₀ inp N
  set s' := supportPK F P S₀ inp N'
  have hinfπ : s'.inf.π = s.inf.π := supportPK_inf_π F P S₀ inp N' N
  have hinfs : s'.inf.sep = s.inf.sep := supportPK_inf_sep F P S₀ inp N' N
  rcases hs' : s' with ⟨fins', inf'⟩
  simp only [Risch.GC.K.repS, Risch.GC.K.repFibre]
  congr 1
  · rw [hs'] at hlen hπs
    apply List.ext_getElem (by simpa using hlen)
    intro k hk1 hk2
    rw [List.getElem_mapIdx]
    have hk0 : k < s.fins.length := by simpa using hk2
    rw [List.getD_eq_getElem _ _ (by simpa using hk1), List.getElem_map]
    have e := congrArg (fun l => l[k]?) hπs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem hk1, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at e
    rcases hf : fins'[k] with ⟨π', pl', sp'⟩
    rw [hf] at e
    simp only [Risch.GC.K.repFibre, e.1, e.2]
  · rw [hs'] at hinfπ hinfs
    rcases inf' with ⟨π', pl', sp'⟩
    simp only at hinfπ hinfs
    simp [Risch.GC.K.repFibre, hinfπ, hinfs]

/-- **`supportPK`'s divisor and multiplicity check do not depend on the precision.** -/
theorem supportPK_prec [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)]
    (hC : ClassP inp.C) (N : ℕ) (m : Mults) :
    Risch.GC.K.wdivFun (inp.C.baseChange (NF P)) (supportPK F P S₀ inp N) m =
        Risch.GC.K.wdivFun (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) m ∧
      (Risch.GC.K.checkMults (supportPK F P S₀ inp 0) m = true →
        Risch.GC.K.checkMults (supportPK F P S₀ inp N) m = true) := by
  have h0 := suppFacts_supportPK F P S₀ inp hC 0
  have hN := suppFacts_supportPK F P S₀ inp hC N
  rw [supportPK_repS F P S₀ inp 0 N] at hN ⊢
  exact ⟨Risch.GC.K.wdivFun_repS_of _ _ _ _ _ _ m h0 hN, fun hm => Risch.GC.K.checkMults_repS_of h0 hN hm⟩

end RunK

end Risch.AlgC.M4.P8

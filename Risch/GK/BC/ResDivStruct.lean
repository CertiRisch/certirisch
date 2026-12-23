import Risch.GK.BC.BCSupp

/-!
# ADR 0065 GK group 5: `bcSupp`'s structure and coverage, along `φ : K₀ →+* K`

Generic twins of `Risch/AlgC/M4/P8/ResDivPKStruct.lean` (`tPK`, `b2_H_tPK`, `mem_tPK`, `mem_tPK_of`; `avgInfK_tPK` is
in `Risch/GK/C6a/ResDivSpec.lean`),
of `Risch/GC/C6a/ResDivSpec.lean` §Gen (`uC`, `bcSupp_fins`, `bcSupp_inf_places`) and of
`Risch/GC/C6a/BCSupp.lean`/`BCSigned.lean` (`listed_bcSupp_of`, `listed_bcSupp`), with any base `K₀` for ℚ and any
field hom `φ : K₀ →+* K` along which `K` is algebraic. Group 4 left them ℚ-only (the run's closure did not need
them); the root-block semantic layer over `K` uses them at `φ = presHom` (`K → Kᵢ = NF (presField w)`). Same proofs.
The ℚ `listed_bcSupp_of` is this file's instance at `φ = Rat.castHom (NF P)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.AlgC
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)
open IsDedekindDomain

namespace Risch.GK.BC

lemma zip_map_selfK {α β : Type*} (l : List α) (f : α → β) : l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

section Gen

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W₀ W : Type} [Inhabited W₀] [Inhabited W]

/-- The pairs (`K₀`-place, `K`-factor) of the `K`-fibre `πⱼ` over the `K₀`-fibre `z`, in `b2_H`'s order. -/
def tPK (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK K₀ W₀) (πj : Poly K) :
    List (Risch.GC.K.PlaceWK K₀ W₀ × Poly K) :=
  z.places.flatMap fun w => ((b2_facs Fs (CM.pm φ w.μ)).filter fun μk => decide (b2_piOf φ Fs z.π w.α μk = πj)).map
    fun μk => (w, μk)

lemma b2_H_tPK (S : IrrCertSystem K W) (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK K₀ W₀) (πj : Poly K) :
    (b2_H φ S Fs (z, z.places.map fun _ => (0 : ℤ)) πj).map Prod.fst =
      (tPK φ Fs z πj).map fun a => PlaceWK.bcAt φ S a.1 a.2 πj := by
  unfold b2_H tPK
  rw [zip_map_selfK, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun w _ => ?_
  rw [List.map_map, List.map_map]; rfl

variable {φ} in
lemma mem_tPK {Fs : FactorSystem K} {z : Risch.GC.K.FibreWK K₀ W₀} {πj : Poly K}
    {a : Risch.GC.K.PlaceWK K₀ W₀ × Poly K} (ha : a ∈ tPK φ Fs z πj) :
    a.1 ∈ z.places ∧ a.2 ∈ b2_facs Fs (CM.pm φ a.1.μ) ∧ b2_piOf φ Fs z.π a.1.α a.2 = πj := by
  unfold tPK at ha
  obtain ⟨w, hw, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨μk, hμk, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hm, hp⟩ := List.mem_filter.1 hμk
  exact ⟨hw, hm, of_decide_eq_true hp⟩

variable {φ} in
lemma mem_tPK_of {Fs : FactorSystem K} {z : Risch.GC.K.FibreWK K₀ W₀} {w : Risch.GC.K.PlaceWK K₀ W₀}
    (hw : w ∈ z.places) {μk : Poly K} (hμk : μk ∈ b2_facs Fs (CM.pm φ w.μ)) :
    (w, μk) ∈ tPK φ Fs z (b2_piOf φ Fs z.π w.α μk) := by
  unfold tPK
  exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨hμk, decide_eq_true rfl⟩, rfl⟩⟩

/-- The (`K₀`-fibre, `K`-factor) pairs indexing `bcSupp`'s finite fibres. -/
def uC (Fs : FactorSystem K) (s : Risch.GC.K.WSuppK K₀ W₀) : List (Risch.GC.K.FibreWK K₀ W₀ × Poly K) :=
  s.fins.flatMap fun z => (b2_facs Fs (CM.pm φ z.π)).map fun πj => (z, πj)

lemma bcSupp_fins (S : IrrCertSystem K W) (Fs : FactorSystem K) (C : Curve K₀) (mc mci : MaxCert K₀)
    (s : Risch.GC.K.WSuppK K₀ W₀) :
    (bcSupp φ S Fs C mc mci s).fins = (uC φ Fs s).map fun zb =>
      (⟨zb.2, (tPK φ Fs zb.1 zb.2).map fun a => PlaceWK.bcAt φ S a.1 a.2 zb.2,
        sepFK φ Fs C.n (CM.mapMC φ mc) (zb.1, zb.1.places.map fun _ => (0 : ℤ)) zb.2⟩ :
        Risch.GC.K.FibreWK K W) := by
  unfold bcSupp uC b2_G zeroOnK
  dsimp only
  rw [zip_map_selfK, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun z _ => ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun πj _ => ?_
  simp only [Function.comp_apply]
  rw [b2_H_tPK]

lemma bcSupp_inf_places (S : IrrCertSystem K W) (Fs : FactorSystem K) (C : Curve K₀) (mc mci : MaxCert K₀)
    (s : Risch.GC.K.WSuppK K₀ W₀) :
    (bcSupp φ S Fs C mc mci s).inf.places =
      (tPK φ Fs s.inf (bcSupp φ S Fs C mc mci s).inf.π).map
        fun a => PlaceWK.bcAt φ S a.1 a.2 (bcSupp φ S Fs C mc mci s).inf.π := by
  unfold bcSupp zeroOnK
  dsimp only
  rw [b2_H_tPK]

lemma bcSupp_inf_π (S : IrrCertSystem K W) (Fs : FactorSystem K) (C : Curve K₀) (mc mci : MaxCert K₀)
    (s : Risch.GC.K.WSuppK K₀ W₀) :
    (bcSupp φ S Fs C mc mci s).inf.π = (b2_facs Fs (CM.pm φ s.inf.π)).headD pXK := rfl

end Gen

/-! ## Coverage (C6a-3-S7 along `φ`) -/

section Listed

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W₀ : Type} [Inhabited W₀]

/-- **C6a-3-S7 given the local facts, along `φ`.** If every finite place of `C` containing `g` is named in `s`, then
every finite place of `C_K` containing `g` is named in `bcSupp s`. -/
theorem listed_bcSupp_of (Fs : FactorSystem K) (S₀ : IrrCertSystem K₀ W₀) (C : Curve K₀)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)] (hn : 2 ≤ C.n)
    (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) {B Bi : OrderBasis K₀} {mc mci : MaxCert K₀}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK K₀ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s)
    (hc : CompleteBC φ S₀ Fs.toIrrCert C B) (hd : DistinctBC φ S₀ Fs.toIrrCert C B) (g : Poly K₀)
    (hcov : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
      algebraMap (Polynomial K₀) (Risch.GC.K.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal →
        ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)))
    (hQ' : algebraMap (Polynomial K) (Risch.GC.K.OC (CM.mapC φ C))
      ((CPolynomial.toPoly g).map φ) ∈ Q'.asIdeal) :
    ∃ fK ∈ (bcSupp φ Fs.toIrrCert Fs C mc mci s).fins, ∃ wK ∈ fK.places,
      Risch.GC.K.PlaceIs (CM.mapC φ C) wK Q'.asIdeal := by
  classical
  set S : IrrCertSystem K Unit := Fs.toIrrCert
  obtain ⟨hBK, -⟩ := basisFacts_bcC φ C hB hBi
  have hspK := span_bcC φ C hB
  -- the `K₀`-place under `Q'`
  obtain ⟨v, e, he, hmem, hval⟩ := exists_under φ hK C (CM.mapC φ C) (bcMap φ C) (bcMap_algebraMap φ C) Q'
  have hloQ : LiesOver C φ (.inl Q') (.inl v) e := ⟨he, hval⟩
  have hgv : algebraMap (Polynomial K₀) (Risch.GC.K.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal := by
    rw [hmem, b2_bcMap_poly, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hQ'
  obtain ⟨fw, hfw, w, hwm, hPw⟩ := hcov v hgv
  have hfwc := hs.fibs fw hfw
  have hwc := (Risch.GC.K.checkFibre_spec hfwc).1 w hwm
  obtain ⟨-, hb, -⟩ := b2_local_w_gen φ hK S₀ S Fs C B mc hs.fin hBK hc hd hspK fw.π w hwc v hPw
  obtain ⟨μk, hμk, hQμ⟩ := hb Q' e hloQ
  set πj := b2_piOf φ Fs fw.π w.α μk with hπj_def
  have hπj : πj ∈ b2_facs Fs (CM.pm φ fw.π) := (b2_piOf_facts φ Fs hwc hμk).1
  have hzb : (fw, πj) ∈ uC φ Fs s := List.mem_flatMap.2 ⟨fw, hfw, List.mem_map.2 ⟨πj, hπj, rfl⟩⟩
  have hmemF : (⟨πj, (tPK φ Fs fw πj).map fun a => PlaceWK.bcAt φ S a.1 a.2 πj,
      sepFK φ Fs C.n (CM.mapMC φ mc) (fw, fw.places.map fun _ => (0 : ℤ)) πj⟩ : Risch.GC.K.FibreWK K Unit) ∈
      (bcSupp φ Fs.toIrrCert Fs C mc mci s).fins := by
    rw [bcSupp_fins]; exact List.mem_map.2 ⟨(fw, πj), hzb, rfl⟩
  exact ⟨_, hmemF, _, List.mem_map.2 ⟨(w, μk), mem_tPK_of hwm hμk, rfl⟩, hQμ⟩

/-- **C6a-3-S7 along `φ`** (`listed_bcSupp`): coverage over `K` for any `K₀`-support with `SuppFacts`, given the `K₀`
checks of its own bases, when `K` is algebraic over `K₀` through `φ`. -/
theorem listed_bcSupp (Fs : FactorSystem K) (S₀ : IrrCertSystem K₀ W₀) (C : Curve K₀)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)] (hn : 2 ≤ C.n)
    (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) {B Bi : OrderBasis K₀} {mc mci : MaxCert K₀}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK K₀ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) (g : Poly K₀)
    (hcov : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
      algebraMap (Polynomial K₀) (Risch.GC.K.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal →
        ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)))
    (hQ' : algebraMap (Polynomial K) (Risch.GC.K.OC (CM.mapC φ C))
      ((CPolynomial.toPoly g).map φ) ∈ Q'.asIdeal) :
    ∃ fK ∈ (bcSupp φ Fs.toIrrCert Fs C mc mci s).fins, ∃ wK ∈ fK.places,
      Risch.GC.K.PlaceIs (CM.mapC φ C) wK Q'.asIdeal := by
  obtain ⟨hBK, -⟩ := basisFacts_bcC φ C hB hBi
  have hspK := span_bcC φ C hB
  exact listed_bcSupp_of φ Fs S₀ C hn hK hB hBi s hs
    (place_complete_C φ hK S₀ Fs.toIrrCert C B mc hs.fin hs.span hBK hspK)
    (place_distinct_C φ hK S₀ Fs.toIrrCert C B mc hs.fin hs.span hBK hspK) g hcov Q' hQ'

end Listed

end Risch.GK.BC

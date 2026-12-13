import Risch.AlgC.M4.P8.ShareP
import Risch.AlgC.M4.P8.ResDivPKStruct
import Risch.AlgC.M4.P7.PrecNP
import Risch.AlgC.M4.P7.PrimeCofP

/-!
# ADR 0062 P8-D4 `precNPK` and P8-S2 `precPP_supportPK` (§2.29.2 step 4)

As P7-D3/P7-S6 on the base-changed support. `supportPK`'s skeleton (the fibres' `π`s and each place's `e`) does not
depend on `N`: base change keeps `μ`, `α`, `e` of each ℚ-witness, and those do not depend on `N` (`placeP`). Every
`Kᵢ`-witness has `ys = ys_w.map mapP`, so `≥ N` coefficients, and every place at infinity has `e = e_w = 1`.
`precNPK` reads `precPP`'s bounds off the skeleton at `N = 0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P7
  Risch.NumField

/-- **P8-D4 `precNPK`.** The precision passed to `supportP` so that `precPP` holds on `supportPK` for `m`: P7's
`precNP` read off `supportPK` at `N = 0`. -/
def precNPK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (m : Mults) : ℕ :=
  let s0 := supportPK F P S₀ inp 0
  let finB := (((s0.fins.map fun fw => fw.places.map (·.e)).zip m.fin).map fun ld =>
    ((ld.1.zip ld.2).map fun ed => cE ld.1 ld.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0).foldl max 0
  let infB := (((s0.inf.places.map (·.e)).zip m.inf).map fun ed =>
    boundOfP (inp.C.baseChange (NF P)) s0 m + (deltaP s0 m).natDegree + ed.2.natAbs + ed.1).foldl max 0
  finB + infB + 1

section Key

variable {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀)

/-- The `N`-free data of a ℚ-witness. -/
def keyW (w : Risch.GC.K.PlaceWK ℚ W₀) : PQ × PQ × ℕ := (w.μ, w.α, w.e)

lemma placeQP_key (C : Curve ℚ) (π : PQ) (N N' : ℕ) (ge : PQ × ℕ) :
    keyW (placeQP S₀ C π N ge) = keyW (placeQP S₀ C π N' ge) := by
  unfold placeQP; split_ifs <;> rfl

lemma fibreQP_key (C : Curve ℚ) (π : PQ) (N N' : ℕ) :
    (fibreQP S₀ C π N).places.map keyW = (fibreQP S₀ C π N').places.map keyW := by
  simp only [fibreQP, List.map_map]
  congr 1; funext ge; exact placeQP_key S₀ C π N N' ge

lemma fibreP_key (F : FactorDeliverable) (C : Curve ℚ) (π : PQ) (N N' : ℕ) :
    (fibreP F S₀ C π N).places.map keyW = (fibreP F S₀ C π N').places.map keyW := by
  unfold fibreP
  split_ifs
  · exact fibreQP_key S₀ C π N N'
  · unfold fibreNFP
    split_ifs
    · simp only [List.map_map]; rfl
    · rfl

/-- **`supportP`'s `N`-free skeleton.** -/
lemma supportP_key (F : FactorDeliverable) (inp : AlgInput) (N N' : ℕ) :
    (supportP F S₀ inp N).fins.map (fun z => (z.π, z.places.map keyW)) =
      (supportP F S₀ inp N').fins.map (fun z => (z.π, z.places.map keyW)) := by
  simp only [supportP, List.map_map]
  congr 1; funext πe
  simp only [Function.comp_apply, fibreP_π, fibreP_key S₀ F inp.C πe.1 N N']

lemma supportP_inf_key (F : FactorDeliverable) (inp : AlgInput) (N N' : ℕ) :
    (supportP F S₀ inp N).inf.places.map keyW = (supportP F S₀ inp N').inf.places.map keyW :=
  fibreQP_key S₀ inp.C.atInf pX N N'

lemma supportP_inf_π (F : FactorDeliverable) (inp : AlgInput) (N N' : ℕ) :
    (supportP F S₀ inp N).inf.π = (supportP F S₀ inp N').inf.π := rfl

end Key

section SkelK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {W₀ : Type} [Inhabited W₀]

/-- The `e`s of `tPK`, from the key data. -/
def tPKe (Fs : FactorSystem K) (π : PQ) (l : List (PQ × PQ × ℕ)) (πj : Poly K) : List ℕ :=
  l.flatMap fun t => ((b2_facs Fs (mapP t.1)).filter fun μk => decide (b2_piOf Fs π t.2.1 μk = πj)).map fun _ => t.2.2

lemma tPK_e (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀) (πj : Poly K) :
    (tPK Fs z πj).map (fun a => a.1.e) = tPKe Fs z.π (z.places.map keyW) πj := by
  unfold tPK tPKe
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun w _ => ?_
  rw [List.map_map]; rfl

end SkelK

section Run

variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)

/-- `supportPK`'s finite skeleton: each fibre's `π` and its places' `e`s. -/
lemma supportPK_skel (N N' : ℕ) :
    (supportPK F P S₀ inp N).fins.map (fun fw => (fw.π, fw.places.map (·.e))) =
      (supportPK F P S₀ inp N').fins.map (fun fw => (fw.π, fw.places.map (·.e))) := by
  have h : ∀ N, (supportPK F P S₀ inp N).fins.map (fun fw => (fw.π, fw.places.map (·.e))) =
      ((supportP F S₀ inp N).fins.map fun z => (z.π, z.places.map keyW)).flatMap fun k =>
        (b2_facs (F P) (mapP k.1)).map fun πj => (πj, tPKe (F P) k.1 k.2 πj) := by
    intro N
    unfold supportPK b2_G zeroOnK
    dsimp only
    rw [zip_map_self, List.flatMap_map, List.map_map, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun z _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun πj _ => ?_
    simp only [Function.comp_apply]
    rw [b2_H_tPK, List.map_map]
    congr 1
    exact tPK_e (F P) z πj
  rw [h N, h N', supportP_key S₀ F inp N N']

lemma supportPK_inf_e (N N' : ℕ) :
    (supportPK F P S₀ inp N).inf.places.map (·.e) = (supportPK F P S₀ inp N').inf.places.map (·.e) := by
  have h : ∀ N, (supportPK F P S₀ inp N).inf.places.map (·.e) =
      tPKe (F P) (supportP F S₀ inp N).inf.π ((supportP F S₀ inp N).inf.places.map keyW)
        ((b2_facs (F P) (mapP (supportP F S₀ inp N).inf.π)).headD pXK) := by
    intro N
    unfold supportPK zeroOnK
    dsimp only
    rw [b2_H_tPK, List.map_map]
    exact tPK_e (F P) _ _
  rw [h N, h N', supportP_inf_key S₀ F inp N N', supportP_inf_π S₀ F inp N N']

end Run

section Gen

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

lemma clearExpK_eqK (fw : Risch.GC.K.FibreWK K W) (ds : List ℤ) : clearExpK fw ds = cE (fw.places.map (·.e)) ds := by
  unfold clearExpK cE
  rw [List.zip_map_left, List.map_map]
  rfl

lemma aexpOfK_eqK (s : Risch.GC.K.WSuppK K W) (m : Mults) :
    aexpOfK s m = ((s.fins.map fun fw => fw.places.map (·.e)).zip m.fin).map fun ld => cE ld.1 ld.2 := by
  unfold aexpOfK
  rw [List.zip_map_left, List.map_map]
  congr 1
  funext fd
  simp [clearExpK_eqK]

end Gen

section Run2

variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)

lemma supportPK_π (N N' : ℕ) :
    (supportPK F P S₀ inp N).fins.map (·.π) = (supportPK F P S₀ inp N').fins.map (·.π) := by
  have := congrArg (List.map Prod.fst) (supportPK_skel F P S₀ inp N N')
  rw [List.map_map, List.map_map] at this; exact this

lemma supportPK_es (N N' : ℕ) :
    (supportPK F P S₀ inp N).fins.map (fun fw => fw.places.map (·.e)) =
      (supportPK F P S₀ inp N').fins.map (fun fw => fw.places.map (·.e)) := by
  have := congrArg (List.map Prod.snd) (supportPK_skel F P S₀ inp N N')
  rw [List.map_map, List.map_map] at this; exact this

lemma deltaP_supportPK (m : Mults) (N N' : ℕ) :
    deltaP (supportPK F P S₀ inp N) m = deltaP (supportPK F P S₀ inp N') m := by
  unfold deltaP
  rw [supportPK_π F P S₀ inp N N', aexpOfK_eqK, aexpOfK_eqK, supportPK_es F P S₀ inp N N']

lemma supportPK_ys (N : ℕ) :
    (∀ fw ∈ (supportPK F P S₀ inp N).fins, ∀ x ∈ fw.places, N ≤ x.ys.length) ∧
      ∀ x ∈ (supportPK F P S₀ inp N).inf.places, N ≤ x.ys.length := by
  have hys := supportP_ys S₀ F inp N
  refine ⟨fun fw hfw x hx => ?_, fun x hx => ?_⟩
  · unfold supportPK b2_G at hfw
    dsimp only at hfw
    obtain ⟨fz, hfz, rfl⟩ := List.mem_map.1 hfw
    obtain ⟨z, hz, hfz⟩ := List.mem_flatMap.1 hfz
    obtain ⟨πj, -, rfl⟩ := List.mem_map.1 hfz
    obtain ⟨w, hw, μk, -, -, rfl⟩ := b2_mem_ws _ _ hx
    show N ≤ (w.ys.map mapP).length
    rw [List.length_map]; exact hys.1 z.1 (List.of_mem_zip hz).1 w hw
  · unfold supportPK at hx
    dsimp only at hx
    obtain ⟨w, hw, μk, -, -, rfl⟩ := b2_mem_ws _ _ hx
    show N ≤ (w.ys.map mapP).length
    rw [List.length_map]; exact hys.2 w hw

lemma supportPK_inf_e_one [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (N : ℕ) :
    ∀ x ∈ (supportPK F P S₀ inp N).inf.places, x.e = 1 := by
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S₀ inp hCs hsq hsm N
  have he1 := inf_e_one Risch.GC.K.degOnePrimeQ inp.C hCs hsm hsq _ _ _ _ _ hsF
  intro x hx
  unfold supportPK at hx
  dsimp only at hx
  obtain ⟨w, hw, μk, -, -, rfl⟩ := b2_mem_ws _ _ hx
  exact he1 w hw

/-- **P8-S2 `precPP_supportPK`: the precision obligation over `Kᵢ`.** -/
theorem precPP_supportPK [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (N : ℕ) (m : Mults)
    (hN : precNPK F P S₀ inp m ≤ N) : precPP (inp.C.baseChange (NF P)) (supportPK F P S₀ inp N) m = true := by
  classical
  have hys := supportPK_ys F P S₀ inp N
  have he1 := supportPK_inf_e_one F P S₀ inp hC N
  have hδ := deltaP_supportPK F P S₀ inp m N 0
  have hbd : boundOfP (inp.C.baseChange (NF P)) (supportPK F P S₀ inp N) m =
      boundOfP (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) m := by
    unfold boundOfP; rw [hδ]
  unfold precPP precPKFin
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨fun fd hfd wd hwd => ?_, fun wm hwm => ?_⟩
  · have hlen := hys.1 fd.1 (List.of_mem_zip hfd).1 wd.1 (List.of_mem_zip hwd).1
    have h1 : (fd.1.places.map (·.e), fd.2) ∈
        ((supportPK F P S₀ inp 0).fins.map fun fw => fw.places.map (·.e)).zip m.fin := by
      rw [← supportPK_es F P S₀ inp N 0, List.zip_map_left]
      exact List.mem_map.2 ⟨fd, hfd, rfl⟩
    have h2 : (wd.1.e, wd.2) ∈ (fd.1.places.map (·.e)).zip fd.2 := by
      rw [List.zip_map_left]; exact List.mem_map.2 ⟨wd, hwd, rfl⟩
    have hle1 := le_foldl_max (List.mem_map.2 ⟨_, h2, rfl⟩ : cE (fd.1.places.map (·.e)) fd.2 * wd.1.e +
      wd.2.natAbs + wd.1.e ∈ ((fd.1.places.map (·.e)).zip fd.2).map fun ed =>
        cE (fd.1.places.map (·.e)) fd.2 * ed.1 + ed.2.natAbs + ed.1)
    have hle2 := le_foldl_max (List.mem_map.2 ⟨_, h1, rfl⟩ : (((fd.1.places.map (·.e)).zip fd.2).map fun ed =>
        cE (fd.1.places.map (·.e)) fd.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0 ∈
      (((supportPK F P S₀ inp 0).fins.map fun fw => fw.places.map (·.e)).zip m.fin).map fun ld =>
        ((ld.1.zip ld.2).map fun ed => cE ld.1 ld.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0)
    have hP : precNPK F P S₀ inp m ≤ N := hN
    dsimp only [precNPK] at hP
    rw [clearExpK_eqK]
    have habs : wd.2 ≤ (wd.2.natAbs : ℤ) := Int.le_natAbs
    constructor <;> push_cast <;> omega
  · have hlen := hys.2 wm.1 (List.of_mem_zip hwm).1
    have hwe := he1 wm.1 (List.of_mem_zip hwm).1
    have h1 : (wm.1.e, wm.2) ∈ ((supportPK F P S₀ inp 0).inf.places.map (·.e)).zip m.inf := by
      rw [← supportPK_inf_e F P S₀ inp N 0, List.zip_map_left]
      exact List.mem_map.2 ⟨wm, hwm, rfl⟩
    have hle := le_foldl_max (List.mem_map.2 ⟨_, h1, rfl⟩ :
      boundOfP (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) m +
        (deltaP (supportPK F P S₀ inp 0) m).natDegree + wm.2.natAbs + wm.1.e ∈
      (((supportPK F P S₀ inp 0).inf.places.map (·.e)).zip m.inf).map fun ed =>
        boundOfP (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) m +
          (deltaP (supportPK F P S₀ inp 0) m).natDegree + ed.2.natAbs + ed.1)
    have hP : precNPK F P S₀ inp m ≤ N := hN
    dsimp only [precNPK] at hP
    rw [hbd, hδ]
    have habs : wm.2 ≤ (wm.2.natAbs : ℤ) := Int.le_natAbs
    exact ⟨hwe, by omega⟩

end Run2

end Risch.AlgC.M4.P8

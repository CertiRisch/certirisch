import Risch.AlgC.M4.P7.ResDivInfThm
import Risch.AlgC.M4.P6.FibQFibreP
import Risch.AlgC.M4.P6.PrinKerP

/-!
# ADR 0062 P7-D3, P7-S6 (D): the precision obligation (`precNP`, `precPP_supportP`)

`supportP F S inp N`'s skeleton (the `π`s, the number of places, their `e`) does not depend on `N`, and every witness
has `≥ N` coefficients `ys` (`placeP`'s `precP e N = max N (e + 1)`). `precNP` reads the bounds of `precPP` off the
skeleton at `N = 0`; at every `N ≥ precNP`, `precPP` holds (P7-S6).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M2

variable {W : Type} [Inhabited W]

section Skel

variable (S : IrrCertSystem ℚ W) (C : Curve ℚ)

lemma placeP_ys_length (π μ α η : PQ) (e N : ℕ) (u r : List PQ) : N ≤ (placeP S C π μ α η e N u r).ys.length := by
  simp only [placeP, ysP, List.length_take, length_liftYs, List.length_cons, List.length_nil, P6.precP]
  omega

lemma placeQP_e (π : PQ) (N : ℕ) (ge : PQ × ℕ) : (placeQP S C π N ge).e = ge.2 := by
  unfold placeQP; split_ifs <;> rfl

lemma placeQP_ys (π : PQ) (N : ℕ) (ge : PQ × ℕ) : N ≤ (placeQP S C π N ge).ys.length := by
  unfold placeQP; split_ifs <;> exact placeP_ys_length _ _ _ _ _ _ _ _ _ _

lemma fibreQP_e (π : PQ) (N N' : ℕ) :
    (fibreQP S C π N).places.map (·.e) = (fibreQP S C π N').places.map (·.e) := by
  simp only [fibreQP, List.map_map]
  congr 1
  funext ge
  simp [placeQP_e]

lemma fibreQP_ys (π : PQ) (N : ℕ) : ∀ w ∈ (fibreQP S C π N).places, N ≤ w.ys.length := by
  intro w hw
  obtain ⟨ge, -, rfl⟩ := List.mem_map.1 hw
  exact placeQP_ys S C π N ge

lemma fibreP_e (F : FactorDeliverable) (π : PQ) (N N' : ℕ) :
    (fibreP F S C π N).places.map (·.e) = (fibreP F S C π N').places.map (·.e) := by
  unfold fibreP
  split_ifs
  · exact fibreQP_e S C π N N'
  · unfold fibreNFP
    split_ifs
    · simp only [List.map_map]; rfl
    · rfl

lemma fibreP_ys (F : FactorDeliverable) (π : PQ) (N : ℕ) : ∀ w ∈ (fibreP F S C π N).places, N ≤ w.ys.length := by
  unfold fibreP
  split_ifs
  · exact fibreQP_ys S C π N
  · unfold fibreNFP
    split_ifs
    · intro w hw
      obtain ⟨ge, -, rfl⟩ := List.mem_map.1 hw
      exact placeP_ys_length _ _ _ _ _ _ _ _ _ _
    · simp

lemma supportP_π (F : FactorDeliverable) (inp : AlgInput) (N N' : ℕ) :
    (supportP F S inp N).fins.map (·.π) = (supportP F S inp N').fins.map (·.π) := by
  simp only [supportP, List.map_map]
  congr 1
  funext πe
  simp [fibreP_π]

/-- The skeleton: each fibre's list of `e`s. -/
def skelP (s : Risch.GC.K.WSuppK ℚ W) : List (List ℕ) := s.fins.map fun fw => fw.places.map (·.e)

lemma supportP_skel (F : FactorDeliverable) (inp : AlgInput) (N N' : ℕ) :
    skelP (supportP F S inp N) = skelP (supportP F S inp N') := by
  simp only [skelP, supportP, List.map_map]
  congr 1
  funext πe
  exact fibreP_e S inp.C F πe.1 N N'

lemma supportP_inf_e (F : FactorDeliverable) (inp : AlgInput) (N N' : ℕ) :
    (supportP F S inp N).inf.places.map (·.e) = (supportP F S inp N').inf.places.map (·.e) :=
  fibreQP_e S inp.C.atInf pX N N'

lemma supportP_ys (F : FactorDeliverable) (inp : AlgInput) (N : ℕ) :
    (∀ fw ∈ (supportP F S inp N).fins, ∀ w ∈ fw.places, N ≤ w.ys.length) ∧
      ∀ w ∈ (supportP F S inp N).inf.places, N ≤ w.ys.length := by
  refine ⟨fun fw hfw => ?_, fibreQP_ys S inp.C.atInf pX N⟩
  obtain ⟨πe, -, rfl⟩ := List.mem_map.1 hfw
  exact fibreP_ys S inp.C F πe.1 N

end Skel

section Clear

/-- `clearExpK` from the `e`s. -/
def cE (l : List ℕ) (ds : List ℤ) : ℕ := ((l.zip ds).map fun ed => (((ed.1 : ℤ) - 1 - ed.2) / (ed.1 : ℤ)).toNat).foldl max 0

lemma clearExpK_eq (fw : Risch.GC.K.FibreWK ℚ W) (ds : List ℤ) : clearExpK fw ds = cE (fw.places.map (·.e)) ds := by
  unfold clearExpK cE
  rw [List.zip_map_left, List.map_map]
  rfl

lemma aexpOfK_eq (s : Risch.GC.K.WSuppK ℚ W) (m : Mults) :
    aexpOfK s m = ((skelP s).zip m.fin).map fun ld => cE ld.1 ld.2 := by
  unfold aexpOfK skelP
  rw [List.zip_map_left, List.map_map]
  congr 1
  funext fd
  simp [clearExpK_eq]

lemma deltaP_supportP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (m : Mults) (N N' : ℕ) :
    deltaP (supportP F S inp N) m = deltaP (supportP F S inp N') m := by
  unfold deltaP
  rw [supportP_π S F inp N N', aexpOfK_eq, aexpOfK_eq, supportP_skel S F inp N N']

lemma le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max 0 := by
  have key : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ y ∈ l, y ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a b)
      refine ⟨le_trans (le_max_left a b) h1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_trans (le_max_right a y) h1
      · exact h2 y hy
  exact (key l 0).2 x hx

end Clear

/-- **P7-D3 `precNP`.** The precision passed to `supportP`, read off the skeleton at `N = 0`. -/
def precNP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (m : Mults) : ℕ :=
  let s0 := supportP F S inp 0
  let finB := (((skelP s0).zip m.fin).map fun ld =>
    ((ld.1.zip ld.2).map fun ed => cE ld.1 ld.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0).foldl max 0
  let infB := (((s0.inf.places.map (·.e)).zip m.inf).map fun ed =>
    boundOfP inp.C s0 m + (deltaP s0 m).natDegree + ed.2.natAbs + ed.1).foldl max 0
  finB + infB + 1

/-- **P7-S6 `precPP_supportP`: the precision obligation.** -/
theorem precPP_supportP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (N : ℕ) (m : Mults)
    (hN : precNP F S inp m ≤ N) : precPP inp.C (supportP F S inp N) m = true := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm N
  have hys := supportP_ys S F inp N
  have he1 := inf_e_one Risch.GC.K.degOnePrimeQ inp.C hCs hsm hsq _ _ _ _ _ hsF
  have hδ := deltaP_supportP F S inp m N 0
  have hbd : boundOfP inp.C (supportP F S inp N) m = boundOfP inp.C (supportP F S inp 0) m := by
    unfold boundOfP; rw [hδ]
  unfold precPP precPKFin
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨fun fd hfd wd hwd => ?_, fun wm hwm => ?_⟩
  · have hlen := hys.1 fd.1 (List.of_mem_zip hfd).1 wd.1 (List.of_mem_zip hwd).1
    have h1 : (fd.1.places.map (·.e), fd.2) ∈ (skelP (supportP F S inp 0)).zip m.fin := by
      rw [← supportP_skel S F inp N 0, skelP, List.zip_map_left]
      exact List.mem_map.2 ⟨fd, hfd, rfl⟩
    have h2 : (wd.1.e, wd.2) ∈ (fd.1.places.map (·.e)).zip fd.2 := by
      rw [List.zip_map_left]; exact List.mem_map.2 ⟨wd, hwd, rfl⟩
    have hle1 := le_foldl_max (List.mem_map.2 ⟨_, h2, rfl⟩ : cE (fd.1.places.map (·.e)) fd.2 * wd.1.e +
      wd.2.natAbs + wd.1.e ∈ ((fd.1.places.map (·.e)).zip fd.2).map fun ed =>
        cE (fd.1.places.map (·.e)) fd.2 * ed.1 + ed.2.natAbs + ed.1)
    have hle2 := le_foldl_max (List.mem_map.2 ⟨_, h1, rfl⟩ : (((fd.1.places.map (·.e)).zip fd.2).map fun ed =>
        cE (fd.1.places.map (·.e)) fd.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0 ∈
      ((skelP (supportP F S inp 0)).zip m.fin).map fun ld =>
        ((ld.1.zip ld.2).map fun ed => cE ld.1 ld.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0)
    have hP : precNP F S inp m ≤ N := hN
    dsimp only [precNP] at hP
    rw [clearExpK_eq]
    have habs : wd.2 ≤ (wd.2.natAbs : ℤ) := Int.le_natAbs
    constructor <;> push_cast <;> omega
  · have hlen := hys.2 wm.1 (List.of_mem_zip hwm).1
    have hwe := he1 wm.1 (List.of_mem_zip hwm).1
    have h1 : (wm.1.e, wm.2) ∈ ((supportP F S inp 0).inf.places.map (·.e)).zip m.inf := by
      rw [← supportP_inf_e S F inp N 0, List.zip_map_left]
      exact List.mem_map.2 ⟨wm, hwm, rfl⟩
    have hle := le_foldl_max (List.mem_map.2 ⟨_, h1, rfl⟩ : boundOfP inp.C (supportP F S inp 0) m +
        (deltaP (supportP F S inp 0) m).natDegree + wm.2.natAbs + wm.1.e ∈
      (((supportP F S inp 0).inf.places.map (·.e)).zip m.inf).map fun ed =>
        boundOfP inp.C (supportP F S inp 0) m + (deltaP (supportP F S inp 0) m).natDegree + ed.2.natAbs + ed.1)
    have hP : precNP F S inp m ≤ N := hN
    dsimp only [precNP] at hP
    rw [hbd, hδ]
    have habs : wm.2 ≤ (wm.2.natAbs : ℤ) := Int.le_natAbs
    exact ⟨hwe, by push_cast; omega⟩

end Risch.AlgC.M4.P7

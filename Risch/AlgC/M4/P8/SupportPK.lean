import Risch.AlgC.M4.P8.SepP
import Risch.AlgC.M3.FibreBC3
import Risch.AlgC.M3.FacsX
import Risch.AlgC.M2.RB.PrinKSpec

/-!
# ADR 0062 P8-D2 `supportPK` and its `SuppFacts` over `Kᵢ` (§2.29.2 step 2, the first checkpoint)

`supportPK F P S₀ inp N`: P6's `supportP` (over ℚ) base-changed to `K = NF P` (decision 1, §2.29.4), as milestone 3's
`resDivNFU3'` builds its support: each finite fibre's `π` and each place's `μ` are factored over `K` (`b2_G`, `b2_H`,
`PlaceWK.bcAt`), with `sepFK`'s separators; the fibre at infinity over `x` the same way. The witnesses are `Unit`, the
certificates `F P`'s (`toIrrCert`).

**`suppFacts_supportPK`**: `SuppFacts` over `C.baseChange K` for the base-changed P bases. From `suppFacts_b2_P`
(M3's assembly), `sepFK_fibre_ok_P` (the finite fibres), M3's `sepFK_fibre_named` (the fibre at infinity), and
`BasesK` (basis facts and span over `K`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.NumField
open Risch.AlgC.M4.P7 (smoothProjP_curveMap baseChange_eq_curveMap)

/-- **P8-D2 `supportPK`.** `supportP` base-changed to `NF P`. -/
def supportPK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (N : ℕ) :
    Risch.GC.K.WSuppK (NF P) Unit :=
  let Fs := F P
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := inp.C.n
  let m0 := zeroOnK (supportP F S₀ inp N)
  let mc : MaxCert (NF P) := MaxCert.bc (mcPowP inp.C)
  let mci : MaxCert (NF P) := MaxCert.bc (mcPowP inp.C.atInf)
  let πI := (b2_facs Fs (mapP (supportP F S₀ inp N).inf.π)).headD pXK
  ⟨(b2_G S Fs (sepFK Fs n mc) ((supportP F S₀ inp N).fins.zip m0.fin)).map Prod.fst,
    ⟨πI, (b2_H S Fs ((supportP F S₀ inp N).inf, m0.inf) πI).map Prod.fst, sepFK Fs n mci ((supportP F S₀ inp N).inf, m0.inf) πI⟩⟩

/-- **`SuppFacts` for `supportPK`** over `Kᵢ` (the first checkpoint). -/
theorem suppFacts_supportPK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)]
    (hC : ClassP inp.C) (N : ℕ) :
    Risch.GC.K.SuppFacts (F P).toIrrCert (inp.C.baseChange (NF P)) (OrderBasis.bc (powBK inp.C.n))
      (MaxCert.bc (mcPowP inp.C)) (OrderBasis.bc (powBK inp.C.atInf.n)) (MaxCert.bc (mcPowP inp.C.atInf))
      (supportPK F P S₀ inp N) := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hn : 2 ≤ inp.C.n := by have := hCs.1; omega
  haveI : Fact (Irreducible inp.C.atInf.toPolyK) := inferInstance
  haveI : Fact (Irreducible (inp.C.atInf.baseChange (NF P)).toPolyK) := by
    rw [← atInf_baseChange]; infer_instance
  have hs := suppFacts_supportP F S₀ inp hCs hsq hsm N
  have hm := checkMults_zeroOnK (supportP F S₀ inp N)
  have hsmK : SmoothProjP (inp.C.baseChange (NF P)).n
      ((inp.C.baseChange (NF P)).toPoly.map (mapRingHom (algebraMap (NF P) (AlgebraicClosure (NF P))))) := by
    have h := smoothProjP_curveMap (algebraMap ℚ (NF P)) inp.C hC
    rwa [← baseChange_eq_curveMap] at h
  have hBK := basisFacts_bcP (NF P) inp.C hC
  have hspK := span_bcP (NF P) inp.C hC
  have hBKi := basisFacts_bcP_inf (NF P) inp.C hC
  have hlenOf : ∀ z ∈ (supportP F S₀ inp N).fins.zip (zeroOnK (supportP F S₀ inp N)).fin, z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact fun z hz => hm'.1.2 z hz
  have hleni : (zeroOnK (supportP F S₀ inp N)).inf.length = (supportP F S₀ inp N).inf.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at hm'
    exact hm'.2
  have hπ : (supportP F S₀ inp N).inf.π = pX := hs.piInf
  unfold supportPK
  dsimp only
  refine suppFacts_b2_P S₀ (F P).toIrrCert (F P) inp.C hn (powBK inp.C.n) (mcPowP inp.C) (powBK inp.C.atInf.n)
    (mcPowP inp.C.atInf) hBK hspK hBKi (supportP F S₀ inp N) hs (zeroOnK (supportP F S₀ inp N)) hm _ (fun z hz πj hπj => ?_) _ ?_ ?_
  · exact sepFK_fibre_ok_P NF.isAlgebraic S₀ (F P).toIrrCert (F P) inp.C hsm hsmK hn (powBK inp.C.n)
      (mcPowP inp.C) hs.fin hBK hspK z (hlenOf z hz) (hs.fibs _ (List.of_mem_zip hz).1) πj hπj
  · have hBKi' : Risch.GC.K.BasisFacts (inp.C.atInf.baseChange (NF P))
        (OrderBasis.bc (K := NF P) (powBK inp.C.atInf.n)) (MaxCert.bc (mcPowP inp.C.atInf)) :=
      cb_basisFacts_transfer inp.C.atInf _ (bcMap _ inp.C.atInf) (bcMap_y _ inp.C.atInf)
        (bcMap_algebraMap _ inp.C.atInf) rfl rfl hs.inf
    rw [hπ, b2_facs_pX, List.headD_cons, atInf_baseChange]
    exact sepFK_fibre_named S₀ (F P).toIrrCert (F P) inp.C.atInf (by show 1 ≤ inp.C.n; omega) hs.inf hBKi'
      ((supportP F S₀ inp N).inf, (zeroOnK (supportP F S₀ inp N)).inf) hleni hs.fibInf pXK (by rw [hπ, b2_facs_pX]; simp)
      (b2_sum_pX _ _ _ _ hleni hs.fibInf hπ)
      (fun w _ => by
        rw [show (pXK : Poly (NF P)).natDegree = 1 by
          rw [CPolynomial.natDegree_toPoly, show CPolynomial.toPoly (pXK : Poly (NF P)) = X
            from CPolynomial.X_toPoly, natDegree_X], Nat.mod_one])
  · rw [hπ, b2_facs_pX]; rfl

end Risch.AlgC.M4.P8

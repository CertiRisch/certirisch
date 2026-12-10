import Risch.AlgC.M4.P6.OrdCompP2
import Risch.AlgC.M4.P6.TorsP

/-!
# ADR 0062 P6-S5 `ordRedP_complete`

Under `RedHypP`, with `degWK s m = 0` and `ordFuelP p n ≤ fuel`, `ordRedP` answers. `D̄` is a degree-0 divisor on `C̄`
(`redDivσP_deg`), Frobenius-stable (`redDivσP_frob`), algebraic (`redDivσP_alg`) and on `C̄` (`redDivσP_onCurve`),
over a residue field algebraic over `ZMod p` (`isAlgebraic_residue`). So `ordFuelP_bound` gives an `N ≤ ordFuelP p n`
with `N·D̄` principal, the rows at `N` are solvable (`solvable_of_linEqP`), and the lazy search finds some `N`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP)
open Risch.AlgC.M3 (degK3)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgCM : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR in
/-- **P6-S5 `ordRedP_complete`.** -/
theorem ordRedP_complete (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hdeg : Risch.AlgC.M2.degWK s m = 0) (h : RedHypP R σ₀ C s)
    (fuel : ℕ) (hfuel : ordFuelP R.p C.n ≤ fuel) :
    ∃ N, ordRedP R C s m fuel = some N := by
  classical
  haveI : Algebra.IsAlgebraic (ZMod R.p) 𝓀[𝕂] := isAlgebraic_residue
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hF := h.hF R hR C s
  have hsmCp : SmoothCp (bivσ σ₀ C.toPoly) := smoothCp_of_goodRed σ₀ C hC hF h.good
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of C B mc Bi mci s m hsF hm
  have hD' : ∀ u, D u = wdivFun C s m u := fun u => congrFun hD u
  obtain ⟨hshb, hmonb, hdegb⟩ := redBivσ_facts (σ₀ := σ₀) R C hC
  set Fz : (ZMod R.p)[X][X] := bivL (FlistP R C) with hFz
  have hFz : Fz.map (mapRingHom (algebraMap (ZMod R.p) 𝓀[𝕂])) = redBivσ σ₀ C.toPoly :=
    bivLL_redListP R hR C hC.2.1 hF
  have hinj : Function.Injective (mapRingHom (algebraMap (ZMod R.p) 𝓀[𝕂])) :=
    Polynomial.map_injective _ (algebraMap (ZMod R.p) 𝓀[𝕂]).injective
  have hsh : ∀ i j, (Fz.coeff i).coeff j ≠ 0 → i + j ≤ C.n := fun i j hij => by
    refine hshb i j ?_
    rw [← hFz, coeff_map, coe_mapRingHom, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap (ZMod R.p) 𝓀[𝕂]).injective).2 hij
  have hmon : Fz.Monic := monic_of_injective hinj (by rw [hFz]; exact hmonb)
  have hdegz : Fz.natDegree = C.n := by rw [← natDegree_map_eq_of_injective hinj, hFz, hdegb]
  obtain ⟨N, hN1, hNle, hlin⟩ := ordFuelP_bound (K := 𝓀[𝕂]) R.p C.n hn Fz hsh hmon hdegz
    (by rw [hFz]; exact h.good) (by rw [hFz]; exact h.topSep) (redDivσP σ₀ C D)
    (fun Q hQ => by rw [hFz]; exact redDivσP_onCurve R hR C B mc Bi mci s hC hF hsmCp hsF m h.piInt D hD' Q hQ)
    (by rw [redDivσP_deg R C hC hsq hsm B mc Bi mci s m hsF hm D hD', hdeg])
    (redDivσP_frob R hR C B mc Bi mci s hC hsq hsm hsF m h.hint
      (fun w hw => ⟨(h.hintInf w hw).1, (h.hintInf w hw).2.2⟩) D hD')
    (redDivσP_alg R hR C B mc Bi mci s hC hsq hsm hsF m h.hint
      (fun w hw => ⟨(h.hintInf w hw).1, (h.hintInf w hw).2.2⟩) D hD')
  rw [hFz] at hlin
  have hsolv := solvable_of_linEqP R hR C B mc Bi mci s hC hsq hsm hsF m hm h D hD N hlin
  have hpr : R.p.Prime := Fact.out
  simp only [ordRedP, dif_pos hpr]
  exact ordSearchP_isSome R.p C.n _ _ (liftS R s) m fuel 1 N hN1 (by omega) hsolv

end Risch.AlgC.M4.P6

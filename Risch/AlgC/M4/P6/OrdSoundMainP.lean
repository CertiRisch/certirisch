import Risch.AlgC.M4.P6.OrdSoundP2
import Risch.AlgC.M4.P6.PrinSub
import Risch.AlgC.M4.P6.TorsP
import Risch.AlgC.M4.SmoothCpProof
import Risch.JacK.ResAlgClosed

/-!
# ADR 0062 P6-S4: `ordRedP` is sound

`ordRedP_sound`: if `ordRedP` answers `N`, then `1 ≤ N` and `N·D̄` is principal on `C̄`. A kernel vector of the
rows gives `b̄ = Σ bₖ yᵏ`; with `q̄ = qBarK`, the rows give `ord(q̄) + N·D̄ ≤ ord(b̄)` at every point of `C̄`
(`hge_fibP`, `hge_offP`, `hge_infP`), `D̄` lies on `C̄` (`redDivσP_onCurve`) and has degree `degWK s m = 0`
(`redDivσP_deg`), so `prinP_of_ge` gives `div(b̄/q̄) = N·D̄`.

The reduction hypotheses are raw here; P6-S4/S5's packaged form comes to the lead for sign-off.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP oEv bVec denExp)
open Risch.AlgC.M3 (degK3)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgSm : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR in
open Classical in
/-- **P6-S4 (raw hypotheses).** -/
theorem ordRedP_sound_raw (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hgood : SmoothProjP C.n (redBivσ σ₀ C.toPoly))
    (hTsep : (topF C.n (redBivσ σ₀ C.toPoly)).Separable)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true) (hdeg : Risch.AlgC.M2.degWK s m = 0)
    (hint : HintK R s)
    (hintI : ∀ w ∈ s.inf.places, polyIntK R w.μ = true ∧ polyIntK R w.α = true ∧ polyIntK R (lget w.ys 0) = true)
    (hπi : ∀ fw ∈ s.fins, polyIntK R fw.π = true)
    (hPi : (redPolyσ σ₀ (CPolynomial.toPoly (piProdK s))).Separable)
    (hok : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, HokP R (σ₀ := σ₀) C w)
    (hokI : ∀ w ∈ s.inf.places, HokInfP R C w)
    (fuel N : ℕ) (hN : ordRedP R C s m fuel = some N) (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    1 ≤ N ∧ LinEqP C.n (redBivσ σ₀ C.toPoly) (N • redDivσP σ₀ C D) 0 := by
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hsmCp : SmoothCp (bivσ σ₀ C.toPoly) := smoothCp_of_goodRed σ₀ C hC hF hgood
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨hπi, hPi, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  have hD' : ∀ u, D u = wdivFun C s m u := fun u => congrFun hD u
  -- the search's answer and a kernel vector
  have hpr : R.p.Prime := Fact.out
  simp only [ordRedP, dif_pos hpr] at hN
  obtain ⟨hN1, -, hsolv⟩ := ordSearchP_some R.p C.n _ _ (liftS R s) m fuel 1 N hN
  refine ⟨hN1, ?_⟩
  unfold solvableNP at hsolv
  obtain ⟨v, hv0, hrows⟩ := Risch.AlgC.M1.exists_kernel_rows _ _ hsolv
  simp only [rowsAllP, List.mem_append] at hrows
  generalize hdq' : dqP (liftS R s) m N = dq at hrows
  generalize hM' : boundP C.n (liftS R s) m N = M at v hv0 hrows
  have hM := hM'.symm
  have hdq := hdq'.symm
  have hrowsF : ∀ ρ ∈ rowsFinP R.p (FlistP R C) (liftS R s) m N (unkP C.n M),
      ∑ j : Fin (unkP C.n M).length, ρ.getD j.1 0 * v j = 0 :=
    fun ρ hρ => hrows ρ (Or.inl hρ)
  have hrowsI : ∀ ρ ∈ rowsInfP R.p (FsListP R C) (liftS R s) m N M dq (unkP C.n M),
      ∑ j : Fin (unkP C.n M).length, ρ.getD j.1 0 * v j = 0 :=
    fun ρ hρ => hrows ρ (Or.inr hρ)
  have hUn : ∀ j : Fin (unkP C.n M).length, ((unkP C.n M).get j).1 < C.n := fun j => (unkP_get C.n M j).1
  -- `b̄ ≠ 0` and the resultant
  set b : Fin C.n → (𝓀[𝕂])[X] := fun i => (bVec C.n (unkP C.n M) v i).map (algebraMap (ZMod R.p) 𝓀[𝕂]) with hb
  have hbne : b ≠ 0 := by
    intro h0
    apply Risch.AlgC.M1.bVec_ne_zero C.n _ (unkP_nodup C.n M) hUn v hv0
    funext k
    have := congrFun h0 k
    simp only [hb, Pi.zero_apply] at this
    exact (Polynomial.map_eq_zero_iff (algebraMap (ZMod R.p) 𝓀[𝕂]).injective).1 this
  obtain ⟨hsh, hmon, hdegF⟩ := redBivσ_facts (σ₀ := σ₀) R C hC
  have hres : resultant (redBivσ σ₀ C.toPoly) (bivOfVec b) ≠ 0 :=
    resultant_ne_zero_of_lt C.n hn _ hsh hgood hmon hdegF _ (bivOfVec_ne_zero hbne) (natDegree_bivOfVec_lt C.n hn b)
  have hq0 : qBarK R (σ₀ := σ₀) s m N ≠ 0 := (qBarK_monic R hR s 0 hsep hπm m N).ne_zero
  refine ⟨b, qBarK R (σ₀ := σ₀) s m N, ?_⟩
  rw [sub_zero]
  refine prinP_of_ge C.n hn _ hsh hmon hdegF hgood hTsep _ b _ hq0 hres ?_ ?_ ?_
  · intro P hP
    have hP' : redDivσP σ₀ C D P ≠ 0 := fun h0 => hP (by rw [Finsupp.smul_apply, h0, smul_zero])
    exact redDivσP_onCurve R hR C B mc Bi mci s hC hF hsmCp hsF m hπi D hD' P hP'
  · rw [Risch.AlgC.M3.degK3_nsmul, redDivσP_deg R C hC hsq hsm B mc Bi mci s m hsF hm D hD', hdeg, mul_zero]
  · intro P hP
    rcases P with ⟨x, y⟩ | u
    · by_cases hk : ∃ k : Fin s.fins.length,
          (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0
      · obtain ⟨k, hk⟩ := hk
        exact hge_fibP R hR C B mc Bi mci s hC hsm hF hgood hsmCp hsF m hm hint hπi hPi hok D hD N
          (unkP C.n M) hUn v hrowsF x y hP k hk
      · push Not at hk
        exact hge_offP R hR C B mc Bi mci s hC hF hgood hsmCp hsF m hπi hPi D hD' N (unkP C.n M) v x y hP hk
    · exact hge_infP R hR C B mc Bi mci s hC hsq hsm hF hsmCp hTsep hsF m hm hπi hPi hintI hokI D hD N M dq
        hM hdq v hrowsI u hP

end Risch.AlgC.M4.P6

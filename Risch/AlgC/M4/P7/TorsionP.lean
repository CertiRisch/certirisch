import Risch.AlgC.M4.P7.TorsAuxP
import Risch.AlgC.M4.P7.EqDAP
import Risch.AlgC.M4.P7.TaylorRedP
import Risch.AlgC.M4.Top
import Risch.AlgC.M4.B5
import Risch.AlgC.M4.P6.RedDegP
import Risch.AlgC.M4.P6.OrdSoundP2
import Risch.AlgC.M4.P6.PrinSub

/-!
# ADR 0062 P7-S1: the plane torsion theorem (`torsion_iff_red_P`)

Milestone 3's `torsion_iff_red_bK3` on P (§2.28.2 (A)). With `N·D̄ ∼ 0` mod `p` and `D` torsion over `K`, `N·D` is
principal. By contradiction:
1. Riemann over `K` (`exists_reducedP`): `N·D ∼ E − d·A`, `E ≥ 0` reduced along `A`, `1 ≤ d ≤ g`;
2. `Ē ∼ dĀ` (`linEqP_redDivσP` and `N·D̄ ∼ 0`, `prinP_sub`);
3. F-S1 in characteristic `p` (`eq_dA_of_linEqP`, H9 at `d` from `det M_g`): `Ē = dĀ`, so `E` is affine;
4. check (i) (`checkI_of_redDiv`) and H8 (`E(A) = 0`);
5. T1 (`pkPrime`): `k·(E − d·A)` is not principal, but `k·(E − d·A) ∼ k·N·D ∼ 0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

lemma rel_sub_zero {C : Curve K} [Fact (Irreducible C.toPolyK)] {F G : Divisor C} {a : FF C}
    (ha : PrincipalRel C F G a) : PrincipalRel C (F - G) 0 a :=
  ⟨ha.1, fun v => by rw [ha.2 v]; congr 1; simp⟩

lemma redDivσP_nonneg {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (E : Divisor C) (hE0 : 0 ≤ E) : 0 ≤ redDivσP σ C E := by
  classical
  intro P
  rw [redDivσP, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun v _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg (by have := hE0 v; simpa using this) ?_
  unfold ptsRedσP
  split_ifs
  · rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun _ _ => by rw [Finsupp.single_apply]; split_ifs <;> omega
  · simp

/-- **The plane torsion theorem for any degree-0 divisor** (§2.28.22 E1): P7-S1 with the support replaced by
`deg D = 0`, and `RedHypP` by its three fields that the proof reads. -/
theorem torsion_iff_red_P_div (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
    (hsepb : (topF C.n (redBivσ σ C.toPoly)).Separable)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : pIntK R xA = true) (hyA : pIntK R yA = true)
    (hsep : (fibre C xA).Separable) (hchart : pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hdet : pUnitK R (detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true)
    (hfibp : ((redBivσ σ C.toPoly).map (evalRingHom (Risch.JacK.rd (embσ σ xA)))).Separable)
    (D : Divisor C) (hdD : degP C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqP C.n (redBivσ σ C.toPoly) (N • redDivσP σ C D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨N, hN, a, ha⟩
  rintro ⟨k, hk, a₁, hka⟩
  by_contra hNo
  push Not at hNo
  have hn3 : 3 ≤ C.n := hC.1
  have hint' : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hint i j)
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have hyA' : ‖σ yA‖ ≤ 1 := (hR.isInt_iff _).1 hyA
  have hsm𝕂 := smoothProjP_𝕂 σ C hC hint' hgood
  have hsmC := smoothCp_of_goodRed σ C hC hint' hgood
  have hsmCI := smoothCp_atInf σ C hC hsq hint' hgood hsepb
  obtain ⟨vA, hvA⟩ := exists_placeAt C σ hsm (by omega) xA yA hA
  set A : Place C := .inl vA with hAdef
  obtain ⟨E, r, a, hEred, hprin⟩ := exists_reducedP C σ hC hsq hsm hsm𝕂 hint' hsmC hsmCI A (N • D)
  have hE0 : 0 ≤ E := hEred.1
  -- degrees
  have hcntA : cntP C A = 1 := finrank_placeAt C σ hsm (by omega) xA yA vA hvA
  have hEdeg : degP C E = -r := by
    have h0 := degP_principal C σ hC hsq hsm hsm𝕂 hint' hsmC hsmCI _ a (rel_sub_zero hprin)
    rw [sub_eq_add_neg, degP_add, degP_neg, degP_add, ← natCast_zsmul, degP_zsmul, degP_zsmul, degP_single,
      hdD, hcntA] at h0
    push_cast at h0
    linarith
  have hEnn : 0 ≤ degP C E := Finsupp.sum_nonneg fun v _ =>
    mul_nonneg (by have := hE0 v; simpa using this) (Nat.cast_nonneg _)
  have hd1 : 1 ≤ -r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    have hE : E = 0 := eq_zero_of_degP C E hE0 (by omega)
    apply hNo a
    rw [hE, hr0, zero_smul, add_zero] at hprin
    exact hprin
  set d : ℕ := (-r).toNat with hddef
  have hdd : (d : ℤ) = -r := Int.toNat_of_nonneg (by omega)
  have hd1' : 1 ≤ d := by omega
  have hEA : E A = 0 := hEred.apply_eq_zero
  -- `d ≤ g` (Riemann on `E − A`)
  have hdg : d ≤ (C.n - 1) * (C.n - 2) / 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨z, hz0, hz⟩ := exists_mem_LSpace C σ hC hsq hsm hsm𝕂 hint' hsmC hsmCI
      (E - Finsupp.single A 1) (by
        change (genusP C.n : ℤ) ≤ degP C (E - Finsupp.single A 1)
        rw [sub_eq_add_neg, degP_add, degP_neg, degP_single, hEdeg, hcntA, genusP]
        push_cast
        omega)
    rw [hEred.2] at hz
    exact hz0 hz
  -- `Ē ∼ dĀ`
  set Fb := redBivσ σ C.toPoly with hFbdef
  set Ab : PtK3 𝓀[PadicAlgCl R.p] := .inl (Risch.JacK.rd (embσ σ xA), Risch.JacK.rd (embσ σ yA)) with hAbdef
  obtain ⟨hshb, hFbm, hFbd⟩ := redBivσ_facts R C hC (σ₀ := σ)
  have hl1 := linEqP_redDivσP σ C hC hsq hsm hsm𝕂 hint' hsmC hsmCI hgood hsepb (N • D)
    (E + r • Finsupp.single A 1) a hprin
  rw [redDivσP_nsmul, redDivσP_add, redDivσP_zsmul, redDivσP_single_placeAt C σ hC hsm xA yA hxA' vA hvA] at hl1
  obtain ⟨b₁, q₁, hp₁⟩ := hred
  obtain ⟨b₂, q₂, hp₂⟩ := hl1
  obtain ⟨b, q, hp⟩ := prinP_sub C.n (by omega) Fb hshb hFbm hFbd hgood hsepb hp₁ hp₂
  have hlinE : LinEqP C.n Fb (redDivσP σ C E) ((d : ℤ) • Finsupp.single Ab 1) := by
    refine ⟨b, q, ?_⟩
    convert hp using 1
    rw [hdd, hAbdef, neg_smul, sub_neg_eq_add, sub_zero, sub_sub_cancel]
  -- F-S1 in characteristic `p`
  obtain ⟨L, hL⟩ := leftInv_of_det_unit_aux R σ hR C hint xA yA hA hxA hyA hchart hdet d hd1' hdg
  have hAb0 : evalAt Fb (Risch.JacK.rd (embσ σ xA)) (Risch.JacK.rd (embσ σ yA)) = 0 := by
    have h1 := rd_evalAt (bivσ σ C.toPoly) (ξ := embσ σ xA) (η := embσ σ yA) (by rw [norm_embσ]; exact hxA')
      (by rw [norm_embσ]; exact hyA')
    rw [bivσ_map_psi σ _ hint', bivσ_map_red σ _ hint', evalAt_mapP, hA, map_zero] at h1
    rw [← h1]
    exact (Risch.JacK.rd_eq_zero_iff (by simp)).2 (by simp)
  have hredE := eq_dA_of_linEqP hn3 Fb hshb hFbm hFbd hgood hsepb _ _ hAb0 hfibp d hd1'
    (hrank_of_leftInv R hR C hint xA yA hA hxA hyA hchart d L hL) (redDivσP σ C E)
    (redDivσP_nonneg σ C E hE0) hlinE
  -- `E` is affine
  have hEaff : ∀ w, E (.inr w) = 0 := by
    intro w
    by_contra hw
    have hnc : {P : PtK3 (PadicAlgCl R.p) | OverPlσP (embσ σ) C (.inr w) P}.ncard ≠ 0 := by
      rw [ncard_over C (embσ σ) hC hsq hsm (.inr w)]; exact (cntP_pos C _).ne'
    obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero hnc
    have h := pt_red_of_redDiv C R σ hC hsm E hE0 Ab d hredE (.inr w) hw P hP
    rcases P with ⟨ξ, η⟩ | u
    · exact (show False from hP).elim
    · simp [Ab, redPtP, redPt3] at h
  -- check (i), H8, and T1
  obtain ⟨hix, hiy⟩ := checkI_of_redDiv C R σ hR hC hsm hint' E hE0 hEaff xA yA hxA' hyA' d hredE
  have hDA : E ≠ d • Finsupp.single (.inl vA) 1 := by
    intro h
    have h' : E A = (d : ℤ) := by
      have := congrArg (fun F => F A) h
      simp only [Finsupp.smul_apply, Finsupp.smul_single] at this
      rw [this, hAdef, Finsupp.single_eq_same]
      simp
    rw [hEA] at h'
    omega
  have hT1 := pkPrime C hC hsq R σ hR hp2 hint hgood xA yA hA hxA hyA hsep hchart vA hvA E hE0 hEaff d hd1'
    hix hiy hDA L hL k hk
  apply hT1
  have hEr : E + r • Finsupp.single A 1 = E - d • Finsupp.single (.inl vA) 1 := by
    rw [← natCast_zsmul, hdd, neg_smul, sub_neg_eq_add]
  rw [hEr] at hprin
  have h1 := rel_nsmul C hprin k
  have h2 := rel_nsmul C hka N
  rw [smul_zero] at h2
  rw [show k • (N • D) = N • (k • D) by rw [smul_smul, smul_smul, mul_comm]] at h1
  exact ⟨_, rel_trans C (rel_symm h1) h2⟩

/-- **P7-S1. The plane torsion theorem.** -/
theorem torsion_iff_red_P (S : Risch.AlgC.IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : SuppFacts S C B mc Bi mci s) (hRH : RedHypP R σ C s)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : pIntK R xA = true) (hyA : pIntK R yA = true)
    (hsep : (fibre C xA).Separable) (hchart : pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hdet : pUnitK R (detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true)
    (hfibp : ((redBivσ σ C.toPoly).map (evalRingHom (Risch.JacK.rd (embσ σ xA)))).Separable)
    (m : Mults) (hm : checkMults s m = true) (hdeg : Risch.AlgC.M2.degWK s m = 0)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqP C.n (redBivσ σ C.toPoly) (N • redDivσP σ C D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  refine torsion_iff_red_P_div C hC hsq hsm R σ hR hp2 hRH.intF hRH.good hRH.topSep xA yA hA hxA hyA hsep hchart
    hdet hfibp D ?_ N hN hred
  rw [← degK3_redDivσP_eq C R σ hC hsq hsm D,
    redDivσP_deg R C hC hsq hsm B mc Bi mci s m hs hm D (fun v => congrFun hD v), hdeg]

end Risch.AlgC.M4.P7

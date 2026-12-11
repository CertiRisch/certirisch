import Risch.AlgC.M4.P6.CompHelpP

/-!
# ADR 0062 P6-S5 (assembly): from a principal `N·D̄` to a function the rows can see

`exists_b_of_linEqP` (the first half of the plane `solvable_of_linEqK3`): if `N·D̄ = div(b′/q′)` on `C̄`, then
`b := b′·q̄/q′` is a polynomial vector. Its divisibility by `q′` comes from `dvd_of_ordAff_ge`, since `q̄` clears
`N·D̄` (`domP`). It satisfies `ord(b) = ord(q̄) + N·D̄` at every point of `C̄`, affine and at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP oEv bVec denExp ceilPos)
open Risch.AlgC.M3 (PtK3 ordInfDatum evalBr)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
/-- **`b = b′·q̄/q′`.** -/
theorem exists_b_of_linEqP (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true) (h : RedHypP R σ₀ C s)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ)
    (hlin : LinEqP C.n (redBivσ σ₀ C.toPoly) (N • redDivσP σ₀ C D) 0) :
    ∃ b : Fin C.n → (𝓀[𝕂])[X], b ≠ 0 ∧
      (∀ x y, evalAt (redBivσ σ₀ C.toPoly) x y = 0 →
        ofENat (ordAff (redBivσ σ₀ C.toPoly) (bivOfVec b) x y) =
          ofENat (ordAff (redBivσ σ₀ C.toPoly) (Polynomial.C (qBarK R (σ₀ := σ₀) s m N)) x y) +
            (((N • redDivσP σ₀ C D) (.inl (x, y)) : ℤ) : WithTop ℤ)) ∧
      (∀ u, (topF C.n (redBivσ σ₀ C.toPoly)).IsRoot u →
        ordInfDatum (infDatumP C.n (redBivσ σ₀ C.toPoly)) b u =
          ordInfDatum (infDatumP C.n (redBivσ σ₀ C.toPoly)) (cstK C.n (qBarK R (σ₀ := σ₀) s m N)) u +
            (((N • redDivσP σ₀ C D) (.inr u) : ℤ) : WithTop ℤ)) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨h.piInt, h.piSep, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  obtain ⟨hsh, hmon, hdegF⟩ := redBivσ_facts (σ₀ := σ₀) R C hC
  set Fb := redBivσ σ₀ C.toPoly with hFb
  set q := qBarK R (σ₀ := σ₀) s m N with hqdef
  have hq0 : q ≠ 0 := (qBarK_monic R hR s 0 hsep hπm m N).ne_zero
  set E := N • redDivσP σ₀ C D with hE
  obtain ⟨b', q', hpr⟩ := hlin
  rw [sub_zero] at hpr
  obtain ⟨hq'0, -, hord⟩ := hpr
  have hfin : ∀ (r : (𝓀[𝕂])[X]), r ≠ 0 → ∀ x y, evalAt Fb x y = 0 → ordAff Fb (Polynomial.C r) x y ≠ ⊤ :=
    fun r hr x y h0 => by
      rw [ordAff_C Fb r x y h0 (h.good.1 x y h0) (fibre_monic _ hmon x).ne_zero hr]
      exact WithTop.mul_ne_top (ENat.natCast_ne_top _) (ENat.natCast_ne_top _)
  have hordA : ∀ x y, evalAt Fb x y = 0 →
      ofENat (ordAff Fb (bivOfVec b') x y) = ofENat (ordAff Fb (Polynomial.C q') x y) + ((E (.inl (x, y)) : ℤ) : WithTop ℤ) :=
    fun x y h0 => by
      have := hord (.inl (x, y)) h0
      rw [← bivOfVec_cstK C.n hn q']; exact this
  -- `b′ ≠ 0`: some point of `C̄`
  have hb'0 : b' ≠ 0 := by
    intro hb0
    obtain ⟨η, hη⟩ := IsAlgClosed.exists_root (Fb.map (evalRingHom 0)) (by
      rw [degree_eq_natDegree (fibre_monic _ hmon 0).ne_zero, hmon.natDegree_map, hdegF]
      exact_mod_cast (show 0 < C.n by omega).ne')
    have h1 := hordA 0 η hη
    rw [hb0, show bivOfVec (0 : Fin C.n → (𝓀[𝕂])[X]) = 0 by simp [bivOfVec]] at h1
    have htop : ordAff Fb 0 0 η = ⊤ := by simp [ordAff, evalSerL]
    rw [htop] at h1
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ofENat_ne_top (hfin q' hq'0 0 η hη))
    rw [← ha, ← WithTop.coe_add] at h1
    exact WithTop.coe_ne_top h1.symm
  -- `q′ ∣ q·b′`
  have hdeg0 : (Polynomial.C q * bivOfVec b').natDegree < C.n :=
    lt_of_le_of_lt (natDegree_C_mul_le q (bivOfVec b')) (natDegree_bivOfVec_lt C.n hn b')
  have hdvd := dvd_of_ordAff_ge C.n Fb hmon hdegF h.good.1 q' hq'0 _ hdeg0 fun x y h0 => by
    rw [ordAff_mul]
    refine ofENat_le_ofENat ?_
    rw [ofENat_add, hordA x y h0]
    have hdom := domP R hR C B mc Bi mci s hC hsm hsF m hm h D hD N x y h0
    rw [add_left_comm]
    exact le_add_of_nonneg_right hdom
  obtain ⟨B1, hB1⟩ := hdvd
  have hB1d : B1.natDegree < C.n := by
    rw [hB1, natDegree_C_mul (by exact hq'0)] at hdeg0; exact hdeg0
  set b : Fin C.n → (𝓀[𝕂])[X] := modF C.n Fb B1 with hbdef
  have hbB : bivOfVec b = B1 := by
    rw [hbdef, bivOfVec_modF C.n hn Fb B1 hmon hdegF, (modByMonic_eq_self_iff hmon).2 (by
      rw [degree_eq_natDegree hmon.ne_zero, hdegF]
      exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast hB1d))]
  have hsmul : (fun k => q' * b k) = (fun k => q * b' k) := by
    funext k
    have := congrArg (fun P => P.coeff k) hB1
    simp only [coeff_C_mul] at this
    rw [← hbB] at this
    have hc : ∀ c : Fin C.n → (𝓀[𝕂])[X], (bivOfVec c).coeff k = c k := fun c => by
      rw [bivOfVec, finsetSum_coeff, Finset.sum_eq_single k (fun j _ hj => by
        rw [coeff_monomial, if_neg (fun h => hj (Fin.ext h))]) (by simp), coeff_monomial, if_pos rfl]
    rw [hc, hc] at this
    exact this.symm
  refine ⟨b, ?_, fun x y h0 => ?_, fun u hu => ?_⟩
  · intro h0
    apply hb'0
    funext k
    have := congrFun hsmul k
    rw [h0, Pi.zero_apply, mul_zero] at this
    exact ((mul_eq_zero.1 this.symm).resolve_left hq0)
  · -- affine
    have h1 : ordAff Fb (Polynomial.C q') x y + ordAff Fb (bivOfVec b) x y =
        ordAff Fb (Polynomial.C q) x y + ordAff Fb (bivOfVec b') x y := by
      rw [← ordAff_mul, ← ordAff_mul, hbB, ← hB1]
    have h2 := congrArg ofENat h1
    rw [ofENat_add, ofENat_add, hordA x y h0] at h2
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ofENat_ne_top (hfin q' hq'0 x y h0))
    rw [← ha] at h2
    have h3 : (a : WithTop ℤ) + ofENat (ordAff Fb (bivOfVec b) x y) =
        (a : WithTop ℤ) + (ofENat (ordAff Fb (Polynomial.C q) x y) + (E (.inl (x, y)) : WithTop ℤ)) := by
      rw [h2, add_left_comm]
    exact (WithTop.add_left_inj WithTop.coe_ne_top).1 h3
  · -- at infinity
    have h1 := congrArg (fun c => ordInfDatum (infDatumP C.n Fb) c u) hsmul
    have hu' : ordInfDatum (infDatumP C.n Fb) b' u = ordInfDatum (infDatumP C.n Fb) (cstK C.n q') u +
        (E (.inr u) : WithTop ℤ) := hord (.inr u) hu
    rw [ordInf_smul C.n Fb u hn q' b, ordInf_smul C.n Fb u hn q b', hu',
      ordInf_cstK C.n Fb u hn q' hq'0] at h1
    have h3 : (((-(q'.natDegree : ℤ)) : ℤ) : WithTop ℤ) + ordInfDatum (infDatumP C.n Fb) b u =
        (((-(q'.natDegree : ℤ)) : ℤ) : WithTop ℤ) +
          (ordInfDatum (infDatumP C.n Fb) (cstK C.n q) u + (E (.inr u) : WithTop ℤ)) := by
      rw [h1, add_left_comm]
    exact (WithTop.add_left_inj WithTop.coe_ne_top).1 h3

end Risch.AlgC.M4.P6

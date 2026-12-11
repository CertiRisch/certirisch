import Risch.AlgC.M4.P8.ResDivPK
import Risch.AlgC.M4.P7.ResDivFinThm
import Risch.AlgC.M4.P7.ResDivInfThm
import Risch.AlgC.M4.P4.S23

/-!
# ADR 0062 P8 (§2.29.2 step 3): the residue at a place over a listed ℚ-place, without rational residues

P7's `resDivP_fin` read `res_p g = mp·aEvalP(center)` and, under `RationalResidues`, its constant coefficient. Here the
reading is kept whole: at a place `p` over the ℚ-place named by `w`, with index `k`, there is a root `θ` of `μ_w` with
`res_p g = k·r_w(θ)`, `r_w = resPolyFinP inp w` (`e_w·aEvalP` at `(α_w, ys₀_w)`, mod `μ_w`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {W : Type} [Inhabited W]
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- Reduction mod a monic `μ` keeps the value at a root of `μ`. -/
lemma eval_modByMonic_root (q μ : PQ) (hμ : (tp μ).Monic) (θ : Ck) (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    (tp (q.modByMonic μ)).eval₂ (algebraMap ℚ Ck) θ = (tp q).eval₂ (algebraMap ℚ Ck) θ := by
  rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ ((CPolynomial.monic_toPoly_iff μ).2 hμ)]
  conv_rhs => rw [← Polynomial.modByMonic_add_div (tp q) (tp μ)]
  rw [eval₂_add, eval₂_mul, hθ, zero_mul, add_zero]

/-- **The residue at a place over a listed finite ℚ-place** (P7's `resDivP_fin` without `RationalResidues`). -/
theorem res_read_fin_P (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (hC : ClassP inp.C) (hd : inp.den ≠ 0)
    (N : ℕ) (R : AlgReal inp Ck L) (p : DPlace Ck L) (v : HeightOneSpectrum (OC inp.C)) (k : ℕ)
    (hP : DOver R p (.inl v) k) (i : ℕ) (hi : i < (supportP F S inp N).fins.length) (j : ℕ)
    (hj : j < ((supportP F S inp N).fins[i]).places.length)
    (hpl : Risch.GC.K.PlaceIs inp.C (((supportP F S inp N).fins[i]).places[j]) v.asIdeal) :
    ∃ θ : Ck, (tp (((supportP F S inp N).fins[i]).places[j]).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      p.res R.gVal = (k : Ck) *
        (tp (resPolyFinP inp (((supportP F S inp N).fins[i]).places[j]))).eval₂ (algebraMap ℚ Ck) θ := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm N
  obtain ⟨hx, hy, hover⟩ := center_over_fin R p hP
  have hVm : (tp (hermP inp.C (gP inp)).r.d).Monic := hermV_monic inp.C hC inp.den hd
  have hV0 : (hermP inp.C (gP inp)).r.d ≠ 0 := fun h => hVm.ne_zero (by rw [h, CPolynomial.toPoly_zero])
  obtain ⟨mp, hmp1, hmpo, -⟩ := (res_root_P hC hd R p).1 hx
  have hres := res_g_fin R hC hd p hx hmp1 hmpo
  have hfwmem : ((supportP F S inp N).fins[i]) ∈ (supportP F S inp N).fins := List.getElem_mem hi
  have hwmem : (((supportP F S inp N).fins[i]).places[j]) ∈ ((supportP F S inp N).fins[i]).places :=
    List.getElem_mem hj
  have pc : Risch.GC.K.PlaceCheck S inp.C (powBK inp.C.n) ((supportP F S inp N).fins[i]).π
      (((supportP F S inp N).fins[i]).places[j]) :=
    Risch.GC.K.placeCheck_of (S := S) (C := inp.C) (B := powBK inp.C.n)
      ((Risch.GC.K.checkFibre_spec (hsF.fibs ((supportP F S inp N).fins[i]) hfwmem)).1 _ hwmem)
  -- the fibre's `π` vanishes at the center, so `V` does
  obtain ⟨πe, hπe, hfw⟩ := List.mem_map.1 (show (supportP F S inp N).fins[i] ∈
    (factorQ (hermP inp.C (gP inp)).r.d).map (fun πe => fibreP F S inp.C πe.1 N) from hfwmem)
  have hval := val_pi_pc inp.C (powBK inp.C.n) _ _ pc v hpl
  rw [Risch.K0.Wrap.placeVal_eq] at hval
  have hlt := lt_of_eq_of_lt hval (show WithZero.exp (-((((supportP F S inp N).fins[i]).places[j]).e : ℤ)) < 1 by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; have := pc.e_pos; omega)
  have hc := coeff0_of_val_lt R p hP _ hlt
  rw [← IsScalarTower.algebraMap_apply, ← hfw, fibreP_π] at hc
  rw [(phi_poly_x R p hx _).2] at hc
  have hVα : ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).eval ((p.φ R.x).coeff 0) = 0 := by
    obtain ⟨q, hq⟩ := dvd_of_mem_factorQ hV0 (List.mem_map.2 ⟨πe, hπe, rfl⟩)
    rw [hq, Polynomial.map_mul, eval_mul, eval_map, hc, zero_mul]
  -- the root `θ` of `μ_w` at the center
  obtain ⟨θ, hθ, hαθ, hβθ⟩ := (overPlσP_iff_root (algebraMap ℚ Ck) inp.C hsm (powBK inp.C.n) (mcPowP inp.C) hsF.fin
    _ _ pc v hpl _ _).1 hover
  refine ⟨θ, hθ, ?_⟩
  -- the multiplicity `mp = k·e_w`
  have hπirr := ((factorQ_spec _ hV0).2.2 πe hπe).2.1
  have hπfw : ((supportP F S inp N).fins[i]).π = πe.1 := by rw [← hfw, fibreP_π]
  have hz0 : algebraMap (RatFunc ℚ) (FF inp.C) (algebraMap ℚ[X] (RatFunc ℚ) (tp ((supportP F S inp N).fins[i]).π)) ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply, algebraMap_polyQ_FF]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (OC inp.C) (FF inp.C))).2 ?_
    refine (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ[X] (OC inp.C))).2 ?_
    rw [hπfw]; exact hπirr.ne_zero
  have hord := hP.2 _ _ hz0 hval
  rw [← IsScalarTower.algebraMap_apply, phi_poly_eq, hπfw] at hord
  have hπα : ((tp πe.1).map (algebraMap ℚ Ck)).eval ((p.φ R.x).coeff 0) = 0 := by
    rw [eval_map]; exact hc
  have hsep : ((tp πe.1).map (algebraMap ℚ Ck)).Separable := hπirr.separable.map
  have hsimple : (derivative ((tp πe.1).map (algebraMap ℚ Ck))).eval ((p.φ R.x).coeff 0) ≠ 0 := by
    have := hsep.aeval_derivative_ne_zero (x := (p.φ R.x).coeff 0)
      (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hπα)
    rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at this
  have hne : p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hmpo; exact WithTop.top_ne_coe hmpo
  have hord2 := order_eval_simple (p.φ R.x) hx _ _ rfl hπα hsimple hne
  rw [hord2] at hord
  have hmpk : (mp : ℤ) = k * (((supportP F S inp N).fins[i]).places[j]).e := by
    have := hmpo; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at this
    have h2 : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).order = mp := by exact_mod_cast this
    rw [← h2, hord]
  -- the residue
  have hres' : p.res R.gVal = (mp : Ck) * aEvalP inp ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0) := by
    rw [hres, if_pos hVα, aEvalP_eq hC hd _ _ hVα]; ring
  have hmpC : (mp : Ck) = (k : Ck) * ((((supportP F S inp N).fins[i]).places[j]).e : Ck) := by exact_mod_cast hmpk
  rw [hres', hmpC, resPolyFinP, CPolynomial.toPoly_mul, eval₂_mul, pC, CPolynomial.C_toPoly, eval₂_C,
    eval_modByMonic_root _ _ (Risch.GC.K.monic_of_lc pc.μlc) θ hθ, eval_aList, ← hαθ, ← hβθ, map_natCast]
  ring

/-- **The residue at a place at infinity** (P7's `resDivP_inf` without `RationalResidues`): it lies over a listed
`w_j`, and `res_p g = k·r_j(θ)` for a root `θ` of `μ_{w_j}` (`r_j = resPolyInfP`). -/
theorem res_read_inf_P (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (hC : ClassP inp.C) (hd : inp.den ≠ 0)
    (N : ℕ) (R : AlgReal inp Ck L) (p : DPlace Ck L) (w : Risch.GC.K.InfPlace inp.C) (k : ℕ)
    (hP : DOver R p (.inr w) k) (j : ℕ) (hj : j < (supportP F S inp N).inf.places.length)
    (hpl : Risch.GC.K.PlaceIs inp.C.atInf ((supportP F S inp N).inf.places[j]) w.1.asIdeal) :
    ∃ θ : Ck, (tp ((supportP F S inp N).inf.places[j]).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      p.res R.gVal = (k : Ck) *
        (tp (resPolyInfP inp ((supportP F S inp N).inf.places[j]))).eval₂ (algebraMap ℚ Ck) θ := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm N
  haveI : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf inp.C⟩
  have hsmI := smoothProjP_atInf inp.C hCs hsq hsm
  obtain ⟨β, hover, hres⟩ := center_inf hC hd R p hP
  have hwmem : (supportP F S inp N).inf.places[j] ∈ (supportP F S inp N).inf.places := List.getElem_mem hj
  have pc : Risch.GC.K.PlaceCheck S inp.C.atInf (powBK inp.C.atInf.n) (supportP F S inp N).inf.π
      ((supportP F S inp N).inf.places[j]) :=
    Risch.GC.K.placeCheck_of (S := S) (C := inp.C.atInf) (B := powBK inp.C.atInf.n) (π := (supportP F S inp N).inf.π)
      (w := (supportP F S inp N).inf.places[j]) ((Risch.GC.K.checkFibre_spec hsF.fibInf).1 _ hwmem)
  have hover' := (overPlσP_inf_iff_P (algebraMap ℚ Ck) inp.C hCs hsq w β).1 hover
  obtain ⟨θ, hθ, -, hβθ⟩ := (overPlσP_iff_root (algebraMap ℚ Ck) inp.C.atInf hsmI (powBK inp.C.atInf.n)
    (mcPowP inp.C.atInf) hsF.inf (supportP F S inp N).inf.π _ pc w.1 hpl 0 β).1 hover'
  refine ⟨θ, hθ, ?_⟩
  rw [hres, resPolyInfP, eval_modByMonic_root _ _ (Risch.GC.K.monic_of_lc pc.μlc) θ hθ, eval_rhoList, ← hβθ]

end Risch.AlgC.M4.P8

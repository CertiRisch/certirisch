import Risch.AlgC.M4.P6.OrdCompP

/-!
# ADR 0062 P6-S5 (assembly): the rows' necessity

`solvable_of_linEqP` (the plane `solvable_of_linEqK3`): if `N·D̄` is principal on `C̄`, then `ordRedP`'s rows at
`N` have a nonzero kernel vector.

1. `b = b′·q̄/q′` (`exists_b_of_linEqP`) has `ord(b) = ord(q̄) + N·D̄` everywhere.
2. At infinity this is `≥ −dq + N·min m_∞ ≥ −M`, so `deg bₖ + k ≤ M` (`weight_le_of_ordInf`): `b` lies on the
   unknowns.
3. At the reduced witness points (`lift_witP`, `lift_wit_infP`) its order is the rows' condition, so the rows hold
   over `𝓀[𝕂]` (`rowsPlace_of_ord`, `rowsInf_of_ord`; `μ̄` separable by `musepP`/`musepInfP`).
4. A nonzero solution over `𝓀[𝕂]` gives one over `ZMod p` (milestone 1's descent).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP oEv bVec bVecL vOf denExp ceilPos)
open Risch.AlgC.M3 (PtK3 ordInfDatum)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgC2 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

lemma toNat_le_of_ofENat {z : ℤ} {o : ℕ∞} (h : ofENat o = ((z : ℤ) : WithTop ℤ)) : ((z.toNat : ℕ) : ℕ∞) ≤ o := by
  induction o using ENat.recTopCoe with
  | top => exact le_top
  | coe o =>
    have : ((o : ℤ) : WithTop ℤ) = (z : WithTop ℤ) := h
    have hz : (o : ℤ) = z := WithTop.coe_inj.1 this
    rw [← hz, Int.toNat_natCast]

include hR in
/-- **A root of `μ̄` lifts to a point over the place.** -/
theorem lift_witP (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (h : RedHypP R σ₀ C s) (k : Fin s.fins.length)
    (j : Fin (s.fins[(k : ℕ)]).places.length) (t : 𝓀[𝕂])
    (ht : oEv t (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ)) = 0) :
    ∃ (v : HeightOneSpectrum (OC C)) (ξ η : 𝕂), PlaceIs C ((s.fins[(k : ℕ)]).places.get j) v.asIdeal ∧
      OverPlσP (embσ σ₀) C (.inl v) (.inl (ξ, η)) ∧
      Risch.JacK.rd ξ = oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).α))
        (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ))) ∧
      Risch.JacK.rd η = oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R (lget ((s.fins[(k : ℕ)]).places.get j).ys 0)))
        (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ))) := by
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  set w := (s.fins[(k : ℕ)]).places.get j
  have hwm : w ∈ (s.fins[(k : ℕ)]).places := List.get_mem _ _
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := (s.fins[(k : ℕ)]).π) (w := w)
    ((checkFibre_spec (hsF.fibs _ hfw)).1 w hwm)
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨hμi, hαi, hyi⟩ := h.hint _ hfw w hwm
  obtain ⟨θ, hθ, hθ1, rfl⟩ := exists_root_liftσ R hR w.μ hμm hμi t (by rw [← oEv_oRedPK R hR _ hμi]; exact ht)
  obtain ⟨v, hv⟩ := exists_place_listedK C _ _ hsF.fin _ (hsF.fibs _ hfw)
    (pi_monic_irrK C hn s hsF _ hfw).2.ne_zero j
  obtain ⟨hφ, hx, hy⟩ := oEv_rd_witnessK R hR w hμm hμi hαi hyi θ hθ hθ1
  refine ⟨v, _, _, hv, (overPlσP_iff_root (embσ σ₀) C hsm B mc hsF.fin _ w pc v hv _ _).2 ⟨θ, hθ, rfl, rfl⟩,
    hx.symm, ?_⟩
  rw [Risch.AlgC.M1.φ_modByMonic _ _ _ (oRedP_liftP_monic R hR _ hμm).1 hφ, hy]

include hR in
/-- **A root of `μ̄` at infinity lifts to a point over the place at infinity.** -/
theorem lift_wit_infP (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (h : RedHypP R σ₀ C s) (j : Fin s.inf.places.length) (t : 𝓀[𝕂])
    (ht : oEv t (oRedP R.p (liftP R (s.inf.places.get j).μ)) = 0) :
    ∃ (w : InfPlace C) (u : 𝕂), PlaceIs C.atInf (s.inf.places.get j) w.1.asIdeal ∧
      OverPlσP (embσ σ₀) C (.inr w) (.inr u) ∧
      oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R (s.inf.places.get j).α))
        (oRedP R.p (liftP R (s.inf.places.get j).μ))) = 0 ∧
      Risch.JacK.rd u = oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R (lget (s.inf.places.get j).ys 0)))
        (oRedP R.p (liftP R (s.inf.places.get j).μ))) := by
  have hn : 1 ≤ C.n := by have := hC.1; omega
  set w' := s.inf.places.get j
  have hwm : w' ∈ s.inf.places := List.get_mem _ _
  have pc := placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := w')
    ((checkFibre_spec hsF.fibInf).1 w' hwm)
  have hμm : (CPolynomial.toPoly w'.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨hμi, hαi, hyi⟩ := h.hintInf w' hwm
  obtain ⟨θ, hθ, hθ1, rfl⟩ := exists_root_liftσ R hR w'.μ hμm hμi t (by rw [← oEv_oRedPK R hR _ hμi]; exact ht)
  have hsmI := smoothProjP_atInf C hC hsq hsm
  obtain ⟨v, -, -, -, huniq, -, hπv⟩ := fibre_place Bi mci hsF.inf s.inf hsF.fibInf j
  have hv : PlaceIs C.atInf w' v.asIdeal := (huniq v).2 rfl
  have hX : CPolynomial.toPoly s.inf.π = Polynomial.X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  set wI : InfPlace C := ⟨v, by rw [← hX]; exact hπv⟩
  have hP := (overPlσP_iff_root (embσ σ₀) C.atInf hsmI Bi mci hsF.inf _ w' pc v hv _ _).2 ⟨θ, hθ, rfl, rfl⟩
  have h0 := fst_eq_zero_of_inf (embσ σ₀) C hn wI _ _ hP
  obtain ⟨hφ, hx, hy⟩ := oEv_rd_witnessK R hR w' hμm hμi hαi hyi θ hθ hθ1
  refine ⟨wI, _, hv, (overPlσP_inf_iff_P (embσ σ₀) C hC hsq wI _).2 (by rw [← h0]; exact hP),
    by rw [hx, h0, rd_zero'], ?_⟩
  rw [Risch.AlgC.M1.φ_modByMonic _ _ _ (oRedP_liftP_monic R hR _ hμm).1 hφ, hy]

include hR in
/-- The reduction of a root of `F_n(1, ·)^σ` is a root of `F̄_n(1, ·)`. -/
lemma topF_rd_root (hC : ClassPShape C) (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (u : 𝕂)
    (hu : (topF C.n (C.toPoly.map (mapRingHom (embσ σ₀)))).IsRoot u) :
    (topF C.n (redBivσ σ₀ C.toPoly)).IsRoot (Risch.JacK.rd u) := by
  set T := (topF C.n C.toPoly).map (embσ σ₀) with hTdef
  have hTm : T.Monic := (topF_monic C hC).map _
  have hTi : Risch.JacK.IntPoly T := fun k => by
    rw [hTdef, coeff_map, norm_embσ, coeff_topF_le]
    split_ifs
    · exact hF _ _
    · simp
  have hr : T.IsRoot u := by rw [hTdef, ← topF_mapP]; exact hu
  have hu1 := norm_root_le_one T hTm hTi u hr
  rw [← redP_topF, IsRoot.def, ← Risch.JacK.rd_eval hTi hu1, hr.eq_zero, rd_zero']

include hR in
/-- **The rows' necessity** (the plane `solvable_of_linEqK3`). -/
theorem solvable_of_linEqP (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true) (h : RedHypP R σ₀ C s)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ)
    (hlin : LinEqP C.n (redBivσ σ₀ C.toPoly) (N • redDivσP σ₀ C D) 0) :
    solvableNP R.p C.n (FlistP R C) (FsListP R C) (liftS R s) m N = true := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hR0 := res_zero_of_realizes R hR
  have hF := h.hF R hR C s
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨h.piInt, h.piSep, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  have hsmCp : SmoothCp (bivσ σ₀ C.toPoly) := smoothCp_of_goodRed σ₀ C hC hF h.good
  have hD' : ∀ u, D u = wdivFun C s m u := fun u => congrFun hD u
  obtain ⟨hsh, hmon, hdegF⟩ := redBivσ_facts (σ₀ := σ₀) R C hC
  obtain ⟨-, -, hl3⟩ := checkMults_spec hm
  have hq0 : qBarK R (σ₀ := σ₀) s m N ≠ 0 := (qBarK_monic R hR s 0 hsep hπm m N).ne_zero
  obtain ⟨b, hb0, hbA, hbI⟩ := exists_b_of_linEqP R hR C B mc Bi mci s hC hsm hsF m hm h D hD N hlin
  obtain ⟨M, hM⟩ : ∃ M, M = boundP C.n (liftS R s) m N := ⟨_, rfl⟩
  obtain ⟨dq, hdq⟩ : ∃ dq, dq = dqP (liftS R s) m N := ⟨_, rfl⟩
  have hqdeg : (qBarK R (σ₀ := σ₀) s m N).natDegree = dq := by
    rw [natDegree_qBarK R hR s 0 hsep hπm m N, hdq]; rfl
  have hMge : (dq : ℤ) - N * minInfP m ≤ M := by
    rw [hM, hdq, boundP]; exact (Int.self_le_toNat _).trans (by exact_mod_cast le_max_right _ _)
  have hnM : ∀ k : Fin C.n, (k : ℕ) ≤ M := fun k => by
    have := k.2; rw [hM, boundP]; exact le_trans (by omega) (le_max_left _ _)
  -- the value at a point at infinity
  have hinfv : ∀ u, (topF C.n (redBivσ σ₀ C.toPoly)).IsRoot u → ∃ i : Fin s.inf.places.length,
      ordInfDatum (infDatumP C.n (redBivσ σ₀ C.toPoly)) b u = (((-(dq : ℤ) + N * m.inf.getD i 0 : ℤ)) : WithTop ℤ) := by
    intro u hu
    obtain ⟨i, w, u', t, hv, hP, rfl, -⟩ := red_inf_pt R hR C hC hsq hsm hF B mc Bi mci s hsF h.hintInf u hu
    have hT : (Risch.JacK.redP ((topF C.n C.toPoly).map (embσ σ₀))).Separable := by
      rw [redP_topF]; exact h.topSep
    have hDv := redDivσP_at_inf R hR C B mc Bi mci s hC hsq hsm hF hsmCp hsF m hm h.piInt hT D hD i w hv u' hP
    refine ⟨i, ?_⟩
    rw [hbI _ hu, ordInf_cstK C.n _ _ hn _ hq0, hqdeg, Finsupp.smul_apply, hDv, nsmul_eq_mul, ← WithTop.coe_add]
  -- `b` lies on the unknowns
  have hw : ∀ k : Fin C.n, (b k).natDegree + k ≤ M := by
    have hnM1 : C.n ≤ M + 1 := by
      have := le_max_left (C.n - 1) ((((dqP (liftS R s) m N : ℕ) : ℤ) - N * minInfP m).toNat)
      rw [hM, boundP]; omega
    refine weight_le_of_ordInf C.n M hnM1 _ (by rw [← hdegF]; exact hmon.coeff_natDegree)
      h.topSep b (fun u hu => ?_)
    obtain ⟨i, hi⟩ := hinfv u hu
    rw [hi, WithTop.coe_le_coe]
    have hmi := minInfP_le m i (by rw [hl3]; exact i.2)
    have : (N : ℤ) * minInfP m ≤ N * m.inf.getD i 0 := mul_le_mul_of_nonneg_left hmi (by positivity)
    linarith
  set U := unkP C.n M with hU
  have hmemU : ∀ (k : Fin C.n) (l : ℕ), (b k).coeff l ≠ 0 → ((k : ℕ), l) ∈ U := fun k l hkl => by
    rw [hU, mem_unkP]
    exact ⟨k.2, le_trans (by have := le_natDegree_of_ne_zero hkl; omega) (hw k)⟩
  have hnd : U.Nodup := unkP_nodup C.n M
  set v := vOf C.n U b with hvdef
  have hbv : bVecL C.n U v = b := Risch.AlgC.M1.bVecL_vOf C.n U hnd b hmemU
  have hv0 : v ≠ 0 := Risch.AlgC.M1.vOf_ne_zero C.n U hnd b hmemU hb0
  have hUn : ∀ j : Fin U.length, (U.get j).1 < C.n := fun j => (unkP_get C.n M j).1
  have hUM : ∀ j : Fin U.length, (U.get j).1 + (U.get j).2 ≤ M := fun j => (unkP_get C.n M j).2
  have hok : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, HokP R (σ₀ := σ₀) C w := fun fw' hfw' w' hw' =>
    hokP_of R hR C s hC h fw' hfw' w' hw' (monic_of_lc (placeCheck_of (S := S) (C := C) (B := B) (π := fw'.π)
      (w := w') ((checkFibre_spec (hsF.fibs fw' hfw')).1 w' hw')).μlc)
  -- the finite rows
  have hrowsF : ∀ ρ ∈ rowsFinP R.p (FlistP R C) (liftS R s) m N U,
      ∑ j : Fin U.length, algebraMap (ZMod R.p) 𝓀[𝕂] (ρ.getD j.1 0) * v j = 0 := by
    intro ρ hρ
    simp only [rowsFinP, List.mem_flatMap, List.mem_range] at hρ
    obtain ⟨k, hk, j, hj, hρ⟩ := hρ
    have hk' : k < s.fins.length := by rwa [liftS_fins_length] at hk
    have hj' : j < (s.fins[k]).places.length := by
      rwa [List.getD_eq_getElem _ _ hk, liftS_fins_getElem, liftF_places_length] at hj
    set w := (s.fins[k]).places.get ⟨j, hj'⟩ with hwdef
    have hwm : w ∈ (s.fins[k]).places := List.get_mem _ _
    have hfw : s.fins[k] ∈ s.fins := List.getElem_mem hk'
    have hget : ((liftS R s).fins.getD k default).places.getD j default = liftW R w := by
      rw [List.getD_eq_getElem _ _ hk, liftS_fins_getElem]
      simp [liftF, hwdef, List.getElem?_eq_getElem hj']
    rw [hget] at hρ
    have pc := placeCheck_of (S := S) (C := C) (B := B) (π := (s.fins[k]).π) (w := w)
      ((checkFibre_spec (hsF.fibs _ hfw)).1 w hwm)
    have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
    obtain ⟨hμi, -, -⟩ := h.hint _ hfw w hwm
    have hsepμ : ((CPolynomial.toPoly (oRedP R.p (liftW R w).μ)).map (algebraMap (ZMod R.p) 𝓀[𝕂])).Separable := by
      rw [liftW_μ, redP_specK R hR _ hμi]; exact musepP R hR C B mc Bi mci s hC hsm hsF h _ hfw w hwm
    refine rowsPlace_of_ord (F := FlistP R C) (w := liftW R w) C.n _ U hUn v (oRedP_liftP_monic R hR _ hμm).1
      hsepμ (fun t ht => ⟨(hok _ hfw w hwm t ht).1, ?_⟩) ρ hρ
    obtain ⟨v', ξ, η, hv', hP, hx, hy⟩ := lift_witP R hR C B mc Bi mci s hC hsm hsF h ⟨k, hk'⟩ ⟨j, hj'⟩ t ht
    obtain ⟨hon, hval, hnn⟩ := qD_at_pt R hR C B mc Bi mci s hC hsm hsF m hm h D hD N ⟨k, hk'⟩ ⟨j, hj'⟩ v' hv' ξ η hP
    rw [hbv, bivLL_redListP R hR C hC.2.1 hF, liftW_α, liftW_μ, lget_liftW_ys R w 0 hR0, ← hx, ← hy]
    have := hbA _ _ hon
    rw [hval] at this
    have h1 := toNat_le_of_ofENat this
    rw [liftW_e]
    exact h1
  -- the rows at infinity
  have hrowsI : ∀ ρ ∈ rowsInfP R.p (FsListP R C) (liftS R s) m N M dq U,
      ∑ j : Fin U.length, algebraMap (ZMod R.p) 𝓀[𝕂] (ρ.getD j.1 0) * v j = 0 := by
    intro ρ hρ
    simp only [rowsInfP, List.mem_flatMap] at hρ
    obtain ⟨wm, hwm, hρ⟩ := hρ
    rw [liftS_inf_places] at hwm
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hwm
    have hi1 : i < s.inf.places.length := by simp at hi; omega
    have hi2 : i < m.inf.length := by rw [hl3]; exact hi1
    rw [← hie] at hρ
    simp only [List.getElem_zip, List.getElem_map] at hρ
    set w' := s.inf.places[i] with hw'def
    have hw'm : w' ∈ s.inf.places := List.getElem_mem hi1
    have pc := placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := w')
      ((checkFibre_spec hsF.fibInf).1 w' hw'm)
    have hμm : (CPolynomial.toPoly w'.μ).Monic := monic_of_lc pc.μlc
    obtain ⟨hμi, -, -⟩ := h.hintInf w' hw'm
    have hsepμ : ((CPolynomial.toPoly (oRedP R.p (liftW R w').μ)).map (algebraMap (ZMod R.p) 𝓀[𝕂])).Separable := by
      rw [liftW_μ, redP_specK R hR _ hμi]; exact musepInfP R hR C B mc Bi mci s hC hsq hsm hsF h w' hw'm
    have hokI := hokInfP_of R hR C s hC hsq h w' hw'm hμm
    set mi := m.inf[i] with hmi
    have hmin : minInfP m ≤ mi := by
      have := minInfP_le m i hi2; rwa [List.getD_eq_getElem _ _ hi2] at this
    have h0 : 0 ≤ (M : ℤ) - dq + N * mi := by
      have : (N : ℤ) * minInfP m ≤ N * mi := mul_le_mul_of_nonneg_left hmin (by positivity)
      linarith
    have hrows := rowsInf_of_ord (L := 𝓀[𝕂]) (liftW R w') C.n M (((M : ℤ) - dq + N * mi).toNat) (FsListP R C)
      (by rw [liftW_e]; exact hokI.1) U hUn hUM hnM v (oRedP_liftP_monic R hR _ hμm).1 hsepμ
      (redBivσ σ₀ C.toPoly) (bivLL_redListP_inf R hR C hC hsq hF) (fun t ht => by
        obtain ⟨wI, u', hv', hP, hα, hy⟩ := lift_wit_infP R hR C B mc Bi mci s hC hsq hsm hsF h ⟨i, hi1⟩ t ht
        refine ⟨hokI.2 t ht, by rw [liftW_α, liftW_μ]; exact hα, ?_⟩
        simp only [List.get_eq_getElem] at hy
        rw [hbv, lget_liftW_ys R w' 0 hR0, liftW_μ, hw'def, ← hy]
        have hT : (Risch.JacK.redP ((topF C.n C.toPoly).map (embσ σ₀))).Separable := by
          rw [redP_topF]; exact h.topSep
        have hDv := redDivσP_at_inf R hR C B mc Bi mci s hC hsq hsm hF hsmCp hsF m hm h.piInt hT D hD ⟨i, hi1⟩
          wI hv' u' hP
        have hu : (topF C.n (redBivσ σ₀ C.toPoly)).IsRoot (Risch.JacK.rd u') :=
          topF_rd_root R hR C hC hF u' hP.1
        rw [hbI _ hu, ordInf_cstK C.n _ _ hn _ hq0, hqdeg, Finsupp.smul_apply, hDv, nsmul_eq_mul,
          List.getD_eq_getElem _ _ hi2, Int.toNat_of_nonneg h0, sub_eq_add_neg,
          ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_add]
        exact le_of_eq (congrArg _ (by ring))) ρ hρ
    exact (Fintype.sum_equiv (finCongr (remapInf_length M U)).symm _ _ fun j => rfl).trans hrows
  -- down to `ZMod p`
  simp only [solvableNP, rowsAllP]
  rw [← hM, ← hdq]
  have hA := Risch.AlgC.M1.mulVec_map_eq_zero (algebraMap (ZMod R.p) 𝓀[𝕂]) _ _ _ (fun i j => rfl) v
    (fun ρ hρ => by
      rcases List.mem_append.1 hρ with h1 | h1
      · exact hrowsF ρ h1
      · exact hrowsI ρ h1)
  obtain ⟨u, hu, hAu⟩ := Risch.AlgC.M1.exists_ne_zero_of_map _ _ v hv0 hA
  exact Risch.AlgC.M1.kernel_any_of _ u hu hAu

end Risch.AlgC.M4.P6

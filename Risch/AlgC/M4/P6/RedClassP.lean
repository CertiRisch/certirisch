import Risch.AlgC.M4.P6.RedRowsP
import Risch.AlgC.M4.P6.PtPlaceP
import Risch.AlgC.M2.RB.OrdKGeoC
import Risch.AlgC.M4.P6.RedDegP

/-!
# ADR 0062 P6 (C, the assembly): the reduced points over a fibre are the witnessed ones

`red_fibre_pt`: a point `(x, y)` of `F̄ = 0` with `π̄_k(x) = 0` is the reduction of a point `(ξ, η)` over a place
listed in `π_k`'s fibre, and it is the place's reduced witness `(ᾱ(t), ȳ(t))` at a root `t` of `μ̄`. The order
search's rows are read at exactly these points.

- `x` lifts to a root `ξ` of `π^σ` (`exists_root_liftσ`), and `y` to a root `η` of `F^σ(ξ, ·)`, because the roots of
  `F̄(x, ·) = red F^σ(ξ, ·)` (`redP_fibreP`) are the reductions of its roots (`roots_redP`);
- `(ξ, η)` lies over a listed place (`exists_listed_of_ptP`), so it is `(α(θ), y₀(θ))` for a root `θ` of `μ^σ`
  (`overPlσP_iff_root`), and `t = θ̄` (`oEv_rd_witnessK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP oEv)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgCl : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

/-- The reduction of a fibre polynomial `F^σ(ξ, ·)` is `F̄(ξ̄, ·)`. -/
lemma redP_fibreP (F : K[X][X]) (hF : ∀ i j, ‖σ₀ ((F.coeff i).coeff j)‖ ≤ 1) (ξ : 𝕂) (hξ : ‖ξ‖ ≤ 1) :
    Risch.JacK.redP ((F.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ)) =
      (redBivσ σ₀ F).map (evalRingHom (Risch.JacK.rd ξ)) := by
  ext i
  rw [Risch.JacK.coeff_redP, coeff_map, coeff_map, coeff_map, coe_mapRingHom, coe_evalRingHom, coe_evalRingHom,
    eval_map]
  have hq : Risch.JacK.IntPoly ((F.coeff i).map (embσ σ₀)) := fun j => by
    rw [coeff_map, norm_embσ]; exact hF i j
  have hc : (redBivσ σ₀ F).coeff i = Risch.JacK.redP ((F.coeff i).map (embσ σ₀)) := by
    ext j; rw [coeff_coeff_redBivσ, Risch.JacK.coeff_redP, coeff_map]
  rw [hc, ← Risch.JacK.rd_eval hq hξ, eval_map]

include hR in
/-- **A reduced point over a fibre is a reduced witnessed point.** -/
theorem red_fibre_pt (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 1 ≤ C.n)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : SuppFacts S C B mc Bi mci s) (hint : HintK R s) (hπi : ∀ fw ∈ s.fins, polyIntK R fw.π = true)
    (k : Fin s.fins.length) (x y : 𝓀[𝕂])
    (hx : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0)
    (hy : evalAt (redBivσ σ₀ C.toPoly) x y = 0) :
    ∃ (j : Fin (s.fins[(k : ℕ)]).places.length) (v : HeightOneSpectrum (OC C)) (ξ η : 𝕂) (t : 𝓀[𝕂]),
      PlaceIs C ((s.fins[(k : ℕ)]).places.get j) v.asIdeal ∧ OverPlσP (embσ σ₀) C (.inl v) (.inl (ξ, η)) ∧
      Risch.JacK.rd ξ = x ∧ Risch.JacK.rd η = y ∧
      oEv t (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ)) = 0 ∧
      oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).α))
        (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ))) = x ∧
      oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R (lget ((s.fins[(k : ℕ)]).places.get j).ys 0)))
        (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ))) = y := by
  classical
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨hπm, hπirr⟩ := pi_monic_irrK C hn s hsF _ hfw
  obtain ⟨ξ, hξ, hξ1, rfl⟩ := exists_root_liftσ R hR _ hπm (hπi _ hfw) x hx
  set H := (C.toPoly.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ) with hHdef
  have hHm : H.Monic := ((Risch.GC.K.toPoly_monic C).map _).map _
  have hHi : Risch.JacK.IntPoly H := intPoly_fibreP R C.toPoly hF ξ hξ1
  have hHr : ∀ z ∈ H.roots, ‖z‖ ≤ 1 := fun z hz => norm_root_le_one H hHm hHi z (isRoot_of_mem_roots hz)
  have hred0 : Risch.JacK.redP H ≠ 0 := by
    rw [Risch.AlgC.M1.redP_prod H hHm hHi hHr]
    exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
  have hyr : y ∈ (Risch.JacK.redP H).roots := by
    rw [mem_roots hred0, IsRoot.def, hHdef, redP_fibreP R C.toPoly hF ξ hξ1]; exact hy
  rw [Risch.AlgC.M1.roots_redP H hHm hHi hHr] at hyr
  obtain ⟨η, hη, rfl⟩ := Multiset.mem_map.1 hyr
  have h0 : evalAt (C.toPoly.map (mapRingHom (embσ σ₀))) ξ η = 0 := (mem_roots hHm.ne_zero).1 hη
  obtain ⟨j, v, hv, hP⟩ := exists_listed_of_ptP C (embσ σ₀) hsm B mc hsF.fin _ (hsF.fibs _ hfw) hπirr ξ η h0 hξ
  set w := (s.fins[(k : ℕ)]).places.get j
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := (s.fins[(k : ℕ)]).π) (w := w)
    ((checkFibre_spec (hsF.fibs _ hfw)).1 w (List.get_mem _ _))
  obtain ⟨hμi, hαi, hyi⟩ := hint _ hfw w (List.get_mem _ _)
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨θ, hθ, hξθ, hηθ⟩ := (overPlσP_iff_root (embσ σ₀) C hsm B mc hsF.fin _ w pc v hv ξ η).1 hP
  have hθ1 := norm_le_one_of_rootσ R hR w.μ hμm hμi θ hθ
  obtain ⟨hφ, hx', hy'⟩ := oEv_rd_witnessK R hR w hμm hμi hαi hyi θ hθ hθ1
  refine ⟨j, v, ξ, η, Risch.JacK.rd θ, hv, hP, rfl, rfl, hφ, by rw [hx', ← hξθ], ?_⟩
  rw [Risch.AlgC.M1.φ_modByMonic _ _ _ (oRedP_liftP_monic R hR _ hμm).1 hφ, hy', ← hηθ]

/-- The reduction of `F_n(1, ·)^σ` is `F̄_n(1, ·)`. -/
lemma redP_topF (n : ℕ) (F : K[X][X]) :
    Risch.JacK.redP ((topF n F).map (embσ σ₀)) = topF n (redBivσ σ₀ F) := by
  ext k
  rw [Risch.JacK.coeff_redP, coeff_map, coeff_topF_le, coeff_topF_le]
  split_ifs
  · rw [coeff_coeff_redBivσ]
  · rw [map_zero, rd_zero']

include hR in
/-- **A reduced point at infinity is a reduced witnessed point** (the witness on `C.atInf`, at `t = 0`). -/
theorem red_inf_pt (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : SuppFacts S C B mc Bi mci s)
    (hintI : ∀ w ∈ s.inf.places, polyIntK R w.μ = true ∧ polyIntK R w.α = true ∧ polyIntK R (lget w.ys 0) = true)
    (u : 𝓀[𝕂]) (hu : (topF C.n (redBivσ σ₀ C.toPoly)).IsRoot u) :
    ∃ (j : Fin s.inf.places.length) (w : InfPlace C) (u' : 𝕂) (t : 𝓀[𝕂]),
      PlaceIs C.atInf (s.inf.places.get j) w.1.asIdeal ∧ OverPlσP (embσ σ₀) C (.inr w) (.inr u') ∧
      Risch.JacK.rd u' = u ∧
      oEv t (oRedP R.p (liftP R (s.inf.places.get j).μ)) = 0 ∧
      oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R (s.inf.places.get j).α))
        (oRedP R.p (liftP R (s.inf.places.get j).μ))) = 0 ∧
      oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R (lget (s.inf.places.get j).ys 0)))
        (oRedP R.p (liftP R (s.inf.places.get j).μ))) = u := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  set T := (topF C.n C.toPoly).map (embσ σ₀) with hTdef
  have hTm : T.Monic := (topF_monic C hC).map _
  have hTi : Risch.JacK.IntPoly T := fun k => by
    rw [hTdef, coeff_map, norm_embσ, coeff_topF_le]
    split_ifs
    · exact hF _ _
    · simp
  have hTr : ∀ z ∈ T.roots, ‖z‖ ≤ 1 := fun z hz => norm_root_le_one T hTm hTi z (isRoot_of_mem_roots hz)
  have hred0 : Risch.JacK.redP T ≠ 0 := by
    rw [Risch.AlgC.M1.redP_prod T hTm hTi hTr]
    exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
  have hur : u ∈ (Risch.JacK.redP T).roots := by
    rw [mem_roots hred0, hTdef, redP_topF R C.n C.toPoly]; exact hu
  rw [Risch.AlgC.M1.roots_redP T hTm hTi hTr] at hur
  obtain ⟨u', hu', rfl⟩ := Multiset.mem_map.1 hur
  have hE := infExp_eq_one C hC hsq
  have h0 : evalAt (C.atInf.toPoly.map (mapRingHom (embσ σ₀))) 0 u' = 0 := by
    rw [atInf_toPoly C hC hE, Fst_map, evalAt_Fst_zero, topF_mapP]
    exact (mem_roots hTm.ne_zero).1 hu'
  have hX : CPolynomial.toPoly s.inf.π = Polynomial.X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  have hsmI := smoothProjP_atInf C hC hsq hsm
  obtain ⟨j, v', hv', hP'⟩ := exists_listed_of_ptP C.atInf (embσ σ₀) hsmI Bi mci hsF.inf s.inf hsF.fibInf
    (by rw [hX]; exact irreducible_X) 0 u' h0 (by rw [hX, eval₂_X])
  have hXmem : algebraMap K[X] (OC C.atInf) Polynomial.X ∈ v'.asIdeal := by
    obtain ⟨v0, -, -, -, huniq, -, hπv⟩ := fibre_place Bi mci hsF.inf s.inf hsF.fibInf j
    rw [(huniq v').1 hv', ← hX]; exact hπv
  set w : InfPlace C := ⟨v', hXmem⟩
  have hPw : OverPlσP (embσ σ₀) C (.inr w) (.inr u') := (overPlσP_inf_iff_P (embσ σ₀) C hC hsq w u').2 hP'
  set w' := s.inf.places.get j
  have pc := placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := w')
    ((checkFibre_spec hsF.fibInf).1 w' (List.get_mem _ _))
  obtain ⟨hμi, hαi, hyi⟩ := hintI w' (List.get_mem _ _)
  have hμm : (CPolynomial.toPoly w'.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨θ, hθ, hξθ, hηθ⟩ := (overPlσP_iff_root (embσ σ₀) C.atInf hsmI Bi mci hsF.inf _ w' pc v' hv' 0 u').1 hP'
  have hθ1 := norm_le_one_of_rootσ R hR w'.μ hμm hμi θ hθ
  obtain ⟨hφ, hx', hy'⟩ := oEv_rd_witnessK R hR w' hμm hμi hαi hyi θ hθ hθ1
  refine ⟨j, w, u', Risch.JacK.rd θ, hv', hPw, rfl, hφ, by rw [hx', ← hξθ, rd_zero'], ?_⟩
  rw [Risch.AlgC.M1.φ_modByMonic _ _ _ (oRedP_liftP_monic R hR _ hμm).1 hφ, hy', ← hηθ]

end Risch.AlgC.M4.P6

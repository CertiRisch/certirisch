import Risch.AlgC.M4.P6.RedClassP
import Risch.AlgC.M4.P6.OrdRowsConv
import Risch.AlgC.M2.RB.OrdKFib
import Risch.AlgC.M3.OrdSound3

/-!
# ADR 0062 P6-S4 (assembly): the rows give the order bound at every point of `C̄`

The plane `hge_fib3`/`hge_off3`/`hge_inf3`. With `b̄ = Σ bₖ yᵏ` read off a kernel vector of `ordRedP`'s rows and
`q̄ = qBarK` (milestone 2's denominator, which reads only the support), at every point `P̄` of `C̄`:
`ord_{P̄}(q̄) + N·D̄(P̄) ≤ ord_{P̄}(b̄)`.

The reduction hypotheses are raw here (packaged for sign-off at P6-S4/S5): at each witnessed finite point, `PtOK`
and the multiplicity condition `mult_{ȳ(t)} F̄(ᾱ(t), ·) ≤ e_w` (`hok`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP oEv bVec denExp ceilPos)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgSd : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The run's `F̄` as a coefficient list. -/
noncomputable abbrev FlistP : List (PF R.p) := redListP R.p (C.low.map fun q => oRedP R.p (liftP R q))

/-- The point and multiplicity conditions at the roots of a witness's `μ̄` (raw form of P6-S4/S5's hypotheses). -/
def HokP (w : PlaceWK K W) : Prop :=
  ∀ t : 𝓀[𝕂], oEv t (oRedP R.p (liftP R w.μ)) = 0 →
    PtOK (L := 𝓀[𝕂]) (FlistP R C) (liftW R w) t ∧
    ((redBivσ σ₀ C.toPoly).map (evalRingHom
        (oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R w.α)) (oRedP R.p (liftP R w.μ)))))).rootMultiplicity
      (oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R (lget w.ys 0))) (oRedP R.p (liftP R w.μ)))) ≤ w.e

variable (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
/-- The `𝕂`-level multiplicity condition of `redDivσP_at_fin`, from the reduced one. -/
lemma hmultK_of (hn : 1 ≤ C.n)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsF : SuppFacts S C B mc Bi mci s) (hint : HintK R s)
    (hok : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, HokP R (σ₀ := σ₀) C w) :
    ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ∀ v : HeightOneSpectrum (OC C), PlaceIs C w v.asIdeal →
      ∀ ξ η : 𝕂, OverPlσP (embσ σ₀) C (.inl v) (.inl (ξ, η)) →
        (Risch.JacK.redP ((C.toPoly.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ))).rootMultiplicity
          (Risch.JacK.rd η) ≤ w.e := by
  intro fw hfw w hw v hv ξ η hP
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := fw.π) (w := w)
    ((checkFibre_spec (hsF.fibs fw hfw)).1 w hw)
  obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w hw
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨θ, hθ, hξθ, hηθ⟩ := (overPlσP_iff_root (embσ σ₀) C hsm B mc hsF.fin _ w pc v hv ξ η).1 hP
  have hθ1 := norm_le_one_of_rootσ R hR w.μ hμm hμi θ hθ
  obtain ⟨hφ, hx', hy'⟩ := oEv_rd_witnessK R hR w hμm hμi hαi hyi θ hθ hθ1
  have hξ1 : ‖ξ‖ ≤ 1 := by rw [hξθ]; exact norm_eval₂_le_oneσ R hR w.α hαi θ hθ1
  have h := (hok fw hfw w hw (Risch.JacK.rd θ) hφ).2
  rw [hx', Risch.AlgC.M1.φ_modByMonic _ _ _ (oRedP_liftP_monic R hR _ hμm).1 hφ, hy', ← hξθ, ← hηθ] at h
  rwa [redP_fibreP R C.toPoly hF ξ hξ1]

/-- Reduction does not lower multiplicities: `mult_η G ≤ mult_{η̄} Ḡ`. -/
lemma mult_le_red (G : 𝕂[X]) (hG : G.Monic) (hGi : Risch.JacK.IntPoly G) (η : 𝕂) :
    G.rootMultiplicity η ≤ (Risch.JacK.redP G).rootMultiplicity (Risch.JacK.rd η) := by
  classical
  have hr : ∀ ξ ∈ G.roots, ‖ξ‖ ≤ 1 := fun ξ hξ => norm_root_le_one G hG hGi ξ (isRoot_of_mem_roots hξ)
  rw [← count_roots, ← count_roots, Risch.AlgC.M1.roots_redP G hG hGi hr, Multiset.count_map,
    Multiset.count_eq_card_filter_eq]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun a h => by rw [h])

/-- `0 ≤ e·a + N·m` for a place's denominator exponent. -/
lemma cond_nonneg (m : Mults) (N : ℕ) (k : Fin s.fins.length) (j : Fin (s.fins[(k : ℕ)]).places.length)
    (he : 1 ≤ ((s.fins[(k : ℕ)]).places.get j).e) :
    0 ≤ (((s.fins[(k : ℕ)]).places.get j).e : ℤ) * (denExp (liftS R s) m N).getD k 0 +
      N * (m.fin.getD k []).getD j 0 := by
  have hdom := denExp_geK R s m N k j
  have := (Risch.AlgC.M1.ceilPos_mul_ge (-(N : ℤ) * ((m.fin.getD k []).getD j 0))
    ((s.fins[(k : ℕ)]).places.get j).e (by omega)).1
  have h3 : ((ceilPos (-(N : ℤ) * ((m.fin.getD k []).getD j 0)) ((s.fins[(k : ℕ)]).places.get j).e : ℕ) : ℤ) ≤
      (denExp (liftS R s) m N).getD k 0 := by exact_mod_cast hdom
  nlinarith

/-- `ofENat` of a natural number. -/
lemma ofENat_natCast (k : ℕ) : ofENat (k : ℕ∞) = ((k : ℤ) : WithTop ℤ) := rfl

omit [DecidableEq K] [CharZero K] in
/-- The arithmetic of `hge_fibP`: `a·e + N·m ≤ o` from the rows' `(e·a + N·m)⁺ ≤ o`. -/
lemma arith_fibP (a e N : ℕ) (mw : ℤ) (o : ℕ∞) (hc0 : 0 ≤ (e : ℤ) * a + N * mw)
    (hb : ((((e : ℤ) * a + N * mw).toNat : ℕ) : ℕ∞) ≤ o) :
    ofENat ((a : ℕ∞) * (e : ℕ∞)) + (((N : ℤ) * mw : ℤ) : WithTop ℤ) ≤ ofENat o := by
  refine le_trans (le_of_eq ?_) (ofENat_mono_nat _ _ hb)
  rw [Int.toNat_of_nonneg hc0, show ((a : ℕ∞) * (e : ℕ∞)) = ((a * e : ℕ) : ℕ∞) by push_cast; rfl,
    ofENat_natCast, ← WithTop.coe_add]
  congr 1
  push_cast
  ring

include hR in
/-- **Over a fibre** (the plane `hge_fib3`). -/
theorem hge_fibP (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hgood : SmoothProjP C.n (redBivσ σ₀ C.toPoly))
    (hsmCp : SmoothCp (bivσ σ₀ C.toPoly))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true) (hint : HintK R s)
    (hπi : ∀ fw ∈ s.fins, polyIntK R fw.π = true)
    (hPi : (redPolyσ σ₀ (CPolynomial.toPoly (piProdK s))).Separable)
    (hok : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, HokP R (σ₀ := σ₀) C w)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (U : List (ℕ × ℕ))
    (hU : ∀ j : Fin U.length, (U.get j).1 < C.n) (v : Fin U.length → ZMod R.p)
    (hrows : ∀ ρ ∈ rowsFinP R.p (FlistP R C) (liftS R s) m N U, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0)
    (x y : 𝓀[𝕂]) (hon : evalAt (redBivσ σ₀ C.toPoly) x y = 0) (k : Fin s.fins.length)
    (hk : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0) :
    ordP C.n (redBivσ σ₀ C.toPoly) (cstK C.n (qBarK R (σ₀ := σ₀) s m N)) (.inl (x, y)) +
        (((N • redDivσP σ₀ C D) (.inl (x, y)) : ℤ) : WithTop ℤ) ≤
      ordP C.n (redBivσ σ₀ C.toPoly) (fun i => (bVec C.n U v i).map (algebraMap (ZMod R.p) 𝓀[𝕂])) (.inl (x, y)) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hR0 := res_zero_of_realizes R hR
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨hπi, hPi, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨j, v', ξ, η, t, hv', hP, rfl, rfl, hφ, hx, hy⟩ :=
    red_fibre_pt R hR C hn hsm hF B mc Bi mci s hsF hint hπi k x y hk hon
  set w := (s.fins[(k : ℕ)]).places.get j with hwdef
  have hwm : w ∈ (s.fins[(k : ℕ)]).places := List.get_mem _ _
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := (s.fins[(k : ℕ)]).π) (w := w)
    ((checkFibre_spec (hsF.fibs _ hfw)).1 w hwm)
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨-, hξ1, -, hmK⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp _ hfw (hπi _ hfw) w hwm v' hv' ξ η hP
  have hDv := redDivσP_at_fin R hR C B mc Bi mci s hn hsm hF hsmCp hsF m hm hπi hPi
    (hmultK_of R hR C B mc Bi mci s hn hsm hF hsF hint hok) D hD k j v' hv' ξ η hP
  obtain ⟨hokt, hmt⟩ := hok _ hfw w hwm t hφ
  rw [hx, hy] at hmt
  -- the multiplicity at the reduced point is `e_w`
  have hHm : ((C.toPoly.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ)).Monic :=
    ((Risch.GC.K.toPoly_monic C).map _).map _
  have hmult : ((redBivσ σ₀ C.toPoly).map (evalRingHom (Risch.JacK.rd ξ))).rootMultiplicity
      (Risch.JacK.rd η) = w.e := by
    refine le_antisymm hmt ?_
    rw [← redP_fibreP R C.toPoly hF ξ hξ1, ← hmK]
    exact mult_le_red R _ hHm (intPoly_fibreP R C.toPoly hF ξ hξ1) η
  -- the rows at the place
  set a := (denExp (liftS R s) m N).getD k 0 with ha
  set mw := (m.fin.getD k []).getD j 0 with hmw
  have hlk : (k : ℕ) < (liftS R s).fins.length := by rw [liftS_fins_length]; exact k.2
  have hget : ((liftS R s).fins.getD k default).places.getD j default = liftW R w := by
    rw [List.getD_eq_getElem _ _ hlk, liftS_fins_getElem]
    simp [liftF, hwdef]
  have hrow : ∀ ρ ∈ rowsPlaceP R.p (FlistP R C) (liftW R w) (condP w.e a N mw) U,
      ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0 := fun ρ hρ => by
    apply hrows
    refine rowsPlace_sub_fin R.p _ _ m N U k j hlk (by
      rw [List.getD_eq_getElem _ _ hlk, liftS_fins_getElem, liftF_places_length]; exact j.2) ρ ?_
    rw [hget]; exact hρ
  have hμbar : (CPolynomial.toPoly (oRedP R.p (liftW R w).μ)).Monic := (oRedP_liftP_monic R hR _ hμm).1
  have hb := rowsPlace_ge (L := 𝓀[𝕂]) C.n (condP w.e a N mw) U hU v hrow hμbar hφ hokt
  rw [bivLL_redListP R hR C hC.2.1 hF, liftW_α, liftW_μ, lget_liftW_ys R w 0 hR0, hx, hy] at hb
  -- the denominator's order
  have hq0 : qBarK R (σ₀ := σ₀) s m N ≠ 0 := (qBarK_monic R hR s 0 hsep hπm m N).ne_zero
  have hFm : ((redBivσ σ₀ C.toPoly).map (evalRingHom (Risch.JacK.rd ξ))) ≠ 0 := by
    intro h0; rw [h0, rootMultiplicity_zero] at hmult; have := pc.e_pos; omega
  have hq := ordAff_C (redBivσ σ₀ C.toPoly) (qBarK R (σ₀ := σ₀) s m N) (Risch.JacK.rd ξ) (Risch.JacK.rd η) hon
    (hgood.1 _ _ hon) hFm hq0
  rw [rootMult_qBarK R hR s 0 hsep hπm m N k _ hk, hmult] at hq
  have hc0 := cond_nonneg R s m N k j pc.e_pos
  show ofENat (ordAff _ (bivOfVec (cstK C.n _)) _ _) + _ ≤ ofENat (ordAff _ _ _ _)
  rw [bivOfVec_cstK C.n hn, hq, Finsupp.smul_apply, hDv, nsmul_eq_mul]
  exact arith_fibP a w.e N mw _ hc0 hb

end Risch.AlgC.M4.P6

import Risch.AlgC.M4.P6.OrdSoundP

/-!
# ADR 0062 P6-S4 (assembly): the order bound off the fibres and at infinity

- `hge_offP` (the plane `hge_off3`): where no `π̄_k` vanishes, `D̄ = 0` (`D̄`'s support is the reductions of the
  listed points, whose `x` are roots of the `π̄_k`) and `q̄` is a unit, so the bound is `0 ≤ ord(b̄)`.
- `hge_infP` (the plane `hge_inf3`): at a root `u` of `F̄_n(1, ·)`, the reduced witness at infinity
  (`red_inf_pt`), `D̄ = m_w` there (`redDivσP_at_inf`), `ord_∞(q̄) = −dq` (`ordInf_cstK`), and the rows at infinity
  give `ord_∞(b̄) ≥ −dq + N·m_w` (`rowsInf_ge`, with `M ≥ dq − N·m_w` by `boundP`).
- `redBivσ_facts`: `F̄` keeps `F`'s shape, is monic in `y` of degree `n`.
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

noncomputable local instance zmodAlgSd2 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **`F̄` keeps `F`'s shape, and is monic of degree `n` in `y`.** -/
lemma redBivσ_facts (hC : ClassPShape C) :
    (∀ i j, ((redBivσ σ₀ C.toPoly).coeff i).coeff j ≠ 0 → i + j ≤ C.n) ∧
      (redBivσ σ₀ C.toPoly).Monic ∧ (redBivσ σ₀ C.toPoly).natDegree = C.n := by
  have hsh : ∀ i j, ((redBivσ σ₀ C.toPoly).coeff i).coeff j ≠ 0 → i + j ≤ C.n := fun i j h => by
    refine hC.2.2 i j fun h0 => h ?_
    rw [coeff_coeff_redBivσ, h0, map_zero, rd_zero']
  have hcn : (redBivσ σ₀ C.toPoly).coeff C.n = 1 := by
    ext j
    rw [coeff_coeff_redBivσ, coeff_toPoly_curve C hC.2.1, if_pos rfl, coeff_one, coeff_one]
    split_ifs
    · rw [map_one]; exact Risch.JacK.rd_one
    · rw [map_zero, rd_zero']
  have hle : (redBivσ σ₀ C.toPoly).natDegree ≤ C.n := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    ext j
    rw [coeff_zero]
    by_contra h
    have := hsh i j h
    omega
  have hmon : (redBivσ σ₀ C.toPoly).Monic := monic_of_natDegree_le_of_coeff_eq_one C.n hle hcn
  exact ⟨hsh, hmon, natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcn]; exact one_ne_zero)⟩

/-- A fibre of a polynomial monic in `y`, with `1` as its top coefficient, is monic. -/
lemma fibre_monic {L : Type} [Field L] (G : L[X][X]) (hG : G.Monic) (x : L) :
    (G.map (evalRingHom x)).Monic := by
  have h1 : G.leadingCoeff = 1 := hG
  have : (G.map (evalRingHom x)).leadingCoeff = 1 := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [h1]; simp), h1, map_one]
  exact this

lemma foldl_min_le (l : List ℤ) : ∀ (a : ℤ), l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (min a b)
    refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx

lemma minInfP_le (m : Mults) (j : ℕ) (hj : j < m.inf.length) : minInfP m ≤ m.inf.getD j 0 := by
  rw [List.getD_eq_getElem _ _ hj]
  exact (foldl_min_le m.inf 0).2 _ (List.getElem_mem hj)

lemma minInfP_nonpos (m : Mults) : minInfP m ≤ 0 := (foldl_min_le m.inf 0).1

/-- The run's `F̄*` as a coefficient list. -/
noncomputable abbrev FsListP : List (PF R.p) := redListP R.p (C.atInf.low.map fun q => oRedP R.p (liftP R q))

variable (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
/-- **Off the fibres** (the plane `hge_off3`). -/
theorem hge_offP (hC : ClassPShape C) (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hgood : SmoothProjP C.n (redBivσ σ₀ C.toPoly)) (hsmCp : SmoothCp (bivσ σ₀ C.toPoly))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hπi : ∀ fw ∈ s.fins, polyIntK R fw.π = true)
    (hPi : (redPolyσ σ₀ (CPolynomial.toPoly (piProdK s))).Separable)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (N : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod R.p)
    (x y : 𝓀[𝕂]) (hon : evalAt (redBivσ σ₀ C.toPoly) x y = 0)
    (hk : ∀ k : Fin s.fins.length, (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    ordP C.n (redBivσ σ₀ C.toPoly) (cstK C.n (qBarK R (σ₀ := σ₀) s m N)) (.inl (x, y)) +
        (((N • redDivσP σ₀ C D) (.inl (x, y)) : ℤ) : WithTop ℤ) ≤
      ordP C.n (redBivσ σ₀ C.toPoly) (fun i => (bVec C.n U v i).map (algebraMap (ZMod R.p) 𝓀[𝕂])) (.inl (x, y)) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨hπi, hPi, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  have hD0 : redDivσP σ₀ C D (.inl (x, y)) = 0 := by
    by_contra hne
    obtain ⟨u, hu, hpts⟩ := exists_ptsRedσP_ne R C D _ hne
    obtain ⟨P, hP, hPQ⟩ : ∃ P, OverPlσP (embσ σ₀) C u P ∧ redPtP P = .inl (x, y) := by
      by_contra hno
      push Not at hno
      exact hpts (ptsRedσP_eq_zero R C u _ hno)
    rcases u with u | w
    · obtain ⟨fw, hfw, w, hw, hPl⟩ := listed_of_ne C s m D hD u hu
      rcases P with ⟨ξ, η⟩ | u'
      · obtain ⟨hπ, hξ1, -, -⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp fw hfw (hπi _ hfw) w hw u hPl ξ η hP
        rw [redPtP_int ξ η hξ1] at hPQ
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hfw
        apply hk ⟨k, hk'⟩
        rw [← hPQ.1, ← rd_aevalσ R hR _ (hπi _ hfw) ξ hξ1, hπ, rd_zero']
      · exact (show False from hP).elim
    · rcases P with ⟨ξ, η⟩ | u'
      · exact (show False from hP).elim
      · rw [redPtP_inr] at hPQ; exact Sum.inr_ne_inl hPQ
  obtain ⟨-, hFm, -⟩ := redBivσ_facts (σ₀ := σ₀) R C hC
  have hq0 : qBarK R (σ₀ := σ₀) s m N ≠ 0 := (qBarK_monic R hR s 0 hsep hπm m N).ne_zero
  have hq := ordAff_C (redBivσ σ₀ C.toPoly) (qBarK R (σ₀ := σ₀) s m N) x y hon (hgood.1 _ _ hon)
    (fibre_monic _ hFm x).ne_zero hq0
  rw [rootMult_qBarK_off R s m N x hk, Nat.cast_zero, zero_mul] at hq
  show ofENat (ordAff _ (bivOfVec (cstK C.n _)) _ _) + _ ≤ ofENat (ordAff _ _ _ _)
  rw [bivOfVec_cstK C.n hn, hq, Finsupp.smul_apply, hD0, smul_zero]
  exact le_trans (le_of_eq (by rfl)) (ofENat_mono_nat 0 _ bot_le)

/-- The arithmetic of `hge_infP`. -/
lemma arith_infP (M dq N : ℕ) (mj : ℤ) (o : WithTop ℤ) (h0 : 0 ≤ (M : ℤ) - dq + N * mj)
    (hb : ((((M : ℤ) - dq + N * mj).toNat : ℤ) : WithTop ℤ) - ((M : ℤ) : WithTop ℤ) ≤ o) :
    (((-(dq : ℤ) : ℤ)) : WithTop ℤ) + (((N : ℤ) * mj : ℤ) : WithTop ℤ) ≤ o := by
  refine le_trans (le_of_eq ?_) hb
  rw [Int.toNat_of_nonneg h0, sub_eq_add_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
    ← WithTop.coe_add]
  congr 1
  ring

/-- The witnesses at infinity: `e = 1` and the point conditions at the roots of `μ̄` (raw form). -/
def HokInfP (w : PlaceWK K W) : Prop :=
  w.e = 1 ∧ ∀ t : 𝓀[𝕂], oEv t (oRedP R.p (liftP R w.μ)) = 0 → PtOK (L := 𝓀[𝕂]) (FsListP R C) (liftW R w) t

lemma liftS_inf_places (s : WSuppK K W) : (liftS R s).inf.places = s.inf.places.map (liftW R) := by
  simp [liftS, liftF]

include hR in
/-- **At infinity** (the plane `hge_inf3`). -/
theorem hge_infP (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ₀ C.toPoly))
    (hTsep : (topF C.n (redBivσ σ₀ C.toPoly)).Separable)
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hπi : ∀ fw ∈ s.fins, polyIntK R fw.π = true)
    (hPi : (redPolyσ σ₀ (CPolynomial.toPoly (piProdK s))).Separable)
    (hintI : ∀ w ∈ s.inf.places, polyIntK R w.μ = true ∧ polyIntK R w.α = true ∧ polyIntK R (lget w.ys 0) = true)
    (hokI : ∀ w ∈ s.inf.places, HokInfP R C w)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N M dq : ℕ) (hM : M = boundP C.n (liftS R s) m N)
    (hdq : dq = dqP (liftS R s) m N) (v : Fin (unkP C.n M).length → ZMod R.p)
    (hrows : ∀ ρ ∈ rowsInfP R.p (FsListP R C) (liftS R s) m N M dq (unkP C.n M),
      ∑ j : Fin (unkP C.n M).length, ρ.getD j.1 0 * v j = 0)
    (u : 𝓀[𝕂]) (hu : (topF C.n (redBivσ σ₀ C.toPoly)).IsRoot u) :
    ordP C.n (redBivσ σ₀ C.toPoly) (cstK C.n (qBarK R (σ₀ := σ₀) s m N)) (.inr u) +
        (((N • redDivσP σ₀ C D) (.inr u) : ℤ) : WithTop ℤ) ≤
      ordP C.n (redBivσ σ₀ C.toPoly)
        (fun i => (bVec C.n (unkP C.n M) v i).map (algebraMap (ZMod R.p) 𝓀[𝕂])) (.inr u) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hR0 := res_zero_of_realizes R hR
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨hπi, hPi, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  obtain ⟨-, -, hl3⟩ := checkMults_spec hm
  obtain ⟨j, w, u', t, hv', hP, rfl, hφ, hα, hy⟩ :=
    red_inf_pt R hR C hC hsq hsm hF B mc Bi mci s hsF hintI u hu
  have hT : (Risch.JacK.redP ((topF C.n C.toPoly).map (embσ σ₀))).Separable := by
    rw [redP_topF]; exact hTsep
  have hDv := redDivσP_at_inf R hR C B mc Bi mci s hC hsq hsm hF hsmCp hsF m hm hπi hT D hD j w hv' u' hP
  set w' := s.inf.places.get j with hw'def
  have hw'm : w' ∈ s.inf.places := List.get_mem _ _
  obtain ⟨he1, hokw⟩ := hokI w' hw'm
  have pc := placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := w')
    ((checkFibre_spec hsF.fibInf).1 w' hw'm)
  have hμm : (CPolynomial.toPoly w'.μ).Monic := monic_of_lc pc.μlc
  set mj := m.inf.getD j 0 with hmj
  have hjm : (j : ℕ) < m.inf.length := by rw [hl3]; exact j.2
  have h0 : 0 ≤ (M : ℤ) - dq + N * mj := by
    have h1 : ((dq : ℤ) - N * minInfP m) ≤ M := by
      rw [hM, hdq, boundP]
      exact (Int.self_le_toNat _).trans (by exact_mod_cast le_max_right _ _)
    have h2 : (N : ℤ) * minInfP m ≤ N * mj := mul_le_mul_of_nonneg_left (minInfP_le m j hjm) (by positivity)
    linarith
  -- the rows at the place
  have hmem : ((liftW R w', mj) : PlaceW × ℤ) ∈ (liftS R s).inf.places.zip m.inf := by
    rw [liftS_inf_places]
    have hj' : (j : ℕ) < ((s.inf.places.map (liftW R)).zip m.inf).length := by simp [hjm, j.2]
    have := List.getElem_mem hj'
    simpa [List.getElem_zip, hw'def, hmj, List.getD_eq_getElem _ _ hjm, List.getElem?_eq_getElem hjm] using this
  have hrow : ∀ ρ ∈ rowsPlaceP R.p (FsListP R C) (liftW R w') (((M : ℤ) - dq + N * mj).toNat) (remapInf M (unkP C.n M)),
      ∑ i : Fin (remapInf M (unkP C.n M)).length, ρ.getD i.1 0 * v (Fin.cast (remapInf_length M (unkP C.n M)) i) = 0 := by
    intro ρ hρ
    exact (Fintype.sum_equiv (finCongr (remapInf_length M (unkP C.n M))) _ _ fun i => rfl).trans
      (hrows ρ (List.mem_flatMap.2 ⟨_, hmem, hρ⟩))
  have hμbar : (CPolynomial.toPoly (oRedP R.p (liftW R w').μ)).Monic := (oRedP_liftP_monic R hR _ hμm).1
  have hUn : ∀ i : Fin (unkP C.n M).length, ((unkP C.n M).get i).1 < C.n := fun i => (unkP_get C.n M i).1
  have hUM : ∀ i : Fin (unkP C.n M).length, ((unkP C.n M).get i).1 + ((unkP C.n M).get i).2 ≤ M :=
    fun i => (unkP_get C.n M i).2
  have hnM : ∀ k : Fin C.n, (k : ℕ) ≤ M := fun k => by
    have := k.2; rw [hM, boundP]; exact le_trans (by omega) (le_max_left _ _)
  have hb := rowsInf_ge (L := 𝓀[𝕂]) (liftW R w') C.n M (((M : ℤ) - dq + N * mj).toNat) (FsListP R C)
    (by rw [liftW_e]; exact he1) (unkP C.n M) hUn hUM hnM v hrow t hμbar hφ (hokw t hφ) (redBivσ σ₀ C.toPoly)
    (bivLL_redListP_inf R hR C hC hsq hF) (by rw [liftW_α, liftW_μ]; exact hα)
  rw [lget_liftW_ys R w' 0 hR0, liftW_μ, hy] at hb
  -- the denominator's order at infinity
  have hq0 : qBarK R (σ₀ := σ₀) s m N ≠ 0 := (qBarK_monic R hR s 0 hsep hπm m N).ne_zero
  show Risch.AlgC.M3.ordInfDatum _ (cstK C.n _) _ + _ ≤ Risch.AlgC.M3.ordInfDatum _ _ _
  rw [ordInf_cstK C.n (redBivσ σ₀ C.toPoly) _ hn _ hq0, natDegree_qBarK R hR s 0 hsep hπm m N,
    Finsupp.smul_apply, hDv, nsmul_eq_mul]
  rw [show ((List.range (liftS R s).fins.length).map fun i =>
      ((denExp (liftS R s) m N).getD i 0 * (((liftS R s).fins.getD i default).π.natDegree) : ℕ)).sum = dq from
    by rw [hdq]; rfl]
  exact arith_infP M dq N mj _ h0 hb

end Risch.AlgC.M4.P6

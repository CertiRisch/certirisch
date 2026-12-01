import Risch.AlgC.M2.RB.OrdKFrob

/-!
# ADR 0058 part B, B3: the reduced points read backwards over `K` (milestone 1's `OrdRedGeoC`)

Towards M2-S10K: at every root `t` of a listed place's `μ̄` (the reduction of the lifted `μ`), the
reduced point and its multiplicity (`unram_ptK`); `μ̄` separable (`musep_redK`); a branch fibre's
points (`ram_ptK`); `q̄` clears `N·D̄` at every affine point (`dom_affK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec topW ceilPos)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgGC : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- **A root of the reduction lifts.** -/
lemma exists_root_liftσ (a : Poly K) (ham : (CPolynomial.toPoly a).Monic) (hai : polyIntK R a = true)
    (t : 𝓀[𝕂]) (ht : (redPolyσ σ₀ (CPolynomial.toPoly a)).eval t = 0) :
    ∃ θ : 𝕂, (CPolynomial.toPoly a).eval₂ (embσ σ₀) θ = 0 ∧ ‖θ‖ ≤ 1 ∧ Risch.JacK.rd θ = t := by
  classical
  set G := toKKσ (embσ σ₀) (CPolynomial.toPoly a) with hG
  have hGm : G.Monic := ham.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ hai)
  have hGr : ∀ θ ∈ G.roots, ‖θ‖ ≤ 1 := fun θ hθ => by
    rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map] at hθ
    exact norm_le_one_of_rootσ R hR _ ham hai θ hθ
  have htr : t ∈ (Risch.JacK.redP G).roots := by
    have hne : Risch.JacK.redP G ≠ 0 := by
      rw [Risch.AlgC.M1.redP_prod G hGm hGi hGr]
      exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
    rw [mem_roots hne, IsRoot]
    exact ht
  rw [Risch.AlgC.M1.roots_redP G hGm hGi hGr] at htr
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 htr
  refine ⟨θ, ?_, hGr θ hθ, rfl⟩
  rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map] at hθ
  exact hθ

/-- The reduced witness at `rd θ` is the reduction of the point at `θ`. -/
lemma oEv_rd_witnessK (w : PlaceWK K W) (hμm : (CPolynomial.toPoly w.μ).Monic) (hμi : polyIntK R w.μ = true)
    (hαi : polyIntK R w.α = true) (hyi : polyIntK R (lget w.ys 0) = true) (θ : 𝕂)
    (hθ : (CPolynomial.toPoly w.μ).eval₂ (embσ σ₀) θ = 0) (hθ1 : ‖θ‖ ≤ 1) :
    oEv (Risch.JacK.rd θ) (oRedP R.p (liftP R w.μ)) = 0 ∧
    oEv (Risch.JacK.rd θ) ((oRedP R.p (liftP R w.α)).modByMonic (oRedP R.p (liftP R w.μ))) =
      Risch.JacK.rd ((CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ) ∧
    oEv (Risch.JacK.rd θ) (oRedP R.p (liftP R (lget w.ys 0))) =
      Risch.JacK.rd ((CPolynomial.toPoly (lget w.ys 0)).eval₂ (embσ σ₀) θ) := by
  have hφ : oEv (Risch.JacK.rd θ) (oRedP R.p (liftP R w.μ)) = 0 := by
    rw [oEv_oRedPK R hR _ hμi, ← rd_aevalσ R hR _ hμi θ hθ1, hθ, rd_zero]
  refine ⟨hφ, ?_, ?_⟩
  · rw [Risch.AlgC.M1.φ_modByMonic _ _ _ (oRedP_liftP_monic R hR _ hμm).1 hφ, oEv_oRedPK R hR _ hαi,
      ← rd_aevalσ R hR _ hαi θ hθ1]
  · rw [oEv_oRedPK R hR _ hyi, ← rd_aevalσ R hR _ hyi θ hθ1]

section Pts

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
  (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (gw : GoodWK K)
  (hp5 : goodRed5K R C.n f gw = true)
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
  (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hint : HintK R s) (hsep : SepRedK R σ₀ s f)

include hf hgcd hp5 hsF hint hsep in
/-- **The reduced point at a root of `μ̄_w`.** -/
theorem unram_ptK (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C)
    (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (k : Fin s.fins.length) (j : Fin (s.fins[(k : ℕ)]).places.length) (t : 𝓀[𝕂])
    (ht : oEv t (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ)) = 0) :
    (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval
        (oEv t ((oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).α)).modByMonic
          (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ)))) = 0 ∧
    (oEv t (oRedP R.p (liftP R (lget ((s.fins[(k : ℕ)]).places.get j).ys 0)))) ^ C.n =
      (redPolyσ σ₀ (CPolynomial.toPoly f)).eval
        (oEv t ((oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).α)).modByMonic
          (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ)))) ∧
    redDivσ σ₀ C f D (some (oEv t ((oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).α)).modByMonic
        (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ))),
      oEv t (oRedP R.p (liftP R (lget ((s.fins[(k : ℕ)]).places.get j).ys 0))))) =
      (m.fin.getD k []).getD j 0 := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨hπm, hπi⟩ := pi_monic_irrK C (by omega) s hsF _ hfw
  have hfib := hsF.fibs _ hfw
  set w := (s.fins[(k : ℕ)]).places.get j with hw
  obtain ⟨hμi, hαi, hyi⟩ := hint _ hfw w (List.get_mem _ _)
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨θ, hθ, hθ1, rfl⟩ := exists_root_liftσ R hR w.μ hμm hμi t
    (by rw [← oEv_oRedPK R hR _ hμi]; exact ht)
  obtain ⟨-, hx, hy⟩ := oEv_rd_witnessK R hR w hμm hμi hαi hyi θ hθ hθ1
  rw [hx, hy]
  obtain ⟨v, hv⟩ := exists_place_listedK C _ _ hsF.fin _ hfib hπi.ne_zero j
  have hov : OverPlσ (embσ σ₀) C f (.inl v) (some ((CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ,
      (CPolynomial.toPoly (lget w.ys 0)).eval₂ (embσ σ₀) θ)) :=
    (overPl_iff_root_ofσ (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw w (List.get_mem _ _) v hv _).2
      ⟨θ, hθ, rfl⟩
  obtain ⟨ξ', η', he, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw j v hv _ hov
  have hDv := redDiv_at_redK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF m hm hsep D hD k j v hv _ hov
  rw [he] at hDv
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  rw [he.1, he.2]
  obtain ⟨hξ1, -, hroot, hred⟩ := red_pt_factsσ R hR C.n hn f hfi _ hπm (hsep.1 _ hfw) ξ' η' hπ' hη'
  refine ⟨hroot, hred, ?_⟩
  rw [← hDv]
  simp [G5.redPt, hξ1]

include hf hgcd hp5 hsF hint hsep in
/-- **`μ̄_w` is separable.** -/
theorem musep_redK (k : Fin s.fins.length) (j : Fin (s.fins[(k : ℕ)]).places.length) :
    ((CPolynomial.toPoly (oRedP R.p (liftP R ((s.fins[(k : ℕ)]).places.get j).μ))).map
      (algebraMap (ZMod R.p) 𝓀[𝕂])).Separable := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨-, hπi⟩ := pi_monic_irrK C (by omega) s hsF _ hfw
  have hπm' : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k'.2)).1
  have hfib := hsF.fibs _ hfw
  set w := (s.fins[(k : ℕ)]).places.get j with hw
  obtain ⟨hμi, hαi, hyi⟩ := hint _ hfw w (List.get_mem _ _)
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S.sound _ _ pc.μIrr
  rw [redP_specK R hR _ hμi, redPolyσ]
  set G := toKKσ (embσ σ₀) (CPolynomial.toPoly w.μ) with hG
  have hGm : G.Monic := hμm.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ hμi)
  have hGroot : ∀ θ ∈ G.roots, (CPolynomial.toPoly w.μ).eval₂ (embσ σ₀) θ = 0 := fun θ hθ => by
    rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map] at hθ; exact hθ
  have hGr : ∀ θ ∈ G.roots, ‖θ‖ ≤ 1 := fun θ hθ =>
    norm_le_one_of_rootσ R hR _ hμm hμi θ (hGroot θ hθ)
  have hGnd : G.roots.Nodup := nodup_roots (hμirr.separable.map)
  have hne : Risch.JacK.redP G ≠ 0 := by
    rw [Risch.AlgC.M1.redP_prod G hGm hGi hGr]
    exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
  refine (nodup_roots_iff_of_splits hne (IsAlgClosed.splits _)).1 ?_
  rw [Risch.AlgC.M1.roots_redP G hGm hGi hGr]
  refine Multiset.Nodup.map_on ?_ hGnd
  intro θ₁ h₁ θ₂ h₂ he
  obtain ⟨v, hv⟩ := exists_place_listedK C _ _ hsF.fin _ hfib hπi.ne_zero j
  have hov : ∀ θ, (CPolynomial.toPoly w.μ).eval₂ (embσ σ₀) θ = 0 →
      OverPlσ (embσ σ₀) C f (.inl v) (some ((CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ,
        (CPolynomial.toPoly (lget w.ys 0)).eval₂ (embσ σ₀) θ)) := fun θ hθ =>
    (overPl_iff_root_ofσ (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw w (List.get_mem _ _) v hv _).2
      ⟨θ, hθ, rfl⟩
  obtain ⟨ξ₁, η₁, he₁, hπ₁, hη₁⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw j v hv _
    (hov θ₁ (hGroot θ₁ h₁))
  obtain ⟨ξ₂, η₂, he₂, hπ₂, hη₂⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw j v hv _
    (hov θ₂ (hGroot θ₂ h₂))
  simp only [Option.some.injEq, Prod.mk.injEq] at he₁ he₂
  obtain ⟨-, hx₁, hy₁⟩ := oEv_rd_witnessK R hR w hμm hμi hαi hyi θ₁ (hGroot θ₁ h₁) (hGr θ₁ h₁)
  obtain ⟨-, hx₂, hy₂⟩ := oEv_rd_witnessK R hR w hμm hμi hαi hyi θ₂ (hGroot θ₂ h₂) (hGr θ₂ h₂)
  rw [he] at hx₁ hy₁
  rw [hx₁, he₁.1] at hx₂
  rw [hy₁, he₁.2] at hy₂
  rw [he₂.1] at hx₂
  rw [he₂.2] at hy₂
  obtain ⟨-, hξ, hη⟩ := red_injK R hR C.n hn hnK s f hfi hsep hπm' k k ξ₁ η₁ ξ₂ η₂ hπ₁ hη₁ hπ₂ hη₂ hx₂ hy₂
  exact pt_root_injective_ofσ (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw w (List.get_mem _ _) v hv θ₁ θ₂
    (hGroot θ₁ h₁) (hGroot θ₂ h₂) (by rw [he₁.1, he₂.1, hξ]) (by rw [he₁.2, he₂.2, hη])

include hf hgcd hp5 hsF hsep in
/-- **The points of a branch fibre.** -/
theorem ram_ptK (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C)
    (hD : ⇑D = Risch.GC.K.wdivFun C s m) (k : Fin s.fins.length)
    (hdvd : CPolynomial.toPoly (s.fins[(k : ℕ)]).π ∣ CPolynomial.toPoly f) (x : 𝓀[𝕂])
    (hx : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0)
    (j : Fin (s.fins[(k : ℕ)]).places.length) :
    (redPolyσ σ₀ (CPolynomial.toPoly f)).eval x = 0 ∧
      redDivσ σ₀ C f D (some (x, 0)) = (m.fin.getD k []).getD j 0 := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨hπm, hπi⟩ := pi_monic_irrK C (by omega) s hsF _ hfw
  have hfib := hsF.fibs _ hfw
  obtain ⟨ξ, hξ, hξ1, rfl⟩ := exists_root_liftσ R hR _ hπm (hsep.1 _ hfw) x hx
  have hf0 : (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ = 0 := by
    obtain ⟨c, hc⟩ := hdvd; rw [hc, eval₂_mul, hξ, zero_mul]
  have hη : (0 : 𝕂) ^ C.n = (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ := by rw [hf0, zero_pow (by omega)]
  obtain ⟨-, -, -, hred⟩ := red_pt_factsσ R hR C.n hn f hfi _ hπm (hsep.1 _ hfw) ξ 0 hξ hη
  rw [rd_zero, zero_pow (by omega)] at hred
  refine ⟨hred.symm, ?_⟩
  obtain ⟨j', v, hv, hov⟩ := exists_listed_of_ptK (embσ σ₀) C f hf gw hgw _ _ hsF.fin _ hfib hπi ξ 0 hη hξ
  have hl1 := (single_ramK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπi hn hgcd hdvd).1
  have hj : j' = j := Fin.ext (by have := j'.2; have := j.2; omega)
  subst hj
  have hDv := redDiv_at_redK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF m hm hsep D hD k j' v hv _ hov
  rw [← hDv]
  simp [G5.redPt, hξ1, rd_zero]

include hf hgcd hp5 hsF hsep in
/-- **`q̄` clears `N·red D` at every affine point of `C̄`.** -/
theorem dom_affK (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C)
    (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (N : ℕ) (x y : 𝓀[𝕂]) (hon : y ^ C.n = (redPolyσ σ₀ (CPolynomial.toPoly f)).eval x) :
    (0 : WithTop ℤ) ≤ ordK C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (cstK C.n (qBarK R (σ₀ := σ₀) s m N))
        (some (x, y)) + (((N • redDivσ σ₀ C f D) (some (x, y)) : ℤ) : WithTop ℤ) := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k'.2)).1
  by_cases hk : ∃ k : Fin s.fins.length,
      (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0
  · obtain ⟨k, hk⟩ := hk
    have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
    obtain ⟨hπmk, hπik⟩ := pi_monic_irrK C (by omega) s hsF _ hfw
    obtain ⟨ξ, η, hπ, hη, rfl, rfl⟩ := exists_lift_ptσ R hR C.n hn f hfi _ hπmk (hsep.1 _ hfw) x y hk hon
    obtain ⟨j, v, hv, hov⟩ := exists_listed_of_ptK (embσ σ₀) C f hf gw hgw _ _ hsF.fin _ (hsF.fibs _ hfw)
      hπik ξ η hη hπ
    have hξ1 := (red_pt_factsσ R hR C.n hn f hfi _ hπmk (hsep.1 _ hfw) ξ η hπ hη).1
    have hred : G5.redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) := by
      simp [G5.redPt, hξ1]
    have hDv := redDiv_at_redK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF m hm hsep D hD k j v hv _ hov
    rw [hred] at hDv
    set w := (s.fins[(k : ℕ)]).places.get j with hwdef
    set a := (denExp (liftS R s) m N).getD k 0 with ha
    set mw := (m.fin.getD k []).getD j 0 with hmw
    have hdom : ceilPos (-(N : ℤ) * mw) w.e ≤ a := denExp_geK R s m N k j
    rw [Finsupp.smul_apply, hDv, nsmul_eq_mul,
      ordK_cstK_aff _ hn _ _ (qBarK_monic R hR s f hsep hπm m N).ne_zero,
      oqZ, rootMult_qBarK R hR s f hsep hπm m N k _ hk, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe]
    by_cases hd : CPolynomial.toPoly (s.fins[(k : ℕ)]).π ∣ CPolynomial.toPoly f
    · obtain ⟨-, he⟩ := single_ramK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hd
      have hwe : w.e = C.n := (he j).1
      have hf0 : (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ = 0 := by
        obtain ⟨c, hc⟩ := hd; rw [hc, eval₂_mul, hπ, zero_mul]
      rw [hf0, pow_eq_zero_iff (by omega)] at hη
      subst hη
      rw [rd_zero, if_pos rfl]
      have := (Risch.AlgC.M1.ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
      rw [hwe] at this hdom
      have h3 : ((ceilPos (-(N : ℤ) * mw) C.n : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
      push_cast
      nlinarith
    · have hcopQ : IsCoprime (CPolynomial.toPoly (s.fins[(k : ℕ)]).π) (CPolynomial.toPoly f) :=
        (hπik.coprime_iff_not_dvd).2 hd
      have hwe : w.e = 1 := e_eq_one_unramK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hcopQ j
      have := (Risch.AlgC.M1.ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
      rw [hwe] at this hdom
      have h3 : ((ceilPos (-(N : ℤ) * mw) 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
      push_cast at this
      split_ifs <;> push_cast <;> nlinarith
  · push Not at hk
    rw [Finsupp.smul_apply, redDiv_offK R hR C f hf gw hp5 B mc Bi mci s hsF m hsep D hD x y hk, smul_zero,
      WithTop.coe_zero, add_zero]
    exact ordK_aff_nonneg _ _ _ _ _

end Pts

end Risch.AlgC.M2

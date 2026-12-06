import Risch.AlgC.M2.RB.OrdKGeoC
import Risch.AlgC.M3.OrdVal3
import Risch.AlgC.M3.OrdGeo3
import Risch.AlgC.M3.OrdFrobK3

/-!
# ADR 0060 stage S5b1: the reduced points read backwards over `K` on K1 (milestone 2's `OrdKGeoC` without `gcd = 1`)

Milestone 2's `unram_ptK`, `musep_redK`, `ram_ptK` and `dom_affK` read `gcd(n, deg f) = 1` only through
`redDiv_at_redK` and `single_ramK`/`e_eq_one_unramK`. Their K1 forms are `redDiv_at_red3` (with `redDivσ3_inl`) and
`single_ram3`/`e_eq_one_unram3`, so the proofs carry over verbatim with those substitutions.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec topW ceilPos)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgGC3 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- `redDiv_at_redK` without `gcd = 1` (from `redDiv_at_red3` through `redDivσ3_inl`). -/
theorem redDiv_at_redK3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (k : Fin s.fins.length)
    (j : Fin (s.fins[(k : ℕ)]).places.length)
    (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C ((s.fins[(k : ℕ)]).places.get j) v.asIdeal) (P : G5.PtK 𝕂)
    (hP : OverPlσ (embσ σ₀) C f (.inl v) P) :
    redDivσ σ₀ C f D (G5.redPt P) = (m.fin.getD k []).getD j 0 := by
  rcases P with _ | ⟨ξ, η⟩
  · exact absurd hP (by simp [OverPlσ])
  · have hP3 : OverPlσ3 (embσ σ₀) C f (.inl v) (.inl (ξ, η)) := hP
    have h := redDiv_at_red3 R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD k j v hv ξ η hP3
    rw [redDivσ3_inl] at h
    have hgw := bezout_of_goodRed5K hp5
    obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
    have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
    have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
    obtain ⟨hπm, -⟩ := pi_monic_irrK C (by omega) s hsF _ hfw
    obtain ⟨ξ', η', he, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw j v hv _ hP
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    subst he1 he2
    have hξ := (red_pt_factsσ R hR C.n hn f hfi _ hπm (hsep.1 _ hfw) _ _ hπ' hη').1
    simp only [G5.redPt]; rw [if_pos hξ]; exact h

section Pts

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
  (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
  (hp5 : goodRed5K R C.n f gw = true)
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
  (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hint : HintK R s) (hsep : SepRedK R σ₀ s f)

include hf hp5 hsF hint hsep in
/-- **The reduced point at a root of `μ̄_w`.** -/
theorem unram_ptK3 (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C)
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
  have hDv := redDiv_at_redK3 R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD k j v hv _ hov
  rw [he] at hDv
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  rw [he.1, he.2]
  obtain ⟨hξ1, -, hroot, hred⟩ := red_pt_factsσ R hR C.n hn f hfi _ hπm (hsep.1 _ hfw) ξ' η' hπ' hη'
  refine ⟨hroot, hred, ?_⟩
  rw [← hDv]
  simp [G5.redPt, hξ1]

include hf hp5 hsF hint hsep in
/-- **`μ̄_w` is separable.** -/
theorem musep_redK3 (k : Fin s.fins.length) (j : Fin (s.fins[(k : ℕ)]).places.length) :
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

include hf hp5 hsF hsep in
/-- **The points of a branch fibre.** -/
theorem ram_ptK3 (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C)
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
  have hl1 := (single_ram3 (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπi hn hdvd).1
  have hj : j' = j := Fin.ext (by have := j'.2; have := j.2; omega)
  subst hj
  have hDv := redDiv_at_redK3 R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD k j' v hv _ hov
  rw [← hDv]
  simp [G5.redPt, hξ1, rd_zero]

include hf hp5 hsF hsep in
/-- **`q̄` clears `N·red D` at every affine point of `C̄`.** -/
theorem dom_affK3 (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C)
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
    have hDv := redDiv_at_redK3 R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD k j v hv _ hov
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
    · obtain ⟨-, he⟩ := single_ram3 (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hd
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
      have hwe : w.e = 1 := e_eq_one_unram3 (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hcopQ j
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

end Risch.AlgC.M3

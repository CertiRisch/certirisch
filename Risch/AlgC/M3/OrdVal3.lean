import Risch.AlgC.M2.RB.OrdKVal
import Risch.AlgC.M3.RedPrinK3
import Risch.AlgC.M3.OrdGeo3

/-!
# ADR 0060 stage S5a: the K1 reduced divisor at reduced affine points (milestone 2's `OrdKVal` on `PtK3`)

`redDiv_at_red3`: `redDivσ3 σ₀ C f D` at the reduction of a point over a listed affine place is the place's
multiplicity. Milestone 2's `redDiv_at_redK` on K1's model: places at infinity reduce to `.inr` points, never
to an affine one, so `gcd(n, deg f) = 1` is not read (uniqueness of the place under an affine point is
`overPl_atMostOne_inlσ`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

include hR

open Classical in
/-- **The K1 reduced divisor at the reduction of a listed affine point** is the place's multiplicity. -/
theorem redDiv_at_red3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (k : Fin s.fins.length)
    (j : Fin (s.fins[(k : ℕ)]).places.length)
    (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C ((s.fins[(k : ℕ)]).places.get j) v.asIdeal) (ξ η : 𝕂)
    (hP : OverPlσ3 (embσ σ₀) C f (.inl v) (.inl (ξ, η))) :
    redDivσ3 σ₀ C f D (.inl (Risch.JacK.rd ξ, Risch.JacK.rd η)) = (m.fin.getD k []).getD j 0 := by
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  have hπi : ∀ k' : Fin s.fins.length, polyIntK R (s.fins[(k' : ℕ)]).π = true :=
    fun k' => hsep.1 _ (List.getElem_mem k'.2)
  have hP' : OverPlσ (embσ σ₀) C f (.inl v) (some (ξ, η)) := hP
  obtain ⟨ξ₀, η₀, h0, hπ, hη⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _
    (List.getElem_mem k.2) j v hv _ hP'
  simp only [Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have hξ1 := (red_pt_factsσ R hR C.n hn f hfi _ (hπm k) (hπi k) ξ η hπ hη).1
  have hred : redPt3 C.n f.natDegree (.inl (ξ, η)) = .inl (Risch.JacK.rd ξ, Risch.JacK.rd η) := by
    simp [redPt3, hξ1]
  have key : ∀ (u : Risch.GC.K.Place C) (P' : PtK3 𝕂), D u ≠ 0 → OverPlσ3 (embσ σ₀) C f u P' →
      redPt3 C.n f.natDegree P' = .inl (Risch.JacK.rd ξ, Risch.JacK.rd η) → u = .inl v ∧ P' = .inl (ξ, η) := by
    intro u P' hDu hP'' hrP
    rcases u with u | w
    · rcases P' with ⟨ξ', η'⟩ | u'
      · have hP3 : OverPlσ (embσ σ₀) C f (.inl u) (some (ξ', η')) := hP''
        have hne : Risch.GC.K.wdivFun C s m (.inl u) ≠ 0 := by rw [← hD]; exact hDu
        have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w u.asIdeal := by
          by_contra hno
          push Not at hno
          exact hne (Risch.GC.K.wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
        obtain ⟨fw, hfw, w, hw, hPl⟩ := hex
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
        obtain ⟨ξ'', η'', h1, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw
          ⟨j', hj'⟩ u hPl _ hP3
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have hξ1' := (red_pt_factsσ R hR C.n hn f hfi _ (hπm ⟨k', hk'⟩) (hπi ⟨k', hk'⟩) ξ' η' hπ' hη').1
        have hred' : redPt3 C.n f.natDegree (.inl (ξ', η')) = .inl (Risch.JacK.rd ξ', Risch.JacK.rd η') := by
          simp [redPt3, hξ1']
        rw [hred'] at hrP
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hrP
        obtain ⟨-, rfl, rfl⟩ := red_injK R hR C.n hn hnK s f hfi hsep hπm ⟨k', hk'⟩ k ξ' η' ξ η hπ' hη'
          hπ hη hrP.1 hrP.2
        exact ⟨congrArg Sum.inl (overPl_atMostOne_inlσ C f hf gw hgw (embσ σ₀) _ _ _ hP3 hP'), rfl⟩
      · exact (show False from hP'').elim
    · exfalso
      rcases P' with ⟨ξ', η'⟩ | u'
      · exact hP''
      · simp [redPt3] at hrP
  have hDv : D (.inl v) = (m.fin.getD k []).getD j 0 := by
    rw [hD]; exact Risch.GC.K.wdivFun_inl_of C hsF hm k k.2 j j.2 v hv
  rw [Risch.G5.K.redDiv_applyσ3 σ₀ C f D _ (insert (.inl v) D.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single (.inl v)]
  · by_cases h0 : D (.inl v) = 0
    · rw [h0, zero_mul, ← hDv, h0]
    · rw [Risch.G5.K.ptsRed_applyσ3 σ₀ C f _ (overPl3_finiteσ hf gw hgw (embσ σ₀) _), hDv]
      have hc : ((overPl3_finiteσ hf gw hgw (embσ σ₀) (.inl v)).toFinset.filter
          fun P' => redPt3 C.n f.natDegree P' = .inl (Risch.JacK.rd ξ, Risch.JacK.rd η)) = {.inl (ξ, η)} := by
        ext P'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact (key _ _ h0 h1 h2).2
        · rintro rfl; exact ⟨hP, hred⟩
      rw [hc, Finset.card_singleton, Nat.cast_one, mul_one]
  · intro u _ hu
    by_cases hDu : D u = 0
    · rw [hDu, zero_mul]
    · rw [Risch.G5.K.ptsRed_applyσ3 σ₀ C f _ (overPl3_finiteσ hf gw hgw (embσ σ₀) _)]
      have : ((overPl3_finiteσ hf gw hgw (embσ σ₀) u).toFinset.filter
          fun P' => redPt3 C.n f.natDegree P' = .inl (Risch.JacK.rd ξ, Risch.JacK.rd η)) = ∅ := by
        ext P'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
          Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        exact hu (key _ _ hDu h1 h2).1
      rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
  · intro h0; exact absurd (Finset.mem_insert_self _ _) h0

end

end Risch.AlgC.M3

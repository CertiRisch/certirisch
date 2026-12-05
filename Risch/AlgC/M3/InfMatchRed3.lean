import Risch.AlgC.M3.InfRed3
import Risch.AlgC.M3.OrdVal3

/-!
# ADR 0060 stage S5a: each reduced point at infinity comes from one listed place (`sound_port.md` (W))

`inf_red_match`: at a good prime, for every root `ū` of `Ȳᵍ − lc̄` there is a listed place at infinity `i` and a root
`τ` of `μ_i^σ` with `ū = rd(θ_i^σ(τ))` (`θ_i = ys[r']ᵉ·cinv^{r'}`), and `redDivσ3 D (.inr ū) = m_i`. The lift `u` of `ū`
lies over one place `w` (`over_inr_exists`/`unique`), listed as `i`; `u = θ_i^σ(τ)` (`overInf_iff_theta`, `resW_z0`);
no other point over a place in `D`'s support reduces to `ū` (`infG_facts`: reduction is injective on the roots of
`Yᵍ − lc`; affine points of listed fibres reduce to affine points). Cyclic-specific.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : Risch.AlgC.IrrCertSystem K W}

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

include hR

open Classical in
/-- **Each reduced point at infinity comes from one listed place.** -/
theorem inf_red_match (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hsep : SepRedK R σ₀ s f) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (hlen : ∀ w ∈ s.inf.places, (infArith C.n f.natDegree).2.2.2 < w.ys.length)
    (ū : 𝓀[𝕂]) (hū : ū ^ Nat.gcd C.n f.natDegree = (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff) :
    ∃ i, ∃ hi : i < s.inf.places.length, ∃ τ : 𝕂,
      (CPolynomial.toPoly (s.inf.places[i]).μ).eval₂ (embσ σ₀) τ = 0 ∧
      ū = Risch.JacK.rd ((CPolynomial.toPoly (lget (s.inf.places[i]).ys (infArith C.n f.natDegree).2.2.2 ^
          (infArith C.n f.natDegree).2.1 * (s.inf.places[i]).cinv ^ (infArith C.n f.natDegree).2.2.2)).eval₂
            (embσ σ₀) τ) ∧
      redDivσ3 σ₀ C f D (.inr ū) = m.inf.getD i 0 := by
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hf0 := superF_ne_zero3 hf
  set g := Nat.gcd C.n f.natDegree with hgdef
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨hGm, hGi, hGr, hGred, hGinj⟩ := infG_facts R hR hp5 hg1
  set G : 𝕂[X] := X ^ g - Polynomial.C (embσ σ₀ (f.coeff f.natDegree)) with hG
  -- `R^σ = G`
  have hRG : (infDatumK1 C.n (CPolynomial.toPoly f)).R.map (embσ σ₀) = G := by
    show (X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff).map _ = G
    rw [← CPolynomial.natDegree_toPoly, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, leadingCoeff,
      ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]
  -- lift `ū`
  have hūr : ū ∈ (Risch.JacK.redP G).roots := by
    rw [hGred, mem_roots (monic_X_pow_sub_C _ (by omega)).ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C,
      hū, sub_self]
  rw [Risch.AlgC.M1.roots_redP G hGm hGi hGr] at hūr
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hūr
  have huR : ((infDatumK1 C.n (CPolynomial.toPoly f)).R.map (embσ σ₀)).IsRoot u := by
    rw [hRG]; exact (mem_roots hGm.ne_zero).1 hu
  obtain ⟨w, hwu⟩ := over_inr_exists hf hf0 (embσ σ₀) u huR
  -- `w` is listed
  obtain ⟨i, hi, hPl⟩ := Risch.GC.K.inf_listed_of C hsF w
  have hmem : s.inf.places[i] ∈ s.inf.places := List.getElem_mem hi
  have hpck := (checkFibre_spec hsF.fibInf).1 _ hmem
  have pc := Risch.GC.K.placeCheck_of hpck
  have hX : CPolynomial.toPoly s.inf.π = X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  haveI : Fact (Irreducible (CPolynomial.toPoly (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hval⟩ := hPl
  have hw := placeW_eq_of_val hε w hval
  have hE := infExp_eq_of_superF hf
  have hr' : (infArith C.n f.natDegree).2.2.2 = (C.n * C.infExp - f.natDegree) / g := by
    simp only [infArith, hE]
    rfl
  have hlen' : (C.n * C.infExp - f.natDegree) / g < (s.inf.places[i]).ys.length := by
    rw [← hr']; exact hlen _ hmem
  have hres := resW_z0 hε pc hf hX w hval hlen'
  have hθ : Risch.GC.K.resW hε (z0OC hf) = Risch.GC.K.ev (s.inf.places[i]).μ
      (lget (s.inf.places[i]).ys (infArith C.n f.natDegree).2.2.2 ^ (infArith C.n f.natDegree).2.1 *
        (s.inf.places[i]).cinv ^ (infArith C.n f.natDegree).2.2.2) := by
    rw [hres, map_mul, map_pow, map_pow, hr']
    rfl
  obtain ⟨τ, hτ, huτ⟩ := (overInf_iff_theta hε pc hf (embσ σ₀) w hw _ hθ u).1 hwu
  refine ⟨i, hi, τ, hτ, by rw [huτ], ?_⟩
  -- the reduced divisor at `.inr ū`
  have key : ∀ (v : Risch.GC.K.Place C) (P : PtK3 𝕂), D v ≠ 0 → OverPlσ3 (embσ σ₀) C f v P →
      redPt3 C.n f.natDegree P = .inr (Risch.JacK.rd u) → v = .inr w ∧ P = .inr u := by
    intro v P hDv hP hrP
    rcases v with v | w'
    · exfalso
      rcases P with ⟨ξ, η⟩ | u'
      · have hP3 : OverPlσ (embσ σ₀) C f (.inl v) (some (ξ, η)) := hP
        have hne : Risch.GC.K.wdivFun C s m (.inl v) ≠ 0 := by rw [← hD]; exact hDv
        have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal := by
          by_contra hno
          push Not at hno
          exact hne (Risch.GC.K.wdivFun_inl_zero C v fun fw hfw w hw hPl => hno fw hfw w hw hPl)
        obtain ⟨fw, hfw, w0, hw0, hPl0⟩ := hex
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw0
        obtain ⟨ξ', η', h1, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw
          ⟨j', hj'⟩ v hPl0 _ hP3
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have hξ1 := (red_pt_factsσ R hR C.n (by omega) f hfi _
          (pi_monic_irrK C (by omega) s hsF _ hfw).1 (hsep.1 _ hfw) ξ η hπ' hη').1
        simp [redPt3, hξ1] at hrP
      · exact hP
    · rcases P with ⟨ξ, η⟩ | u'
      · exact (show False from hP).elim
      · have hu'R : ((infDatumK1 C.n (CPolynomial.toPoly f)).R.map (embσ σ₀)).IsRoot u' := hP.1
        rw [hRG] at hu'R
        have hu'G : u' ∈ G.roots := (mem_roots hGm.ne_zero).2 hu'R
        simp only [redPt3, Sum.inr.injEq] at hrP
        have hueq : u' = u := hGinj u' hu'G u hu hrP
        subst hueq
        exact ⟨congrArg Sum.inr (over_inr_unique hf hf0 (embσ σ₀) u' w' w hP hwu), rfl⟩
  have hDw : D (.inr w) = m.inf.getD i 0 := by
    rw [hD]; exact Risch.GC.K.wdivFun_inr_of C hsF hm i hi w ⟨ε, hε, hval⟩
  rw [Risch.G5.K.redDiv_applyσ3 σ₀ C f D _ (insert (.inr w) D.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single (.inr w)]
  · by_cases h0 : D (.inr w) = 0
    · rw [h0, zero_mul, ← hDw, h0]
    · rw [Risch.G5.K.ptsRed_applyσ3 σ₀ C f _ (overPl3_finiteσ hf gw hgw (embσ σ₀) _), hDw]
      have hc : ((overPl3_finiteσ hf gw hgw (embσ σ₀) (.inr w)).toFinset.filter
          fun P => redPt3 C.n f.natDegree P = .inr (Risch.JacK.rd u)) = {.inr u} := by
        ext P
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact (key _ _ h0 h1 h2).2
        · rintro rfl; exact ⟨hwu, rfl⟩
      rw [hc, Finset.card_singleton, Nat.cast_one, mul_one]
  · intro v _ hv
    by_cases hDv : D v = 0
    · rw [hDv, zero_mul]
    · rw [Risch.G5.K.ptsRed_applyσ3 σ₀ C f _ (overPl3_finiteσ hf gw hgw (embσ σ₀) _)]
      have : ((overPl3_finiteσ hf gw hgw (embσ σ₀) v).toFinset.filter
          fun P => redPt3 C.n f.natDegree P = .inr (Risch.JacK.rd u)) = ∅ := by
        ext P
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
          Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        exact hv (key _ _ hDv h1 h2).1
      rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
  · intro h0; exact absurd (Finset.mem_insert_self _ _) h0

end

end Risch.AlgC.M3

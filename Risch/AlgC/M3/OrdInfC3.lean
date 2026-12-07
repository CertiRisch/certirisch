import Risch.AlgC.M3.InfMatchRed3
import Risch.AlgC.M3.OrdGeoC3
import Risch.AlgC.M3.InfCondSpec3
import Risch.AlgC.M3.PiecesConv3

/-!
# ADR 0060 stage S5b1: the places at infinity read backwards (for `ordRedK_complete3`)

`inf_red_at` is `inf_red_match` read from the place: at a listed place at infinity `i` and a root `t` of `μ̄_i`, the
point `θ̄_i(t)` lies on `Ȳᵍ = lc̄` and `redDivσ3 D` takes the value `m_i` there. The place `w` of witness `i` comes from
the fibre's completeness (`fibre_complete_of_basis`); the rest is `inf_red_match`'s argument from that `w`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued Risch.AlgC.M2
open Risch.AlgC.M1 (oEv oRedP oEv_apply)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : Risch.AlgC.IrrCertSystem K W}

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgIC3 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

open Classical in
/-- **The converse of `inf_red_match`**: at a listed place at infinity `i` and a root `t` of `μ̄_i`, the point
`ū = θ̄_i(t)` lies on `Ȳᵍ = lc̄` and `redDivσ3 D (.inr ū) = m_i`. -/
theorem inf_red_at (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hsep : SepRedK R σ₀ s f) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (hinf : HintInfK R C s) (i : ℕ) (hi : i < s.inf.places.length) (t : 𝓀[𝕂])
    (ht : oEv t (oRedP R.p (liftP R (s.inf.places[i]).μ)) = 0) :
    (oEv t (thetaW (infArith C.n f.natDegree).2.1 (infArith C.n f.natDegree).2.2.2
        (oRedP R.p (liftP R (s.inf.places[i]).μ)) (oRedP R.p (liftP R (s.inf.places[i]).cinv))
        (((s.inf.places[i]).ys.map (liftP R)).map (oRedP R.p)))) ^ Nat.gcd C.n f.natDegree =
          (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff ∧
    redDivσ3 σ₀ C f D (.inr (oEv t (thetaW (infArith C.n f.natDegree).2.1 (infArith C.n f.natDegree).2.2.2
        (oRedP R.p (liftP R (s.inf.places[i]).μ)) (oRedP R.p (liftP R (s.inf.places[i]).cinv))
        (((s.inf.places[i]).ys.map (liftP R)).map (oRedP R.p))))) = m.inf.getD i 0 := by
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hlen : ∀ w ∈ s.inf.places, (infArith C.n f.natDegree).2.2.2 < w.ys.length := fun w hw => by
    have := (hinf w hw).2.2.2; rwa [hf, Option.getD_some] at this
  have hn2 := two_le_n_of_superFK hf
  have hf0 := superF_ne_zero3 hf
  set g := Nat.gcd C.n f.natDegree with hgdef
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨hGm, hGi, hGr, hGred, hGinj⟩ := infG_facts R hR hp5 hg1
  set G : 𝕂[X] := X ^ g - Polynomial.C (embσ σ₀ (f.coeff f.natDegree)) with hG
  have hRG : (infDatumK1 C.n (CPolynomial.toPoly f)).R.map (embσ σ₀) = G := by
    show (X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff).map _ = G
    rw [← CPolynomial.natDegree_toPoly, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, leadingCoeff,
      ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]
  -- the place `w` of the listed witness `i`
  have hX : CPolynomial.toPoly s.inf.π = X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  obtain ⟨P, -, hP, hfacts, -⟩ := fibre_complete_of_basis Bi mci hsF.inf s.inf hsF.fibInf
  obtain ⟨hmaxP, hlies, -, -⟩ := hfacts ⟨i, hi⟩
  have hXP : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) X ∈ P ⟨i, hi⟩ := by
    have hl := hlies.over
    rw [hX] at hl
    have : X ∈ (Ideal.span {X} : Ideal K[X]) := Ideal.subset_span rfl
    rw [hl, Ideal.mem_comap] at this
    exact this
  have hne : P ⟨i, hi⟩ ≠ ⊥ := by
    intro h0; rw [h0] at hXP
    rw [Ideal.mem_bot] at hXP
    exact X_ne_zero ((FaithfulSMul.algebraMap_injective K[X] (Risch.GC.K.OC C.atInf)) (hXP.trans (map_zero _).symm))
  let w : Risch.GC.K.InfPlace C := ⟨⟨P ⟨i, hi⟩, hmaxP.isPrime, hne⟩, hXP⟩
  obtain ⟨ε, hε, hval⟩ := hP ⟨i, hi⟩
  have hmem : s.inf.places[i] ∈ s.inf.places := List.getElem_mem hi
  have hpck := (checkFibre_spec hsF.fibInf).1 _ hmem
  have pc := Risch.GC.K.placeCheck_of hpck
  haveI : Fact (Irreducible (CPolynomial.toPoly (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hval' : Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal := ⟨ε, hε, hval⟩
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
  -- lift `t`
  obtain ⟨hμi, hci, hyi, -⟩ := hinf _ hmem
  rw [hf, Option.getD_some] at hyi
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  have ht' : (redPolyσ σ₀ (CPolynomial.toPoly (s.inf.places[i]).μ)).eval t = 0 := by
    rw [← oEv_oRedPK R hR _ hμi]; exact ht
  obtain ⟨τ', hτ', hτ'1, rfl⟩ := exists_root_liftσ R hR _ hμm hμi t ht'
  rw [oEv_thetaBar R hR _ _ _ hμm hμi hci hyi (hlen _ hmem) τ' hτ']
  set u := (CPolynomial.toPoly (lget (s.inf.places[i]).ys (infArith C.n f.natDegree).2.2.2 ^
    (infArith C.n f.natDegree).2.1 * (s.inf.places[i]).cinv ^ (infArith C.n f.natDegree).2.2.2)).eval₂
      (embσ σ₀) τ' with hu_def
  have hwu := (overInf_iff_theta hε pc hf (embσ σ₀) w hw _ hθ u).2 ⟨τ', hτ', rfl⟩
  have huR : ((infDatumK1 C.n (CPolynomial.toPoly f)).R.map (embσ σ₀)).IsRoot u := hwu.1
  rw [hRG] at huR
  have hu : u ∈ G.roots := (mem_roots hGm.ne_zero).2 huR
  have hu1 := hGr u hu
  refine ⟨?_, ?_⟩
  · have hxR := huR
    rw [IsRoot, hG, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hxR
    rw [← Risch.JacK.rd_pow hu1, hxR]
    have h0 : (Risch.JacK.redP G).coeff 0 =
        (X ^ g - Polynomial.C (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff).coeff 0 := by rw [hGred]
    have hg0 : (0 : ℕ) ≠ g := by omega
    have e1 : G.coeff 0 = -embσ σ₀ (f.coeff f.natDegree) := by
      rw [hG, coeff_sub, coeff_X_pow, if_neg hg0, coeff_C_zero, zero_sub]
    have e2 : (X ^ g - Polynomial.C (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff).coeff 0 =
        -(redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff := by
      rw [coeff_sub, coeff_X_pow, if_neg hg0, coeff_C_zero, zero_sub]
    have hc1 : ‖embσ σ₀ (f.coeff f.natDegree)‖ ≤ 1 := by
      obtain ⟨-, -, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
      exact (norm_eq_one_of_pUnitσ R hR _ hlc).le
    rw [Risch.JacK.coeff_redP, e1, e2, Risch.JacK.rd_neg hc1] at h0
    exact neg_inj.1 h0
  · have key : ∀ (v : Risch.GC.K.Place C) (P : PtK3 𝕂), D v ≠ 0 → OverPlσ3 (embσ σ₀) C f v P →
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
          rw [hueq] at hP ⊢
          exact ⟨congrArg Sum.inr (over_inr_unique hf hf0 (embσ σ₀) u w' w hP hwu), rfl⟩
    have hDw : D (.inr w) = m.inf.getD i 0 := by
      rw [hD]; exact Risch.GC.K.wdivFun_inr_of C hsF hm i hi w hval'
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



/-- **`μ̄_w` is separable at a place at infinity**: `τ ↦ θ_w(τ)` is injective on the roots of `μ_w` (they are the
`deg μ_w` points over `w`, `overPlσ3_card_inf`), the `θ_w(τ)` are roots of `Yᵍ − lc f`, on whose roots reduction is
injective (`infG_facts`), and `θ̄_w(rd τ) = rd θ_w(τ)` (`oEv_thetaBar`). -/
theorem musep_inf3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hinf : HintInfK R C s) (i : ℕ) (hi : i < s.inf.places.length) :
    ((CPolynomial.toPoly (oRedP R.p (liftP R (s.inf.places[i]).μ))).map (algebraMap (ZMod R.p) 𝓀[𝕂])).Separable := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  have hlen : ∀ w ∈ s.inf.places, (infArith C.n f.natDegree).2.2.2 < w.ys.length := fun w hw => by
    have := (hinf w hw).2.2.2; rwa [hf, Option.getD_some] at this
  have hn2 := two_le_n_of_superFK hf
  set g := Nat.gcd C.n f.natDegree with hgdef
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨hGm, hGi, hGr, hGred, hGinj⟩ := infG_facts R hR hp5 hg1
  set G : 𝕂[X] := X ^ g - Polynomial.C (embσ σ₀ (f.coeff f.natDegree)) with hG
  have hRG : (infDatumK1 C.n (CPolynomial.toPoly f)).R.map (embσ σ₀) = G := by
    show (X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff).map _ = G
    rw [← CPolynomial.natDegree_toPoly, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, leadingCoeff,
      ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]
  have hX : CPolynomial.toPoly s.inf.π = X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  obtain ⟨P, -, hP, hfacts, -⟩ := fibre_complete_of_basis Bi mci hsF.inf s.inf hsF.fibInf
  obtain ⟨hmaxP, hlies, -, -⟩ := hfacts ⟨i, hi⟩
  have hXP : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) X ∈ P ⟨i, hi⟩ := by
    have hl := hlies.over
    rw [hX] at hl
    have : X ∈ (Ideal.span {X} : Ideal K[X]) := Ideal.subset_span rfl
    rw [hl, Ideal.mem_comap] at this
    exact this
  have hne : P ⟨i, hi⟩ ≠ ⊥ := by
    intro h0; rw [h0] at hXP
    rw [Ideal.mem_bot] at hXP
    exact X_ne_zero ((FaithfulSMul.algebraMap_injective K[X] (Risch.GC.K.OC C.atInf)) (hXP.trans (map_zero _).symm))
  let w : Risch.GC.K.InfPlace C := ⟨⟨P ⟨i, hi⟩, hmaxP.isPrime, hne⟩, hXP⟩
  obtain ⟨ε, hε, hval⟩ := hP ⟨i, hi⟩
  have hmem : s.inf.places[i] ∈ s.inf.places := List.getElem_mem hi
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hsF.fibInf).1 _ hmem)
  have hμirr : Irreducible (CPolynomial.toPoly (s.inf.places[i]).μ) := S.sound _ _ pc.μIrr
  haveI : Fact (Irreducible (CPolynomial.toPoly (s.inf.places[i]).μ)) := ⟨hμirr⟩
  have hval' : Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal := ⟨ε, hε, hval⟩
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
  obtain ⟨hμi, hci, hyi, -⟩ := hinf _ hmem
  rw [hf, Option.getD_some] at hyi
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  set θp := lget (s.inf.places[i]).ys (infArith C.n f.natDegree).2.2.2 ^ (infArith C.n f.natDegree).2.1 *
    (s.inf.places[i]).cinv ^ (infArith C.n f.natDegree).2.2.2 with hθp
  set th : 𝕂 → 𝕂 := fun τ => (CPolynomial.toPoly θp).eval₂ (embσ σ₀) τ with hth
  set μK := toKKσ (embσ σ₀) (CPolynomial.toPoly (s.inf.places[i]).μ) with hμK
  have hμKm : μK.Monic := hμm.map _
  have hroot : ∀ τ, τ ∈ μK.roots ↔ (CPolynomial.toPoly (s.inf.places[i]).μ).eval₂ (embσ σ₀) τ = 0 := fun τ => by
    rw [mem_roots hμKm.ne_zero, IsRoot, hμK, toKKσ, eval_map]
  have hnd : μK.roots.Nodup := nodup_roots (hμirr.separable.map)
  -- injectivity of `θ` on the roots, by counting
  obtain ⟨hfin, hcard⟩ := overPlσ3_card_inf (embσ σ₀) hf gw hgw hsF i hi w hval'
  have hset : {Q : PtK3 𝕂 | OverPlσ3 (embσ σ₀) C f (.inr w) Q} =
      ↑(μK.roots.toFinset.image fun τ => (.inr (th τ) : PtK3 𝕂)) := by
    ext Q
    rw [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image]
    rcases Q with x | u
    · constructor
      · intro h; exact absurd h (by simp [OverPlσ3])
      · rintro ⟨τ, -, h⟩; exact absurd h (by simp)
    · rw [overInf_iff_theta hε pc hf (embσ σ₀) w hw _ hθ u]
      constructor
      · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, Multiset.mem_toFinset.2 ((hroot τ).2 hτ), rfl⟩
      · rintro ⟨τ, hτ, h⟩
        exact ⟨τ, (hroot τ).1 (Multiset.mem_toFinset.1 hτ), (Sum.inr_injective h).symm⟩
  have hcard' : (μK.roots.toFinset.image fun τ => (.inr (th τ) : PtK3 𝕂)).card = μK.roots.toFinset.card := by
    rw [← Set.ncard_coe_finset, ← hset, hcard, Multiset.toFinset_card_of_nodup hnd,
      IsAlgClosed.card_roots_eq_natDegree, hμK, toKKσ, natDegree_map, CPolynomial.natDegree_toPoly]
  have hinj : Set.InjOn th ↑μK.roots.toFinset := by
    intro τ₁ h₁ τ₂ h₂ he
    have := Finset.card_image_iff.1 hcard' h₁ h₂ (by simp only [he])
    exact this
  have hthG : ∀ τ ∈ μK.roots, th τ ∈ G.roots := by
    intro τ hτ
    have hov := (overInf_iff_theta hε pc hf (embσ σ₀) w hw _ hθ (th τ)).2 ⟨τ, (hroot τ).1 hτ, rfl⟩
    have hxR : ((infDatumK1 C.n (CPolynomial.toPoly f)).R.map (embσ σ₀)).IsRoot (th τ) := hov.1
    rw [hRG] at hxR
    exact (mem_roots hGm.ne_zero).2 hxR
  -- separability of `μ̄`
  rw [redP_specK R hR _ hμi, redPolyσ]
  have hGi' : Risch.JacK.IntPoly μK := intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ hμi)
  have hGr' : ∀ θ ∈ μK.roots, ‖θ‖ ≤ 1 := fun θ hθ => norm_le_one_of_rootσ R hR _ hμm hμi θ ((hroot θ).1 hθ)
  have hne' : Risch.JacK.redP μK ≠ 0 := by
    rw [Risch.AlgC.M1.redP_prod μK hμKm hGi' hGr']
    exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
  refine (nodup_roots_iff_of_splits hne' (IsAlgClosed.splits _)).1 ?_
  rw [Risch.AlgC.M1.roots_redP μK hμKm hGi' hGr']
  refine Multiset.Nodup.map_on ?_ hnd
  intro τ₁ h₁ τ₂ h₂ he
  have e₁ := oEv_thetaBar R hR (infArith C.n f.natDegree).2.1 (infArith C.n f.natDegree).2.2.2 _ hμm hμi hci hyi
    (hlen _ hmem) τ₁ ((hroot τ₁).1 h₁)
  have e₂ := oEv_thetaBar R hR (infArith C.n f.natDegree).2.1 (infArith C.n f.natDegree).2.2.2 _ hμm hμi hci hyi
    (hlen _ hmem) τ₂ ((hroot τ₂).1 h₂)
  rw [he] at e₁
  have hrd : Risch.JacK.rd (th τ₁) = Risch.JacK.rd (th τ₂) := e₁.symm.trans e₂
  exact hinj (Multiset.mem_toFinset.2 h₁) (Multiset.mem_toFinset.2 h₂) (hGinj _ (hthG τ₁ h₁) _ (hthG τ₂ h₂) hrd)

end

section RowsInf

variable {L : Type*} [Field L]

/-- `maskV` over a field `L`. -/
def maskVL (e r : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → L) : Fin U.length → L :=
  fun j => if (U.get j).1 % e = r then v j else 0

/-- `bVec_aux_eq_pieceK` over `L` (the same proof). -/
lemma bVecL_aux_eq_pieceK (n e g β M r : ℕ) (he : 0 < e) (hr : r < e) (U : List (ℕ × ℕ))
    (hU : ∀ kl ∈ U, kl.1 < n ∧ e * kl.2 + β * kl.1 ≤ M) (v : Fin U.length → L) :
    (fun m : Fin g => Risch.AlgC.M1.bVecL g (auxU e β M r U)
        (fun j => maskVL e r U v (Fin.cast (auxU_length e β M r U) j)) m) =
      pieceK n e g β M (Risch.AlgC.M1.bVecL n U v) r := by
  funext m
  have hterm : ∀ j : Fin (auxU e β M r U).length,
      (if ((auxU e β M r U).get j).1 = (m : ℕ) then
        C (maskVL e r U v (Fin.cast (auxU_length e β M r U) j)) * X ^ ((auxU e β M r U).get j).2 else 0) =
      (fun i : Fin U.length => if (U.get i).1 % e = r ∧ (U.get i).1 / e = (m : ℕ) then
        C (v i) * X ^ ((M - β * r) / e - β * ((U.get i).1 / e) - (U.get i).2) else 0)
        (Fin.cast (auxU_length e β M r U) j) := by
    intro j
    rw [auxU_get]
    simp only [maskVL, List.get_eq_getElem, Fin.coe_cast]
    split_ifs <;> simp_all
  have hL : Risch.AlgC.M1.bVecL g (auxU e β M r U) (fun j => maskVL e r U v (Fin.cast (auxU_length e β M r U) j)) m =
      ∑ i : Fin U.length, if (U.get i).1 % e = r ∧ (U.get i).1 / e = (m : ℕ) then
        C (v i) * X ^ ((M - β * r) / e - β * ((U.get i).1 / e) - (U.get i).2) else 0 := by
    rw [Risch.AlgC.M1.bVecL, Finset.sum_congr rfl fun j _ => hterm j]
    exact Fintype.sum_equiv (finCongr (auxU_length e β M r U)) _ _ (fun j => rfl)
  rw [hL]
  simp only [pieceK]
  split_ifs with hk
  · rw [Risch.AlgC.M1.bVecL, reflect_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hkn, hw⟩ := hU _ (List.get_mem U i)
    generalize U.get i = kl at hkn hw ⊢
    obtain ⟨k, l⟩ := kl
    simp only at hkn hw ⊢
    by_cases hkr : k = r + e * m
    · have hmod : k % e = r := by rw [hkr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have hdiv : k / e = m := by
        rw [hkr, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hr, zero_add]
      have hle : l + β * m ≤ (M - β * r) / e := by
        rw [Nat.le_div_iff_mul_le he]
        have : (l + β * m) * e = e * l + β * (e * m) := by ring
        rw [hkr, Nat.mul_add] at hw
        omega
      rw [if_pos ⟨hmod, hdiv⟩, if_pos hkr, reflect_C_mul_X_pow, revAt_le (by omega), hdiv]
    · rw [if_neg hkr, reflect_zero]
      rw [if_neg]
      rintro ⟨hmod, hdiv⟩
      apply hkr
      have := Nat.div_add_mod k e
      rw [hdiv, hmod] at this
      omega
  · refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hkn, -⟩ := hU _ (List.get_mem U i)
    generalize U.get i = kl at hkn ⊢
    obtain ⟨k, l⟩ := kl
    simp only at hkn ⊢
    rw [if_neg]
    rintro ⟨hmod, hdiv⟩
    apply hk
    have := Nat.div_add_mod k e
    rw [hdiv, hmod] at this
    omega

/-- The weights of `bVecL` are those of its unknowns. -/
lemma weight_bVecL_le (n e β M : ℕ) (U : List (ℕ × ℕ)) (hU : ∀ kl ∈ U, kl.1 < n ∧ e * kl.2 + β * kl.1 ≤ M)
    (v : Fin U.length → L) (k : Fin n) (hk : Risch.AlgC.M1.bVecL n U v k ≠ 0) :
    e * (Risch.AlgC.M1.bVecL n U v k).natDegree + β * (k : ℕ) ≤ M :=
  (hU _ (mem_of_coeff_bVecL_ne U v k _ (leadingCoeff_ne_zero.2 hk))).2

end RowsInf

section RowsInfK

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

noncomputable local instance zmodAlgRI3 : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

local notation "L" => 𝓀[𝕂]

open Risch.AlgC.M1 (rowsUnram oInv) in
/-- **The order at the reduced points at infinity gives the rows** (the converse of `ordInf_ge_of_rows`; cyclic-specific):
if `ord_{.inr θ̄(t)} b̄ ≥ c − M` at every root `t` of `μ̄`, every piece's masked rows vanish on `b̄`'s coefficients. -/
theorem rows_of_ordInf (n M c : ℕ) (hn2 : 2 ≤ n) (hnL : ((n : ℕ) : L) ≠ 0) (F : Risch.AlgC.M1.PF p) (U : List (ℕ × ℕ))
    (hU : ∀ kl ∈ U, kl.1 < n ∧ (n / Nat.gcd n F.natDegree) * kl.2 + (F.natDegree / Nat.gcd n F.natDegree) * kl.1 ≤ M)
    (v : Fin U.length → L) (wa : PlaceW) (hwα : oRedP p wa.α = 0)
    (hμ : (CPolynomial.toPoly (oRedP p wa.μ)).Monic)
    (hsepμ : ((CPolynomial.toPoly (oRedP p wa.μ)).map (algebraMap (ZMod p) L)).Separable) (hF0 : F ≠ 0)
    (hθg : ∀ t : L, oEv t (oRedP p wa.μ) = 0 → oEv t (oRedP p (lget wa.ys 0)) ^ Nat.gcd n F.natDegree =
      ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L)).leadingCoeff)
    (hord : ∀ t : L, oEv t (oRedP p wa.μ) = 0 →
      ((((c : ℤ) - M) : ℤ) : WithTop ℤ) ≤ ordK3 n ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L))
        (Risch.AlgC.M1.bVecL n U v) (.inr (oEv t (oRedP p (lget wa.ys 0))))) :
    ∀ r < n / Nat.gcd n F.natDegree, ∀ ρ ∈ rowsUnram p (Nat.gcd n F.natDegree) (revPF p F) wa
      (costK (n / Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M c r)
      (auxU (n / Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M r U),
      ∑ j : Fin U.length, algebraMap (ZMod p) L (ρ.getD j.1 0) * maskVL (n / Nat.gcd n F.natDegree) r U v j = 0 := by
  intro r hr ρ hρ
  have hinj : Function.Injective (algebraMap (ZMod p) L) := (algebraMap (ZMod p) L).injective
  set Fm := (CPolynomial.toPoly F).map (algebraMap (ZMod p) L) with hFm
  have hdeg : Fm.natDegree = F.natDegree := by
    rw [hFm, natDegree_map_eq_of_injective hinj, ← CPolynomial.natDegree_toPoly]
  have hFt0 : CPolynomial.toPoly F ≠ 0 := by
    intro h; apply hF0
    exact CPolynomial.toPolyLinearEquiv.injective (by rw [CPolynomial.toPolyLinearEquiv_apply, h]; rfl)
  have hFm0 : Fm ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hFt0
  have hlc : Fm.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hFm0
  have hn0 : n ≠ 0 := by omega
  set g := Nat.gcd n F.natDegree with hgdef
  set e := n / g with hedef
  set β := F.natDegree / g with hβdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heg; exact hn0 heg.symm
  have hgL : ((g : ℕ) : L) ≠ 0 := fun h0 => hnL (by rw [← heg, Nat.cast_mul, h0, mul_zero])
  have hUa : ∀ j : Fin (auxU e β M r U).length, ((auxU e β M r U).get j).1 < g := by
    intro j
    rw [auxU_get]
    have := (hU _ (List.get_mem U (Fin.cast (auxU_length e β M r U) j))).1
    rw [Nat.div_lt_iff_lt_mul he]; rw [← heg] at this; linarith
  have hθne : ∀ t' : L, oEv t' (oRedP p wa.μ) = 0 → oEv t' (oRedP p (lget wa.ys 0)) ≠ 0 := by
    intro t' ht' h0
    have := hθg t' ht'
    rw [h0, zero_pow hg.ne'] at this
    exact hlc this.symm
  have hrev : (CPolynomial.toPoly (revPF p F)).map (algebraMap (ZMod p) L) = Fm.reverse := by
    rw [toPoly_revPF, reverse_map_inj _ hinj]
  have hα : ∀ t : L, oEv t ((oRedP p wa.α).modByMonic (oRedP p wa.μ)) = 0 := by
    intro t
    rw [hwα, oEv_apply]
    have : CPolynomial.toPoly ((0 : Risch.AlgC.M1.PF p).modByMonic (oRedP p wa.μ)) = 0 := by
      rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ ((CPolynomial.monic_toPoly_iff _).mpr hμ),
        CPolynomial.toPoly_zero, Polynomial.zero_modByMonic]
    rw [this, eval₂_zero]
  have hw : ∀ k : Fin n, Risch.AlgC.M1.bVecL n U v k ≠ 0 →
      (n / Nat.gcd n Fm.natDegree) * (Risch.AlgC.M1.bVecL n U v k).natDegree +
        (Fm.natDegree / Nat.gcd n Fm.natDegree) * (k : ℕ) ≤ M := by
    intro k hk; rw [hdeg]; exact weight_bVecL_le n e β M U hU v k hk
  have hpiece : ∀ t : L, oEv t (oRedP p wa.μ) = 0 → ∀ r' : Fin e,
      ((costK e β M c r' : ℤ) : WithTop ℤ) ≤ Risch.G5.ordK g Fm.reverse
        (pieceK n e g β M (Risch.AlgC.M1.bVecL n U v) r') (some (0, oEv t (oRedP p (lget wa.ys 0)))) := by
    intro t ht
    have h1 := pieces_of_ordK3_inr_ge n hnL Fm hFm0 (Risch.AlgC.M1.bVecL n U v) M c hw _
      (by
        show (X ^ Nat.gcd n Fm.natDegree - Polynomial.C Fm.leadingCoeff).IsRoot _
        rw [hdeg, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hθg t ht, sub_self])
      (hord t ht)
    rw [hdeg] at h1
    exact h1
  have hb := bVecL_aux_eq_pieceK n e g β M r he hr U hU v
  have h := Risch.AlgC.M1.unram_rows_of_coeff g hgL (revPF p F) wa (costK e β M c r) (auxU e β M r U) hUa
    (fun j => maskVL e r U v (Fin.cast (auxU_length e β M r U) j)) hμ hsepμ (fun θ hθ => by
      refine ⟨hθne θ hθ, ?_, Risch.AlgC.M1.oInv_spec g hgL _ _ hμ hθne θ hθ, ?_⟩
      · rw [hα, hrev, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
        exact hθg θ hθ
      · intro i hi
        have hge := hpiece θ hθ ⟨r, hr⟩
        simp only [Risch.G5.ordK, ne_eq, hθne θ hθ, not_false_eq_true, ite_true] at hge
        have hle : ((costK e β M c r : ℕ) : ℕ∞) ≤ _ := Risch.G5.le_of_ofENat_ge _ _ hge
        rw [hα, hrev, ← hb] at *
        exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hi) hle)) ρ hρ
  exact (Fintype.sum_equiv (finCongr (auxU_length e β M r U)) _ _ (fun j => rfl)).symm.trans h

end RowsInfK

end Risch.AlgC.M3

import Risch.GC.K.G4a
import Risch.AlgC.M2.RB.PrinKDefs

/-!
# ADR 0058 part B, B3: G4a's principal-divisor soundness with the coordinates in another basis

`prin_sound_mixed`: `prin_sound_of` (GC.K, G4a) with the places read from `SuppFacts` in a basis `B`
and the certificate's coordinates in a second basis `B'` (`BasisFacts C B' mc'`): the readings
`ordFin`/`ordInf` use only the coordinate basis and the witnesses' expansions (`ord_of_ordFin`,
`ord_inf_exact`), the places only `B`'s bridges. For `prinOfK` (M2-S11K), whose body reads `powBK`
while `SuppFacts` quantifies over any `B`. The proof is `prin_sound_of`'s, with the coordinate uses
moved to `B'`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly IsDedekindDomain

section Mixed

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

theorem prin_sound_mixed (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (mD mE : Mults) (pc : PCert K) (hs : SuppFacts S C B mc Bi mci s)
    (B' : OrderBasis K) (mc' : MaxCert K) (hB' : BasisFacts C B' mc')
    (h : checkPrinRest C B' mc' s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B' s pc) := by
  simp only [checkPrinRest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmD, hmE⟩, -⟩, -⟩, -⟩, -⟩, hleq⟩, hfinO⟩, hinfO⟩ := h
  obtain ⟨hBF, hBspan, hBi, hfib, hfi, hπ, -⟩ := id hs
  have hmax := hBF
  obtain ⟨D, hD⟩ := wdiv_exists_of C B mc Bi mci s mD hs hmD
  obtain ⟨E, hE⟩ := wdiv_exists_of C B mc Bi mci s mE hs hmE
  set δ := piPow (s.fins.map (·.π)) pc.aexp with hδdef
  set δ' := piPow (s.fins.map (·.π)) pc.aexp' with hδ'def
  have hδ := toPoly_piPow_ne_zero hmax s.fins hfib pc.aexp
  have hδ' := toPoly_piPow_ne_zero hmax s.fins hfib pc.aexp'
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hδA' : ιA (CPolynomial.toPoly δ') ≠ 0 :=
    fun h0 => hδ' (algebraMap_injective C (h0.trans (map_zero _).symm))
  -- `a · a' = 1`
  set a' := vecL B' C pc.u' / ιA (CPolynomial.toPoly δ')
  have hunit : aElem C B' s pc * a' = 1 := by
    rw [aElem, div_mul_div_comm, vecL_mul_of_leqN hB' hleq, div_self (mul_ne_zero hδA hδA')]
  have ha0 : aElem C B' s pc ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  obtain ⟨-, hl2D, hl3D⟩ := checkMults_spec hmD
  obtain ⟨hl1E, hl2E, hl3E⟩ := checkMults_spec hmE
  obtain ⟨hl1D, -, -⟩ := checkMults_spec hmD
  refine ⟨D, E, hD, hE, ha0, fun p => ?_⟩
  rw [show D p = wdivFun C s mD p from congrFun hD p, show E p = wdivFun C s mE p from congrFun hE p]
  rcases p with v | w
  · by_cases hn : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v.asIdeal
    · obtain ⟨fw, hfw, w, hw, hPl⟩ := hn
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hw
      rw [wdivFun_inl_of C hs hmD k hk i' hi' v hPl, wdivFun_inl_of C hs hmE k hk i' hi' v hPl]
      have hfwk := hfib _ (List.getElem_mem hk)
      obtain ⟨v₀, ε₀, hε₀, -, huniq, hbr⟩ := val_bridge_of C B mc hBF s.fins[k] hfwk ⟨i', hi'⟩
      obtain rfl : v = v₀ := (huniq v).1 hPl
      have pcw := placeCheck_of ((checkFibre_spec hfwk).1 _ (List.getElem_mem hi'))
      have : Fact (Irreducible (CPolynomial.toPoly s.fins[k].places[i'].μ)) :=
        ⟨S.sound _ _ pcw.μIrr⟩
      have hO := hfinO _ (mem_zip3 s.fins mD.fin mE.fin k hk hl1D hl1E [] [])
        _ (mem_zip3 s.fins[k].places _ _ i' hi' (hl2D k hk) (hl2E k hk) 0 0)
      have hord : (ε₀ (aElem C B' s pc)).orderTop = _ :=
        ord_of_ordFin hB' (monic_of_lc pcw.μlc) hε₀ hδ hO
      rw [val_eq_of_bridge (x := Place.val C (.inl v) (aElem C B' s pc))
        (t := (mD.fin.getD k []).getD i' 0 - (mE.fin.getD k []).getD i' 0) (fun j => by rw [hbr, hord])]
      congr 1; ring
    · push Not at hn
      rw [wdivFun_inl_zero C v hn, wdivFun_inl_zero C v hn, sub_zero, WithZero.exp_zero]
      have hv1 := val_piPow_unlisted hmax s.fins hfib pc.aexp v hn
      have hv1' := val_piPow_unlisted hmax s.fins hfib pc.aexp' v hn
      simp only [Place.val] at hv1 hv1' ⊢
      have hx : v.valuation (FF C) (aElem C B' s pc) ≤ 1 := by
        rw [aElem, map_div₀, hv1, div_one]
        exact HeightOneSpectrum.valuation_le_one v (zOC hB' pc.u)
      have hx' : v.valuation (FF C) a' ≤ 1 := by
        rw [map_div₀, hv1', div_one]
        exact HeightOneSpectrum.valuation_le_one v (zOC hB' pc.u')
      exact val_eq_one_of_le hx hx' (by rw [← map_mul, hunit, map_one])
  · obtain ⟨i', hi', hPl⟩ := inf_listed_of C hs w
    rw [wdivFun_inr_of C hs hmD i' hi' w hPl, wdivFun_inr_of C hs hmE i' hi' w hPl]
    obtain ⟨w₀, ε₀, hε₀, -, huniq, hbr⟩ := val_bridge_inf_of C Bi mci hBi s.inf hπ hfi ⟨i', hi'⟩
    obtain rfl : w = w₀ := (huniq w).1 hPl
    have pcw : PlaceCheck S C.atInf Bi pXK s.inf.places[i'] := by
      have := placeCheck_of ((checkFibre_spec hfi).1 _ (List.getElem_mem hi')); rwa [hπ] at this
    have : Fact (Irreducible (CPolynomial.toPoly s.inf.places[i'].μ)) :=
      ⟨S.sound _ _ pcw.μIrr⟩
    have hO := hinfO _ (mem_zip3 s.inf.places mD.inf mE.inf i' hi' hl3D hl3E 0 0)
    -- unfold `ordInf`
    unfold ordInf at hO
    generalize hic : infCoords C B' (pc.u.map fun c => [c]) δ [0] = SA at hO
    obtain ⟨S, As⟩ := SA
    simp only at hO
    split_ifs at hO with hk
    rw [Option.some_inj] at hO
    set Q := δ * denExcept B' C.n C.n
    have hQ : CPolynomial.toPoly Q ≠ 0 := by
      rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hB')
    have hn0 : 0 < C.n := by have := (hB'.order).valid.2; omega
    have hid := phiInf_basis C hB' (pc.u.map fun c => [c]) δ hδ [0] 0 hn0
    rw [hic] at hid
    simp only [List.getD_cons_zero, zpow_zero, one_mul, vecL_colN_single] at hid
    have hord := ord_inf_exact (monic_of_lc pcw.μlc) hε₀ pcw (aElem C B' s pc) S (As.getD 0 [])
      _ (coeff_zero_recip Q hQ) hid hk
    rw [hO] at hord
    rw [val_eq_of_bridge (x := Place.val C (.inr w) (aElem C B' s pc)) (t := mD.inf.getD i' 0 - mE.inf.getD i' 0)
      (fun j => by rw [hbr, hord])]
    congr 1; ring

end Mixed

end Risch.GC.K

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- `prinOfK` answers only certificates passing its self-check. -/
lemma prinOfK_check (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (pc : PCert K)
    (h : prinOfK C s m = some pc) :
    Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowK C) s m (zeroOnK s) pc = true := by
  unfold prinOfK at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split_ifs at h with hc
  rw [Option.some_inj] at h
  subst h
  exact hc

lemma wdivFun_zeroOnK (C : Curve K) [Fact (Irreducible C.toPolyK)] (s : Risch.GC.K.WSuppK K W) :
    Risch.GC.K.wdivFun C s (zeroOnK s) = 0 := by
  funext P
  cases P with
  | inl v =>
    simp only [Risch.GC.K.wdivFun, Pi.zero_apply]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨fm, hfm, hwk'⟩ := List.mem_flatMap.1 hwk
    obtain ⟨fw, -, hfw⟩ := List.mem_map.1 (List.of_mem_zip hfm).2
    have := (List.of_mem_zip hwk').2
    rw [← hfw] at this
    obtain ⟨-, -, h0⟩ := List.mem_map.1 this
    rw [← h0]; simp
  | inr w =>
    simp only [Risch.GC.K.wdivFun, Pi.zero_apply]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, -, h0⟩ := List.mem_map.1 (List.of_mem_zip hwk).2
    rw [← h0]; simp

/-- **M2-S11K, soundness** (the first conjunct), from any `SuppFacts` and `prinOfK`'s basis facts. -/
theorem prinOfK_sound {S : IrrCertSystem K W} (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (hB' : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C)) (m : Mults) (pc : PCert K)
    (h : prinOfK C s m = some pc) :
    ∃ a : FF C, a ≠ 0 ∧ ∀ Q, Risch.GC.K.Place.val C Q a = WithZero.exp (-(Risch.GC.K.wdivFun C s m Q)) := by
  obtain ⟨D, E, hD, hE, ha0, hval⟩ := Risch.GC.K.prin_sound_mixed C B mc Bi mci s m (zeroOnK s) pc hs
    (powBK C.n) (mcPowK C) hB' (prinOfK_check C s m pc h)
  refine ⟨_, ha0, fun Q => ?_⟩
  rw [hval Q, congrFun hD Q, congrFun hE Q, wdivFun_zeroOnK]
  simp

end Risch.AlgC.M2

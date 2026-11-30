import Risch.G5.K.DivSheet
import Risch.GC.K.G4b

/-!
# K0-3: ADR 0038 P4 part 1 over `K`: `X = E − d·A` as a divisor

`main`'s `G5.XMults` over `K` (port5.py; no map, no reading): `wdivFun_xMults_ofK`: on a checked support, lowering `A`'s multiplicity by `d` (`xMults`) subtracts
`d·[v_A]` from the witnessed divisor (ADR 0029's `wdivFun_subA_fin` with `d` for `1`). `main`'s
`wdivFun_xMults` (the `checkSupp` form) is not reached by scope (a) and is not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} (D : DegOnePrimeSystem K)

open Polynomial IsDedekindDomain CompPoly

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
  {mci : MaxCert K} {s : (WSuppK K W)}

lemma checkMults_xMultsK {E : Mults} (hE : Risch.GC.K.checkMults s E = true) (A : ℕ × ℕ) (d : ℤ) :
    Risch.GC.K.checkMults s (xMults E A d) = true := by
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, xMults] at hE ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hE
  refine ⟨⟨by rw [List.length_modify]; exact h1, fun x hx => ?_⟩, h3⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hj1 : j < s.fins.length := by simp at hj; omega
  have hj2 : j < E.fin.length := by omega
  have := h2 (s.fins[j], E.fin[j]) (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp [List.getElem_zip]⟩)
  simp only [List.getElem_zip, List.getElem_modify]
  split_ifs <;> simp_all

/-- **`Risch.GC.K.wdivFun (E − d·A) = Risch.GC.K.wdivFun E − d·[v_A]`.** -/
lemma wdivFun_xMults_ofK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) {E : Mults} (hE : Risch.GC.K.checkMults s E = true)
    (A : ℕ × ℕ) (hk : A.1 < s.fins.length) (hi : A.2 < s.fins[A.1].places.length) (d : ℤ)
    (v₀ : HeightOneSpectrum (Risch.GC.K.OC C)) (hv₀ : Risch.GC.K.PlaceIs C s.fins[A.1].places[A.2] v₀.asIdeal) (q : Risch.GC.K.Place C) :
    Risch.GC.K.wdivFun C s (xMults E A d) q = Risch.GC.K.wdivFun C s E q - d * Finsupp.single (.inl v₀ : Risch.GC.K.Place C) 1 q := by
  classical
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hfib := hs.fibs
  have hdist := hs.dist
  have hmax := hB_basis
  obtain ⟨hl1, hl2, -⟩ := Risch.GC.K.checkMults_spec hE
  have hE' := checkMults_xMultsK hE A d
  have hfin : (xMults E A d).fin = E.fin.modify A.1 (·.modify A.2 (· - d)) := rfl
  have hinf : (xMults E A d).inf = E.inf := rfl
  cases q with
  | inr w =>
    obtain ⟨i', hi', hPl⟩ := Risch.GC.K.inf_listed_of C hs w
    rw [Risch.GC.K.wdivFun_inr_of C hs hE' i' hi' w hPl, Risch.GC.K.wdivFun_inr_of C hs hE i' hi' w hPl, hinf,
      Finsupp.single_apply, if_neg (by simp)]
    ring
  | inl v =>
    by_cases hn : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal
    · obtain ⟨fw, hfw, w, hw, hPl⟩ := hn
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hw
      rw [Risch.GC.K.wdivFun_inl_of C hs hE' k hk' i' hi' v hPl, Risch.GC.K.wdivFun_inl_of C hs hE k hk' i' hi' v hPl, hfin,
        Risch.GC.K.getD_modify _ _ _ _ _ (by omega)]
      have hiff : v₀ = v ↔ A.1 = k ∧ A.2 = i' := by
        constructor
        · rintro rfl
          by_contra hne
          haveI := v₀.isPrime
          by_cases hkk : A.1 = k
          · subst hkk
            have hii : (⟨A.2, hi⟩ : Fin s.fins[A.1].places.length) ≠ ⟨i', hi'⟩ :=
              fun h => hne ⟨rfl, Fin.mk.inj_iff.1 h⟩
            exact Risch.GC.K.placeIs_inj hmax _ (hfib _ (List.getElem_mem hk)) hii hv₀ hPl
          · have hne' : s.fins[A.1].π ≠ s.fins[k].π := by
              have := hdist A.1 k hk hk' hkk
              simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] using this
            exact Risch.GC.K.placeIs_disjoint (hfib _ (List.getElem_mem hk)) (hfib _ (List.getElem_mem hk')) hne'
              (List.getElem_mem hi) (List.getElem_mem hi') hv₀ hPl
        · rintro ⟨rfl, rfl⟩
          obtain ⟨vc, -, -, -, huniq, -, -⟩ := Risch.GC.K.fibre_place B mc hmax s.fins[A.1]
            (hfib _ (List.getElem_mem hk)) ⟨A.2, hi⟩
          exact ((huniq v₀).1 hv₀).trans ((huniq v).1 hPl).symm
      rw [Finsupp.single_apply]
      have hlen : i' < (E.fin.getD k []).length := by rw [hl2 k hk']; exact hi'
      by_cases hk2 : A.1 = k
      · rw [if_pos hk2, Risch.GC.K.getD_modify _ _ _ _ _ hlen]
        by_cases hi2 : A.2 = i'
        · rw [if_pos hi2, if_pos (Sum.inl_injective.eq_iff.2 (hiff.2 ⟨hk2, hi2⟩)), mul_one]
        · rw [if_neg hi2, if_neg (fun h => hi2 (hiff.1 (Sum.inl_injective h)).2), mul_zero, sub_zero]
      · rw [if_neg hk2, if_neg (fun h => hk2 (hiff.1 (Sum.inl_injective h)).1), mul_zero, sub_zero]
    · push Not at hn
      rw [Risch.GC.K.wdivFun_inl_zero C v hn, Risch.GC.K.wdivFun_inl_zero C v hn, Finsupp.single_apply, if_neg]
      · ring
      · intro h
        obtain rfl := Sum.inl_injective h
        exact hn _ (List.getElem_mem hk) _ (List.getElem_mem hi) hv₀

end Risch.G5.K

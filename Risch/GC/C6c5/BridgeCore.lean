import Risch.GC.C6c5.BridgeOnes

/-!
# ADR 0065 C6c-5, S8′ chain P5: the core identity `red′(divBCK D)(Q′) = red(D)(Q̄)`

Internal, unsigned. Write `ρ_P(Q′) := red′(divBCK [P])(Q′)` (so `red′(divBCK E)(Q′) = Σ_P E(P)·ρ_P(Q′)`,
`redDiv_divBCK`) and `r_P(Q̄) := redPlaceK (R′∘ι) P Q̄`. For `Q′`, `Q̄` over the same place `Q` of `C₀`:
* `ident_poly`, `ident_xInf`: the π-identity and the identity at infinity read at both levels,
  `Σ_P E(P)·ρ_P(Q′) = Σ_P E(P)·r_P(Q̄)` for `E = div f` (`f` integral, `f̄ ≠ 0`) and `E = x∞`;
* `eq_one_of_sum`: such an identity with all other terms vanishing gives `ρ_P(Q′) = 1` where `r_P(Q̄) = 1`;
* **`redDiv_divBCK_eq`** (P5): `ρ_P(Q′) = r_P(Q̄)` at every `P` with `D(P) ≠ 0`, by [K1], (a), and the identities.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c5

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.AlgC.M2 (LiesOverK RelMapK divBCK)
open Risch.GC.C6 (RedData)
open Risch.GC.C6c.Ord (redSuppC redAll redGateC irrZp RelMap0)
open Risch.GC.C6c.Srch (comapF comapF_realizes)
open Risch.GC.C5c (Kbar divOf xInf eInf)
open Risch.GC.C5c.OverK (redCurveK redDivK redPlaceK redK IntP)
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

/-- Two sums against `E` that agree, with every term but `P`'s vanishing, and `h P = 1`: `g P = 1`. -/
lemma eq_one_of_sum {α : Type*} (E : α →₀ ℤ) (g h : α → ℤ) (P : α) (hE : 0 < E P)
    (hsum : (E.sum fun P m => m * g P) = E.sum fun P m => m * h P) (hh : h P = 1)
    (hoh : ∀ P0, P0 ≠ P → E P0 ≠ 0 → h P0 = 0) (hog : ∀ P0, P0 ≠ P → E P0 ≠ 0 → g P0 = 0) : g P = 1 := by
  rw [Finsupp.sum_eq_single P (fun P0 h0 hne => by rw [hog P0 hne h0, mul_zero]) (fun _ => zero_mul _),
    Finsupp.sum_eq_single P (fun P0 h0 hne => by rw [hoh P0 hne h0, mul_zero]) (fun _ => zero_mul _),
    hh, mul_one] at hsum
  exact (mul_eq_left₀ hE.ne').1 hsum

/-! ## The counting, abstractly (places `α ⊕ β`: finite, infinite) -/

section Count

variable {α β : Type*} (g h : α ⊕ β → ℤ) (D D1 : α ⊕ β →₀ ℤ)

/-- [K1] read termwise: a value `≤ 1`, and at most one support place with value `≥ 1`. -/
lemma K1_terms (hD1c : ∀ P, D1 P = 0 ∨ D1 P = 1) (hnn : ∀ P, 0 ≤ h P)
    (hK1 : (D1.sum fun P m => m * h P) ≤ 1) :
    (∀ P, D1 P = 1 → h P ≤ 1) ∧ ∀ P P0, P ≠ P0 → D1 P = 1 → D1 P0 = 1 → 1 ≤ h P → h P0 = 0 := by
  classical
  have hterm : ∀ x ∈ D1.support, 0 ≤ D1 x * h x := fun x _ => by
    rcases hD1c x with h0 | h0 <;> rw [h0]
    · simp
    · rw [one_mul]; exact hnn x
  refine ⟨fun P hP => ?_, fun P P0 hne hP hP0 h1 => ?_⟩
  · have hmem : P ∈ D1.support := by rw [Finsupp.mem_support_iff, hP]; exact one_ne_zero
    have := Finset.single_le_sum hterm hmem
    rw [hP, one_mul] at this
    exact this.trans hK1
  · have hmem : P ∈ D1.support := by rw [Finsupp.mem_support_iff, hP]; exact one_ne_zero
    have hmem0 : P0 ∈ D1.support := by rw [Finsupp.mem_support_iff, hP0]; exact one_ne_zero
    have hsub : ({P, P0} : Finset (α ⊕ β)) ⊆ D1.support := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hterm x hx
    rw [Finset.sum_pair hne, hP, hP0, one_mul, one_mul] at this
    have h2 := this.trans hK1
    have := hnn P0
    omega

/-- **The core, finite case.** -/
lemma core_fin (hV : ∀ w, g (.inr w) = 0 ∧ h (.inr w) = 0)
    (hZ : ∀ v, D1 (.inl v) = 1 → h (.inl v) = 0 → g (.inl v) = 0)
    (hK1a : ∀ P, D1 P = 1 → h P ≤ 1) (hK1b : ∀ P P0, P ≠ P0 → D1 P = 1 → D1 P0 = 1 → 1 ≤ h P → h P0 = 0)
    (hnn : ∀ P, 0 ≤ h P) (hn1 : ∀ P, D P ≠ 0 → D1 P = 1)
    (hfib : ∀ v, D (.inl v) ≠ 0 → ∃ E : α ⊕ β →₀ ℤ, 0 < E (.inl v) ∧ (∀ v0, E (.inl v0) ≠ 0 → D1 (.inl v0) = 1) ∧
      ((E.sum fun P m => m * g P) = E.sum fun P m => m * h P))
    (P : α ⊕ β) (hP : D P ≠ 0) : g P = h P := by
  rcases P with v | w
  · have hD1v := hn1 _ hP
    by_cases h0 : h (.inl v) = 0
    · rw [hZ v hD1v h0, h0]
    have h1 : h (.inl v) = 1 := le_antisymm (hK1a _ hD1v) (by have := hnn (.inl v); omega)
    obtain ⟨E, hpos, hE1, hsum⟩ := hfib v hP
    have hoh : ∀ P0, P0 ≠ .inl v → E P0 ≠ 0 → h P0 = 0 := by
      rintro (v0 | w0) hne hE0
      · exact hK1b (.inl v) (.inl v0) hne.symm hD1v (hE1 v0 hE0) h1.ge
      · exact (hV w0).2
    rw [h1]
    refine eq_one_of_sum E g h (.inl v) hpos hsum h1 hoh fun P0 hne hE0 => ?_
    rcases P0 with v0 | w0
    · exact hZ v0 (hE1 v0 hE0) (hoh _ hne hE0)
    · exact (hV w0).1
  · rw [(hV w).1, (hV w).2]

/-- **The core, infinite case.** -/
lemma core_inf (hV : ∀ v, D (.inl v) ≠ 0 → g (.inl v) = 0 ∧ h (.inl v) = 0)
    (hZ : ∀ w, h (.inr w) = 0 → g (.inr w) = 0)
    (hK1a : ∀ P, D1 P = 1 → h P ≤ 1) (hK1b : ∀ P P0, P ≠ P0 → D1 P = 1 → D1 P0 = 1 → 1 ≤ h P → h P0 = 0)
    (hnn : ∀ P, 0 ≤ h P) (hn3 : ∀ w, D1 (.inr w) = 1) (X : α ⊕ β →₀ ℤ) (hXl : ∀ v, X (.inl v) = 0)
    (hXr : ∀ w, 0 < X (.inr w)) (hsum : (X.sum fun P m => m * g P) = X.sum fun P m => m * h P)
    (P : α ⊕ β) (hP : D P ≠ 0) : g P = h P := by
  rcases P with v | w
  · rw [(hV v hP).1, (hV v hP).2]
  · by_cases h0 : h (.inr w) = 0
    · rw [hZ w h0, h0]
    have h1 : h (.inr w) = 1 := le_antisymm (hK1a _ (hn3 w)) (by have := hnn (.inr w); omega)
    have hoh : ∀ P0, P0 ≠ .inr w → X P0 ≠ 0 → h P0 = 0 := by
      rintro (v0 | w0) hne hX0
      · exact absurd (hXl v0) hX0
      · exact hK1b (.inr w) (.inr w0) hne.symm (hn3 w) (hn3 w0) h1.ge
    rw [h1]
    refine eq_one_of_sum X g h (.inr w) (hXr w) hsum h1 hoh fun P0 hne hX0 => ?_
    rcases P0 with v0 | w0
    · exact absurd (hXl v0) hX0
    · exact hZ w0 (hoh _ hne hX0)

end Count

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

section Ident

variable (ι : K →+* K') (R : Risch.GC.K.DegOnePrime K') [Fact R.p.Prime] {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ)
  (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
  [Fact (Irreducible (CM.mapC ι C).toPolyK)] [Algebra.IsSeparable (RatFunc K') (FF (CM.mapC ι C))]
  {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
  [Fact (Irreducible (redCurveK (comapF ι R) C).toPolyK)]
  [Algebra.IsSeparable (RatFunc (Kbar (comapF ι R).p)) (FF (redCurveK (comapF ι R) C))]
  [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
  [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]

include hR in
/-- **The π-identity at both levels.** -/
theorem ident_poly (hK' : Algebra.IsAlgebraic ℚ K') (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK (comapF ι R) C B mc Bi mci δ = true)
    (ιF0 : FF C0 →+* FF (redCurveK (comapF ι R) C))
    (hι0 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK (comapF ι R) C) ιF0)
    (ιF1 : FF C0 →+* FF (redCurveK R (CM.mapC ι C)))
    (hι1 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF1)
    (Q : Risch.GC.K.Place C0) (Qb : Risch.GC.K.Place (redCurveK (comapF ι R) C))
    (Q' : Risch.GC.K.Place (redCurveK R (CM.mapC ι C)))
    (hvb : ∀ z, Risch.GC.K.Place.val _ Qb (ιF0 z) = Risch.GC.K.Place.val C0 Q z)
    (hv' : ∀ z, Risch.GC.K.Place.val _ Q' (ιF1 z) = Risch.GC.K.Place.val C0 Q z)
    {f : K[X]} (hfI : IntP (comapF_realizes ι R σ hR) f) (hf : f ≠ 0) (hr : redK (comapF ι R) f ≠ 0) :
    ((divOf C (algebraMap K[X] (FF C) f) (Risch.GC.C5c.algebraMap_poly_ne_zero hf)).sum fun P m =>
        m * redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) (Finsupp.single P 1)) Q') =
      (divOf C (algebraMap K[X] (FF C) f) (Risch.GC.C5c.algebraMap_poly_ne_zero hf)).sum fun P m =>
        m * redPlaceK (comapF ι R) C B Bi P Qb := by
  have hR0 := comapF_realizes ι R σ hR
  have hA' : AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ = true := by
    rw [Risch.GC.AC.checkAccept_map]; exact hA
  have hg' : Risch.GC.C6.goodRedCK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ =
      true := by rw [← goodRedCK_comapF]; exact hg
  have hf' : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).2 hf
  have hr' : redK R (f.map ι) ≠ 0 := by rw [redK_map]; exact hr
  rw [← redDiv_divBCK ι C (CM.mapC ι C) R (CM.mapB ι B) (CM.mapB ι Bi), ← divOf_map_eq_divBCK ι C hK' hf hf',
    Risch.GC.C5c.OverK.redDiv_divOf_poly hR hA' hg' (IntP_map ι R hR hfI) hf' hr',
    ← Risch.GC.C5c.OverK.redDiv_apply, Risch.GC.C5c.OverK.redDiv_divOf_poly hR0 hA hg hfI hf hr]
  set f0 : (ZMod R.p)[X] := Risch.GC.C6.rPoly (RedData.ofPrime (comapF ι R) hR0) f with hf0
  have e0 : redK (comapF ι R) f = f0.map (algebraMap (ZMod R.p) (Kbar R.p)) := Risch.GC.C5c.OverK.resKbar_eq hR0 f
  have hf00 : f0 ≠ 0 := fun h => hr (by rw [e0, h, Polynomial.map_zero]; rfl)
  have h0 : algebraMap (ZMod R.p)[X] (FF C0) f0 ≠ 0 := Risch.GC.C5c.algebraMap_poly_ne_zero hf00
  have hm0 : f0.map (algebraMap (ZMod R.p) (Kbar R.p)) ≠ 0 := by rw [← e0]; exact hr
  have h1 : algebraMap (Kbar R.p)[X] (FF (redCurveK R (CM.mapC ι C))) (f0.map (algebraMap (ZMod R.p) (Kbar R.p))) ≠
      0 := Risch.GC.C5c.algebraMap_poly_ne_zero hm0
  rw [divOf_congr (congrArg (algebraMap _ _) ((redK_map ι R f).trans e0)) _ h1,
    Risch.GC.C6c3b.divOf_map_eq R C0 _ ιF1 hι1 Q' Q hv' f0 h0 h1]
  haveI : Fact (Irreducible (show Curve (ZMod (comapF ι R).p) from C0).toPolyK) := ‹Fact (Irreducible C0.toPolyK)›
  haveI : Algebra.IsSeparable (RatFunc (ZMod (comapF ι R).p)) (FF (show Curve (ZMod (comapF ι R).p) from C0)) :=
    ‹Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)›
  have e0' : redK (comapF ι R) f = (Risch.GC.C6.rPoly (RedData.ofPrime (comapF ι R) hR0) f).map
      (algebraMap (ZMod (comapF ι R).p) (Kbar (comapF ι R).p)) := Risch.GC.C5c.OverK.resKbar_eq hR0 f
  have hm0' : (Risch.GC.C6.rPoly (RedData.ofPrime (comapF ι R) hR0) f).map
      (algebraMap (ZMod (comapF ι R).p) (Kbar (comapF ι R).p)) ≠ 0 := by rw [← e0']; exact hr
  have h2 := Risch.GC.C5c.algebraMap_poly_ne_zero (C := redCurveK (comapF ι R) C) hm0'
  rw [divOf_congr (congrArg (algebraMap _ _) e0') _ h2,
    Risch.GC.C6c3b.divOf_map_eq (comapF ι R) C0 _ ιF0 hι0 Qb Q hvb
      (Risch.GC.C6.rPoly (RedData.ofPrime (comapF ι R) hR0) f) h0 h2]
  rfl

include hR in
/-- **The identity at infinity at both levels.** -/
theorem ident_xInf (hK' : Algebra.IsAlgebraic ℚ K') (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK (comapF ι R) C B mc Bi mci δ = true)
    (ιF0 : FF C0 →+* FF (redCurveK (comapF ι R) C))
    (hι0 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK (comapF ι R) C) ιF0)
    (ιF1 : FF C0 →+* FF (redCurveK R (CM.mapC ι C)))
    (hι1 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF1)
    (Q : Risch.GC.K.Place C0) (Qb : Risch.GC.K.Place (redCurveK (comapF ι R) C))
    (Q' : Risch.GC.K.Place (redCurveK R (CM.mapC ι C)))
    (hvb : ∀ z, Risch.GC.K.Place.val _ Qb (ιF0 z) = Risch.GC.K.Place.val C0 Q z)
    (hv' : ∀ z, Risch.GC.K.Place.val _ Q' (ιF1 z) = Risch.GC.K.Place.val C0 Q z) :
    ((xInf C).sum fun P m =>
        m * redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) (Finsupp.single P 1)) Q') =
      (xInf C).sum fun P m => m * redPlaceK (comapF ι R) C B Bi P Qb := by
  have hR0 := comapF_realizes ι R σ hR
  have hA' : AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ = true := by
    rw [Risch.GC.AC.checkAccept_map]; exact hA
  have hg' : Risch.GC.C6.goodRedCK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ =
      true := by rw [← goodRedCK_comapF]; exact hg
  rw [← redDiv_divBCK ι C (CM.mapC ι C) R (CM.mapB ι B) (CM.mapB ι Bi), ← xInf_map_eq_divBCK ι C hK',
    Risch.GC.C5c.OverK.redDiv_xInf hR hA' hg', ← Risch.GC.C5c.OverK.redDiv_apply,
    Risch.GC.C5c.OverK.redDiv_xInf hR0 hA hg]
  haveI : Fact (Irreducible (show Curve (ZMod (comapF ι R).p) from C0).toPolyK) := ‹Fact (Irreducible C0.toPolyK)›
  haveI : Algebra.IsSeparable (RatFunc (ZMod (comapF ι R).p)) (FF (show Curve (ZMod (comapF ι R).p) from C0)) :=
    ‹Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)›
  rcases Q with q | q <;> rcases Qb with qb | qb <;> rcases Q' with q' | q'
  · rw [Risch.GC.C5c.xInf_inl, Risch.GC.C5c.xInf_inl]
  · exact absurd hv' (Risch.GC.C6c3b.not_val_inr_inl R C0 _ ιF1 hι1 q' q)
  · exact absurd hvb (Risch.GC.C6c3b.not_val_inr_inl (comapF ι R) C0 _ ιF0 hι0 qb q)
  · exact absurd hvb (Risch.GC.C6c3b.not_val_inr_inl (comapF ι R) C0 _ ιF0 hι0 qb q)
  · exact absurd hvb (Risch.GC.C6c3b.not_val_inl_inr (comapF ι R) C0 _ ιF0 hι0 qb q)
  · exact absurd hvb (Risch.GC.C6c3b.not_val_inl_inr (comapF ι R) C0 _ ιF0 hι0 qb q)
  · exact absurd hv' (Risch.GC.C6c3b.not_val_inl_inr R C0 _ ιF1 hι1 q' q)
  · rw [Risch.GC.C5c.xInf_inr, Risch.GC.C5c.xInf_inr, Risch.GC.C6c3b.eInf_eq_of_val hι1 hv',
      Risch.GC.C6c3b.eInf_eq_of_val (ι := algebraMap (ZMod (comapF ι R).p) (Kbar (comapF ι R).p)) hι0 hvb]
    rfl

end Ident

section Core

open Risch.GC.K (DegOnePrime)

/-- **Core.** Behind the gate at `R' ∘ ι`, for `Q̄`, `Q'` over the same place `Q` of `C₀`:
`redDivK_{R'}(divBCK D)(Q') = redDivK_{R'∘ι}(D)(Q̄)`. Proof: `redDivK_{R'}(divBCK D)(Q') = Σ_P D(P)·ρ_P(Q')`,
`ρ_P = Σ_{P'|P} e(P'|P)·r'_{P'}` (`divBCK_spec`, `finite_liesOverK`). By [K1] at most one support place `P₀` has
`r_{P₀}(Q̄) ≥ 1`, and then `= 1`; (a) gives `ρ_P(Q') = 0` wherever `r_P(Q̄) = 0`. For `P₀` finite over the fibre `π`:
`redDiv_divOf_poly` at `R'` for `ι π` (P1b, P2) and at `R'∘ι` for `π`, both read at `Q` by `divOf_map_eq`, give
`ord_{P₀}(π)·ρ_{P₀}(Q') = ord_Q(π̄) = ord_{P₀}(π)` (fibre completeness: every zero of `π` is a support place), so
`ρ_{P₀}(Q') = 1`. For `P₀` infinite, the same with `redDiv_xInf` and `eInf_eq_of_val`. No disjointness of the
`P' | P₀` is used: it follows. -/
theorem redDiv_divBCK_eq (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (R : DegOnePrime K') [Fact R.p.Prime] {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] [Algebra.IsSeparable (RatFunc K') (FF (CM.mapC ι C))]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hgate : redGateC (comapF ι R) C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    (hC0 : Risch.GC.C6.redCK (comapF ι R) C = some C0)
    [Fact (Irreducible (redCurveK (comapF ι R) C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar (comapF ι R).p)) (FF (redCurveK (comapF ι R) C))]
    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]
    (ιF0 : FF C0 →+* FF (redCurveK (comapF ι R) C))
    (hι0 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK (comapF ι R) C) ιF0)
    (ιF1 : FF C0 →+* FF (redCurveK R (CM.mapC ι C)))
    (hι1 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF1)
    (Q : Risch.GC.K.Place C0) (Qb : Risch.GC.K.Place (redCurveK (comapF ι R) C))
    (Q' : Risch.GC.K.Place (redCurveK R (CM.mapC ι C)))
    (hvb : ∀ z, Risch.GC.K.Place.val _ Qb (ιF0 z) = Risch.GC.K.Place.val C0 Q z)
    (hv' : ∀ z, Risch.GC.K.Place.val _ Q' (ιF1 z) = Risch.GC.K.Place.val C0 Q z)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D) Q' =
      redDivK (comapF ι R) C B Bi D Qb := by
  classical
  have hK' : Algebra.IsAlgebraic ℚ K' := Algebra.IsAlgebraic.of_finite ℚ K'
  have hR0 := comapF_realizes ι R σ hR
  -- the gate's facts at `R′ ∘ ι`
  obtain ⟨⟨C0', B0, mc0, Bi0, mci0, Bs0, mcs0⟩, hred⟩ :=
    Option.isSome_iff_exists.1 (Risch.GC.C6c.Ord.redAll_isSome_of_gate (comapF ι R) hgate)
  obtain ⟨-, hg, hint, -, -, hcs, -, -⟩ := Risch.GC.C6c.Ord.gate_parts (comapF ι R) hgate hred
  obtain ⟨hC0', hB0, hmc0, hBi0, hmci0, -, -⟩ := Risch.GC.C6c.Ord.redAll_eq_some (comapF ι R) hred
  obtain rfl : C0 = C0' := Option.some.inj (hC0.symm.trans hC0')
  have hmax0 : Risch.GC.K.BasisFacts C0 B0 mc0 := (Risch.GC.K.checkSupp_facts (S := irrZp R.p) (C := C0) hcs).fin
  have hmax0i : Risch.GC.K.BasisFacts C0.atInf Bi0 mci0 := by
    have hg' := hg
    unfold Risch.GC.C6.goodRedCK at hg'
    rw [hC0, hB0, hmc0, hBi0, hmci0] at hg'
    exact Risch.GC.K.checkMaxAt_basis (Risch.GC.C5c.accept_checkMaxAt_inf hg')
  have hE : C0.infExp = C.infExp := Risch.GC.C6c3b.infExp_red_eq (comapF ι R) hR0 hA hg hC0
  obtain ⟨hint1, -⟩ := Risch.GC.C6c3b.int_of_intSuppC (comapF ι R) hint
  have hA' : AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ = true := by
    rw [Risch.GC.AC.checkAccept_map]; exact hA
  have hg' : Risch.GC.C6.goodRedCK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ =
      true := by rw [← goodRedCK_comapF]; exact hg
  -- [K1] and the support's places
  obtain ⟨D1, hD1, hK1⟩ := K1_ones (comapF ι R) hR0 S C hA s hs m hm hgate
  obtain ⟨hn1, hn2, hn3⟩ := ones_named S C s hs m hm D D1 hD hD1
  have hD1c : ∀ P, D1 P = 0 ∨ D1 P = 1 := fun P => by rw [hD1]; exact wdivFun_ones_cases hs hm P
  have hnn : ∀ P, 0 ≤ redPlaceK (comapF ι R) C B Bi P Qb := fun P =>
    Risch.GC.C5c.OverK.redPlace_nonneg P Qb
  have hK1s := hK1 Qb
  rw [Risch.GC.C5c.OverK.redDiv_apply] at hK1s
  obtain ⟨hK1a, hK1b⟩ := K1_terms (fun P => redPlaceK (comapF ι R) C B Bi P Qb) D1 hD1c hnn hK1s
  -- a listed finite place: its fibre's facts
  have hnamed : ∀ v, D (.inl v) ≠ 0 → ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal := by
    intro v hDv
    by_contra hno
    push Not at hno
    exact hDv (by rw [hD]; exact Risch.GC.K.wdivFun_inl_zero C v hno)
  have hnamed1 : ∀ v, D1 (.inl v) = 1 → ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal := by
    intro v h1
    by_contra hno
    push Not at hno
    have := Risch.GC.K.wdivFun_inl_zero (m := onesOf m) C v hno
    rw [← hD1, h1] at this
    exact one_ne_zero this
  have hfibf : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      IntP hR0 (tp fw.π) ∧ tp fw.π ≠ 0 ∧ redK (comapF ι R) (tp fw.π) ≠ 0 ∧
        (redK (comapF ι R) (tp fw.π)).natDegree = (tp fw.π).natDegree := by
    intro fw hfw w hwm
    have hw := (Risch.GC.K.checkFibre_spec (hs.fibs fw hfw)).1 w hwm
    obtain ⟨hπI, hπ0, hrc, hred', hr0⟩ := Risch.GC.C6c3b.fibre_red_facts (comapF ι R) hR0 hw (hint1 fw hfw).1
    obtain ⟨hπlc, -, -, -, -⟩ := Risch.GC.C6c.Gate.GateD.placeFacts hw
    have hπP := (Risch.GC.C6c.Gate.intP_iff (comapF ι R) hR0 _).1 (hint1 fw hfw).1
    obtain ⟨-, hπd⟩ := Risch.GC.C6c.Gate.GateD.red_monic (comapF ι R) hR0 hπP hπlc
    refine ⟨hπI, hπ0, hr0, ?_⟩
    rw [hred', Polynomial.natDegree_map_eq_of_injective
      (algebraMap (ZMod (comapF ι R).p) (Kbar (comapF ι R).p)).injective, ← hrc,
      ← Risch.GC.C6c.Gate.redP0_eq (comapF ι R) hR0 hπP, ← CPolynomial.natDegree_toPoly,
      ← CPolynomial.natDegree_toPoly, hπd]
  -- `redIdealK P ≠ ⊥` at the support's places
  have hne_fin : ∀ v, D1 (.inl v) = 1 → Risch.GC.C5c.OverK.redIdealK (comapF ι R) C B (.inl v) ≠ ⊥ := by
    intro v h1
    obtain ⟨fw, hfw, w, hwm, hPw⟩ := hnamed1 v h1
    have hw := (Risch.GC.K.checkFibre_spec (hs.fibs fw hfw)).1 w hwm
    obtain ⟨hπI, hπ0, hr0, -⟩ := hfibf fw hfw w hwm
    have hvan : v.valuation (FF C) (algebraMap K[X] (FF C) (tp fw.π)) < 1 := by
      have := Risch.GC.K.pi_mem_of_placeIs hw hPw
      rw [IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C)]
      exact (v.valuation_lt_one_iff_mem _).2 this
    obtain ⟨y, hy, c, hc, hyc⟩ := Risch.GC.C5c.OverK.redIdeal_mem_of_poly hR0 hA hg v hπI hvan
    intro hbot
    rw [hbot, Ideal.mem_bot] at hy
    rw [hy, ZeroMemClass.coe_zero] at hyc
    have := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (Kbar (comapF ι R).p)[X]
      (FF (redCurveK (comapF ι R) C)))).1 hyc.symm
    exact (mul_ne_zero (Polynomial.C_ne_zero.2 hc) hr0) this
  have hne_inf : ∀ w, Risch.GC.C5c.OverK.redIdealInfK (comapF ι R) C Bi (.inr w) ≠ ⊥ := by
    intro w
    have := Risch.GC.C5c.OverK.redIdealInf_ne_bot hR0 hA hg w.1
    rwa [Risch.GC.C5c.OverK.placeOf_inr] at this
  -- the regrouping, and the pointwise claim
  rw [redDiv_divBCK ι C (CM.mapC ι C) R (CM.mapB ι B) (CM.mapB ι Bi) D Q', Risch.GC.C5c.OverK.redDiv_apply]
  refine Finsupp.sum_congr fun P hP => ?_
  congr 1
  have hDP : D P ≠ 0 := Finsupp.mem_support_iff.1 hP
  haveI : Fact (Irreducible (show Curve (ZMod (comapF ι R).p) from C0).toPolyK) := ‹Fact (Irreducible C0.toPolyK)›
  haveI : Algebra.IsSeparable (RatFunc (ZMod (comapF ι R).p)) (FF (show Curve (ZMod (comapF ι R).p) from C0)) :=
    ‹Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)›
  rcases Q with q | q <;> rcases Qb with qb | qb <;> rcases Q' with q' | q'
  · ---- finite
    refine core_fin (fun P => redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi)
      (divBCK ι C (CM.mapC ι C) (Finsupp.single P 1)) (.inl q')) _ D D1 (fun w => ⟨?_, Risch.GC.C5c.OverK.redPlace_inr_inl (comapF ι R) C B Bi w qb⟩) (fun v h1 h0 => ?_)
      hK1a hK1b hnn hn1 (fun v hDv => ?_) P hDP
    · refine rho_eq_zero ι C (CM.mapC ι C) R (CM.mapB ι B) (CM.mapB ι Bi) _ _ fun P' e hP' => ?_
      rcases P' with v' | w'
      · obtain ⟨he, ιF, hF, hv⟩ := hP'
        exact (inr_of_liesOver ι C (CM.mapC ι C) ιF hF v' w e he hv).elim
      · exact Risch.GC.C5c.OverK.redPlace_inr_inl R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) w' q'
    · refine rho_eq_zero ι C (CM.mapC ι C) R (CM.mapB ι B) (CM.mapB ι Bi) _ _ fun P' e hP' => ?_
      rcases P' with v' | w'
      · exact redPlace_eq_zero_of_liesOver ι R hR C hmax0 hC0 hB0 ιF0 hι0 ιF1 hι1 q qb q' hvb hv' v v' e hP'
          (hne_fin v h1) h0
      · obtain ⟨-, ιF, hF, hv⟩ := hP'
        exact (inl_of_liesOver ι C (CM.mapC ι C) ιF hF w' v e hv).elim
    · obtain ⟨fw, hfw, w, hwm, hPw⟩ := hnamed v hDv
      have hw := (Risch.GC.K.checkFibre_spec (hs.fibs fw hfw)).1 w hwm
      obtain ⟨hπI, hπ0, hr0, -⟩ := hfibf fw hfw w hwm
      have hπA := Risch.GC.C5c.algebraMap_poly_ne_zero (C := C) hπ0
      refine ⟨divOf C (algebraMap K[X] (FF C) (tp fw.π)) hπA,
        Risch.GC.C6c3b.divOf_inl_pos_of_mem v (Risch.GC.K.pi_mem_of_placeIs hw hPw) hπA, fun v0 hE0 => ?_,
        ident_poly ι R hR C hK' hA hg ιF0 hι0 ιF1 hι1 (.inl q) (.inl qb) (.inl q') hvb hv' hπI hπ0 hr0⟩
      have hnn0 := Risch.GC.C6c3b.divOf_inl_nonneg C v0 hπ0
      exact hn2 fw hfw hπA (.inl v0) (lt_of_le_of_ne hnn0 (Ne.symm hE0))
  · exact absurd hv' (Risch.GC.C6c3b.not_val_inr_inl R C0 _ ιF1 hι1 q' q)
  · exact absurd hvb (Risch.GC.C6c3b.not_val_inr_inl (comapF ι R) C0 _ ιF0 hι0 qb q)
  · exact absurd hvb (Risch.GC.C6c3b.not_val_inr_inl (comapF ι R) C0 _ ιF0 hι0 qb q)
  · exact absurd hvb (Risch.GC.C6c3b.not_val_inl_inr (comapF ι R) C0 _ ιF0 hι0 qb q)
  · exact absurd hvb (Risch.GC.C6c3b.not_val_inl_inr (comapF ι R) C0 _ ιF0 hι0 qb q)
  · exact absurd hv' (Risch.GC.C6c3b.not_val_inl_inr R C0 _ ιF1 hι1 q' q)
  · ---- infinite
    refine core_inf (fun P => redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi)
      (divBCK ι C (CM.mapC ι C) (Finsupp.single P 1)) (.inr q')) _ D D1 (fun v hDv => ?_) (fun w h0 => ?_) hK1a hK1b hnn hn3 (xInf C)
      (fun v => Risch.GC.C5c.xInf_inl C v)
      (fun w => by rw [Risch.GC.C5c.xInf_inr]; exact_mod_cast Risch.GC.C5c.eInf_pos w)
      (ident_xInf ι R hR C hK' hA hg ιF0 hι0 ιF1 hι1 (.inr q) (.inr qb) (.inr q') hvb hv') P hDP
    · obtain ⟨fw, hfw, w, hwm, hPw⟩ := hnamed v hDv
      have hw := (Risch.GC.K.checkFibre_spec (hs.fibs fw hfw)).1 w hwm
      obtain ⟨hπI, hπ0, hr0, hdeg⟩ := hfibf fw hfw w hwm
      have hπA := Risch.GC.C5c.algebraMap_poly_ne_zero (C := C) hπ0
      have hpos := Risch.GC.C6c3b.divOf_inl_pos_of_mem v (Risch.GC.K.pi_mem_of_placeIs hw hPw) hπA
      refine ⟨?_, Risch.GC.C6c3b.redPlace_fin_inf_eq_zero hR0 hA hg hπI hπ0 hr0 hdeg qb v hpos⟩
      refine rho_eq_zero ι C (CM.mapC ι C) R (CM.mapB ι B) (CM.mapB ι Bi) _ _ fun P' e hP' => ?_
      rcases P' with v' | w'
      · obtain ⟨he, ιF, hF, hv⟩ := hP'
        have hF0 : RelMap0 ι C (CM.mapC ι C) ιF := hF
        have hf' : (tp fw.π).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).2 hπ0
        have hr' : redK R ((tp fw.π).map ι) ≠ 0 := by rw [redK_map]; exact hr0
        have hdeg' : (redK R ((tp fw.π).map ι)).natDegree = ((tp fw.π).map ι).natDegree := by
          rw [redK_map, Polynomial.natDegree_map_eq_of_injective ι.injective]; exact hdeg
        have hz' : ιF (algebraMap K[X] (FF C) (tp fw.π)) ≠ 0 := (map_ne_zero_iff _ ιF.injective).2 hπA
        have hpos' : 0 < divOf (CM.mapC ι C) (algebraMap K'[X] (FF (CM.mapC ι C)) ((tp fw.π).map ι))
            (Risch.GC.C5c.algebraMap_poly_ne_zero hf') (.inl v') := by
          rw [divOf_congr (Risch.GC.C6c3b.relMap_algPoly hF0 _).symm _ hz',
            divOf_liesOver ι C (CM.mapC ι C) ιF hF _ hπA hz' (.inl v') (.inl v) e hv]
          exact mul_pos (by exact_mod_cast he) hpos
        exact Risch.GC.C6c3b.redPlace_fin_inf_eq_zero hR hA' hg' (IntP_map ι R hR hπI) hf' hr' hdeg' q' v' hpos'
      · obtain ⟨-, ιF, hF, hv⟩ := hP'
        exact (inl_of_liesOver ι C (CM.mapC ι C) ιF hF w' v e hv).elim
    · refine rho_eq_zero ι C (CM.mapC ι C) R (CM.mapB ι B) (CM.mapB ι Bi) _ _ fun P' e hP' => ?_
      rcases P' with v' | w'
      · obtain ⟨he, ιF, hF, hv⟩ := hP'
        exact (inr_of_liesOver ι C (CM.mapC ι C) ιF hF v' w e he hv).elim
      · exact redPlace_inf_eq_zero_of_liesOver ι R hR C hmax0i hC0 hBi0 hE ιF0 hι0 ιF1 hι1 q qb q' hvb hv' w w' e
          hP' (hne_inf w) h0

end Core

end Risch.GC.C6c5

import Risch.K0.DivToK
import Risch.GC.Div.G4a

/-!
# ADR 0029 stage G4b: reduced representatives (D-S7–D-S9)

* **The residue lemma.** At a rational place `A`, an element with `v_A(z) ≤ 1` is congruent to a
  rational constant (Mathlib's `exists_valuation_sub_lt_of_integer`, then rationality). So if `D` is
  maximally reduced along `A` (`D ≥ 0`, `L(D − A) = 0`, hence `D(A) = 0`), every `z ∈ L(D)` is a
  rational constant: `z − q ∈ L(D − A) = 0`.
* **Transport.** `D = E + (a)` maps `L(D) → L(E)`, `z ↦ z·a`.
* **D-S8** (the uniqueness half of Hess Prop. 8.2): if `r₁ > r₂`, transporting
  `1 ∈ L(D₁ + (r₁ − r₂ − 1)A)` puts `a` in `L(D₂ − A) = 0`; so `r₁ = r₂`, and then `a ∈ L(D₂)` is a
  nonzero rational constant, whose divisor is `0`.
* **D-S9:** `r < 0` puts `a⁻¹` in `L(D − A) = 0`; `r ≥ 0` puts `a` in `L(−rA) ⊆ L(D)`, so `a` is a
  nonzero constant, and its divisor `D + rA` is `0`.

No Riemann–Roch, no genus, no constants lemma beyond the residue lemma (T7 not reached).
-/

namespace Risch.GC

open Polynomial CompPoly IsDedekindDomain

/-! ## Valuations -/

section Val

lemma le_exp_neg_one_of_lt_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1) := by
  k0wrap Risch.GC.K.le_exp_neg_one_of_lt_one

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma Place.val_one (p : Place C) : Place.val C p 1 = 1 := by
  rw [← Risch.K0.Wrap.placeVal_eq]; exact Risch.GC.K.Place.val_one C p

lemma Place.val_inv (p : Place C) (a : FF C) : Place.val C p a⁻¹ = (Place.val C p a)⁻¹ := by
  rw [← Risch.K0.Wrap.placeVal_eq]; exact Risch.GC.K.Place.val_inv C p a

end Val

/-! ## `L(D)`, transport and reduction -/

section Reduce

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

end Reduce

/-! ## D-S8 and D-S9 -/

section Unique

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **D-S8 (G4b), uniqueness of reduced representatives**: the uniqueness half of Hess Prop. 8.2
(p.438), proved directly (the G3 prototype's report §5; Hess's proof uses existence, i.e. Riemann's
inequality). Along a rational place, `D₁ + r₁A ~ D₂ + r₂A` with both `Dᵢ` maximally reduced forces
`D₁ = D₂` and `r₁ = r₂` (v2, review L-4). -/
theorem reduced_unique (A : Place C) (hA : Place.IsRational C A) (D₁ D₂ : Divisor C)
    (h₁ : IsReducedAlong C A D₁) (h₂ : IsReducedAlong C A D₂) (r₁ r₂ : ℤ) (a : FF C)
    (ha : PrincipalRel C (D₁ + r₁ • Finsupp.single A 1) (D₂ + r₂ • Finsupp.single A 1) a) :
    D₁ = D₂ ∧ r₁ = r₂ := by
  exact Risch.GC.K.reduced_unique C A ((Risch.K0.Wrap.isRational_iff C A).2 hA) D₁ D₂
    ((Risch.K0.Wrap.IsReducedAlong_iff C A D₁).2 h₁) ((Risch.K0.Wrap.IsReducedAlong_iff C A D₂).2 h₂) r₁ r₂ a
    ((Risch.K0.Wrap.PrincipalRel_iff C _ _ a).2 ha)

/-- **D-S9 (G4b), the analogue of `reduced_principal`.** A maximally reduced `D` with `D + rA`
principal is `0`, and `r = 0`. -/
theorem reduced_principal (A : Place C) (hA : Place.IsRational C A) (D : Divisor C)
    (hD : IsReducedAlong C A D) (r : ℤ) (a : FF C)
    (ha : PrincipalRel C (D + r • Finsupp.single A 1) 0 a) : D = 0 ∧ r = 0 := by
  exact Risch.GC.K.reduced_principal C A ((Risch.K0.Wrap.isRational_iff C A).2 hA) D
    ((Risch.K0.Wrap.IsReducedAlong_iff C A D).2 hD) r a ((Risch.K0.Wrap.PrincipalRel_iff C _ _ a).2 ha)

end Unique

/-! ## D-S7: the reduction check -/

section Rational

/-- At a checked place with `deg μ = 1`, every integral element is congruent to a rational constant:
the constant coefficient of its expansion lies in `ℚ(θ) = ℚ`. -/
lemma rational_of_deg_one {D : Curve} [Fact (Irreducible D.toPolyK)] {w : PlaceW}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
    (hdeg : (CPolynomial.toPoly w.μ).natDegree = 1)
    {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε)
    (v : HeightOneSpectrum (OC D))
    (hbr : ∀ (z : FF D) (k : ℤ), v.valuation (FF D) z ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ (ε z).orderTop) :
    ∀ z : OC D, ∃ q : ℚ, z - algebraMap (Polynomial ℚ) (OC D) (Polynomial.C q) ∈ v.asIdeal := by
  exact Risch.GC.K.rational_of_deg_one (w := Risch.GC.K.PlaceW.toK w) hμm hdeg (Risch.K0.Wrap.isExp_toK hε) v hbr

lemma getD_modify {α : Type*} (l : List α) (n : ℕ) (f : α → α) (k : ℕ) (d : α) (hk : k < l.length) :
    (l.modify n f).getD k d = if n = k then f (l.getD k d) else l.getD k d := by
  k0wrap Risch.GC.K.getD_modify

end Rational

section Red

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}
  {mci : MaxCert} {s : WSupp} {m : Mults}

lemma wdivFun_nonneg (h0 : ∀ l ∈ m.fin, ∀ x ∈ l, 0 ≤ x) (h1 : ∀ x ∈ m.inf, 0 ≤ x) (q : Place C) :
    0 ≤ wdivFun C s m q := by
  rw [← Risch.K0.Wrap.wdivFun_eq]; exact Risch.GC.K.wdivFun_nonneg C (s := Risch.GC.K.WSupp.toK s) h0 h1 q

end Red

section Check

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **D-S7 (G4b).** A passing reduction certificate: the divisor is maximally reduced along the
place `A` names, on the side `A.1` names (v2, review M-3), and that place is rational. -/
theorem reduced_of_check (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : LCert)
    (h : checkRed C B mc Bi mci s m A lc = true) :
    ∃ (D : Divisor C) (p : Place C), ⇑D = wdivFun C s m ∧
      (if A.1 then ∃ w : InfPlace C, p = .inr w ∧ PlaceIs C.atInf (s.placeAt A) w.1.asIdeal
       else ∃ v, p = .inl v ∧ PlaceIs C (s.placeAt A) v.asIdeal) ∧
      Place.IsRational C p ∧ IsReducedAlong C p D := by
  rw [Risch.GC.K.checkRed_toK] at h
  obtain ⟨D, p, hD, hp, hrat, hred⟩ := Risch.GC.K.reduced_of_check Risch.GC.K.irrQZ C B mc Bi mci _ m A lc h
  refine ⟨D, p, hD.trans (Risch.K0.Wrap.wdivFun_eq C s m), ?_, (Risch.K0.Wrap.isRational_iff C p).1 hrat,
    (Risch.K0.Wrap.IsReducedAlong_iff C p D).1 hred⟩
  rw [Risch.GC.K.placeAt_toK] at hp
  split_ifs at hp ⊢
  · obtain ⟨w, hw, hP⟩ := hp; exact ⟨w, hw, (Risch.K0.Wrap.placeIs_iff C.atInf _ _).1 hP⟩
  · obtain ⟨v, hv, hP⟩ := hp; exact ⟨v, hv, (Risch.K0.Wrap.placeIs_iff C _ _).1 hP⟩

end Check

end Risch.GC

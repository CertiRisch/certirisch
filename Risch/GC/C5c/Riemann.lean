import Risch.GC.C5c.Defs
import Risch.GC.K.G3b

/-!
# ADR 0065 C5c-2, L1: Riemann's inequality on GC/K places (§19.7)

`ℓ(D) = finrank K (LSub C D)`. With C1's acceptance certificate: `ℓ(D) ≥ deg D + 1 − g`, `g = genusC δ`.

This file, part 1 (L1a): the places at infinity are finitely many; `xInf C`, the pole divisor of `x`, puts the
ramification index of `(t)` at each of them.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] (C : Curve F) [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

lemma tInf_ne_zero : algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X ≠ 0 := fun h0 =>
  Polynomial.X_ne_zero ((K.algebraMap_OC_injective C.atInf) (h0.trans (map_zero _).symm))

/-- **L1a.** The places at infinity are finitely many (they contain `t`). -/
instance finite_infPlace : Finite (K.InfPlace C) :=
  (finite_setOf_mem (tInf_ne_zero C)).to_subtype

/-- The ramification index of `(t)` at a place at infinity. -/
noncomputable def eInf (w : K.InfPlace C) : ℕ :=
  w.1.asIdeal.ramificationIdx (Polynomial F)

/-- **L1a.** The pole divisor of `x`: `Σ_{w at infinity} e_w · w`. -/
noncomputable def xInf : K.Divisor C :=
  Finsupp.ofSupportFinite (fun P => match P with
    | .inl _ => 0
    | .inr w => (eInf C w : ℤ))
    ((Set.finite_range (fun w : K.InfPlace C => (Sum.inr w : K.Place C))).subset fun P hP => by
      rcases P with v | w
      · exact absurd rfl hP
      · exact ⟨w, rfl⟩)

lemma xInf_inl (v : HeightOneSpectrum (K.OC C)) : xInf C (.inl v) = 0 := rfl
lemma xInf_inr (w : K.InfPlace C) : xInf C (.inr w) = eInf C w := rfl

/-! ## `deg (x)_∞ = n` -/

local notation "pX" => (Ideal.span {(Polynomial.X : Polynomial F)})

instance isMaximal_pX : (pX).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X

/-- A place at infinity lies over `(t)`. -/
lemma liesOver_inf (w : K.InfPlace C) : w.1.asIdeal.LiesOver pX := by
  constructor
  refine ((isMaximal_pX (F := F)).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact w.2

/-- The places at infinity are the primes over `(t)`. -/
noncomputable def infEquiv : K.InfPlace C ≃ (pX).primesOver (K.OC C.atInf) where
  toFun w := ⟨w.1.asIdeal, w.1.isPrime, liesOver_inf C w⟩
  invFun q := ⟨⟨q.1, q.2.1, fun h0 => by
      have hX : algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X ∈ q.1 := by
        have := q.2.2.over
        rw [Ideal.under] at this
        have hmem : (Polynomial.X : Polynomial F) ∈ pX := Ideal.mem_span_singleton_self _
        rw [this] at hmem
        exact hmem
      rw [h0, Ideal.mem_bot] at hX
      exact tInf_ne_zero C hX⟩, by
      have := q.2.2.over
      have hmem : (Polynomial.X : Polynomial F) ∈ pX := Ideal.mem_span_singleton_self _
      rw [this] at hmem
      exact hmem⟩
  left_inv w := rfl
  right_inv q := rfl

lemma finrank_quot_pX : Module.finrank F (Polynomial F ⧸ pX) = 1 := by
  have e : (Polynomial F ⧸ pX) ≃ₗ[F] F := by
    have h : (Polynomial.X - Polynomial.C (0 : F)) = Polynomial.X := by simp
    exact ((Ideal.quotientEquivAlgOfEq F (by rw [h])).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : F))).toLinearEquiv
  rw [e.finrank_eq, Module.finrank_self]

/-- **L1a.** The residue degree of a place at infinity is its inertia degree over `(t)`. -/
lemma placeDeg_inr (w : K.InfPlace C) : placeDeg C (.inr w) = w.1.asIdeal.inertiaDeg (Polynomial F) := by
  have := liesOver_inf C w
  have : w.1.asIdeal.IsMaximal := w.1.isMaximal
  let _ : Field (Polynomial F ⧸ pX) := Ideal.Quotient.field _
  let _ : Algebra (Polynomial F ⧸ pX) (K.OC C.atInf ⧸ w.1.asIdeal) := Ideal.Quotient.algebraOfLiesOver _ _
  have : IsScalarTower F (Polynomial F ⧸ pX) (K.OC C.atInf ⧸ w.1.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  rw [Ideal.inertiaDeg_eq_of_isMaximal pX, placeDeg, ← Module.finrank_mul_finrank F (Polynomial F ⧸ pX),
    finrank_quot_pX, one_mul]

/-- `deg (x)_∞` as a sum over the places at infinity. -/
lemma deg_xInf_eq_sum [Fintype (K.InfPlace C)] :
    Divisor.deg C (xInf C) = ∑ w : K.InfPlace C, (eInf C w : ℤ) * (placeDeg C (.inr w) : ℤ) := by
  classical
  let ι : K.InfPlace C ↪ K.Place C := ⟨Sum.inr, Sum.inr_injective⟩
  rw [Divisor.deg, Finsupp.sum_of_support_subset (xInf C) (s := Finset.univ.map ι)]
  · rw [Finset.sum_map]; rfl
  · intro P hP
    rcases P with v | w
    · exact absurd (xInf_inl C v) (Finsupp.mem_support_iff.1 hP)
    · exact Finset.mem_map_of_mem ι (Finset.mem_univ w)
  · intro P _; simp

/-- **L1a.** `deg (x)_∞ = n`: the fundamental identity `Σ e·f = n` at `(t)`. -/
theorem deg_xInf : Divisor.deg C (xInf C) = C.n := by
  classical
  let _ : Fintype (K.InfPlace C) := Fintype.ofFinite _
  rw [deg_xInf_eq_sum]
  have hsum := Ideal.sum_ramification_inertia_eq_finrank pX (K.OC C.atInf)
  rw [K.finrank_OC, K.finrank_FF C.atInf (by simp [Curve.atInf])] at hsum
  have : (∑ w : K.InfPlace C, (eInf C w : ℤ) * (placeDeg C (.inr w) : ℤ)) =
      ((∑ q : (pX).primesOver (K.OC C.atInf), q.1.ramificationIdx (Polynomial F) *
        q.1.inertiaDeg (Polynomial F) : ℕ) : ℤ) := by
    push_cast
    exact Fintype.sum_equiv (infEquiv C) _ _ fun w => by rw [placeDeg_inr]; rfl
  rw [this, hsum]
  rfl

end Risch.GC.C5c

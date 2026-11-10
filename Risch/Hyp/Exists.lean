import Risch.Hyp.Sound

/-!
# ADR 0011 S4: H10, realizations exist

**H10** (`exists_hypRealization`, signed off): a checked curve has realizations over every
algebraically closed `C` of characteristic 0. The model is `L = C(X)[Y]/(Y² − P)` (a field: `P` is
not a square, H1), with the derivation `d/dX` on `C(X)` and `Y′ = (P′/(2P))·Y`
(`Differential.implicitDeriv` on `C(X)[Y]`, which preserves the ideal `(Y² − P)` and so descends
by `Derivation.liftOfSurjective`). Its constants are `C`: for `z = a + b·y`, `z′ = 0` gives
`a′ = 0` (so `a ∈ C`, S2's expansions) and `b′ + b·P′/(2P) = 0` (so `b²P ∈ C`, hence `b = 0`).
-/

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial
open scoped Differential Risch

section Model

variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
variable (C : Type) [Field C] [IsAlgClosed C] [CharZero C]

/-- The zero derivation on `C`; with it, `C(X)` carries `d/dX` (`instDifferentialRatFunc`). -/
local instance instDiffC : Differential C := ⟨0⟩

local instance instFactC : Fact (∀ c : C, c′ = 0) := ⟨fun _ => rfl⟩

lemma deriv_ratFunc_eq (f : RatFunc C) : f′ = ratDeriv f := rfl

/-- `Y² − P` over `C(X)`. -/
noncomputable def Qpol (inp : HypInput) : (RatFunc C)[X] := X ^ 2 - Polynomial.C (Pc inp)

include hc in
lemma Qpol_irreducible : Irreducible (Qpol C inp) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two fun f => Pc_not_sq hc f

/-- `P′/(2P)`. -/
noncomputable def wP (inp : HypInput) : RatFunc C := ratDeriv (Pc inp) / (2 * Pc inp)

/-- The derivation of `C(X)[Y]` with `Y′ = (P′/(2P))·Y`. -/
noncomputable def dpol (inp : HypInput) : Derivation ℤ (RatFunc C)[X] (RatFunc C)[X] :=
  Differential.implicitDeriv (Polynomial.C (wP C inp) * X)

lemma dpol_C (k : RatFunc C) : dpol C inp (Polynomial.C k) = Polynomial.C (ratDeriv k) := by
  rw [dpol, Differential.implicitDeriv_C]; rfl

lemma dpol_X : dpol C inp X = Polynomial.C (wP C inp) * X := by
  rw [dpol, Differential.implicitDeriv_X]

lemma mk_Q_root : AdjoinRoot.root (Qpol C inp) ^ 2 = AdjoinRoot.of (Qpol C inp) (Pc inp) := by
  have := AdjoinRoot.mk_self (f := Qpol C inp)
  conv at this => lhs; arg 2; rw [Qpol]
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

include hc in
lemma dpol_Q : AdjoinRoot.mk (Qpol C inp) (dpol C inp (Qpol C inp)) = 0 := by
  have hP := Pc_ne_zero (C := C) hc
  have hQ : dpol C inp (Qpol C inp) =
      2 * X * (Polynomial.C (wP C inp) * X) - Polynomial.C (ratDeriv (Pc inp)) := by
    rw [Qpol, Derivation.map_sub, Derivation.leibniz_pow, dpol_X, dpol_C, nsmul_eq_mul,
      smul_eq_mul]
    norm_num
    ring
  rw [hQ, map_sub, map_mul, map_mul, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C,
    map_ofNat, show (2 : AdjoinRoot (Qpol C inp)) * AdjoinRoot.root (Qpol C inp) *
      (AdjoinRoot.of (Qpol C inp) (wP C inp) * AdjoinRoot.root (Qpol C inp)) =
      2 * AdjoinRoot.of (Qpol C inp) (wP C inp) * AdjoinRoot.root (Qpol C inp) ^ 2 by ring,
    mk_Q_root, ← map_ofNat (AdjoinRoot.of (Qpol C inp)) 2, ← map_mul, ← map_mul, ← map_sub, wP]
  rw [show 2 * (ratDeriv (Pc inp) / (2 * Pc inp)) * Pc inp - ratDeriv (Pc inp) = 0 by
    field_simp; ring, map_zero]

include hc in
lemma dpol_ker (p : (RatFunc C)[X]) (hp : AdjoinRoot.mk (Qpol C inp) p = 0) :
    AdjoinRoot.mk (Qpol C inp) (dpol C inp p) = 0 := by
  rw [AdjoinRoot.mk_eq_zero] at hp
  obtain ⟨r, rfl⟩ := hp
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, AdjoinRoot.mk_self,
    dpol_Q hc]
  ring

/-- The derivation of the model, descended from `C(X)[Y]`. -/
noncomputable def Dm : Derivation ℤ (AdjoinRoot (Qpol C inp)) (AdjoinRoot (Qpol C inp)) :=
  Derivation.liftOfSurjective (f := (AdjoinRoot.mk (Qpol C inp)).toIntAlgHom)
    AdjoinRoot.mk_surjective (fun p hp => dpol_ker hc C p hp)

lemma Dm_mk (p : (RatFunc C)[X]) :
    Dm hc C (AdjoinRoot.mk (Qpol C inp) p) = AdjoinRoot.mk (Qpol C inp) (dpol C inp p) :=
  Derivation.liftOfSurjective_apply (f := (AdjoinRoot.mk (Qpol C inp)).toIntAlgHom)
    AdjoinRoot.mk_surjective (fun p hp => dpol_ker hc C p hp) p

lemma Dm_of (k : RatFunc C) :
    Dm hc C (AdjoinRoot.of (Qpol C inp) k) = AdjoinRoot.of (Qpol C inp) (ratDeriv k) := by
  rw [← AdjoinRoot.mk_C, Dm_mk, dpol_C, AdjoinRoot.mk_C]

lemma Dm_root : Dm hc C (AdjoinRoot.root (Qpol C inp)) =
    AdjoinRoot.of (Qpol C inp) (wP C inp) * AdjoinRoot.root (Qpol C inp) := by
  rw [← AdjoinRoot.mk_X, Dm_mk, dpol_X, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

lemma decomp_model (z : AdjoinRoot (Qpol C inp)) :
    ∃ a b : RatFunc C, z = AdjoinRoot.of (Qpol C inp) a +
      AdjoinRoot.of (Qpol C inp) b * AdjoinRoot.root (Qpol C inp) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hm : (Qpol C inp).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hdeg : (Qpol C inp).natDegree = 2 := by rw [Qpol, natDegree_X_pow_sub_C]
  have hne : Qpol C inp ≠ 1 := by
    intro h; rw [h, natDegree_one] at hdeg; omega
  have hr : (p %ₘ Qpol C inp).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm hne
    omega
  have hp : AdjoinRoot.mk (Qpol C inp) p = AdjoinRoot.mk (Qpol C inp) (p %ₘ Qpol C inp) := by
    conv_lhs => rw [← modByMonic_add_div p (Qpol C inp)]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  refine ⟨(p %ₘ Qpol C inp).coeff 0, (p %ₘ Qpol C inp).coeff 1, ?_⟩
  rw [hp]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hr]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

section Field

variable [Fact (Irreducible (Qpol C inp))]

include hc in
lemma decomp_model_unique {a b a' b' : RatFunc C}
    (h : AdjoinRoot.of (Qpol C inp) a + AdjoinRoot.of (Qpol C inp) b * AdjoinRoot.root (Qpol C inp) =
      AdjoinRoot.of (Qpol C inp) a' +
        AdjoinRoot.of (Qpol C inp) b' * AdjoinRoot.root (Qpol C inp)) : a = a' ∧ b = b' := by
  have hinj := (AdjoinRoot.of (Qpol C inp)).injective
  by_cases hb : b = b'
  · subst hb
    exact ⟨hinj (by linear_combination h), rfl⟩
  · exfalso
    have hb' : AdjoinRoot.of (Qpol C inp) b - AdjoinRoot.of (Qpol C inp) b' ≠ 0 := by
      rw [← map_sub]; exact (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hb)
    have hr : AdjoinRoot.root (Qpol C inp) = AdjoinRoot.of (Qpol C inp) ((a' - a) / (b - b')) := by
      rw [map_div₀, map_sub, map_sub, eq_div_iff hb']
      linear_combination h
    apply Pc_not_sq hc ((a' - a) / (b - b'))
    apply hinj
    rw [map_pow, ← hr, mk_Q_root]

include hc in
/-- The constants of the model are `C`. -/
lemma model_constants (z : AdjoinRoot (Qpol C inp)) (hz : Dm hc C z = 0) :
    ∃ k : C, z = algebraMap C (AdjoinRoot (Qpol C inp)) k := by
  obtain ⟨a, b, rfl⟩ := decomp_model C z
  have hP := Pc_ne_zero (C := C) hc
  have hD : Dm hc C (AdjoinRoot.of (Qpol C inp) a +
      AdjoinRoot.of (Qpol C inp) b * AdjoinRoot.root (Qpol C inp)) =
      AdjoinRoot.of (Qpol C inp) (ratDeriv a) +
      AdjoinRoot.of (Qpol C inp) (ratDeriv b + b * wP C inp) * AdjoinRoot.root (Qpol C inp) := by
    rw [Derivation.map_add, Derivation.leibniz, Dm_of, Dm_of, Dm_root, smul_eq_mul,
      smul_eq_mul, map_add, map_mul]
    ring
  have hz' : AdjoinRoot.of (Qpol C inp) (ratDeriv a) +
      AdjoinRoot.of (Qpol C inp) (ratDeriv b + b * wP C inp) * AdjoinRoot.root (Qpol C inp) =
      AdjoinRoot.of (Qpol C inp) 0 + AdjoinRoot.of (Qpol C inp) 0 * AdjoinRoot.root (Qpol C inp) := by
    rw [← hD, hz, map_zero, zero_mul, add_zero]
  obtain ⟨ha, hb⟩ := decomp_model_unique hc C hz'
  obtain ⟨k, hk⟩ := ratFunc_const a
    (fun α _ => order_nonneg_of_ld_eq_zero (by rw [ld_expand, ha, map_zero, zero_mul]))
    (fun _ => order_nonneg_of_ld_eq_zero (by rw [ld_expand, ha, map_zero, zero_mul]))
  have hbP : ratDeriv (b ^ 2 * Pc inp) = 0 := by
    have hw : ratDeriv b = -(b * wP C inp) := by linear_combination hb
    rw [ratDeriv_mul, sq, ratDeriv_mul, hw, wP]
    field_simp
    ring
  obtain ⟨k', hk'⟩ := ratFunc_const (b ^ 2 * Pc inp)
    (fun α _ => order_nonneg_of_ld_eq_zero (by rw [ld_expand, hbP, map_zero, zero_mul]))
    (fun _ => order_nonneg_of_ld_eq_zero (by rw [ld_expand, hbP, map_zero, zero_mul]))
  have hb0 := eq_zero_of_sq_mul_P hc hk'
  refine ⟨k, ?_⟩
  rw [hb0, hk, map_zero, zero_mul, add_zero, IsScalarTower.algebraMap_apply C (RatFunc C),
    RatFunc.algebraMap_eq_C, AdjoinRoot.algebraMap_eq]

end Field

/-- **H10 (non-vacuity)** (ADR 0011, signed off). A checked curve has realizations over every
algebraically closed `C` of characteristic 0. -/
theorem exists_hypRealization {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealization inp C L) := by
  have : Fact (Irreducible (Qpol C inp)) := ⟨Qpol_irreducible hc C⟩
  let _ : Differential (AdjoinRoot (Qpol C inp)) := ⟨Dm hc C⟩
  set of := AdjoinRoot.of (Qpol C inp)
  set rt := AdjoinRoot.root (Qpol C inp)
  have hev : ∀ g, (of.comp iota) g = of (iota g) := fun _ => rfl
  have halg : ∀ k : C, algebraMap C (AdjoinRoot (Qpol C inp)) k = of (RatFunc.C k) := fun k => by
    rw [IsScalarTower.algebraMap_apply C (RatFunc C), RatFunc.algebraMap_eq_C,
      AdjoinRoot.algebraMap_eq]
  refine ⟨AdjoinRoot (Qpol C inp), inferInstance, inferInstance, inferInstance, ⟨{
    ev := of.comp iota
    y := rt
    x_deriv := by
      change Dm hc C _ = 1
      rw [hev, iota_x, Dm_of, ← RatFunc.algebraMap_X, ratDeriv_algebraMap, derivative_X, map_one,
        map_one]
    rad := by rw [hev]; exact mk_Q_root C
    const := fun k => by
      change Dm hc C _ = 0
      rw [halg, Dm_of, ← RatFunc.algebraMap_C, ratDeriv_algebraMap, derivative_C, map_zero,
        map_zero]
    constants := fun z hz => by
      obtain ⟨k, hk⟩ := model_constants hc C z hz
      exact ⟨k, hk.symm⟩
    gen := ?_ }⟩⟩
  -- generation: `C(x)` and `y` generate
  set S := IntermediateField.adjoin C (Set.range (of.comp iota) ∪ {rt})
  have hof : ∀ a : RatFunc C, of a ∈ S := by
    let T : Subfield (RatFunc C) := S.toSubfield.comap of
    have hT := Risch.G0.subfield_top T
      (fun k => by
        show of (RatFunc.C k) ∈ S
        rw [← halg]; exact S.algebraMap_mem k)
      (by
        show of RatFunc.X ∈ S
        rw [← iota_x (C := C)]
        exact IntermediateField.subset_adjoin C _ (Or.inl ⟨Lvl.x 0, rfl⟩))
    intro a
    have : a ∈ T := hT ▸ Subfield.mem_top a
    exact this
  have hrt : rt ∈ S := IntermediateField.subset_adjoin C _ (Or.inr rfl)
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, rfl⟩ := decomp_model C z
  exact S.add_mem (hof a) (S.mul_mem (hof b) hrt)

end Model

end Risch.Hyp

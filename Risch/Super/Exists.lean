import Risch.Super.Sound
import Risch.G0K.Exists

/-!
# ADR 0019 S4: H10′ (non-vacuity) and H12′ (consistency)

**H10′** (`exists_supRealization`, signed off): a checked curve has realizations over every
algebraically closed `C` of characteristic 0. The model is ADR 0016's construction for one
`n`-th root: `M = C(X)[Y]/(Yⁿ − T)` (a field by H1′a), with `d/dX` on `C(X)` (the zero derivation
on `C` as a local instance; review L-2) and Mathlib's derivation on `AdjoinRoot` (the unique
extension; `Y′ = (T′/(n·T))·Y` follows from `Yⁿ = T`). Its constants are `C` (review L-1): in the
power basis `1, Y, …, Y^{n−1}`, `z′ = 0` gives `a₀′ = 0` and `(a_kⁿ·T^k)′ = 0`, so `a₀ ∈ C` and
`a_kⁿ·T^k ∈ C`, hence `a_k = 0` for `0 < k < n` (`eq_zero_of_pow_mul_Tc`, S2).

**H12′** (`rischSup_consistent`, signed off): in a realization (H10′, over `AlgebraicClosure ℚ`),
an `integral` answer gives an elementary integral (H8″) and a `notElementary` answer denies one
(H8′).
-/

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential Risch

section Model

variable {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
variable (C : Type) [Field C] [IsAlgClosed C] [CharZero C]

/-- The zero derivation on `C`; with it, `C(X)` carries `d/dX` (`instDifferentialRatFunc`). -/
local instance instDiffCS : Differential C := ⟨0⟩

local instance instFactCS : Fact (∀ c : C, c′ = 0) := ⟨fun _ => rfl⟩

lemma deriv_ratFunc_eqS (f : RatFunc C) : f′ = ratDeriv f := rfl

local notation "fM" => fT (C := C) inp

lemma root_pow_fT : AdjoinRoot.root fM ^ inp.n = AdjoinRoot.of fM (Tc inp) := by
  have := AdjoinRoot.mk_self (f := fM)
  conv at this => lhs; arg 2; rw [fT]
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

section Coords

include hc

/-- The coordinates in the power basis `1, Y, …, Y^{n−1}`. -/
noncomputable def coM (z : AdjoinRoot fM) (k : ℕ) : RatFunc C :=
  if hk : k < inp.n then (pbT (C := C) hc).basis.repr z ⟨k, by rw [pbT_dim hc]; exact hk⟩ else 0

lemma decompM (z : AdjoinRoot fM) :
    z = ∑ k ∈ Finset.range inp.n, AdjoinRoot.of fM (coM hc C z k) * AdjoinRoot.root fM ^ k := by
  conv_lhs => rw [← (pbT hc).basis.sum_repr z]
  rw [← Fin.sum_univ_eq_sum_range]
  have hd := pbT_dim (C := C) hc
  refine Fintype.sum_equiv (finCongr hd) _ _ fun i => ?_
  rw [PowerBasis.coe_basis, Algebra.smul_def, AdjoinRoot.algebraMap_eq, pbT_gen]
  simp only [coM, finCongr_apply, Fin.coe_cast]
  rw [dif_pos (by rw [← hd]; exact i.is_lt)]

lemma decompM_unique {a b : ℕ → RatFunc C}
    (h : ∑ k ∈ Finset.range inp.n, AdjoinRoot.of fM (a k) * AdjoinRoot.root fM ^ k =
      ∑ k ∈ Finset.range inp.n, AdjoinRoot.of fM (b k) * AdjoinRoot.root fM ^ k) :
    ∀ k < inp.n, a k = b k := by
  have hd := pbT_dim (C := C) hc
  have e : ∀ f : ℕ → RatFunc C,
      ∑ k ∈ Finset.range inp.n, AdjoinRoot.of fM (f k) * AdjoinRoot.root fM ^ k =
      ∑ i : Fin (pbT (C := C) hc).dim, f i • (pbT hc).basis i := fun f => by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Fintype.sum_equiv (finCongr hd.symm) _ _ fun i => ?_)
    rw [PowerBasis.coe_basis, pbT_gen, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rfl
  rw [e, e] at h
  have hli := (pbT (C := C) hc).basis.linearIndependent
  intro k hk
  have := Fintype.linearIndependent_iff.mp hli (fun i => a i - b i) (by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this ⟨k, by rw [hd]; exact hk⟩)

end Coords

section Field

variable [Fact (Irreducible (fT (C := C) inp))] [Fact (fT (C := C) inp).Monic]

lemma of_derivM (a : RatFunc C) : (AdjoinRoot.of fM a)′ = AdjoinRoot.of fM (ratDeriv a) := by
  rw [← AdjoinRoot.algebraMap_eq]; exact DifferentialAlgebra.deriv_algebraMap a

include hc in
lemma root_derivM :
    (AdjoinRoot.root fM)′ =
      AdjoinRoot.of fM (ratDeriv (Tc inp) / ((inp.n : RatFunc C) * Tc inp)) * AdjoinRoot.root fM := by
  set r := AdjoinRoot.root fM
  set of := AdjoinRoot.of fM
  have hn := n_ge hc
  have hT := Tc_ne_zero (C := C) hc
  have hr : r ^ inp.n = of (Tc inp) := root_pow_fT C
  have hT' : of (Tc inp) ≠ 0 := (_root_.map_ne_zero _).mpr hT
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hr; exact hT' hr.symm
  have h2 : (inp.n : AdjoinRoot fM) * r ^ (inp.n - 1) * r′ = of (ratDeriv (Tc inp)) := by
    rw [← of_derivM, ← hr, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have hn' : (inp.n : AdjoinRoot fM) ≠ 0 := by
    rw [← map_natCast of]; exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (by omega))
  have hyn : r ^ inp.n = r ^ (inp.n - 1) * r := by rw [← pow_succ]; congr 1; omega
  rw [map_div₀, map_mul, map_natCast, ← h2, ← hr, hyn]
  have hyp : r ^ (inp.n - 1) ≠ 0 := pow_ne_zero _ hr0
  field_simp

include hc in
lemma deriv_monoM (a : RatFunc C) (k : ℕ) :
    (AdjoinRoot.of fM a * AdjoinRoot.root fM ^ k)′ = AdjoinRoot.of fM (ratDeriv a +
      (k : RatFunc C) * ratDeriv (Tc inp) / ((inp.n : RatFunc C) * Tc inp) * a) *
        AdjoinRoot.root fM ^ k := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, of_derivM, root_derivM hc]
  simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_div₀, map_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have e : AdjoinRoot.root fM ^ k = AdjoinRoot.root fM ^ (k - 1) * AdjoinRoot.root fM := by
      rw [← pow_succ]; congr 1; omega
    rw [e]; ring

include hc in
/-- The constants of the model are `C`. -/
lemma model_constantsS (z : AdjoinRoot fM) (hz : z′ = 0) :
    ∃ k : C, algebraMap C (AdjoinRoot fM) k = z := by
  have hn := n_ge hc
  have hT := Tc_ne_zero (C := C) hc
  set a := coM hc C z
  set D : ℕ → RatFunc C → RatFunc C := fun j b =>
    ratDeriv b + (j : RatFunc C) * ratDeriv (Tc inp) / ((inp.n : RatFunc C) * Tc inp) * b
  have hz' : ∑ k ∈ Finset.range inp.n, AdjoinRoot.of fM (D k (a k)) * AdjoinRoot.root fM ^ k =
      ∑ k ∈ Finset.range inp.n, AdjoinRoot.of fM 0 * AdjoinRoot.root fM ^ k := by
    rw [← Finset.sum_congr rfl fun k _ => deriv_monoM hc C (a k) k, ← map_sum, ← decompM hc C z, hz]
    simp
  have hD := decompM_unique hc C hz'
  -- the higher coordinates vanish
  have hk0 : ∀ k, 1 ≤ k → k < inp.n → a k = 0 := by
    intro k hk1 hk
    have hDk : D k (a k) = 0 := hD k hk
    have hd : ratDeriv (a k ^ inp.n * Tc inp ^ k) = 0 := by
      have hn0 : (inp.n : RatFunc C) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hw : ratDeriv (a k) = -((k : RatFunc C) * ratDeriv (Tc inp) /
          ((inp.n : RatFunc C) * Tc inp) * a k) := by linear_combination hDk
      rw [← deriv_ratFunc_eqS, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
      simp only [deriv_ratFunc_eqS, smul_eq_mul, nsmul_eq_mul, hw]
      obtain ⟨n', hn'⟩ : ∃ n', inp.n = n' + 1 := ⟨inp.n - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hn'] at hn0 ⊢
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
    obtain ⟨γ, hγ⟩ := Risch.G0K.ratFunc_constants C _ hd
    exact eq_zero_of_pow_mul_Tc hc hk1 hk hγ.symm
  -- the rational coordinate is a constant
  obtain ⟨γ, hγ⟩ := Risch.G0K.ratFunc_constants C (a 0) (by
    have := hD 0 (by omega); simpa [D] using this)
  have hγ' : RatFunc.C γ = coM hc C z 0 := hγ
  have hk0' : ∀ k, 1 ≤ k → k < inp.n → coM hc C z k = 0 := hk0
  refine ⟨γ, ?_⟩
  conv_rhs => rw [decompM hc C z]
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one, ← hγ', ← AdjoinRoot.algebraMap_eq, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply]
  · intro k hk hkz
    rw [hk0' k (by omega) (Finset.mem_range.mp hk), map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end Field

end Model

/-- **H10′ (non-vacuity)** (ADR 0019, signed off). A checked curve has realizations over every
algebraically closed `C` of characteristic 0. -/
theorem exists_supRealization {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SupRealization inp C L) := by
  let _ : Differential C := ⟨0⟩
  have : Fact (∀ c : C, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible (fT (C := C) inp)) := ⟨fT_irreducible hc⟩
  have : Fact (fT (C := C) inp).Monic := ⟨fT_monic hc⟩
  set of := AdjoinRoot.of (fT (C := C) inp)
  set rt := AdjoinRoot.root (fT (C := C) inp)
  have hev : ∀ g, (of.comp iota) g = of (iota g) := fun _ => rfl
  have halg : ∀ k : C, algebraMap C (AdjoinRoot (fT (C := C) inp)) k = of (RatFunc.C k) := fun k => by
    rw [IsScalarTower.algebraMap_apply C (RatFunc C), RatFunc.algebraMap_eq_C,
      AdjoinRoot.algebraMap_eq]
  refine ⟨AdjoinRoot (fT (C := C) inp), inferInstance, inferInstance, inferInstance, ⟨{
    ev := of.comp iota
    y := rt
    x_deriv := by
      rw [hev, iota_x, of_derivM C, ← RatFunc.algebraMap_X, ratDeriv_algebraMap, derivative_X,
        map_one, map_one]
    rad := by rw [hev]; exact root_pow_fT C
    const := fun k => by
      rw [halg, of_derivM C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap, derivative_C, map_zero,
        map_zero]
    constants := fun z hz => by
      obtain ⟨k, hk⟩ := model_constantsS hc C z hz
      exact ⟨k, hk⟩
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
  rw [decompM hc C z]
  exact S.sum_mem fun k _ => S.mul_mem (hof _) (pow_mem hrt k)

/-- **H12′ (consistency)** (ADR 0019, signed off). Two producers never give `integral` and
`notElementary` on one input. -/
theorem rischSup_consistent (prod₁ prod₂ : SupInput → Option SupCert) (inp : SupInput)
    {c₁ : SupCert} {h₁ : _} (he₁ : rischSup prod₁ inp = .integral c₁ h₁)
    {c₂ : SupCert} {k : ℕ} {h₂ : _} : rischSup prod₂ inp ≠ .notElementary c₂ k h₂ := by
  intro he₂
  have hc : checkCurve inp c₁ = true := by
    simp only [Bool.and_eq_true] at h₁; exact h₁.1.1
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_supRealization hc (AlgebraicClosure ℚ)
  have hI := rischSup_hasElementaryIntegral prod₁ inp R he₁
  have hN := rischSup_sound prod₂ inp R
  rw [he₂] at hN
  exact hN.2 hI.anyConstants

end Risch.Super

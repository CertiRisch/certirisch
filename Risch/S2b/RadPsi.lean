import Risch.S2b.RanRad
import Risch.TB.NL.FreeFQ
import Risch.S2b.CanonFree
import Risch.S2b.SplitCheck
/-!
# ADR 0064 N1-S4: the reading `ψ` of `R_D`

`R_D = F[σ_D]` is the localization of `ℤ[X]` at the nonzero polynomials in the non-dependent variables
(`radRing_rep`, `freeField_rep`), so evaluation at `κ'` on the free variables and at `s` on the
dependent symbols lifts to a ring map `ψ : R_D → ℂ` (`psi_exists`). It agrees with `κ'` on `F` and
sends `σ_j ↦ s j`: the reading `LedgerIndepN1` quantifies over.
-/

namespace Risch.S2b
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I MvPolynomial

section Psi
variable (rep : FQRep) (k J : ℕ) (dep : List ℕ)

/-- The non-dependent variables. -/
def NDv : Set (Fin (k + J + 1)) := {w | ∀ j ∈ dep, (w : ℕ) ≠ symVar k j}

theorem subring_closure_rep {y : FQ (k + J)}
    (hy : y ∈ Subring.closure {x | ∃ w ∈ NDv k J dep, x = FQ.fvar (k + J) w}) :
    ∃ a ∈ supported ℤ (NDv k J dep), y = evF (k + J) a := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨X w, X_mem_supported.mpr hw, by simp [evF]⟩
  | zero => exact ⟨0, Subalgebra.zero_mem _, by simp⟩
  | one => exact ⟨1, Subalgebra.one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Subalgebra.add_mem _ ha hb, (map_add _ _ _).symm⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨-a, Subalgebra.neg_mem _ ha, (map_neg _ _).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, Subalgebra.mul_mem _ ha hb, (map_mul _ _ _).symm⟩

/-- The free part lies in the subfield of the non-dependent variables. -/
theorem freeField_le_ND :
    freeField rep k J dep ≤ Subfield.closure {x | ∃ w ∈ NDv k J dep, x = FQ.fvar (k + J) w} := by
  refine Subfield.closure_le.mpr ?_
  rintro y (⟨c, rfl⟩ | ⟨i, hi, hnd, rfl⟩)
  · have h := NL.liftFn_mem_GF k J c
    refine Subfield.closure_le.mpr ?_ h
    rintro _ ⟨w, hw, rfl⟩
    refine Subfield.subset_closure ⟨w, fun j _ => ?_, rfl⟩
    have : (w : ℕ) < k + 1 := hw
    unfold symVar; omega
  · show (symsFQ k J).getD i 0 ∈ _
    rw [NL.symsFQ_getD hi]
    refine Subfield.subset_closure ⟨_, fun j hj h => hnd ?_, rfl⟩
    simp only [symVar] at h
    rwa [show i = j by omega]

theorem freeField_rep {y : FQ (k + J)} (hy : y ∈ freeField rep k J dep) :
    ∃ a ∈ supported ℤ (NDv k J dep), ∃ b ∈ supported ℤ (NDv k J dep), b ≠ 0 ∧
      y = evF (k + J) a / evF (k + J) b := by
  obtain ⟨u, hu, v, hv, huv⟩ := Subfield.mem_closure_iff.mp (freeField_le_ND rep k J dep hy)
  obtain ⟨a, ha, rfl⟩ := subring_closure_rep k J dep hu
  obtain ⟨b, hb, rfl⟩ := subring_closure_rep k J dep hv
  by_cases hb0 : b = 0
  · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
    rw [← huv, hb0]; simp
  · exact ⟨a, ha, b, hb, hb0, huv.symm⟩

/-- Every element of `R_D` is a polynomial over a non-dependent denominator. -/
theorem radRing_rep {y : FQ (k + J)} (hy : y ∈ radRing rep k J dep) :
    ∃ a, ∃ b ∈ supported ℤ (NDv k J dep), b ≠ 0 ∧ y = evF (k + J) a / evF (k + J) b := by
  have hne : ∀ b : MvPolynomial (Fin (k + J + 1)) ℤ, b ≠ 0 → evF (k + J) b ≠ 0 :=
    fun b hb => evF_ne_zero hb
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, hj, rfl⟩
    · obtain ⟨a, -, b, hb, hb0, rfl⟩ := freeField_rep rep k J dep hx
      exact ⟨a, b, hb, hb0, rfl⟩
    · refine ⟨if h : symVar k j < k + J + 1 then X ⟨symVar k j, h⟩ else 0, 1, Subalgebra.one_mem _,
        one_ne_zero, ?_⟩
      show (symsFQ k J).getD j 0 = _
      rw [RadDyn.symsFQ_getD]
      unfold RadDyn.fv
      split_ifs <;> simp [evF]
  | zero => exact ⟨0, 1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | one => exact ⟨1, 1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, hb0, rfl⟩ := hx; obtain ⟨c, d, hd, hd0, rfl⟩ := hy
    refine ⟨a * d + c * b, b * d, Subalgebra.mul_mem _ hb hd, mul_ne_zero hb0 hd0, ?_⟩
    rw [div_add_div _ _ (hne b hb0) (hne d hd0), map_add, map_mul, map_mul, map_mul]; ring_nf
  | neg x _ hx =>
    obtain ⟨a, b, hb, hb0, rfl⟩ := hx
    exact ⟨-a, b, hb, hb0, by simp [neg_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, hb0, rfl⟩ := hx; obtain ⟨c, d, hd, hd0, rfl⟩ := hy
    exact ⟨a * c, b * d, Subalgebra.mul_mem _ hb hd, mul_ne_zero hb0 hd0, by
      rw [div_mul_div_comm, map_mul, map_mul]⟩

end Psi
section PsiDef
variable (rep : FQRep) (k J : ℕ) (dep : List ℕ)

theorem fvar_mem_radRing (w : Fin (k + J + 1)) : FQ.fvar (k + J) w ∈ radRing rep k J dep := by
  by_cases hw : (w : ℕ) < k + 1
  · have := liftFn_fvar k J ⟨w, hw⟩
    have hm := ι_mem_freeField rep k J dep (FQ.fvar k ⟨w, hw⟩)
    refine freeField_le_radRing rep k J dep ?_
    convert hm using 1
    rw [show (cfFQ rep k J).ι = FQL.liftFn J from rfl, this]
  · obtain ⟨i, hi⟩ : ∃ i, (w : ℕ) = k + 1 + i := ⟨w - (k + 1), by omega⟩
    have hiJ : i < J := by have := w.2; omega
    have hσ : (cfFQ rep k J).σ.getD i 0 = FQ.fvar (k + J) w := by
      show (symsFQ k J).getD i 0 = _
      rw [NL.symsFQ_getD hiJ]; congr 1; exact Fin.ext hi.symm
    by_cases hd : i ∈ dep
    · rw [← hσ]; exact σ_mem_radRing rep k J dep hd
    · rw [← hσ]
      exact freeField_le_radRing rep k J dep (Subfield.subset_closure (Or.inr ⟨i, hiJ, hd, rfl⟩))

theorem evF_mem_radRing (a : MvPolynomial (Fin (k + J + 1)) ℤ) : evF (k + J) a ∈ radRing rep k J dep := by
  induction a using MvPolynomial.induction_on with
  | C z => simp only [evF, coe_eval₂Hom, eval₂_C]; exact intCast_mem _ z
  | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
  | mul_X p w hp =>
    rw [map_mul]
    refine Subring.mul_mem _ hp ?_
    simp only [evF, coe_eval₂Hom, eval₂_X]
    exact fvar_mem_radRing rep k J dep w

theorem evF_mem_freeField {b : MvPolynomial (Fin (k + J + 1)) ℤ} (hb : b ∈ supported ℤ (NDv k J dep)) :
    evF (k + J) b ∈ freeField rep k J dep := by
  have hle : Subring.closure {x | ∃ w ∈ NDv k J dep, x = FQ.fvar (k + J) w} ≤
      (freeField rep k J dep).toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    refine otherSubD_le_freeField rep k J dep (Subfield.subset_closure ⟨w, fun h => ?_, rfl⟩)
    obtain ⟨j, hj, hjw⟩ := List.mem_map.mp h
    exact hw j hj hjw.symm
  refine hle ?_
  rw [supported_eq_adjoin_X] at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    simp only [evF, coe_eval₂Hom, eval₂_X]
    exact Subring.subset_closure ⟨w, hw, rfl⟩
  | algebraMap z => simp only [evF, algebraMap_eq, coe_eval₂Hom, eval₂_C]; exact intCast_mem _ z
  | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

end PsiDef

section PsiEx
variable (rep : FQRep) (k J : ℕ) (dep : List ℕ)

/-- The non-dependent, nonzero polynomials. -/
def NDmon : Submonoid (MvPolynomial (Fin (k + J + 1)) ℤ) where
  carrier := {b | b ∈ supported ℤ (NDv k J dep) ∧ b ≠ 0}
  one_mem' := ⟨Subalgebra.one_mem _, one_ne_zero⟩
  mul_mem' := fun ha hb => ⟨Subalgebra.mul_mem _ ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩

/-- **The reading `ψ` of `R_D`**: extends `κ'` on the free part and sends each dependent symbol to its
value (polynomial evaluation, `R_D` being a localization of `ℤ[X]` at the non-dependent polynomials). -/
theorem psi_exists (κ' : FQ (k + J) →+* ℂ) (s : ℕ → ℂ) :
    ∃ ψ : radRing rep k J dep →+* ℂ,
      (∀ y (hy : y ∈ radRing rep k J dep), y ∈ freeField rep k J dep → ψ ⟨y, hy⟩ = κ' y) ∧
      (∀ j ∈ dep, j < J → ∀ hj : (cfFQ rep k J).σ.getD j 0 ∈ radRing rep k J dep, ψ ⟨_, hj⟩ = s j) := by
  classical
  set evR : MvPolynomial (Fin (k + J + 1)) ℤ →+* radRing rep k J dep :=
    (evF (k + J)).codRestrict _ (evF_mem_radRing rep k J dep) with hevR
  letI : Algebra (MvPolynomial (Fin (k + J + 1)) ℤ) (radRing rep k J dep) := evR.toAlgebra
  have halg : ∀ a, (algebraMap (MvPolynomial (Fin (k + J + 1)) ℤ) (radRing rep k J dep) a : FQ (k + J)) =
      evF (k + J) a := fun a => rfl
  have hloc : IsLocalization (NDmon k J dep) (radRing rep k J dep) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb, hb0⟩
      have hF := evF_mem_freeField rep k J dep hb
      have hinv : (evF (k + J) b)⁻¹ ∈ radRing rep k J dep :=
        freeField_le_radRing rep k J dep (Subfield.inv_mem _ hF)
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
      show evF (k + J) b * (evF (k + J) b)⁻¹ = 1
      exact mul_inv_cancel₀ (evF_ne_zero hb0)
    · rintro ⟨y, hy⟩
      obtain ⟨a, b, hb, hb0, rfl⟩ := radRing_rep rep k J dep hy
      refine ⟨(a, ⟨b, hb, hb0⟩), Subtype.ext ?_⟩
      show evF (k + J) a / evF (k + J) b * evF (k + J) b = evF (k + J) a
      exact div_mul_cancel₀ _ (evF_ne_zero hb0)
    · intro x y hxy
      refine ⟨1, ?_⟩
      have := congrArg Subtype.val hxy
      rw [halg, halg] at this
      rw [evF_injective this]
  set vals : Fin (k + J + 1) → ℂ := fun w =>
    if ∃ j ∈ dep, (w : ℕ) = symVar k j then s ((w : ℕ) - (k + 1)) else κ' (FQ.fvar (k + J) w) with hvals
  set ev := eval₂Hom (Int.castRingHom ℂ) vals with hev
  have hevND : ∀ b ∈ supported ℤ (NDv k J dep), ev b = κ' (evF (k + J) b) := by
    intro b hb
    rw [supported_eq_adjoin_X] at hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have : ¬ ∃ j ∈ dep, (w : ℕ) = symVar k j := fun ⟨j, hj, h⟩ => hw j hj h
      simp [hev, hvals, this, evF]
    | algebraMap z => simp [hev, evF]
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  have hg : ∀ y : NDmon k J dep, IsUnit (ev y) := by
    rintro ⟨b, hb, hb0⟩
    rw [isUnit_iff_ne_zero]
    show ev b ≠ 0
    rw [hevND b hb]
    exact (map_ne_zero κ').mpr (evF_ne_zero hb0)
  refine ⟨IsLocalization.lift (M := NDmon k J dep) hg, ?_, ?_⟩
  · intro y hy hyF
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := freeField_rep rep k J dep hyF
    have hmul : (⟨_, hy⟩ : radRing rep k J dep) * algebraMap _ _ b = algebraMap _ _ a :=
      Subtype.ext (by show _ * evF (k + J) b = evF (k + J) a; exact div_mul_cancel₀ _ (evF_ne_zero hb0))
    have := congrArg (IsLocalization.lift (M := NDmon k J dep) hg) hmul
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, hevND a ha, hevND b hb] at this
    rw [map_div₀, eq_div_iff ((map_ne_zero κ').mpr (evF_ne_zero hb0)), this]
  · intro j hj hjJ hσ
    have hw : symVar k j < k + J + 1 := by unfold symVar; omega
    have he : (⟨_, hσ⟩ : radRing rep k J dep) = algebraMap (MvPolynomial (Fin (k + J + 1)) ℤ)
        (radRing rep k J dep) (X (⟨symVar k j, hw⟩ : Fin (k + J + 1))) := by
      apply Subtype.ext
      show (symsFQ k J).getD j 0 = evF (k + J) (X (⟨symVar k j, hw⟩ : Fin (k + J + 1)))
      rw [NL.symsFQ_getD hjJ]
      simp [evF, symVar]
    rw [he, IsLocalization.lift_eq]
    simp only [hev, hvals, coe_eval₂Hom, eval₂_X]
    rw [if_pos ⟨j, hj, rfl⟩]
    congr 1; unfold symVar; omega

end PsiEx

end Risch.S2b

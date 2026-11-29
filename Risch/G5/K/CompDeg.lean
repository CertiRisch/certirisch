import Risch.G5.K.RiemReduced
import Risch.G5.K.RedPrincipal2
import Risch.G5.K.RiemTorsRed
import Risch.GC.K.G4b

/-!
# G5c milestone 4 (C5a-2, ADR 0038 amendment F): degrees on `Risch.GC.K.Place C` (via `liftDivK` and `redDivσ`)

* `degK_liftDiv_eq_redDiv`: the pullback and the reduction have the same degree (`Σ D(v)·#pts(v)`).
* `degK_liftDiv_eq_of_principal`: `D = E + (a)` gives `deg D = deg E` (`degK_liftDiv_nonnegσ` for `a`
  and `a⁻¹`).
* `redDiv_nonneg`, `eq_zero_of_degK_redDiv`: reduction keeps `E ≥ 0`, and an effective divisor of
  degree `0` is `0` (each place has a point).
* `redPt_eq_of_redDiv`: if `E ≥ 0` reduces to `d·Q̄`, every point over every place of `E` reduces to
  `Q̄`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime] (σ₀ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : (Poly K)} (hf : Risch.GC.K.superF C = some f)
  (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
lemma degK_ptsK_eq (v : Risch.GC.K.Place C) :
    degK (ptsKσ (embσ σ₀) C f v) = ({P | OverPlσ (embσ σ₀) C f v P}.ncard : ℤ) := by
  classical
  have hfin := overPl_finiteσ C hf gw hgw (embσ σ₀) v
  rw [ptsKσ, dif_pos hfin, degK, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  simp only [Finsupp.sum_single_index, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Set.ncard_eq_toFinset_card _ hfin]

include hf gw hgw in
/-- **The pullback and the reduction have the same degree.** -/
lemma degK_liftDiv_eq_redDiv (D : Risch.GC.K.Divisor C) :
    degK (liftDivK (embσ σ₀) C f D) = degK (redDivσ σ₀ C f D) := by
  rw [degK_redDivσ, liftDivK, Finsupp.sum, degK, ← Finsupp.sum_finsetSum_index (fun _ => rfl)
    (fun _ _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, ← degK,
    degK_ptsK_eq σ₀ C hf gw hgw]

lemma liftDiv_sub (D E : Risch.GC.K.Divisor C) :
    liftDivK (embσ σ₀) C f (D - E) = liftDivK (embσ σ₀) C f D - liftDivK (embσ σ₀) C f E := by
  rw [sub_eq_add_neg, liftDiv_addσ, ← neg_one_smul ℤ E, liftDiv_zsmulσ, neg_one_smul, ← sub_eq_add_neg]

lemma degK_sub' {Kc : Type*} (A B : PtK Kc →₀ ℤ) : degK (A - B) = degK A - degK B := by
  rw [sub_eq_add_neg, degK_add, ← neg_one_smul ℤ B, degK_zsmul]; ring

include hf gw hgw in
/-- **Principal divisors have degree `0`** (on the pullback). -/
lemma degK_liftDiv_eq_of_principal (hgcd : Nat.gcd C.n f.natDegree = 1) (D E : Risch.GC.K.Divisor C)
    (a : FF C) (h : Risch.GC.K.PrincipalRel C D E a) :
    degK (liftDivK (embσ σ₀) C f D) = degK (liftDivK (embσ σ₀) C f E) := by
  obtain ⟨ha0, hv⟩ := h
  have h1 : a ∈ Risch.GC.K.LSpace C (E - D) := fun q => by rw [hv q]; simp
  have h2 : a⁻¹ ∈ Risch.GC.K.LSpace C (D - E) := fun q => by
    rw [Risch.GC.K.Place.val_inv, hv q, ← WithZero.exp_neg]; simp
  have d1 := degK_liftDiv_nonnegσ C hf gw hgw hgcd (embσ σ₀) _ a h1 ha0
  have d2 := degK_liftDiv_nonnegσ C hf gw hgw hgcd (embσ σ₀) _ a⁻¹ h2 (inv_ne_zero ha0)
  rw [liftDiv_sub, degK_sub'] at d1 d2
  linarith

lemma ptsRed_nonneg (v : Risch.GC.K.Place C) (Q : PtK 𝓀[𝕂]) : 0 ≤ ptsRedσ σ₀ C f v Q := by
  classical
  unfold ptsRedσ
  split_ifs with h
  · rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun P _ => by rw [Finsupp.single_apply]; split_ifs <;> simp
  · simp

/-- **Reduction keeps effectivity.** -/
lemma redDiv_nonneg (E : Risch.GC.K.Divisor C) (hE : 0 ≤ E) : 0 ≤ redDivσ σ₀ C f E := by
  classical
  intro Q
  rw [Finsupp.coe_zero, Pi.zero_apply, redDiv_applyσ σ₀ C f E Q E.support subset_rfl]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hE v) (ptsRed_nonneg σ₀ C v Q)

include hf gw hgw in
/-- **An effective divisor of degree `0` is `0`.** -/
lemma eq_zero_of_degK_redDiv (E : Risch.GC.K.Divisor C) (hE : 0 ≤ E) (h0 : degK (redDivσ σ₀ C f E) = 0) :
    E = 0 := by
  classical
  rw [degK_redDivσ, Finsupp.sum] at h0
  have hterm : ∀ v ∈ E.support,
      0 ≤ E v * ({P | OverPlσ (embσ σ₀) C f v P}.ncard : ℤ) := by
    intro v _
    exact mul_nonneg (hE v) (Nat.cast_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0
  ext v
  by_contra hne
  have hv : v ∈ E.support := Finsupp.mem_support_iff.2 hne
  have h1 : (1 : ℤ) ≤ ({P | OverPlσ (embσ σ₀) C f v P}.ncard : ℤ) := by
    rw [← degK_ptsK_eq σ₀ C hf gw hgw]; exact one_le_degK_ptsKσ C hf gw hgw (embσ σ₀) v
  have := hz v hv
  rcases mul_eq_zero.1 this with h | h
  · exact hne h
  · rw [h] at h1; exact absurd h1 (by norm_num)

include hf gw hgw in
/-- **Every point over a place of `E` reduces to `Q̄`** when `E ≥ 0` reduces to `d·Q̄`. -/
lemma redPt_eq_of_redDiv (E : Risch.GC.K.Divisor C) (hE : 0 ≤ E) (d : ℤ) (Q₀ : PtK 𝓀[𝕂])
    (hred : redDivσ σ₀ C f E = d • Finsupp.single Q₀ 1) (v : Risch.GC.K.Place C) (hv : E v ≠ 0)
    (P : PtK 𝕂) (hP : OverPlσ (embσ σ₀) C f v P) : redPt P = Q₀ := by
  classical
  have hfin := overPl_finiteσ C hf gw hgw (embσ σ₀) v
  have hpos : 1 ≤ ptsRedσ σ₀ C f v (redPt P) := by
    rw [ptsRed_applyσ σ₀ C f v hfin]
    have hmem : P ∈ hfin.toFinset.filter (fun P' => redPt P' = redPt P) :=
      Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hP, rfl⟩
    have hc := Finset.card_pos.2 ⟨P, hmem⟩
    exact_mod_cast hc
  have hvs : v ∈ E.support := Finsupp.mem_support_iff.2 hv
  have hge : E v * ptsRedσ σ₀ C f v (redPt P) ≤ redDivσ σ₀ C f E (redPt P) := by
    rw [redDiv_applyσ σ₀ C f E _ E.support subset_rfl]
    exact Finset.single_le_sum (f := fun w => E w * ptsRedσ σ₀ C f w (redPt P))
      (fun w _ => mul_nonneg (hE w) (ptsRed_nonneg σ₀ C w _)) hvs
  have hEv : 1 ≤ E v := by have := hE v; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
  have hne : redDivσ σ₀ C f E (redPt P) ≠ 0 := by nlinarith
  rw [hred] at hne
  by_contra hQ
  apply hne
  rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hQ), smul_zero]

end Risch.G5.K

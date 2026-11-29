import Risch.G5.K.RedGood2
import Risch.G5.Base.RedSpecBI
import Risch.G5.Base.RedFibre

/-!
# ADR 0058 part A S2: D-S1 at branch points and at `∞`, through `σ₀` (G5 `RedSpecBI` over `K`)

`main`'s `ds1_norms`, `specialization_branch`, `specialization_inf` with the readings through
`σ₀ : K →+* ℚ_[R.p]` at a service prime `R` (`R.Realizes σ₀`): `toKK` is `toKKσ (embσ σ₀)`, `redPoly` is
`redPolyσ σ₀`, `goodRed5 p` is `goodRed5K R`, `pInt p`/`pUnit p` are `pIntK R`/`pUnitK R`. The facts over
`𝕂` only (`redP_eq_C_mul_finRed`, `rootMultiplicity_redP`, `natDegree_redP`, `finsum_fullFibres`) are
`main`'s, moved to `Risch.G5.Base`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly Valued Risch.JacK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section DS1

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

variable {n : ℕ} {f : Poly K} {gw : GoodWK K} (hgood : goodRed5K R n f gw = true)
  (hgcd : Nat.gcd n f.natDegree = 1) (b : Fin n → Polynomial K)
  (hb : ∀ k i, pIntK R ((b k).coeff i) = true) (hb0 : ∃ k i, pUnitK R ((b k).coeff i) = true)
include hR hgood hgcd hb hb0

/-- The norms over `𝕂` and over `k` are nonzero, and the second is the reduction of the first. -/
lemma ds1_normsσ :
    G5.nrmK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) ≠ 0 ∧
      G5.nrmK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) ≠ 0 ∧
      redP (G5.nrmK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k))) =
        G5.nrmK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) ∧
      IntPoly (G5.nrmK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k))) := by
  obtain ⟨hmod, hf, -, -, -, -⟩ := goodRed5_unpackK R hgood
  have hn1 : 1 ≤ n := by have := G5.two_le_of_mod n hmod; omega
  have hfi := qInt_toPolyσ R hR f hf
  have hbi : ∀ k, QIntσ σ₀ (b k) := fun k => qInt_of_pIntσ R hR _ (hb k)
  obtain ⟨a, ha, ha2⟩ := exists_simple_root_Kσ R σ₀ hgood hgcd
  obtain ⟨ab, hab, hab2⟩ := exists_simple_root_redσ R hR hgood hgcd
  exact ⟨G5.nrmK_ne_zero n hn1 _ a ha ha2 _ (toKK_ne_zero_of_pUnitσ R hR b hb0),
    G5.nrmK_ne_zero n hn1 _ ab hab hab2 _ (redPoly_ne_zero_of_pUnitσ R hR b hb0),
    redP_nrmKσ σ₀ n _ hfi b hbi, intPoly_nrmKσ σ₀ n _ hfi b hbi⟩

/-- **D-S1 at a branch point `(ξ̄, 0)` of `C̄`.** -/
theorem specialization_branchσ (ξb : 𝓀[𝕂])
    (hPb : G5.onCurveK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (some (ξb, 0))) :
    G5.ordK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) (some (ξb, 0)) =
      ∑ᶠ (P : G5.PtK 𝕂) (_ : G5.onCurveK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧
          G5.redPt P = some (ξb, 0)),
        G5.ordK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := by
  classical
  obtain ⟨hmod, hf, -, -, -, -⟩ := goodRed5_unpackK R hgood
  have hn1 : 1 ≤ n := by have := G5.two_le_of_mod n hmod; omega
  have hfi := qInt_toPolyσ R hR f hf
  obtain ⟨hN, hNb, hred, hNi⟩ := ds1_normsσ R hR hgood hgcd b hb hb0
  set F := toKKσ (embσ σ₀) (CPolynomial.toPoly f)
  set N := G5.nrmK n F (fun k => toKKσ (embσ σ₀) (b k))
  have hFi : IntPoly F := intPoly_toKKσ σ₀ _ hfi
  have hFb : (redPolyσ σ₀ (CPolynomial.toPoly f)).eval ξb = 0 := by
    have := hPb; simp only [G5.onCurveK] at this; rw [← this, zero_pow (by omega)]
  have hcond : ∀ ξ η : 𝕂, (G5.onCurveK n F (some (ξ, η)) ∧ G5.redPt (some (ξ, η)) = some (ξb, 0)) ↔
      (η ^ n = F.eval ξ ∧ (‖ξ‖ ≤ 1 ∧ rd ξ = ξb)) := by
    intro ξ η
    simp only [G5.onCurveK, G5.redPt]
    constructor
    · rintro ⟨hη, h⟩
      split_ifs at h with hξ
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨hη, hξ, h.1⟩
    · rintro ⟨hη, hξ, hrd⟩
      refine ⟨hη, ?_⟩
      rw [if_pos hξ]
      have hev : rd (F.eval ξ) = 0 := by
        rw [rd_eval hFi hξ, hrd]; exact hFb
      have hFξ : ‖F.eval ξ‖ < 1 := (rd_eq_zero_iff (norm_eval_le_one hFi hξ)).1 hev
      have hη1 : ‖η‖ < 1 := by
        rw [← hη, norm_pow] at hFξ
        exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 hFξ
      rw [(rd_eq_zero_iff hη1.le).2 hη1, hrd]
  rw [G5.finsum_fullFibres n (G5.natCast_ne_zero_K n hmod) F _ hN _ (fun ξ => ‖ξ‖ ≤ 1 ∧ rd ξ = ξb) hcond,
    if_neg (by simp [G5.redPt]), zero_add, G5.ordK_branch_eq n _ _ ξb hNb, ← hred,
    G5.rootMultiplicity_redP N hNi (by rw [hred]; exact hNb)]
  simp only [finRoots, Multiset.filter_filter]
  congr 3
  exact Multiset.filter_congr fun a _ => and_comm

/-- **D-S1 at `∞`.** -/
theorem specialization_infσ :
    G5.ordK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) none =
      ∑ᶠ (P : G5.PtK 𝕂) (_ : G5.onCurveK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧
          G5.redPt P = none),
        G5.ordK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := by
  classical
  obtain ⟨hmod, -, -, -, -, -⟩ := goodRed5_unpackK R hgood
  obtain ⟨hN, hNb, hred, hNi⟩ := ds1_normsσ R hR hgood hgcd b hb hb0
  set F := toKKσ (embσ σ₀) (CPolynomial.toPoly f)
  set N := G5.nrmK n F (fun k => toKKσ (embσ σ₀) (b k))
  have hcond : ∀ ξ η : 𝕂, (G5.onCurveK n F (some (ξ, η)) ∧ G5.redPt (some (ξ, η)) = none) ↔
      (η ^ n = F.eval ξ ∧ ¬ ‖ξ‖ ≤ 1) := by
    intro ξ η
    simp only [G5.onCurveK, G5.redPt]
    split_ifs with hξ <;> simp [hξ]
  rw [G5.finsum_fullFibres n (G5.natCast_ne_zero_K n hmod) F _ hN _ (fun ξ => ¬ ‖ξ‖ ≤ 1) hcond,
    if_pos (by simp [G5.onCurveK, G5.redPt])]
  have hL : G5.ordK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) none =
      ((-((N.roots.filter fun α => ‖α‖ ≤ 1).card : ℤ) : ℤ) : WithTop ℤ) := by
    rw [G5.ordK, if_neg hNb, ← hred, G5.natDegree_redP N hNi (by rw [hred]; exact hNb), finRoots]
  have hR' : G5.ordK n F (fun k => toKKσ (embσ σ₀) (b k)) none = ((-(N.roots.card : ℤ) : ℤ) : WithTop ℤ) := by
    rw [G5.ordK, if_neg (show G5.nrmK n F (fun k => toKKσ (embσ σ₀) (b k)) ≠ 0 from hN),
      IsAlgClosed.card_roots_eq_natDegree]
  have hsplit : (N.roots.card : ℤ) = ((N.roots.filter fun α => ‖α‖ ≤ 1).card : ℤ) +
      ((N.roots.filter fun α => ¬ ‖α‖ ≤ 1).card : ℤ) := by
    rw [← Nat.cast_add, ← Multiset.card_add, Multiset.filter_add_not]
  rw [hL, hR', ← WithTop.coe_add]
  congr 1
  have h' : ((Multiset.filter (fun ξ => ¬‖ξ‖ ≤ 1)
      (G5.nrmK n F fun k => toKKσ (embσ σ₀) (b k)).roots).card : ℤ) =
      ((N.roots.filter fun α => ¬ ‖α‖ ≤ 1).card : ℤ) := rfl
  omega

end DS1

end Risch.G5.K

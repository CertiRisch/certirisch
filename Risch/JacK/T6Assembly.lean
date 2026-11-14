import Risch.JacK.LemmaR
import Risch.JacK.KernelCore

/-!
# ADR 0027 K5 (T8, Steps 6–8): T6 assembled with Lemma R

`t6_assembly`: finite discs `Fin r` and the disc at `∞` (`Fin r ⊕ Unit`), columns at positions
`pos i l`; T6 (`kernel_core`) with the rank hypothesis from `hrank_std` through the column
re-indexing `colsTotalEquiv` (`hrank_transfer`). Every `Δ = 0`.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PSQ" => PowerSeries ℚ_[p]
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The number of columns of a disc: `m i` at finite discs, `t` at `∞`. -/
def mmOf {r : ℕ} (m : Fin r → ℕ) (t : ℕ) : Fin r ⊕ Unit → ℕ
  | Sum.inl i => m i
  | Sum.inr _ => t

/-- The column set of a disc. -/
def colsOf {r : ℕ} (m : Fin r → ℕ) (t : ℕ) (pos : Fin r ⊕ Unit → ℕ → ℕ) (i : Fin r ⊕ Unit) :
    Finset ℕ := (Finset.range (mmOf m t i)).image (pos i)

/-- The columns of a disc, as `Fin (mm i)`. -/
noncomputable def colsEquiv {r : ℕ} (m : Fin r → ℕ) (t : ℕ) (pos : Fin r ⊕ Unit → ℕ → ℕ)
    (hpos : ∀ i, Function.Injective (pos i)) (i : Fin r ⊕ Unit) :
    Fin (mmOf m t i) ≃ colsOf m t pos i :=
  Equiv.ofBijective (fun l => ⟨pos i l, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
    ⟨fun l l' h => Fin.ext (hpos i (congrArg Subtype.val h)), fun ⟨n, hn⟩ => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
      exact ⟨⟨l, Finset.mem_range.1 hl⟩, rfl⟩⟩

lemma colsEquiv_apply {r : ℕ} (m : Fin r → ℕ) (t : ℕ) (pos : Fin r ⊕ Unit → ℕ → ℕ)
    (hpos : ∀ i, Function.Injective (pos i)) (i : Fin r ⊕ Unit) (l : Fin (mmOf m t i)) :
    ((colsEquiv m t pos hpos i l : colsOf m t pos i) : ℕ) = pos i l := rfl

/-- The column index type, re-indexed for `hrank_std`. -/
noncomputable def colsTotalEquiv {r : ℕ} (m : Fin r → ℕ) (t : ℕ) (pos : Fin r ⊕ Unit → ℕ → ℕ)
    (hpos : ∀ i, Function.Injective (pos i)) :
    (Σ i, colsOf m t pos i) ≃ (Σ i : Fin r, Fin (m i)) ⊕ Fin t :=
  (Equiv.sumSigmaDistrib _).trans <| Equiv.sumCongr
    (Equiv.sigmaCongrRight fun i => (colsEquiv m t pos hpos (Sum.inl i)).symm)
    ((Equiv.uniqueSigma fun u : Unit => colsOf m t pos (Sum.inr u)).trans
      (colsEquiv m t pos hpos (Sum.inr ())).symm)

/-- **T6 assembled** (Steps 6–8 with Lemma R): finite discs `Fin r` and the disc at `∞`, columns at
positions `pos i l`, column coefficients in standard form at the columns (`colF` at finite centres
distinct mod `p`, `colInf` at `∞`), `Σ m + t ≤ g`: every `Δ = 0`. -/
theorem t6_assembly {r t g : ℕ} (hg : 1 ≤ g) (κ : Fin r ⊕ Unit → ℚ_[p]) (hκ : ∀ i, ‖κ i‖ = 1)
    (ℓ Δ : Fin r ⊕ Unit → PSQ) (m : Fin r → ℕ) (pos : Fin r ⊕ Unit → ℕ → ℕ)
    (hpos : ∀ i, Function.Injective (pos i))
    (c : Fin r ⊕ Unit → Fin g → ℕ → ℚ_[p]) (hc : ∀ i j n, ‖c i j n‖ ≤ 1)
    (hsupp : ∀ i n, n ∉ colsOf m t pos i → PowerSeries.coeff n (Δ i) = 0)
    (hΔ1 : ∀ i, Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (Δ i))
    (hcong : ∀ μ : ℕ, 1 ≤ μ → ∀ i, Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (Δ i) →
      Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ℓ i + Δ i))
    (hsum : ∀ i j, Summable (fun n => c i j n * PowerSeries.coeff n (ℓ i)))
    (hΛ : ∀ j, ∑ i, κ i * ∑' n, c i j n * PowerSeries.coeff n (ℓ i) = 0)
    (z0 : Fin r → ℤ_[p]) (hz0 : Function.Injective fun i => red (z0 i))
    (U u : Fin r → PowerSeries ℤ_[p])
    (hU : ∀ i, IsUnit (PowerSeries.constantCoeff (U i))) (hu : ∀ i, IsUnit (PowerSeries.constantCoeff (u i)))
    (Uinf uinf : PowerSeries ℤ_[p]) (hUinf : IsUnit (PowerSeries.constantCoeff Uinf))
    (huinf : IsUnit (PowerSeries.constantCoeff uinf))
    (hcol : ∀ i (j : Fin g) (l : Fin (m i)),
      c (Sum.inl i) j (pos (Sum.inl i) l) = ((colF (z0 i) (U i) (u i) l (X ^ (j : ℕ)) : ℤ_[p]) : ℚ_[p]))
    (hcolinf : ∀ (j : Fin g) (l : Fin t),
      c (Sum.inr ()) j (pos (Sum.inr ()) l) = ((colInf (g - 1) Uinf uinf l (X ^ (j : ℕ)) : ℤ_[p]) : ℚ_[p]))
    (hm : ∑ i, m i + t ≤ g) :
    ∀ i, Δ i = 0 := by
  classical
  refine kernel_core κ hκ c hc ℓ Δ (colsOf m t pos) hsupp hΔ1
    (fun μ hμ hall i => hcong μ hμ i (hall i)) hsum hΛ ?_
  set κ' : ((Σ i : Fin r, Fin (m i)) ⊕ Fin t) → ℚ_[p] := fun col => match col with
    | Sum.inl ⟨i, _⟩ => κ (Sum.inl i)
    | Sum.inr _ => κ (Sum.inr ())
  have hκ' : ∀ col, ‖κ' col‖ = 1 := fun col => by rcases col with ⟨i, l⟩ | l <;> exact hκ _
  refine hrank_transfer (colsTotalEquiv m t pos hpos) (fun col j => κ col.1 * c col.1 j col.2)
    (fun col j => κ' col * ((stdCol (t := t) g z0 m U u Uinf uinf col (X ^ (j : ℕ)) : ℤ_[p]) : ℚ_[p]))
    ?_ (hrank_std hg z0 hz0 m hm U u hU hu Uinf uinf hUinf huinf κ' hκ')
  rintro ⟨i | ⟨⟩, x⟩ j
  · set l := (colsEquiv m t pos hpos (Sum.inl i)).symm x
    have hx : (x : ℕ) = pos (Sum.inl i) l := by
      rw [← colsEquiv_apply m t pos hpos, Equiv.apply_symm_apply]
    show κ (Sum.inl i) * c (Sum.inl i) j x = κ (Sum.inl i) * _
    rw [hx, hcol i j l]
    rfl
  · set l := (colsEquiv m t pos hpos (Sum.inr ())).symm x
    have hx : (x : ℕ) = pos (Sum.inr ()) l := by
      rw [← colsEquiv_apply m t pos hpos, Equiv.apply_symm_apply]
    show κ (Sum.inr ()) * c (Sum.inr ()) j x = κ (Sum.inr ()) * _
    rw [hx, hcolinf j l]
    rfl

end Risch.JacK

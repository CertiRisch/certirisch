import Risch.TB.NL.SatG
import Risch.TB.NL.SatN
import Risch.Const.ModelK

/-!
# ADR 0063 step 2: the points of pieces at every level

A piece at level `0` is a polynomial in `x` over `K`; its points are the irreducible factors of its
`κ`-image in `ℂ[X]`. A piece at level `ℓ + 1` is a polynomial in `t_ℓ` over level `ℓ`; its points are
the irreducible factors of its model image over `MO ℂ ℓ`, tagged with `ℓ`. The root-set axioms hold
at every level (`rsAxL0`, `rsAxLs`), and the tag keeps points of different levels apart.
-/

open Polynomial CompPoly

namespace Risch.TB.NL

open Risch Risch.S2 Risch.TB.BC Risch.TB.Sat

set_option linter.unusedSectionVars false

/-- The points: level-`0` factors, and level-`ℓ + 1` factors tagged with `ℓ`. -/
abbrev Pt := ℂ[X] ⊕ (Σ ℓ : ℕ, (MO ℂ ℓ)[X])

noncomputable instance : DecidableEq Pt := Classical.decEq _

noncomputable instance (ℓ : ℕ) : DecidableEq (MO ℂ ℓ) := Classical.decEq _

instance (ℓ : ℕ) : CharZero (MO ℂ ℓ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (MO ℂ ℓ)).injective

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
  (φ : K₀ →+* K) (κ : K₀ →+* ℂ)

/-- The points of a level-`0` polynomial. -/
noncomputable def rs0 (a : Poly K) : Finset Pt := (rsG φ κ a).image Sum.inl

/-- The points of a level-`ℓ + 1` polynomial. -/
noncomputable def rsS (ℓ : ℕ) (a : Poly (LvlK K ℓ)) : Finset Pt :=
  (rsG (LvlK.mapRH φ ℓ) (Risch.S2.embK ℂ κ ℓ) a).image fun q => Sum.inr ⟨ℓ, q⟩

/-- **The points of a piece.** -/
noncomputable def rsP : Piece K → Finset Pt
  | ⟨0, a⟩ => rs0 φ κ a
  | ⟨ℓ + 1, a⟩ => rsS φ κ ℓ a

/-- The root-set axioms survive an injective relabelling of the points. -/
theorem RSAx.map_inj {F : Type} [Field F] [DecidableEq F] {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {Q : Poly F → Prop} {rs : Poly F → Finset β} (h : RSAx Q rs) (f : β → γ)
    (hf : Function.Injective f) : RSAx Q (fun a => (rs a).image f) where
  gcd a b ha hb hn := by
    obtain ⟨h1, h2⟩ := h.gcd a b ha hb hn
    exact ⟨h1, by rw [h2, Finset.image_inter_of_injOn _ _ hf.injOn]⟩
  gcd0 a b ha hb hn := (Finset.disjoint_image hf).mpr (h.gcd0 a b ha hb hn)
  div a g ha hg hm hd := by
    obtain ⟨h1, h2⟩ := h.div a g ha hg hm hd
    exact ⟨h1, by rw [h2, Finset.image_sdiff _ _ hf]⟩
  ne a ha hn := (h.ne a ha hn).image f
  zero a hn := by rw [h.zero a hn, Finset.image_empty]

theorem rsAxL0 : RSAx (QG φ) (rs0 φ κ) :=
  RSAx.map_inj rsAxG Sum.inl Sum.inl_injective

theorem rsAxLs (ℓ : ℕ) : RSAx (QG (LvlK.mapRH φ ℓ)) (rsS φ κ ℓ) :=
  RSAx.map_inj (rsAxG (φ := LvlK.mapRH φ ℓ) (ψ := Risch.S2.embK ℂ κ ℓ)) _
    (fun x y h => by
      simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact h)

/-- Points of different levels are distinct. -/
theorem rs0_rsS_disj (ℓ : ℕ) (a : Poly K) (b : Poly (LvlK K ℓ)) : Disjoint (rs0 φ κ a) (rsS φ κ ℓ b) := by
  refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨q', -, h⟩ := Finset.mem_image.mp h2
  cases h

theorem rsS_rsS_disj {ℓ ℓ' : ℕ} (hne : ℓ ≠ ℓ') (a : Poly (LvlK K ℓ)) (b : Poly (LvlK K ℓ')) :
    Disjoint (rsS φ κ ℓ a) (rsS φ κ ℓ' b) := by
  refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨q', -, h⟩ := Finset.mem_image.mp h2
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
  exact hne h.1.symm

end Risch.TB.NL

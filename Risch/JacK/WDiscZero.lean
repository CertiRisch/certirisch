import Risch.JacK.WDisc
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# ADR 0027 K3 (M-1): the zero polynomial of `A + B·y` in a Weierstrass disc

At a Weierstrass centre `r` (`f(r) = 0`, `f′(r)` a unit) the parameter is `s = y` and
`x(s) = r + S(s²)` (`exists_wexp`). The zeros of `G(s) = A(x(s)) + s·B(x(s))` are found through the
norm `G(s)·G(−s) = Q(x(s))` (`Q = A² − B²f = κ·U^N`): with `Wt` the Weierstrass polynomial of
`Q(r + t)` (roots `α − r`, `α` the disc roots of `U`) and `M(w) = ∏_β (w − f(r + β))` over `Wt`'s roots
(a resultant, so over `ℤ_p`; `exists_norm_poly`), `Wt ∣ M(f(r + t))`, hence `Q(x(s)) = M(s²)·unit`.
The roots of `M(s²)` are `±V(α)`; `evAt` places `G`'s zeros on `V(α)`, so `G = W^N·h` with `W`'s roots
the points' `y`-coordinates (`wdisc_roots`).
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- **`M(w) = ∏_{β} (w − F(β))` over the roots of a monic `Wt` is defined over `ℤ_p`.** -/
theorem exists_norm_poly {Wt : ℤ_[p][X]} (hWt : Wt.Monic) (F : ℤ_[p][X]) :
    ∃ M : ℤ_[p][X], M.map ψ = ((Wt.map ψ).roots.map fun β => X - C ((F.map ψ).eval β)).prod := by
  set f : (ℤ_[p][X])[X] := Wt.map C
  set g : (ℤ_[p][X])[X] := C X - F.map C
  refine ⟨resultant f g Wt.natDegree F.natDegree, ?_⟩
  have hφ : (resultant f g Wt.natDegree F.natDegree).map ψ =
      mapRingHom ψ (resultant f g Wt.natDegree F.natDegree) := rfl
  rw [hφ, ← resultant_map_map]
  have hf : f.map (mapRingHom ψ) = (Wt.map ψ).map C := by
    simp only [f, Polynomial.map_map]
    congr 1
    ext a; simp
  have hg : g.map (mapRingHom ψ) = C X - (F.map ψ).map C := by
    simp only [g, Polynomial.map_sub, map_C, Polynomial.map_map, coe_mapRingHom, map_X]
    congr 2
    ext a; simp
  have hdeg : ((Wt.map ψ).map (C : 𝕂 →+* 𝕂[X])).natDegree = Wt.natDegree := by
    rw [(hWt.map ψ).natDegree_map, hWt.natDegree_map]
  have hsplit : ((Wt.map ψ).map (C : 𝕂 →+* 𝕂[X])).Splits := (IsAlgClosed.splits _).map _
  have hgdeg : (C X - (F.map ψ).map (C : 𝕂 →+* 𝕂[X])).natDegree ≤ F.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_map_le.trans natDegree_map_le
  rw [hf, hg, ← hdeg, resultant_eq_prod_eval _ _ _ hgdeg hsplit, ((hWt.map ψ).map C).leadingCoeff,
    one_pow, one_mul, (IsAlgClosed.splits (Wt.map ψ)).roots_map C, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp_apply, eval_sub, eval_C, eval_map, eval₂_at_apply]

/-- A polynomial over `ℤ_p` that is `∏ (X − β)` over points of the open disc is distinguished. -/
theorem dist_of_map_prod {P : ℤ_[p][X]} {R : Multiset 𝕂} (hR : ∀ β ∈ R, ‖β‖ < 1)
    (hP : P.map ψ = (R.map fun β => X - C β).prod) :
    P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ (P.map ψ).roots = R := by
  have hmonK : (P.map ψ).Monic := by
    rw [hP]; exact monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C β
  have hmon : P.Monic := by
    rw [Monic, leadingCoeff_map_of_injective psi_injective] at hmonK
    exact psi_injective (by rw [hmonK, map_one])
  have hdeg : P.natDegree = R.card := by
    rw [← natDegree_map_eq_of_injective psi_injective, hP,
      natDegree_multiset_prod_of_monic _ fun q hq => by
        obtain ⟨β, -, rfl⟩ := Multiset.mem_map.1 hq; exact monic_X_sub_C β]
    simp
  refine ⟨⟨⟨fun {n} hn => ?_⟩, hmon⟩, by rw [hP, roots_multiset_prod_X_sub_C]⟩
  have := (prod_X_sub_disc hR n).2 (by omega)
  rw [← hP, coeff_map, norm_algebraMap_zp] at this
  exact (IsLocalRing.mem_maximalIdeal _).2 (PadicInt.mem_nonunits.2 this)

/-- **`Wt ∣ M(F(t))`** for `M = ∏_β (w − F(β))` over `Wt`'s roots. -/
theorem dvd_norm_poly_comp {Wt F M : ℤ_[p][X]} (hWt : Wt.Monic)
    (hM : M.map ψ = ((Wt.map ψ).roots.map fun β => X - C ((F.map ψ).eval β)).prod) :
    Wt ∣ M.comp F := by
  rw [← map_dvd_map ψ psi_injective hWt, map_comp, hM, multiset_prod_comp, Multiset.map_map]
  conv_lhs => rw [(prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hWt.map ψ)
    IsAlgClosed.card_roots_eq_natDegree).symm]
  refine Multiset.prod_dvd_prod_of_dvd _ _ fun β _ => ?_
  simp only [Function.comp_apply, sub_comp, X_comp, C_comp]
  exact X_sub_C_dvd_sub_C_eval

end Risch.JacK

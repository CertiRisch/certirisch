import Risch.AlgC.M4.P6.RiemAff
import Risch.AlgC.M4.P6.RiemIdx
import Risch.G5.Base.RiemAux

/-!
# ADR 0062 P6: Riemann's inequality on P, helpers

- `bivLin`: `bivOfVec` as a `k`-linear map; `bivOfVec_map`;
- `topF_natDegree`, `card_rts`: `F_n(1, ·)` has degree `n` and, separable over an algebraically closed field,
  `n` roots;
- `ordAff_conjK`: affine orders are invariant under `ConjK` (through `k(ξ, η)`);
- `ordInf_conjK`: the same at infinity, for weight `≤ M`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial IntermediateField Risch.GC Risch.AlgC.M3 Risch.G5

section Lin

variable {k : Type} [Field k]

/-- `bivOfVec` as a `k`-linear map. -/
noncomputable def bivLin (n : ℕ) : (Fin n → k[X]) →ₗ[k] k[X][X] where
  toFun := bivOfVec
  map_add' a b := by simp [bivOfVec, Finset.sum_add_distrib]
  map_smul' c b := by
    simp only [bivOfVec, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.smul_monomial]

lemma bivOfVec_map {L : Type} [Field L] (φ : k →+* L) {n : ℕ} (b : Fin n → k[X]) :
    bivOfVec (fun i => (b i).map φ) = (bivOfVec b).map (mapRingHom φ) := by
  simp [bivOfVec, Polynomial.map_sum, Polynomial.map_monomial]

end Lin

section Top

variable {K : Type} [Field K]

lemma topF_coeff_n (n : ℕ) (F : K[X][X]) (hmon : F.coeff n = 1) : (topF n F).coeff n = 1 := by
  rw [topF, finsetSum_coeff, Finset.sum_eq_single n]
  · simp [hmon]
  · intro b _ hb; rw [coeff_monomial, if_neg hb]
  · simp

lemma topF_natDegree (n : ℕ) (F : K[X][X]) (hmon : F.coeff n = 1) : (topF n F).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [topF_coeff_n n F hmon]; exact one_ne_zero))
  rw [topF]
  refine (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
  exact (natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hi)

theorem card_rts [IsAlgClosed K] [DecidableEq K] (n : ℕ) (F : K[X][X]) (hmon : F.coeff n = 1)
    (hsep : (topF n F).Separable) : (topF n F).roots.toFinset.card = n := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
    topF_natDegree n F hmon]

end Top

end Risch.AlgC.M4.P6

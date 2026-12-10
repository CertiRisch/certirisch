import Risch.AlgC.M4.P6.FrobP
import Risch.AlgC.M4.P6.OrdInfRows

/-!
# ADR 0062 P6 (C, item (e)): clearing poles on P

`exists_clear_polesP`: for `D` whose affine support is algebraic over `k`, some `q ∈ k[x]`, `q ≠ 0`, has
`ordP(q) ≥ D` at every affine point of the curve (`q = ∏ minpoly(ξ)^{D(ξ,η)}`; `ordP(q) ≥ mult_ξ q` by `ordAff_C`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

variable {L k : Type} [Field L] [Field k] [Algebra k L]

theorem exists_clear_polesP (n : ℕ) (hn : 1 ≤ n) (F : L[X][X]) (hmon : F.Monic)
    (hsm : ∀ ξ η, evalAt F ξ η = 0 → evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0)
    (D : PtK3 L →₀ ℤ) (halg : ∀ ξ η, D (.inl (ξ, η)) ≠ 0 → IsIntegral k ξ) :
    ∃ q : k[X], q ≠ 0 ∧ ∀ ξ η, evalAt F ξ η = 0 → ((D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
      ordP n F (Risch.G5.cstK n (q.map (algebraMap k L))) (.inl (ξ, η)) := by
  classical
  set S := D.support.filter fun P => ∃ ξ η, P = .inl (ξ, η)
  let xOf : PtK3 L → L := fun P => Sum.elim Prod.fst (fun _ => 0) P
  let q : k[X] := ∏ P ∈ S, (minpoly k (xOf P)) ^ (D P).toNat
  have hmin : ∀ P ∈ S, IsIntegral k (xOf P) := fun P hP => by
    obtain ⟨hPs, ξ, η, rfl⟩ := Finset.mem_filter.1 hP
    exact halg ξ η (Finsupp.mem_support_iff.1 hPs)
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => pow_ne_zero _ (minpoly.ne_zero (hmin P hP))
  refine ⟨q, hq0, fun ξ η h0 => ?_⟩
  have hqL : q.map (algebraMap k L) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k L).injective).2 hq0
  show _ ≤ Risch.G5.ofENat (ordAff F (bivOfVec (Risch.G5.cstK n (q.map (algebraMap k L)))) ξ η)
  rw [bivOfVec_cstK n hn, ordAff_C F _ ξ η h0 (hsm ξ η h0) (hmon.map _).ne_zero hqL]
  by_cases hD : D (.inl (ξ, η)) ≤ 0
  · exact le_trans (WithTop.coe_le_coe.2 hD) (ofENat_nonneg _)
  push_neg at hD
  have hPS : (.inl (ξ, η) : PtK3 L) ∈ S := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hD.ne', ξ, η, rfl⟩
  have hint := hmin _ hPS
  -- `(X − ξ)^{D}` divides `q`
  have hdvd : (X - C ξ) ^ (D (.inl (ξ, η))).toNat ∣ q.map (algebraMap k L) := by
    have h1 : (X - C ξ) ∣ (minpoly k ξ).map (algebraMap k L) :=
      dvd_iff_isRoot.2 (by rw [IsRoot, eval_map, ← aeval_def]; exact minpoly.aeval k ξ)
    refine (pow_dvd_pow_of_dvd h1 _).trans ?_
    rw [← Polynomial.map_pow]
    exact Polynomial.map_dvd _ (Finset.dvd_prod_of_mem (fun P => (minpoly k (xOf P)) ^ (D P).toNat) hPS)
  have hle := (le_rootMultiplicity_iff hqL).2 hdvd
  have hm : 1 ≤ (F.map (evalRingHom ξ)).rootMultiplicity η :=
    (rootMultiplicity_pos (hmon.map _).ne_zero).2 h0
  have : ((D (.inl (ξ, η))).toNat : ℕ∞) ≤
      ((q.map (algebraMap k L)).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η : ℕ) := by
    exact_mod_cast hle.trans (Nat.le_mul_of_pos_right _ hm)
  have h2 := ofENat_mono_nat _ _ this
  rw [Int.toNat_of_nonneg hD.le] at h2
  exact_mod_cast h2

end Risch.AlgC.M4.P6

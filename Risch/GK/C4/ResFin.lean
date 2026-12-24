import Risch.GK.C4.Mono
import Risch.Algebraic.Generic.GC.C2.SeriesInv

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S4/S5, the finite halves

Ported from `Risch/GC/C4/ResFin.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

* `readFinC_red`: a reading is reduced (`0` or some `nred μ x`);
* `resFinC_monic`: `R_fin` is monic (`V` monic and squarefree);
* `fin_reading_root`: at each finite place, the reading `v` exists and some root `y ∈ K̄` of `R_fin` has
  `y = r ↔ v = e·r` (S1 pushed through an embedding `K(θ_w) → K̄`);
* **`resFin_mono_iff`**, **`resFin_lin_iff`**: `R_fin` is a monomial (resp. splits into linear factors over `K`) iff every
  finite reading is `0` (resp. rational).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding exists_emb readFinC_red readInfC_red resFinC_monic sigma_u_pC


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2
open Risch.GC

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure K

/-- A finite reading is reduced. -/
lemma readFinC_red {C : Curve K} {B : OrderBasis K} {R : BElt K} {w : (PlaceWK K W)} {v : (Poly K)}
    (h : readFinC C B R w = some v) : v = 0 ∨ ∃ x, v = nred w.μ x := by
  unfold readFinC resFinAt at h
  simp only at h
  split_ifs at h
  all_goals first
    | exact Option.noConfusion h
    | exact Or.inl (Option.some.inj h).symm
    | exact Or.inr ⟨_, (Option.some.inj h).symm⟩

/-- A reading at infinity is reduced. -/
lemma readInfC_red {C : Curve K} {B : OrderBasis K} {R : BElt K} {w : (PlaceWK K W)} {v : (Poly K)}
    (h : readInfC C B R w = some v) : v = 0 ∨ ∃ x, v = nred w.μ x := by
  obtain ⟨q, hq⟩ := readInfC_eq C B R w
  rw [hq] at h
  unfold resInfAt at h
  simp only at h
  split_ifs at h
  all_goals first
    | exact Option.noConfusion h
    | exact Or.inl (Option.some.inj h).symm
    | exact Or.inr ⟨_, (Option.some.inj h).symm⟩

/-- `R_fin` is monic (`V` monic and squarefree). -/
theorem resFinC_monic (n : ℕ) (c : MaxCert K) (r : BElt K) (hVs : (tp r.d).Separable) (hVm : (tp r.d).Monic) :
    (tp (resFinC n c r)).Monic := by
  have h := resFinC_map (Ck := Qb) n c r hVs hVm
  have hl := congrArg Polynomial.leadingCoeff h
  rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K Qb).injective, leadingCoeff_mul, leadingCoeff_C,
    inv_mul_cancel₀ (PC_deg (Ck := Qb) n c r hVs hVm).2] at hl
  exact (algebraMap K Qb).injective (by rw [hl, map_one])

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- An embedding of `K(θ)` into `K̄` (`μ` irreducible). -/
lemma exists_emb {μ : (Poly K)} (hirr : Irreducible (tp μ)) : Nonempty (AdjoinRoot (tp μ) →ₐ[K] Qb) := by
  have hdeg : ((tp μ).map (algebraMap K Qb)).degree ≠ 0 := by
    rw [degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root _ hdeg
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hθ
  exact ⟨AdjoinRoot.liftAlgHom (tp μ) (Algebra.ofId K Qb) θ hθ⟩

/-- `σ(u)` for a constant reading (over K: `σ` fixes `K`, a hypothesis; over ℚ automatic). -/
lemma sigma_u_pC {μ : (Poly K)} (hμm : (tp μ).Monic) (σ : AdjoinRoot (tp μ) →+* Qb)
    (hσ : ∀ a : K, σ (algebraMap K _ a) = algebraMap K Qb a) (e : ℕ) (q : K) :
    σ (AdjoinRoot.mk _ (tp (nred μ (pCK (1 / (e : K)) * pCK q)))) = algebraMap K Qb (1 / e * q) := by
  have h := ev_u hμm (1 / (e : K)) (pCK q)
  rw [Risch.GC.K.ev_apply, Risch.GC.K.ev_apply, tp_pC, AdjoinRoot.mk_C] at h
  change σ (AdjoinRoot.mk _ (tp (nred μ (pCK (1 / (e : K)) * pCK q)))) = _
  rw [h]
  change σ (algebraMap K _ (1 / (e : K)) * algebraMap K _ q) = _
  rw [← map_mul]
  exact hσ _

end Risch.GK.C4

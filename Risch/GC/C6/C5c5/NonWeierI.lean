import Risch.GC.C6.C5c5.NonWeierD

/-!
# ADR 0065 C6-7de (C5c-5 over `K`, a copy of `Risch.GC.C5c`'s file), L8-C (part 2): the functions `xᵃ·wᵢ*` and their independence over `K`

* `discB_ne_zero`: `D = det Tr(wᵢw_j) ≠ 0` (Mathlib's `discr_not_zero_of_basis`, through GC/K's `discr_bK`).
* `ustar i = (Σ_j adj(T)ᵢⱼ·w_j)·D⁻¹`, the form `taylorSerK` uses; independent over `K(x)` (`adj T` is invertible).
* `fHolo`: the `g` functions `xᵃ·wᵢ*`, `(i, a) ∈ holoIdxC`; independent over `K` (`linIndep_fHolo`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.C5b.OverK Risch.GC.K Polynomial
open Risch.GC.C5b (TabAlg holoIdxC)

local notation "tp" => CPolynomial.toPoly
local notation "κ" => algebraMap K[X] (RatFunc K)

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}

/-- **`D ≠ 0`.** -/
lemma discB_ne_zero (hA : AC.checkAccept C B mc Bi mci δ = true) : tp (discBK C.n mc) ≠ 0 := by
  have hm := checkMax_of_accept hA
  have hf := KR.checkMaxAt_basis (by have := hm; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  haveI := Risch.GC.K.isSeparable_of_checkMax C B mc hm
  have hne := Algebra.discr_not_zero_of_basis (RatFunc K) (KR.bK hf)
  rw [KR.discr_bK hf] at hne
  intro h0
  apply hne
  rw [show tp (mdet (KR.Tlist mc C.n) C.n) = tp (discBK C.n mc) from rfl, h0, map_zero]

variable (C B mc)

/-- The adjugate of the trace matrix. -/
noncomputable abbrev adjT : Matrix (Fin C.n) (Fin C.n) K[X] := (Risch.GC.K.toMat (trMK mc C.n) C.n).adjugate

/-- `wᵢ* = (Σ_j adj(T)ᵢⱼ·w_j)·D⁻¹` (`taylorSerK`'s form). -/
noncomputable def ustar (i : Fin C.n) : FF C :=
  (∑ j : Fin C.n, algebraMap K[X] (FF C) (adjT C mc i j) * B.elemR C j) *
    (algebraMap K[X] (FF C) (tp (discBK C.n mc)))⁻¹

variable {C B mc}

lemma det_adjT_ne_zero (hA : AC.checkAccept C B mc Bi mci δ = true) : (adjT C mc).det ≠ 0 := by
  rw [Matrix.det_adjugate, ← Risch.GC.K.toPoly_mdet]
  exact pow_ne_zero _ (discB_ne_zero hA)

lemma linIndep_ustar (hA : AC.checkAccept C B mc Bi mci δ = true) :
    LinearIndependent (RatFunc K) (ustar C B mc) := by
  classical
  have hm := checkMax_of_accept hA
  have hb := (basisK C hm).linearIndependent
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc
  have hD : algebraMap K[X] (FF C) (tp (discBK C.n mc)) ≠ 0 :=
    (map_ne_zero_iff _ (IsScalarTower.algebraMap_eq K[X] (RatFunc K) (FF C) ▸
      ((algebraMap (RatFunc K) (FF C)).injective.comp (IsFractionRing.injective K[X] (RatFunc K))))).2
      (discB_ne_zero hA)
  -- regroup: `Σᵢ cᵢ uᵢ = (Σ_j (Σᵢ cᵢ adjᵢⱼ) w_j) D⁻¹`
  have h2 : ∑ j : Fin C.n, (∑ i, c i * κ (adjT C mc i j)) • basisK C hm j = 0 := by
    have : (∑ i, c i • ustar C B mc i) * algebraMap K[X] (FF C) (tp (discBK C.n mc)) = 0 := by rw [hc, zero_mul]
    rw [← this]
    simp only [ustar, Finset.sum_mul, smul_mul_assoc, mul_assoc, inv_mul_cancel₀ hD, mul_one, Finset.smul_sum,
      basisK_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    ring
  have h3 := hb _ h2
  have hvec : Matrix.vecMul c ((adjT C mc).map κ) = 0 := by
    funext j
    simpa [Matrix.vecMul, dotProduct] using h3 j
  by_contra hne
  have hc0 : c ≠ 0 := fun h => hne (fun i => by rw [h]; rfl)
  have hdet := Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc0, hvec⟩
  rw [show (adjT C mc).map κ = (algebraMap K[X] (RatFunc K)).mapMatrix (adjT C mc) from rfl,
    ← RingHom.map_det] at hdet
  exact det_adjT_ne_zero hA ((map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).1 hdet)

lemma nodup_holoIdxC (n : ℕ) (δ : List ℤ) : (holoIdxC n δ).Nodup := by
  rw [holoIdxC, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_⟩
  · split_ifs
    · exact List.nodup_nil
    · exact List.nodup_range.map fun a b h => by simpa using h
  · simp only [Function.onFun, List.disjoint_left]
    intro x hx hx'
    by_cases hi0 : i = 0
    · simp [hi0] at hx
    by_cases hj0 : j = 0
    · simp [hj0] at hx'
    simp only [hi0, hj0, if_false, List.mem_map] at hx hx'
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, h⟩ := hx'
    exact hij (congrArg Prod.fst h).symm

variable (C B mc δ)

/-- The `g` functions `xᵃ·wᵢ*`, indexed by `holoIdxC`'s positions. -/
noncomputable def fHolo (r : Fin (holoIdxC C.n δ).length) : FF C :=
  xF C ^ ((holoIdxC C.n δ)[r]).2 * (if h : ((holoIdxC C.n δ)[r]).1 < C.n then ustar C B mc ⟨_, h⟩ else 0)

variable {C B mc δ}

/-- **The `g` functions are independent over `K`.** -/
lemma linIndep_fHolo (hA : AC.checkAccept C B mc Bi mci δ = true) : LinearIndependent K (fHolo C B mc δ) := by
  classical
  set idx := holoIdxC C.n δ with hidx
  have hlt : ∀ r : Fin idx.length, (idx[r]).1 < C.n := fun r => (mem_holoIdxC (List.getElem_mem _)).1
  set ι : Fin idx.length → Fin C.n := fun r => ⟨(idx[r]).1, hlt r⟩
  have hu := linIndep_ustar hA
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc r0
  -- each `cᵣ • fᵣ` is `κ(cᵣxᵃʳ) • u_{ι r}`
  have h1 : ∀ q : K, algebraMap (RatFunc K) (FF C) (κ (Polynomial.C q)) = algebraMap K (FF C) q := fun q =>
    by rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
      ← IsScalarTower.algebraMap_apply K (RatFunc K) (FF C)]
  have hterm : ∀ r, c r • fHolo C B mc δ r =
      (κ (Polynomial.C (c r) * X ^ (idx[r]).2)) • ustar C B mc (ι r) := fun r => by
    rw [fHolo, dif_pos (hlt r), Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
    congr 1
    rw [map_mul, map_mul, h1, xF, ← RatFunc.algebraMap_X, map_pow, map_pow]
  simp only [hterm] at hc
  rw [← Finset.sum_fiberwise Finset.univ ι] at hc
  have hc' : ∑ i, (∑ r ∈ Finset.univ.filter (fun r => ι r = i), κ (Polynomial.C (c r) * X ^ (idx[r]).2)) •
      ustar C B mc i = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [(Finset.mem_filter.1 hr).2]
  have hP := hu _ hc' (ι r0)
  rw [← map_sum] at hP
  have hP0 := (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).1 hP
  have hco := congrArg (fun P : K[X] => P.coeff (idx[r0]).2) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hco
  rw [Finset.sum_eq_single r0 (fun r hr hne => ?_) (fun h => absurd (by simp) h), if_pos rfl, mul_one] at hco
  · exact hco
  · rw [if_neg, mul_zero]
    intro ha
    apply hne
    have hi : ι r = ι r0 := (Finset.mem_filter.1 hr).2
    have heq : idx[r] = idx[r0] := Prod.ext (congrArg Fin.val hi) ha.symm
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_holoIdxC _ _)).1 heq)

end Risch.GC.C5c.OverK

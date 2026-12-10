import Risch.AlgC.M4.Top
import Risch.AlgC.M4.SmoothIrr
import Risch.AlgC.M1.Real

/-!
# ADR 0062 P4, L1: a class P curve is irreducible over `Ck(x)`

For every algebraically closed `Ck` of characteristic `0`:
- `smoothProjP_any`: `F` is smooth over `Ck` (from `minorsGcd C = 1` and H2, as `classPB_iff`'s directions, over any
  field);
- `irreducible_Ckx`: `F` is irreducible over `Ck[x]` (`factor_trivial_of_smooth`), hence over `Ck(x)` (Gauss);
- `AlgReal.deg_P`: in a realization, `[L : Ck⟮x⟯] = n`, so `AlgReal.toGd` gives GI's realization.
-/

open Polynomial Risch.GC Risch.GC.K CompPoly

namespace Risch.AlgC.M4.P4

open Risch.AlgC.M4 Risch.AlgC.M4.PB

section Smooth

variable {L : Type} [Field L] [Algebra ℚ L] (C : Curve)

theorem evalAt_map_any (P : ℚ[X][X]) (ξ η : L) :
    evalAt (P.map (mapRingHom (algebraMap ℚ L))) ξ η = (P.map (evξ ξ)).eval η := by
  rw [evalAt, Polynomial.map_map]
  congr 2
  refine RingHom.ext fun q => ?_
  simp [eval_map]

/-- **Affine smoothness over any field** from the minors' gcd (`affine_iff`'s second direction, for any `L`). -/
theorem affine_of_gcd (hv : C.low.length = C.n) (hn : 1 ≤ C.n) (hg : minorsGcd C = 1) (ξ η : L)
    (h0 : evalAt (C.toPoly.map (mapRingHom (algebraMap ℚ L))) ξ η = 0) :
    evalAt (dXL (C.toPoly.map (mapRingHom (algebraMap ℚ L)))) ξ η ≠ 0 ∨
      evalAt (derivative (C.toPoly.map (mapRingHom (algebraMap ℚ L)))) ξ η ≠ 0 := by
  classical
  set n := C.n
  have hFm := Risch.GC.K.toPoly_monic C
  have hFn : C.toPoly.natDegree = n := Risch.GC.K.natDegree_curve C hv
  have hfm : (C.toPoly.map (evξ ξ)).Monic := hFm.map _
  have hfn : (C.toPoly.map (evξ ξ)).natDegree = n := by rw [hFm.natDegree_map, hFn]
  set l := (List.range (2 * n)).sublistsLen n
  set m : List ℕ → PQ := fun S => mdet (S.map fun r => (smoothRows C).getD r []) n
  have hmg : minorsGcd C = l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) 0 := rfl
  have hSlen : ∀ S ∈ l, S.length = n := fun S hS => (List.mem_sublistsLen.1 hS).2
  have hSlt : ∀ S ∈ l, ∀ i : Fin n, S.getD i 0 < 2 * n := fun S hS i => by
    have hi : (i : ℕ) < S.length := by rw [hSlen S hS]; exact i.2
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_range.1 ((List.mem_sublistsLen.1 hS).1.subset (List.getElem_mem hi))
  by_contra hb
  push Not at hb
  have hf : (C.toPoly.map (evξ ξ)).IsRoot η := by rw [IsRoot, ← evalAt_map_any]; exact h0
  have ha : ((dXL C.toPoly).map (evξ ξ)).IsRoot η := by
    rw [IsRoot, ← evalAt_map_any, ← dXL_map]; exact hb.1
  have hb' : ((derivative C.toPoly).map (evξ ξ)).IsRoot η := by
    rw [IsRoot, ← evalAt_map_any, ← derivative_map]; exact hb.2
  have hmin : ∀ S ∈ l, evξ ξ (CPolynomial.toPoly (m S)) = 0 := fun S hS => by
    rw [minor_eval C ξ S (hSlen S hS), ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun j => η ^ (j : ℕ), fun h => ?_, ?_⟩
    · have := congrFun h ⟨0, hn⟩; simp at this
    · funext i
      have hk := hSlt S hS i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      simp only [Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range (fun t => rowAt C ξ (S.getD i 0) t * η ^ t)]
      simp only [rowAt_eq C hv ξ _ _ hk]
      split_ifs
      · exact orth_of_root _ _ hfm n hfn hn η hf ha _
      · exact orth_of_root _ _ hfm n hfn hn η hf hb' _
  have := fold_eval m (evξ ξ) l 0 (by rw [CPolynomial.toPoly_zero, map_zero]) hmin
  rw [← hmg, hg, CPolynomial.toPoly_one, map_one] at this
  exact one_ne_zero this

end Smooth

section Irr

variable (Ck : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `F` over `Ck`. -/
noncomputable abbrev FCk (C : Curve) : Ck[X][X] := C.toPoly.map (mapRingHom (algebraMap ℚ Ck))

/-- **L1a. A class P curve is smooth over every algebraically closed `Ck` of characteristic `0`.** -/
theorem smoothProjP_any (C : Curve) (hC : ClassP C) : SmoothProjP C.n (FCk Ck C) := by
  have hB := (classPB_iff C).2 hC
  obtain ⟨⟨hn, hv, -⟩, h2, -⟩ := hC
  unfold classPB at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hB
  refine ⟨fun ξ η h0 => affine_of_gcd C hv (by omega) hB.2 ξ η h0, fun β hβ => Or.inl ?_⟩
  rw [topF_map] at hβ ⊢
  have hs := h2.map (f := algebraMap ℚ Ck)
  have := hs.aeval_derivative_ne_zero (x := β) (by rw [coe_aeval_eq_eval]; exact hβ)
  rwa [coe_aeval_eq_eval] at this

theorem FCk_monic (C : Curve) : (FCk Ck C).Monic := (Risch.GC.K.toPoly_monic C).map _

theorem FCk_natDegree (C : Curve) (hv : C.low.length = C.n) : (FCk Ck C).natDegree = C.n := by
  rw [(Risch.GC.K.toPoly_monic C).natDegree_map, Risch.GC.K.natDegree_curve C hv]

/-- **L1b. `F` is irreducible over `Ck[x]`** (`factor_trivial_of_smooth`). -/
theorem irreducible_Ck (C : Curve) (hC : ClassP C) : Irreducible (FCk Ck C) := by
  have hsm := smoothProjP_any Ck C hC
  obtain ⟨⟨hn, hv, hsh⟩, -, -⟩ := hC
  have hFn := FCk_natDegree Ck C hv
  refine (Monic.irreducible_iff_natDegree (FCk_monic Ck C)).2 ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := congrArg natDegree h1; rw [hFn, natDegree_one] at this; omega
  · refine factor_trivial_of_smooth (FCk Ck C) f g C.n (by omega) (fun i j hij => hsh i j ?_) hsm hf hg hfg.symm hFn
    intro h0
    apply hij
    rw [FCk, coeff_map, coe_mapRingHom, coeff_map, h0, map_zero]

/-- **L1c. `F` is irreducible over `Ck(x)`** (Gauss's lemma), in the form `fK_irreducible_E` transports. -/
theorem irreducible_RatFunc (C : Curve) (hC : ClassP C) :
    Irreducible (C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck)))) := by
  rw [← Polynomial.map_map]
  exact (Monic.irreducible_iff_irreducible_map_fraction_map (FCk_monic Ck C)).1 (irreducible_Ck Ck C hC)

end Irr

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- `f` is irreducible over `Ck⟮x⟯` on class P (as `fK_irreducible_E`). -/
theorem fK_irreducible_P (hC : ClassP inp.C) : Irreducible R.fK := by
  have h := irreducible_RatFunc Ck inp.C hC
  have he : R.fK = (inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp
      (mapRingHom (algebraMap ℚ Ck)))).map R.eψ.toRingHom := by
    rw [AlgReal.fK, Polynomial.map_map]; rfl
  rw [he]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv R.eψ)).2 h

/-- **L1. `[L : Ck⟮x⟯] = n` on class P.** -/
theorem deg_P (hC : ClassP inp.C) : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n :=
  R.deg_of (fK_irreducible_P R hC)

/-- GI's realization of a class P realization. -/
noncomputable def toGP (hC : ClassP inp.C) : Risch.GCInt.GReal (Risch.AlgC.M1.gin inp) Ck L := R.toGd (deg_P R hC)

end Real

end Risch.AlgC.M4.P4

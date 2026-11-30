import Risch.GCInt5.Run

/-!
# ADR 0035 (GI5a): a log term with a checked inverse (GI5-S2)

In `FF C`: `checkInv`'s product check gives `U · (vecL u' / δ') = 1` for `U = val ⟨u, δ⟩`
(`vecL_mul_of_leqN`), so `U ≠ 0`; `deriv_val` gives `E·δ²·U′ = Σ dcoordₖ bₖ`, and `prodCoords` is the
product (`vecL_cmul`), so `val (ldElt) = U′ · U⁻¹`. Both transfer to every realization through the
differential embedding `R.toFF`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

local notation "tp" => CPolynomial.toPoly

/-- ADR 0032's GI-D6 (the lead, 2026-11-15: a local instance in the proof files): `FF C` carries
the derivation through `AdjoinRoot`'s monic instance. -/
local instance instFactMonic5 (C : Curve) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

section FF

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- **GI5-S2 in `FF C`.** -/
theorem ldElt_val (c : GCert) (hmax : BasisFacts C c.B c.mc)
    (hd : checkDeriv C c.B c.dw = true) {pc : PCert} (hp : checkInv C c pc = true) :
    (BElt.val C c.B ⟨pc.u, piPow (c.s.fins.map (·.π)) pc.aexp⟩) ≠ 0 ∧
      (ldElt C.n c pc).val C c.B =
        Differential.logDeriv (BElt.val C c.B ⟨pc.u, piPow (c.s.fins.map (·.π)) pc.aexp⟩) := by
  unfold checkInv at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩, hleq⟩ := hp
  obtain ⟨-, -, hfib, -⟩ := checkSupp_spec C hs
  set δ := piPow (c.s.fins.map (·.π)) pc.aexp with hδdef
  set δ' := piPow (c.s.fins.map (·.π)) pc.aexp' with hδ'def
  have hδ : tp δ ≠ 0 := toPoly_piPow_ne_zero hmax c.s.fins hfib pc.aexp
  have hδ' : tp δ' ≠ 0 := toPoly_piPow_ne_zero hmax c.s.fins hfib pc.aexp'
  have hδA : ιA (tp δ) ≠ 0 := fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hδA' : ιA (tp δ') ≠ 0 := fun h0 => hδ' (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hE : ιA (tp c.dw.E) ≠ 0 := ιA_ne (checkDeriv_E hd)
  set U := BElt.val C c.B ⟨pc.u, δ⟩ with hU
  have hUv : U = vecL c.B C pc.u * (ιA (tp δ))⁻¹ := val_eq_vecL _
  have hprod := vecL_mul_of_leqN (B := c.B) hmax hleq
  -- `U · (vecL u' / δ') = 1`
  have hunit : U * (vecL c.B C pc.u' * (ιA (tp δ'))⁻¹) = 1 := by
    rw [hUv, show vecL c.B C pc.u * (ιA (tp δ))⁻¹ * (vecL c.B C pc.u' * (ιA (tp δ'))⁻¹) =
      (vecL c.B C pc.u * vecL c.B C pc.u') * ((ιA (tp δ))⁻¹ * (ιA (tp δ'))⁻¹) by ring, hprod]
    field_simp
  have hU0 : U ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  refine ⟨hU0, ?_⟩
  -- `E·δ²·U′ = vecL (dcoords)`
  have hder := deriv_val hd ⟨pc.u, δ⟩ (fun h0 => hδ (by change δ = 0 at h0; rw [h0]; rfl))
  simp only at hder
  have hdco : vecL c.B C ((List.range C.n).map (dcoord C.n c.dw ⟨pc.u, δ⟩)) =
      ∑ k ∈ Finset.range C.n, ιA (tp (dcoord C.n c.dw ⟨pc.u, δ⟩ k)) * bE C c.B k := by
    rw [vecL, ← Fin.sum_univ_eq_sum_range (fun k => ιA (tp (dcoord C.n c.dw ⟨pc.u, δ⟩ k)) * bE C c.B k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def]
    congr 2
    simp [lget]
  rw [val_eq_vecL, ldElt]
  simp only [← hδdef, ← hδ'def]
  rw [show (prodCoords C.n c.mc ((List.range C.n).map (dcoord C.n c.dw ⟨pc.u, δ⟩)) pc.u') =
      cmul c.mc C.n ((List.range C.n).map (dcoord C.n c.dw ⟨pc.u, δ⟩)) pc.u' from rfl,
    vecL_cmul hmax, hdco, ← hder]
  have hinv : vecL c.B C pc.u' = ιA (tp δ') * U⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_right hunit]; field_simp
  rw [hinv]
  simp only [Differential.logDeriv, CPolynomial.toPoly_mul, map_mul]
  field_simp
  rfl

end FF

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **GI5-S2. A log term with a checked inverse is a logarithmic derivative:** `u ≠ 0` and `ldElt`
evaluates to `u′/u` in every realization (v2: from `checkInv`, the run's check; `checkPrin`
contains it). -/
theorem GReal.ldElt_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {pc : PCert}
    (hp : checkInv inp.C c pc = true) :
    R.uVal c.B c.s pc ≠ 0 ∧
      R.eVal c.B (ldElt inp.C.n c pc) = Differential.logDeriv (R.uVal c.B c.s pc) := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  obtain ⟨h0, h1⟩ := ldElt_val c (checkMaxAt_basis (checkCurveG_max hc)) hd hp
  refine ⟨?_, ?_⟩
  · rw [GReal.uVal, ← R.toFF_val]; exact (map_ne_zero_iff _ R.toFF_injective).2 h0
  · rw [GReal.uVal, ← R.toFF_val, ← R.toFF_val, h1, Differential.logDeriv, Differential.logDeriv,
      map_div₀, R.toFF_deriv]

end Risch.GCInt

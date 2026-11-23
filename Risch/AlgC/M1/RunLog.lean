import Risch.AlgC.M1.RunRes
import Risch.GCInt5.Log

/-!
# ADR 0054 stage M1g-a, G3: the log term `u′/u` on the power basis

GI5's `ldElt_val` (GI5-S2) reads its fibres from `checkInv`, whose first conjunct is Round-2's
`checkSupp`; M1's entry point is `checkSuppP`. Its proof uses only the fibres' `checkFibre` facts and
`checkInv`'s product check, so `ldElt_val_of` restates it with exactly those hypotheses (a copy of
GI5's proof: known debt, see ADR 0054 § "Known debt"). `checkPrinP` (M1-D18, from M1-S11
`prinOf_spec`) supplies them.
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly
open scoped Differential

local notation "tp" => CPolynomial.toPoly

/-- `FF C` carries the derivation through `AdjoinRoot`'s monic instance (as in GI5). -/
local instance instFactMonicM1g (C : Curve) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

section FF

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- **G3 (GI5-S2 without `checkSupp`).** With the basis facts, the derivative check, the fibres'
`checkFibre` facts and `checkInv`'s product check, `u = Σ uₖ bₖ/δ ≠ 0` and `ldElt` is `u′/u`. -/
theorem ldElt_val_of (c : GCert) (hmax : BasisFacts C c.B c.mc)
    (hd : checkDeriv C c.B c.dw = true) (hfib : ∀ fw ∈ c.s.fins, checkFibre C c.B fw = true)
    {pc : PCert}
    (hleq : leqN C.n (prodCoords C.n c.mc pc.u pc.u')
      (lscale (piPow (c.s.fins.map (·.π)) pc.aexp * piPow (c.s.fins.map (·.π)) pc.aexp') c.mc.one) = true) :
    (BElt.val C c.B ⟨pc.u, piPow (c.s.fins.map (·.π)) pc.aexp⟩) ≠ 0 ∧
      (ldElt C.n c pc).val C c.B =
        Differential.logDeriv (BElt.val C c.B ⟨pc.u, piPow (c.s.fins.map (·.π)) pc.aexp⟩) := by
  set δ := piPow (c.s.fins.map (·.π)) pc.aexp with hδdef
  set δ' := piPow (c.s.fins.map (·.π)) pc.aexp' with hδ'def
  have hδ : tp δ ≠ 0 := toPoly_piPow_ne_zero hmax c.s.fins hfib pc.aexp
  have hδ' : tp δ' ≠ 0 := toPoly_piPow_ne_zero hmax c.s.fins hfib pc.aexp'
  have hE : ιA (tp c.dw.E) ≠ 0 := ιA_ne (checkDeriv_E hd)
  set U := BElt.val C c.B ⟨pc.u, δ⟩ with hU
  have hUv : U = vecL c.B C pc.u * (ιA (tp δ))⁻¹ := val_eq_vecL _
  have hprod := vecL_mul_of_leqN (B := c.B) hmax hleq
  have hδA : ιA (tp δ) ≠ 0 := fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hδA' : ιA (tp δ') ≠ 0 := fun h0 => hδ' (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hunit : U * (vecL c.B C pc.u' * (ιA (tp δ'))⁻¹) = 1 := by
    rw [hUv, show vecL c.B C pc.u * (ιA (tp δ))⁻¹ * (vecL c.B C pc.u' * (ιA (tp δ'))⁻¹) =
      (vecL c.B C pc.u * vecL c.B C pc.u') * ((ιA (tp δ))⁻¹ * (ιA (tp δ'))⁻¹) by ring, hprod]
    field_simp
  have hU0 : U ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  refine ⟨hU0, ?_⟩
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

/-! ### The log term in a realization -/

/-- A basis element on `powB` as an answer's `AElt` (`yᵏ` coordinates over `d`). -/
def bAElt (n : ℕ) (e : BElt) : AElt :=
  ⟨(List.range n).map fun k => aeltPoly (lget e.c k), aeltPoly e.d⟩

/-- **G3.** The log term's certificate on the power basis (`ldElt` reads `B`, `mc`, `dw`, `s`). -/
def gcLog (C : Curve) (s : WSupp) : GCert := { gcertOf ⟨C, [], 1⟩ with s := s }

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `bAElt` evaluates to `GReal.eVal` on `powB`. -/
lemma eval_bAElt (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (ρ : Ck) (e : BElt) :
    R.eval ρ (bAElt inp.C.n e) = (R.toG hS).eVal (powB inp.C.n) e := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  rw [GReal.eVal]
  simp only [AlgReal.eval, bAElt, List.length_map, List.length_range, kx_aeltPoly]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [getD_map_range (fun k => aeltPoly (lget e.c k)) [] (show k < inp.C.n from Finset.mem_range.1 hk),
    kx_aeltPoly]
  erw [G.bL_powB k (Finset.mem_range.1 hk)]
  rfl

/-- **G3. The log term in a realization:** with `checkPrinP` passing (M1-S11's certificate),
`u = Σ uₖ yᵏ/δ ≠ 0` and `ldElt` evaluates to `u′/u`. -/
theorem logTerm_eval (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (s : WSupp)
    (hs : checkSuppP inp.C s = true) (mD mE : Mults) (pc : PCert)
    (hpc : checkPrinP inp.C s mD mE pc = true) :
    (R.toG hS).eVal (powB inp.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩ ≠ 0 ∧
      (R.toG hS).eVal (powB inp.C.n) (ldElt inp.C.n (gcLog inp.C s) pc) =
        Differential.logDeriv ((R.toG hS).eVal (powB inp.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) := by
  haveI hirr : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := hirr
  set G := R.toG hS
  have hleq : leqN inp.C.n (prodCoords inp.C.n (mcPow inp.C) pc.u pc.u')
      (lscale (piPow (s.fins.map (·.π)) pc.aexp * piPow (s.fins.map (·.π)) pc.aexp') (mcPow inp.C).one) = true := by
    unfold checkPrinP at hpc
    simp only [Bool.and_eq_true] at hpc
    exact hpc.1.1.2
  obtain ⟨h0, h1⟩ := ldElt_val_of (C := inp.C) (gcLog inp.C s) (checkC01_basis (checkC01_mcPow inp.C hS))
    (checkDeriv_derivOf inp.C hS) (checkSuppP_facts hs).fibs hleq
  refine ⟨?_, ?_⟩
  · rw [← G.toFF_val]; exact (map_ne_zero_iff _ G.toFF_injective).2 h0
  · have h1' : BElt.val (gin inp).C (powB inp.C.n) (ldElt inp.C.n (gcLog inp.C s) pc) =
        Differential.logDeriv (BElt.val (gin inp).C (powB inp.C.n)
          ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) := h1
    rw [← G.toFF_val, ← G.toFF_val, h1', Differential.logDeriv, Differential.logDeriv, map_div₀,
      G.toFF_deriv]

end Risch.AlgC.M1

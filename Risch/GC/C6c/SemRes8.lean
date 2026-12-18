import Risch.GC.C6c.SemRes7

/-!
# ADR 0065 C6c-6: `res_isAlgebraic_C` (unsigned helper for S10 `torsion_of_elementary_CK_of`'s `halg`)

At every `DPlace` over a place of `C_K` (`K = NF P`, any `P`), the residue of `g` is algebraic over ℚ: `0` at an
unlisted finite place (`res_fin_unlistedK`), and `e·q(θ)` with `q ∈ K[X]`, `θ` integral over ℚ, at a place of
`bcSupp` of C4's residue support (`res_fin_coreK`, `res_inf_coreK`; every place at infinity is listed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSR8 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Semantic

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

lemma isAlg_eval (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (τ : NF P →+* Ck)
    {θ : Ck} (hθ : IsIntegral ℚ θ) (e : ℕ) (q : (NF P)[X]) : IsAlgebraic ℚ ((e : Ck) * q.eval₂ τ θ) := by
  have hc : ∀ c : NF P, IsIntegral ℚ (τ c) := fun c =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map τ.toRatAlgHom
  have he : IsIntegral ℚ (e : Ck) := by
    have := isIntegral_algebraMap (R := ℚ) (A := Ck) (x := (e : ℚ))
    rwa [map_natCast] at this
  refine IsIntegral.isAlgebraic (he.mul ?_)
  rw [Polynomial.eval₂_eq_sum_range]
  exact IsIntegral.sum _ fun i _ => (hc _).mul (hθ.pow i)

/-- **The residues at the places over `C_K` are algebraic over ℚ** (`halg` of `torsion_of_elementary_CK_of`). -/
theorem res_isAlgebraic_C [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] (R : AlgReal inp Ck L) :
    ∀ (τ : NF P →+* Ck) (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF P))) (e : ℕ),
      DOverK (NF P) R τ p Q e → IsAlgebraic ℚ (p.res R.gVal) := by
  classical
  intro τ p Q e hpQ
  have hB := checkMax_of_accept hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := C4.hermC_V hB (gC inp B mc) hg
  have hrd : (remC inp B mc).d ≠ 0 := by
    intro h0
    change (C3.hermC inp.C B (gC inp B mc)).r.d = 0 at h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨Bi', mci', hfin, -⟩ := C4.inf_setting (C := inp.C) hC.hn hC.hl
  have hBi := checkMax_atInf hC.hn hC.hl hfin
  have hBiA := Risch.GC.K.checkMaxAt_of_checkMax hBi
  have hsQ := Risch.GC.K.checkSupp_facts inp.C (C4.checkSupp_resSupp hB hC.hn hC.hl (remC inp B mc) hrd hfin)
  have hsK := C6a.suppFacts_bcSupp C4.F P C4.S inp.C hC.hn hB hBiA _ hsQ
  rw [res_gVal hC hB hd R p]
  rcases Q with v | w'
  · by_cases hl : ∃ fK ∈ (C6a.bcSupp C4.F P inp.C mc mci'
        ⟨(factorQ (remC inp B mc).d).map (fun qe => C2.fibreC2 C4.F C4.S inp.C B mc qe.1),
          C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX⟩).fins, ∃ wK ∈ fK.places,
        Risch.GC.K.PlaceIs (inp.C.baseChange (NF P)) wK v.asIdeal
    · obtain ⟨fK, hfK, wK, hwK, hP⟩ := hl
      have hfK' := hfK
      rw [C6a.bcSupp_fins] at hfK'
      obtain ⟨zb, hzb, hfeq⟩ := List.mem_map.1 hfK'
      obtain ⟨z, hz, hzb'⟩ := List.mem_flatMap.1 hzb
      obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hzb'
      rw [← hfeq] at hwK
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hwK
      obtain ⟨haw, haμ, hapi⟩ := M4.P8.mem_tPK ha
      obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hz
      have hπ : qe.1 ∈ (factorQ (remC inp B mc).d).map (·.1) := List.mem_map.2 ⟨qe, hqe, rfl⟩
      rw [C2.fibreC2_π] at hapi
      subst hapi
      rw [hfeq] at hwK
      obtain ⟨-, -, θ, -, hθi, hgen, -⟩ := res_fin_coreK R P hC hB hsK (remC inp B mc) hR hπ haw haμ hfK hwK v hP
        τ p e hpQ
      obtain ⟨q, hq⟩ := hgen (BElt.val inp.C B (remC inp B mc))
      rw [hq]; exact isAlg_eval P τ hθi e q
    · push Not at hl
      have hv : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (inp.C.baseChange (NF P)))
          ((tp (remC inp B mc).d).map (algebraMap ℚ _)) ∉ v.asIdeal := by
        intro hv
        obtain ⟨fK, hfK, wK, hwK, hP⟩ := C6a.listed_bcSupp C4.F P C4.S inp.C hC.hn hB hBiA _ hsQ
          (remC inp B mc).d (fun v' hv' => by
            obtain ⟨k, hk, j, hj, hP⟩ := C4.listed_of_mem hB (remC inp B mc) hrd v' hv'
            exact ⟨_, List.getElem_mem hk, _, List.getElem_mem hj, hP⟩) v hv
        exact hl fK hfK wK hwK hP
      rw [res_fin_unlistedK R hC hB hsK.fin (remC inp B mc) v hv τ p e hpQ]
      exact isAlgebraic_zero
  · obtain ⟨j, hj, hP⟩ := Risch.GC.K.inf_listed_of _ hsK w'
    have hpl := C6a.bcSupp_inf_places C4.F P inp.C mc mci'
      ⟨(factorQ (remC inp B mc).d).map (fun qe => C2.fibreC2 C4.F C4.S inp.C B mc qe.1),
        C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX⟩
    have hmem := List.getElem_mem hj
    have hP' := hP
    obtain ⟨wK, hwK, hwKeq⟩ : ∃ wK, wK ∈ _ ∧ wK = _ := ⟨_, hmem, rfl⟩
    rw [← hwKeq] at hP'
    rw [hpl] at hwK
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hwK
    obtain ⟨ha1, ha2, -⟩ := M4.P8.mem_tPK ha
    have hwK' := hmem
    rw [← hwKeq] at hwK'
    obtain ⟨-, -, θ, -, hθi, hgen, -⟩ := res_inf_coreK R P hC hB hBi hsK (remC inp B mc) hrd ha1 ha2 hwK' w' hP' τ p
      e hpQ
    obtain ⟨q, hq⟩ := hgen (BElt.val inp.C B (remC inp B mc))
    rw [hq]; exact isAlg_eval P τ hθi e q

end Semantic

end Risch.GC.C6c

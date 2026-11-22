import Risch.AlgC.M1.Anti

/-!
# ADR 0054 stage M1⁰: the first milestone's run and headline (M1-D20⁰, M1-S20⁰)

`integrateM10` (the runs section of ADR 0054, amended by amendment A item 4: everything is computed on
`red inp`): refuse outside `superM1`, on `den = 0`, and when `resZero` fails; otherwise the run's GI
certificate on `red inp` (`gcertOf`) decides: a solution of the linear system gives `integral` with
`v = antiderOf + ratAnti` (M1-S24s), an inconsistency gives `notElementary` (M1-S24, M1-S8).
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- `a/Dd + b/Dr` as one `AElt` over the power basis: `Σₖ (Nₖ·Dr + [k = 0]·Nr·Dd) yᵏ / (Dd·Dr)`. -/
def addAnti (m : ℕ) (N : ℕ → PQ) (Dd Nr Dr : PQ) : AElt :=
  ⟨(List.range m).map fun k => aeltPoly (N k * Dr + if k = 0 then Nr * Dd else 0), aeltPoly (Dd * Dr)⟩

/-- **The `integral` answer's `v`:** `antiderOf (gcertOf J) cs + ratAnti J` on `J = red inp`. -/
def sumAnti (inp : AlgInput) (cs : List ℚ) : AElt :=
  addAnti (gcertOf (red inp)).B.num.length (antiNs (gcertOf (red inp)) cs) (antiDd (gcertOf (red inp)))
    (ratNr (red inp)) (ratDr (red inp))

/-- **M1-D20⁰. The first milestone's run** (stage M1⁰; amendment A item 4: on `red inp`). -/
def integrateM10 (inp : AlgInput) : AlgResult inp :=
  if superM1 inp.C = false then .refused .outOfScope
  else if inp.den = 0 then .refused .zeroDenominator
  else if resZero inp = false then .refused .outOfScope
  else match (gcertOf (red inp)).lin with
    | .sol cs => .integral ⟨pX, sumAnti inp cs, []⟩
    | .incons _ => .notElementary

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma eval_addAnti (R : AlgReal inp Ck L) (ρ : Ck) {m : ℕ} (hm : 1 ≤ m) (N : ℕ → PQ) (Dd Nr Dr : PQ)
    (hDd : R.vx Dd ≠ 0) (hDr : R.vx Dr ≠ 0) :
    R.eval ρ (addAnti m N Dd Nr Dr) =
      R.eval ρ ⟨(List.range m).map fun k => aeltPoly (N k), aeltPoly Dd⟩ + R.eval ρ ⟨[aeltPoly Nr], aeltPoly Dr⟩ := by
  simp only [AlgReal.eval, addAnti, List.length_map, List.length_range, List.length_singleton,
    Finset.sum_range_one, pow_zero, mul_one, List.getD_cons_zero, kx_aeltPoly]
  have h1 : ∀ f : ℕ → PQ, ∑ i ∈ Finset.range m, R.kx ρ (((List.range m).map fun k => aeltPoly (f k)).getD i []) *
      R.y ^ i = ∑ i ∈ Finset.range m, R.vx (f i) * R.y ^ i := fun f =>
    Finset.sum_congr rfl fun k hk => by rw [getD_map_range _ _ (Finset.mem_range.1 hk), kx_aeltPoly]
  rw [h1, h1]
  simp only [← vxHom_apply, map_add, map_mul] at hDd hDr ⊢
  have hite : ∀ k, vxHom R (if k = 0 then Nr * Dd else 0) * R.y ^ k =
      if k = 0 then vxHom R Nr * vxHom R Dd else 0 := fun k => by
    split_ifs with h <;> simp [h]
  simp only [add_mul, Finset.sum_add_distrib, hite, Finset.sum_ite_eq', Finset.mem_range,
    show 0 < m by omega, ite_true]
  rw [Finset.sum_congr rfl fun k _ => mul_right_comm (vxHom R (N k)) (vxHom R Dr) (R.y ^ k), ← Finset.sum_mul]
  field_simp

/-- On `resPolyQ`'s monomial condition `g₀` has no log part: `g₀ = (ratAnti)′`. -/
lemma g0Val_eq_deriv {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (hQ : isMonoZ (resPolyQ J) = true) (R : AlgReal J Ck L) (ρ : Ck) :
    g0Val R = (R.eval ρ (ratAnti J))′ := by
  have hA : (tp (Risch.decompose (g0Fn J hd)).2.2.1).map (algebraMap ℚ Ck) = 0 := by
    by_cases hc : (Risch.decompose (g0Fn J hd)).2.2.2.natDegree = 0
    · rw [decompose_A_zero_of_const _ hc, Polynomial.map_zero]
    obtain ⟨-, hsq, -, -, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
    exact eq_zero_of_roots (separable_map_of_squarefree hsq) ((resPolyQ_iff hd).1 hQ)
      (by rw [natDegree_map, natDegree_map]; exact hdeg hc)
  rw [g0Val_decomp hS hd R, hA, map_zero, map_zero, zero_div, add_zero, eval_ratAnti hS hd R ρ]

lemma antiDd_ne_zero {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) :
    antiDd (gcertOf J) ≠ 0 := by
  obtain ⟨T, hT, -⟩ := infData_facts hS
  have h1 : (gcertOf J).hw.h.d = J.den := by simp [gcertOf_hw, hermOf, hermDen, hT, gOf]
  have h2 : piPow (((gcertOf J).s.fins).map (·.π)) (gcertOf J).lc.dexp = 1 := rfl
  rw [antiDd, h1, h2, mul_one]; exact hd

lemma ratDr_ne_zero {J : AlgInput} (hd : J.den ≠ 0) : ratDr J ≠ 0 := by
  rw [ratDr, dif_neg hd]; exact (Risch.decompose (g0Fn J hd)).1.den_ne_zero

/-- **M1-S20⁰ (the first milestone's headline).** -/
theorem completeOn_M10 : CompleteOn S10 integrateM10 where
  sound inp Ck L _ _ _ _ _ _ _ R := by
    unfold integrateM10
    split_ifs with h1 h2 h3
    · trivial
    · trivial
    · trivial
    have hS : superM1 inp.C = true := by simpa using h1
    have hRZ : resZero inp = true := by simpa using h3
    have hS10 : S10 inp := ⟨hS, h2, (resZero_iff inp hS h2).1 hRZ⟩
    have hJ : S10 (red inp) := (S10_red_iff inp).2 hS10
    have hS' : superM1 (red inp).C = true := hS
    have hd' : (red inp).den ≠ 0 := h2
    have : Fact (Irreducible (red inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
    have hQ : isMonoZ (resPolyQ (red inp)) = true := by
      simp only [resZero, Bool.and_eq_true] at hRZ; exact hRZ.1
    have hg0 := g0Val_eq_deriv hS' hd' hQ R.toRed (0 : Ck)
    split
    · rename_i cs hcs
      obtain ⟨T, hT, hn2, -⟩ := infData_facts hS'
      obtain ⟨-, hh, hlin⟩ := gcertOf_checks (red inp) hS' hd'
      have sf := checkSuppP_facts (checkSuppP_fibreInfOf (red inp).C hS')
      have pc : PlaceCheck (red inp).C.atInf (biInf (red inp).C) pX (infWOf (infData (red inp).C)) :=
        placeCheck_of ((checkFibre_spec sf.fibInf).1 _ (by simp [fibreInfOf]))
      have : Fact (Irreducible (tp (infWOf (infData (red inp).C)).μ)) :=
        ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
      obtain ⟨m, hdI, -, -⟩ := dInf_gcert0 (red inp) hS' hd'
      have hlc : (gcertOf (red inp)).lc = lcOf (red inp).C ⟨[], fibreInfOf (red inp).C⟩ ⟨[], [m]⟩ := by
        rw [gcertOf_lc]; simp only [gcertL, hdI]
      have hL : checkLP (red inp).C (gcertOf (red inp)).s ⟨[], [m]⟩ (gcertOf (red inp)).lc = true := by
        rw [gcertOf_s, hlc]
        exact checkLP_lcOf _ (checkSuppP_fibreInfOf _ hS') _ (by simp [checkMults, fibreInfOf])
      have hder := lin_sol_derivP hJ Ck L R.toRed hh ⟨[], [m]⟩ (by rw [dInf_gcertOf]; exact hdI) hL hlin
        cs hcs 0
      have hlen : 1 ≤ (gcertOf (red inp)).B.num.length := by
        rw [gcertOf_B]; simp [powB]; omega
      have hDd := vx_ne_zero hS R (antiDd_ne_zero hS' hd')
      have hDr := vx_ne_zero hS R (ratDr_ne_zero hd')
      refine ⟨by rw [toPoly_pX]; exact monic_X, by rw [toPoly_pX]; exact irreducible_X, 0,
        by simp [cval, toPoly_pX], ?_, by simp, ?_⟩
      · show R.kx 0 (aeltPoly _) ≠ 0
        rw [kx_aeltPoly, ← vxHom_apply, map_mul]
        exact mul_ne_zero hDd hDr
      · rw [List.map_nil, List.sum_nil, add_zero, sumAnti, eval_addAnti R 0 hlen _ _ _ _ hDd hDr,
          ← gVal_red hS R]
        exact hder.symm
    · rename_i lam hl
      show ¬ _
      intro he
      rw [← gVal_red hS R] at he
      obtain ⟨v, hv⟩ := (elementary_iff_of_residueFree hS' Ck L R.toRed (hJ.2.2 Ck L R.toRed)).1 he
      obtain ⟨cs, hcs⟩ := (linOf_iff hJ Ck L R.toRed).2
        ⟨v - R.toRed.eval 0 (ratAnti (red inp)), by rw [map_sub, hv, ← hg0]⟩
      have hcs' : (gcertOf (red inp)).lin = .sol cs := hcs
      rw [hcs'] at hl; cases hl
  total inp _ hS10 why := by
    obtain ⟨hS, hd, hRF⟩ := hS10
    have hRZ := (resZero_iff inp hS hd).2 hRF
    unfold integrateM10
    rw [if_neg (by simp [hS]), if_neg hd, if_neg (by simp [hRZ])]
    split <;> exact fun h => by cases h
  refused_of_invalid inp hv := by
    unfold integrateM10
    split_ifs with h1 h2 h3
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact absurd (valid_of_superM1 inp (by simpa using h1) h2) hv
  refused_meaning inp why h := by
    unfold integrateM10 at h
    split_ifs at h with h1 h2 h3
    · cases h; exact fun hs => by simp [hs.1] at h1
    · cases h; exact h2
    · cases h; exact fun hs => by simp [(resZero_iff inp hs.1 hs.2.1).2 hs.2.2] at h3
    · split at h <;> cases h

end Risch.AlgC.M1

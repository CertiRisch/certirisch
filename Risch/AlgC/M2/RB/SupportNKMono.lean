import Risch.AlgC.M2.RB.SupportNKPrec

/-!
# ADR 0058 part B, B4: M2-S11Ka at any higher precision

`precPK_supportNK_ge`: `supportNK` rebuilt at any precision `N' ≥ precNK n m` meets `precPK` for `m` (M2-S11Ka's
proof uses only lower bounds on the precision). So the run rebuilds the support once, at the largest `precNK`
over a factor's coordinates (T11 at B4, the lead's fix 2, 2026-12-01).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

namespace Risch.AlgC.M2

/-- **M2-S11Ka at any precision `N' ≥ precNK n m`.** -/
theorem precPK_supportNK_ge (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)] (m : Mults) (N' : ℕ)
    (hN' : precNK (inp.C.baseChange (NF (resField inp i))).n m ≤ N') :
    precPK (inp.C.baseChange (NF (resField inp i)))
      (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1
        N') m = true := by
  obtain ⟨T, -, -, hT, -, hn2, -⟩ := superM1_data hS.1
  rw [resDivNF_unit]
  have hn : (inp.C.baseChange (NF (resField inp i))).n = inp.C.n := rfl
  rw [hn] at hN'
  generalize hM : maxAbsFin m = M
  have hNe : (inp.C.n + 1) * (M + 2) ≤ N' := by rw [← hM]; exact hN'
  have hN2 : 2 ≤ N' := by nlinarith
  unfold precPK
  rw [Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    rintro ⟨fw', ds⟩ hfd
    have hds : ds ∈ m.fin := (List.of_mem_zip hfd).2
    have hfw' := (List.of_mem_zip hfd).1
    obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hfw'
    have hdM : ∀ d ∈ ds, d.natAbs ≤ M := fun d hd => hM ▸ natAbs_le_maxAbsFin m ds hds d hd
    have hcl := clearExpK_le_abs (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N')
      ds M hdM
    rw [List.all_eq_true]
    rintro ⟨w, d⟩ hwd
    have hw := (List.of_mem_zip hwd).1
    have hd := hdM d (List.of_mem_zip hwd).2
    obtain ⟨hlen, he⟩ := rebuildK_places F inp i hS N' hN2 fw hfw w hw
    simp only [decide_eq_true_eq]
    rw [hlen]
    generalize clearExpK (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N') ds = c at hcl ⊢
    have h1 : c * w.e ≤ (M + 1) * inp.C.n := Nat.mul_le_mul hcl he
    have h2 : (M + 1) * inp.C.n + inp.C.n ≤ N' := by nlinarith
    refine ⟨?_, by nlinarith⟩
    have h3 : (d : ℤ) ≤ M := by have := Int.le_natAbs (a := d); omega
    have h4 : ((c * w.e : ℕ) : ℤ) ≤ ((M + 1) * inp.C.n : ℕ) := by exact_mod_cast h1
    have h6 : ((M : ℤ) + 1) * inp.C.n + M + 1 ≤ (N' : ℤ) := by
      have : (((inp.C.n + 1) * (M + 2) : ℕ) : ℤ) ≤ (N' : ℤ) := by exact_mod_cast hNe
      push_cast at this; nlinarith
    push_cast at h4 ⊢
    nlinarith
  · have hinf : (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNFU F inp i).2.1
        N').inf.places = [PlaceWK.bcAt (F (resField inp i)).toIrrCert
          (Risch.GC.K.PlaceW.toK (infWOf (infData inp.C))) (mapP (infWOf (infData inp.C)).μ) pXK] := rfl
    rw [hinf, infExp_bc, hn]
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, PlaceWK.bcAt,
      Risch.GC.K.PlaceW.toK, List.length_map]
    simp only [infData, hT, infN, List.length_range]
    have : inp.C.n * inp.C.infExp * (inp.C.n - 1) ≤ inp.C.n * inp.C.n * inp.C.infExp := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    omega

end Risch.AlgC.M2

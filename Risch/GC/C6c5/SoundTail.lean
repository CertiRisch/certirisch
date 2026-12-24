import Risch.GC.C6c5.Pair

/-!
# ADR 0065 C6c-5 (part 3): toward S2, the tails and the torsion exit with general `N`

* `prinOfC_mul_isSome`: a torsion divisor `D = wdiv s m` and `ordAtC = some N₀`, `N₀ ∣ N`, make `prinOfC` answer on
  `N·m` over the lifted support (S9 `torsion_step`, then C6c-2's `prinOfC_complete`, `precC_liftSuppC`).

The tails for the old ℚ run (`ratTail1_residueFree`, `hu_coreC1`) were removed in ADR 0065 §28.59 with that run; their
ports over `K` are in `Risch/GK/C6c5/SemSound1.lean` and `SemRB1.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

local instance instFactMonicD5T (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-- `M1.Mults.smul` is `GC.K`'s `scaleM`. -/
lemma smul_eq_scaleM (k : ℤ) (m : Mults) : Risch.AlgC.M1.Mults.smul k m = Risch.GC.K.scaleM k m := rfl

/-- **The torsion exit's completeness, generic over `K ⊆ K′`.** -/
theorem prinOfC_mul_isSome {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] {W : Type} [Inhabited W] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']
    (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (hone : mc.one.length ≤ C.n) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true)
    (htor : ∃ D : Risch.GC.K.Divisor C, ⇑D = Risch.GC.K.wdivFun C s m ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ)
    (N₀ N : ℕ) (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N₀) (hdvd : N₀ ∣ N) (Nl : ℕ)
    (hNl : precNC C B Bi δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) m) ≤ Nl) :
    (prinOfC C B mc Bi δ (liftSuppC C s Nl) (Risch.AlgC.M1.Mults.smul (N : ℤ) m)).isSome := by
  obtain ⟨D, hD, htor⟩ := htor
  obtain ⟨φ, hφ⟩ := torsion_step hK D' ι S C hn hl hA s hs xA yA a hbase m D hD htor N₀ N h hdvd
  obtain ⟨hs', hcm, hw, -⟩ := liftSuppC_spec S C s hs Nl
  have hmN : Risch.GC.K.checkMults s (Risch.AlgC.M1.Mults.smul (N : ℤ) m) = true :=
    Risch.GC.K.checkMults_scaleM _ hm
  refine prinOfC_complete S C hA hone _ hs' _ (by rw [hcm]; exact hmN)
    (precC_liftSuppC S C hA s hs _ hmN _ hNl) ⟨N • D, φ, ?_, hφ⟩
  rw [hw]
  funext Q
  rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD Q, smul_eq_scaleM, Risch.GC.K.wdivFun_scaleM]

/-- A principal multiple of `g•D₁` is a principal multiple of `D₁`. -/
lemma tor_of_scale {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]
    (D₁ : Risch.GC.K.Divisor C) (g : ℕ) (hg : 0 < g)
    (h : ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel C (N • (g • D₁)) 0 a) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D₁) 0 φ := by
  obtain ⟨N, hN, a, ha⟩ := h
  refine ⟨N * g, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), a, ?_⟩
  rwa [mul_nsmul']

end Risch.GC.C6c.D5

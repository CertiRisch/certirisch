import Risch.GC.C6c3.RedInst
import Risch.GC.C6c3.Finite
import Risch.GC.K.Pad
import Risch.GC.K.PrinCompleteG5
import Risch.GC.C6c.PrinRead

/-!
# ADR 0065 C6c-3: the order test is exact on `C₀` (S4, S7), termination (S5), and the search (D4, S6)

Statements verbatim from the signed statement draft v1 (2026-12-18, sha256 `b1673d6c5bbad9b2…`; ADR 0065 §28.23).

* S4 `ordTestC_complete`: C6c-2's S6 `prinOfC_complete` over `ZMod p` (perfect), on the lifted `s̄`, with `precC`
  from S8 `precC_liftSuppC` and `SuppFacts` from the gate's `checkSuppK irrZp` (`checkSupp_facts`, S7
  `liftSuppC_spec`); `wdivFun` is linear in the multiplicities (`wdivFun_scaleM`).
* S7 `ordTestC_sound`: C6c-2's S5 `prinOfC_sound`, the same facts.
* S5 `exists_ordTestC`: S1 (instances), the gate's `degWK s̄ m̄ = 0` through C6c-6's S8 `deg_wdiv_eq_degWK`, S3
  `torsion_of_finite` on `C₀` (accepted: `goodRedCK`), and S4.
* D4 `ordC`, S6 `ordC_spec` (proved in the draft, moved verbatim).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Ord

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)

section Gate

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

lemma redAll_eq_some {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {Bs : OrderBasis K} {mcs : MaxCert K} {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)}
    {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0)) :
    Risch.GC.C6.redCK R C = some C0 ∧ Risch.GC.C6.redBK R B = some B0 ∧ Risch.GC.C6.redMCK R mc = some mc0 ∧
      Risch.GC.C6.redBK R Bi = some Bi0 ∧ Risch.GC.C6.redMCK R mci = some mci0 ∧
      Risch.GC.C6.redBK R Bs = some Bs0 ∧ Risch.GC.C6.redMCK R mcs = some mcs0 := by
  unfold redAll at hred
  cases h1 : Risch.GC.C6.redCK R C <;> cases h2 : Risch.GC.C6.redBK R B <;> cases h3 : Risch.GC.C6.redMCK R mc <;>
    cases h4 : Risch.GC.C6.redBK R Bi <;> cases h5 : Risch.GC.C6.redMCK R mci <;>
    cases h6 : Risch.GC.C6.redBK R Bs <;> cases h7 : Risch.GC.C6.redMCK R mcs <;>
    simp_all [Option.bind_eq_bind]

/-- What the gate gives, once `redAll` is known (amended: the support's checks on `Bs0, mcs0`; the reduced
acceptance on `Bi0, mci0` from `goodRedCK`). -/
lemma gate_parts {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {Bs : OrderBasis K} {mcs : MaxCert K} {δ : List ℤ} {s : Risch.GC.K.WSuppK K W} {m : Mults}
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0)) :
    C.n % R.p ≠ 0 ∧ Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true ∧ intSuppC R s = true ∧
      AC.checkAccept C0 B0 mc0 Bi0 mci0 δ = true ∧ mc0.one.length ≤ C0.n ∧
      Risch.GC.K.checkSuppK (irrZp R.p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcs0 s m).1 = true ∧
      Risch.GC.K.checkMults (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2 = true ∧
      degWK (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2 = 0 := by
  have h' := h
  unfold redGateC at h'
  rw [hred] at h'
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq, and_assoc] at h'
  obtain ⟨-, hpn, hgood, hint, hone, hcs, hcm, hdeg⟩ := h'
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := redAll_eq_some R hred
  have hA : AC.checkAccept C0 B0 mc0 Bi0 mci0 δ = true := by
    have := hgood
    unfold Risch.GC.C6.goodRedCK at this
    rw [h1, h2, h3, h4, h5] at this
    exact this
  exact ⟨hpn, hgood, hint, hA, hone, hcs, hcm, hdeg⟩

end Gate

section Exact

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

lemma wdivFun_smul {F : Type} [Field F] [DecidableEq F] [PerfectField F] {W' : Type} [Inhabited W'] (C : Curve F)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)] (s : Risch.GC.K.WSuppK F W')
    (N : ℕ) (m : Mults) (D0 : Risch.GC.K.Divisor C) (hD0 : ⇑D0 = Risch.GC.K.wdivFun C s m) :
    Risch.GC.K.wdivFun C s (Risch.AlgC.M1.Mults.smul (N : ℤ) m) = ⇑(N • D0) := by
  funext P
  rw [show Risch.AlgC.M1.Mults.smul (N : ℤ) m = Risch.GC.K.scaleM (N : ℤ) m from rfl, Risch.GC.K.wdivFun_scaleM,
    Finsupp.smul_apply, hD0, nsmul_eq_mul]

/-- **C6c-3-S4 `ordTestC_complete` (amended, §28.27 (A)).** Behind the gate, if `N·D̄` is principal on `C₀`
(`D̄ = wdiv s̄ m̄`, `s̄` built through the support's `mcs0`), the test passes. -/
theorem ordTestC_complete (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    (D0 : Risch.GC.K.Divisor C0)
    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2)
    (N : ℕ) (hN : 1 ≤ N) (hpr : ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ) :
    ordTestC R C B mc Bi mci Bs mcs δ s m N = true := by
  obtain ⟨-, -, -, hA, hone, hcs, hcm, -⟩ := gate_parts R h hred
  have hs := Risch.GC.K.checkSupp_facts C0 hcs
  set sm := redSuppC R C0.n mc0 mcs0 s m with hsm
  set mN := Risch.AlgC.M1.Mults.smul (N : ℤ) sm.2 with hmN
  have hcmN : Risch.GC.K.checkMults sm.1 mN = true := Risch.GC.K.checkMults_scaleM _ hcm
  set P := precNC C0 B0 Bi0 δ sm.1 mN
  obtain ⟨hs', hcm', hw', -⟩ := liftSuppC_spec (irrZp R.p) C0 sm.1 hs P
  have hp := precC_liftSuppC (irrZp R.p) C0 hA sm.1 hs mN hcmN P le_rfl
  obtain ⟨φ, hφ⟩ := hpr
  have hsome := prinOfC_complete (irrZp R.p) C0 hA hone (liftSuppC C0 sm.1 P) hs' mN
    ((hcm' mN).trans hcmN) hp ⟨N • D0, φ, by rw [hw' mN, hmN, wdivFun_smul C0 sm.1 N sm.2 D0 hD0], hφ⟩
  unfold ordTestC
  rw [hred]
  exact hsome

/-- **C6c-3-S7 `ordTestC_sound` (amended, §28.27 (A)).** Behind the gate, a passing test means `N·D̄` is principal
on `C₀`. -/
theorem ordTestC_sound (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    (D0 : Risch.GC.K.Divisor C0)
    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2)
    (N : ℕ) (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ := by
  obtain ⟨-, -, -, hA, hone, hcs, hcm, -⟩ := gate_parts R h hred
  have hs := Risch.GC.K.checkSupp_facts C0 hcs
  set sm := redSuppC R C0.n mc0 mcs0 s m with hsm
  set mN := Risch.AlgC.M1.Mults.smul (N : ℤ) sm.2 with hmN
  set P := precNC C0 B0 Bi0 δ sm.1 mN
  have hT' := hT
  unfold ordTestC at hT'
  rw [hred] at hT'
  obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hT'
  obtain ⟨hs', -, hw', -⟩ := liftSuppC_spec (irrZp R.p) C0 sm.1 hs P
  obtain ⟨D, E, hD, hE, hDE⟩ := prinOfC_sound (irrZp R.p) C0 B0 mc0 Bi0 Bs0 mcs0 δ _ hs' mN pc hpc
  have hDN : D = N • D0 := DFunLike.coe_injective (by rw [hD, hw' mN, hmN, wdivFun_smul C0 sm.1 N sm.2 D0 hD0])
  have hE0 : E = 0 := DFunLike.coe_injective (hE.trans (Risch.GC.C6c.wdivFun_zeroOnK (C := C0) _))
  exact ⟨_, hDN ▸ hE0 ▸ hDE⟩

/-- **C6c-3-S5 `exists_ordTestC` (amended, §28.27 (A))** (termination): behind the gate, some `N ≥ 1` passes the
test. -/
theorem exists_ordTestC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) :
    ∃ k, ordTestC R C B mc Bi mci Bs mcs δ s m (k + 1) = true := by
  have hsome : (redAll R C B mc Bi mci Bs mcs).isSome := by
    cases hr : redAll R C B mc Bi mci Bs mcs with
    | none => unfold redGateC at h; rw [hr] at h; simp at h
    | some _ => rfl
  obtain ⟨⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0⟩, hred⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hpn, hgood, -, hA, -, hcs, hcm, hdeg⟩ := gate_parts R h hred
  obtain ⟨hC0, -⟩ := redAll_eq_some R hred
  obtain ⟨hirr, hsep, -, -⟩ := redInst R C B mc Bi mci δ C0 hC0 hgood hpn
  have : Fact (Irreducible C0.toPolyK) := ⟨hirr⟩
  have hs := Risch.GC.K.checkSupp_facts C0 hcs
  obtain ⟨D0, hD0⟩ := Risch.GC.K.wdiv_exists_of C0 B0 mc0 Bs0 mcs0 _ _ hs hcm
  have hdeg0 : Risch.GC.C5c.Divisor.deg C0 D0 = 0 := by
    rw [deg_wdiv_eq_degWK (irrZp R.p) C0 _ hs _ hcm D0 hD0]; exact hdeg
  obtain ⟨N, hN, hpr⟩ := torsion_of_finite C0 hA D0 hdeg0
  refine ⟨N - 1, ?_⟩
  rw [Nat.sub_add_cancel hN]
  exact ordTestC_complete R C B mc Bi mci Bs mcs δ s m h hred D0 hD0 N hN hpr

/-- **C6c-3-D4 `ordC` (amended: the extra pair is passed through).** The least `N ≥ 1` with `ordTestC`. -/
def ordC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) : ℕ :=
  Nat.find (exists_ordTestC R C B mc Bi mci Bs mcs δ s m h) + 1

/-- **C6c-3-S6 `ordC_spec` (amended: the extra pair is passed through; proved).** -/
theorem ordC_spec (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) :
    1 ≤ ordC R C B mc Bi mci Bs mcs δ s m h ∧
      ordTestC R C B mc Bi mci Bs mcs δ s m (ordC R C B mc Bi mci Bs mcs δ s m h) = true ∧
      ∀ N, 1 ≤ N → N < ordC R C B mc Bi mci Bs mcs δ s m h → ordTestC R C B mc Bi mci Bs mcs δ s m N = false := by
  refine ⟨Nat.le_add_left 1 _, Nat.find_spec (exists_ordTestC R C B mc Bi mci Bs mcs δ s m h), fun N h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hk : k < Nat.find (exists_ordTestC R C B mc Bi mci Bs mcs δ s m h) := by
    unfold ordC at h2; omega
  have := Nat.find_min (exists_ordTestC R C B mc Bi mci Bs mcs δ s m h) hk
  simpa using this

end Exact

end Risch.GC.C6c.Ord

import Risch.GC.C6c3b.Gate
import Risch.GC.C6c3.Hred

/-!
# ADR 0065 C6c-3b: S10 `redSuppC_pullback`, S11 `hred_of_ordTestC`, S11c `ordC_hred`

Texts verbatim from the frozen amendment draft (§28.27 (A); `~/scratch/adr65/c6c/d2p/frozen-v1/Draft.lean`,
namespace `Risch.GC.C6c.D2P`), here under C6c-3's namespace `Risch.GC.C6c.Ord`. S10 from `redSuppC_pullback_of'`
(`mcx := mcs₀`) and the gate's facts (`Risch.GC.C6c3b.Gate`); S11 from S10 through `hred_of_ordTestC_of`; S11c from
S6 `ordC_spec` and S11.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Ord

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)

section Hred

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

/-- **C6c-3-S10 `redSuppC_pullback` (C6c-3b draft, amended, §28.27 (A)).** `hs` on the support's pair `Bs, mcs`;
`hred` and `s̄` with the support's reduced pair; `redDivK` on the accepted `Bi`. -/
theorem redSuppC_pullback (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ D0 : Risch.GC.K.Divisor C0,
      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2 ∧
      ∀ ιF : FF C0 →+* FF (redCurveK R C), RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF →
        ∀ (Q' : Risch.GC.K.Place (redCurveK R C)) (Q : Risch.GC.K.Place C0),
          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →
          redDivK R C B Bi D Q' = D0 Q := by
  obtain ⟨-, hg, hint, -, -, hcs, hm0, -⟩ := gate_parts R hgate hred
  obtain ⟨hC0, hB0, hmc0, hBi0, hmci0, -, -⟩ := redAll_eq_some R hred
  have hs0 := Risch.GC.K.checkSupp_facts (S := irrZp R.p) (C := C0) hcs
  obtain ⟨hint1, hint2⟩ := Risch.GC.C6c3b.int_of_intSuppC R hint
  have hlen : m.fin.length = s.fins.length := by
    have := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1
  have hn0 : 0 < C0.n := by
    have hn := Risch.GC.C5b.OverK.n_pos_of_accept hA
    unfold Risch.GC.C6.redCK at hC0
    cases h : Risch.GC.C6.redLK R C.low with
    | none => rw [h] at hC0; simp at hC0
    | some l => rw [h] at hC0; simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at hC0; subst hC0; exact hn
  exact Risch.GC.C6c3b.redSuppC_pullback_of' R hR S C hA hg s hs m hm hint1 hint2 hC0 hB0 hmc0 hBi0 hmci0 hs0 hm0
    (Risch.GC.C6c3b.redSuppC_irr R hlen hs0 hn0) (Risch.GC.C6c3b.redSuppC_cop R hlen hs0 hn0) D hD


/-- **C6c-3-S11 `hred_of_ordTestC` (C6c-3b draft, amended, §28.27 (A)).** -/
theorem hred_of_ordTestC (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (N : ℕ) (hN : 1 ≤ N) (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ :=
  hred_of_ordTestC_of R C s m hgate D
    (fun hred => redSuppC_pullback R S C hA s hs m hm σ hR hgate hred D hD) N hT


/-- **C6c-3-S11c `ordC_hred` (C6c-3b draft, amended; proved from S6 and S11).** -/
theorem ordC_hred (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C)
      (ordC R C B mc Bi mci Bs mcs δ s m hgate • redDivK R C B Bi D) 0 φ :=
  hred_of_ordTestC R S C hA s hs m hm σ hR hgate D hD _ (ordC_spec R C B mc Bi mci Bs mcs δ s m hgate).1
    (ordC_spec R C B mc Bi mci Bs mcs δ s m hgate).2.1


end Hred

end Risch.GC.C6c.Ord

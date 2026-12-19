import Risch.GC.C6c3.Ord
import Risch.GC.C6c3.FFRed

/-!
# ADR 0065 C6c-3: `hred` from a passing order test, given the pullback of `D̄` (S11's reduction to S10)

`hred_of_ordTestC_of` is S11 `hred_of_ordTestC` with S10 `redSuppC_pullback`'s conclusion as a hypothesis (`hpb`):
S7 (`ordTestC_sound`) on `C₀`, S9 (`exists_ffRed`, transported to `redCurveK R C = mapC C₀`), and L9 (S8
`principal_baseChange`). S11 itself is this lemma applied to S10.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Ord

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)

/-- S9 for any curve equal to `mapC C₀` (instances on that curve). -/
theorem exists_ffRed_of_eq (p : ℕ) [Fact p.Prime] (C0 : Curve (ZMod p)) [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod p)) (FF C0)] (C' : Curve (Kbar p))
    (hC' : C' = CM.mapC (algebraMap (ZMod p) (Kbar p)) C0) [Fact (Irreducible C'.toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar p)) (FF C')] :
    ∃ ιF : FF C0 →+* FF C', RelMap0 (algebraMap (ZMod p) (Kbar p)) C0 C' ιF ∧
      ∀ Q' : Risch.GC.K.Place C', ∃ Q : Risch.GC.K.Place C0,
        ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z := by
  subst hC'
  exact exists_ffRed p C0

section Hred

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

lemma redCurveK_eq_mapC {C : Curve K} {C0 : Curve (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R C = some C0) :
    redCurveK R C = CM.mapC (algebraMap (ZMod R.p) (Kbar R.p)) C0 := by
  unfold redCurveK
  rw [hC0]

/-- `redAll` answers behind the gate. -/
lemma redAll_isSome_of_gate {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {Bs : OrderBasis K} {mcs : MaxCert K} {δ : List ℤ} {s : Risch.GC.K.WSuppK K W} {m : Mults}
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) : (redAll R C B mc Bi mci Bs mcs).isSome := by
  cases hr : redAll R C B mc Bi mci Bs mcs with
  | none => unfold redGateC at h; rw [hr] at h; simp at h
  | some _ => rfl

/-- **S11 from S10's conclusion (amended, §28.27 (A)).** `hpb` reads `s̄` built through the support's `mcs0`;
`redDivK` stays on the accepted `Bi` (C5c's spec-level reduction, unchanged). -/
theorem hred_of_ordTestC_of (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C)
    (hpb : ∀ {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)},
      redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) →
      ∀ [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)],
      ∃ D0 : Risch.GC.K.Divisor C0,
        ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2 ∧
        ∀ ιF : FF C0 →+* FF (redCurveK R C), RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF →
          ∀ (Q' : Risch.GC.K.Place (redCurveK R C)) (Q : Risch.GC.K.Place C0),
            (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →
            redDivK R C B Bi D Q' = D0 Q)
    (N : ℕ) (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ := by
  obtain ⟨⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0⟩, hred⟩ := Option.isSome_iff_exists.1 (redAll_isSome_of_gate R hgate)
  obtain ⟨hpn, hgood, -⟩ := gate_parts R hgate hred
  obtain ⟨hC0, -⟩ := redAll_eq_some R hred
  obtain ⟨hirr, hsep, -, -⟩ := redInst R C B mc Bi mci δ C0 hC0 hgood hpn
  have : Fact (Irreducible C0.toPolyK) := ⟨hirr⟩
  obtain ⟨D0, hD0, hpull⟩ := hpb hred
  obtain ⟨φ, hφ⟩ := ordTestC_sound R C B mc Bi mci Bs mcs δ s m hgate hred D0 hD0 N hT
  obtain ⟨ιF, hι, hover⟩ := exists_ffRed_of_eq R.p C0 (redCurveK R C) (redCurveK_eq_mapC R hC0)
  refine ⟨ιF φ, principal_baseChange C0 (redCurveK R C) ιF D0 (redDivK R C B Bi D) (fun Q' => ?_) N φ hφ⟩
  obtain ⟨Q, hQ⟩ := hover Q'
  exact ⟨Q, hQ, hpull ιF hι Q' Q hQ⟩

end Hred

end Risch.GC.C6c.Ord

import Risch.AlgC.M3.ResDivDeg3

/-!
# ADR 0060 stage S3: M3-K1 `resDiv_spec3` (M1-S19 on K1, bridge 1)

`resDivOf3 F inp = (m, s, mD)` on `S₁`: `1 ≤ m`, `checkSuppP3`, `checkMults`, `degW = 0`
(`degW_resDivOf3`), and at every `DPlace` over a place `P` with index `k`, `m·res = k·mult_P`
(`resDiv_forall3`).
-/

section
namespace Risch.AlgC.M1
open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-resDiv_spec (`resDiv_spec`; source: M1-S19 [bridge 1, amendment C]).** Generated K1 text (ADR 0060 part 2). -/
theorem resDiv_spec3 (F : FactorDeliverable) {inp : AlgInput} (hS : S1K inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] :
    1 ≤ (resDivOf3 F inp).1 ∧ checkSuppP3 inp.C (resDivOf3 F inp).2.1 = true ∧
    checkMults (resDivOf3 F inp).2.1 (resDivOf3 F inp).2.2 = true ∧
    Risch.G5.degW (resDivOf3 F inp).2.1 (resDivOf3 F inp).2.2 = 0 ∧
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : Place inp.C)
      (k : ℕ), DOver R p P k →
      ((resDivOf3 F inp).1 : Ck) * p.res (R.gVal - g0Val R) =
        (k : Ck) * (wdivFun inp.C (resDivOf3 F inp).2.1 (resDivOf3 F inp).2.2 P : Ck) := by
  exact ⟨resDivOf3_m F inp, checkSuppP3_resDivOf3 F hS.1.1 hS.1.2, checkMults_resDivOf3 F inp,
    degW_resDivOf3 F hS hlen, fun _ _ _ _ _ _ _ _ _ R p P k hP => resDiv_forall3 F hS hlen R p P k hP⟩
end Risch.AlgC.M1
end

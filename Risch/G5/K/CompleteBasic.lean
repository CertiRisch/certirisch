import Risch.G5.K.CompleteDefs
import Risch.GC.K.Rep
import Risch.GC.K.Pad

/-!
# ADR 0058 part A S2: G5 `CompleteBasic`'s lemmas route (a) reaches, over `K`

`redPt_ptBarσ` (`main`'s `redPt_ptBar` through `σ₀`) and `oldDiv_of_checkSupp_of` (old divisors keep
their meaning on an extended support), statements as `main`'s over `K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K CompPoly Valued
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `Ā` is the reduction of `A` (`x_A` integral). -/
lemma redPt_ptBarσ (σ₀ : K →+* ℚ_[p]) (xA yA : K) (hx : ‖algebraMap ℚ_[p] 𝕂 (σ₀ xA)‖ ≤ 1) :
    G5.redPt (some (algebraMap ℚ_[p] 𝕂 (σ₀ xA), algebraMap ℚ_[p] 𝕂 (σ₀ yA))) = ptBarσ σ₀ xA yA := by
  have hx' : ‖σ₀ xA‖ ≤ 1 := by simpa using hx
  simp [G5.redPt, ptBarσ, hx']

end Padic

/-- **Old divisors keep their meaning** on `s′ = extS (repS s r) ext` whenever `s` and `s′` have support
facts. -/
lemma oldDiv_of_checkSupp_of {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}
    (hs : SuppFacts S C B mc Bi mci s) (r : SRepK K W) (ext : List (FibreWK K W))
    (h : SuppFacts S C B mc Bi mci (Risch.GC.K.extS (Risch.GC.K.repS s r) ext)) (m : Risch.GC.Mults)
    (hm : Risch.GC.K.checkMults s m = true) :
    Risch.GC.K.wdivFun C (Risch.GC.K.extS (Risch.GC.K.repS s r) ext) (Risch.GC.K.extD m ext) =
      Risch.GC.K.wdivFun C s m := by
  have hlen : m.fin.length = (Risch.GC.K.repS s r).fins.length := by
    have := (Risch.GC.K.checkMults_spec hm).1
    simp [Risch.GC.K.repS, this]
  funext P
  rw [Risch.GC.K.wdivFun_extD C (Risch.GC.K.repS s r) ext m hlen P,
    Risch.GC.K.wdivFun_repS_of B mc Bi mci s r m hs (Risch.GC.K.checkSupp_of_extS_of C B mc Bi mci _ ext h)]

end Risch.G5.K

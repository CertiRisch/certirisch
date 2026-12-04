import Risch.AlgC.M3.RedDeg3
import Risch.AlgC.M3.BridgeQ3
import Risch.GC.Div.G3a
import Risch.K0.CompatGC

/-!
# ADR 0060 stage S4: D-S3c over `ℚ` on the K1 model

`redDivσ3` at `algebraMap ℚ ℚ_[p]` is `redDiv3` (`overPlσ3_iff`), and ℚ's `SuppFacts` is the generic
one at `WSupp.toK` (`suppFacts_toK`), so the `ℚ` text follows from the `K` one.
-/

namespace Risch.AlgC.M3

open Polynomial Risch.GC CompPoly

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `ptsRedσ3` at `ℚ → ℚ_[p]` is `ptsRed3`. -/
lemma ptsRedσ3_eq (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] (f : Risch.GC.PQ) (v : Risch.GC.Place C) :
    ptsRedσ3 (algebraMap ℚ ℚ_[p]) C f v = ptsRed3 (p := p) C f v := by
  have hs : {P | OverPlσ3 (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) C f v P} = {P | OverPl3 (p := p) C f v P} := by
    ext P; exact overPlσ3_iff C f v P
  unfold ptsRedσ3 ptsRed3
  split_ifs with h1 h2 h2
  · exact Finset.sum_congr (Set.Finite.toFinset_inj.2 hs) fun _ _ => rfl
  · exact absurd (hs ▸ h1) h2
  · exact absurd (hs ▸ h2) h1
  · rfl

/-- `redDivσ3` at `ℚ → ℚ_[p]` is `redDiv3`. -/
lemma redDivσ3_eq (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] (f : Risch.GC.PQ) (D : Risch.GC.Divisor C) :
    redDivσ3 (algebraMap ℚ ℚ_[p]) C f D = redDiv3 (p := p) C f D := by
  unfold redDivσ3 redDiv3
  congr 1
  funext v m
  exact congrArg (m • ·) (ptsRedσ3_eq C f v)

end Risch.AlgC.M3

section
namespace Risch.G5
open Polynomial Risch.GC CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {p : ℕ} [hp : Fact p.Prime]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-redDiv_deg_of (`redDiv_deg_of`; source: D-S3c).** Generated K1 text (ADR 0060 part 2). -/
theorem redDiv_deg_of3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : SuppFacts C B mc Bi mci s) (hm : checkMults s m = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    Risch.AlgC.M3.degK3 (Risch.AlgC.M3.redDiv3 (p := p) C f D) =
      degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := by
  have h := Risch.G5.K.redDiv_deg_of3 (S := Risch.GC.K.irrQZ) (algebraMap ℚ ℚ_[p]) C f hf ⟨gw.s, gw.t⟩ hgw
    B mc Bi mci (Risch.GC.K.WSupp.toK s) m (Risch.GC.suppFacts_toK C hs)
    (by rw [Risch.GC.K.checkMults_toK]; exact hm) D
    (fun v => (hD v).trans (congrFun (Risch.K0.Wrap.wdivFun_eq C s m) v).symm)
  rw [Risch.AlgC.M3.redDivσ3_eq, Risch.K0.G5C.degEK_toK] at h
  rw [h]
  congr 1
  simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.zip_map_left, List.map_map, Function.comp_def,
    Prod.map_fst, Prod.map_snd, id_eq]
  rfl
end Risch.G5
end


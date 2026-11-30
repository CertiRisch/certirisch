import Risch.K0.CompatGC
import Risch.G5.RepDefs

/-!
# K0-2a: the conversions, the `SRep` part (ADR 0057, Appendix A.9c)

ℚ's `SRep` converted to the generic one, and A.5's lemmas. The fast path `irrQZ`, the `PlaceW`,
`FibreW`, `WSupp` conversions and the checkers' conversion lemmas are in `Risch.K0.CompatGC` (moved
there verbatim by debt 21 S2, 2026-11-27).
-/

namespace Risch.GC.K

open CompPoly
open Risch.AlgC (IrrCertSystem)

/-! ### A.9c The `SRep` conversion and A.5's lemmas (re-review L-2) -/

def SRep.toK (r : G5.SRep) : SRepK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨r.fin.map (·.map (·.map PlaceW.toK)), r.inf.map (·.map PlaceW.toK)⟩

theorem repFibre_toK (fw : GC.FibreW) (o : Option (List GC.PlaceW)) :
    repFibre (FibreW.toK fw) (o.map (·.map PlaceW.toK)) = FibreW.toK (G5.repFibre fw o) := by
  cases o <;> rfl

theorem repS_toK (s : GC.WSupp) (r : G5.SRep) : repS (WSupp.toK s) (SRep.toK r) = WSupp.toK (G5.repS s r) := by
  have hn : (none : Option (List (PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert)))) =
      (none : Option (List GC.PlaceW)).map (·.map PlaceW.toK) := rfl
  simp only [repS, G5.repS, WSupp.toK, SRep.toK]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have hgd : ∀ (l : List (Option (List GC.PlaceW))) (j : ℕ),
        (l.map (Option.map (List.map PlaceW.toK))).getD j none = (l.getD j none).map (List.map PlaceW.toK) := by
      intro l j; rw [hn, List.getD_map]
    simp only [List.getElem_mapIdx, List.getElem_map]
    simp only [show (fun x : Option (List GC.PlaceW) => Option.map (fun x => List.map PlaceW.toK x) x) =
      Option.map (List.map PlaceW.toK) from rfl, hgd, repFibre_toK]
  · exact repFibre_toK _ _

theorem precAtLeast_toK (s : GC.WSupp) (N₀ : ℕ) : precAtLeast (WSupp.toK s) N₀ = G5.precAtLeast s N₀ := by
  simp only [precAtLeast, G5.precAtLeast, WSupp.toK, FibreW.toK, List.all_map, Function.comp_def]
  rfl

theorem checkRepOld_toK (C : GC.Curve) (B Bi : GC.OrderBasis) (s : GC.WSupp) (r : G5.SRep) :
    checkRepOldK irrQZ C B Bi (WSupp.toK s) (SRep.toK r) =
      G5.checkRepOld C B Bi s r := by
  have hn : (none : Option (List (PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert)))) =
      (none : Option (List GC.PlaceW)).map (·.map PlaceW.toK) := rfl
  have hfd : FibreW.toK default = default := rfl
  have hgf : ∀ (l : List GC.FibreW) (i : ℕ), (l.map FibreW.toK).getD i default = FibreW.toK (l.getD i default) := by
    intro l i; rw [← hfd, List.getD_map]
  simp only [checkRepOldK, G5.checkRepOld, WSupp.toK, SRep.toK, List.length_map, hn, List.getD_map,
    Option.isNone_map, hgf, ← checkFibre_toK]

end Risch.GC.K

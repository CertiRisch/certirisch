import Risch.K0.CompatPl
import Risch.GC.Div.Defs

/-!
# K0-2a: ℚ's fast path and the conversions, the curve-stack part (ADR 0057, Appendix A.8–A.9b)

ADR 0057 (signed off 2026-11-24, v3, K0-2a's scope): ℚ's irreducibility fast path as an
`IrrCertSystem` (`irrQZ`, review M-3), ℚ's witnesses converted to the generic ones (`PlaceW.toK`,
`FibreW.toK`, `WSupp.toK`, `SRep.toK`), and the conversion lemmas: each of ℚ's checkers
(`checkPlace` … `checkRed`, `repS`, `precAtLeast`, `checkRepOld`) is the generic one at `K = ℚ`,
`S = irrQZ`. The proofs of `checkL_toK`, `checkPrin_toK` and `checkRed_toK` are the re-review's
(`notes/reviews/2026-11-24-adr57b.md`, run item 6), adopted. These are ℚ wrappers: Appendix C's
interface check allowlists them by name.

Debt 21 S2 (2026-11-27): moved verbatim from `Risch.K0.Compat`, which keeps A.9c's `SRep` part (it
needs `Risch.G5.RepDefs`, which reaches the ℚ divisor proofs), so that those proofs can use these
conversions. Debt 21 S3 (2026-11-27): the places part (A.8: `irrQZ`, `PlaceW.toK`, `FibreW.toK`,
`checkPlace_toK`, `checkFibre_toK`) moved verbatim to `Risch.K0.CompatPl`, below ℚ's place proofs.
-/

namespace Risch.GC.K

open CompPoly
open Risch.AlgC (IrrCertSystem)

/-! ### A.9b The divisor layer's conversions (K0-Q3, continued) -/

def WSupp.toK (s : GC.WSupp) : WSuppK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨s.fins.map FibreW.toK, FibreW.toK s.inf⟩

/-- **K0-Q3.** The support check likewise. -/
theorem checkSupp_toK (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis)
    (mci : GC.MaxCert) (s : GC.WSupp) :
    GC.checkSupp C B mc Bi mci s = checkSuppK irrQZ C B
      mc Bi mci (WSupp.toK s) := by
  have hπ : ∀ fw : GC.FibreW, (FibreW.toK fw).π = fw.π := fun _ => rfl
  simp only [GC.checkSupp, checkSuppK, WSupp.toK, List.all_map, Function.comp_def, ← checkFibre_toK,
    List.map_map, hπ]
  rfl

/-- **K0-Q3.** The `L(D)` check likewise. -/
theorem checkL_toK (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis)
    (mci : GC.MaxCert) (s : GC.WSupp) (m : Mults) (lc : GC.LCert) :
    GC.checkL C B mc Bi mci s m lc = checkLK irrQZ C B
      mc Bi mci (WSupp.toK s) m lc := by
  have hfins : (WSupp.toK s).fins = s.fins.map FibreW.toK := rfl
  have hinfp : (WSupp.toK s).inf = FibreW.toK s.inf := rfl
  have hpl : ∀ fw : GC.FibreW, (FibreW.toK fw).places = fw.places.map PlaceW.toK := fun _ => rfl
  have hπ : ∀ fw : GC.FibreW, (FibreW.toK fw).π = fw.π := fun _ => rfl
  have hmults : ∀ m, checkMults (WSupp.toK s) m = GC.checkMults s m := by
    intro m
    simp only [checkMults, GC.checkMults, hfins, hinfp, hpl, List.length_map, List.zip_map_left, List.all_map,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  have hmem : ∀ δ w m u, memFin C B δ (PlaceW.toK w) m u = GC.memFin C B δ w m u :=
    fun _ _ _ _ => rfl
  have hband : ∀ δ w m u, bandFin C B δ (PlaceW.toK w) m u = GC.bandFin C B δ w m u :=
    fun _ _ _ _ => rfl
  have hpsi : ∀ N δ fw ms, psiFin C B N δ (FibreW.toK fw) ms = GC.psiFin C B N δ fw ms := by
    intro N δ fw ms
    simp only [psiFin, GC.psiFin, hpl, hπ, List.zip_map_left, List.flatMap_map, Prod.map_fst, Prod.map_snd, id_eq, hband]
    rfl
  have hinf : ∀ S w m a, memInf C S (PlaceW.toK w) m a = GC.memInf C S w m a := fun _ _ _ _ => rfl
  have hpsiI : ∀ S As fw ms, psiInf C S As (FibreW.toK fw) ms = GC.psiInf C S As fw ms := by
    intro S As fw ms
    simp only [psiInf, GC.psiInf, hpl, List.zip_map_left, List.flatMap_map, Prod.map_fst, Prod.map_snd, id_eq]
    rfl
  have hic : infCoords C B = GC.infCoords C B := rfl
  simp only [checkLK, ← checkSupp_toK, hmults]
  simp only [GC.checkL, hfins, hinfp, hpl, hπ, List.map_map, Function.comp_def,
    List.length_map, List.zip_map_left, List.all_map, Prod.map_fst, Prod.map_snd, id_eq, hmem, hpsi, hinf, hpsiI, hic]
  rfl

/-- **K0-Q3.** The principal-divisor check likewise. -/
theorem checkPrin_toK (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis)
    (mci : GC.MaxCert) (s : GC.WSupp) (mD mE : Mults) (pc : GC.PCert) :
    GC.checkPrin C B mc Bi mci s mD mE pc = checkPrinK irrQZ C B
      mc Bi mci (WSupp.toK s) mD mE
      pc := by
  have hfins : (WSupp.toK s).fins = s.fins.map FibreW.toK := rfl
  have hinfp : (WSupp.toK s).inf = FibreW.toK s.inf := rfl
  have hpl : ∀ fw : GC.FibreW, (FibreW.toK fw).places = fw.places.map PlaceW.toK := fun _ => rfl
  have hπ : ∀ fw : GC.FibreW, (FibreW.toK fw).π = fw.π := fun _ => rfl
  have hmults : ∀ m, checkMults (WSupp.toK s) m = GC.checkMults s m := by
    intro m
    simp only [checkMults, GC.checkMults, hfins, hinfp, hpl, List.length_map, List.zip_map_left, List.all_map,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  have hof : ∀ δ w u, ordFin C B δ (PlaceW.toK w) u = GC.ordFin C B δ w u := fun _ _ _ => rfl
  have hoi : ∀ δ w u, ordInf C B δ (PlaceW.toK w) u = GC.ordInf C B δ w u := fun _ _ _ => rfl
  simp only [checkPrinK, ← checkSupp_toK, hmults]
  simp only [GC.checkPrin, hfins, hinfp, hpl, hπ, List.map_map, Function.comp_def,
    List.length_map, List.zip_map_left, List.all_map, Prod.map_fst, Prod.map_snd, id_eq, hof, hoi]

/-- **K0-Q3.** The reducedness check likewise. -/
theorem checkRed_toK (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis)
    (mci : GC.MaxCert) (s : GC.WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : GC.LCert) :
    GC.checkRed C B mc Bi mci s m A lc = checkRedK irrQZ C B
      mc Bi mci (WSupp.toK s) m A
      lc := by
  have hd : PlaceW.toK default = default := rfl
  have hfd : FibreW.toK default = default := rfl
  have hg : ∀ (l : List GC.PlaceW) (i : ℕ), (l.map PlaceW.toK).getD i default = PlaceW.toK (l.getD i default) := by
    intro l i; rw [← hd, List.getD_map]
  have hgf : ∀ (l : List GC.FibreW) (i : ℕ), (l.map FibreW.toK).getD i default = FibreW.toK (l.getD i default) := by
    intro l i; rw [← hfd, List.getD_map]
  have hpa : (WSupp.toK s).placeAt A = PlaceW.toK (s.placeAt A) := by
    unfold WSuppK.placeAt GC.WSupp.placeAt
    split <;> simp only [WSupp.toK, FibreW.toK, hg, hgf]
  simp only [checkRedK, hpa, ← checkL_toK]
  simp only [GC.checkRed, WSupp.toK, FibreW.toK, List.length_map, hgf]
  rfl

theorem checkMults_toK (s : GC.WSupp) (m : Mults) : checkMults (WSupp.toK s) m = GC.checkMults s m := by
  simp only [checkMults, GC.checkMults, WSupp.toK, FibreW.toK, List.length_map, List.zip_map_left,
    List.all_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]

theorem placeAt_toK (s : GC.WSupp) (A : Bool × ℕ × ℕ) :
    (WSupp.toK s).placeAt A = PlaceW.toK (s.placeAt A) := by
  have hd : PlaceW.toK default = default := rfl
  have hfd : FibreW.toK default = default := rfl
  have hg : ∀ (l : List GC.PlaceW) (i : ℕ), (l.map PlaceW.toK).getD i default = PlaceW.toK (l.getD i default) := by
    intro l i; rw [← hd, List.getD_map]
  have hgf : ∀ (l : List GC.FibreW) (i : ℕ), (l.map FibreW.toK).getD i default = FibreW.toK (l.getD i default) := by
    intro l i; rw [← hfd, List.getD_map]
  unfold WSuppK.placeAt GC.WSupp.placeAt
  split <;> simp only [WSupp.toK, FibreW.toK, hg, hgf]

end Risch.GC.K

import Risch.GC.Generic
import Risch.G5.RepDefs
import Risch.Fac.Instances
import Risch.NumField.PlaceIrr

/-!
# K0-2a: ℚ's fast path and the conversions (ADR 0057, Appendix A.8–A.9c)

ADR 0057 (signed off 2026-11-24, v3, K0-2a's scope): ℚ's irreducibility fast path as an
`IrrCertSystem` (`irrQZ`, review M-3), ℚ's witnesses converted to the generic ones (`PlaceW.toK`,
`FibreW.toK`, `WSupp.toK`, `SRep.toK`), and the conversion lemmas: each of ℚ's checkers
(`checkPlace` … `checkRed`, `repS`, `precAtLeast`, `checkRepOld`) is the generic one at `K = ℚ`,
`S = irrQZ`. The proofs of `checkL_toK`, `checkPrin_toK` and `checkRed_toK` are the re-review's
(`notes/reviews/2026-11-24-adr57b.md`, run item 6), adopted. These are ℚ wrappers: Appendix C's
interface check allowlists them by name.
-/

namespace Risch.GC.K

open CompPoly
open Risch.AlgC (IrrCertSystem)

/-! ## A.8 ℚ's fast path as an `IrrCertSystem`, and the `PlaceW` conversion (review M-3) -/

/-- **K0-Q1. ℚ's fast path:** Rabin (`checkIrrQ`, no producer: an accelerator) or ADR 0033's
`ZCert` (producer `zcertOf`, which carries completeness). -/
def irrQZ : IrrCertSystem ℚ (GC.IrrCert × Option NumField.ZCert) where
  check g w := GC.checkIrrQZ g w.1 w.2
  produce g := (⟨2, []⟩, some (AlgC.zcertOf g))
  sound g w h := GC.irreducible_of_checkIrrQZ g w.1 w.2 h
  complete g hlc hi := by
    simp [GC.checkIrrQZ, AlgC.zcertOf_complete g hlc hi]

/-- **K0-Q2. The `PlaceW` conversion** (this one is real in the build too: ℚ's `PlaceW` keeps its
four irreducibility fields, decision on v1 (3)). -/
def PlaceW.toK (w : GC.PlaceW) : PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨(w.πIrr, w.πZ), w.μ, (w.μIrr, w.μZ), w.α, w.e, w.c, w.cinv, w.ys, w.M, w.z0, w.dinv, w.unif,
   w.resgen⟩

def FibreW.toK (fw : GC.FibreW) : FibreWK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨fw.π, fw.places.map PlaceW.toK, fw.sep⟩

/-- `checkIrrQZ` certifies a monic polynomial (both Rabin's and ADR 0033's checks test the leading
coefficient). -/
theorem leadingCoeff_of_checkIrrQZ {g : PQ} {c : GC.IrrCert} {z : Option NumField.ZCert}
    (h : GC.checkIrrQZ g c z = true) : g.leadingCoeff = 1 := by
  have := GC.monic_of_checkIrrQZ h
  rw [CPolynomial.leadingCoeff_toPoly]; exact this

/-- **K0-Q3. The conversion lemma:** ℚ's place check is the generic one at `irrQZ` (ADR 0057
amendment A: the monicity conjuncts are implied by `checkIrrQZ`). -/
theorem checkPlace_toK (C : GC.Curve) (B : GC.OrderBasis) (π : PQ) (w : GC.PlaceW) :
    GC.checkPlace C B π w = checkPlaceK irrQZ C B π (PlaceW.toK w) := by
  have key : ∀ (a b c d r : Bool), (a = true → c = true) → (b = true → d = true) →
      (a && (b && r)) = (c && (d && (a && (b && r)))) := by
    intro a b c d r ha hb
    cases a <;> cases b <;> simp_all
  have hπ : GC.checkIrrQZ π w.πIrr w.πZ = true → (π.leadingCoeff == 1) = true := fun h => by
    rw [leadingCoeff_of_checkIrrQZ h]; rfl
  have hμ : GC.checkIrrQZ w.μ w.μIrr w.μZ = true → (w.μ.leadingCoeff == 1) = true := fun h => by
    rw [leadingCoeff_of_checkIrrQZ h]; rfl
  unfold GC.checkPlace checkPlaceK
  simp only [Bool.and_assoc]
  exact key _ _ _ _ _ hπ hμ

/-- **K0-Q3.** The fibre check likewise. -/
theorem checkFibre_toK (C : GC.Curve) (B : GC.OrderBasis) (fw : GC.FibreW) :
    GC.checkFibre C B fw = checkFibreK irrQZ C B (FibreW.toK fw) := by
  have hd : PlaceW.toK default = default := rfl
  have hg : ∀ (l : List GC.PlaceW) (i : ℕ), (l.map PlaceW.toK).getD i default = PlaceW.toK (l.getD i default) := by
    intro l i; rw [← hd, List.getD_map]
  simp only [GC.checkFibre, checkFibreK, FibreW.toK, List.all_map, List.length_map, List.map_map,
    Function.comp_def, hg, ← checkPlace_toK]
  rfl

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

/-! ### A.9c The `SRep` conversion and A.5's lemmas (re-review L-2) -/

def SRep.toK (r : G5.SRep) : SRepK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨r.fin.map (·.map (·.map PlaceW.toK)), r.inf.map (·.map PlaceW.toK)⟩

theorem checkMults_toK (s : GC.WSupp) (m : Mults) : checkMults (WSupp.toK s) m = GC.checkMults s m := by
  simp only [checkMults, GC.checkMults, WSupp.toK, FibreW.toK, List.length_map, List.zip_map_left,
    List.all_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]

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

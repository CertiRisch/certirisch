import Risch.G5.K.CompMults
import Risch.G5.K.CompleteDefs
import Risch.G5.K.CompleteBasic
import Risch.G5.K.RedInt
import Risch.G5.K.RedGood2
import Risch.G5.K.CompRep
import Risch.G5.K.CompExtRep
import Risch.G5.K.PlaceWit
import Risch.G5.K.RedSpecBI
import Risch.G5.K.RedSpec
import Risch.G5.K.RedOverPl2
import Risch.G5.K.CompPlace
import Risch.G5.K.RedPrim
import Risch.G5.K.PlaceWitDisc
import Risch.G5.K.RedPrincipal2
import Risch.G5.K.RiemRank
import Risch.G5.K.RiemTaylor
import Risch.G5.K.RedCard
import Risch.G5.K.RedDeg
import Risch.G5.K.RiemTorsRed
import Risch.G5.K.CompDeg
import Risch.G5.K.CompRed
import Risch.G5.K.RiemDAp
import Risch.G5.K.CompCert
import Risch.G5.K.CompMath
import Risch.G5.K.CompCertK
import Risch.G5.K.WFibre
import Risch.G5.K.WFibre2
import Risch.G5.K.WAssembly
import Risch.G5.K.BaseDisc
import Risch.G5.K.BasePt
import Risch.G5.K.Branch
import Risch.G5.K.Defs
import Risch.G5.K.Det
import Risch.G5.K.DiscFactor
import Risch.G5.K.DiscPlace
import Risch.G5.K.DiscRoots
import Risch.G5.K.DiscUnique
import Risch.G5.K.DivSheet
import Risch.G5.K.Gauss
import Risch.G5.K.GoodPrime
import Risch.G5.K.InfBound
import Risch.G5.K.IntBasis
import Risch.G5.K.Internal
import Risch.G5.K.Kprime5
import Risch.G5.K.LemmaS5
import Risch.G5.K.LiftDiv
import Risch.G5.K.NilDisc
import Risch.G5.K.OCEquiv
import Risch.G5.K.OrderBranch
import Risch.G5.K.OtherSheets
import Risch.G5.K.Points
import Risch.G5.K.PolySmall
import Risch.G5.K.PowSer
import Risch.G5.K.PsiReg
import Risch.G5.K.PsiVal
import Risch.G5.K.RankLeftInv
import Risch.G5.K.RedBasic
import Risch.G5.K.RedBridge
import Risch.G5.K.RedCoords
import Risch.G5.K.RedDS2
import Risch.G5.K.RedDefs
import Risch.G5.K.RedGood
import Risch.G5.K.RedInfVal
import Risch.G5.K.RedOverPl
import Risch.G5.K.RedPrincipal
import Risch.G5.K.ResStep
import Risch.G5.K.RiemPlace
import Risch.G5.K.RiemReduced
import Risch.G5.K.RouteBDefs
import Risch.G5.K.Run
import Risch.G5.K.S0Small
import Risch.G5.K.S1Deg
import Risch.G5.K.S1Prep
import Risch.G5.K.S5Coords
import Risch.G5.K.S5Disc
import Risch.G5.K.S5Prep
import Risch.G5.K.S5Psi
import Risch.G5.K.ServiceQ
import Risch.G5.K.SheetHom
import Risch.G5.K.SheetInt
import Risch.G5.K.SheetZero
import Risch.G5.K.SheetZero2
import Risch.G5.K.SheetZeroDiv
import Risch.G5.K.ShiftSmall
import Risch.G5.K.Sister
import Risch.G5.K.Sound
import Risch.G5.K.TaylorPrefix
import Risch.G5.K.TaylorRowSpec
import Risch.G5.K.Unram
import Risch.G5.K.ValPi
import Risch.G5.K.XMults
-- Narrowed (lead, 2026-11-25): every K0-3 module (Risch/G5/K/), not `import Risch`.

/-!
# ADR 0057 amendment D (K0-3): the hidden-map scan, pinned

The extended scan (amendment D v3, review M-1′; sign-off L-1″) in its permanent form (the lead,
2026-11-25, before gating steps 1–4; the scratch form was `Scan7`/`B4Scan7.lean`). A definition in a
`Risch.*` module is **map-hiding** if it is Prop- or Set-valued (or a Prop inductive, read through its
constructors' types) and its body binds, at any depth, a `RingHom`, `RingEquiv`, `AlgHom`,
`AlgEquiv` or `Algebra` instance, or uses a map-hiding definition (to a fixpoint).
- The map-hiding definitions declared in K0-3's modules (`Risch.G5.K.*`, and since the generic move
  `Risch.Algebraic.Generic.G5.K.*`) must be exactly the listed ones.
- Every theorem in one of those modules whose statement uses a map-hiding definition must be listed,
  with exactly those definitions and the D-4 class they put it in. A new row, or a row now using another
  hidden map, is T8: stop for the lead. Auto-generated names are accepted as in
  `Test/Adr57K03Binders.lean`.

Negative controls: `scripts/test_adr57k03_scans.py`.
-/

open Lean Meta Elab Command

namespace Adr57K03HiddenMaps

/-- The controls set this to `true` to scan this file's own declarations as well. -/
def scanThisFile : Bool := false

def autoComp (s : String) : Bool :=
  s.startsWith "_proof_" || s.startsWith "_simp_" || s == "congr_simp" || s == "sizeOf_spec" ||
  s == "inj" || s == "injEq" || (s.startsWith "eq_" && s.length > 3 && (s.drop 3).all Char.isDigit)

def autoRoot (n : Name) : Option Name := Id.run do
  let cs := n.components
  for i in [0:cs.length] do
    let s := cs[i]!.toString
    if autoComp s then
      let j := if (s == "inj" || s == "injEq" || s == "sizeOf_spec") && i > 0 &&
        cs[i-1]!.toString == "mk" then i - 1 else i
      return some (cs.take j |>.foldl (fun acc c => acc ++ c) Name.anonymous)
  return none

def mapHead (t : Expr) : Bool :=
  match t.getAppFn.constName? with
  | some ``RingHom | some ``RingEquiv | some ``AlgHom | some ``AlgEquiv | some ``Algebra => true
  | _ => false

partial def hasMapBinder (e : Expr) : Bool :=
  match e with
  | .forallE _ t b _ | .lam _ t b _ => mapHead t || hasMapBinder t || hasMapBinder b
  | .app f a => hasMapBinder f || hasMapBinder a
  | .mdata _ b => hasMapBinder b
  | .letE _ t v b _ => hasMapBinder t || hasMapBinder v || hasMapBinder b
  | _ => false

/-- The map-hiding definitions declared in K0-3's modules. -/
def expectedDefs : List Name := [`Risch.G5.K.OverPlσ, `Risch.GC.K.DegOnePrime.Realizes,
  -- ADR 0058 part A S2: σ (kind 1) Props (σ₀ an explicit argument; untrusted helpers)
  `Risch.G5.K.QIntσ, `Risch.G5.K.WitnessExtFσ]

/-- The theorems using map-hiding definitions: the definitions used, and the D-4 class (`σ` for
`DegOnePrime.Realizes` and `OverPlσ`, `E` for `IsExpansion` and `PlaceIs`, `O` for
`IsPlaceValuation`, `A` for `G5.RatK` in K0-H16). -/
def expectedRows : List (Name × List Name × String) := [
  -- ADR 0058 part A S2 (σ for `DegOnePrime.Realizes`, `OverPlσ`, `QIntσ`, `WitnessExtFσ`; E for `PlaceIs`)
  (`Risch.G5.K.redDiv_singleσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.specialization_casesσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.exists_mults_of_div_of, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.nontorsion_redσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.exists_placeIs, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.qInt_toPolyσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.exists_placeW_disc_of_ofK, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.G5.K.OverPlσ, `Risch.GC.K.PlaceIs], "E, σ"),
  (`Risch.G5.K.exists_checkK5Rest, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.PlaceIs], "E, σ"),
  (`Risch.G5.K.pos_unique_of, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.overPl_card_ofσ, [`Risch.GC.K.PlaceIs, `Risch.G5.K.OverPlσ], "E, σ"),
  (`Risch.G5.K.exists_checked_of_resMapK, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.polyInt_of_mapσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.ptsRed_applyσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.placeIs_unique, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.redPoly_ne_zero_of_pUnitσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.natDegree_redPoly_geσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.redPoly_addσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.exists_placeW_of_ofK, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.exists_fibreW_of, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.exists_resMap_piK, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.close_of_homK, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPl_rat_eqσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.eq_dA_of_linEqσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.redPoly_mulσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.red_principalσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.qInt_of_mapσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.pUnitK_of_normσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.nrmK_toKK_zLiftσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.ker_red_of_leftInvPσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.ptsRed_onCurveσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.placeIs_of_check, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.degK_ptsK_eq, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.ds1_normsσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.mem_iff_reading_of, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.zLift_psiσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.specialization_nonbranchσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.exists_ratPlaceσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.specialization_infσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.redPt_eq_of_redDiv, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.witnessExt_holds_Fσ, [`Risch.GC.K.PlaceIs, `Risch.GC.K.DegOnePrime.Realizes, `Risch.G5.K.OverPlσ, `Risch.G5.K.WitnessExtFσ], "E, σ"),
  (`Risch.G5.K.redP_nrmKσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.linEqK_redDivσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.qInt_mulσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.toKK_ne_zero_of_pUnitσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.map_zLiftσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.primB_pUnitK, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.intPoly_toKKσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.redPoly_derivativeσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.specialization_branchσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.redPoly_zLiftσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.taylorRow_redσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.ys_ne_nil_of_inDiscσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.exists_simple_root_redσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.pt_root_injective_ofσ, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.pos_unique, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.qInt_of_pIntσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.checkFibre_rep_of, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.polyZero_of_mapσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.placeIs_eq_of_check_of, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.intPoly_nrmKσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.overPl_iff_root_ofσ, [`Risch.GC.K.PlaceIs, `Risch.G5.K.OverPlσ], "E, σ"),
  (`Risch.G5.K.redPt_onCurveσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.coprime_of_redAσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.exists_mults_of_div, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.nrmK_redPoly_zLiftσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.primB_pIntK, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.zLift_uniqueσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.notmem_reading_of, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.natDegree_redPoly_eqσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.qInt_addσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.overPl_of_homK, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.qInt_derivativeσ, [`Risch.G5.K.QIntσ], "σ"),
  (`Risch.G5.K.nilP_of_mapσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  -- step 5 (`exists_mem_LSpaceσ`: G5's `LKq` at `k := σ(K)`, Appendix D-4's instantiation)
  (`Risch.G5.K.norm_rat_lt_one_of_pZeroσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.rank5σ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.lemmaS5_ofσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.sheet0_factor_ofσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.PlaceIs], "E, σ"),
  (`Risch.G5.K.all_at_base_ofσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.exists_mem_LSpaceσ, [`Risch.G5.LKq], "G, σ"),
  (`Risch.G5.K.sheet0_div_ofσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.atPrime_realizesK, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.sheet0_facts_ofσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.PlaceIs], "E, σ"),
  (`Risch.G5.K.rank_of_leftInvPσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.sheet_sub_smallσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.disc_place_base_ofσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.alpha_injOnσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.IsExpansion], "E, σ"),
  (`Risch.G5.K.coords_finalσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.degK_ptsRedσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.degK_redDivσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.disc_place_facts_ofσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.PlaceIs], "E, σ"),
  (`Risch.G5.K.disc_place_unique_ofσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.div_on_sheet0_ofσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.PlaceIs], "E, σ"),
  (`Risch.G5.K.e_eq_oneK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.G5.K.ev_ys_powK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.G5.K.exists_overPlσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.exists_over_of_liftDivσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.exists_place_of_point_ofσ, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.intPS_sheetExpσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.isInt_zero_res_zeroσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.ker_evPtK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.G5.K.le_evIdealσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.liftDiv_applyσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.liftDiv_not_overσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.liftDiv_overσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.liftDiv_ratKK, [`Risch.G5.RatK], "A"),
  (`Risch.G5.K.lift_eq_of_res_eqK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.G5.K.lift_res_eq_evPtK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.G5.K.map_pi_eq_prodσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.IsExpansion], "E, σ"),
  (`Risch.G5.K.mem_pow_iff_specK, [`Risch.GC.K.IsPlaceValuation], "O"),
  (`Risch.G5.K.natDegree_mu_leσ, [`Risch.GC.K.DegOnePrime.Realizes, `Risch.GC.K.IsExpansion], "E, σ"),
  (`Risch.G5.K.norm_coeff_map_leσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_eq_one_of_pUnitσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_eval₂_le_oneσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_eval₂_lt_oneσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_le_one_of_pIntσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_le_one_of_rootσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_lt_one_of_nilPσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_lt_one_of_pZero'σ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_lt_one_of_pZeroσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_rat_le_one_of_pIntσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.norm_xA_le_oneσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.not_overPlσ_off, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.ordK_bridge_finσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.ordK_bridge_finσ_gen, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.ordK_bridgeσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.order_on_branchσ, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.overPl_atMostOneσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPl_conj_iffK, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPl_finiteσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPl_inl_eqσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPl_inl_iffσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPl_of_eqσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPl_onCurveσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPl_uniqueσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.overPlσ_card_inf, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.pInt_of_normσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.pZero_of_normσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.phi_val_le_one_ofK, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.ptsK_apply_finσ, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.ptsKσ_apply, [`Risch.G5.K.OverPlσ], "σ"),
  (`Risch.G5.K.ratPt_eqK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.G5.K.resW_algebraMapK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.G5.K.resW_yOCK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.G5.K.sheet0_vanish_ofσ, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.G5.K.sheet_vanish_ofσ, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.spec_eq_zero_of_not_memK, [`Risch.GC.K.IsPlaceValuation], "O"),
  (`Risch.G5.K.spec_ge_of_memK, [`Risch.GC.K.IsPlaceValuation], "O"),
  (`Risch.G5.K.spec_nonnegK, [`Risch.GC.K.IsPlaceValuation], "O"),
  (`Risch.G5.K.val_base_ofK, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.val_piHatK, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.val_piHat_ofK, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.wdivFun_xMults_ofK, [`Risch.GC.K.PlaceIs], "E"),
  (`Risch.G5.K.ys_pow_liftK, [`Risch.GC.K.IsExpansion], "E"),
  (`Risch.GC.K.DegOnePrime.Realizes.isInt_iff, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.GC.K.DegOnePrime.Realizes.res_eq, [`Risch.GC.K.DegOnePrime.Realizes], "σ"),
  (`Risch.GC.K.DegOnePrimeSystem.realizes, [`Risch.GC.K.DegOnePrime.Realizes], "σ")]

elab "#k03_hidden_map_scan" : command => do
  let env ← getEnv
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let inScope (n : Name) : Bool := match modOf n with
    | some m => (`Risch.G5.K).isPrefixOf m ||
      -- the generic move (lead, 2026-12-24): K0-3's ℚ-free declarations, moved with their names unchanged,
      -- live under `Risch/Algebraic/Generic/G5/K/`; they stay in the scan's scope
      (`Risch.Algebraic.Generic.G5.K).isPrefixOf m
    | none => scanThisFile
  let inRisch (n : Name) : Bool := match modOf n with
    | some m => (`Risch).isPrefixOf m
    | none => scanThisFile
  let mut propDefs : Array (Name × Expr) := #[]
  for (n, ci) in env.constants.toList do
    let .defnInfo d := ci | continue
    if !inRisch n then continue
    let isPS ← liftTermElabM <| forallTelescope d.type fun _ b => do
      let isSet := b.isAppOf ``Set   -- before `whnf`, which unfolds `Set α` to `α → Prop`
      let b ← whnf b
      pure (b.isProp || isSet)
    if isPS then propDefs := propDefs.push (n, d.value)
  for (n, ci) in env.constants.toList do
    let .inductInfo d := ci | continue
    if !inRisch n then continue
    let isProp ← liftTermElabM <| forallTelescope d.type fun _ b => pure b.isProp
    if !isProp then continue
    let body := d.ctors.foldl (fun acc c => match env.find? c with
      | some cc => mkApp2 (mkConst ``And) acc cc.type | none => acc) (mkConst ``True)
    propDefs := propDefs.push (n, body)
  let mut hid : NameSet := {}
  for (n, v) in propDefs do
    if hasMapBinder v then hid := hid.insert n
  let mut changed := true
  while changed do
    changed := false
    for (n, v) in propDefs do
      if hid.contains n then continue
      if v.getUsedConstants.any hid.contains then
        hid := hid.insert n; changed := true
  -- the definitions
  let defsHere := hid.toList.filter inScope
  let newDefs := defsHere.filter (fun n => !expectedDefs.contains n)
  let goneDefs := expectedDefs.filter (fun n => !defsHere.contains n)
  -- the theorems
  let exp : Std.HashMap Name (List Name) :=
    expectedRows.foldl (fun m (n, us, _) => m.insert n us) {}
  let mut found : NameSet := {}
  let mut bad : Array String := #[]
  let mut nrows : Nat := 0
  for (n, ci) in env.constants.toList do
    let .thmInfo _ := ci | continue
    if !inScope n then continue
    let used := (ci.type.getUsedConstants.filter hid.contains).toList
    if used.isEmpty then continue
    nrows := nrows + 1
    match autoRoot n with
    | some r =>
      let ok := match env.find? r with
        | some (.thmInfo _) => exp.contains r
        | some _ => true
        | none => false
      if !ok then bad := bad.push s!"{n} {used}"
    | none =>
      match exp.get? n with
      | some us =>
        found := found.insert n
        let sortN (l : List Name) := (l.map toString).toArray.qsort (· < ·) |>.toList
        if sortN us != sortN used then bad := bad.push s!"{n}: uses {used}, listed {us}"
      | none => bad := bad.push s!"{n} {used}"
  let missing := expectedRows.filter (fun (n, _, _) => !found.contains n) |>.map (·.1)
  unless newDefs.isEmpty && goneDefs.isEmpty && bad.isEmpty && missing.isEmpty do
    throwError "hidden-map scan (T8): new map-hiding definitions {newDefs}, listed but gone {goneDefs}; rows not as listed: {bad.toList}; listed but not found: {missing}"
  logInfo m!"hidden-map scan: {hid.size} map-hiding definitions in Risch ({defsHere.length} in K0-3's modules), {nrows} theorems using them, {expectedRows.length} listed, all classified"

end Adr57K03HiddenMaps

open Adr57K03HiddenMaps in
#k03_hidden_map_scan

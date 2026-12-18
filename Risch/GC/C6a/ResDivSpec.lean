import Risch.GC.C6a.ResDivDefs
import Risch.GC.C6a.BCSigned
import Risch.AlgC.M4.P8.ResDivPKEntry

/-!
# ADR 0065 C6a-4 (c): the signed `resDivCK_spec` (C6a-4-S3, §27.11; draft `a29b966b…`)

`resDivCK` in P8's shape (`resDivPK_spec`, algebraic, D-C6a34-2):
* `bcSupp`'s finite fibres are a map of the (ℚ-fibre, `Kᵢ`-factor) pairs `uC` (P8's `supportPK_fins` over any `s`);
* on C4's hypotheses every reading of `resSuppC` exists (`fin_reading_root`; at infinity from `resInfC = some _`), so
  `resDivCK` returns `some` with the averages of the readings `rdF`, `rdI`;
* `checkMults` and the entry at a listed `bcAt w μₖ` place as P8's `resDivPK_checkMults`, `resDivPK_entry_fin`;
* `SuppFacts` and coverage from C6a-3's `suppFacts_bcSupp` and `listed_bcSupp` on C4's `checkSupp_resSupp` and
  `listed_of_mem`.
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C2 Risch.GC.C4 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent Risch.GCInt

namespace Risch.GC.C6a

local notation "tp" => CPolynomial.toPoly

section Helpers

open Risch.AlgC.M4.P8

/-! ## `bcSupp`'s structure -/

section Gen

variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀]

/-- The (ℚ-fibre, `Kᵢ`-factor) pairs indexing `bcSupp`'s finite fibres. -/
def uC (s : Risch.GC.K.WSuppK ℚ W₀) : List (Risch.GC.K.FibreWK ℚ W₀ × Poly (NF P)) :=
  s.fins.flatMap fun z => (b2_facs (F P) (mapP z.π)).map fun πj => (z, πj)

lemma bcSupp_fins (C : Curve) (mc mci : MaxCert) (s : Risch.GC.K.WSuppK ℚ W₀) :
    (bcSupp F P C mc mci s).fins = (uC F P s).map fun zb =>
      (⟨zb.2, (tPK (F P) zb.1 zb.2).map fun a => PlaceWK.bcAt (F P).toIrrCert a.1 a.2 zb.2,
        sepFK (F P) C.n (MaxCert.bc mc) (zb.1, zb.1.places.map fun _ => (0 : ℤ)) zb.2⟩ :
        Risch.GC.K.FibreWK (NF P) Unit) := by
  unfold bcSupp uC b2_G zeroOnK
  dsimp only
  rw [zip_map_self, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun z _ => ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun πj _ => ?_
  simp only [Function.comp_apply]
  rw [b2_H_tPK]

lemma bcSupp_inf_places (C : Curve) (mc mci : MaxCert) (s : Risch.GC.K.WSuppK ℚ W₀) :
    (bcSupp F P C mc mci s).inf.places =
      (tPK (F P) s.inf (bcSupp F P C mc mci s).inf.π).map
        fun a => PlaceWK.bcAt (F P).toIrrCert a.1 a.2 (bcSupp F P C mc mci s).inf.π := by
  unfold bcSupp zeroOnK
  dsimp only
  rw [b2_H_tPK]

end Gen

/-! ## `resDivCK` evaluated -/

section Run

local notation "WQ" => (IrrCert × Option Risch.NumField.ZCert)

lemma mapM_eq_some_map {α β : Type*} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self, mapM_eq_some_map f g l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-- The finite reading (`0` where it fails; it never does on C4's hypotheses). -/
def rdF (C : Curve) (B : OrderBasis) (R : BElt) (w : Risch.GC.K.PlaceWK ℚ WQ) : PQ :=
  (readFinC C B R (ofK w)).getD 0

/-- The reading at infinity. -/
def rdI (C : Curve) (B : OrderBasis) (R : BElt) (w : Risch.GC.K.PlaceWK ℚ WQ) : PQ :=
  (readInfC C B R (ofK w)).getD 0

variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve) (B : OrderBasis)
  (R : BElt) (s : Risch.GC.K.WSuppK ℚ WQ)

/-- The averaged finite readings, per (ℚ-fibre, `Kᵢ`-factor). -/
def avgC : List (List (NF P)) :=
  s.fins.flatMap fun z => (b2_facs (F P) (mapP z.π)).map fun πj => M3.avgInfK (F P) z (z.places.map (rdF C B R)) πj

/-- The averaged readings at infinity. -/
def avgIC : List (NF P) :=
  M3.avgInfK (F P) s.inf (s.inf.places.map (rdI C B R)) ((b2_facs (F P) (mapP s.inf.π)).headD pXK)

/-- The scale. -/
def mC (dR : ℕ) : ℕ :=
  M1.denLcmL (((avgC P C B R s).flatten ++ avgIC P C B R s).flatMap fun a => (List.range dR).map (crdK P a))

/-- The multiplicities, one per coordinate. -/
def mDsC (dR : ℕ) : List Mults :=
  (List.range dR).map fun k =>
    ⟨(avgC P C B R s).map (·.map fun a => ((mC P C B R s dR : ℚ) * crdK P a k).num),
      (avgIC P C B R s).map fun a => ((mC P C B R s dR : ℚ) * crdK P a k).num⟩

/-- The averaged finite reading at a pair (ℚ-place, `Kᵢ`-factor). -/
def avgV (w : Risch.GC.K.PlaceWK ℚ WQ) (μk : Poly (NF P)) : NF P :=
  trK μk (nred μk (mapP (rdF C B R w))) / (μk.natDegree : NF P)

/-- The averaged reading at infinity at a pair. -/
def avgVI (w : Risch.GC.K.PlaceWK ℚ WQ) (μk : Poly (NF P)) : NF P :=
  trK μk (nred μk (mapP (rdI C B R w))) / (μk.natDegree : NF P)

lemma mDsC_length (dR : ℕ) : (mDsC P C B R s dR).length = dR := by simp [mDsC]

lemma mDsC_fin (dR k : ℕ) (hk : k < dR) :
    ((mDsC P C B R s dR).getD k default).fin = (uC F P s).map fun zb =>
      (tPK (F P) zb.1 zb.2).map fun a => ((mC P C B R s dR : ℚ) * crdK P (avgV P C B R a.1 a.2) k).num := by
  have hl : k < (mDsC P C B R s dR).length := by rw [mDsC_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [mDsC, List.getElem_map, List.getElem_range, avgC, uC, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun z _ => List.map_congr_left fun πj _ => ?_
  simp only [Function.comp_apply]
  rw [avgInfK_tPK (F P) z (rdF C B R) πj, List.map_map]; rfl

lemma mDsC_inf (mc mci : MaxCert) (dR k : ℕ) (hk : k < dR) :
    ((mDsC P C B R s dR).getD k default).inf =
      (tPK (F P) s.inf (bcSupp F P C mc mci s).inf.π).map fun a =>
        ((mC P C B R s dR : ℚ) * crdK P (avgVI P C B R a.1 a.2) k).num := by
  have hl : k < (mDsC P C B R s dR).length := by rw [mDsC_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [mDsC, List.getElem_map, List.getElem_range, avgIC]
  rw [avgInfK_tPK, List.map_map]; rfl

lemma mC_den_fin {zb : Risch.GC.K.FibreWK ℚ WQ × Poly (NF P)} (hzb : zb ∈ uC F P s)
    {a : Risch.GC.K.PlaceWK ℚ WQ × Poly (NF P)} (ha : a ∈ tPK (F P) zb.1 zb.2) {dR k : ℕ} (hk : k < dR) :
    (crdK P (avgV P C B R a.1 a.2) k).den ∣ mC P C B R s dR := by
  obtain ⟨z, hz, hzb⟩ := List.mem_flatMap.1 hzb
  obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hzb
  unfold mC
  apply M1.den_dvd_denLcmL
  refine List.mem_flatMap.2 ⟨avgV P C B R a.1 a.2, List.mem_append_left _ (List.mem_flatten.2
    ⟨_, List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨πj, hπj, rfl⟩⟩, ?_⟩), List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩
  rw [avgInfK_tPK]; exact List.mem_map.2 ⟨a, ha, rfl⟩

lemma checkMults_mDsC (mc mci : MaxCert) (dR k : ℕ) (hk : k < dR) :
    Risch.GC.K.checkMults (bcSupp F P C mc mci s) ((mDsC P C B R s dR).getD k default) = true := by
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  rw [mDsC_fin P C B R s dR k hk, mDsC_inf P C B R s mc mci dR k hk, bcSupp_fins, bcSupp_inf_places,
    M4.P8.zip_map_same]
  refine ⟨⟨by simp, fun fm hfm => ?_⟩, by simp⟩
  obtain ⟨zb, -, rfl⟩ := List.mem_map.1 hfm
  simp

/-- **The entry at a listed `bcAt w μₖ` place** (P8's `resDivPK_entry_fin`, from the pair to its position). -/
lemma wdivFun_mDsC [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (mc mci : MaxCert)
    {B' Bi' : OrderBasis (NF P)} {mc' mci' : MaxCert (NF P)}
    (hs : Risch.GC.K.SuppFacts (F P).toIrrCert (C.baseChange (NF P)) B' mc' Bi' mci' (bcSupp F P C mc mci s))
    (dR k : ℕ) (hk : k < dR) {z : Risch.GC.K.FibreWK ℚ WQ} (hz : z ∈ s.fins) {w : Risch.GC.K.PlaceWK ℚ WQ}
    (hw : w ∈ z.places) {μk : Poly (NF P)} (hμk : μk ∈ b2_facs (F P) (mapP w.μ))
    (hπ : b2_piOf (F P) z.π w.α μk ∈ b2_facs (F P) (mapP z.π))
    (v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF P))))
    (hv : Risch.GC.K.PlaceIs (C.baseChange (NF P))
      (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) z.π w.α μk)) v.asIdeal) :
    ((Risch.GC.K.wdivFun (C.baseChange (NF P)) (bcSupp F P C mc mci s) ((mDsC P C B R s dR).getD k default)
      (.inl v) : ℤ) : ℚ) = (mC P C B R s dR : ℚ) * crdK P (avgV P C B R w μk) k := by
  set πj := b2_piOf (F P) z.π w.α μk with hπj
  have hzb : (z, πj) ∈ uC F P s := List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨πj, hπ, rfl⟩⟩
  have hab : (w, μk) ∈ tPK (F P) z πj := mem_tPK_of hw hμk
  obtain ⟨a, ha, hza⟩ := List.getElem_of_mem hzb
  obtain ⟨b, hb, hwb⟩ := List.getElem_of_mem hab
  have ha' : a < (bcSupp F P C mc mci s).fins.length := by rw [bcSupp_fins, List.length_map]; exact ha
  have hfa : (bcSupp F P C mc mci s).fins[a] =
      (⟨πj, (tPK (F P) z πj).map fun a => PlaceWK.bcAt (F P).toIrrCert a.1 a.2 πj,
        sepFK (F P) C.n (MaxCert.bc mc) (z, z.places.map fun _ => (0 : ℤ)) πj⟩ :
        Risch.GC.K.FibreWK (NF P) Unit) := by
    rw [List.getElem_of_eq (bcSupp_fins F P C mc mci s) ha', List.getElem_map, hza]
  have hb' : b < ((bcSupp F P C mc mci s).fins[a]).places.length := by rw [hfa]; simpa using hb
  have hpl : ((bcSupp F P C mc mci s).fins[a]).places[b] = PlaceWK.bcAt (F P).toIrrCert w μk πj := by
    simp only [List.getElem_of_eq (congrArg Risch.GC.K.FibreWK.places hfa) hb', List.getElem_map, hwb]
  rw [Risch.GC.K.wdivFun_inl_of _ hs (checkMults_mDsC P C B R s mc mci dR k hk) a ha' b hb' v (hpl ▸ hv),
    mDsC_fin P C B R s dR k hk, List.getD_eq_getElem _ _ (n := a) (by rw [List.length_map]; exact ha), List.getElem_map,
    hza]
  rw [List.getD_eq_getElem _ _ (n := b) (by rw [List.length_map]; exact hb), List.getElem_map, hwb]
  rw [mul_comm (mC P C B R s dR : ℚ)]
  exact M4.P7.num_mul_of_den_dvd _ _ (mC_den_fin P C B R s hzb hab hk)

end Run

lemma resDivCK_eq (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) (i : ℕ)
    [Fact (Irreducible (resFieldC C B mc R i).poly)] {Bi : OrderBasis} {mci : MaxCert}
    (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci))
    (hF : ∀ z ∈ (factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1), ∀ w ∈ z.places,
      readFinC C B R (ofK w) = some (rdF C B R w))
    (hI : ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some (rdI C B R w)) :
    resDivCK C B mc R i = some
      (mC (resFieldC C B mc R i) C B R ⟨(factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),
          fibreC2 F S C.atInf Bi mci pX⟩ ((resFactorsC C B mc R).getD i 0).natDegree,
        bcSupp F (resFieldC C B mc R i) C mc mci ⟨(factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),
          fibreC2 F S C.atInf Bi mci pX⟩,
        mDsC (resFieldC C B mc R i) C B R ⟨(factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),
          fibreC2 F S C.atInf Bi mci pX⟩ ((resFactorsC C B mc R).getD i 0).natDegree) := by
  have hsupp : resSuppC C B mc R = some ⟨(factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),
      fibreC2 F S C.atInf Bi mci pX⟩ := by unfold resSuppC; rw [hfin]
  have hmF : ((factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1)).mapM (fun z =>
      (b2_facs (F (resFieldC C B mc R i)) (mapP z.π)).mapM fun πj => avgFinC (F (resFieldC C B mc R i)) C B R z πj) =
      some (((factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1)).map fun z =>
        (b2_facs (F (resFieldC C B mc R i)) (mapP z.π)).map fun πj => M3.avgInfK (F (resFieldC C B mc R i)) z (z.places.map (rdF C B R)) πj) :=
    mapM_eq_some_map _ _ _ fun z hz => mapM_eq_some_map _ _ _ fun πj _ => by
      unfold avgFinC; rw [mapM_eq_some_map _ _ _ (hF z hz)]; rfl
  have hmI : ∀ πI, avgInfC (F (resFieldC C B mc R i)) C B R (fibreC2 F S C.atInf Bi mci pX) πI =
      some (M3.avgInfK (F (resFieldC C B mc R i)) (fibreC2 F S C.atInf Bi mci pX)
        ((fibreC2 F S C.atInf Bi mci pX).places.map (rdI C B R)) πI) := fun πI => by
    unfold avgInfC; rw [mapM_eq_some_map _ _ _ hI]; rfl
  unfold resDivCK
  simp only [hfin, hsupp, hmF, hmI, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp only [mC, mDsC, avgC, avgIC, List.flatMap_def, List.map_map]

end Helpers

/-! ## The specification -/

/-- **C6a-4-S3. `resDivCK_spec`** (P8's `resDivPK_spec`, algebraic, D-C6a34-2): the scale is positive; the support
has `SuppFacts` over `Kᵢ` (with `resSuppC`'s bases at infinity, §27.8); one checked `Mults` per coordinate; at each
listed base-changed place `bcAt w μₖ`, coordinate `k` of the divisor is `m` times coordinate `k` of the averaged
reading `Tr(r_w mod μₖ)/deg μₖ`; every place of `C_K` containing `R.d` is listed. -/
theorem resDivCK_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic) (i : ℕ)
    (hi : i < (resFactorsC C B mc R).length) (h2 : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree)
    [Fact (Irreducible (resFieldC C B mc R i).poly)]
    [Fact (Irreducible (C.baseChange (NF (resFieldC C B mc R i))).toPolyK)] :
    ∃ m s mDs Bi mci, resDivCK C B mc R i = some (m, s, mDs) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      1 ≤ m ∧
      Risch.GC.K.SuppFacts (F (resFieldC C B mc R i)).toIrrCert (C.baseChange (NF (resFieldC C B mc R i)))
        (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) s ∧
      mDs.length = ((resFactorsC C B mc R).getD i 0).natDegree ∧
      (∀ k < mDs.length, Risch.GC.K.checkMults s (mDs.getD k default) = true) ∧
      (∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)),
        π ∈ (factorQ R.d).map (·.1) → w ∈ (fibreC2 F S C B mc π).places →
        ∀ μk ∈ b2_facs (F (resFieldC C B mc R i)) (mapP w.μ),
        ∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),
          Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i)))
            (PlaceWK.bcAt (F (resFieldC C B mc R i)).toIrrCert w μk
              (b2_piOf (F (resFieldC C B mc R i)) π w.α μk)) v.asIdeal →
          ∃ r : PQ, readFinC C B R (ofK w) = some r ∧ ∀ k < mDs.length,
            ((Risch.GC.K.wdivFun (C.baseChange (NF (resFieldC C B mc R i))) s (mDs.getD k default) (.inl v) : ℤ) : ℚ)
              = (m : ℚ) * crdK (resFieldC C B mc R i)
                (trK μk (nred μk (mapP r)) / (μk.natDegree : NF (resFieldC C B mc R i))) k) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),
        algebraMap (Polynomial (NF (resFieldC C B mc R i))) (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i))))
            ((tp R.d).map (algebraMap ℚ (NF (resFieldC C B mc R i)))) ∈ v.asIdeal →
          ∃ fK ∈ s.fins, ∃ wK ∈ fK.places,
            Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i))) wK v.asIdeal) := by
  classical
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  -- the basis at infinity (`resSuppC`'s own, §27.8)
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi, mci, hfin, hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  -- `R_∞` exists (factor `i` exists)
  obtain ⟨pinf, hpinf⟩ : ∃ p, resInfC C B R = some p := by
    unfold resFactorsC at hi
    cases h : resPolyC C B mc R with
    | none => rw [h] at hi; simp at hi
    | some p =>
      unfold resPolyC at h
      obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.1 h
      exact ⟨q, hq⟩
  -- every reading exists
  have hI : ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some (rdI C B R w) := by
    intro w hw
    rw [resInfC_eq B R hfin] at hpinf
    obtain ⟨zs, hzs, -⟩ := Option.map_eq_some_iff.1 hpinf
    obtain ⟨b, -, hb⟩ := (mapM_mem _ _ _ hzs).1 (ofK w) (List.mem_map_of_mem hw)
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hb
    rw [rdI, hv]; rfl
  have hF : ∀ z ∈ (factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1), ∀ w ∈ z.places,
      readFinC C B R (ofK w) = some (rdF C B R w) := by
    intro z hz w hw
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hz
    obtain ⟨v, hv, -⟩ := fin_reading_root hB R hR hVm qe.1 (List.mem_map.2 ⟨qe, hqe, rfl⟩) w hw
    rw [rdF, hv]; rfl
  have hres := resDivCK_eq C B mc R i hfin hF hI
  -- `SuppFacts` over ℚ, then over `Kᵢ`
  have hsQ := Risch.GC.K.checkSupp_facts C (checkSupp_resSupp hB hn hl R hd hfin)
  have hBiA := Risch.GC.K.checkMaxAt_of_checkMax hBi
  have hsK := suppFacts_bcSupp F (resFieldC C B mc R i) S C hn hB hBiA _ hsQ
  refine ⟨_, _, _, Bi, mci, hres, hfin, M1.denLcmL_pos _, hsK, mDsC_length _ _ _ _ _ _,
    fun k hk => checkMults_mDsC _ _ _ _ _ _ _ _ _ (by rwa [mDsC_length] at hk), ?_, ?_⟩
  · intro π w hπ hw μk hμk v hv
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
    have hz : fibreC2 F S C B mc qe.1 ∈ (factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) :=
      List.mem_map.2 ⟨qe, hqe, rfl⟩
    obtain ⟨r, hr, -⟩ := fin_reading_root hB R hR hVm qe.1 hπ w hw
    refine ⟨r, hr, fun k hk => ?_⟩
    have hwc := (Risch.GC.K.checkFibre_spec (hsQ.fibs _ hz)).1 w hw
    have hπ' := (b2_piOf_facts (F (resFieldC C B mc R i)) hwc hμk).1
    have hv' := hv
    rw [← fibreC2_π F S C B mc qe.1] at hv'
    have := wdivFun_mDsC (resFieldC C B mc R i) C B R _ mc mci hsK _ k (by rwa [mDsC_length] at hk) hz hw hμk
      hπ' v hv'
    rw [this, avgV, rdF, hr]
    rfl
  · intro v hv
    refine listed_bcSupp F (resFieldC C B mc R i) S C hn hB hBiA _ hsQ R.d (fun v' hv' => ?_) v hv
    obtain ⟨k, hk, j, hj, hP⟩ := listed_of_mem hB R hd v' hv'
    exact ⟨_, List.getElem_mem hk, _, List.getElem_mem hj, hP⟩

end Risch.GC.C6a

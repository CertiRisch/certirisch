import Risch.GK.C6c5.RBK1Total
import Risch.GK.BC.ResDivStruct

/-!
# ADR 0065 GK group 5 (over a constant field `K`): `resDivCK` evaluated, and its specification

Port of `Risch/GC/C6a/ResDivSpec.lean` §Run and `resDivCK_spec` (C6a-4-S3) over `K`, with decisions (5)–(7) (§28.53):
the residue field `Kᵢ = NF (presField w)` of the factor `Rᵢ`, `ι = presHom`, the support `bcSupp ι` of group 4's
`resSuppK`, and one divisor per coordinate `(k, j)` at index `crdIdx k j = k·d + j` (entry `m·crdKQ(avg) k j`).
Internal, unsigned. The ℚ files are unchanged.

* `rdFK`, `rdIK`, `avgCK`, `avgICK`, `mCK`, `mDsCK`, `avgVK`, `avgVIK`: the run's readings, averages, scale and
  multiplicities, as functions of the support;
* `mDsCK_fin`, `mDsCK_inf`, `checkMults_mDsCK`, `wdivFun_mDsCK`: the entry at a listed `bcAt w μₖ` place;
* `resDivCK_eqK`: on the readings' success, `resDivCK = (mCK, bcSupp, mDsCK)`;
* **`resDivCK_specK`**: on the run's hypotheses, `resDivCK` answers, with `SuppFacts`, checked multiplicities, the
  entry at each listed place, and coverage of the places containing `R.d`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField IsDedekindDomain
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)
open Risch.GK.C4 (Fk Sk FDk)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- The coordinate list's entry at `crdIdx k j`. -/
lemma getD_crdIdx {α : Type*} (f : ℕ → Fin (ClassCBase.d K) → α) (n k : ℕ) (hk : k < n)
    (j : Fin (ClassCBase.d K)) (dflt : α) :
    ((List.range n).flatMap fun k => (List.finRange (ClassCBase.d K)).map (f k)).getD
      (Risch.GK.C6a.crdIdx k j) dflt = f k j := by
  unfold Risch.GK.C6a.crdIdx
  induction n with
  | zero => omega
  | succ n ih =>
    have hlen : ((List.range n).flatMap fun k => (List.finRange (ClassCBase.d K)).map (f k)).length =
        n * ClassCBase.d K := by
      simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const', List.length_range,
        List.sum_replicate, smul_eq_mul]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hkn : k < n
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; have := j.2; nlinarith)]
      exact ih hkn
    · obtain rfl : k = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen,
        show k * ClassCBase.d K + j.val - k * ClassCBase.d K = j.val by omega,
        List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
      rfl

/-! ## The run's data, as functions of the support -/

section Run

/-- The finite reading (`0` where it fails; it never does on C4's hypotheses). -/
def rdFK (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : Risch.GC.K.PlaceWK K Unit) : Poly K :=
  (Risch.GK.C4.readFinC C B R w).getD 0

/-- The reading at infinity. -/
def rdIK (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : Risch.GC.K.PlaceWK K Unit) : Poly K :=
  (Risch.GK.C4.readInfC C B R w).getD 0

variable (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (presField w).poly)]
  (C : Curve K) (B : OrderBasis K) (R : BElt K) (s : Risch.GC.K.WSuppK K Unit)

/-- The averaged finite readings, per (`K`-fibre, `Kᵢ`-factor). -/
def avgCK : List (List (NF (presField w))) :=
  s.fins.flatMap fun z => (Risch.GK.BC.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom π w h) z.π)).map
    fun πj => Risch.GK.M2.avgInfK (Risch.GK.M2.presHom π w h) (FDk (presField w)) z (z.places.map (rdFK C B R)) πj

/-- The averaged readings at infinity. -/
def avgICK : List (NF (presField w)) :=
  Risch.GK.M2.avgInfK (Risch.GK.M2.presHom π w h) (FDk (presField w)) s.inf (s.inf.places.map (rdIK C B R))
    ((Risch.GK.BC.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom π w h) s.inf.π)).headD pXK)

/-- The scale. -/
def mCK (dR : ℕ) : ℕ :=
  Risch.AlgC.M1.denLcmL (((avgCK π w h C B R s).flatten ++ avgICK π w h C B R s).flatMap fun a =>
    Risch.GK.C6a.crdAll (K := K) dR w a)

/-- The multiplicities, one per coordinate `(k, j)`, in index order `crdIdx k j`. -/
def mDsCK (dR : ℕ) : List Mults :=
  (List.range dR).flatMap fun k => (List.finRange (ClassCBase.d K)).map fun j =>
    ⟨(avgCK π w h C B R s).map (·.map fun a => ((mCK π w h C B R s dR : ℚ) *
        Risch.GK.C6a.crdKQ (K := K) dR w a k j).num),
      (avgICK π w h C B R s).map fun a => ((mCK π w h C B R s dR : ℚ) * Risch.GK.C6a.crdKQ (K := K) dR w a k j).num⟩

/-- The averaged finite reading at a pair (`K`-place, `Kᵢ`-factor). -/
def avgVK (w' : Risch.GC.K.PlaceWK K Unit) (μk : Poly (NF (presField w))) : NF (presField w) :=
  Risch.AlgC.M2.trK μk (nred μk (CM.pm (Risch.GK.M2.presHom π w h) (rdFK C B R w'))) / (μk.natDegree : NF (presField w))

/-- The averaged reading at infinity at a pair. -/
def avgVIK (w' : Risch.GC.K.PlaceWK K Unit) (μk : Poly (NF (presField w))) : NF (presField w) :=
  Risch.AlgC.M2.trK μk (nred μk (CM.pm (Risch.GK.M2.presHom π w h) (rdIK C B R w'))) / (μk.natDegree : NF (presField w))

lemma avgInfK_tPKK (z : Risch.GC.K.FibreWK K Unit) (r : Risch.GC.K.PlaceWK K Unit → Poly K)
    (πj : Poly (NF (presField w))) :
    Risch.GK.M2.avgInfK (Risch.GK.M2.presHom π w h) (FDk (presField w)) z (z.places.map r) πj =
      (Risch.GK.BC.tPK (Risch.GK.M2.presHom π w h) (FDk (presField w)) z πj).map fun a =>
        Risch.AlgC.M2.trK a.2 (nred a.2 (CM.pm (Risch.GK.M2.presHom π w h) (r a.1))) /
          (a.2.natDegree : NF (presField w)) := by
  unfold Risch.GK.M2.avgInfK Risch.GK.BC.tPK
  rw [Risch.GK.BC.zip_map_selfK, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun w _ => ?_
  rw [List.map_map]; rfl

lemma mDsCK_length (dR : ℕ) : (mDsCK π w h C B R s dR).length = dR * ClassCBase.d K := by
  simp only [mDsCK, List.length_flatMap, List.length_map, List.length_finRange, List.map_const', List.length_range,
    List.sum_replicate, smul_eq_mul]

lemma mDsCK_getD (dR k : ℕ) (hk : k < dR) (j : Fin (ClassCBase.d K)) :
    (mDsCK π w h C B R s dR).getD (Risch.GK.C6a.crdIdx k j) default =
      ⟨(avgCK π w h C B R s).map (·.map fun a => ((mCK π w h C B R s dR : ℚ) *
          Risch.GK.C6a.crdKQ (K := K) dR w a k j).num),
        (avgICK π w h C B R s).map fun a =>
          ((mCK π w h C B R s dR : ℚ) * Risch.GK.C6a.crdKQ (K := K) dR w a k j).num⟩ :=
  getD_crdIdx _ dR k hk j _

lemma mDsCK_fin (dR k : ℕ) (hk : k < dR) (j : Fin (ClassCBase.d K)) :
    ((mDsCK π w h C B R s dR).getD (Risch.GK.C6a.crdIdx k j) default).fin =
      (Risch.GK.BC.uC (Risch.GK.M2.presHom π w h) (FDk (presField w)) s).map fun zb =>
        (Risch.GK.BC.tPK (Risch.GK.M2.presHom π w h) (FDk (presField w)) zb.1 zb.2).map fun a =>
          ((mCK π w h C B R s dR : ℚ) * Risch.GK.C6a.crdKQ (K := K) dR w (avgVK π w h C B R a.1 a.2) k j).num := by
  rw [mDsCK_getD π w h C B R s dR k hk j]
  simp only [avgCK, Risch.GK.BC.uC, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun z _ => List.map_congr_left fun πj _ => ?_
  simp only [Function.comp_apply]
  rw [avgInfK_tPKK π w h z (rdFK C B R) πj, List.map_map]; rfl

lemma mDsCK_inf (mc mci : MaxCert K) (dR k : ℕ) (hk : k < dR) (j : Fin (ClassCBase.d K)) :
    ((mDsCK π w h C B R s dR).getD (Risch.GK.C6a.crdIdx k j) default).inf =
      (Risch.GK.BC.tPK (Risch.GK.M2.presHom π w h) (FDk (presField w)) s.inf
        (Risch.GK.BC.bcSupp (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci
          s).inf.π).map fun a =>
        ((mCK π w h C B R s dR : ℚ) * Risch.GK.C6a.crdKQ (K := K) dR w (avgVIK π w h C B R a.1 a.2) k j).num := by
  rw [mDsCK_getD π w h C B R s dR k hk j]
  simp only [avgICK]
  rw [avgInfK_tPKK, List.map_map]; rfl

lemma mCK_den_fin {zb : Risch.GC.K.FibreWK K Unit × Poly (NF (presField w))}
    (hzb : zb ∈ Risch.GK.BC.uC (Risch.GK.M2.presHom π w h) (FDk (presField w)) s)
    {a : Risch.GC.K.PlaceWK K Unit × Poly (NF (presField w))}
    (ha : a ∈ Risch.GK.BC.tPK (Risch.GK.M2.presHom π w h) (FDk (presField w)) zb.1 zb.2) {dR k : ℕ} (hk : k < dR)
    (j : Fin (ClassCBase.d K)) :
    (Risch.GK.C6a.crdKQ (K := K) dR w (avgVK π w h C B R a.1 a.2) k j).den ∣ mCK π w h C B R s dR := by
  obtain ⟨z, hz, hzb⟩ := List.mem_flatMap.1 hzb
  obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hzb
  unfold mCK
  apply Risch.AlgC.M1.den_dvd_denLcmL
  refine List.mem_flatMap.2 ⟨avgVK π w h C B R a.1 a.2, List.mem_append_left _ (List.mem_flatten.2
    ⟨_, List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨πj, hπj, rfl⟩⟩, ?_⟩), ?_⟩
  · rw [avgInfK_tPKK]; exact List.mem_map.2 ⟨a, ha, rfl⟩
  · exact List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩

lemma mCK_den_inf {πI : Poly (NF (presField w))} (hπI : πI =
      (Risch.GK.BC.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom π w h) s.inf.π)).headD pXK)
    {a : Risch.GC.K.PlaceWK K Unit × Poly (NF (presField w))}
    (ha : a ∈ Risch.GK.BC.tPK (Risch.GK.M2.presHom π w h) (FDk (presField w)) s.inf πI) {dR k : ℕ} (hk : k < dR)
    (j : Fin (ClassCBase.d K)) :
    (Risch.GK.C6a.crdKQ (K := K) dR w (avgVIK π w h C B R a.1 a.2) k j).den ∣ mCK π w h C B R s dR := by
  unfold mCK
  apply Risch.AlgC.M1.den_dvd_denLcmL
  refine List.mem_flatMap.2 ⟨avgVIK π w h C B R a.1 a.2, List.mem_append_right _ ?_, ?_⟩
  · simp only [avgICK]; rw [avgInfK_tPKK, ← hπI]; exact List.mem_map.2 ⟨a, ha, rfl⟩
  · exact List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩

lemma checkMults_mDsCK (mc mci : MaxCert K) (dR k : ℕ) (hk : k < dR) (j : Fin (ClassCBase.d K)) :
    Risch.GC.K.checkMults (Risch.GK.BC.bcSupp (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert
      (FDk (presField w)) C mc mci s) ((mDsCK π w h C B R s dR).getD (Risch.GK.C6a.crdIdx k j) default) = true := by
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  rw [mDsCK_fin π w h C B R s dR k hk j, mDsCK_inf π w h C B R s mc mci dR k hk j, Risch.GK.BC.bcSupp_fins,
    Risch.GK.BC.bcSupp_inf_places, Risch.AlgC.M4.P8.zip_map_same]
  refine ⟨⟨by simp, fun fm hfm => ?_⟩, by simp⟩
  obtain ⟨zb, -, rfl⟩ := List.mem_map.1 hfm
  simp

/-- **The entry at a listed `bcAt w μₖ` place**, coordinate `(k, j)`. -/
lemma wdivFun_mDsCK [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom π w h) C).toPolyK)] (mc mci : MaxCert K)
    {B' Bi' : OrderBasis (NF (presField w))} {mc' mci' : MaxCert (NF (presField w))}
    (hs : Risch.GC.K.SuppFacts (FDk (presField w)).toIrrCert (CM.mapC (Risch.GK.M2.presHom π w h) C) B' mc' Bi' mci'
      (Risch.GK.BC.bcSupp (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci s))
    (dR k : ℕ) (hk : k < dR) (j : Fin (ClassCBase.d K)) {z : Risch.GC.K.FibreWK K Unit} (hz : z ∈ s.fins)
    {w' : Risch.GC.K.PlaceWK K Unit} (hw : w' ∈ z.places) {μk : Poly (NF (presField w))}
    (hμk : μk ∈ Risch.GK.BC.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom π w h) w'.μ))
    (hπ : Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk ∈
      Risch.GK.BC.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom π w h) z.π))
    (v : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC (Risch.GK.M2.presHom π w h) C)))
    (hv : Risch.GC.K.PlaceIs (CM.mapC (Risch.GK.M2.presHom π w h) C)
      (Risch.GK.BC.PlaceWK.bcAt (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert w' μk
        (Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk)) v.asIdeal) :
    ((Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) C)
      (Risch.GK.BC.bcSupp (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci s)
      ((mDsCK π w h C B R s dR).getD (Risch.GK.C6a.crdIdx k j) default) (.inl v) : ℤ) : ℚ) =
      (mCK π w h C B R s dR : ℚ) * Risch.GK.C6a.crdKQ (K := K) dR w (avgVK π w h C B R w' μk) k j := by
  have hzb : (z, (Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk)) ∈ Risch.GK.BC.uC (Risch.GK.M2.presHom π w h) (FDk (presField w)) s := List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨(Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk), hπ, rfl⟩⟩
  have hab : (w', μk) ∈ Risch.GK.BC.tPK (Risch.GK.M2.presHom π w h) (FDk (presField w)) z (Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk) := Risch.GK.BC.mem_tPK_of hw hμk
  obtain ⟨a, ha, hza⟩ := List.getElem_of_mem hzb
  obtain ⟨b, hb, hwb⟩ := List.getElem_of_mem hab
  have ha' : a < (Risch.GK.BC.bcSupp (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci s).fins.length := by
    rw [Risch.GK.BC.bcSupp_fins, List.length_map]; exact ha
  have hfa : (Risch.GK.BC.bcSupp (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci s).fins[a] =
      (⟨(Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk), (Risch.GK.BC.tPK (Risch.GK.M2.presHom π w h) (FDk (presField w)) z (Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk)).map fun a => Risch.GK.BC.PlaceWK.bcAt (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert a.1 a.2 (Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk),
        Risch.GK.BC.sepFK (Risch.GK.M2.presHom π w h) (FDk (presField w)) C.n (CM.mapMC (Risch.GK.M2.presHom π w h) mc) (z, z.places.map fun _ => (0 : ℤ)) (Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk)⟩ :
        Risch.GC.K.FibreWK (NF (presField w)) Unit) := by
    rw [List.getElem_of_eq (Risch.GK.BC.bcSupp_fins (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci s) ha', List.getElem_map, hza]
  have hb' : b < ((Risch.GK.BC.bcSupp (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci s).fins[a]).places.length := by
    rw [hfa]; simpa using hb
  have hpl : ((Risch.GK.BC.bcSupp (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci s).fins[a]).places[b] =
      Risch.GK.BC.PlaceWK.bcAt (Risch.GK.M2.presHom π w h) (FDk (presField w)).toIrrCert w' μk (Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom π w h) (FDk (presField w)) z.π w'.α μk) := by
    simp only [List.getElem_of_eq (congrArg Risch.GC.K.FibreWK.places hfa) hb', List.getElem_map, hwb]
  rw [Risch.GC.K.wdivFun_inl_of _ hs (checkMults_mDsCK π w h C B R s mc mci dR k hk j) a ha' b hb' v (hpl ▸ hv),
    mDsCK_fin π w h C B R s dR k hk j, List.getD_eq_getElem _ _ (n := a) (by rw [List.length_map]; exact ha),
    List.getElem_map, hza]
  rw [List.getD_eq_getElem _ _ (n := b) (by rw [List.length_map]; exact hb), List.getElem_map, hwb]
  rw [mul_comm (mCK π w h C B R s dR : ℚ)]
  exact Risch.AlgC.M4.P7.num_mul_of_den_dvd _ _ (mCK_den_fin π w h C B R s hzb hab hk j)

end Run

lemma mapM_eq_some_mapK {α β : Type*} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self, mapM_eq_some_mapK f g l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-- **`resDivCK` evaluated** (on the readings' success): `(mCK, bcSupp ι (resSuppK), mDsCK)`. -/
lemma resDivCK_eqK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0) w = true) [Fact (Irreducible (presField w).poly)]
    {Bi : OrderBasis K} {mci : MaxCert K} (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci))
    (hF : ∀ z ∈ (Risch.GK.C4.resSuppK C B mc R Bi mci).fins, ∀ w' ∈ z.places,
      Risch.GK.C4.readFinC C B R w' = some (rdFK C B R w'))
    (hI : ∀ w' ∈ (Risch.GK.C4.resSuppK C B mc R Bi mci).inf.places,
      Risch.GK.C4.readInfC C B R w' = some (rdIK C B R w')) :
    Risch.GK.C6a.resDivCK C B mc R i w h = some
      (mCK _ w h C B R (Risch.GK.C4.resSuppK C B mc R Bi mci) ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0).natDegree,
        Risch.GK.BC.bcSupp (Risch.GK.M2.presHom _ w h) (FDk (presField w)).toIrrCert (FDk (presField w)) C mc mci
          (Risch.GK.C4.resSuppK C B mc R Bi mci),
        mDsCK _ w h C B R (Risch.GK.C4.resSuppK C B mc R Bi mci)
          ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0).natDegree) := by
  have hsupp : Risch.GK.C6a.suppK C B mc R = some (Bi, mci, Risch.GK.C4.resSuppK C B mc R Bi mci) := by
    rw [Risch.GK.C6a.suppK, hfin]; rfl
  have hmF : (Risch.GK.C4.resSuppK C B mc R Bi mci).fins.mapM (fun z =>
      (Risch.AlgC.M2.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom _ w h) z.π)).mapM fun πj =>
        Risch.GK.C6a.avgFinC (Risch.GK.M2.presHom _ w h) (FDk (presField w)) C B R z πj) =
      some ((Risch.GK.C4.resSuppK C B mc R Bi mci).fins.map fun z =>
        (Risch.AlgC.M2.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom _ w h) z.π)).map fun πj =>
          Risch.GK.M2.avgInfK (Risch.GK.M2.presHom _ w h) (FDk (presField w)) z (z.places.map (rdFK C B R)) πj) :=
    mapM_eq_some_mapK _ _ _ fun z hz => mapM_eq_some_mapK _ _ _ fun πj _ => by
      unfold Risch.GK.C6a.avgFinC; rw [mapM_eq_some_mapK _ _ _ (hF z hz)]; rfl
  have hmI : ∀ πI, Risch.GK.C6a.avgInfC (Risch.GK.M2.presHom _ w h) (FDk (presField w)) C B R
      (Risch.GK.C4.resSuppK C B mc R Bi mci).inf πI =
      some (Risch.GK.M2.avgInfK (Risch.GK.M2.presHom _ w h) (FDk (presField w))
        (Risch.GK.C4.resSuppK C B mc R Bi mci).inf
        ((Risch.GK.C4.resSuppK C B mc R Bi mci).inf.places.map (rdIK C B R)) πI) := fun πI => by
    unfold Risch.GK.C6a.avgInfC; rw [mapM_eq_some_mapK _ _ _ hI]; rfl
  unfold Risch.GK.C6a.resDivCK
  simp only [hsupp, hmF, hmI, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp only [mCK, mDsCK, avgCK, avgICK, List.flatMap_def]
  rfl

/-- **C6a-4-S3 over `K` (`resDivCK_specK`).** On the run's hypotheses `resDivCK` answers: the scale is positive; the
support has `SuppFacts` over `Kᵢ`; `deg Rᵢ · d` checked multiplicities; at each listed base-changed place
`bcAt w μₖ`, coordinate `(k, j)` of the divisor is `m` times coordinate `(k, j)` of the averaged reading
`Tr(r_w mod μₖ)/deg μₖ`; every finite place of `C_{Kᵢ}` containing `R.d` is listed. -/
theorem resDivCK_specK [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)] (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true)
    (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt K) (hR : IsCoprime (tp R.d) (derivative (tp R.d)))
    (hVm : (tp R.d).Monic) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0) w = true) [Fact (Irreducible (presField w).poly)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) C).toPolyK)] :
    ∃ m s mDs Bi mci, Risch.GK.C6a.resDivCK C B mc R i w h = some (m, s, mDs) ∧
      Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧ 1 ≤ m ∧
      Risch.GC.K.SuppFacts (FDk (presField w)).toIrrCert (CM.mapC (Risch.GK.M2.presHom _ w h) C)
        (CM.mapB (Risch.GK.M2.presHom _ w h) B) (CM.mapMC (Risch.GK.M2.presHom _ w h) mc)
        (CM.mapB (Risch.GK.M2.presHom _ w h) Bi) (CM.mapMC (Risch.GK.M2.presHom _ w h) mci) s ∧
      mDs.length = ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0).natDegree * ClassCBase.d K ∧
      (∀ k < mDs.length, Risch.GC.K.checkMults s (mDs.getD k default) = true) ∧
      (∀ (π' : Poly K) (w' : Risch.GC.K.PlaceWK K Unit), π' ∈ ((Fk K).factor R.d).map (·.1) →
        w' ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π').places →
        ∀ μk ∈ Risch.GK.BC.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom _ w h) w'.μ),
        ∀ v : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC (Risch.GK.M2.presHom _ w h) C)),
          Risch.GC.K.PlaceIs (CM.mapC (Risch.GK.M2.presHom _ w h) C)
            (Risch.GK.BC.PlaceWK.bcAt (Risch.GK.M2.presHom _ w h) (FDk (presField w)).toIrrCert w' μk
              (Risch.GK.BC.b2_piOf (Risch.GK.M2.presHom _ w h) (FDk (presField w)) π' w'.α μk)) v.asIdeal →
          ∃ r : Poly K, Risch.GK.C4.readFinC C B R w' = some r ∧
            ∀ k < ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0).natDegree, ∀ j : Fin (ClassCBase.d K),
              ((Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom _ w h) C) s
                (mDs.getD (Risch.GK.C6a.crdIdx k j) default) (.inl v) : ℤ) : ℚ) =
                (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0).natDegree w
                  (Risch.AlgC.M2.trK μk (nred μk (CM.pm (Risch.GK.M2.presHom _ w h) r)) /
                    (μk.natDegree : NF (presField w))) k j) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC (Risch.GK.M2.presHom _ w h) C)),
        algebraMap (Polynomial (NF (presField w))) (Risch.GC.K.OC (CM.mapC (Risch.GK.M2.presHom _ w h) C))
            ((tp R.d).map (Risch.GK.M2.presHom _ w h)) ∈ v.asIdeal →
          ∃ fK ∈ s.fins, ∃ wK ∈ fK.places,
            Risch.GC.K.PlaceIs (CM.mapC (Risch.GK.M2.presHom _ w h) C) wK v.asIdeal) := by
  classical
  have hd : R.d ≠ 0 := hVm.ne_zero ∘ fun h => by rw [h, CPolynomial.toPoly_zero]
  obtain ⟨Bi, mci, hfin, -⟩ := Risch.GK.C4.inf_setting (C := C) hn hl
  have hfk := Risch.GK.C4.factorK_eq hd
  have hF : ∀ z ∈ (Risch.GK.C4.resSuppK C B mc R Bi mci).fins, ∀ w' ∈ z.places,
      Risch.GK.C4.readFinC C B R w' = some (rdFK C B R w') := by
    intro z hz w' hw'
    simp only [Risch.GK.C4.resSuppK, hfk, List.mem_map] at hz
    obtain ⟨qe, hqe, rfl⟩ := hz
    obtain ⟨v, hv, -⟩ := Risch.GK.C4.fin_reading_root hB R hR hVm qe.1 (List.mem_map.2 ⟨qe, hqe, rfl⟩) w' hw'
    rw [rdFK, hv]; rfl
  have hI : ∀ w' ∈ (Risch.GK.C4.resSuppK C B mc R Bi mci).inf.places,
      Risch.GK.C4.readInfC C B R w' = some (rdIK C B R w') := by
    intro w' hw'
    obtain ⟨v, hv⟩ := Risch.GK.C4.readInfC_isSome_fibre hn hl hB hd hfin hw'
    rw [rdIK, hv]; rfl
  have hres := resDivCK_eqK C B mc R i w h hfin hF hI
  -- `SuppFacts` over `K`, then over `Kᵢ`
  have hcs := Risch.GK.C4.checkSupp_resSuppK hB hn hl R hd hfin
  have hsK : Risch.GC.K.SuppFacts (Sk K) C B mc Bi mci (Risch.GK.C4.resSuppK C B mc R Bi mci) := by
    unfold Risch.GK.C4.resSuppK
    rw [hfk]
    exact Risch.GC.K.checkSupp_facts C hcs
  have hBs : checkMaxAt C.atInf Bi mci = true := by
    have h' := hcs
    simp only [Risch.GC.K.checkSuppK, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.2
  have hK := isAlgebraic_NF (presField w) (Risch.GK.M2.presHom _ w h)
  have hsF := Risch.GK.BC.suppFacts_bcSupp (Risch.GK.M2.presHom _ w h) (FDk (presField w)) (Sk K) C hn hK hB hBs
    _ hsK
  refine ⟨_, _, _, Bi, mci, hres, hfin, Risch.AlgC.M1.denLcmL_pos _, hsF, mDsCK_length _ _ _ _ _ _ _ _,
    fun k hk => resDivCK_checkMults C B mc R i w h hres _
      (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk), ?_, ?_⟩
  · intro π' w' hπ hw μk hμk v hv
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
    have hz : Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1 ∈ (Risch.GK.C4.resSuppK C B mc R Bi mci).fins := by
      simp only [Risch.GK.C4.resSuppK, hfk]; exact List.mem_map.2 ⟨qe, hqe, rfl⟩
    obtain ⟨r, hr, -⟩ := Risch.GK.C4.fin_reading_root hB R hR hVm qe.1 hπ w' hw
    refine ⟨r, hr, fun k hk j => ?_⟩
    have hwc := (Risch.GC.K.checkFibre_spec (hsK.fibs _ hz)).1 w' hw
    have hπ' := (Risch.GK.BC.b2_piOf_facts (Risch.GK.M2.presHom _ w h) (FDk (presField w)) hwc hμk).1
    have hv' := hv
    rw [← Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) C B mc qe.1] at hv'
    have := wdivFun_mDsCK _ w h C B R _ mc mci hsF _ k hk j hz hw hμk hπ' v hv'
    rw [this, avgVK, rdFK, hr]
    rfl
  · intro v hv
    refine Risch.GK.BC.listed_bcSupp (Risch.GK.M2.presHom _ w h) (FDk (presField w)) (Sk K) C hn hK hB hBs _ hsK
      R.d (fun v' hv' => ?_) v hv
    obtain ⟨k, hk, j, hj, hP⟩ := Risch.GK.C4.listed_of_memK hB R hd v' hv'
    refine ⟨_, ?_, _, List.getElem_mem hj, hP⟩
    have := List.getElem_mem hk
    simp only [Risch.GK.C4.resSuppK, hfk]; exact this

end Risch.GK.C6c

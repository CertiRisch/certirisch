import Risch.AlgC.M2.RB.ResDivKPt
import Risch.AlgC.M2.RB.ResDivKAvg
import Risch.AlgC.M2.RB.ResDivKDeg
import Risch.AlgC.M2.RB.ResDivKSuppOk
import Risch.AlgC.M2.RB.ResListedK
import Risch.AlgC.M2.RB.BoundNF
import Risch.AlgC.M1.ResDivAll
import Risch.K0.DivToK

/-!
# ADR 0058 part B, B3: the residue relation of `resDivNF` (M2-S19K, third part)

At a `DPlace` `p` over a `Kᵢ`-place `Q` via `τ` (index `e`): the place below in `FF C` (`exists_under`)
and `p` over it (`dover_of_DOverK`, `embRK ∘ bcMap = embR`). At infinity and over unlisted places the
residue and the multiplicity are `0`; over a listed ℚ-place `w`, `Q` is the place of one `bcAt w μₖ`
(part A's `b2_local_w`), M1's residue formula holds without rational residues (`res_listed_gen`), its
root `θ` is a root of `τ(μₖ)` (the centres agree: `overPlσ_of_DOverK`, `overPl_iff_root_ofσ'`,
`lb_pt_root_injective`), and `π_ρ(e·r(θ)) = τ(e·Tr(r)/deg μₖ)` (`avgOver_poly_root`, `trK_nred_map`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open IsDedekindDomain

section Down

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible inp.C.toPolyK)]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

lemma embRK_bcMap (R : AlgReal inp Ck L) (τ : K →+* Ck) (z : FF inp.C) :
    embRK K R τ (bcMap K inp.C z) = embR R z := by
  have h : (embRK K R τ).comp (bcMap K inp.C) = embR R := by
    refine ffHom_ext_Q inp.C ((embRK K R τ).comp (bcMap K inp.C)) (embR R) ?_ ?_
    · rw [RingHom.comp_apply, bcMap_x, Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X, embR_x]
    · rw [RingHom.comp_apply, bcMap_y, embRK_y, embR_y]
  exact DFunLike.congr_fun h z

/-- **`p` over a `K`-place lies over the place below**, with the product of the indices. -/
lemma dover_of_DOverK (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    {v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))} {e : ℕ}
    (hD : DOverK K R τ p (.inl v) e) {P : HeightOneSpectrum (OC inp.C)} {e' : ℕ}
    (hlo : LiesOver inp.C K (.inl v) (.inl P) e') : DOver R p (.inl P) (e * e') := by
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hD.1; omega) (by have := hlo.1; omega)),
    fun a j ha hj => ?_⟩
  have hb : bcMap K inp.C a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hv := hlo.2 a
  rw [hj, ← WithZero.exp_nsmul] at hv
  have := hD.2 _ (j * e') hb (by rw [hv]; congr 1; simp; ring)
  rw [embRK_bcMap] at this
  rw [this]; push_cast; ring

/-- At a `DPlace` over an infinite `K`-place, `x` has a pole. -/
lemma neg_order_of_DOverK_inf (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K)) {e : ℕ} (hD : DOverK K R τ p (.inr w) e) :
    ∃ e' : ℤ, 0 < e' ∧ (p.φ R.x).orderTop = ((-e' : ℤ) : WithTop ℤ) := by
  have hX : algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) X ∈ w.1.asIdeal := w.2
  have hlt := (w.1.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange K).atInf) _).2 hX
  have hx0 : xF (inp.C.baseChange K) ≠ 0 := by
    rw [Risch.GC.K.xF_eq_algebraMap]; intro h0
    exact X_ne_zero (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
  have hxval : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K)) =
      (w.1.valuation (FF (inp.C.baseChange K).atInf)
        (algebraMap K[X] (FF (inp.C.baseChange K).atInf) X))⁻¹ := by
    simp only [Risch.GC.K.Place.val]
    rw [Risch.GC.K.phiInf_xF, map_inv₀, Risch.GC.K.xF_eq_algebraMap (C := (inp.C.baseChange K).atInf)]
  have hne : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K)) ≠ 0 := by
    simp only [Risch.GC.K.Place.val]
    exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx0)
  have hX0 : w.1.valuation (FF (inp.C.baseChange K).atInf)
      (algebraMap K[X] (FF (inp.C.baseChange K).atInf) X) ≠ 0 := by
    rw [hxval] at hne; exact fun h0 => hne (by rw [h0, inv_zero])
  have hgt : 1 < Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K)) := by
    rw [hxval]; exact (one_lt_inv₀ (zero_lt_iff.2 hX0)).2 hlt
  have hxord := hD.2 (xF (inp.C.baseChange K))
    (-WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K)))) hx0
    (by rw [neg_neg, WithZero.exp_log hne])
  have hxR : embRK K R τ (xF (inp.C.baseChange K)) = R.x := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]
  rw [hxR] at hxord
  have hlog : 0 < WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K))) := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hgt
  have hφx0 : p.φ R.x ≠ 0 := by
    have := (_root_.map_ne_zero (embRK K R τ)).2 hx0
    rw [hxR] at this
    exact (_root_.map_ne_zero _).2 this
  have he := hD.1
  have hneg : (p.φ R.x).order < 0 := by
    rw [hxord]; have : (1 : ℤ) ≤ e := by exact_mod_cast he
    nlinarith
  rcases DPlace.cases R p with ⟨hx, -⟩ | ⟨e', he', hxe⟩
  · exfalso
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφx0] at hx
    have : (0 : ℤ) ≤ (p.φ R.x).order := by exact_mod_cast hx
    omega
  · exact ⟨e', he', hxe⟩

end Down

section Unlisted

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

local notation "tp" => CPolynomial.toPoly

/-- `res_zero_unlisted` from its inputs (generalized in place, ADR 0060 S3). -/
lemma res_zero_unlisted_of (F : FactorDeliverable) {inp : AlgInput} {T s t : PQ} (hT : superF inp.C = some T) (hsq : Squarefree (tp T))
    (hd1 : 1 ≤ T.natDegree) (hbT : s * T + t * CPolynomial.derivative T = 1)
    (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)]
    (R : AlgReal inp Ck L) (hirr : Irreducible R.fK) (p : DPlace Ck L) (P : HeightOneSpectrum (OC inp.C)) (k : ℕ)
    (hP : DOver R p (.inl P) k)
    (hun : ∀ fw ∈ (resDivOf F inp).2.1.fins, ∀ w ∈ fw.places, ¬ PlaceIs inp.C w P.asIdeal) :
    p.res (R.gVal - g0Val R) = 0 := by
  classical
  obtain ⟨hk, hD⟩ := hP
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf inp) hd
  obtain ⟨hR0, -⟩ := herm_facts hh
  obtain ⟨-, hcop⟩ := herm_sound hh
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  have hx := order_x_nonneg R p P k hD
  rcases DPlace.cases R p with ⟨-, e, he, hse⟩ | ⟨e, he, hxe⟩
  swap
  · exfalso; rw [hxe] at hx; exact absurd hx (by norm_cast; omega)
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  have hdeg := R.deg_of hirr
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hDsep : ((tp HW.r.d).map (algebraMap ℚ Ck)).Separable :=
    Polynomial.Separable.map (show (tp HW.r.d).Separable from hcop)
  obtain ⟨hup, -⟩ := up_decomp_of hT hsq hd1 hd hlen R hdeg
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add,
    DPlace.res_fin_of R hdeg p hT hx he hse inp.C.n (fun k => (tp (lget HW.r.c k)).map (algebraMap ℚ Ck)) hDsep]
  split_ifs with hDα
  · exfalso
    obtain ⟨pe, hpe, hπα⟩ := factor_root hR0 hDα
    obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
    -- `π(x)` has positive order at `p`, so `π ∈ v`
    have hπ0 : algebraMap ℚ[X] (FF inp.C) (tp pe.1) ≠ 0 := by
      intro h0; exact hπirr.ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
    have hvne : Place.val inp.C (.inl P) (algebraMap ℚ[X] (FF inp.C) (tp pe.1)) ≠ 0 := by
      simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 hπ0
    have hord := hD _ (-WithZero.log (Place.val inp.C (.inl P) (algebraMap ℚ[X] (FF inp.C) (tp pe.1))))
      hπ0 (by rw [neg_neg, WithZero.exp_log hvne])
    rw [phi_embR_ιA, ← eval₂_map] at hord
    have hφ0 : ((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x) ≠ 0 := by
      rw [eval₂_map, ← phi_embR_ιA]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hπ0)
    obtain ⟨h0, hc⟩ := coeff_zero_eval₂ (RingHom.id Ck) (p.φ R.x) hx ((tp pe.1).map (algebraMap ℚ Ck))
    rw [RingHom.comp_id] at h0 hc
    rw [eval₂_id, hπα] at hc
    have hpos : 1 ≤ (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order := by
      have h00 : 0 ≤ (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0] at h0; exact_mod_cast h0
      by_contra hlt
      have : (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order = 0 := by
        omega
      exact HahnSeries.coeff_orderTop_ne (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0, this]) hc
    rw [hord] at hpos
    have hj : 0 < -WithZero.log (Place.val inp.C (.inl P) (algebraMap ℚ[X] (FF inp.C) (tp pe.1))) := by
      by_contra hle; push Not at hle; nlinarith
    have hlt : Place.val inp.C (.inl P) (algebraMap ℚ[X] (FF inp.C) (tp pe.1)) < 1 := by
      rw [← WithZero.exp_log hvne, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hmem : algebraMap ℚ[X] (OC inp.C) (tp pe.1) ∈ P.asIdeal :=
      (P.valuation_lt_one_iff_mem (K := FF inp.C) _).1 hlt
    obtain ⟨i, hi⟩ := listed_of_pi_mem_of F hT hbT pe.1 hπm hπirr P hmem
    exact hun _ (by rw [resDivOf_s]; exact List.mem_map.2 ⟨pe, hpe, rfl⟩) _ (List.get_mem _ _) hi
  · simp

/-- **Over an unlisted ℚ-place the residue is `0`** (M1's `resDiv_forall`, its unlisted branch, which
does not read `hres`; copied). -/
lemma res_zero_unlisted (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)]
    (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : HeightOneSpectrum (OC inp.C)) (k : ℕ)
    (hP : DOver R p (.inl P) k)
    (hun : ∀ fw ∈ (resDivOf F inp).2.1.fins, ∀ w ∈ fw.places, ¬ PlaceIs inp.C w P.asIdeal) :
    p.res (R.gVal - g0Val R) = 0 := by
  obtain ⟨T, s, t, hT, hsq, hd1, hbez⟩ := superM1_in hS
  exact res_zero_unlisted_of F hT hsq hd1 hbez hd hlen R (R.fK_irreducible hS) p P k hP hun

end Unlisted

section Struct

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {W₀ : Type} [Inhabited W₀]

lemma plK_avg (Fs : FactorSystem K) (n : ℕ) (hw : HermW) (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ)
    (πj : Poly K) :
    avgK Fs n hw z πj = (plK Fs z πj).map fun a => avgResK n hw (z.1.places.getD a.1 default) a.2 := by
  unfold avgK plK
  rw [List.map_flatMap]
  conv_lhs => rw [← List.zipIdx_map_fst 0 (z.1.places.zip z.2), List.flatMap_map]
  refine List.flatMap_congr fun pr hpr => ?_
  rw [List.map_map]
  obtain ⟨-, hi, hx⟩ := List.mem_zipIdx hpr
  have hp : z.1.places.getD pr.2 default = pr.1.1 := by
    rw [hx]; simp only [Nat.sub_zero]
    rw [List.getElem_zip, List.getD_eq_getElem]
  refine List.map_congr_left fun μk _ => ?_
  show avgResK n hw pr.1.1 μk = avgResK n hw (z.1.places.getD pr.2 default) μk
  rw [hp]

lemma mem_plK_of (Fs : FactorSystem K) {z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ} {i : ℕ}
    (hi : i < z.1.places.length) (hlen : z.2.length = z.1.places.length) {μk πj : Poly K}
    (hμk : μk ∈ b2_facs Fs (mapP (z.1.places.getD i default).μ))
    (hpi : b2_piOf Fs z.1.π (z.1.places.getD i default).α μk = πj) : (i, μk) ∈ plK Fs z πj := by
  unfold plK
  have hiz : i < (z.1.places.zip z.2).length := by rw [List.length_zip]; omega
  refine List.mem_flatMap.2 ⟨((z.1.places.zip z.2)[i], i), ?_, ?_⟩
  · rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hiz]
  · refine List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
    · rw [List.getElem_zip]; rw [List.getD_eq_getElem _ _ hi] at hμk; exact hμk
    · rw [decide_eq_true_eq, List.getElem_zip]; rw [List.getD_eq_getElem _ _ hi] at hpi; exact hpi

end Struct

section RunStruct

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]

/-- The pairs (ℚ-fibre, `Kᵢ`-factor) indexing `resDivNFU`'s fibres. -/
def zbOf : List (Risch.GC.K.FibreWK ℚ (GC.IrrCert × Option NumField.ZCert) × List ℤ × Poly (NF (resField inp i))) :=
  (((Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin).flatMap fun z =>
    (b2_facs (F (resField inp i)) (mapP z.1.π)).map fun b => (z.1, z.2, b))

lemma resDivNFU_fins : (resDivNFU F inp i).2.1.fins = (zbOf F inp i).map fun zb =>
    (⟨zb.2.2, (b2_H (F (resField inp i)).toIrrCert (F (resField inp i)) (zb.1, zb.2.1) zb.2.2).map Prod.fst,
      sepFK (F (resField inp i)) inp.C.n (MaxCert.bc (mcPow inp.C)) (zb.1, zb.2.1) zb.2.2⟩ :
      Risch.GC.K.FibreWK (NF (resField inp i)) Unit) := by
  simp only [resDivNFU, b2_sK, b2_G, zbOf, List.map_flatMap, List.map_map]
  rfl

lemma resDivNFU_mults (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree) :
    ((resDivNFU F inp i).2.2.getD k default).fin = (zbOf F inp i).map fun zb =>
      (avgK (F (resField inp i)) inp.C.n (hermOf inp.C (gOf inp)) (zb.1, zb.2.1) zb.2.2).map fun a =>
        (((resDivNFU F inp i).1 : ℚ) * crdK (resField inp i) a k).num := by
  have hl : k < (resDivNFU F inp i).2.2.length := by rw [resDivNFU_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [resDivNFU, List.getElem_map, List.getElem_range, zbOf, List.map_flatMap, List.map_map]
  rfl

lemma resDivNFU_inf_mults (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree) :
    ((resDivNFU F inp i).2.2.getD k default).inf = (resDivNFU F inp i).2.1.inf.places.map fun _ => (0 : ℤ) := by
  have hl : k < (resDivNFU F inp i).2.2.length := by rw [resDivNFU_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]; simp only [resDivNFU, List.getElem_map]

end RunStruct

section Main

lemma isIntegral_aeval_rat {Ck : Type} [Field Ck] [CharZero Ck] {θ : Ck} (hθ : IsIntegral ℚ θ) (r : ℚ[X]) :
    IsIntegral ℚ (aeval θ r) := by
  induction r using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact isIntegral_algebraMap.mul (hθ.pow _)

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]

lemma avgOver_zero' {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ : Ck) : avgOver ρ 0 = 0 := by
  have := avgOver_rat ρ 0
  simpa using this

/-- **M2-S19K, the residue relation.** -/
theorem res_resDivNFU (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resField inp i) →+* Ck)
    (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField inp i)))) (e : ℕ)
    (hpQ : DOverK (NF (resField inp i)) R τ p Q e) :
    ∃ a : NF (resField inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
      ((resDivNFU F inp i).1 : ℚ) *
          (if hk : k < (resField inp i).d then a.coord ⟨k, hk⟩ else 0) =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i)))
          (resDivNFU F inp i).2.1 ((resDivNFU F inp i).2.2.getD k default) Q : ℚ) := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  have hzero : ((resDivNFU F inp i).1 : ℚ) *
      (if hk : k < (resField inp i).d then (0 : NF (resField inp i)).coord ⟨k, hk⟩ else 0) = 0 := by
    rw [show (if hk : k < (resField inp i).d then (0 : NF (resField inp i)).coord ⟨k, hk⟩ else 0) =
      crdK (resField inp i) 0 k from rfl, crdK_zero, mul_zero]
  cases Q with
  | inr w =>
    refine ⟨0, ?_, ?_⟩
    · obtain ⟨e', he', hxe⟩ := neg_order_of_DOverK_inf _ R τ p w hpQ
      rw [res_upper_inf hS.1 hS.2 hlen R p he' hxe, map_zero, avgOver_zero']
    · rw [hzero]
      have hw0 : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNFU F inp i).2.1
          ((resDivNFU F inp i).2.2.getD k default) (.inr w) = 0 := by
        simp only [Risch.GC.K.wdivFun]
        rw [resDivNFU_inf_mults F inp i k hk]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨wk, hwk, hx⟩ := List.mem_map.1 hx
        obtain ⟨w', -, hw'⟩ := List.mem_map.1 (List.of_mem_zip hwk).2
        rw [← hx, ← hw']; simp
      rw [hw0]; simp
  | inl v =>
    obtain ⟨Pq, e', he', -, hval⟩ := exists_under (NF.isAlgebraic) inp.C
      (inp.C.baseChange (NF (resField inp i))) (bcMap (NF (resField inp i)) inp.C)
      (bcMap_algebraMap (NF (resField inp i)) inp.C) v
    have hlo : LiesOver inp.C (NF (resField inp i)) (.inl v) (.inl Pq) e' := ⟨he', hval⟩
    have hDO := dover_of_DOverK _ R τ p hpQ hlo
    have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP_facts (checkSuppP_resDivOf F hS.1 hS.2))
    -- the ℚ-place of a listed witness, and its base changes
    have hQplace : ∀ z ∈ (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins, ∀ w' ∈ z.places,
        ∃ P' : HeightOneSpectrum (OC inp.C), Risch.GC.K.PlaceIs inp.C w' P'.asIdeal ∧
          Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ inp.C (powB inp.C.n) z.π w' = true := by
      intro z hz w' hw'
      have hfz := hs.fibs z hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw'
      obtain ⟨v0, -, -, -, hu0, -⟩ := Risch.GC.K.val_bridge_of inp.C (powB inp.C.n) (mcPow inp.C) hs.fin z hfz ⟨j, hj⟩
      exact ⟨v0, (hu0 v0).2 rfl, (Risch.GC.K.checkFibre_spec hfz).1 _ (List.getElem_mem hj)⟩
    rcases listed_or (resDivOf F inp).2.1 Pq with ⟨kf, hkf, ii, hii, hv⟩ | hun
    · -- the ℚ-witness `w` of `Pq`
      have hkf' : kf < (factorQ (hermOf inp.C (gOf inp)).r.d).length := by
        have := hkf; rw [resDivOf_s] at this; simpa using this
      have hpe : (factorQ (hermOf inp.C (gOf inp)).r.d)[kf] ∈ factorQ (hermOf inp.C (gOf inp)).r.d :=
        List.getElem_mem hkf'
      have hfk : (resDivOf F inp).2.1.fins[kf] =
          fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1 := by
        simp only [resDivOf_s, List.getElem_map]
      have hii' : ii < (fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.length := by
        rw [← hfk]; exact hii
      have hv' : PlaceIs inp.C ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get
          ⟨ii, hii'⟩) Pq.asIdeal := by
        have := hv; simp only [hfk] at this; exact this
      -- the same witness in the `K`-form support
      have hmQ : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1) (resDivOf F inp).2.2 = true :=
        by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf F inp
      have hmQ' := hmQ
      simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmQ'
      have hkfZ : kf < ((Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin).length := by
        rw [List.length_zip, hmQ'.1.1]; simpa [Risch.GC.K.WSupp.toK] using hkf
      set z := ((Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin)[kf] with hzdef
      have hz : z ∈ (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin :=
        List.getElem_mem hkfZ
      have hz1 : z.1 = Risch.GC.K.FibreW.toK (fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1) := by
        rw [hzdef, List.getElem_zip]
        simp only [Risch.GC.K.WSupp.toK, List.getElem_map, hfk]
      have hlenz : z.2.length = z.1.places.length := hmQ'.1.2 z hz
      have hiiz : ii < z.1.places.length := by
        rw [hz1]; simpa [Risch.GC.K.FibreW.toK] using hii'
      have hwz : z.1.places.getD ii default = Risch.GC.K.PlaceW.toK
          ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩) := by
        rw [List.getD_eq_getElem _ _ hiiz]
        simp only [hz1, Risch.GC.K.FibreW.toK, List.getElem_map, List.get_eq_getElem]
      have hwK : Risch.GC.K.PlaceIs inp.C (z.1.places.getD ii default) Pq.asIdeal := by
        rw [hwz]; exact (Risch.K0.Wrap.placeIs_iff inp.C _ _).2 hv'
      have hwc : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ inp.C (powB inp.C.n) z.1.π
          (z.1.places.getD ii default) = true :=
        (Risch.GC.K.checkFibre_spec (hs.fibs _ (List.of_mem_zip hz).1)).1 _
          (by rw [List.getD_eq_getElem _ _ hiiz]; exact List.getElem_mem hiiz)
      obtain ⟨h1, h2, -⟩ := b2_local_w NF.isAlgebraic Risch.GC.K.irrQZ (F (resField inp i)).toIrrCert
        (F (resField inp i)) inp.C hS.1 z.1.π _ hwc Pq hwK
      obtain ⟨μk, hμk, hvμ⟩ := h2 v e' hlo
      obtain ⟨Qh, hloQ, hQ⟩ := h1 μk hμk
      have hvQ : v = Qh := HeightOneSpectrum.ext ((hQ _).1 hvμ)
      subst hvQ
      have he1 : e' = 1 := (liesOver_unique hlo hloQ).2
      have hD1 : DOver R p (.inl Pq) e := by have := hDO; rwa [he1, mul_one] at this
      obtain ⟨θ, hθdef, hθμ, hθα, hθβ, hres⟩ :=
        res_listed_gen F hS.1 hS.2 hlen R p _ hpe ⟨ii, hii'⟩ Pq hv' e hD1.1 hD1.2
      -- `θ` is a root of `τ(μₖ)`: `μₖ(z_rg)` lies in `v`
      obtain ⟨f0, hf0, -⟩ := M1.squarefree_of_superM1 hS.1
      have hBK := cb_basisFacts_powB (NF (resField inp i)) inp.C hS.1
      have pcQ := Risch.GC.K.placeCheck_of hwc
      have hne := b2_mapP_ne_zero (K := NF (resField inp i)) pcQ.μlc
      have hpiF := b2_piOf_facts (F (resField inp i)) hwc hμk
      have hneπ := b2_mapP_ne_zero (K := NF (resField inp i))
        (b2_fibre_pi (hs.fibs _ (List.of_mem_zip hz).1) (by have := two_le_n_of_superF hf0; omega)).1
      have hxc := checkPlaceK_bcAt Risch.GC.K.irrQZ (F (resField inp i)).toIrrCert inp.C (powB inp.C.n) z.1.π
        _ hwc μk _ (b2_facs_lc _ hne hμk) (b2_facs_irr _ hne hμk) (b2_facs_dvd _ hne hμk)
        (b2_facs_lc _ hneπ hpiF.1) (b2_facs_irr _ hneπ hpiF.1) hpiF.2
      have hmemμ := (polyAt_mem_iff hBK hxc hvμ μk).2 AdjoinRoot.mk_self
      have hlt := (v.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange (NF (resField inp i)))) _).2 hmemμ
      have h0 := coeff_zero_of_DOverK _ R τ p v hpQ _ hlt
      set zrg := Risch.GC.K.zOC hBK ((z.1.places.getD ii default).resgen.map mapP) with hzrg
      have hev : (((Risch.GC.K.zOC hBK (polyAtCoords (inp.C.baseChange (NF (resField inp i))).n
          (MaxCert.bc (mcPow inp.C)) μk ((z.1.places.getD ii default).resgen.map mapP)) :
            Risch.GC.K.OC (inp.C.baseChange (NF (resField inp i))))) : FF (inp.C.baseChange (NF (resField inp i)))) =
          (CPolynomial.toPoly μk).eval₂ (algebraMap (NF (resField inp i)) (FF (inp.C.baseChange (NF (resField inp i)))))
            (zrg : FF (inp.C.baseChange (NF (resField inp i)))) := by
        rw [zOC_polyAtCoords hBK]
        change (Risch.GC.K.OC _).val.toRingHom _ = _
        rw [Polynomial.hom_eval₂]
        rfl
      change (p.φ (embRK _ R τ (((Risch.GC.K.zOC hBK (polyAtCoords _ _ μk
        ((z.1.places.getD ii default).resgen.map mapP)) : Risch.GC.K.OC _)) : FF _))).coeff 0 = 0 at h0
      rw [hev, Polynomial.hom_eval₂, Polynomial.hom_eval₂] at h0
      have hτc : ((p.φ.comp (embRK (NF (resField inp i)) R τ)).comp
          (algebraMap (NF (resField inp i)) (FF (inp.C.baseChange (NF (resField inp i)))))) =
          (HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ := by
        refine RingHom.ext fun c => ?_
        simp only [RingHom.comp_apply]
        rw [show algebraMap (NF (resField inp i)) (FF (inp.C.baseChange (NF (resField inp i)))) c =
          algebraMap (NF (resField inp i))[X] (FF _) (Polynomial.C c) from
          (IsScalarTower.algebraMap_apply _ (NF (resField inp i))[X] _ c), embRK_poly, eval₂_C,
          RingHom.comp_apply, p.φ_C]
      rw [show (p.φ).comp ((embRK (NF (resField inp i)) R τ).comp (algebraMap (NF (resField inp i))
          (FF (inp.C.baseChange (NF (resField inp i)))))) = (HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ from hτc] at h0
      have hzrg0 : (0 : WithTop ℤ) ≤ (p.φ (embRK _ R τ (zrg : FF _))).orderTop := by
        exact orderTop_nonneg_of_DOverK _ R τ p v hpQ _
          (HeightOneSpectrum.valuation_le_one (K := FF (inp.C.baseChange (NF (resField inp i)))) v zrg)
      obtain ⟨-, hc0⟩ := coeff_zero_eval₂ τ _ hzrg0 (CPolynomial.toPoly μk)
      rw [hc0] at h0
      -- the value of `z_rg` at `p` is `θ`
      have e1 : (zrg : FF (inp.C.baseChange (NF (resField inp i)))) =
          bcMap (NF (resField inp i)) inp.C (vecL (powB inp.C.n) inp.C
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩).resgen) := by
        rw [bcMap_vecL, hzrg, hwz]
        rfl
      have hzθ : (p.φ (embRK _ R τ (zrg : FF _))).coeff 0 = θ := by
        rw [e1, embRK_bcMap, hθdef]
        rfl
      have hθτ : ((CPolynomial.toPoly μk).map τ).eval θ = 0 := by
        rw [eval_map, ← hzθ]; exact h0
      -- the embedding is `τ_ρ`
      have hρ : aeval (τ NF.gen) (resField inp i).poly = 0 := by
        have h := congrArg τ (aeval_gen_poly (resField inp i))
        rw [map_zero, aeval_def, Polynomial.hom_eval₂,
          RingHom.ext_rat (τ.comp (algebraMap ℚ (NF (resField inp i)))) (algebraMap ℚ Ck)] at h
        rwa [aeval_def]
      have hτ := eq_embAt (resField inp i) τ hρ
      have hcast : τ.comp (Rat.castHom (NF (resField inp i))) = algebraMap ℚ Ck := RingHom.ext_rat _ _
      have hlcμ := b2_facs_lc _ hne hμk
      have hirrμ := b2_facs_irr _ hne hμk
      have hdeg0 : (μk.natDegree : NF (resField inp i)) ≠ 0 := by
        rw [Nat.cast_ne_zero, CPolynomial.natDegree_toPoly]
        exact (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirrμ)).ne'
      have hr : resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default) =
          Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩) := by
        rw [hwz]; rfl
      refine ⟨((e : ℚ) : NF (resField inp i)) *
        avgResK inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default) μk, ?_, ?_⟩
      · -- `τ(a) = π_ρ(res)`
        have hμeq : (z.1.places.getD ii default).μ =
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩).μ := by
          rw [hwz]; rfl
        have hθint : IsIntegral ℚ θ := ⟨_, hμeq ▸ Risch.GC.K.monic_of_lc pcQ.μlc, hθμ⟩
        have hvalg : IsAlgebraic ℚ (evθ θ (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩))) :=
          (isIntegral_aeval_rat hθint _).isAlgebraic
        have hρalg : IsAlgebraic ℚ (τ NF.gen) :=
          ⟨(resField inp i).poly, (Fact.out : Irreducible (resField inp i).poly).ne_zero, hρ⟩
        rw [hres, show ((e : ℕ) : Ck) = ((e : ℚ) : Ck) by push_cast; rfl,
          avgOver_smul _ _ _ hρalg hvalg]
        have hβ : ((CPolynomial.toPoly μk).map (embAt (resField inp i) (τ NF.gen) hρ)).eval θ = 0 := by
          rw [← hτ]; exact hθτ
        rw [show evθ θ (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩)) =
          aeval θ (CPolynomial.toPoly (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩))) from
          (aeval_def _ _).symm,
          avgOver_poly_root (resField inp i) (τ NF.gen) hρ μk hlcμ hirrμ θ hβ, ← hτ]
        have hfun : (fun y => ((CPolynomial.toPoly (mapP (K := NF (resField inp i))
            (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default)))).map τ).eval y) =
            fun y => aeval y (CPolynomial.toPoly
              (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default))) := by
          funext y
          rw [ebc_toPoly_mapP, Polynomial.map_map, hcast, eval_map, aeval_def]
        rw [map_mul, map_ratCast, avgResK, map_div₀, map_natCast, trK_nred_map τ hlcμ hirrμ, hfun, hr]
      · -- `m·coord_k(a) = e·Δ(Q)`
        have hsK := suppFacts_resDivNFU F inp i hS (F (resField inp i)).toIrrCert
        have hmK := resDivNFU_checkMults F inp i k hk
        have hzb : (z.1, z.2, b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk) ∈
            zbOf F inp i := List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, hpiF.1, rfl⟩⟩
        obtain ⟨kf', hkf'', hzbk⟩ := List.getElem_of_mem hzb
        have hpl : (ii, μk) ∈ plK (F (resField inp i)) z
            (b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk) :=
          mem_plK_of _ hiiz hlenz hμk rfl
        obtain ⟨i', hi', hpli⟩ := List.getElem_of_mem hpl
        have hfl : kf' < (resDivNFU F inp i).2.1.fins.length := by
          rw [resDivNFU_fins, List.length_map]; exact hkf''
        have hfk' : (resDivNFU F inp i).2.1.fins[kf'] =
            ⟨b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk,
              (b2_H (F (resField inp i)).toIrrCert (F (resField inp i)) z
                (b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk)).map Prod.fst,
              sepFK (F (resField inp i)) inp.C.n (MaxCert.bc (mcPow inp.C)) z
                (b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk)⟩ := by
          simp only [resDivNFU_fins, List.getElem_map, hzbk]
        have hws := plK_ws (F (resField inp i)).toIrrCert (F (resField inp i)) z
          (b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk)
        have hil : i' < ((resDivNFU F inp i).2.1.fins[kf']).places.length := by
          rw [hfk']; show i' < ((b2_H _ _ _ _).map Prod.fst).length
          rw [hws, List.length_map]; exact hi'
        have hxe : ((resDivNFU F inp i).2.1.fins[kf']).places[i'] =
            PlaceWK.bcAt (F (resField inp i)).toIrrCert (z.1.places.getD ii default) μk
              (b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk) := by
          simp only [hfk', hws, List.getElem_map, hpli]
        rw [Risch.GC.K.wdivFun_inl_of _ hsK hmK kf' hfl i' hil v (by rw [hxe]; exact hvμ)]
        have hav := plK_avg (F (resField inp i)) inp.C.n (hermOf inp.C (gOf inp)) z
          (b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk)
        have hmult : (((resDivNFU F inp i).2.2.getD k default).fin.getD kf' []).getD i' 0 =
            (((resDivNFU F inp i).1 : ℚ) * crdK (resField inp i)
              (avgResK inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default) μk) k).num := by
          have hinner : ((resDivNFU F inp i).2.2.getD k default).fin.getD kf' [] =
              (avgK (F (resField inp i)) inp.C.n (hermOf inp.C (gOf inp)) z
                (b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk)).map fun a =>
                  (((resDivNFU F inp i).1 : ℚ) * crdK (resField inp i) a k).num := by
            rw [resDivNFU_mults F inp i k hk, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hkf''),
              List.getElem_map, hzbk]
          rw [hinner, hav, List.map_map, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi'),
            List.getElem_map, hpli]
          rfl
        rw [hmult]
        have hmem : avgResK inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default) μk ∈
            avgK (F (resField inp i)) inp.C.n (hermOf inp.C (gOf inp)) z
              (b2_piOf (F (resField inp i)) z.1.π (z.1.places.getD ii default).α μk) := by
          rw [hav]; exact List.mem_map.2 ⟨(ii, μk), hpl, rfl⟩
        have hdvd := resDivNFU_den_dvd F inp i hz hpiF.1 hmem hk
        set q := crdK (resField inp i) (avgResK inp.C.n (hermOf inp.C (gOf inp))
          (z.1.places.getD ii default) μk) k with hq
        have hden : (((resDivNFU F inp i).1 : ℚ) * q).den = 1 := by
          obtain ⟨c, hc⟩ := hdvd
          rw [hc, Nat.cast_mul, mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num,
            show (c : ℚ) * (q.num : ℚ) = ((c * q.num : ℤ) : ℚ) by push_cast; ring]
          exact Rat.den_intCast _
        rw [Rat.coe_int_num_of_den_eq_one hden]
        change ((resDivNFU F inp i).1 : ℚ) * crdK (resField inp i) _ k = _
        rw [crdK_ratMul, ← hq]
        ring
    · refine ⟨0, ?_, ?_⟩
      · rw [res_zero_unlisted F hS.1 hS.2 hlen R p Pq _ hDO hun, map_zero, avgOver_zero']
      · rw [hzero, Risch.GC.K.wdivFun_inl_zero _ v ?_, Int.cast_zero, mul_zero]
        intro fw hfw x hx hPx
        rw [resDivNFU_fins] at hfw
        obtain ⟨zb, hzb, rfl⟩ := List.mem_map.1 hfw
        obtain ⟨w', hw', μk, hμk, hpi, rfl⟩ := b2_mem_ws _ _ hx
        obtain ⟨z, hz, hzb'⟩ := List.mem_flatMap.1 hzb
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hzb'
        have hzs := (List.of_mem_zip hz).1
        obtain ⟨P', hP', hwc⟩ := hQplace z.1 hzs w' hw'
        obtain ⟨h1, -, -⟩ := b2_local_w NF.isAlgebraic Risch.GC.K.irrQZ (F (resField inp i)).toIrrCert
          (F (resField inp i)) inp.C hS.1 z.1.π w' hwc P' hP'
        obtain ⟨Qh, hloQ, hQ⟩ := h1 μk hμk
        rw [hpi] at hQ
        have hvQ : v = Qh := HeightOneSpectrum.ext ((hQ _).1 hPx)
        subst hvQ
        have hPP : Pq = P' := Sum.inl_injective (liesOver_unique hlo hloQ).1
        subst hPP
        obtain ⟨fw0, hfw0, hz1⟩ : ∃ fw0 ∈ (resDivOf F inp).2.1.fins, Risch.GC.K.FibreW.toK fw0 = z.1 := by
          simpa [Risch.GC.K.WSupp.toK] using hzs
        rw [← hz1] at hw'
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw'
        exact hun fw0 hfw0 w0 hw0 ((Risch.K0.Wrap.placeIs_iff inp.C w0 _).1 hP')

end Main

end Risch.AlgC.M2

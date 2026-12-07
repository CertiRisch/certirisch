import Risch.AlgC.M3.PrecS3
import Risch.AlgC.M3.OrdInfExact3
import Risch.AlgC.M3.GCertG1Bound
import Risch.AlgC.M3.RunK1

/-!
# ADR 0060 S6a: M3-D13 v3's certificate `gcertOf3S` (read at `precS3`) satisfies `gcertOf3`'s lemmas

* `exactAt3_mono`: present readings stay present at a higher precision. The read index `d + e·S` does not depend on
  the precision (`ordInf_some_read`), the true order is `d` (`ordInf_some_exact3`), and `ordInf_exact3_S` reads it
  again once `#ys` exceeds the index.
* `dInf_At_S`: `dInf` at any `P ≥ precS3` reads what `P₁` reads.
* `gcertOf3S_spec`: `gcertOf3_spec`'s conclusion for `gcertOf3S`.
* `bound_gcertOf3S`, `linOf_iff₀3S`: the K1 texts `bound_gcertOf3` and `linOf_iff₀3`, re-proved for the run's
  certificate (the proofs read only the spec).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- **Present readings stay present** at every higher precision. -/
theorem exactAt3_mono (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true)
    (hd : inp.den ≠ 0) {P P' : ℕ} (hPP : P ≤ P') (h : exactAt3 inp P = true) : exactAt3 inp P' = true := by
  set r := (hermOf inp.C (gOf inp)).r with hr
  have hd0 : tp r.d ≠ 0 := by
    have := (herm_facts (checkHerm_hermOf3 inp.C hS (gOf inp) hd)).1
    exact fun h => this (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  have hlow : inp.C.low.length = inp.C.n := by
    obtain ⟨f, hf, -⟩ := squarefree_of_kumSqf hS
    obtain ⟨hV, -, -⟩ := superF_valid hf
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  simp only [exactAt3, ← hr] at h ⊢
  by_cases h0 : (r.c.all fun x => x == 0) = true
  · simp only [h0, Bool.true_or]
  simp only [Bool.eq_false_iff.2 h0, Bool.false_or] at h ⊢
  have hu0 : vecL (powB inp.C.n) inp.C r.c ≠ 0 := by
    intro hz0
    apply h0
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    have hkn : k < inp.C.n := by rw [← hermOf_r_len inp.C (gOf inp)]; exact hk
    have := coords_zero_of_vecL hlow r.c hz0 k hkn
    rw [lget, List.getD_eq_getElem _ _ hk] at this
    simp [this]
  have hlen : (fibreInfAt3 inp.C P).places.length = (fibreInfAt3 inp.C P').places.length := by simp [fibreInfAt3]
  rw [List.all_eq_true]
  intro w' hw'
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hw'
  have hi : i < (fibreInfAt3 inp.C P).places.length := hlen ▸ hi'
  obtain ⟨d, hdP⟩ : ∃ d, ordInf inp.C (powB inp.C.n) r.d (fibreInfAt3 inp.C P).places[i] r.c = some d :=
    Option.isSome_iff_exists.1 (List.all_eq_true.1 h _ (List.getElem_mem hi))
  have hv := ordInf_some_At hS r hd0 hu0 P i hi hdP
  -- the K-level data at `P'`
  have hs := suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_At hS P'))
  obtain ⟨f, hf, -⟩ := squarefree_of_kumSqf hS
  obtain ⟨hn2, -, -⟩ := M2.kumSqf_shape hS hf
  have hmax0 := Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis (Risch.AlgC.M1.checkC01_mcPow3 inp.C hS))
  have hmax : Risch.GC.K.BasisFacts inp.C (powBK inp.C.n) (mcPowK inp.C) := by rw [← mcPow_eq3]; exact hmax0
  have hiK : i < (Risch.GC.K.WSupp.toK ⟨[], fibreInfAt3 inp.C P'⟩).inf.places.length := by
    simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hi'
  have hoi : ∀ δ w u, Risch.GC.K.ordInf inp.C (powBK inp.C.n) δ (Risch.GC.K.PlaceW.toK w) u =
      ordInf inp.C (powB inp.C.n) δ w u := fun _ _ _ => rfl
  have hread := ordInf_some_read (C := inp.C) (show Risch.GC.K.ordInf inp.C (powBK inp.C.n) r.d
    (Risch.GC.K.PlaceW.toK (fibreInfAt3 inp.C P).places[i]) r.c = some d from hdP)
  have hEP := fibreInfAt3_place (List.getElem_mem hi)
  have hEP' := fibreInfAt3_place (List.getElem_mem hi')
  have hK := ordInf_exact3_S hs hmax (by omega) i hiK r.d hd0 r.c d (fun w hw => by
      have hw' : PlaceIs inp.C.atInf (fibreInfAt3 inp.C P').places[i] w.1 := by
        have := (Risch.K0.Wrap.placeIs_iff inp.C.atInf _ _).1
          (by simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.getElem_map] using hw)
        exact this
      rw [Risch.K0.Wrap.placeVal_eq]
      exact hv w (placeIs_At_mono hS hPP i hi hi' _ hw'))
    (by
      have e1 : (Risch.GC.K.WSupp.toK ⟨[], fibreInfAt3 inp.C P'⟩).inf.places[i] =
          Risch.GC.K.PlaceW.toK ((fibreInfAt3 inp.C P').places[i]) := by
        simp [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK]
      rw [e1]
      change d + (((fibreInfAt3 inp.C P').places[i]).e : ℤ) * _ < ((fibreInfAt3 inp.C P').places[i]).ys.length
      change d + (((fibreInfAt3 inp.C P).places[i]).e : ℤ) * _ < ((fibreInfAt3 inp.C P).places[i]).ys.length at hread
      rw [hEP'.1, hEP'.2]
      rw [hEP.1, hEP.2] at hread
      have : max (infN3 (infData3 inp.C)) P ≤ max (infN3 (infData3 inp.C)) P' := max_le_max le_rfl hPP
      omega)
  have e2 : (Risch.GC.K.WSupp.toK ⟨[], fibreInfAt3 inp.C P'⟩).inf.places[i] =
      Risch.GC.K.PlaceW.toK ((fibreInfAt3 inp.C P').places[i]) := by
    simp [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK]
  rw [e2, hoi] at hK
  rw [hK]; rfl

/-- **`dInf` at any `P ≥ precS3`** reads what `P₁` reads. -/
theorem dInf_At_S (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true)
    (hd : inp.den ≠ 0) {P : ℕ} (hP : precS3 inp ≤ P) :
    dInf inp.C (gcert0At inp P) = dInf inp.C (gcert0At inp (precR inp.C (hermOf inp.C (gOf inp)).r)) := by
  set P₁ := precR inp.C (hermOf inp.C (gOf inp)).r with hP₁
  by_cases hle : P₁ ≤ P
  · obtain ⟨mD, h1, h2⟩ := dInf_At_eq inp hS hd (P₁ := P₁) (P := P) le_rfl hle
    rw [h1, h2]
  · rcases precS3_spec inp with h | ⟨-, hex⟩
    · omega
    · exact exactAt3_sound inp hS hd (by omega) (exactAt3_mono inp hS hd hP hex)

/-- **`gcertOf3S`'s shape** (`gcertOf3_spec` for M3-D13 v3). -/
theorem gcertOf3S_spec (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true)
    (hd : inp.den ≠ 0) : ∃ (mD : Mults) (P : ℕ), precD inp.C mD ≤ P ∧ dInf inp.C (gcertOf3S inp) = some mD ∧
      (gcertOf3S inp).s = ⟨[], fibreInfAt3 inp.C P⟩ ∧ (gcertOf3S inp).lc = lcG1 inp.C (fibreInfAt3 inp.C P) mD ∧
      (gcertOf3S inp).B = powB inp.C.n ∧ (gcertOf3S inp).mc = mcPow inp.C ∧ (gcertOf3S inp).Bi = biInf inp.C ∧
      (gcertOf3S inp).mci = mcInf inp.C ∧ (gcertOf3S inp).dw = derivOf inp.C ∧ (gcertOf3S inp).g = gOf inp ∧
      (gcertOf3S inp).hw = hermOf inp.C (gOf inp) := by
  set P₁ := precR inp.C (hermOf inp.C (gOf inp)).r
  set P₀ := precS3 inp
  obtain ⟨mD, h1, -⟩ := dInf_At_eq inp hS hd (P₁ := P₁) (P := P₁) le_rfl le_rfl
  have h0 : dInf inp.C (gcert0At inp P₀) = some mD := (dInf_At_S inp hS hd le_rfl).trans h1
  set P := max P₀ (precD inp.C mD)
  have h2 : dInf inp.C (gcert0At inp P) = some mD := (dInf_At_S inp hS hd (le_max_left _ _)).trans h1
  have hL : gcertL3S inp = { gcert0At inp P with lc := lcG1 inp.C (fibreInfAt3 inp.C P) mD } := by
    unfold gcertL3S
    simp only [← show P₀ = precS3 inp from rfl, h0]
    rfl
  have hgc : gcertOf3S inp = { gcertL3S inp with lin := linOf inp.C.n (gcertL3S inp) } := rfl
  refine ⟨mD, P, le_max_right _ _, ?_⟩
  rw [hgc, hL]
  exact ⟨h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Risch.AlgC.M3

section
namespace Risch.AlgC.M1
open Risch Risch.Hyp Risch.Super Polynomial Laurent
open scoped Differential
open Risch.GC Risch.GCInt CompPoly
open Risch.GC Risch.GCInt Risch.G5 CompPoly
open Risch.AlgC.M3
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
set_option quotPrecheck false in
local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **`bound_gcertOf3` for the run's certificate `gcertOf3S`** (M3-D13 v3; the K1 text's proof, reading `gcertOf3S_spec`). -/
theorem bound_gcertOf3S [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (G : GReal (gin inp) Ck L) (w : L)
    (hw : w′ = G.eVal (gcertOf3S inp).B (gcertOf3S inp).hw.r) :
    ∃ (a : Ck) (cs : ℕ × ℕ → Ck), w = algebraMap Ck L a +
      ((gIdx inp.C.n (gcertOf3S inp).lc).map fun ji => algebraMap Ck L (cs ji) *
        G.eVal (gcertOf3S inp).B (wElt inp.C.n (gcertOf3S inp).s (gcertOf3S inp).lc ji)).sum := by
  classical
  obtain ⟨mD, P, hP, hD, hs_eq, hlc, hB, hmc, hBi, hmci, hdw, hg, hhw⟩ := gcertOf3S_spec inp hS hd
  set c := gcertOf3S inp with hc
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hS
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hT
  have hT0 : tp T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hn1 : 1 ≤ inp.C.n := by omega
  have hmax : BasisFacts inp.C (powB inp.C.n) (mcPow inp.C) := checkC01_basis (checkC01_mcPow3 inp.C hS)
  have hh := checkHerm_hermOf3 inp.C hS (gOf inp) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  set r := (hermOf inp.C (gOf inp)).r with hrdef
  have hrd : tp r.d ≠ 0 := by
    have := (herm_facts hh).1
    exact fun h0 => this (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  set dC : Ck[X] := (tp r.d).map (algebraMap ℚ Ck)
  have hdC0 : dC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 hrd
  have hdCs : Squarefree dC := squarefree_map_of_separable hcop
  have hTs : Squarefree (tCk (Ck := Ck) T) :=
    squarefree_map_of_separable ((PerfectField.separable_iff_squarefree).2 hsq)
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  -- polynomial coordinates (milestone 1)
  obtain ⟨W, hW⟩ := G.decomp hmax w
  have hT' : superF (gin inp).C = some T := hT
  have hwd : w′ = ∑ k ∈ Finset.range inp.C.n, G.ψ (ratDeriv (W k) + (k : RatFunc Ck) *
      ratDeriv (ι (tCk T)) / ((inp.C.n : RatFunc Ck) * ι (tCk T)) * W k) * G.y ^ k := by
    rw [hW, map_sum]
    exact Finset.sum_congr rfl fun k _ => G.deriv_mono hT' hT0 hn1 (W k) k
  have hw' : w′ = G.eVal (powB inp.C.n) r := by rw [hw, hB, hhw]
  have hDk := G.decomp_unique hmax (hwd.symm.trans (hw'.trans (G.eVal_powB r)))
  have hpoly : ∀ k < inp.C.n, ∃ q : Ck[X], W k = ι q := fun k hk =>
    poly_of_Dk inp.C.n k hk (tCk_ne_zero hT' hT0) hTs hdC0 hdCs (W k)
      (heq_of_Dk inp.C.n k (by omega) (tCk_ne_zero hT' hT0) (W k) (hDk k hk))
  choose! q hq using hpoly
  -- step E: a ℚ-decomposition
  obtain ⟨m, γ, num, hγ, hvz⟩ := G.Q_decomp0 hmax (v := w) (P := fun k => q k) (by
    rw [hW, ← Fin.sum_univ_eq_sum_range (fun k => G.ψ (W k) * G.y ^ k)]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hq k k.2, G.ψ_algebraMap]; exact congrArg _ (G.bL_powB k k.2).symm)
  -- the support and `L(D∞)`
  have hsW : SuppFacts inp.C (powB inp.C.n) (mcPow inp.C) (biInf inp.C) (mcInf inp.C) ⟨[], fibreInfAt3 inp.C P⟩ :=
    checkSuppP3_facts (checkSuppP3_At hS P)
  obtain ⟨hm, hm0⟩ := dInf_mults (by rw [hs_eq]) hD
  rw [hs_eq] at hm
  obtain ⟨Dv, hDf⟩ := wdiv_exists_of inp.C _ _ _ _ _ _ hsW hm
  have hlow : inp.C.low.length = inp.C.n := by
    obtain ⟨hV, -, -⟩ := superF_valid hT
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have sp := lspec_lcG1 hsW hm hDf hS rfl hP (fun k _ => hm0 k) hlow
  obtain ⟨Dv', hDf', hL, -⟩ := L_basis_of inp.C _ _ _ _ _ _ _ sp
  -- step F: each `num s` lies in `L(D∞)`
  have hsc : SuppFacts inp.C c.B c.mc c.Bi c.mci c.s := by rw [hB, hmc, hBi, hmci, hs_eq]; exact hsW
  have hhc : checkHerm inp.C c.B c.dw c.g c.hw = true := by rw [hB, hdw, hg, hhw]; exact hh
  have hmc' : checkMults c.s mD = true := by rw [hs_eq]; exact hm
  have hz := G.z_mem_LSpace0 c hsc (by rw [hs_eq]) (show 0 < (gin inp).C.n from hn1) hhc hD hmc' Dv' (by rw [hs_eq]; exact hDf') hw γ hγ num
    hvz
  have hspan : ∀ s, ∃ f : LIdx (gin inp).C c.lc → ℚ, ∑ ji, f ji • basisL (gin inp).C c.B c.s c.lc ji = (num s).1 :=
    fun s => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (by
      have := hz s
      change (num s).1 ∈ LSpace inp.C Dv' at this
      rw [hL] at this; rw [hB, hs_eq, hlc]; exact this)
  choose f hf using hspan
  set cs : ℕ × ℕ → Ck := fun ji =>
    if h : ji.1 < (gin inp).C.n ∧ ji.2 < (c.lc.d.getD ji.1 0 + 1).toNat then
      ∑ s, (f s ⟨⟨ji.1, h.1⟩, ⟨ji.2, h.2⟩⟩ : Ck) * γ s else 0
  refine ⟨0, cs, ?_⟩
  rw [map_zero, zero_add]
  have hrhs : ((gIdx inp.C.n c.lc).map fun ji =>
      algebraMap Ck L (cs ji) * G.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum =
      ∑ ji : LIdx (gin inp).C c.lc, algebraMap Ck L (∑ s, (f s ji : Ck) * γ s) *
        G.toFF (basisL (gin inp).C c.B c.s c.lc ji) := by
    rw [gIdx, List.map_flatMap, list_sum_flatMap_range, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.map_map, GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, cs]
    rw [dif_pos ⟨j.2, i.2⟩]
    congr 1
    exact G.eVal_wElt c j i
  rw [hrhs, hvz]
  simp only [← hf, map_sum, map_zsmul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ji _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast, map_mul, map_ratCast]
  ring
end Risch.AlgC.M1
end

section
namespace Risch.AlgC.M1
open Risch Risch.Hyp Risch.Super Polynomial Laurent
open scoped Differential
open Risch.GC Risch.GCInt CompPoly
open Risch.GC Risch.GCInt Risch.G5 CompPoly
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **`linOf_iff₀3` for the run's certificate `gcertOf3S`** (M3-D13 v3; the K1 text's proof, reading `gcertOf3S_spec`). -/
theorem linOf_iff₀3S {inp : AlgInput} (hsup : kumSqf inp.C = true) (hd : inp.den ≠ 0) (Ck L : Type)
    [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : AlgReal inp Ck L) :
    (∃ cs, linOf inp.C.n (gcertOf3S inp) = .sol cs) ↔ ∃ v : L, v′ = R.gVal - g0Val R := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hsup)⟩
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  set G := R.toGd (R.deg3 hsup)
  obtain ⟨mD, P, -, -, hs_eq, -, hB, hmc, -, -, hdw0, hg, hhw⟩ := gcertOf3S_spec inp hsup hd
  set c := gcertOf3S inp with hc
  have hh : checkHerm inp.C c.B c.dw c.g c.hw = true := by
    rw [hB, hdw0, hg, hhw]; exact checkHerm_hermOf3 inp.C hsup (gOf inp) hd
  have hdw : checkDeriv inp.C c.B c.dw = true := by
    have := hh; simp only [checkHerm, Bool.and_eq_true] at this; exact this.1.1.1.1.1
  have hlin : checkLinG inp.C.n c = true := checkLinG_linOf inp.C.n (gcertL3S inp)
  have hmax : BasisFacts inp.C c.B c.mc := by
    rw [hB, hmc]; exact checkC01_basis (checkC01_mcPow3 inp.C hsup)
  have hlow : inp.C.low.length = inp.C.n := by
    obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hsup
    obtain ⟨hV, -, -⟩ := superF_valid hT
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  obtain ⟨hHval, -⟩ := herm_sound (C := (gin inp).C) hh
  have hHL : G.eVal c.B c.g = (G.eVal c.B c.hw.h)′ + G.eVal c.B c.hw.r := by
    have := congrArg G.toFF hHval
    rwa [map_add, G.toFF_deriv, G.toFF_val, G.toFF_val, G.toFF_val] at this
  have hsrc : G.eVal c.B c.g = R.gVal - g0Val R := by
    rw [hB, hg, eVal_gOf hlow G, AlgReal.gVal, g0Val]
    rfl
  have hδ : tp (piPow ((c.s.fins).map (·.π)) c.lc.dexp) ≠ 0 := by
    rw [hs_eq]; simp [piPow, CPolynomial.toPoly_one]
  have hlinOf : linOf inp.C.n c = c.lin := rfl
  constructor
  · rintro ⟨cs, hcs⟩
    have hsol := G.lin_sol_deriv_of c hδ hh cs (hlinOf ▸ hcs) hlin
    refine ⟨G.eVal c.B c.hw.h + ((cs.zip (gIdx (gin inp).C.n c.lc)).map
      fun cj => algebraMap ℚ L cj.1 * G.eVal c.B (wElt (gin inp).C.n c.s c.lc cj.2)).sum, ?_⟩
    rw [map_add, hsol, ← hHL, hsrc]
  · rintro ⟨v, hv⟩
    rcases hl : linOf inp.C.n c with cs | lam
    · exact ⟨cs, rfl⟩
    · exfalso
      have hw : (v - G.eVal c.B c.hw.h)′ = G.eVal c.B c.hw.r := by
        rw [map_sub, show v′ = R.gVal - g0Val R from hv, ← hsrc, hHL]; ring
      obtain ⟨a, cs, hwcs⟩ := bound_gcertOf3S hsup hd G _ hw
      have hinc := checkLinG_incons_sound_of G c hmax hδ hdw hh lam (hlinOf ▸ hl) hlin cs
      apply hinc
      have hwcs' : v - G.eVal c.B c.hw.h = algebraMap Ck L a +
          ((gIdx (gin inp).C.n c.lc).map fun ji => algebraMap Ck L (cs ji) *
            G.eVal c.B (wElt (gin inp).C.n c.s c.lc ji)).sum := hwcs
      rw [← hw, hwcs', map_add, G.const, zero_add]
end Risch.AlgC.M1
end

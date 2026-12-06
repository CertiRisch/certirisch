import Risch.AlgC.M3.GCertG1DInf
import Risch.GCInt.GIS5
import Risch.AlgC.M1.LinIff
import Risch.AlgC.M3.ResInf3

/-!
# ADR 0060 stage S5b2: `bound_gcertOf3` by GI's descent (§11ak step 5)

GI-S5's route (`antideriv_bound`) with K1's run certificate, which has no finite fibres and passes `checkC01`, not
`checkCurveG`:
* polynomial coordinates by `poly_of_Dk` (milestone 1);
* `GReal.Q_decomp0`: GI's `Q_decomp` with `Hπ = 1` and the basis facts as hypothesis;
* `GReal.z_mem_LSpace0`: GI's `z_mem_LSpace` with no finite fibres (finite places by integrality; infinity by
  `v_bound_inf` and descent);
* `lspec_lcG1` with `L_basis_of`, on the support at precision `P = max (P₁, P(D∞))`, where `dInf` reads the same `D∞`
  as at `P₁` (`dInf_At_eq`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **Step E with no finite fibres** (GI's `Q_decomp` at `Hπ = 1`, from the basis facts). -/
theorem GReal.Q_decomp0 [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts inp.C B mc) {v : L} {P : Fin inp.C.n → Ck[X]}
    (hP : v = ∑ k, aeval R.x (P k) * R.bL B k) :
    ∃ (m : ℕ) (γ : Fin m → Ck) (num : Fin m → OC inp.C), LinearIndependent ℚ γ ∧
      v = ∑ s, algebraMap Ck L (γ s) * R.toFF (num s).1 := by
  classical
  set A : Finset Ck := Finset.univ.biUnion fun k => (P k).support.image (P k).coeff
  set W := Submodule.span ℚ (A : Set Ck)
  have : FiniteDimensional ℚ W := FiniteDimensional.span_finset ℚ A
  set bW := Module.finBasis ℚ W
  refine ⟨finrank ℚ W, fun s => (bW s : Ck), ?_⟩
  have hγ : LinearIndependent ℚ (fun s => (bW s : Ck)) :=
    bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have memW : ∀ k i, (P k).coeff i ∈ W := fun k i => by
    by_cases hi : i ∈ (P k).support
    · exact Submodule.subset_span (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩)
    · rw [notMem_support_iff.1 hi]; exact W.zero_mem
  set coord : Fin inp.C.n → ℕ → Fin (finrank ℚ W) → ℚ := fun k i => bW.repr ⟨(P k).coeff i, memW k i⟩
  have hcoord : ∀ k i, (P k).coeff i = ∑ s, (coord k i s : Ck) * (bW s : Ck) := fun k i => by
    have h : ((∑ s, bW.repr ⟨(P k).coeff i, memW k i⟩ s • bW s : W) : Ck) = (P k).coeff i :=
      congrArg Subtype.val (bW.sum_repr ⟨(P k).coeff i, memW k i⟩)
    rw [← h, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [SetLike.val_smul, Rat.smul_def]
  set Pq : Fin inp.C.n → Fin (finrank ℚ W) → ℚ[X] := fun k s =>
    ∑ i ∈ (P k).support, Polynomial.C (coord k i s) * X ^ i
  have haev : ∀ k, aeval R.x (P k) = ∑ s, algebraMap Ck L (bW s) * aeval R.x (Pq k s) := fun k => by
    conv_lhs => rw [(P k).as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, aeval_C, aeval_X_pow, Pq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul, map_ratCast, eq_ratCast]
    ring
  set numF : Fin (finrank ℚ W) → FF inp.C := fun s =>
    ∑ k, algebraMap (Polynomial ℚ) (FF inp.C) (Pq k s) * bE inp.C B k
  have hint : ∀ s, IsIntegral (Polynomial ℚ) (numF s) := fun s =>
    (integralClosure (Polynomial ℚ) (FF inp.C)).sum_mem fun k _ =>
      (integralClosure (Polynomial ℚ) (FF inp.C)).mul_mem (Subalgebra.algebraMap_mem _ _)
        (bE_isIntegral hmax k)
  refine ⟨fun s => ⟨numF s, hint s⟩, hγ, ?_⟩
  rw [hP]
  have hterm : ∀ s, algebraMap Ck L (bW s : Ck) * R.toFF (numF s) =
      ∑ k, algebraMap Ck L (bW s : Ck) * aeval R.x (Pq k s) * R.bL B k := fun s => by
    simp only [numF, map_sum, map_mul, R.toFF_algebraMap_poly, R.toFF_bE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [haev, Finset.sum_mul]

/-- **Step F with no finite fibres** (GI's `z_mem_LSpace` on a support `⟨[], W⟩`, from the basis facts). -/
theorem GReal.z_mem_LSpace0 [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hs : SuppFacts inp.C c.B c.mc c.Bi c.mci c.s) (hfin : c.s.fins = []) (hn : 0 < inp.C.n)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    {mD : Mults} (hD : dInf inp.C c = some mD) (hm : checkMults c.s mD = true)
    (Dv : Divisor inp.C) (hDf : ⇑Dv = wdivFun inp.C c.s mD)
    {v : L} (hv : v′ = R.eVal c.B c.hw.r) {ι : Type*} [Fintype ι] (γ : ι → Ck)
    (hγ : LinearIndependent ℚ γ) (num : ι → OC inp.C)
    (hvz : v = ∑ s, algebraMap Ck L (γ s) * R.toFF (num s).1) :
    ∀ s, (num s).1 ∈ LSpace inp.C Dv := by
  classical
  have hc1 : ∀ {D : Curve} {B' : OrderBasis} {π : PQ} {w : PlaceW} [Fact (Irreducible (tp w.μ))],
      PlaceCheck D B' π w → ev w.μ w.c ≠ 0 := fun {D B' π w _} pc => by
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred (monic_of_checkIrrQZ pc.μIrr), map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  intro s p
  rcases p with v' | w'
  · -- a finite place: no fibre is listed, so `D = 0` there; `num s` is integral
    have hD0 : Dv (.inl v') = 0 := by
      rw [hDf]; exact wdivFun_inl_zero inp.C v' (by rw [hfin]; simp)
    show v'.valuation (FF inp.C) (num s).1 ≤ WithZero.exp (Dv (.inl v'))
    rw [hD0, WithZero.exp_zero]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one v' (num s)
  · obtain ⟨i, hi, hP⟩ := inf_listed_of inp.C hs w'
    obtain ⟨-, ε, hε, hvε, -, -, -⟩ := fibre_place c.Bi c.mci hs.inf c.s.inf hs.fibInf ⟨i, hi⟩
    have pc : PlaceCheck inp.C.atInf c.Bi pX (c.s.inf.places.get ⟨i, hi⟩) := by
      have := placeCheck_of ((checkFibre_spec hs.fibInf).1 _ (List.get_mem _ ⟨i, hi⟩)); rwa [hs.piInf] at this
    have : Fact (Irreducible (tp (c.s.inf.places.get ⟨i, hi⟩).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    obtain ⟨ε', hε', hvε'⟩ := hP
    have hD0 : Dv (.inr w') = mD.inf.getD i 0 := by
      rw [hDf, wdivFun_inr_of inp.C hs hm i hi w' ⟨ε', hε', hvε'⟩]
    show w'.1.valuation (FF inp.C.atInf) (phiInf inp.C (num s).1) ≤ WithZero.exp (Dv (.inr w'))
    rw [hD0, valuation_le_iff w'.1 hvε' (fun a => orderTop_nonneg hε' a)]
    choose P hP using fun θ (hθ : (tp (c.s.inf.places.get ⟨i, hi⟩).μ).eval₂ (algebraMap ℚ Ck) θ = 0) =>
      R.exists_witnessedPlaceInf ε' hε' (hc1 pc) pc.e_pos θ hθ
    refine R.descent_at_place pc ε' (phiInf inp.C).toRingHom P hP γ hγ (fun s => (num s).1) v hvz _
      (fun θ hθ n hn' => ?_) s
    rcases R.v_bound_inf c hs.fin hn hh hD hv ⟨i, hi⟩ pc hε' θ hθ (P θ hθ) (hP θ hθ) with h0 | h0
    · rw [h0]; rfl
    · have h0' : -(mD.inf.getD i 0) ≤ ((P θ hθ).φ v).order := h0
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

end Risch.GCInt

namespace Risch.AlgC.M3

open Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5

local notation "tp" => CPolynomial.toPoly

/-- **`gcertOf3`'s shape:** `D∞` read at `P₁` is read the same at `P = max (P₁, P(D∞))`, the support is
`⟨[], fibreInfAt3 C P⟩` and `L(D∞)` is `lcG1`'s; the rest is milestone 1's. -/
theorem gcertOf3_spec (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true)
    (hd : inp.den ≠ 0) : ∃ (mD : Mults) (P : ℕ), precD inp.C mD ≤ P ∧ dInf inp.C (gcertOf3 inp) = some mD ∧
      (gcertOf3 inp).s = ⟨[], fibreInfAt3 inp.C P⟩ ∧ (gcertOf3 inp).lc = lcG1 inp.C (fibreInfAt3 inp.C P) mD ∧
      (gcertOf3 inp).B = powB inp.C.n ∧ (gcertOf3 inp).mc = mcPow inp.C ∧ (gcertOf3 inp).Bi = biInf inp.C ∧
      (gcertOf3 inp).mci = mcInf inp.C ∧ (gcertOf3 inp).dw = derivOf inp.C ∧ (gcertOf3 inp).g = gOf inp ∧
      (gcertOf3 inp).hw = hermOf inp.C (gOf inp) := by
  set P₁ := precR inp.C (hermOf inp.C (gOf inp)).r
  obtain ⟨mD, h1, -⟩ := dInf_At_eq inp hS hd (P₁ := P₁) (P := P₁) le_rfl le_rfl
  set P := max P₁ (precD inp.C mD)
  obtain ⟨mD', h1', h2⟩ := dInf_At_eq inp hS hd (P₁ := P₁) (P := P) le_rfl (le_max_left _ _)
  rw [h1] at h1'
  cases h1'
  have hL : gcertL3 inp = { gcert0At inp P with lc := lcG1 inp.C (fibreInfAt3 inp.C P) mD } := by
    unfold gcertL3
    simp only [← show P₁ = precR inp.C (hermOf inp.C (gOf inp)).r from rfl, h1]
    rfl
  have hgc : gcertOf3 inp = { gcertL3 inp with lin := linOf inp.C.n (gcertL3 inp) } := rfl
  refine ⟨mD, P, le_max_right _ _, ?_⟩
  rw [hgc, hL]
  exact ⟨h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma getD_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) (k : ℕ) : 0 ≤ l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hk)

/-- `dInf`'s multiplicities are well-shaped and nonnegative. -/
lemma dInf_mults {C : Curve} {c : GCert} {m : Mults} (hfin : c.s.fins = []) (h : dInf C c = some m) :
    checkMults c.s m = true ∧ ∀ k, 0 ≤ m.inf.getD k 0 := by
  unfold dInf at h
  dsimp only at h
  split_ifs at h with h0 h1 <;> cases h
  · exact ⟨by simp [checkMults, hfin], getD_nonneg (by simp)⟩
  · refine ⟨by simp [checkMults, hfin], getD_nonneg fun x hx => ?_⟩
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨w, -, rfl⟩ := hx
    cases ordInf C c.B c.hw.r.d w c.hw.r.c <;> simp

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
/-- **M3-K1-bound_gcertOf (`bound_gcertOf`; source: GI-S5 for the run's certificate).** Generated K1 text (ADR 0060 part 2). -/
theorem bound_gcertOf3 [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (G : GReal (gin inp) Ck L) (w : L)
    (hw : w′ = G.eVal (gcertOf3 inp).B (gcertOf3 inp).hw.r) :
    ∃ (a : Ck) (cs : ℕ × ℕ → Ck), w = algebraMap Ck L a +
      ((gIdx inp.C.n (gcertOf3 inp).lc).map fun ji => algebraMap Ck L (cs ji) *
        G.eVal (gcertOf3 inp).B (wElt inp.C.n (gcertOf3 inp).s (gcertOf3 inp).lc ji)).sum := by
  classical
  obtain ⟨mD, P, hP, hD, hs_eq, hlc, hB, hmc, hBi, hmci, hdw, hg, hhw⟩ := gcertOf3_spec inp hS hd
  set c := gcertOf3 inp with hc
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
/-- **M3-K1-linOf_iff₀ (`linOf_iff₀`; source: M1-S24 [the residue-free branch decides, in every realization;).** Generated K1 text (ADR 0060 part 2). -/
theorem linOf_iff₀3 {inp : AlgInput} (hsup : kumSqf inp.C = true) (hd : inp.den ≠ 0) (Ck L : Type)
    [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : AlgReal inp Ck L) :
    (∃ cs, linOf inp.C.n (gcertOf3 inp) = .sol cs) ↔ ∃ v : L, v′ = R.gVal - g0Val R := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hsup)⟩
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  set G := R.toGd (R.deg3 hsup)
  obtain ⟨mD, P, -, -, hs_eq, -, hB, hmc, -, -, hdw0, hg, hhw⟩ := gcertOf3_spec inp hsup hd
  set c := gcertOf3 inp with hc
  have hh : checkHerm inp.C c.B c.dw c.g c.hw = true := by
    rw [hB, hdw0, hg, hhw]; exact checkHerm_hermOf3 inp.C hsup (gOf inp) hd
  have hdw : checkDeriv inp.C c.B c.dw = true := by
    have := hh; simp only [checkHerm, Bool.and_eq_true] at this; exact this.1.1.1.1.1
  have hlin : checkLinG inp.C.n c = true := checkLinG_linOf inp.C.n (gcertL3 inp)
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
      obtain ⟨a, cs, hwcs⟩ := bound_gcertOf3 hsup hd G _ hw
      have hinc := checkLinG_incons_sound_of G c hmax hδ hdw hh lam (hlinOf ▸ hl) hlin cs
      apply hinc
      have hwcs' : v - G.eVal c.B c.hw.h = algebraMap Ck L a +
          ((gIdx (gin inp).C.n c.lc).map fun ji => algebraMap Ck L (cs ji) *
            G.eVal c.B (wElt (gin inp).C.n c.s c.lc ji)).sum := hwcs
      rw [← hw, hwcs', map_add, G.const, zero_add]
end Risch.AlgC.M1
end

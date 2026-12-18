import Risch.GC.C6c.SemRes2

/-!
# ADR 0065 C6c-6: S1 `resDivC_res` and S3 `residueFree_of_resZeroC` (C6-4 over ℚ)

Statements verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d6/frozen-v2/Draft.lean`).
* `res_gVal`: `res_p(g) = res_p(r)` (`g = h′ + r`, `herm_sound`).
* S1: at a listed finite place `res_fin_core` and C4's `resDivC_spec` (`wdivFun = m·q`); at an unlisted finite place
  both sides vanish (`res_fin_unlisted`, `wdivFun_inl_zero`); every infinite place is listed (`inf_listed_of`),
  `res_inf_core`.
* S3: a `DPlace` seeing `FF C` lies over a place (`dplace_over_gen`), where the reading is `0`; one that does not
  sees `g` and `x` with order `0`, so `res_p = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSR3 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Semantic

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- `res_p(g) = res_p(r)`, `r` the Hermite remainder. -/
lemma res_gVal [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax inp.C B mc = true) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res R.gVal = p.res (phiC R hC (BElt.val inp.C B (remC inp B mc))) := by
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hval, -⟩ := herm_sound (C3.checkHerm_hermC hB (gC inp B mc) hg)
  rw [← phiC_gF R hC, ← gC_val inp hB, hval, map_add, phiC_deriv, DPlace.res_add, DPlace.res_deriv, zero_add]
  rfl

/-- The basis at infinity of the run: `checkMax` on `C.atInf`. -/
lemma checkMax_atInf {C : Curve} [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {Bi : OrderBasis} {mci : MaxCert} (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci)) :
    checkMax C.atInf Bi mci = true := by
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi', mci', hfin', hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  have hBB : (Bi, mci) = (Bi', mci') := Option.some.inj (hfin.symm.trans hfin')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBB
  exact hBi

lemma cast_wdiv {m : ℕ} {q : ℚ} {d : ℤ} (h : (d : ℚ) = m * q) : (d : Ck) = (m : Ck) * (q : Ck) := by
  have := congrArg (fun t : ℚ => (t : Ck)) h
  push_cast at this
  exact this

/-! ## C6-4 -/

/-- **C6c-6-S1 `resDivC_res`** (C6-4, ℚ branch). -/
theorem resDivC_res [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (p : DPlace Ck L) (Q : Risch.GC.K.Place inp.C) (e : ℕ) (hpQ : DOverC R p Q e) :
    (m : Ck) * p.res R.gVal = (e : Ck) * (Risch.GC.K.wdivFun inp.C s Δ Q : Ck) := by
  classical
  have hB := checkMax_of_accept hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨m', s', mD', Bi', mci', hres, hfin, hsf, hsi, -, hsupp, hmults, hfinR, hinfR, hlist⟩ :=
    C4.resDivC_spec_hermC hB hC.hn hC.hl (gC inp B mc) hg hrat
  have hres' : C4.resDivC inp.C B mc (remC inp B mc) = some (m', s', mD') := hres
  rw [hs] at hres'
  obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ s = s' ∧ Δ = mD' := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hres'; exact hres'
  obtain ⟨-, hR⟩ := C4.hermC_V hB (gC inp B mc) hg
  have hrd : (remC inp B mc).d ≠ 0 := by
    intro h0
    change (C3.hermC inp.C B (gC inp B mc)).r.d = 0 at h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  rw [res_gVal hC hB hd R p]
  rcases Q with v | w'
  · by_cases hl : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
        Risch.GC.K.PlaceIs inp.C s.fins[k].places[i] v.asIdeal
    · obtain ⟨k, hk, i, hi, hP⟩ := hl
      obtain ⟨q, hq, hwd⟩ := hfinR k hk i hi v hP
      have hfw : ∀ fw ∈ s.fins, ∃ π ∈ (factorQ (remC inp B mc).d).map (·.1), fw = C2.fibreC2 C4.F C4.S inp.C B mc π := by
        rw [hsf]; intro fw hfw
        obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hfw
        exact ⟨qe.1, List.mem_map.2 ⟨qe, hqe, rfl⟩, rfl⟩
      obtain ⟨π, hπ, hfeq⟩ := hfw _ (List.getElem_mem hk)
      have hw : s.fins[k].places[i] ∈ (C2.fibreC2 C4.F C4.S inp.C B mc π).places := by
        rw [← hfeq]; exact List.getElem_mem hi
      rw [res_fin_core R hC hB (remC inp B mc) hR hπ hw v hP q hq p e hpQ, cast_wdiv hwd]
      ring
    · push Not at hl
      have hz : Risch.GC.K.wdivFun inp.C s Δ (.inl v) = 0 := by
        refine Risch.GC.K.wdivFun_inl_zero inp.C v fun fw hfw x hx hPx => ?_
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
        exact hl a ha b hb hPx
      have hv : algebraMap (Polynomial ℚ) (Risch.GC.K.OC inp.C) (tp (remC inp B mc).d) ∉ v.asIdeal := by
        intro hv
        obtain ⟨k, hk, i, hi, hP⟩ := hlist v hv
        exact hl k hk i hi hP
      rw [res_fin_unlisted R hC hB (remC inp B mc) v hv p e hpQ, hz]
      simp
  · have hBi := checkMax_atInf hC.hn hC.hl hfin
    obtain ⟨i, hi, hP⟩ := Risch.GC.K.inf_listed_of inp.C (Risch.GC.K.checkSupp_facts inp.C hsupp) w'
    obtain ⟨q, hq, hwd⟩ := hinfR i hi w' hP
    have hw : s.inf.places[i] ∈ (C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX).places := by
      rw [← hsi]; exact List.getElem_mem hi
    rw [res_inf_core R hC hB hBi (remC inp B mc) hrd hw w' hP q hq p e hpQ, cast_wdiv hwd]
    ring

/-- **C6c-6-S3 `residueFree_of_resZeroC`** (C6-4, used by C6-6). -/
theorem residueFree_of_resZeroC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hz : C4.resZeroC inp.C B mc (remC inp B mc) = true)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res R.gVal = 0 := by
  classical
  have hB := checkMax_of_accept hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hfinZ, Bi', mci', hfin, hinfZ⟩ := (C4.resZeroC_iff_hermC hB hC.hn hC.hl (gC inp B mc) hg).1 hz
  obtain ⟨-, hR⟩ := C4.hermC_V hB (gC inp B mc) hg
  have hrd : (remC inp B mc).d ≠ 0 := by
    intro h0
    change (C3.hermC inp.C B (gC inp B mc)).r.d = 0 at h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  have hpC0 : (0 : PQ) = pC (0 : ℚ) :=
    CPolynomial.toPoly_injective (by rw [C4.tp_pC, Polynomial.C_0, CPolynomial.toPoly_zero])
  rw [res_gVal hC hB hd R p]
  by_cases hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (M1.embR R a)).order ≠ 0
  · obtain ⟨Q, e, he, hQ⟩ := M2.dplace_over_gen ℚ (M1.embR R) (algebraMap ℚ Ck)
      (fun c => by rw [M1.embR_poly, aeval_C, IsScalarTower.algebraMap_apply ℚ Ck L]) p hp
    have hpQ : DOverC R p Q e := ⟨he, hQ⟩
    rcases Q with v | w'
    · by_cases hv : algebraMap (Polynomial ℚ) (Risch.GC.K.OC inp.C) (tp (remC inp B mc).d) ∈ v.asIdeal
      · obtain ⟨k, hk, i, hi, hP⟩ := C4.listed_of_mem hB (remC inp B mc) hrd v hv
        have hk' : k < (factorQ (remC inp B mc).d).length := by simpa using hk
        have hw : ((factorQ (remC inp B mc).d).map (fun qe => C2.fibreC2 C4.F C4.S inp.C B mc qe.1))[k].places[i] ∈
            (C2.fibreC2 C4.F C4.S inp.C B mc ((factorQ (remC inp B mc).d)[k]).1).places := by
          simp
        have hπ : ((factorQ (remC inp B mc).d)[k]).1 ∈ (factorQ (remC inp B mc).d).map (·.1) :=
          List.mem_map.2 ⟨_, List.getElem_mem hk', rfl⟩
        have hq := hfinZ _ hπ _ hw
        rw [hpC0] at hq
        rw [res_fin_core R hC hB (remC inp B mc) hR hπ hw v hP 0 hq p e hpQ]
        simp
      · exact res_fin_unlisted R hC hB (remC inp B mc) v hv p e hpQ
    · have hBi := checkMax_atInf hC.hn hC.hl hfin
      have hsupp := C4.checkSupp_resSupp hB hC.hn hC.hl (remC inp B mc) hrd hfin
      obtain ⟨i, hi, hP⟩ := Risch.GC.K.inf_listed_of inp.C (Risch.GC.K.checkSupp_facts inp.C hsupp) w'
      have hw := List.getElem_mem hi
      have hq := hinfZ _ hw
      rw [hpC0] at hq
      rw [res_inf_core R hC hB hBi (remC inp B mc) hrd hw w' hP 0 hq p e hpQ]
      simp
  · push Not at hp
    have hord : ∀ a : FF inp.C, (0 : WithTop ℤ) ≤ (p.φ (M1.embR R a)).orderTop := fun a => by
      by_cases ha : a = 0
      · rw [ha, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (phi_ne p _ ha), hp a ha]; rfl
    rw [DPlace.res, M1.DPlace.w_eq R p, ← M1.embR_x, embR_eq_phiC R hC, ← embR_eq_phiC R hC]
    exact res_mul_of_ot (hord _) (ot_ld_of_ot (hord _))

end Semantic

end Risch.GC.C6c

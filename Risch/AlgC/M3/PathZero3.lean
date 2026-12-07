import Risch.AlgC.M3.GCertS3
import Risch.AlgC.M2.RB.Solve2Sound
import Risch.AlgC.M2.RB.RemTailNE
import Risch.AlgC.M3.K1Texts

/-!
# ADR 0060 S6a: the residue-free path's soundness (`solveRest3`, M3-D40, on `gcertOf3S`)

* `eval_antiderOf_fin0`: M1's `eval_antiderOf` for any certificate on the power basis with no finite fibre
  (`gcertOf3S`'s shape), from the Eisenstein check alone.
* `upper_sol_deriv3`: a solution of `gcertOf3S`'s system integrates the `y^{≥1}` part (M1's `upper_sol_deriv`).
* `solveRest3_holds`: `solveRest3`'s `integral` answers (M2's `solveRest2_holds`, second branch).
* `solveRest3_notElem_incons`, `solveRest3_notElem`: its `notElementary` answers, on a residue-free input
  (`linOf_iff₀3S`, `elementary_iff_of_residueFree3`, `ratPart2_sound3`).
-/

namespace Risch.AlgC.M3

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly Risch.AlgC.M1 Risch.AlgC.M2
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **The run's antiderivative in a realization**, for any certificate on the power basis without finite fibres. -/
lemma eval_antiderOf_fin0 (hE : checkEis inp.C (eisOf inp.C) = true) (R : AlgReal inp Ck L) (c : GCert)
    (hB : c.B = powB inp.C.n) (hfin : c.s.fins = []) (ρ : Ck) (cs : List ℚ) (hhd : R.vx c.hw.h.d ≠ 0) :
    R.eval ρ (antiderOf c cs) = (R.toGE hE).eVal c.B c.hw.h +
      ((cs.zip (gIdx inp.C.n c.lc)).map fun cj => algebraMap ℚ L cj.1 *
        (R.toGE hE).eVal c.B (wElt inp.C.n c.s c.lc cj.2)).sum := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
  set G := R.toGE hE
  have hlenB : c.B.num.length = inp.C.n := by rw [hB]; simp [powB]
  have hδ : piPow ((c.s.fins).map (·.π)) c.lc.dexp = 1 := by rw [hfin]; rfl
  have hev : ∀ e : BElt, G.eVal c.B e = (∑ k ∈ Finset.range inp.C.n, R.vx (lget e.c k) * R.y ^ k) /
      R.vx e.d := fun e => by
    rw [GReal.eVal]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [hB]; erw [G.bL_powB k (Finset.mem_range.1 hk)]; rfl
  simp only [AlgReal.eval, antiderOf, antiNs, antiDd, List.length_map, List.length_range, hlenB, hδ, mul_one]
  rw [kx_aeltPoly]
  have hkk : ∀ k ∈ Finset.range inp.C.n, R.kx ρ (((List.range inp.C.n).map fun k =>
      aeltPoly (lget c.hw.h.c k + c.hw.h.d *
        ((cs.zip (gIdx inp.C.n c.lc)).map fun cj => pC cj.1 *
          lget (wElt inp.C.n c.s c.lc cj.2).c k).sum)).getD k []) =
      R.vx (lget c.hw.h.c k) + R.vx c.hw.h.d *
        ((cs.zip (gIdx inp.C.n c.lc)).map fun cj => algebraMap ℚ L cj.1 *
          R.vx (lget (wElt inp.C.n c.s c.lc cj.2).c k)).sum := by
    intro k hk
    rw [getD_map_range _ _ (Finset.mem_range.1 hk), kx_aeltPoly, ← vxHom_apply, map_add, map_mul,
      map_list_sum, List.map_map]
    congr 2
    congr 1
    refine List.map_congr_left fun cj _ => ?_
    simp only [Function.comp, map_mul, vxHom_apply]
    congr 1
    simp [AlgReal.vx, pC, CPolynomial.C_toPoly]
  rw [Finset.sum_congr rfl fun k hk => by rw [hkk k hk], hev]
  have hw1 : ∀ cj : ℚ × (ℕ × ℕ), (wElt inp.C.n c.s c.lc cj.2).d = 1 := fun _ => by
    simp only [wElt, hfin]; rfl
  simp only [hev, hw1, show R.vx 1 = 1 by simp [AlgReal.vx], div_one]
  have h1 : ∀ k, (R.vx (lget c.hw.h.c k) + R.vx c.hw.h.d *
      ((cs.zip (gIdx inp.C.n c.lc)).map fun cj => algebraMap ℚ L cj.1 *
        R.vx (lget (wElt inp.C.n c.s c.lc cj.2).c k)).sum) * R.y ^ k =
      R.vx (lget c.hw.h.c k) * R.y ^ k + R.vx c.hw.h.d *
        ((cs.zip (gIdx inp.C.n c.lc)).map fun cj => algebraMap ℚ L cj.1 *
          (R.vx (lget (wElt inp.C.n c.s c.lc cj.2).c k) * R.y ^ k)).sum := fun k => by
    rw [add_mul, mul_assoc]
    congr 2
    rw [← List.sum_map_mul_right]
    exact congrArg _ (List.map_congr_left fun cj _ => by ring)
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_div, mul_div_cancel_left₀ _ hhd]
  congr 1
  rw [← M1.list_sum_finset_comm]
  exact congrArg List.sum (List.map_congr_left fun cj _ => by rw [Finset.mul_sum])

lemma low_length_of_kumSqf {C : Curve} (hS : kumSqf C = true) : C.low.length = C.n := by
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS
  obtain ⟨hV, -, -⟩ := superF_valid hT
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2

/-- `gcertOf3S`'s Hermite witness has denominator `den`. -/
lemma gcertOf3S_hd {J : AlgInput} (hS : kumSqf J.C = true) (hd : J.den ≠ 0) : (gcertOf3S J).hw.h.d = J.den := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hhw⟩ := gcertOf3S_spec J hS hd
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS
  rw [hhw]; simp [hermOf, hermDen, hT, gOf]

lemma antiDd_gcertOf3S {J : AlgInput} (hS : kumSqf J.C = true) (hd : J.den ≠ 0) : antiDd (gcertOf3S J) = J.den := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨mD, P, -, -, hs_eq, -⟩ := gcertOf3S_spec J hS hd
  rw [antiDd, gcertOf3S_hd hS hd, hs_eq]
  show J.den * piPow [] _ = J.den
  rw [show piPow ([] : List PQ) ((gcertOf3S J).lc.dexp) = 1 from rfl, mul_one]

/-- **The `y^{≥1}` part's integral from a solution of `gcertOf3S`'s system** (M1's `upper_sol_deriv` on K1). -/
theorem upper_sol_deriv3 {J : AlgInput} (hS : kumSqf J.C = true) (hd : J.den ≠ 0)
    (R : AlgReal J Ck L) (cs : List ℚ) (hcs : (gcertOf3S J).lin = .sol cs) (ρ : Ck) :
    (R.eval ρ (antiderOf (gcertOf3S J) cs))′ = R.gVal - g0Val R := by
  have hE := checkEis_eisOf_kum _ hS
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ‹_›
  set G := R.toGE hE
  obtain ⟨mD, P, -, -, hs_eq, -, hB, hmc, -, -, hdw0, hg, hhw⟩ := gcertOf3S_spec J hS hd
  set c := gcertOf3S J with hc
  have hh : checkHerm J.C c.B c.dw c.g c.hw = true := by
    rw [hB, hdw0, hg, hhw]; exact checkHerm_hermOf3 J.C hS (gOf J) hd
  have hlin : checkLinG J.C.n c = true := checkLinG_linOf J.C.n (gcertL3S J)
  obtain ⟨hHval, -⟩ := herm_sound (C := (gin J).C) hh
  have hHL : G.eVal c.B c.g = (G.eVal c.B c.hw.h)′ + G.eVal c.B c.hw.r := by
    have := congrArg G.toFF hHval
    rwa [map_add, G.toFF_deriv, G.toFF_val, G.toFF_val, G.toFF_val] at this
  have hsrc : G.eVal c.B c.g = R.gVal - g0Val R := by
    rw [hB, hg, eVal_gOf (low_length_of_kumSqf hS) G, AlgReal.gVal, g0Val]
    rfl
  have hδ : tp (piPow ((c.s.fins).map (·.π)) c.lc.dexp) ≠ 0 := by
    rw [hs_eq]; simp [piPow, CPolynomial.toPoly_one]
  have hsol := G.lin_sol_deriv_of c hδ hh cs hcs hlin
  have hhd : R.vx c.hw.h.d ≠ 0 := by rw [gcertOf3S_hd hS hd]; exact vx_ne_zero_E hE R hd
  rw [eval_antiderOf_fin0 hE R c hB (by rw [hs_eq]) ρ cs hhd, map_add]
  erw [hsol]
  rw [← hHL, hsrc]

/-- **`solveRest3`'s `integral` answers** (M2's `solveRest2_holds`, its `gcertOf` branch, on `gcertOf3S`). -/
theorem solveRest3_holds {inp J : AlgInput} (hS : kumSqf J.C = true) (hd : J.den ≠ 0)
    (extra : List (PQ × List (PQ × AElt))) (a : AlgAntider2)
    (h : solveRest3 inp J extra = .integral a) (R : AlgReal J Ck L) :
    R.kx 0 a.v.den ≠ 0 ∧ ∃ l : List (PQ × List (PQ × AElt)), a.blocks = l ++ extra ∧
      (∀ b ∈ l, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      (∀ b ∈ l, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (l.map (blockVal R)).sum := by
  have hE := checkEis_eisOf_kum _ hS
  unfold solveRest3 at h
  split at h
  · rename_i cs hcs
    cases h
    obtain ⟨hmi, hrd, hbl, hg0⟩ := ratPart2_sound3 hS hd R
    have hup := upper_sol_deriv3 hS hd R cs hcs 0
    have hDd : R.vx (antiDd (gcertOf3S J)) ≠ 0 := by
      rw [antiDd_gcertOf3S hS hd]; exact vx_ne_zero_E hE R hd
    have hDr : R.vx (ratPart2 J).1.2 ≠ 0 := by
      have := hrd
      rwa [show (ratV2 J).den = aeltPoly (ratPart2 J).1.2 from rfl, kx_aeltPoly] at this
    have hlen : 1 ≤ (gcertOf3S J).B.num.length := by
      haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
      obtain ⟨-, -, -, -, -, -, hB, -⟩ := gcertOf3S_spec J hS hd
      obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS
      obtain ⟨hn2, -, -⟩ := M2.kumSqf_shape hS hT
      rw [hB]; simp [powB]; omega
    refine ⟨?_, (ratPart2 J).2, rfl, hmi, hbl, ?_⟩
    · show R.kx 0 (aeltPoly _) ≠ 0
      rw [kx_aeltPoly, ← vxHom_apply, map_mul]
      exact mul_ne_zero hDd hDr
    · rw [eval_addAnti R 0 hlen _ _ _ _ hDd hDr, map_add]
      have hA : R.eval 0 ⟨(List.range (gcertOf3S J).B.num.length).map fun k =>
          aeltPoly (antiNs (gcertOf3S J) cs k), aeltPoly (antiDd (gcertOf3S J))⟩ =
          R.eval 0 (antiderOf (gcertOf3S J) cs) := rfl
      have hV : R.eval 0 ⟨[aeltPoly (ratPart2 J).1.1], aeltPoly (ratPart2 J).1.2⟩ =
          R.eval 0 (ratV2 J) := rfl
      rw [hA, hV, hup]
      linear_combination hg0
  · cases h

/-- `solveRest3`'s `notElementary` comes from an inconsistent system. -/
lemma solveRest3_notElem_incons {inp J : AlgInput} {extra : List (PQ × List (PQ × AElt))}
    (h : solveRest3 inp J extra = .notElementary) : ∃ lam, (gcertOf3S J).lin = .incons lam := by
  unfold solveRest3 at h
  split at h
  · cases h
  · rename_i lam hl
    exact ⟨lam, hl⟩

/-- `upper J`'s integrand is `J`'s `y^{≥1}` part (M1's `gVal_toUpper` from the Eisenstein check). -/
lemma gVal_toUpper3 {J : AlgInput} (hS : kumSqf J.C = true) (R : AlgReal J Ck L) :
    R.toUpper.gVal = R.gVal - g0Val R := by
  have hE := checkEis_eisOf_kum _ hS
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
  haveI : Fact (Irreducible J.C.toPolyK) := ‹_›
  have hE' : checkEis (upper J).C (eisOf (upper J).C) = true := hE
  haveI : Fact (Irreducible (gin (upper J)).C.toPolyK) := ‹_›
  haveI : Fact (Irreducible (upper J).C.toPolyK) := ‹_›
  have h1 : (R.toGE hE).eVal (powB J.C.n) (gOf J) = R.gVal - g0Val R := by
    rw [eVal_gOf (low_length_of_kumSqf hS) (R.toGE hE), AlgReal.gVal, g0Val]; rfl
  have h2 : (R.toUpper.toGE hE').eVal (powB (upper J).C.n) (gOf (upper J)) =
      R.toUpper.gVal - g0Val R.toUpper := by
    rw [eVal_gOf (low_length_of_kumSqf (C := (upper J).C) hS) (R.toUpper.toGE hE'), AlgReal.gVal, g0Val]; rfl
  have h0 : g0Val R.toUpper = 0 := by
    simp [g0Val, upper, AlgReal.vx]
  rw [← h1, ← sub_zero R.toUpper.gVal, ← h0, ← h2, M1.gOf_upper]
  rfl

lemma resZero3_red (inp : AlgInput) : resZero3 (red inp) = resZero3 inp := by
  simp only [resZero3, resZero, red_red]

lemma upZero3_red (inp : AlgInput) : upZero3 (red inp) = upZero3 inp := by
  simp only [upZero3, red_red]

lemma upZero3_of_resZero3 {inp : AlgInput} (h : resZero3 inp = true) : upZero3 inp = true := by
  simp only [resZero3, resZero, Bool.and_eq_true] at h
  simp only [upZero3, Bool.and_eq_true]
  exact ⟨h.1.2, h.2⟩

/-- **With `upZero3`, the upper part is residue-free.** -/
theorem upZero3_res {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0) (h : upZero3 inp = true)
    (R : AlgReal (red inp) Ck L) (p : DPlace Ck L) : p.res (R.gVal - g0Val R) = 0 := by
  have hkJ : kumSqf (red inp).C = true := hk
  have hdJ : (red inp).den ≠ 0 := hd
  obtain ⟨e, z, -, hres, hz⟩ := res_root3 hkJ hdJ (length_red inp) R p
  rw [red_red] at hz
  simp only [upZero3, Bool.and_eq_true] at h
  rw [hres]
  rcases hz with rfl | hz | hz
  · simp
  · rw [eq_zero_of_isMonoZ h.1 hz, mul_zero]
  · rw [eq_zero_of_isMonoZ h.2 hz, mul_zero]


/-- **`solveRest3`'s `notElementary` on a residue-free input** (M1's `notElem_upper` on K1). -/
theorem notElem_of_incons3 {inp : AlgInput} (hS : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hz : upZero3 inp = true) (lam : List (List ℚ)) (hl : (gcertOf3S (red inp)).lin = .incons lam)
    (R : AlgReal inp Ck L) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  set J := red inp with hJ
  have hSJ : kumSqf J.C = true := hS
  have hdJ : J.den ≠ 0 := hd
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS
  rw [← gVal_red_of hT R (R.deg3 hS)]
  set R' := R.toRed
  rw [M1.elementary_iff_upper3 hSJ hdJ Ck L R', ← gVal_toUpper3 hSJ R']
  intro he
  have hres : ∀ p : DPlace Ck L, p.res R'.toUpper.gVal = 0 := by
    intro p
    rw [gVal_toUpper3 hSJ R']
    exact upZero3_res hS hd hz R' p
  obtain ⟨v, hv⟩ := (M1.elementary_iff_of_residueFree3 (inp := upper J) hSJ Ck L R'.toUpper hres).1 he
  rw [gVal_toUpper3 hSJ R'] at hv
  obtain ⟨cs, hcs⟩ := (M1.linOf_iff₀3S hSJ hdJ Ck L R').2 ⟨v, hv⟩
  have hcs' : (gcertOf3S J).lin = .sol cs := hcs
  rw [hl] at hcs'
  cases hcs'

theorem solveRest3_notElem_zero {inp : AlgInput} (hS : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hz : upZero3 inp = true) (extra : List (PQ × List (PQ × AElt)))
    (h : solveRest3 inp (red inp) extra = .notElementary) (R : AlgReal inp Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal :=
  let ⟨lam, hl⟩ := solveRest3_notElem_incons h
  notElem_of_incons3 hS hd hz lam hl R

/-- `solveRest3` never refuses. -/
lemma solveRest3_ne_refused {inp J : AlgInput} {extra : List (PQ × List (PQ × AElt))} (why : AlgRefuse) :
    solveRest3 inp J extra ≠ .refused why := by
  unfold solveRest3
  split <;> simp

/-- **The residue-free path is sound** (`upZero3` holds: `integrateK1` answers by `solveRest3`). -/
theorem integrateK1_zero_holds (J : AlgInput) (hk : kumSqf J.C = true) (hd : J.den ≠ 0)
    (hz : upZero3 (red J) = true) (R : AlgReal J Ck L) : (integrateK1 J).Holds R := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  have hkJ : kumSqf (red J).C = true := hk
  have hdJ : (red J).den ≠ 0 := hd
  rw [integrateK1_eq_V2]
  unfold integrateK1V2
  rw [dif_pos hk, if_neg hd, if_pos hz]
  rcases h : solveRest3 J (red J) [] with a | _ | w
  · obtain ⟨hv, l, hl, hlb, hlr, hg⟩ := solveRest3_holds hkJ hdJ [] a h R.toRed
    rw [List.append_nil] at hl
    refine ⟨hl ▸ hlb, hv, hl ▸ hlr, ?_⟩
    rw [hl, ← gVal_red_of hT R (R.deg3 hk)]
    exact hg
  · exact solveRest3_notElem_zero hk hd (by rw [← upZero3_red]; exact hz) [] h R
  · trivial

/-- **The residue-free path is total:** with `upZero3`, `integrateK1` does not refuse. -/
theorem integrateK1_zero_total (J : AlgInput) (hk : kumSqf J.C = true) (hd : J.den ≠ 0)
    (hz : upZero3 (red J) = true) (why : AlgRefuse) : integrateK1 J ≠ .refused why := by
  rw [integrateK1_eq_V2]
  unfold integrateK1V2
  rw [dif_pos hk, if_neg hd, if_pos hz]
  exact solveRest3_ne_refused why

end Risch.AlgC.M3

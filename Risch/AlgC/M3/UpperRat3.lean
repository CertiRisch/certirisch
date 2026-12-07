import Risch.AlgC.M3.RunK1
import Risch.AlgC.M3.PathZero3
import Risch.AlgC.M3.ResDivSpec3
import Risch.AlgC.M3.TragerSuper3
import Risch.AlgC.M3.ResRational3
import Risch.AlgC.M3.Torsion3
import Risch.AlgC.M2.RB.RatUpper

/-!
# ADR 0060 S6b: BodyV3's upper-part tests (§11az)

BodyV3 routes on the upper part's residues only (`upZero3`, `upRational3`), as milestone 2 routes. The `y`-free
part's residues never route: `ratPart2` carries them on every path.

* `upZero3_res`: with `upZero3`, the upper part `g − g₀` is residue-free (`res_root3`);
* `upRational3_res`: with `upRational3`, its residues are rational;
* `S1K_upper3`: then `upper J` (for `J = red inp`) is in `S1K` (milestone 2's `S1_upper` on K1, with `R∞`), reduces
  to itself, and has `J`'s residue divisor (`resDivOf3_upper`);
* `S1KU J`: the rational path's class (`S2K`, upper residues rational, `J` reduced), and the bridges
  `resDiv_spec3U` (M3-K1-resDiv_spec read through `upper J`) and `trager_super3U` (`trager_super_of` with the upper
  part's rationality), which replace `S1K J` in S6a's rational-path proofs.
-/

namespace Risch.AlgC.M3

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.AlgC.M2 Polynomial

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-- **With `upRational3`, the upper part's residues are rational.** -/
theorem upRational3_res {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (h : upRational3 inp = true) (R : AlgReal (red inp) Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - g0Val R) ∈ Set.range (algebraMap ℚ Ck) := by
  have hkJ : kumSqf (red inp).C = true := hk
  have hdJ : (red inp).den ≠ 0 := hd
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := M2.kumSqf_shape hk hT
  obtain ⟨e, z, -, hres, hz⟩ := res_root3 hkJ hdJ (length_red inp) R p
  rw [red_red] at hz
  simp only [upRational3, Bool.and_eq_true] at h
  rw [hres]
  have hzQ : z ∈ Set.range (algebraMap ℚ Ck) := by
    rcases hz with rfl | hz | hz
    · exact ⟨0, map_zero _⟩
    · have hP0 : resPoly (upper (red inp)) ≠ 0 := resPoly_upper_ne_zero3 (Ck := Ck) (J := red inp) hk hd hT
      refine (factorQ_linear_iff (Ck := Ck) _ hP0).1 h.1 z ?_
      have htp : tp (resPoly (upper (red inp))) ≠ 0 := fun h0 =>
        hP0 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero htp), Polynomial.IsRoot, Polynomial.eval_map]
      exact hz
    · have hg1 : 1 ≤ Nat.gcd inp.C.n T.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
      haveI : NeZero ((Nat.gcd inp.C.n T.natDegree : ℕ) : Ck) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck (Nat.gcd inp.C.n T.natDegree)
      obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Ck T.leadingCoeff) hg1
      obtain ⟨hP0, -⟩ := rInf_roots hT hg1 hζ u₀ hu₀
      refine (factorQ_linear_iff (Ck := Ck) _ hP0).1 h.2 z ?_
      have htp : tp (rInf (upper (red inp))) ≠ 0 := fun h0 =>
        hP0 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero htp), Polynomial.IsRoot, Polynomial.eval_map]
      exact hz
  obtain ⟨q, rfl⟩ := hzQ
  exact ⟨(e : ℚ) * q, by simp⟩

/-- `upper (red inp)` reduces to itself. -/
lemma red_upper_red3 (inp : AlgInput) (hk : kumSqf inp.C = true) :
    red (upper (red inp)) = upper (red inp) := by
  unfold red
  congr 1
  refine yreduce_of_length _ _ _ ?_
  have hl : (red inp).num.length = inp.C.n := by simp [red, yreduce]
  simp only [upper, List.length_cons, List.length_drop]
  show (red inp).num.length - 1 + 1 = inp.C.n
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  have hn2 := two_le_n_of_superF hT
  omega

lemma length_upper_red3 (inp : AlgInput) (hk : kumSqf inp.C = true) :
    (upper (red inp)).num.length ≤ (upper (red inp)).C.n := by
  have h1 := length_red inp
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  have hn2 := two_le_n_of_superF hT
  have h2 : (upper (red inp)).num.length = (red inp).num.length - 1 + 1 := by
    simp only [upper, List.length_cons, List.length_drop]
  have h3 : (upper (red inp)).C.n = (red inp).C.n := rfl
  have h4 : (red inp).C.n = inp.C.n := rfl
  omega

/-- `upper (red inp)` has `red inp`'s residue divisor (both read only the upper part). -/
lemma resDivOf3_upper (F : FactorDeliverable) (inp : AlgInput) (hk : kumSqf inp.C = true) :
    resDivOf3 F (upper (red inp)) = resDivOf3 F (red inp) := by
  have hb : betaInf3 (upper (red inp)) = betaInf3 (red inp) := by
    unfold betaInf3
    rw [red_upper_red3 inp hk, red_red, M1.upper_upper]
    rfl
  unfold resDivOf3 resInfQ3
  rw [M1.gOf_upper, hb]
  rfl

/-- **`upper (red inp)` is in `S1K`** when the upper residues are rational (milestone 2's `S1_upper` on K1). -/
theorem S1K_upper3 (inp : AlgInput) (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hU : upRational3 inp = true) : S1K (upper (red inp)) := by
  refine ⟨⟨hk, hd⟩, fun Ck L _ _ _ _ _ _ _ R p => ?_⟩
  let RJ : AlgReal (red inp) Ck L := ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩
  have e1 : R.gVal = RJ.toUpper.gVal := rfl
  have hkJ : kumSqf (red inp).C = true := hk
  rw [e1, gVal_toUpper3 hkJ RJ]
  exact upRational3_res hk hd hU RJ p

/-- **The rational path's class:** a reduced K1 input with nonzero denominator whose upper residues are rational. -/
def S1KU (J : AlgInput) : Prop := S2K J ∧ upRational3 J = true ∧ red J = J

/-- **M3-K1-resDiv_spec's conclusions under `S1KU`**, read through `upper J` (in `S1K` by `S1K_upper3`). -/
theorem resDiv_spec3U (F : FactorDeliverable) {J : AlgInput} (hS : S1KU J)
    [Fact (Irreducible J.C.toPolyK)] :
    1 ≤ (resDivOf3 F J).1 ∧ checkSuppP3 J.C (resDivOf3 F J).2.1 = true ∧
    checkMults (resDivOf3 F J).2.1 (resDivOf3 F J).2.2 = true ∧
    Risch.G5.degW (resDivOf3 F J).2.1 (resDivOf3 F J).2.2 = 0 ∧
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) (p : DPlace Ck L) (P : Place J.C)
      (k : ℕ), DOver R p P k →
      ((resDivOf3 F J).1 : Ck) * p.res (R.gVal - g0Val R) =
        (k : Ck) * (wdivFun J.C (resDivOf3 F J).2.1 (resDivOf3 F J).2.2 P : Ck) := by
  obtain ⟨⟨hk, hd⟩, hU, hJ⟩ := hS
  have hS1 : S1K (upper J) := by have := S1K_upper3 J hk hd hU; rwa [hJ] at this
  have hlenU : (upper J).num.length ≤ (upper J).C.n := by have := length_upper_red3 J hk; rwa [hJ] at this
  have hdivU : resDivOf3 F (upper J) = resDivOf3 F J := by have := resDivOf3_upper F J hk; rwa [hJ] at this
  haveI : Fact (Irreducible (upper J).C.toPolyK) := ‹Fact (Irreducible J.C.toPolyK)›
  obtain ⟨h1, h2, h3, h4, h5⟩ := resDiv_spec3 F hS1 hlenU
  rw [hdivU] at h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, h4, fun Ck L _ _ _ _ _ _ _ R p P k hP => ?_⟩
  let RU : AlgReal (upper J) Ck L := ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩
  have e1 : RU.gVal = R.gVal - g0Val R := gVal_toUpper3 hk R
  have e0 : g0Val RU = 0 := by
    simp only [g0Val, upper, List.getD_cons_zero]
    show vxHom RU 0 / RU.vx J.den = 0
    rw [map_zero, zero_div]
  have e : RU.gVal - g0Val RU = R.gVal - g0Val R := by rw [e0, sub_zero, e1]
  rw [← e]
  exact h5 Ck L RU p P k hP

/-- On a reduced input, `R.toRed`'s upper part is `R`'s. -/
lemma toRed_upper_eq {J : AlgInput} (hk : kumSqf J.C = true) (hJ : red J = J) (R : AlgReal J Ck L) :
    R.toRed.gVal - g0Val R.toRed = R.gVal - g0Val R := by
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  have en : (red J).num = J.num := congrArg AlgInput.num hJ
  have ed : (red J).den = J.den := congrArg AlgInput.den hJ
  have hg0 : g0Val R.toRed = g0Val R := by
    simp only [g0Val, en, ed]
    rfl
  rw [gVal_red_of hT R (R.deg3 hk), hg0]

/-- **Trager's lemma under `S1KU`**: `trager_super_of` with the upper part's rational residues. -/
theorem trager_super3U {J : AlgInput} (hS : S1KU J)
    (R : AlgReal J Ck L) (hel : Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res (R.gVal - g0Val R) := by
  obtain ⟨⟨hk, hd⟩, hU, hJ⟩ := hS
  refine trager_super_of Ck L R (fun p => ?_) hel
  have := upRational3_res (inp := J) hk hd hU R.toRed p
  rwa [toRed_upper_eq hk hJ R] at this

end Risch.AlgC.M3

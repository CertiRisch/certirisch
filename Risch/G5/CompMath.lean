import Risch.G5.CompAux
import Risch.G5.CompPlace
import Risch.G5.CompRed
import Risch.G5.RiemDAp
import Risch.G5.RiemLinSub
import Risch.G5.RiemReduced

/-!
# G5c milestone 4 (C5a-1, C5a-2; ADR 0038 amendment F): F-S2's mathematics (steps 2–4)

`nontorsion_red`: at a good prime with `x_A` integral and `y_A` a unit, if `D` (of degree `0`) has
no principal multiple and `N·D̄ ∼ 0` on `C̄` (E-S5), then with `v_A` the place of `A` there are `E`,
`d`, `a` with
* `E ≥ 0` zero at `v_A` and at infinity, `1 ≤ d ≤ g`, `N·D = E − d·v_A + (a)` (E-S2, Hess's maximal
  `r = −d`; degrees on the pullback; `L(E − A) = 0` gives `E(A) = 0`, and with Riemann `d ≤ g`);
* `red E = d·Ā` (F-S1 on `red E ∼ d·Ā`: D-S3e, E-S5 and `LinEqK` subtraction).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **F-S2, steps 2–4.** -/
theorem nontorsion_red (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hp5 : goodRed5 p C.n f gw = true)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (xA yA : ℚ)
    (hon : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true) (hy : pUnit p yA = true)
    (hLs : ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM C.n f xA yA d) d = true)
    (D₀ : Divisor C) (hdeg₀ : degK (redDiv (p := p) C f D₀) = 0) (N : ℕ)
    (hNlin : LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
      (N • redDiv (p := p) C f D₀) 0)
    (hnt : ∀ a : FF C, ¬ PrincipalRel C (N • D₀) 0 a) :
    ∃ (vA : HeightOneSpectrum (OC C)) (E : Divisor C) (d : ℕ) (a : FF C),
      1 ≤ d ∧ d ≤ supGenus C.n f.natDegree ∧
      OverPl (p := p) C f (.inl vA) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) ∧
      0 ≤ E ∧ E (.inl vA) = 0 ∧ (∀ w, E (.inr w) = 0) ∧
      PrincipalRel C (N • D₀) (E - (d : ℤ) • Finsupp.single (.inl vA : Place C) 1) a ∧
      redDiv (p := p) C f E = (d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1 := by
  classical
  have hn2 : 2 ≤ C.n := two_le_n_of_superF hf
  obtain ⟨hmod, -, -, -, -, -⟩ := goodRed5_unpack hp5
  obtain ⟨vA, hvA⟩ := exists_ratPlace (p := p) C hf gw hgw xA yA hon
  set A : Place C := .inl vA with hAdef
  obtain ⟨E, r, a, ⟨hE0, hL0⟩, hprin⟩ := exists_reduced C f hf gw hgw hgcd A (N • D₀)
  -- `A` has one point
  have hptsA : degK (ptsK (p := p) C f A) = 1 := by
    rw [degK_ptsK_eq C hf gw hgw]
    have : {P | OverPl (p := p) C f A P} = {some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => overPl_rat_eq C hf gw hgw vA xA yA hvA P h, fun h => h ▸ hvA⟩
    rw [this, Set.ncard_singleton]; rfl
  -- `deg E = −r`
  have hdegE : degK (redDiv (p := p) C f E) = -r := by
    have h1 := degK_liftDiv_eq_of_principal (p := p) C hf gw hgw hgcd _ _ a hprin
    rw [← natCast_zsmul, liftDiv_zsmul, liftDiv_add, liftDiv_zsmul, liftDiv_single, degK_zsmul,
      degK_add, degK_zsmul, hptsA, degK_liftDiv_eq_redDiv C hf gw hgw, hdeg₀,
      degK_liftDiv_eq_redDiv C hf gw hgw] at h1
    linarith
  have hredE0 : 0 ≤ redDiv (p := p) C f E := redDiv_nonneg C E hE0
  -- `d = −r ≥ 1`
  have hd1 : 1 ≤ -r := by
    by_contra hlt
    have hr0 : -r = 0 := le_antisymm (by omega) (hdegE ▸ degK_nonneg _ hredE0)
    have hE : E = 0 := eq_zero_of_degK_redDiv C hf gw hgw E hE0 (by rw [hdegE, hr0])
    have hr : r = 0 := by omega
    apply hnt a
    rw [hE, hr, zero_smul, add_zero] at hprin
    exact hprin
  set d : ℕ := (-r).toNat with hddef
  have hdd : (d : ℤ) = -r := Int.toNat_of_nonneg (by omega)
  have hd1' : 1 ≤ d := by omega
  -- `E(A) = 0` (`L(E − A) = 0`)
  have hEA : E A = 0 := by
    by_contra hne
    have hpos : 1 ≤ E A := by have := hE0 A; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
    have hmem : (1 : FF C) ∈ LSpace C (E - Finsupp.single A 1) := by
      intro q
      rw [Place.val_one, WithZero.one_le_exp_iff]
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · rw [← h]; omega
      · have := hE0 q; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
    rw [hL0] at hmem
    exact one_ne_zero hmem
  -- `d ≤ g` (Riemann on `E − A`)
  have hdg : d ≤ supGenus C.n f.natDegree := by
    by_contra hgt
    push Not at hgt
    set X := E - Finsupp.single A 1 with hX
    have hnK : (C.n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsep : ((CPolynomial.toPoly f).map (algebraMap ℚ 𝕂)).Separable :=
      Polynomial.Separable.map ⟨_, _, bezout_toPoly hgw⟩
    have hgcd' : Nat.gcd C.n (CPolynomial.toPoly f).natDegree = 1 := by
      rw [← CPolynomial.natDegree_toPoly]; exact hgcd
    obtain ⟨q₀, hq₀, hpole⟩ := exists_clear_poles (K := 𝕂) C.n (by omega) (CPolynomial.toPoly f)
      (liftDiv (p := p) C f X) (fun ξ η h => (liftDiv_alg C hf gw hgw X ξ η h).1)
    obtain ⟨r', v, hv, hmem, hr'⟩ := riemann_core (K := 𝕂) (k := ℚ) C.n hn2 hnK
      (CPolynomial.toPoly f) hsep hgcd' (liftDiv (p := p) C f X) (liftDiv_ratK C hf gw hgw X)
      (fun P h => liftDiv_onCurve C hf gw hgw X P h) q₀ hq₀ (fun ξ η _ => hpole ξ η)
    have hdegX : degK (liftDiv (p := p) C f X) = d - 1 := by
      rw [hX, liftDiv_sub, liftDiv_single, degK_sub', hptsA, degK_liftDiv_eq_redDiv C hf gw hgw,
        hdegE, hdd]
    have hg : ((C.n - 1) * ((CPolynomial.toPoly f).natDegree - 1) / 2 : ℕ) =
        supGenus C.n f.natDegree := by
      rw [supGenus, CPolynomial.natDegree_toPoly]
    rw [hdegX, hg] at hr'
    have hr1 : 1 ≤ r' := by omega
    obtain ⟨z, hz0, hz⟩ := exists_mem_LSpace (p := p) C hf gw hgw hgcd X q₀ hq₀ (v ⟨0, hr1⟩)
      (hv.ne_zero _) (hmem _)
    rw [hL0] at hz
    exact hz0 hz
  -- `red E ∼ d·Ā`
  have hl1 := linEqK_redDiv (p := p) C f hf gw hp5 hgcd _ _ a hprin
  rw [redDiv_nsmul, redDiv_add, redDiv_zsmul, redDiv_single C f hf gw hgw A xA yA hvA hx] at hl1
  obtain ⟨a₀, ha₀, ha₀2⟩ := exists_simple_root_red hp5 hgcd
  have hF0 : redPoly (p := p) (CPolynomial.toPoly f) ≠ 0 := by
    intro h0; exact ha₀2 (by rw [h0]; exact dvd_zero _)
  have hnk : (C.n : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  obtain ⟨b, q, hpq⟩ := linEqK_sub C.n hnk _ hF0 a₀ ha₀ ha₀2 hNlin hl1
  have hlinE : LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (redDiv (p := p) C f E)
      ((d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1) := by
    refine ⟨b, q, ?_⟩
    have : redDiv (p := p) C f E - (d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1 =
        N • redDiv (p := p) C f D₀ - N • redDiv (p := p) C f D₀ - (0 - (redDiv (p := p) C f E +
          r • Finsupp.single (some (Risch.JacK.rd (algebraMap ℚ 𝕂 xA),
            Risch.JacK.rd (algebraMap ℚ 𝕂 yA))) 1)) := by
      rw [hdd, neg_smul, sub_neg_eq_add]
      simp [ptBar]
    rw [this]; exact hpq
  obtain ⟨L, hL⟩ := hLs d hd1' hdg
  have hfs1 := eq_dA_of_linEq C.n f gw hp5 hgcd xA yA hon hx hy d hd1' L hL _ hredE0 hlinE
  -- `E` is zero at infinity
  have hEinf : ∀ w, E (.inr w) = 0 := by
    intro w
    by_contra hne
    have := redPt_eq_of_redDiv C hf gw hgw E hE0 d _ hfs1 (.inr w) hne none trivial
    simp [redPt, ptBar] at this
  refine ⟨vA, E, d, a, hd1', hdg, hvA, hE0, hEA, hEinf, ?_, hfs1⟩
  have : E - (d : ℤ) • Finsupp.single (.inl vA : Place C) 1 = E + r • Finsupp.single A 1 := by
    rw [hdd, neg_smul, sub_neg_eq_add]
  rw [this]; exact hprin

end Risch.G5

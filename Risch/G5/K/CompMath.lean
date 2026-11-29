import Risch.G5.K.CompDeg
import Risch.G5.K.CompRed
import Risch.G5.K.CompPlace
import Risch.G5.K.RiemDAp
import Risch.G5.K.RiemReduced
import Risch.G5.RiemLinSub

/-!
# ADR 0058 part A S2: F-S2's reduction steps over `K` (G5 `CompMath`'s `nontorsion_red`)

`main`'s `nontorsion_red` (F-S2, steps 2–4; one of M1-S12ᵇ's G5 roots, ADR 0058 §4) with the readings through
`σ₀ : K →+* ℚ_[R.p]` at a good service prime `R` (`R.Realizes σ₀`), for `K` algebraic over `ℚ` (`hK`: K0-E2
`exists_reducedK`'s hypothesis, as signed). Riemann's bound is `riemann_core` at `k := σ(K) ⊆ 𝕂`, as in
K0-E2's proof (K0-H16 `liftDiv_ratKK`, K0-H17 `liftDiv_algK`). `main`'s `linEqK_sub` (over any field) is
reused from `Risch.G5.RiemLinSub`. **Deviation, flagged** (as `RiemDAp`): that module reaches `ℚ` modules whose
proofs are wrappers; this leaf imports it (no cycle).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (R : DegOnePrime K) [hpR : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

local notation "𝕂" => PadicAlgCl R.p

/-- **F-S2, steps 2–4, over `K`.** -/
theorem nontorsion_redσ (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hp5 : goodRed5K R C.n f gw = true)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (xA yA : K)
    (hon : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pIntK R xA = true) (hy : pUnitK R yA = true)
    (hLs : ∀ d, 1 ≤ d → d ≤ G5.supGenus C.n f.natDegree →
      ∃ L, leftInvPK R L (taylorMK C.n f xA yA d) d = true)
    (D₀ : Risch.GC.K.Divisor C) (hdeg₀ : G5.degK (redDivσ σ₀ C f D₀) = 0) (N : ℕ)
    (hNlin : G5.LinEqK C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f))
      (N • redDivσ σ₀ C f D₀) 0)
    (hnt : ∀ a : FF C, ¬ Risch.GC.K.PrincipalRel C (N • D₀) 0 a) :
    ∃ (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (E : Risch.GC.K.Divisor C) (d : ℕ) (a : FF C),
      1 ≤ d ∧ d ≤ G5.supGenus C.n f.natDegree ∧
      OverPlσ (embσ σ₀) C f (.inl vA) (some (embσ σ₀ xA, embσ σ₀ yA)) ∧
      0 ≤ E ∧ E (.inl vA) = 0 ∧ (∀ w, E (.inr w) = 0) ∧
      Risch.GC.K.PrincipalRel C (N • D₀) (E - (d : ℤ) • Finsupp.single (.inl vA : Risch.GC.K.Place C) 1) a ∧
      redDivσ σ₀ C f E = (d : ℤ) • Finsupp.single (ptBarσ σ₀ xA yA) 1 := by
  classical
  set σ : K →+* 𝕂 := embσ σ₀ with hσ
  have hn2 : 2 ≤ C.n := two_le_n_of_superFK hf
  obtain ⟨hmod, -, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hx' : ‖σ₀ xA‖ ≤ 1 := (hR.isInt_iff _).1 hx
  obtain ⟨vA, hvA⟩ := exists_ratPlaceσ C hf gw hgw σ xA yA hon
  set A : Risch.GC.K.Place C := .inl vA with hAdef
  obtain ⟨E, r, a, ⟨hE0, hL0⟩, hprin⟩ := exists_reducedK hK C f hf gw.s gw.t hgw hgcd A (N • D₀)
  have hptsA : G5.degK (ptsKσ σ C f A) = 1 := by
    rw [degK_ptsK_eq σ₀ C hf gw hgw]
    have : {P | OverPlσ σ C f A P} = {some (σ xA, σ yA)} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => overPl_rat_eqσ C hf gw hgw σ vA xA yA hvA P h, fun h => h ▸ hvA⟩
    rw [this, Set.ncard_singleton]; rfl
  have hdegE : G5.degK (redDivσ σ₀ C f E) = -r := by
    have h1 := degK_liftDiv_eq_of_principal σ₀ C hf gw hgw hgcd _ _ a hprin
    rw [← natCast_zsmul, liftDiv_zsmulσ, liftDiv_addσ, liftDiv_zsmulσ, liftDiv_singleσ, G5.degK_zsmul,
      G5.degK_add, G5.degK_zsmul, hptsA, degK_liftDiv_eq_redDiv σ₀ C hf gw hgw, hdeg₀,
      degK_liftDiv_eq_redDiv σ₀ C hf gw hgw] at h1
    linarith
  have hredE0 : 0 ≤ redDivσ σ₀ C f E := redDiv_nonneg σ₀ C E hE0
  have hd1 : 1 ≤ -r := by
    by_contra hlt
    have hr0 : -r = 0 := le_antisymm (by omega) (hdegE ▸ Finset.sum_nonneg fun P _ => hredE0 P)
    have hE : E = 0 := eq_zero_of_degK_redDiv σ₀ C hf gw hgw E hE0 (by rw [hdegE, hr0])
    have hr : r = 0 := by omega
    apply hnt a
    rw [hE, hr, zero_smul, add_zero] at hprin
    exact hprin
  set d : ℕ := (-r).toNat with hddef
  have hdd : (d : ℤ) = -r := Int.toNat_of_nonneg (by omega)
  have hd1' : 1 ≤ d := by omega
  have hEA : E A = 0 := by
    by_contra hne
    have hpos : 1 ≤ E A := by have := hE0 A; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
    have hmem : (1 : FF C) ∈ Risch.GC.K.LSpace C (E - Finsupp.single A 1) := by
      intro q
      rw [Place.val_one'K, WithZero.one_le_exp_iff]
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · rw [← h]; omega
      · have := hE0 q; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
    rw [hL0] at hmem
    exact one_ne_zero hmem
  -- `d ≤ g` (Riemann on `E − A`, over `k := σ(K)`)
  have hdg : d ≤ G5.supGenus C.n f.natDegree := by
    by_contra hgt
    push Not at hgt
    set X := E - Finsupp.single A 1 with hX
    have hnK : (C.n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    set Fk : σ.fieldRange[X] := (CPolynomial.toPoly f).map σ.rangeRestrictField with hFk
    have hFk𝕂 : Fk.map (algebraMap σ.fieldRange 𝕂) = toKKσ σ (CPolynomial.toPoly f) := by
      rw [hFk, Polynomial.map_map, toKKσ]; rfl
    have hsep : (Fk.map (algebraMap σ.fieldRange 𝕂)).Separable := by
      rw [hFk𝕂, toKKσ]
      exact Polynomial.Separable.map ⟨_, _, bezout_toPolyK hgw⟩
    have hgcd' : Nat.gcd C.n Fk.natDegree = 1 := by
      rw [hFk, natDegree_map, ← CPolynomial.natDegree_toPoly]; exact hgcd
    obtain ⟨q₀, hq₀, hpole⟩ := G5.exists_clear_poles (K := 𝕂) C.n (by omega) Fk
      (liftDivK σ C f X) (fun ξ η h => (liftDiv_algK σ C hf gw hgw X ξ η h).1)
    obtain ⟨r', v, hv, hmem, hr'⟩ := G5.riemann_core (K := 𝕂) (k := σ.fieldRange) C.n hn2 hnK
      Fk hsep hgcd' (liftDivK σ C f X) (liftDiv_ratKK σ C hf gw hgw X)
      (fun P h => by rw [hFk𝕂]; exact liftDiv_onCurveσ C hf gw hgw σ X P h) q₀ hq₀
      (fun ξ η _ => hpole ξ η)
    have hdegX : G5.degK (liftDivK σ C f X) = d - 1 := by
      rw [hX, liftDiv_sub σ₀, liftDiv_singleσ, degK_sub', hptsA, degK_liftDiv_eq_redDiv σ₀ C hf gw hgw,
        hdegE, hdd]
    have hg : ((C.n - 1) * (Fk.natDegree - 1) / 2 : ℕ) = G5.supGenus C.n f.natDegree := by
      rw [G5.supGenus, hFk, natDegree_map, CPolynomial.natDegree_toPoly]
    rw [hdegX, hg] at hr'
    have hr1 : 1 ≤ r' := by omega
    obtain ⟨z, hz0, hz⟩ := exists_mem_LSpaceσ C hf gw hgw hgcd σ X q₀ hq₀ (v ⟨0, hr1⟩)
      (hv.ne_zero _) (hmem _)
    rw [hL0] at hz
    exact hz0 hz
  -- `red E ∼ d·Ā`
  have hl1 := linEqK_redDivσ R hR C f hf gw hp5 hgcd _ _ a hprin
  rw [redDiv_nsmulσ, redDivσ_add, redDiv_zsmulσ, redDiv_singleσ σ₀ C f hf gw hgw A xA yA hvA hx'] at hl1
  obtain ⟨a₀, ha₀, ha₀2⟩ := exists_simple_root_redσ R hR hp5 hgcd
  have hF0 : redPolyσ σ₀ (CPolynomial.toPoly f) ≠ 0 := by
    intro h0; exact ha₀2 (by rw [h0]; exact dvd_zero _)
  have hnk : (C.n : 𝓀[𝕂]) ≠ 0 := G5.natCast_ne_zero_res C.n hmod
  obtain ⟨b, q, hpq⟩ := G5.linEqK_sub C.n hnk _ hF0 a₀ ha₀ ha₀2 hNlin hl1
  have hlinE : G5.LinEqK C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (redDivσ σ₀ C f E)
      ((d : ℤ) • Finsupp.single (ptBarσ σ₀ xA yA) 1) := by
    refine ⟨b, q, ?_⟩
    have : redDivσ σ₀ C f E - (d : ℤ) • Finsupp.single (ptBarσ σ₀ xA yA) 1 =
        N • redDivσ σ₀ C f D₀ - N • redDivσ σ₀ C f D₀ - (0 - (redDivσ σ₀ C f E +
          r • Finsupp.single (some (Risch.JacK.rd (embσ σ₀ xA), Risch.JacK.rd (embσ σ₀ yA))) 1)) := by
      rw [hdd, neg_smul, sub_neg_eq_add]
      simp [ptBarσ, embσ]
    rw [this]; exact hpq
  obtain ⟨L, hL⟩ := hLs d hd1' hdg
  have hfs1 := eq_dA_of_linEqσ R hR C.n f gw hp5 hgcd xA yA hon hx hy d hd1' L hL _ hredE0 hlinE
  have hEinf : ∀ w, E (.inr w) = 0 := by
    intro w
    by_contra hne
    have := redPt_eq_of_redDiv σ₀ C hf gw hgw E hE0 d _ hfs1 (.inr w) hne none trivial
    simp [G5.redPt, ptBarσ] at this
  refine ⟨vA, E, d, a, hd1', hdg, hvA, hE0, hEA, hEinf, ?_, hfs1⟩
  have : E - (d : ℤ) • Finsupp.single (.inl vA : Risch.GC.K.Place C) 1 = E + r • Finsupp.single A 1 := by
    rw [hdd, neg_smul, sub_neg_eq_add]
  rw [this]; exact hprin

end Risch.G5.K

import Risch.AlgC.M3.NonTors3a
import Risch.AlgC.M3.RiemDA3
import Risch.AlgC.M3.Reduced3

/-!
# ADR 0060 stage S4: F-S2's reduction steps on the K1 model (`nontorsion_redσ3`'s core)

Milestone 2's `nontorsion_redσ` on `PtK3`, with no `gcd`: reduced representatives `exists_reducedK3`,
Riemann's inequality `riemann_core3` (genus `kumGenus`), D-S3e `linEqK_redDivσ3_core`, linear equivalence
subtracting on `PtK3` (`linEqK3_sub`, a simple root of `F̄` from `deg f ≥ 1`), F-S1 `eq_dA_of_linEqσ3`, and the
degree helpers of `NonTors3a`. The points over a place at infinity are `.inr u`, which reduce to points at
infinity, never to `ptBarσ3` (affine): so `E` has no part at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued Risch.AlgC.M3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (R : DegOnePrime K) [hpR : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

local notation "𝕂" => PadicAlgCl R.p

/-- **`f̄` has a simple root** at a good service prime, for `deg f ≥ 1` (milestone 2's
`exists_simple_root_redσ` read `gcd = 1` only for `deg f ≥ 1`). -/
theorem exists_simple_root_redσ3 {n : ℕ} {f : Poly K} {gw : GoodWK K}
    (h : goodRed5K R n f gw = true) (hdeg : 1 ≤ f.natDegree) :
    ∃ a : 𝓀[𝕂], X - C a ∣ redPolyσ σ₀ (CPolynomial.toPoly f) ∧
      ¬ (X - C a) ^ 2 ∣ redPolyσ σ₀ (CPolynomial.toPoly f) := by
  obtain ⟨hmod, hf, hs, ht, hlc, hb⟩ := goodRed5_unpackK R h
  have hfi := qInt_toPolyσ R hR f hf
  have hsi := qInt_toPolyσ R hR gw.s hs
  have hti := qInt_toPolyσ R hR gw.t ht
  have hB := congrArg (redPolyσ σ₀) (bezout_toPolyK hb)
  rw [redPoly_addσ (qInt_mulσ hsi hfi) (qInt_mulσ hti (qInt_derivativeσ hfi)), redPoly_mulσ hsi hfi,
    redPoly_mulσ hti (qInt_derivativeσ hfi), redPoly_derivativeσ hfi, redPoly_oneσ] at hB
  refine G5.exists_simple_root _ _ _ hB ?_
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have := natDegree_redPoly_geσ R hR _ hlc'
  rw [← CPolynomial.natDegree_toPoly] at this
  omega

/-- **F-S2, steps 2–4, on the K1 model** (`nontorsion_redσ3`'s core). -/
theorem nontorsion_redσ3_core (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hdeg : 1 ≤ f.natDegree)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hp5 : goodRed5K R C.n f gw = true)
    (xA yA : K)
    (hon : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pIntK R xA = true) (hy : pUnitK R yA = true)
    (hLs : ∀ d, 1 ≤ d → d ≤ Risch.AlgC.M3.kumGenus C.n f.natDegree →
      ∃ L, leftInvPK R L (taylorMK C.n f xA yA d) d = true)
    (D₀ : Risch.GC.K.Divisor C) (hdeg₀ : degK3 (redDivσ3 σ₀ C f D₀) = 0) (N : ℕ)
    (hNlin : LinEqK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f))
      (N • redDivσ3 σ₀ C f D₀) 0)
    (hnt : ∀ a : FF C, ¬ Risch.GC.K.PrincipalRel C (N • D₀) 0 a) :
    ∃ (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (E : Risch.GC.K.Divisor C) (d : ℕ) (a : FF C),
      1 ≤ d ∧ d ≤ Risch.AlgC.M3.kumGenus C.n f.natDegree ∧
      OverPlσ3 (embσ σ₀) C f (.inl vA) (.inl (embσ σ₀ xA, embσ σ₀ yA)) ∧
      0 ≤ E ∧ E (.inl vA) = 0 ∧ (∀ w, E (.inr w) = 0) ∧
      Risch.GC.K.PrincipalRel C (N • D₀) (E - (d : ℤ) • Finsupp.single (.inl vA : Risch.GC.K.Place C) 1) a ∧
      redDivσ3 σ₀ C f E = (d : ℤ) • Finsupp.single (ptBarσ3 σ₀ xA yA) 1 := by
  classical
  set σ : K →+* 𝕂 := embσ σ₀ with hσ
  have hn2 : 2 ≤ C.n := two_le_n_of_superFK hf
  obtain ⟨hmod, -, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hx' : ‖σ₀ xA‖ ≤ 1 := (hR.isInt_iff _).1 hx
  obtain ⟨vA, hvA⟩ := exists_ratPlaceσ3 C hf gw hgw σ xA yA hon
  set A : Risch.GC.K.Place C := .inl vA with hAdef
  obtain ⟨E, r, a, ⟨hE0, hL0⟩, hprin⟩ := exists_reducedK3 hK C f hf gw.s gw.t hgw A (N • D₀)
  have hptsA : degK3 (ptsKσ3 σ C f A) = 1 := by
    rw [degK3_ptsK_eq σ₀ C hf gw hgw]
    have : {P | OverPlσ3 σ C f A P} = {.inl (σ xA, σ yA)} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => overPl_rat_eqσ3 C hf gw hgw σ vA xA yA hvA P h, fun h => h ▸ hvA⟩
    rw [this, Set.ncard_singleton]; rfl
  have hdegE : degK3 (redDivσ3 σ₀ C f E) = -r := by
    have h1 := degK3_liftDiv_eq_of_principal σ₀ C hf gw hgw _ _ a hprin
    rw [← natCast_zsmul, liftDivσ3_zsmul, liftDivσ3_add, liftDivσ3_zsmul, liftDivσ3_single, degK3_zsmul,
      degK3_add, degK3_zsmul, hptsA, degK3_liftDiv_eq_redDiv σ₀ C hf gw hgw, hdeg₀,
      degK3_liftDiv_eq_redDiv σ₀ C hf gw hgw] at h1
    linarith
  have hredE0 : 0 ≤ redDivσ3 σ₀ C f E := redDivσ3_nonneg σ₀ C E hE0
  have hd1 : 1 ≤ -r := by
    by_contra hlt
    have hr0 : -r = 0 := le_antisymm (by omega) (hdegE ▸ Finset.sum_nonneg fun P _ => hredE0 P)
    have hE : E = 0 := eq_zero_of_degK3_redDiv σ₀ C hf gw hgw E hE0 (by rw [hdegE, hr0])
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
  have hdg : d ≤ Risch.AlgC.M3.kumGenus C.n f.natDegree := by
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
    obtain ⟨q₀, hq₀, hpole⟩ := exists_clear_poles3 (L := 𝕂) C.n (by omega) Fk
      (liftDivσ3 σ C f X) (fun ξ η h => (liftDivσ3_alg C hf gw hgw σ X ξ η h).1)
    obtain ⟨r', v, hv, hmem, hr'⟩ := Risch.G5.riemann_core3 (K := 𝕂) (k := σ.fieldRange) C.n hn2 hnK
      Fk hsep (liftDivσ3 σ C f X) (liftDivσ3_ratK3 C σ X)
      (fun P h => by rw [hFk𝕂]; exact liftDivσ3_onCurve C σ X P h) q₀ hq₀
      (fun ξ η _ => hpole ξ η)
    have hdegX : degK3 (liftDivσ3 σ C f X) = d - 1 := by
      rw [hX, liftDivσ3_sub σ₀, liftDivσ3_single, degK3_sub', hptsA, degK3_liftDiv_eq_redDiv σ₀ C hf gw hgw,
        hdegE, hdd]
    have hg : Risch.AlgC.M3.kumGenus C.n Fk.natDegree = Risch.AlgC.M3.kumGenus C.n f.natDegree := by
      rw [hFk, natDegree_map, CPolynomial.natDegree_toPoly]
    rw [hdegX, hg] at hr'
    have hr1 : 1 ≤ r' := by omega
    obtain ⟨z, hz0, hz⟩ := exists_mem_LSpaceσ3 C hf gw hgw σ X q₀ hq₀ (v ⟨0, hr1⟩)
      (hv.ne_zero _) (hmem _)
    rw [hL0] at hz
    exact hz0 hz
  -- `red E ∼ d·Ā`
  have hl1 := linEqK_redDivσ3_core R hR C f hf hdeg gw hp5 _ _ a hprin
  rw [redDivσ3_nsmul, redDivσ3_add, redDivσ3_zsmul, redDiv_singleσ3 σ₀ C hf gw hgw vA xA yA hvA hx'] at hl1
  obtain ⟨a₀, ha₀, ha₀2⟩ := exists_simple_root_redσ3 R hR hp5 hdeg
  have hF0 : redPolyσ σ₀ (CPolynomial.toPoly f) ≠ 0 := by
    intro h0; exact ha₀2 (by rw [h0]; exact dvd_zero _)
  have hnk : (C.n : 𝓀[𝕂]) ≠ 0 := G5.natCast_ne_zero_res C.n hmod
  obtain ⟨b, q, hpq⟩ := linEqK3_sub C.n hn2 hnk _ hF0 a₀ ha₀ ha₀2 hNlin hl1
  have hlinE : LinEqK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (redDivσ3 σ₀ C f E)
      ((d : ℤ) • Finsupp.single (ptBarσ3 σ₀ xA yA) 1) := by
    refine ⟨b, q, ?_⟩
    have : redDivσ3 σ₀ C f E - (d : ℤ) • Finsupp.single (ptBarσ3 σ₀ xA yA) 1 =
        N • redDivσ3 σ₀ C f D₀ - N • redDivσ3 σ₀ C f D₀ - (0 - (redDivσ3 σ₀ C f E +
          r • Finsupp.single (ptBarσ3 σ₀ xA yA) 1)) := by
      rw [hdd, neg_smul, sub_neg_eq_add, sub_self, sub_sub_cancel]
    rw [this]; exact hpq
  obtain ⟨L, hL⟩ := hLs d hd1' hdg
  have hfs1 := eq_dA_of_linEqσ3 R hR C.n f gw hp5 xA yA hon hx hy d hd1' L hL _ hredE0 hlinE
  have hEinf : ∀ w, E (.inr w) = 0 := by
    intro w
    by_contra hne
    obtain ⟨P, hP⟩ := exists_overPlσ3 C hf gw hgw σ (.inr w)
    have := redPt3_eq_of_redDiv σ₀ C hf gw hgw E hE0 d _ hfs1 (.inr w) hne P hP
    rcases P with x | u
    · exact absurd hP (by simp [OverPlσ3])
    · simp [redPt3, ptBarσ3] at this
  refine ⟨vA, E, d, a, hd1', hdg, hvA, hE0, hEA, hEinf, ?_, hfs1⟩
  have : E - (d : ℤ) • Finsupp.single (.inl vA : Risch.GC.K.Place C) 1 = E + r • Finsupp.single A 1 := by
    rw [hdd, neg_smul, sub_neg_eq_add]
  rw [this]; exact hprin

end Risch.G5.K

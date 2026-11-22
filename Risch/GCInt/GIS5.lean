import Risch.GCInt.Descent

/-!
# ADR 0032 GI-S5 (GI4), the bound

`antideriv_bound`: an antiderivative `v` of `r` is a `Ck`-combination of `{xⁱ vⱼ}`. Steps: `v` has
`ord ≥ -D∞` at every family place (A, B); polynomial coordinates `Hπ(x)ᴺ v = Σ Pₖ(x) bₖ` (C); a
`ℚ`-basis `γ` of the `Pₖ`'s coefficients gives `v = Σ γ_s z_s`, `z_s ∈ FF C` (E); each `z_s` lies in
ADR 0029's `L(D∞)` over `ℚ` (F), hence in the `ℚ`-span of `{xⁱ vⱼ}` (D-S4, `L_basis`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- `xⁱ vⱼ` in GI's form is ADR 0029's `basisL`. -/
lemma GReal.eVal_wElt [Fact (Irreducible inp.C.toPolyK)] (c : GCert) (j : Fin inp.C.n) (i : ℕ) :
    R.eVal c.B (wElt inp.C.n c.s c.lc (j, i)) =
      R.toFF (xF inp.C ^ i * vElem inp.C c.B c.s c.lc j) := by
  rw [← R.toFF_val, val_eq_vecL, wElt, vElem]
  simp only
  rw [vecL_xpow, ← aeval_xF, map_pow, aeval_X, div_eq_mul_inv, mul_assoc]

lemma Hπ_ne_zero [Fact (Irreducible inp.C.toPolyK)] {c : GCert} (hc : checkCurveG inp c = true) :
    Hπ c.s.fins ≠ 0 := by
  have hs := checkCurveG_supp hc
  obtain ⟨hB, -, hfib, -, -, -⟩ := checkSupp_spec inp.C hs
  rw [Hπ, Ne, List.prod_eq_zero_iff]
  intro h0
  obtain ⟨fw, hfw, h⟩ := List.mem_map.1 h0
  exact toPoly_pi_ne_zero (checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (hfib fw hfw) h

/-- **Step E: a `ℚ`-decomposition.** -/
theorem GReal.Q_decomp [Fact (Irreducible inp.C.toPolyK)] (c : GCert) (hc : checkCurveG inp c = true)
    {v : L} {N : ℕ} {P : Fin inp.C.n → Ck[X]}
    (hP : aeval R.x (Hπ c.s.fins ^ N) * v = ∑ k, aeval R.x (P k) * R.bL c.B k) :
    ∃ (m : ℕ) (γ : Fin m → Ck) (num : Fin m → OC inp.C), LinearIndependent ℚ γ ∧
      v = ∑ s, algebraMap Ck L (γ s) *
        R.toFF ((num s).1 / algebraMap (Polynomial ℚ) (FF inp.C) (Hπ c.s.fins ^ N)) := by
  classical
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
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
    ∑ k, algebraMap (Polynomial ℚ) (FF inp.C) (Pq k s) * bE inp.C c.B k
  have hint : ∀ s, IsIntegral (Polynomial ℚ) (numF s) := fun s =>
    (integralClosure (Polynomial ℚ) (FF inp.C)).sum_mem fun k _ =>
      (integralClosure (Polynomial ℚ) (FF inp.C)).mul_mem (Subalgebra.algebraMap_mem _ _)
        (bE_isIntegral hmax k)
  refine ⟨fun s => ⟨numF s, hint s⟩, hγ, ?_⟩
  have hH : aeval R.x (Hπ c.s.fins ^ N) ≠ 0 := R.aeval_x_ne_zero (pow_ne_zero _ (Hπ_ne_zero hc))
  apply mul_left_cancel₀ hH
  rw [hP]
  have hterm : ∀ s, aeval R.x (Hπ c.s.fins ^ N) * (algebraMap Ck L (bW s : Ck) *
      R.toFF (numF s / algebraMap (Polynomial ℚ) (FF inp.C) (Hπ c.s.fins ^ N))) =
      ∑ k, algebraMap Ck L (bW s : Ck) * aeval R.x (Pq k s) * R.bL c.B k := fun s => by
    rw [map_div₀, R.toFF_algebraMap_poly]
    simp only [numF, map_sum, map_mul, R.toFF_algebraMap_poly, R.toFF_bE]
    field_simp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.mul_sum]
  simp only [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [haev, Finset.sum_mul]

/-- **GI-S5 (GI4), the bound.** An antiderivative of `r` lies in `Ck + span_Ck {xⁱ vⱼ}`, the span of
ADR 0029's certified basis of `L(D∞)` for the `D∞` the run computes. -/
theorem antideriv_bound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (mD : Mults) (hD : dInf inp.C c = some mD) (hl : checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc = true)
    (v : L) (hv : v′ = R.eVal c.B c.hw.r) :
    ∃ (a : Ck) (cs : ℕ × ℕ → Ck), v = algebraMap Ck L a +
      ((gIdx inp.C.n c.lc).map fun ji => algebraMap Ck L (cs ji) * R.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum := by
  classical
  letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hvN : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ v) := fun p hx => R.NN_v_finite c hc hh hn hv p hx
  obtain ⟨N, P, hP⟩ := R.poly_coords c hc v hvN
  obtain ⟨m, γ, num, hγ, hvz⟩ := R.Q_decomp c hc hP
  have sp := checkL_spec inp.C c.B c.mc c.Bi c.mci c.s mD c.lc hl
  obtain ⟨Dv, hDf, hL, -⟩ := L_basis inp.C c.B c.mc c.Bi c.mci c.s mD c.lc hl
  set z : Fin m → FF inp.C := fun s => (num s).1 / algebraMap (Polynomial ℚ) (FF inp.C) (Hπ c.s.fins ^ N)
  have hz := R.z_mem_LSpace c hc hh hn hD sp.mults Dv hDf hv γ hγ z hvz num N (fun s => rfl)
  have hspan : ∀ s, ∃ f : LIdx inp.C c.lc → ℚ, ∑ ji, f ji • basisL inp.C c.B c.s c.lc ji = z s := fun s =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (by
      have := hz s; rw [hL] at this; exact this)
  choose f hf using hspan
  set cs : ℕ × ℕ → Ck := fun ji =>
    if h : ji.1 < inp.C.n ∧ ji.2 < (c.lc.d.getD ji.1 0 + 1).toNat then
      ∑ s, (f s ⟨⟨ji.1, h.1⟩, ⟨ji.2, h.2⟩⟩ : Ck) * γ s else 0
  refine ⟨0, cs, ?_⟩
  rw [map_zero, zero_add]
  -- the right side as a sum over `LIdx`
  have hrhs : ((gIdx inp.C.n c.lc).map fun ji =>
      algebraMap Ck L (cs ji) * R.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum =
      ∑ ji : LIdx inp.C c.lc, algebraMap Ck L (∑ s, (f s ji : Ck) * γ s) *
        R.toFF (basisL inp.C c.B c.s c.lc ji) := by
    rw [gIdx, List.map_flatMap, list_sum_flatMap_range, ← Fin.sum_univ_eq_sum_range,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.map_map, GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, cs, dif_pos (And.intro j.2 i.2)]
    rw [R.eVal_wElt c j i]
    rfl
  rw [hrhs, hvz]
  simp only [z] at hf
  simp only [← hf, map_sum, map_zsmul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ji _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast, map_mul, map_ratCast]
  ring

end Risch.GCInt

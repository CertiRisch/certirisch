import Risch.G5.Kprime5
import Risch.G5.Run
import Risch.G5.RouteBDefs

/-!
# ADR 0038 G5-S3, S5, S6: soundness

* **S3** `checkK5_sound`: `prin_sound` gives `m·D′ = X + (a)` on `s′` (`D′` the padded `D`); if
  `k·D = (b)`, then `k·X = (bᵐ/aᵏ)`, contradicting S1 (`kprime5`) with `N = k`.
* **S5** `checkK5_checkTor5`: S3 and S4.
* **S6** `rischG5_sound`: S7 (`rischG5_src`), S3, S4.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

lemma placeVal_mul (P : Place C) (a b : FF C) :
    Place.val C P (a * b) = Place.val C P a * Place.val C P b := by
  cases P with
  | inl v => exact map_mul (v.valuation (FF C)) a b
  | inr w => exact map_mul (vInf C w) a b

lemma placeVal_pow (P : Place C) (a : FF C) (k : ℕ) :
    Place.val C P (a ^ k) = Place.val C P a ^ k := by
  cases P with
  | inl v => exact map_pow (v.valuation (FF C)) a k
  | inr w => exact map_pow (vInf C w) a k

lemma placeVal_inv (P : Place C) (a : FF C) : Place.val C P a⁻¹ = (Place.val C P a)⁻¹ := by
  cases P with
  | inl v => exact map_inv₀ (v.valuation (FF C)) a
  | inr w => exact map_inv₀ (vInf C w) a

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- **G5-S3 (soundness of the non-torsion certificate).** -/
theorem checkK5_sound_of (c : KCert5)
    (hs' : SuppFacts inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext))
    (h : checkK5Rest inp c = true) : PessTorsion inp.C inp.s inp.D := by
  classical
  have hdr := checkK5Rest_discRank inp c h
  unfold checkK5Rest at h
  rcases hfC : superF inp.C with _ | f
  · rw [hfC] at h; exact absurd h (by simp)
  rw [hfC] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hold, hm⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hprin⟩, -⟩ := h
  set s' := extS (repS inp.s c.rep) c.ext
  set X := xMults c.E c.A (degE s' c.E)
  have hsupp' := hs'
  have hs := checkSupp_of_repOld_of inp.C inp.B inp.mc inp.Bi inp.mci inp.s c.rep c.ext hold hsupp'
  have hrs := checkSupp_of_extS_of inp.C inp.B inp.mc inp.Bi inp.mci _ c.ext hsupp'
  have hlen : inp.D.fin.length = (repS inp.s c.rep).fins.length := by
    have hm' := hprin
    simp only [checkPrinRest, Bool.and_eq_true] at hm'
    exact len_of_checkMults_ext (repS inp.s c.rep) c.ext inp.D c.m hm'.1.1.1.1.1.1.1.1
  obtain ⟨D', E', hD', hE', hrel⟩ := prin_sound_of inp.C inp.B inp.mc inp.Bi inp.mci _ _ _ _ hsupp' hprin
  rintro ⟨k, hk, Ek, bb, hEk, hb⟩
  refine kprime5_of inp c hsupp' hdr k hk ⟨k • E', bb ^ c.m * (aElem inp.C inp.B s' c.pc ^ k)⁻¹, ?_, ?_, ?_⟩
  · funext P; simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, hE']; rfl
  · exact mul_ne_zero (pow_ne_zero _ hb.1) (inv_ne_zero (pow_ne_zero _ hrel.1))
  · intro P
    rw [placeVal_mul, placeVal_pow, placeVal_inv, placeVal_pow, hb.2 P, hrel.2 P]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul,
      hEk, zero_sub]
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    congr 1
    have hDP : D' P = (c.m : ℤ) * wdivFun inp.C inp.s inp.D P := by
      rw [hD', wdivFun_scaleM, wdivFun_extD inp.C (repS inp.s c.rep) c.ext inp.D hlen,
        wdivFun_repS_of inp.B inp.mc inp.Bi inp.mci inp.s c.rep inp.D hs hrs]
    rw [hDP, hE']
    simp only [nsmul_eq_mul]
    ring

theorem checkK5_sound (c : KCert5) (h : checkK5 inp c = true) : PessTorsion inp.C inp.s inp.D := by
  have h' := h
  rw [checkK5_eq_rest, Bool.and_eq_true] at h'
  exact checkK5_sound_of inp c (checkSupp_facts _ h'.1) h'.2

/-- **G5-S5 (consistency).** The two certificates exclude each other on the same `D`. -/
theorem checkK5_checkTor5 (c : KCert5) (t : TCert5) :
    ¬ (checkK5 inp c = true ∧ checkTor5 inp t = true) := by
  rintro ⟨hc, ht⟩
  have hm : 1 ≤ t.m := by
    unfold checkTor5 at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.2
  exact checkK5_sound inp c hc ⟨t.m, hm, checkTor5_sound inp t ht⟩

/-- **G5-S6 (the run's soundness).** Every answer holds, for every producer and all bounds. -/
theorem rischG5_sound (prod : Prod5) (b : Bounds5) : (rischG5 prod inp b).Holds inp := by
  obtain ⟨hnt, ht, -, -⟩ := rischG5_src inp prod b
  cases hr : rischG5 prod inp b with
  | nonTorsion c =>
    obtain ⟨-, p, -, -, -, hc, -⟩ := hnt c hr
    exact checkK5_sound inp c hc
  | torsion t =>
    obtain ⟨-, p, -, -, htc, -⟩ := ht t hr
    exact checkTor5_sound inp t htc
  | refused r => trivial

end Risch.G5

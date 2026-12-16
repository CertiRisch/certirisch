import Risch.GC.C5c.RedL4b

/-!
# ADR 0065 C5c-4, L4 (part c): the tube element `ε̃ = Σ ε̃ᵢ·wᵢ`

For `TubeAt` data at `(wA, ξ, a, ε)` and `d ≥ 1`, with `s = x − ξ`:
* `ε̃² − ε̃ ∈ s^d·O` (`epsO_idem`);
* `y·ε̃ ≡ y(A)·ε̃ (mod s)` for every `y = Σ cᵢwᵢ` (`epsO_value`);
* `ε̃(A) = 1`, so `ε̃ − 1 ∈ wA` (`epsO_sub_one_mem`), and `v_wA(1 − ε̃) ≤ v_wA(s)^d` (`val_one_sub_epsO`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F]

/-- **L4's tube data** (internal, §19.26): `ε = Σ εᵢ(s)·wᵢ` is an idempotent of `O ⊗ F⟦s⟧` (the table at `ξ + s`) whose
constant term is a nonzero fibre idempotent on which `wᵢ` acts as `aᵢ`, and `x − ξ`, `wᵢ − aᵢ ∈ wA`. -/
structure TubeAt (D : Curve F) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]
    (B : OrderBasis F) (mc : MaxCert F) (wA : HeightOneSpectrum (K.OC D)) (ξ : F) (a : Fin D.n → F)
    (ε : Fin D.n → PowerSeries F) : Prop where
  x_mem : algebraMap F[X] (K.OC D) (X - C ξ) ∈ wA.asIdeal
  w_mem : ∀ (i : Fin D.n) (z : K.OC D), (z : FF D) = B.elemR D i - algebraMap F (FF D) (a i) → z ∈ wA.asIdeal
  idem : ∀ k : Fin D.n, ∑ i : Fin D.n, ∑ j : Fin D.n, ε i * ε j * shiftPS ξ (tp (m3 mc i j k)) = ε k
  ne_zero : ∃ i, PowerSeries.constantCoeff (ε i) ≠ 0
  rank_one : ∀ i k : Fin D.n, ∑ j : Fin D.n, (tp (m3 mc i j k)).eval ξ * PowerSeries.constantCoeff (ε j) =
    a i * PowerSeries.constantCoeff (ε k)

variable {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]
  {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

lemma epsT_eval (ξ : F) {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (ε : Fin n → PowerSeries F) (i : Fin n) :
    (epsT ξ d ε i).eval ξ = PowerSeries.constantCoeff (ε i) := by
  rw [epsT, taylor_eval, add_neg_cancel, ← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc,
    if_pos (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `ε̃² − ε̃ ∈ s^d·O`. -/
lemma epsO_idem (hf : KR.BasisFacts D B mc) (ξ : F) (d : ℕ) (ε : Fin D.n → PowerSeries F)
    (hid : ∀ k : Fin D.n, ∑ i : Fin D.n, ∑ j : Fin D.n, ε i * ε j * shiftPS ξ (tp (m3 mc i j k)) = ε k) :
    ∃ q : Fin D.n → F[X], LamG D B (epsT ξ d ε) * LamG D B (epsT ξ d ε) - LamG D B (epsT ξ d ε) =
      algebraMap F[X] (FF D) ((X - C ξ) ^ d) * LamG D B q := by
  choose q hq using fun k => epsT_idem ξ d (fun i j k => tp (m3 mc i j k)) ε hid k
  refine ⟨q, ?_⟩
  rw [LamG_mul hf, ← LamG_sub, ← LamG_smul]
  congr 1
  funext k
  exact hq k

/-- `y·ε̃ ≡ y(A)·ε̃ (mod s)`. -/
lemma epsO_value (hf : KR.BasisFacts D B mc) (ξ : F) {d : ℕ} (hd : 1 ≤ d) (a : Fin D.n → F)
    (ε : Fin D.n → PowerSeries F)
    (hrk : ∀ i k : Fin D.n, ∑ j : Fin D.n, (tp (m3 mc i j k)).eval ξ * PowerSeries.constantCoeff (ε j) =
      a i * PowerSeries.constantCoeff (ε k))
    (c : Fin D.n → F[X]) :
    ∃ q : Fin D.n → F[X], LamG D B c * LamG D B (epsT ξ d ε) -
      algebraMap F[X] (FF D) (C (∑ i, (c i).eval ξ * a i)) * LamG D B (epsT ξ d ε) =
      algebraMap F[X] (FF D) (X - C ξ) * LamG D B q := by
  classical
  have hroot : ∀ k, (tabG D mc c (epsT ξ d ε) k - C (∑ i, (c i).eval ξ * a i) * epsT ξ d ε k).IsRoot ξ := fun k => by
    simp only [Polynomial.IsRoot, tabG, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finset_sum,
      Polynomial.eval_C, epsT_eval ξ hd]
    rw [sub_eq_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← hrk i k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  choose q hq using fun k => Polynomial.dvd_iff_isRoot.2 (hroot k)
  refine ⟨q, ?_⟩
  rw [LamG_mul hf, ← LamG_smul, ← LamG_sub, ← LamG_smul]
  congr 1
  funext k
  exact hq k

/-- `ε̃(A) = 1`. -/
lemma epsA_eq_one (hf : KR.BasisFacts D B mc) (ξ : F) {d : ℕ} (hd : 1 ≤ d) (a : Fin D.n → F)
    (ε : Fin D.n → PowerSeries F)
    (hid : ∀ k : Fin D.n, ∑ i : Fin D.n, ∑ j : Fin D.n, ε i * ε j * shiftPS ξ (tp (m3 mc i j k)) = ε k)
    (hrk : ∀ i k : Fin D.n, ∑ j : Fin D.n, (tp (m3 mc i j k)).eval ξ * PowerSeries.constantCoeff (ε j) =
      a i * PowerSeries.constantCoeff (ε k))
    (hne : ∃ i, PowerSeries.constantCoeff (ε i) ≠ 0) :
    ∑ i, (epsT ξ d ε i).eval ξ * a i = 1 := by
  classical
  set e := epsT ξ d ε
  set eA := ∑ i, (e i).eval ξ * a i
  obtain ⟨q1, hq1⟩ := epsO_value hf ξ hd a ε hrk e
  obtain ⟨q2, hq2⟩ := epsO_idem hf ξ d ε hid
  have hdiff : LamG D B (fun k => C (1 - eA) * e k) =
      LamG D B (fun k => (X - C ξ) * (q1 k - (X - C ξ) ^ (d - 1) * q2 k)) := by
    have hpow : (X - C ξ : F[X]) ^ d = (X - C ξ) * (X - C ξ) ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [LamG_smul, LamG_smul]
    have h3 : LamG D B (fun k => q1 k - (X - C ξ) ^ (d - 1) * q2 k) = LamG D B q1 -
        algebraMap F[X] (FF D) ((X - C ξ) ^ (d - 1)) * LamG D B q2 := by
      rw [show (fun k => q1 k - (X - C ξ) ^ (d - 1) * q2 k) = q1 - fun k => (X - C ξ) ^ (d - 1) * q2 k from rfl,
        LamG_sub, LamG_smul]
    rw [h3, mul_sub, ← hq1, ← mul_assoc, ← map_mul, ← hpow, ← hq2, map_sub, map_one]
    simp only [e, eA, map_sub, map_one]
    ring
  have hco := LamG_inj hf hdiff
  obtain ⟨k, hk⟩ := hne
  have := congrArg (fun p => Polynomial.eval ξ (p k)) hco
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul]
    at this
  rw [show (e k).eval ξ = PowerSeries.constantCoeff (ε k) from epsT_eval ξ hd ε k] at this
  have h1 : 1 - eA = 0 := (mul_eq_zero.1 this).resolve_right hk
  exact (sub_eq_zero.1 h1).symm

set_option synthInstance.maxHeartbeats 200000 in
/-- `ε̃ − 1 ∈ wA`. -/
lemma epsO_sub_one_mem (hA : AC.checkAccept D B mc Bi mci δ = true) {wA : HeightOneSpectrum (K.OC D)} {ξ : F}
    {a : Fin D.n → F} {ε : Fin D.n → PowerSeries F} (hT : TubeAt D B mc wA ξ a ε) {d : ℕ} (hd : 1 ≤ d)
    (z : K.OC D) (hz : (z : FF D) = LamG D B (epsT ξ d ε) - 1) : z ∈ wA.asIdeal := by
  have hf := KR.checkMaxAt_basis (by
    have := accept_checkMax hA; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  refine LamG_sub_value_mem hA wA ξ a hT.x_mem hT.w_mem (epsT ξ d ε) z ?_
  rw [hz, epsA_eq_one hf ξ hd a ε hT.idem hT.rank_one hT.ne_zero, map_one, map_one]

/-- `v_wA(1 − ε̃) ≤ v_wA(x − ξ)^d`. -/
lemma val_one_sub_epsO (hA : AC.checkAccept D B mc Bi mci δ = true) {wA : HeightOneSpectrum (K.OC D)} {ξ : F}
    {a : Fin D.n → F} {ε : Fin D.n → PowerSeries F} (hT : TubeAt D B mc wA ξ a ε) {d : ℕ} (hd : 1 ≤ d) :
    wA.valuation (FF D) (1 - LamG D B (epsT ξ d ε)) ≤
      wA.valuation (FF D) (algebraMap F[X] (FF D) (X - C ξ)) ^ d := by
  have hf := KR.checkMaxAt_basis (by
    have := accept_checkMax hA; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  set e := LamG D B (epsT ξ d ε)
  obtain ⟨eO, heO⟩ : ∃ eO : K.OC D, (eO : FF D) = e := ⟨⟨e, LamG_isIntegral hA _⟩, rfl⟩
  obtain ⟨tO, htO⟩ : ∃ tO : K.OC D, (tO : FF D) = e - 1 := ⟨eO - 1, by rw [AddSubgroupClass.coe_sub, heO]; rfl⟩
  have ht : tO ∈ wA.asIdeal := epsO_sub_one_mem hA hT hd tO htO
  have heA : eO ∉ wA.asIdeal := fun h => wA.isPrime.ne_top (by
    rw [Ideal.eq_top_iff_one]
    have : (1 : K.OC D) = eO - tO := Subtype.ext (by
      rw [AddSubgroupClass.coe_sub, heO, htO]; simp)
    rw [this]; exact wA.asIdeal.sub_mem h ht)
  have hve : wA.valuation (FF D) e = 1 := by
    rw [← heO]
    exact (HeightOneSpectrum.valuation_of_algebraMap (K := FF D) wA eO).trans (wA.intValuation_eq_one_iff.2 heA)
  obtain ⟨q2, hq2⟩ := epsO_idem hf ξ d ε hT.idem
  obtain ⟨yO, hyO⟩ : ∃ yO : K.OC D, (yO : FF D) = LamG D B q2 := ⟨⟨_, LamG_isIntegral hA q2⟩, rfl⟩
  have hvy : wA.valuation (FF D) (LamG D B q2) ≤ 1 := by
    rw [← hyO]; exact wA.valuation_le_one yO
  have hprod : (1 - e) * e = -(algebraMap F[X] (FF D) ((X - C ξ) ^ d) * LamG D B q2) := by
    rw [← hq2]; ring
  have h1 := congrArg (wA.valuation (FF D)) hprod
  rw [map_mul, hve, mul_one, Valuation.map_neg, map_mul, map_pow, map_pow] at h1
  rw [h1]
  calc wA.valuation (FF D) (algebraMap F[X] (FF D) (X - C ξ)) ^ d * wA.valuation (FF D) (LamG D B q2)
      ≤ wA.valuation (FF D) (algebraMap F[X] (FF D) (X - C ξ)) ^ d * 1 := by gcongr
    _ = _ := mul_one _

end Risch.GC.C5c

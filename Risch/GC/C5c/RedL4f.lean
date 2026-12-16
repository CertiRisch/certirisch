import Risch.GC.C5c.RedL4e

/-!
# ADR 0065 C5c-4, L4 (part f): the Taylor identity and F-S1 at a rank-one tube (`eq_dA_of_rank`)
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F]

lemma coeff_mul_trunc_of_lt {d t : ℕ} (ht : t < d) (f e : PowerSeries F) :
    PowerSeries.coeff t (f * (PowerSeries.trunc d e : PowerSeries F)) = PowerSeries.coeff t (f * e) := by
  have h := PowerSeries.trunc_trunc_mul (n := d) e f
  have h2 := congrArg (fun p : F[X] => p.coeff t) h
  simp only [PowerSeries.coeff_trunc, if_pos ht] at h2
  rw [mul_comm, h2, mul_comm]

/-- **The Taylor identity.** If `b ≡ λ·ε̃ (mod (x − ξ)^d)` and `deg(xᵃ·b) < d − 1`, then
`Σ_{k<d} [sᵏ]((ξ + s)ᵃ·ε)·[s^{d−1−k}] λ(ξ + s) = 0`. -/
lemma taylor_identity (ξ : F) {d : ℕ} (hd : 1 ≤ d) (a : ℕ) (b lam c : F[X]) (ε : PowerSeries F)
    (hb : b - lam * taylor (-ξ) (PowerSeries.trunc d ε) = (X - C ξ) ^ d * c)
    (hdeg : (X ^ a * b).natDegree < d - 1 ∨ b = 0) :
    ∑ k : Fin d, PowerSeries.coeff (k : ℕ) ((PowerSeries.C ξ + PowerSeries.X) ^ a * ε) *
      (taylor ξ lam).coeff (d - 1 - k) = 0 := by
  classical
  -- `taylor ξ (xᵃ·b)` has no `s^{d−1}` term
  have hL : (taylor ξ (X ^ a * b)).coeff (d - 1) = 0 := by
    rcases hdeg with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact h)
    · rw [h, mul_zero, map_zero, Polynomial.coeff_zero]
  have hb' : X ^ a * b = X ^ a * lam * taylor (-ξ) (PowerSeries.trunc d ε) + X ^ a * ((X - C ξ) ^ d * c) := by
    rw [← hb]; ring
  have hT : taylor ξ (X ^ a * b) = (X + C ξ) ^ a * taylor ξ lam * (PowerSeries.trunc d ε) +
      (X + C ξ) ^ a * (X ^ d * taylor ξ c) := by
    rw [hb', ← taylorAlgHom_apply, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_sub,
      taylorAlgHom_apply, taylorAlgHom_apply, taylorAlgHom_apply, taylorAlgHom_apply, taylorAlgHom_apply,
      taylor_X, taylor_C, add_sub_cancel_right, taylor_taylor, add_neg_cancel, taylor_zero]
  have h2 : ((X + C ξ) ^ a * (X ^ d * taylor ξ c)).coeff (d - 1) = 0 := by
    rw [mul_left_comm, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  rw [hT, Polynomial.coeff_add, h2, add_zero] at hL
  -- as a power series coefficient
  have hPS : PowerSeries.coeff (d - 1) (((PowerSeries.C ξ + PowerSeries.X) ^ a * ε) *
      ((taylor ξ lam : F[X]) : PowerSeries F)) = 0 := by
    have hc : ((((X + C ξ) ^ a * taylor ξ lam * PowerSeries.trunc d ε : F[X])) : PowerSeries F) =
        (((X + C ξ) ^ a : F[X]) : PowerSeries F) * ((taylor ξ lam : F[X]) : PowerSeries F) *
          (PowerSeries.trunc d ε : PowerSeries F) := by push_cast; rfl
    have h1 := congrArg (PowerSeries.coeff (d - 1)) hc
    rw [Polynomial.coeff_coe, hL, coeff_mul_trunc_of_lt (by omega)] at h1
    have hA : (((X + C ξ) ^ a : F[X]) : PowerSeries F) = (PowerSeries.C ξ + PowerSeries.X) ^ a := by
      push_cast; rw [add_comm]
    rw [hA] at h1
    have hcomm : (PowerSeries.C ξ + PowerSeries.X) ^ a * ε * ((taylor ξ lam : F[X]) : PowerSeries F) =
        (PowerSeries.C ξ + PowerSeries.X) ^ a * ((taylor ξ lam : F[X]) : PowerSeries F) * ε := by ring
    rw [hcomm]; exact h1.symm
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hd] at hPS
  rw [← hPS, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_coe]

section Main

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F]
  {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]
  {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- **L4 (`eq_dA_of_rank`).** F-S1 at a rank-one tube, in any characteristic: if the matrix
`M_{(i,a),k} = [sᵏ] (ξ + s)ᵃ·εᵢ(s)` (`(i, a) ∈ holoIdxC`, `k < d`) has trivial kernel, every `E ≥ 0` with
`E ∼ d·A` is `d·A`. -/
theorem eq_dA_of_rank (hA : AC.checkAccept D B mc Bi mci δ = true)
    (wA : HeightOneSpectrum (K.OC D)) (ξ : F) (a : Fin D.n → F) (ε : Fin D.n → PowerSeries F)
    (hT : TubeAt D B mc wA ξ a ε) (d : ℕ)
    (hrank : ∀ c : Fin d → F, (∀ ia ∈ holoIdxC D.n δ, ∀ hi : ia.1 < D.n,
      ∑ k : Fin d, PowerSeries.coeff (k : ℕ) ((PowerSeries.C ξ + PowerSeries.X) ^ ia.2 * ε ⟨ia.1, hi⟩) * c k = 0) →
      c = 0)
    (E : K.Divisor D) (hE0 : 0 ≤ E) (φ : FF D) (hφ : K.PrincipalRel D E ((d : ℤ) • Finsupp.single (.inl wA) 1) φ) :
    E = (d : ℤ) • Finsupp.single (.inl wA) 1 := by
  classical
  have hdiv : divOf D φ hφ.1 = E - (d : ℤ) • Finsupp.single (.inl wA) 1 := divOf_of_principalRel hφ
  -- it suffices that `φ` has no finite poles
  suffices hint : ∀ v : HeightOneSpectrum (K.OC D), v.valuation (FF D) φ ≤ 1 by
    have hnn : 0 ≤ divOf D φ hφ.1 := fun P => by
      have hv : K.Place.val D P φ ≤ 1 := by
        rcases P with v | w
        · exact hint v
        · exact phi_val_off hE0 hφ (.inr w) (by simp)
      rw [val_divOf hφ.1, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    have h0 := eq_zero_of_deg_eq_zero hnn (deg_divOf hA hφ.1)
    rw [hdiv] at h0
    exact sub_eq_zero.1 h0
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    intro v
    have := W_val_le_one hT.x_mem hE0 hφ v
    simpa using this
  have hf := KR.checkMaxAt_basis (by
    have := accept_checkMax hA; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  obtain ⟨e, he⟩ : ∃ e, e = LamG D B (epsT ξ d ε) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = algebraMap F[X] (FF D) ((X - C ξ) ^ d) * φ := ⟨_, rfl⟩
  have hWint : IsIntegral F[X] W := by rw [hW]; exact isIntegral_of_val_le_one (W_val_le_one hT.x_mem hE0 hφ)
  obtain ⟨b, hbW, hbdeg⟩ := LSpace_xInf_coords hA d (W_mem_LSpace hT.x_mem hE0 hφ)
  rw [← hW] at hbW
  obtain ⟨lam, hlam⟩ := exists_lambda hA hT hd d le_rfl ⟨W, hWint⟩
  rw [← he] at hlam
  have h1 := W_one_sub_epsO hE0 hφ hA hT hd
  rw [← he, ← hW] at h1
  have hsum : InS D ξ d (W - algebraMap F[X] (FF D) lam * e) := by
    have := InS_add h1 hlam
    have heq : W * (1 - e) + ((⟨W, hWint⟩ : K.OC D) * e - algebraMap F[X] (FF D) lam * e) =
        W - algebraMap F[X] (FF D) lam * e := by
      change W * (1 - e) + (W * e - algebraMap F[X] (FF D) lam * e) = _
      ring
    rwa [heq] at this
  obtain ⟨y, hy⟩ := hsum
  obtain ⟨c, hc⟩ := exists_LamG hA y.2
  have hWL : W = LamG D B b := hbW.trans (by rw [LamG]; exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _)
  have hco : ∀ i, b i - lam * epsT ξ d ε i = (X - C ξ) ^ d * c i := by
    have h2 : LamG D B (fun i => b i - lam * epsT ξ d ε i) = LamG D B (fun i => (X - C ξ) ^ d * c i) := by
      rw [show (fun i => b i - lam * epsT ξ d ε i) = b - (fun i => lam * epsT ξ d ε i) from rfl, LamG_sub,
        LamG_smul, LamG_smul, hc, ← hWL, ← he, ← hy]
    exact fun i => congrFun (LamG_inj hf h2) i
  -- the rank condition kills `λ` mod `(x − ξ)^d`
  set v : Fin d → F := fun k => (taylor ξ lam).coeff (d - 1 - k)
  have hv0 : v = 0 := hrank v fun ia hia hi => by
    obtain ⟨-, -, ha⟩ := mem_holoIdxC hia
    refine taylor_identity ξ hd ia.2 (b ⟨ia.1, hi⟩) lam (c ⟨ia.1, hi⟩) (ε ⟨ia.1, hi⟩) (hco _) ?_
    by_cases hb0 : b ⟨ia.1, hi⟩ = 0
    · exact Or.inr hb0
    · left
      have hbd := hbdeg ⟨ia.1, hi⟩ hb0
      have ha' : (ia.2 : ℤ) + 2 ≤ δ.getD ia.1 0 := by
        have := Int.lt_toNat.1 ha; omega
      have hle := Polynomial.natDegree_mul_le (p := X ^ ia.2) (q := b ⟨ia.1, hi⟩)
      rw [Polynomial.natDegree_X_pow] at hle
      have : ((X ^ ia.2 * b ⟨ia.1, hi⟩).natDegree : ℤ) ≤ ia.2 + (b ⟨ia.1, hi⟩).natDegree := by exact_mod_cast hle
      simp only [Fin.val_mk] at hbd
      omega
  have hlamd : (X - C ξ) ^ d ∣ lam := by
    rw [dvd_iff_taylor, Polynomial.X_pow_dvd_iff]
    intro j hj
    have := congrFun hv0 ⟨d - 1 - j, by omega⟩
    simp only [v, Pi.zero_apply] at this
    rwa [show d - 1 - (d - 1 - j) = j by omega] at this
  obtain ⟨μ, hμ⟩ := hlamd
  -- so `φ = y + μ·ε̃` is integral
  obtain ⟨eO, heO⟩ : ∃ eO : K.OC D, (eO : FF D) = e := ⟨⟨e, by rw [he]; exact LamG_isIntegral hA _⟩, rfl⟩
  have hs0 : algebraMap F[X] (FF D) ((X - C ξ) ^ d) ≠ 0 :=
    algebraMap_poly_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero ξ))
  have hφeq : φ = ((y + algebraMap F[X] (K.OC D) μ * eO : K.OC D) : FF D) := by
    apply mul_left_cancel₀ hs0
    have hcoe : ((y + algebraMap F[X] (K.OC D) μ * eO : K.OC D) : FF D) =
        (y : FF D) + algebraMap F[X] (FF D) μ * e := by
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, heO]; rfl
    rw [hcoe, mul_add, ← hy, ← mul_assoc, ← map_mul, ← hμ, ← hW, sub_add_cancel]
  intro v'
  rw [hφeq]
  exact v'.valuation_le_one (K := FF D) (y + algebraMap F[X] (K.OC D) μ * eO)

end Main

end Risch.GC.C5c

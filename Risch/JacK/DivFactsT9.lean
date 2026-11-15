import Risch.JacK.TheoremK
import Risch.JacK.KcheckCen
import Risch.Jac.V8Model

/-!
# ADR 0027 T9 (V8′, the divisor facts): a checked certificate's `N·X` is never principal

`divisor_factsK`: from `checkK`, principality of `N·X` in a realization over any `C` descends (V6)
and is read in a realization over `𝕂 = ℚ̄_p` through an embedding `σ′` that agrees with `e`
(`exists_sigmaK`: for a rational `X` any `σ′`; otherwise `√d ∈ ℤ_p` by Hensel at `sk`, within
`p^{−k}` of `sk`). There `kcheck` gives T8's hypotheses: good reduction and `X`'s validity
(`kcheck_facts`), the disc pattern (T7, `kcheck_pattern`) and `hcen` (`kcheck_hcen`); T8 ends it.
-/

open Polynomial

namespace Risch.JacK

open Risch Risch.Hyp Risch.Jac Risch.Jac.Padic Risch.Tor CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

section Sqrt

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- **`√d ∈ ℤ_p` near `sk`**: if `d` is a `p`-adic unit and `sk² ≡ d (mod p^k)`, `k ≥ 1`, then some
`ρ ∈ ℤ_p` has `ρ² = d` and `‖ρ − sk‖ ≤ p^{−k}`. -/
lemma exists_good_sqrt (hp2 : p ≠ 2) {d : ℚ} (hdi : pInt p d = true) (hd0 : modP p d ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) {sk : ℤ} (hsk : (sk : ℚ) ^ 2 - d = 0 ∨ (k : ℤ) ≤ vq p ((sk : ℚ) ^ 2 - d)) :
    ∃ ρ : ℤ_[p], (ρ : ℚ_[p]) ^ 2 = d ∧ ‖ψ ρ - ((sk : ℚ) : 𝕂)‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨zd, hzd, hzdr⟩ := exists_ratInt' (p := p) hdi
  have hzu : IsUnit zd := isUnit_iff_red.2 (by rw [hzdr]; exact hd0)
  have hψd : ψ zd = ((d : ℚ) : 𝕂) := by
    rw [psi_eq_comp, RingHom.comp_apply]
    show algebraMap ℚ_[p] 𝕂 (zd : ℚ_[p]) = _
    rw [hzd, map_ratCast]
  have hψs : ψ (sk : ℤ_[p]) = ((sk : ℚ) : 𝕂) := by rw [map_intCast, Rat.cast_intCast]
  have hdef : ‖(((sk : ℚ) ^ 2 - d : ℚ) : 𝕂)‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    by_cases hq : (sk : ℚ) ^ 2 - d = 0
    · rw [hq, Rat.cast_zero, norm_zero]; positivity
    · rw [norm_rat_K hq]
      exact zpow_le_zpow_right₀ hp1.le (by have := hsk.resolve_left hq; omega)
  have hlt : (p : ℝ) ^ (-(k : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
  have hdefψ : ψ ((sk : ℤ_[p]) ^ 2 - zd) = (((sk : ℚ) ^ 2 - d : ℚ) : 𝕂) := by
    rw [map_sub, map_pow, hψs, hψd]; push_cast; ring
  have hb : ((sk : ZMod p)) ^ 2 = red zd := by
    have : ‖(sk : ℤ_[p]) ^ 2 - zd‖ < 1 := by
      rw [← norm_algebraMap_zp, hdefψ]; exact hdef.trans_lt hlt
    have h0 := norm_lt_one_iff_red.1 this
    rw [map_sub, map_pow, map_intCast, sub_eq_zero] at h0
    exact h0
  obtain ⟨y, hy, -, hyr⟩ := exists_sqrt_unit hp2 hzu hb
  refine ⟨y, by rw [← hzd, ← hy, PadicInt.coe_pow], ?_⟩
  have hsk0 : (sk : ZMod p) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hb; exact (isUnit_iff_red.1 hzu) hb.symm
  have hsum : ‖ψ y + ((sk : ℚ) : 𝕂)‖ = 1 := by
    rw [← hψs, ← map_add, norm_algebraMap_zp]
    refine PadicInt.isUnit_iff.1 (isUnit_iff_red.2 ?_)
    rw [map_add, hyr, map_intCast, ← two_mul]
    exact mul_ne_zero (two_ne_zero_zmod hp2) hsk0
  have hy2 : ψ y ^ 2 = ((d : ℚ) : 𝕂) := by rw [← map_pow, hy, hψd]
  have hprod : (ψ y - ((sk : ℚ) : 𝕂)) * (ψ y + ((sk : ℚ) : 𝕂)) =
      -(((sk : ℚ) ^ 2 - d : ℚ) : 𝕂) := by
    rw [Rat.cast_sub, Rat.cast_pow]
    linear_combination hy2
  have := congrArg norm hprod
  rw [norm_mul, hsum, mul_one, norm_neg] at this
  rw [this]; exact hdef

end Sqrt

lemma ratMP_of_isRatMP {d : ℚ} [Fact (¬ IsSquare d)] {X : MP (QF d)} (h : IsRatMP X) :
    ratMP X = true := by
  simp only [ratMP, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨fun i _ => (isRatP_iff _).1 h.1 i, fun i _ => (isRatP_iff _).1 h.2 i⟩

section Facts

variable {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [he : Fact (Nat.Prime e.p)]

/-- **What `kcheck` says about the curve and `X`**: good reduction, validity, `1 ≤ deg ≤ g`. -/
lemma kcheck_facts {P : Lvl 0} {X : MP (QF d)} {w : KWit} (hk : kcheck P e X w = true) :
    GoodRed e.p P ∧ X.Valid (polyQF d P) ∧ X.u.natDegree ≤ genus P ∧ 1 ≤ X.u.natDegree := by
  unfold kcheck at hk
  cases hfp : finPart e X.u with
  | none => simp [hfp] at hk
  | some r =>
  simp only [hfp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hval, hdeg1⟩, -⟩, hpint⟩, hlc⟩, hsqw⟩, -⟩, -⟩, -⟩, -⟩ := hk
  simp only [validRed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hval
  obtain ⟨⟨⟨⟨hodd, hmon⟩, hdegu⟩, hvdeg⟩, hdiv⟩ := hval
  have hPdeg : (polyQF d P).natDegree = pdeg P := by
    rw [CPolynomial.natDegree_toPoly, natDegree_tp_polyQF]
  rw [hPdeg] at hodd hdegu
  refine ⟨⟨pInt_all hpint, hlc, hodd, ?_⟩, ⟨hmon, hvdeg, hdiv⟩, hdegu, hdeg1⟩
  have := congrArg CPolynomial.toPoly hsqw
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this
  exact Polynomial.Separable.squarefree ⟨_, _, this⟩

/-- **An embedding for T7 and T8**: one that agrees with `e`, and sends `√d` into `ℚ_p` unless `X` is
rational. -/
lemma exists_sigmaK (rat : Bool) (hpe : pembOK d rat e = true) {X : MP (QF d)}
    (hrat : rat = true → ratMP X = true) :
    ∃ σ : QF d →+* PadicAlgCl e.p, EmbAgrees σ e (ratMP X) ∧
      (ratMP X = true ∨ ∃ r : ℚ_[e.p], σ (QF.ω d) = (r : PadicAlgCl e.p)) := by
  by_cases hX : ratMP X = true
  · obtain ⟨r, hr2⟩ := IsAlgClosed.exists_pow_nat_eq ((d : ℚ) : PadicAlgCl e.p) two_pos
    exact ⟨(QuadraticAlgebra.lift ⟨r, by rw [← sq, hr2, zero_smul, add_zero, Algebra.smul_def,
      mul_one, eq_ratCast]⟩).toRingHom, Or.inl hX, Or.inl hX⟩
  · simp only [pembOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hpe
    obtain ⟨⟨⟨-, hp2⟩, hk1⟩, hcase⟩ := hpe
    have hcase' := hcase.resolve_left fun hr => hX (hrat hr)
    obtain ⟨⟨⟨hdi, hd0⟩, -⟩, hsk⟩ := hcase'
    obtain ⟨ρ, hρ, hρs⟩ := exists_good_sqrt hp2 hdi hd0 hk1 hsk
    have hω : ((algebraMap ℚ_[e.p] (PadicAlgCl e.p)).comp (embQF ρ hρ)) (QF.ω d) =
        algebraMap ℤ_[e.p] (PadicAlgCl e.p) ρ := by
      rw [RingHom.comp_apply, embQF_apply, psi_eq_comp, RingHom.comp_apply]
      simp [QF.ω]
    refine ⟨(algebraMap ℚ_[e.p] (PadicAlgCl e.p)).comp (embQF ρ hρ), Or.inr ?_,
      Or.inr ⟨(ρ : ℚ_[e.p]), ?_⟩⟩
    · rw [hω]; exact hρs
    · rw [hω, psi_eq_comp]; rfl

end Facts

section T9

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **T9 (V8′, the divisor facts).** For a checked certificate, `N·X` is never principal, `N ≥ 1`, in
any realization through any `σ`. -/
theorem divisor_factsK {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkK, Bool.and_eq_true] at h; exact h.1)) R w
      ((N : ℤ) • mpDiv σ (XK inp c)) := by
  intro hprin
  have hres : checkRes inp c.res = true := by simp only [checkK, Bool.and_eq_true] at h; exact h.1
  set hcc := checkCurve_of_checkRes hres
  have hpr : checkKPrime inp c = true := by
    simp only [checkK, Bool.and_eq_true] at h
    obtain ⟨-, h2⟩ := h
    split at h2
    · exact h2
    · simp at h2
  unfold checkKPrime at hpr
  split at hpr
  case isFalse => simp at hpr
  rename_i hprime
  have : Fact (Nat.Prime c.e.p) := ⟨hprime⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
  obtain ⟨⟨hpe, -⟩, hk⟩ := hpr
  have hp2 : c.e.p ≠ 2 := by
    simp only [pembOK, Bool.and_eq_true, decide_eq_true_eq] at hpe; exact hpe.1.1.2
  set X := XK inp c with hXdef
  obtain ⟨hgood, hXv, hdeg, hX0⟩ := kcheck_facts hk
  -- the residue part: `D` valid, so a rational `D` gives a rational `X`
  have hres' := hres
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hres'
  have hodd : Odd (pdeg inp.P) := hres'.1.1.1.1.1.2
  have hdv : checkDivisor inp c.res = true := hres'.1.1.2
  have hD := resDiv_valid (inp := inp) (res := c.res) hodd hdv
  have hrat : ratRes inp c.res = true → ratMP X = true := fun hr =>
    ratMP_of_isRatMP (isRatMP_cnsmul _ (isRatP_polyQF inp.P) (isRatMP_of_ratRes hD hr) _)
  obtain ⟨σ', hag, hσ'⟩ := exists_sigmaK _ hpe hrat
  -- a realization over `ℚ̄_p`, and the function there (V6)
  obtain ⟨L', _, _, _, ⟨R'⟩⟩ := exists_hypRealization hcc (PadicAlgCl c.e.p)
  obtain ⟨A, B₁, -, -, hall⟩ := principal_descent hcc hodd X MP.zero hXv (zero_valid _) N R σ
    (by obtain ⟨w, hw⟩ := hprin
        exact ⟨w, hasDivG_congr hcc R rfl (by rw [mpDiv_zero, sub_zero]) hw⟩)
  have hprin' : Prin hcc R' ((N : ℤ) • mpDiv σ' X) :=
    ⟨_, hasDivG_congr hcc R' rfl (by rw [mpDiv_zero, sub_zero]) (hall _ L' R' σ')⟩
  exact kernel_K hp2 hres hgood R' σ' X hXv hdeg hX0 hσ' (kcheck_pattern hk σ' hag)
    (kcheck_hcen hk σ' hag) N hN hprin'

end T9

end Risch.JacK

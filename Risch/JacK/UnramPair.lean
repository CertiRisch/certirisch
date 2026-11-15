import Risch.JacK.UnramEv
import Risch.JacK.PairDisc

/-!
# ADR 0027 K6 (F7): the zeros of `A + B·y` in a disc with an unramified centre

`PairDisc.lean`'s `pair_roots` (rational centre `c ∈ ℤ_p`), made generic over an integral complete
local subring `S ⊆ ℚ̄_p` (`IntSub`; every `𝒪_r`): in the disc of `x = c` (`c ∈ S`) with the branch
`Y ∈ S⟦t⟧` (`Y² = f(c + t)`, `Y(0)` a unit), `G = A(c + t) + B(c + t)·Y = Z·h`; if
`A² − B²f = κ·U^N` over `ℚ̄_p`, `A + B·V` vanishes at the roots of `U`, and `A`, `B` have no common
root where `V ≠ 0`, then `Z`'s roots are the roots `α` of `U` in the disc on the `+` branch, shifted
by `c`, each `N` times (`pair_roots_gen`). This is F7's per-disc count at a non-Weierstrass point of
any residue degree.
-/

open Polynomial Valued

namespace Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

/-- `A(c + t)` as a power series over `S`. -/
noncomputable abbrev shS (c : S) (A : S[X]) : PowerSeries S := (A.comp (X + C c) : PowerSeries S)

omit [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
lemma aeval_shS (β : PadicAlgCl p) (c : S) (A : S[X]) :
    aeval β (A.comp (X + C c)) = (A.map S.subtype).eval (β + (c : PadicAlgCl p)) := by
  rw [aeval_comp, eval_map, aeval_def]
  have : aeval β (X + C c) = β + (c : PadicAlgCl p) := by simp; rfl
  rw [this]; rfl

lemma evAtS_shS {m : S[X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    {β : PadicAlgCl p} (hβ : aeval β m = 0) (c : S) (A : S[X]) :
    evAtS m hm β hβ (shS c A) = (A.map S.subtype).eval (β + (c : PadicAlgCl p)) := by
  rw [shS, evAtS_coe, aeval_shS]

/-- **The branch at a zero of `A + B·Y`** (generic centre). -/
theorem branch_of_root_gen (hS : IntSub S) {f A B : S[X]} {c : S} {Y : PowerSeries S}
    (hY : Y ^ 2 = shS c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {m : S[X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    (hdeg : 1 ≤ m.natDegree) {β : PadicAlgCl p} (hβ : aeval β m = 0)
    (hdvd : (m : PowerSeries S) ∣ shS c A + shS c B * Y) {Vα : PadicAlgCl p}
    (hV : Vα ^ 2 = (f.map S.subtype).eval (β + (c : 𝕂)))
    (hF2 : (A.map S.subtype).eval (β + (c : 𝕂)) + (B.map S.subtype).eval (β + (c : 𝕂)) * Vα = 0)
    (hF3 : Vα ≠ 0 → ¬((A.map S.subtype).eval (β + (c : 𝕂)) = 0 ∧
      (B.map S.subtype).eval (β + (c : 𝕂)) = 0)) :
    ‖Vα - ((PowerSeries.constantCoeff Y : S) : 𝕂)‖ < 1 := by
  have hβ1 : ‖β‖ < 1 := norm_lt_one_of_root_dist_gen (fun x hx => (hS.mem_max x).1 hx) hm
    (by rw [eval_map]; exact hβ)
  set y := evAtS m hm β hβ Y with hydef
  have hy2 : y ^ 2 = (f.map S.subtype).eval (β + (c : 𝕂)) := by
    rw [hydef, ← map_pow, hY, evAtS_shS]
  obtain ⟨hy1, hyr⟩ := evAtS_integral hm hβ hS hβ1 hdeg Y
  rw [← hydef] at hy1 hyr
  have hG : (A.map S.subtype).eval (β + (c : 𝕂)) + (B.map S.subtype).eval (β + (c : 𝕂)) * y = 0 := by
    have := evAtS_eq_zero_of_dvd hm hβ hdvd
    rwa [map_add, map_mul, evAtS_shS, evAtS_shS] at this
  have hY0n : ‖((PowerSeries.constantCoeff Y : S) : 𝕂)‖ = 1 := (hS.isUnit_iff _).1 hY0
  have hy0 : y ≠ 0 := by
    intro h0
    have : rd ((PowerSeries.constantCoeff Y : S) : 𝕂) = 0 := by
      rw [← hyr, h0]; exact (rd_eq_zero_iff (by simp)).2 (by simp)
    rw [rd_eq_zero_iff hY0n.le, hY0n] at this
    exact lt_irrefl _ this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hV.trans hy2.symm) with h | h
  · rw [h]
    exact (rd_eq_iff hy1 hY0n.le).1 hyr
  · exfalso
    have hVne : Vα ≠ 0 := by rw [h]; exact neg_ne_zero.2 hy0
    apply hF3 hVne
    have hB : (B.map S.subtype).eval (β + (c : 𝕂)) = 0 := by
      have h2 : (2 : 𝕂) * ((B.map S.subtype).eval (β + (c : 𝕂)) * Vα) = 0 := by
        linear_combination hF2 - hG + (B.map S.subtype).eval (β + (c : 𝕂)) * h
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)).resolve_right hVne
    refine ⟨?_, hB⟩
    rw [hB, zero_mul, add_zero] at hF2; exact hF2

/-- The other branch: a root of a distinguished divisor of `A − B·Y` has `V(α) ≡ −Y(0)`. -/
theorem branch_of_root_gen' (hS : IntSub S) {f A B : S[X]} {c : S} {Y : PowerSeries S}
    (hY : Y ^ 2 = shS c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {m : S[X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    (hdeg : 1 ≤ m.natDegree) {β : PadicAlgCl p} (hβ : aeval β m = 0)
    (hdvd : (m : PowerSeries S) ∣ shS c A - shS c B * Y) {Vα : PadicAlgCl p}
    (hV : Vα ^ 2 = (f.map S.subtype).eval (β + (c : 𝕂)))
    (hF2 : (A.map S.subtype).eval (β + (c : 𝕂)) + (B.map S.subtype).eval (β + (c : 𝕂)) * Vα = 0)
    (hF3 : Vα ≠ 0 → ¬((A.map S.subtype).eval (β + (c : 𝕂)) = 0 ∧
      (B.map S.subtype).eval (β + (c : 𝕂)) = 0)) :
    ‖Vα + ((PowerSeries.constantCoeff Y : S) : 𝕂)‖ < 1 := by
  have h := branch_of_root_gen hS (Y := -Y) (by rw [neg_sq, hY])
    (by rw [map_neg]; exact hY0.neg) hm hdeg hβ (by rwa [mul_neg, ← sub_eq_add_neg]) hV hF2 hF3
  rwa [map_neg, Subring.coe_neg, sub_neg_eq_add] at h

/-- **The zeros of `A + B·Y` in a disc with unramified centre `c ∈ S`** (F7, non-Weierstrass). -/
theorem pair_roots_gen (hS : IntSub S) (hp2 : p ≠ 2) {f A B : S[X]} {c : S} {Y : PowerSeries S}
    (hY : Y ^ 2 = shS c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ}
    (hF1 : (A ^ 2 - B ^ 2 * f).map S.subtype = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map S.subtype).eval α + (B.map S.subtype).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 →
      ¬((A.map S.subtype).eval α = 0 ∧ (B.map S.subtype).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map S.subtype).eval α)
    {Z Z' : S[X]} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    (hZ' : Z'.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) {h h' : PowerSeries S}
    (hh : IsUnit h) (hh' : IsUnit h') (hG : shS c A + shS c B * Y = (Z : PowerSeries S) * h)
    (hG' : shS c A - shS c B * Y = (Z' : PowerSeries S) * h') :
    (Z.map S.subtype).roots = N • ((U.roots.filter fun α =>
      ‖α - (c : 𝕂)‖ < 1 ∧ ‖V.eval α - ((PowerSeries.constantCoeff Y : S) : 𝕂)‖ < 1).map
        fun α => α - (c : 𝕂)) := by
  classical
  set y0 : 𝕂 := ((PowerSeries.constantCoeff Y : S) : 𝕂)
  set P' := (A ^ 2 - B ^ 2 * f).comp (X + C c)
  have hnorm : (P' : PowerSeries S) = ((Z * Z' : S[X]) : PowerSeries S) * (h * h') := by
    have e1 : (P' : PowerSeries S) = shS c (A ^ 2 - B ^ 2 * f) := rfl
    have hsh : ∀ P Q : S[X], shS c (P * Q) = shS c P * shS c Q := fun P Q => by
      simp only [shS, mul_comp, Polynomial.coe_mul]
    have hshs : ∀ P Q : S[X], shS c (P - Q) = shS c P - shS c Q := fun P Q => by
      simp only [shS, sub_comp, Polynomial.coe_sub]
    rw [e1, hshs, pow_two, pow_two, hsh, hsh, hsh, ← hY, Polynomial.coe_mul,
      show shS c A * shS c A - shS c B * shS c B * Y ^ 2 =
        (shS c A + shS c B * Y) * (shS c A - shS c B * Y) by ring, hG, hG']
    ring
  have hroots := roots_dist_part_gen hS (hZ.mul hZ') (hh.mul hh') hnorm
  have hP'map : P'.map S.subtype = C κ * (U.comp (X + C (c : 𝕂))) ^ N := by
    rw [map_comp, hF1, Polynomial.map_add, map_X, map_C, mul_comp, C_comp, pow_comp]; rfl
  rw [hP'map, roots_C_mul _ hκ, roots_pow, roots_comp_add hU, Multiset.filter_nsmul,
    Multiset.filter_map] at hroots
  have hZne : Z.map S.subtype ≠ 0 := (hZ.monic.map _).ne_zero
  have hZ'ne : Z'.map S.subtype ≠ 0 := (hZ'.monic.map _).ne_zero
  rw [Polynomial.map_mul, roots_mul (mul_ne_zero hZne hZ'ne)] at hroots
  set Pp : 𝕂 → Prop := fun β => ‖V.eval (β + (c : 𝕂)) - y0‖ < 1
  have hmemD : ∀ β ∈ (Z.map S.subtype).roots + (Z'.map S.subtype).roots, β + (c : 𝕂) ∈ U.roots := by
    intro β hβ
    rw [hroots] at hβ
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hβ)
    rw [sub_add_cancel]
    exact (Multiset.mem_filter.1 hα).1
  have hdegZ : ∀ {W : S[X]}, W.IsDistinguishedAt (IsLocalRing.maximalIdeal S) →
      ∀ β ∈ (W.map S.subtype).roots, 1 ≤ W.natDegree := by
    intro W hW β hβ
    by_contra h0
    push Not at h0
    have hW1 : W = 1 := eq_one_of_monic_natDegree_zero hW.monic (by omega)
    rw [hW1, Polynomial.map_one, roots_one] at hβ
    exact Multiset.notMem_zero _ hβ
  have hplus : ∀ β ∈ (Z.map S.subtype).roots, Pp β := by
    intro β hβ
    have hα := hmemD β (Multiset.mem_add.2 (Or.inl hβ))
    have hβ' : aeval β Z = 0 := by
      have := (mem_roots hZne).1 hβ; rw [IsRoot, eval_map] at this; exact this
    exact branch_of_root_gen hS hY hY0 hZ (hdegZ hZ β hβ) hβ'
      (Dvd.intro h hG.symm) (hF4 _ hα) (hF2 _ hα) (hF3 _ hα)
  have h2 : ‖(2 : 𝕂)‖ = 1 := by
    have hn : ‖((2 : ℕ) : 𝕂)‖ ≤ 1 := norm_natCast_le 2
    refine (by exact_mod_cast norm_eq_one_of_rd_ne_zero hn (by
      rw [rd_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff 𝓀[𝕂] p] at h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h0)))
  have hy0n : ‖y0‖ = 1 := (hS.isUnit_iff _).1 hY0
  have hminus : ∀ β ∈ (Z'.map S.subtype).roots, ¬ Pp β := by
    intro β hβ hP
    have hα := hmemD β (Multiset.mem_add.2 (Or.inr hβ))
    have hβ' : aeval β Z' = 0 := by
      have := (mem_roots hZ'ne).1 hβ; rw [IsRoot, eval_map] at this; exact this
    have hm := branch_of_root_gen' hS hY hY0 hZ' (hdegZ hZ' β hβ) hβ' (Dvd.intro h' hG'.symm)
      (hF4 _ hα) (hF2 _ hα) (hF3 _ hα)
    have : ‖(2 : 𝕂) * y0‖ < 1 := by
      have e : (2 : 𝕂) * y0 = (V.eval (β + (c : 𝕂)) + y0) - (V.eval (β + (c : 𝕂)) - y0) := by ring
      rw [e]
      have := IsUltrametricDist.norm_add_le_max (V.eval (β + (c : 𝕂)) + y0)
        (-(V.eval (β + (c : 𝕂)) - y0))
      rw [norm_neg, ← sub_eq_add_neg] at this
      exact lt_of_le_of_lt this (max_lt hm hP)
    rw [norm_mul, h2, hy0n, mul_one] at this
    exact lt_irrefl _ this
  have hsplit : (Z.map S.subtype).roots =
      ((Z.map S.subtype).roots + (Z'.map S.subtype).roots).filter Pp := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 hplus, Multiset.filter_eq_nil.2 hminus,
      add_zero]
  rw [hsplit, hroots, Multiset.filter_nsmul, Multiset.filter_map, Multiset.filter_filter]
  congr 2
  refine Multiset.filter_congr fun α _ => ?_
  simp only [Function.comp_apply, Pp, sub_add_cancel]
  exact and_comm

end Risch.JacK.Unram

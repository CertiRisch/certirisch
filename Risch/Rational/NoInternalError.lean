import Risch.Rational.IntegrateSound
import Risch.Rational.LogPart

/-!
# `integrateRational` never returns `internalError` (task 4b)

`integrateRational_ne_internalError`: for **every** `f : RatFn ℚ`, the
integrator's answer is `integral` or `needsAlgebraicExtension`. This is
stronger than the planned statement ("on rational-residue inputs"): the
producer builds a certificate only when the Rothstein–Trager resultant
deflates to a constant over the rational roots it found, and then every
residue is one of those roots, so the certificate is correct
(`RT.rt_identity`, Bronstein SI-I Thm 2.4.1, p.47) and the checker accepts it
(`checkIntegral_complete`).

`checkIntegral_rationalCert` assumes only that the root list has no
duplicates and that the resultant deflates to a constant over it; it does not
depend on how the roots were found.
-/

namespace Risch

open CompPoly CPolynomial

/-! ## The antiderivative of a polynomial -/

lemma toPoly_list_sum (l : List (Poly ℚ)) :
    toPoly l.sum = (l.map toPoly).sum := by
  induction l with
  | nil => simp [toPoly_zero]
  | cons a l ih => simp [toPoly_add, ih]

lemma list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

lemma derivative_antideriv (P : Poly ℚ) :
    Polynomial.derivative (toPoly (Poly.antideriv P)) = toPoly P := by
  rw [Poly.antideriv, toPoly_list_sum, List.map_map, list_range_sum, map_sum]
  conv_rhs => rw [(toPoly P).as_sum_range_C_mul_X_pow]
  rw [← natDegree_toPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, toPoly_mul, C_toPoly, toPoly_pow, X_toPoly, coeff_toPoly,
    Polynomial.derivative_C_mul_X_pow]
  congr 1
  congr 1
  push_cast
  field_simp


/-! ## Deflation as a factorization -/

/-- `R = deflateRoots R roots · Q` where every root of `Q` (in `ℚ̄`) is one of
the `roots`. Nothing is assumed about `roots`. -/
lemma deflateRoots_factor : ∀ (roots : List ℚ) (p : Poly ℚ), toPoly p ≠ 0 →
    ∃ Q : Polynomial ℚ, toPoly p = toPoly (Poly.deflateRoots p roots) * Q ∧
      ∀ x : AlgebraicClosure ℚ, (Q.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval x = 0 →
        ∃ a ∈ roots, x = algebraMap ℚ (AlgebraicClosure ℚ) a := by
  intro roots
  induction roots with
  | nil => intro p _; exact ⟨1, by simp [Poly.deflateRoots], by simp⟩
  | cons a rest ih =>
    intro p hp
    set V : Poly ℚ := X - C a
    have hVp : toPoly V = Polynomial.X - Polynomial.C a := by
      rw [toPoly_sub, X_toPoly, C_toPoly]
    have hV : 0 < (toPoly V).natDegree := by rw [hVp, Polynomial.natDegree_X_sub_C]; omega
    obtain ⟨hprod, -⟩ := Poly.splitPow_spec V hV (p.natDegree + 1) p 0 hp
      (by rw [natDegree_toPoly]; omega)
    set p' := (Poly.splitPow V (p.natDegree + 1) p 0).1
    set k := (Poly.splitPow V (p.natDegree + 1) p 0).2
    rw [pow_zero, mul_one] at hprod
    have hp' : toPoly p' ≠ 0 := fun h0 => hp (by rw [hprod, h0, MulZeroClass.zero_mul])
    obtain ⟨Q, hQ, hroots⟩ := ih p' hp'
    have hdef : Poly.deflateRoots p (a :: rest) = Poly.deflateRoots p' rest := rfl
    refine ⟨Q * (Polynomial.X - Polynomial.C a) ^ k, ?_, fun x hx => ?_⟩
    · rw [hdef, hprod, hQ, hVp, mul_assoc]
    · rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_pow, Polynomial.eval_pow,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hx
      rcases mul_eq_zero.mp hx with h | h
      · obtain ⟨b, hb, rfl⟩ := hroots x h
        exact ⟨b, List.mem_cons_of_mem a hb, rfl⟩
      · exact ⟨a, List.mem_cons_self, sub_eq_zero.mp (pow_eq_zero_iff'.mp h).1⟩

/-! ## The decomposition when `D` is constant -/

lemma decompose_num_eq_zero (f : RatFn ℚ) (h0 : (decompose f).2.2.2.natDegree = 0) :
    toPoly (decompose f).2.2.1 = 0 := by
  set h := (RatFn.hermiteReduce f).2
  change toPoly (h.num - h.num / h.den * h.den) = 0
  change h.den.natDegree = 0 at h0
  have hD : toPoly h.den ≠ 0 := Poly.toPoly_ne_zero h.den_ne_zero
  rw [natDegree_toPoly] at h0
  have hu : IsUnit (toPoly h.den) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hD ⊢
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h => hD (by rw [h, map_zero]))
  rw [toPoly_sub, toPoly_mul, Poly.toPoly_div', mul_comm, ← EuclideanDomain.mod_eq_sub_mul_div]
  exact EuclideanDomain.mod_eq_zero.mpr hu.dvd


/-! ## The candidate certificates pass the checker -/

section Main

open scoped Differential Risch

local notation "ι" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

variable [Differential ℚ] [Fact (∀ c : ℚ, c′ = 0)]

lemma deriv_rationalCert_v (f : RatFn ℚ) (roots : List ℚ) :
    (rationalCert f roots).v.toRatFunc′ =
      (decompose f).1.toRatFunc′ + ι (toPoly (decompose f).2.1) := by
  change ((decompose f).1 + RatFn.ofPoly (Poly.antideriv (decompose f).2.1)).toRatFunc′ = _
  rw [RatFn.toRatFunc_add, map_add, RatFn.toRatFunc_ofPoly, deriv_algebraMap,
    derivative_antideriv]

/-- `D` constant: the certificate `(g + ∫P, [])` passes. -/
lemma checkIntegral_rationalCert_const (f : RatFn ℚ)
    (h0 : (decompose f).2.2.2.natDegree = 0) :
    checkIntegral f (rationalCert f []) = true := by
  refine checkIntegral_complete (by simp [rationalCert]) ?_
  obtain ⟨hf, -, -, -, -⟩ := decompose_spec f
  rw [deriv_rationalCert_v, hf, decompose_num_eq_zero f h0, map_zero, zero_div, add_zero]
  simp [rationalCert]

/-- **The rational-residue certificate passes** whenever the resultant
deflates to a constant over `roots` (any duplicate-free list; nothing is
assumed about how it was found). -/
lemma checkIntegral_rationalCert (f : RatFn ℚ) (roots : List ℚ) (hnd : roots.Nodup)
    (h0 : (decompose f).2.2.2.natDegree ≠ 0)
    (hp : (Poly.deflateRoots (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2)
      roots).natDegree = 0) :
    checkIntegral f (rationalCert f roots) = true := by
  obtain ⟨hf, hsq, hcop, hD0, hdeg⟩ := decompose_spec f
  have hdeg' := hdeg h0
  set A := (decompose f).2.2.1
  set D := (decompose f).2.2.2
  have hRt := Poly.toPoly_rtResultant A D hdeg'
  have hR0 : toPoly (Poly.rtResultant A D) ≠ 0 := by
    rw [hRt]; intro h
    exact rtResultantMath_eval_zero_ne_zero hD0 (by omega) hcop (by rw [h, Polynomial.eval_zero])
  obtain ⟨Q, hQ, hroots⟩ := deflateRoots_factor roots _ hR0
  set pd := Poly.deflateRoots (Poly.rtResultant A D) roots
  have hpd : toPoly pd ≠ 0 := fun h => hR0 (by rw [hQ, h, MulZeroClass.zero_mul])
  rw [natDegree_toPoly] at hp
  have hk := Polynomial.eq_C_of_natDegree_eq_zero hp
  have hR : ∀ r : AlgebraicClosure ℚ,
      ((rtResultantMath (toPoly A) (toPoly D)).map (algebraMap ℚ (AlgebraicClosure ℚ))).eval r = 0 →
        ∃ a ∈ roots.toFinset, r = algebraMap ℚ (AlgebraicClosure ℚ) a := by
    intro r hr
    rw [← hRt, hQ, hk, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
      Polynomial.eval_C] at hr
    rcases mul_eq_zero.mp hr with h | h
    · rw [map_eq_zero_iff _ (algebraMap ℚ _).injective] at h
      exact absurd (by rw [hk, h, map_zero]) hpd
    · obtain ⟨a, ha, rfl⟩ := hroots r h
      exact ⟨a, List.mem_toFinset.mpr ha, rfl⟩
  have hid := RT.rt_identity hD0 hsq hdeg' roots.toFinset hR
  have hgcd : ∀ a : ℚ, toPoly (gcdMonic D (A - C a * derivative D)) =
      RT.logArg (toPoly A) (toPoly D) a := by
    intro a
    rw [gcdMonic_toPoly_eq_normalize_gcd, toPoly_sub, toPoly_mul, C_toPoly, derivative_toPoly]
    rfl
  refine checkIntegral_complete ?_ ?_
  · intro cG hcG
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hcG
    exact Poly.ne_zero_of_toPoly_ne_zero (by rw [hgcd]; exact RT.logArg_ne_zero hD0 a)
  rw [deriv_rationalCert_v, hf, add_assoc, add_assoc]
  congr 2
  rw [hid]
  change _ = ((roots.map fun a => (a, gcdMonic D (A - C a * derivative D))).map
    fun aG => RatFunc.C aG.1 * Differential.logDeriv (ι (toPoly aG.2))).sum
  rw [List.map_map, ← List.sum_toFinset _ hnd]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, hgcd, Differential.logDeriv, deriv_algebraMap]

lemma rtResultant_toPoly_ne_zero (f : RatFn ℚ) (h0 : (decompose f).2.2.2.natDegree ≠ 0) :
    toPoly (Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2) ≠ 0 := by
  obtain ⟨-, -, hcop, hD0, hdeg⟩ := decompose_spec f
  rw [Poly.toPoly_rtResultant _ _ (hdeg h0)]
  intro h
  exact rtResultantMath_eval_zero_ne_zero hD0 (by have := hdeg h0; omega) hcop
    (by rw [h, Polynomial.eval_zero])

/-- The fast roots and the roots found by the complete search on the
leftover factor are disjoint (the leftover has no fast root left). -/
lemma nodup_fast_append_slow (f : RatFn ℚ) (h0 : (decompose f).2.2.2.natDegree ≠ 0) :
    let R := Poly.rtResultant (decompose f).2.2.1 (decompose f).2.2.2
    (Poly.fastRationalRoots R ++
      Poly.rationalRoots (Poly.deflateRoots R (Poly.fastRationalRoots R))).Nodup := by
  intro R
  obtain ⟨-, -, hnot⟩ := deflateRoots_spec (Poly.fastRationalRoots R) R
    (rtResultant_toPoly_ne_zero f h0)
  refine List.nodup_append.mpr ⟨Poly.nodup_fastRationalRoots R,
    by unfold Poly.rationalRoots; exact List.nodup_dedup _, fun a ha b hb hab => ?_⟩
  subst hab
  exact hnot a ha (Poly.mem_rationalRoots hb)

end Main

lemma deflateRoots_append (R : Poly ℚ) (l₁ l₂ : List ℚ) :
    Poly.deflateRoots R (l₁ ++ l₂) = Poly.deflateRoots (Poly.deflateRoots R l₁) l₂ := by
  simp [Poly.deflateRoots, List.foldl_append]

open scoped Differential in
/-- **`integrateRational` never returns `internalError`** (task 4b): on every
input, a certificate the producer reaches is accepted by the checker. Where the
certificate is built, the Rothstein–Trager resultant splits over the rational
roots found, so all residues are rational and Bronstein's (2.8) holds
(`RT.rt_identity`, Bronstein SI-I Thm 2.4.1, p.47). -/
theorem integrateRational_ne_internalError (f : RatFn ℚ) :
    integrateRational f ≠ .internalError := by
  let _ : Differential ℚ := ⟨0⟩
  have _ : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩
  have hc : ∀ c, checkIntegral f c = true → certify f c ≠ .internalError := by
    intro c h; simp [certify, h]
  simp only [integrateRational]
  split_ifs with h1 h2 hm h3
  · exact hc _ (checkIntegral_rationalCert_const f h1)
  · exact hc _ (checkIntegral_rationalCert f _ (Poly.nodup_fastRationalRoots _) h1 h2)
  · simp
  · refine hc _ (checkIntegral_rationalCert f _ ?_ h1 (by rwa [deflateRoots_append]))
    exact nodup_fast_append_slow f h1
  · simp

end Risch

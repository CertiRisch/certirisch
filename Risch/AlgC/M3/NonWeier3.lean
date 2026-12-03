import Risch.AlgC.M3.Bodies
import Risch.AlgC.M3.Real

/-!
# ADR 0060 stage S1b: `Ŵ ≢ 0` and the route (a) abscissa on K1

The K1 texts (ADR 0060 Appendix A part 2, verbatim) of M2-S3c `taylorDetR_ne_zero` and M2-S3
`exists_nonWeierA`, replaced by the K1 bodies (review H-1).

**What changes from milestone 2's proofs.**
* **The realization.** M2's `exists_realization` is built at the point at infinity, and its
  independence of `1, y, …, y^{n−1}` over `k[x]` reads the orders of `yʲ` at the one place there, which
  needs `gcd(n, deg T) = 1`. On K1 the realization is any `AlgReal` of the curve (`exists_algRealK1`):
  `[L : Ck⟮x⟯] = n` because `f` is irreducible over `Ck(x)` (Eisenstein at `T`: `checkEis_eisOf_kum`),
  and independence follows from the minimal polynomial (`indep_y3`). General place data are not needed.
* **The square matrix.** `taylorDetR_normal` used `gcd = 1` only for `|holoIdx| = supGenus`; on K1 it is
  `holoIdx_length` (M3-S8), with `kumGenus` columns.

**Cyclic-specific** (ADR 0060 §11): `fK_irreducible3` (through `checkEis_eisOf_kum`). The rest is
`AlgReal`'s, read for this curve.
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5
open scoped Differential

set_option linter.unusedSectionVars false

local notation "Qb" => AlgebraicClosure ℚ

section Realization

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- **Cyclic-specific.** On a K1 curve `f` is irreducible over `Ck⟮x⟯` (Eisenstein at `T`, through
`ψ`): M1's `AlgReal.fK_irreducible` with `checkEis_eisOf_kum`. -/
lemma fK_irreducible3 (hS : kumSqf inp.C = true) : Irreducible R.fK := by
  have h := irreducible_of_checkEis inp.C _ (checkEis_eisOf_kum inp.C hS) Ck
  have he : R.fK = (inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp
      (mapRingHom (algebraMap ℚ Ck)))).map R.eψ.toRingHom := by
    rw [AlgReal.fK, Polynomial.map_map]; rfl
  rw [he]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv R.eψ)).2 h

/-- `y`'s minimal polynomial over `Ck⟮x⟯` has degree `n`. -/
lemma minpoly_y_natDegree3 (hS : kumSqf inp.C = true) :
    (minpoly R.Kx R.y).natDegree = inp.C.n := by
  have hmin : minpoly R.Kx R.y = R.fK :=
    (minpoly.eq_of_irreducible_of_monic (fK_irreducible3 R hS) R.aeval_y_fK R.fK_monic).symm
  rw [hmin, AlgReal.fK, (toPoly_monic' inp.C).natDegree_map, toPoly_natDegree']

/-- `1, y, …, y^{n−1}` are independent over `Ck[x]`. -/
lemma indep_y3 (hS : kumSqf inp.C = true) :
    ∀ c : Fin inp.C.n → Polynomial Ck, (∑ j, Polynomial.aeval R.x (c j) * R.y ^ (j : ℕ)) = 0 → c = 0 := by
  intro c hc
  have hdeg := minpoly_y_natDegree3 R hS
  have hli := linearIndependent_pow (K := R.Kx) R.y
  have hmem : ∀ j, Polynomial.aeval R.x (c j) ∈ R.Kx := fun j => by
    rw [← R.ψ_algebraMap]; exact R.ψ_mem _
  set g : Fin (minpoly R.Kx R.y).natDegree → R.Kx := fun i =>
    ⟨Polynomial.aeval R.x (c (Fin.cast hdeg i)), hmem _⟩
  have hsum : ∑ i, g i • R.y ^ (i : ℕ) = 0 := by
    rw [← hc]
    exact Fintype.sum_equiv (finCongr hdeg) _ _ fun i => by simp [g, Algebra.smul_def]
  have hz := Fintype.linearIndependent_iff.1 hli g hsum
  funext j
  have h0 : Polynomial.aeval R.x (c j) = 0 := by
    have := congrArg Subtype.val (hz (Fin.cast hdeg.symm j))
    simpa [g] using this
  by_contra hne
  exact R.aeval_x_ne_zero_Ck hne h0

/-- `x` is transcendental over `ℚ`. -/
lemma transcendental_x3 : Transcendental ℚ R.x := by
  rintro ⟨p, hp, h0⟩
  have hpm : p.map (algebraMap ℚ Ck) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 hp
  apply R.aeval_x_ne_zero_Ck hpm
  rw [aeval_def, eval₂_map, ratHom_eq]
  rwa [aeval_def] at h0

end Realization

/-- A realization of a K1 curve exists (Eisenstein at `T`; M3-S11's construction without the
normalization). -/
lemma exists_algRealK1 (C : Curve) (h : kumSqf C = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra Qb L) (_ : CharZero L),
      Nonempty (AlgReal (⟨C, [], 1⟩ : AlgInput) Qb L) := by
  obtain ⟨L, i1, i2, i3, i4, ⟨G⟩⟩ := exists_gReal_of (inp := gin ⟨C, [], 1⟩)
    (irreducible_of_checkEis C _ (checkEis_eisOf_kum _ h) (AlgebraicClosure ℚ))
  exact ⟨L, i1, i2, i3, i4, ⟨⟨G.x, G.y, G.x_deriv, G.curve, G.const, G.constants, G.gen⟩⟩⟩

/-- **The K1 realization** in M2's `exists_realization` form (there: `gcd(n, deg T) = 1`). -/
theorem exists_realization3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) :
    ∃ (k L : Type) (_ : Field k) (_ : Field L) (_ : CharZero L) (_ : Differential L)
      (_ : Algebra ℚ L) (_ : Algebra k L) (x y : L),
      x′ = 1 ∧ Transcendental ℚ x ∧ y ^ C.n = Polynomial.aeval x (CPolynomial.toPoly f) ∧ y ≠ 0 ∧
      (∀ c : L, c′ = 0 → c ∈ Set.range (algebraMap k L)) ∧ (∀ c : k, (algebraMap k L c)′ = 0) ∧
      (∀ c : Fin C.n → Polynomial k, (∑ j, Polynomial.aeval x (c j) * y ^ (j : ℕ)) = 0 → c = 0) := by
  obtain ⟨L, i1, i2, i3, i4, ⟨R⟩⟩ := exists_algRealK1 C h
  have hf0 : CPolynomial.toPoly f ≠ 0 := by
    have hsq : sqfreeQ f = true := by
      unfold kumSqf at h; rw [hf] at h; simp only [Bool.and_eq_true] at h; exact h.1
    intro h0
    have := (Risch.AlgC.F2.sqfreeQ_iff f).1 hsq
    rw [h0] at this; exact not_squarefree_zero this
  have hy : R.y ^ C.n = Polynomial.aeval R.x (CPolynomial.toPoly f) := by
    have hc := R.curve
    rw [eval_curve hf, sub_eq_zero] at hc
    rw [aeval_def]; exact hc
  refine ⟨Qb, L, inferInstance, i1, i4, i2, inferInstance, i3, R.x, R.y, R.x_deriv,
    transcendental_x3 R, hy, ?_, fun c hc => ?_, R.const, indep_y3 R h⟩
  · intro hy0
    rw [hy0, zero_pow (by have := two_le_n_of_superF hf; omega)] at hy
    exact (transcendental_x3 R) ⟨_, hf0, hy.symm⟩
  · obtain ⟨k, hk⟩ := R.constants c hc
    exact ⟨k, hk⟩

end Risch.AlgC.M3

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M3
open scoped Differential

/-- `taylorDetR3` at `x = x₀` (M2-S3a on K1; the column count is not read). -/
theorem taylorDetR3_eval (n : ℕ) (f : PQ) (x₀ : ℚ) (h : f.eval x₀ ≠ 0) :
    (taylorDetR3 n f).denom.eval x₀ ≠ 0 ∧
      RatFunc.eval (RingHom.id ℚ) x₀ (taylorDetR3 n f) = detQ (taylorM n f x₀ 1 (kumGenus n f.natDegree)) := by
  unfold taylorDetR3
  exact se_detK _ _ (se_taylorM n f h _)

/-- M2-S3b on K1: `taylorDetR3(x) = y^e · det(Taylor coefficients)`; the matrix is square by
`holoIdx_length` (M3-S8), where M2 used `gcd = 1`. -/
theorem taylorDetR3_normal {L : Type} [Field L] [CharZero L] [Differential L] [Algebra ℚ L]
    (n : ℕ) (f : PQ) (hn2 : 2 ≤ n) (hd : 1 ≤ f.natDegree) (x y : L) (hx : x′ = 1)
    (hxt : Transcendental ℚ x)
    (hy : y ^ n = Polynomial.aeval x (CPolynomial.toPoly f)) (hy0 : y ≠ 0) :
    RatFunc.eval (algebraMap ℚ L) x (taylorDetR3 n f) =
      y ^ taylorExp n f.natDegree *
        (Matrix.of fun r k : Fin (holoIdx n f.natDegree).length =>
          PowerSeries.coeff (k : ℕ) (taylorPS (holoFn n f x y r))).det := by
  classical
  set ev := nm_ev x hxt
  set N := kumGenus n f.natDegree
  set H := holoIdx n f.natDegree
  have hN : H.length = N := holoIdx_length n f.natDegree hn2 hd
  set fL := CPolynomial.mapRingHom (algebraMap ℚ L) f
  set fR := CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) f
  have hPQ : fL.toPoly = fR.toPoly.map ev := by
    rw [CPolynomial.toPoly_mapRingHom, CPolynomial.toPoly_mapRingHom, Polynomial.map_map,
      nm_ev_comp]
  have h1 : RatFunc.eval (algebraMap ℚ L) x (taylorDetR3 n f) =
      Risch.GC.K.detK (Risch.GC.K.taylorMK n fL x 1 N) := by
    rw [nm_eval_eq x hxt, taylorDetR3, nm_detK_map]
    congr 1
    unfold Risch.GC.K.taylorMK
    rw [natDegree_mapRingHom, natDegree_mapRingHom, List.map_map]
    refine List.map_congr_left fun ij _ => ?_
    rw [Function.comp_apply, nm_taylorRowK_map ev n fR fL hPQ, nm_ev_X]
  rw [h1]
  set g : ℕ × ℕ → List L := fun ij =>
    (List.range N).map fun k => PowerSeries.coeff k (nm_tau (x ^ ij.1 * (y ^ ij.2)⁻¹))
  have h2 : Risch.GC.K.taylorMK n fL x 1 N =
      List.zipWith (fun c r => r.map (c * ·)) (H.map fun ij => y ^ ij.2) (H.map g) := by
    unfold Risch.GC.K.taylorMK
    rw [natDegree_mapRingHom, List.zipWith_map, List.zipWith_self]
    refine List.map_congr_left fun ij hij => ?_
    have hn : (n : L) ≠ 0 := by exact_mod_cast nm_holoIdx_n n _ ij hij
    obtain ⟨i, j⟩ := ij
    refine nm_sgetK_ext _ _ (by simp [g, nm_length_taylorRowK]) fun k hk => ?_
    rw [nm_length_taylorRowK] at hk
    rw [nm_row n hn f x y hx hy hy0 N i j k hk, List.map_map, nm_sgetK_range _ _ _ hk]
    rfl
  rw [h2, detK_scaleRows _ _ (by simp), prod_map_pow_snd, ← taylorExp]
  congr 1
  rw [Risch.G5.K.detK_eq_det_toMatK H.length (H.map g) (by simp) (fun r hr => by
    obtain ⟨ij, _, rfl⟩ := List.mem_map.1 hr
    simp [g, hN])]
  congr 1
  ext r k
  simp only [Risch.G5.K.toMatK, Matrix.of_apply]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, nm_sgetK_range _ _ _ (by omega)]
  rfl

/-- The shape facts of a K1 curve. -/
lemma kumSqf_shape {C : Curve} (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) :
    2 ≤ C.n ∧ 1 ≤ kumGenus C.n f.natDegree ∧ 2 ≤ f.natDegree := by
  have h' := h
  unfold kumSqf at h'
  rw [hf] at h'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  refine ⟨two_le_n_of_superF hf, h'.2, ?_⟩
  by_contra hlt
  have hg := h'.2
  unfold kumGenus at hg
  interval_cases h2 : f.natDegree
  · simp at hg; have := two_le_n_of_superF hf; omega
  · simp at hg

/-- **M3-K1-taylorDetR_ne_zero (`taylorDetR_ne_zero`; source: M2-S3c [new; 'Ŵ ≢ 0', M-2]).** Generated K1 text (ADR 0060 part 2). -/
theorem taylorDetR_ne_zero3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) :
    Risch.AlgC.M3.taylorDetR3 C.n f ≠ 0 := by
  obtain ⟨hn2, -, hd⟩ := kumSqf_shape h hf
  obtain ⟨k, L, _, _, _, _, _, _, x, y, hx, hxt, hy, hy0, hk, hkc, hirr⟩ :=
    exists_realization3 C h f hf
  intro h0
  have hN := taylorDetR3_normal C.n f hn2 (by omega) x y hx hxt hy hy0
  rw [h0, RatFunc.eval_zero, det_taylorPS] at hN
  have hW := wronskianD_ne_zero hk hkc (holoFn C.n f x y) (holoFn_linIndep C.n f x y hy0 hirr)
  have hfac : (∏ k : Fin (holoIdx C.n f.natDegree).length, (((k : ℕ).factorial : L))⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  exact (mul_ne_zero (pow_ne_zero _ hy0) (mul_ne_zero hfac hW)) hN.symm

/-- **M3-K1-exists_nonWeierA (`exists_nonWeierA`; source: M2-S3 [new; step a1, D4 [i]]).** Generated K1 text (ADR 0060 part 2). -/
theorem exists_nonWeierA3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) :
    ∃ k, Risch.AlgC.M3.nonWeierA3 C.n f (zOrder k) = true := by
  classical
  obtain ⟨-, -, hd⟩ := kumSqf_shape h hf
  have hR := taylorDetR_ne_zero3 C h f hf
  set r := taylorDetR3 C.n f
  have hf0 : CPolynomial.toPoly f ≠ 0 := by
    intro h0
    have : f.natDegree = 0 := by rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero]
    omega
  have hP : CPolynomial.toPoly f * r.num ≠ 0 := mul_ne_zero hf0 (RatFunc.num_ne_zero hR)
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ¬ (CPolynomial.toPoly f * r.num).IsRoot (z : ℚ) := by
    by_contra hall
    push Not at hall
    have hfin := (CPolynomial.toPoly f * r.num).roots.toFinset.finite_toSet
    have hinj : Function.Injective (fun z : ℤ => (z : ℚ)) := Int.cast_injective
    refine Set.infinite_univ (α := ℤ) (Set.Finite.subset (hfin.preimage hinj.injOn) fun z _ => ?_)
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP).2 (hall z)
  obtain ⟨k, hk⟩ := exists_zOrder_eq z
  refine ⟨k, ?_⟩
  rw [hk]
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, not_or] at hz
  have hfz : f.eval (z : ℚ) ≠ 0 := by rw [CPolynomial.eval_toPoly]; exact hz.1
  obtain ⟨hden, hval⟩ := taylorDetR3_eval C.n f z hfz
  unfold nonWeierA3
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hfz, ?_⟩
  rw [← hval, RatFunc.eval]
  refine div_ne_zero ?_ ?_
  · simpa [Polynomial.eval₂_id] using hz.2
  · simpa [Polynomial.eval₂_id] using hden

end Risch.AlgC.M2

import Risch.AlgC.M3.Norm
import Risch.AlgC.M1.ResZeroIff

/-!
# ADR 0060 stage S1: realizations through the normalization `w = y/Q`

Signed off with ADR 0060 v3 (2026-12-02), Appendix A part 1, verbatim:
* M3-S3 `normIn_real`, M3-S3b `normIn_real_inv`: realizations of `inp` and of `normIn inp` correspond
  (the same `x`, `y = Q(x)·w`);
* M3-S3c `mapAns_holds`: answers read back hold;
* M3-S3d `valid_normIn`: validity is preserved;
* M3-S11 `exists_algReal3`: realizations exist on `S₃`'s curves.

Both directions of M3-S3 rest on one identity, `y = Q(x)·w` with the same `x`. That identity needs only
`Q ≠ 0`, which holds for every `normSQ` output (`normSQ_facts`, including `T = 0`), so stage trigger T4
does not fire.

**Cyclic-specific** (ADR 0060 §11): the class's own normalization. Irreducibility on K1 goes through
Eisenstein at `S` on `wⁿ = S` (`checkEis_eisOf_kum`, `irreducible_supC`) and is transferred to
`yⁿ = S·Qⁿ` by `Y ↦ Q·Y` (`irreducible_of_normC`). These lemmas are cyclic-specific: class P replaces them.
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5
  Risch.NumField
open scoped Differential

local notation "tp" => CPolynomial.toPoly

set_option linter.unusedSectionVars false

/-! ## `normSQ` on every input -/

lemma yun_zero : Risch.Poly.yun (0 : PQ) = [0] := by decide +kernel

lemma normSQ_zero {n : ℕ} (hn : 2 ≤ n) {S Q : PQ} (h : normSQ n 0 = some (S, Q)) : S = 0 ∧ Q = 1 := by
  obtain ⟨-, hS, hQ⟩ := normSQ_eq h
  rw [yun_zero] at hS hQ
  refine ⟨?_, ?_⟩
  · rw [hS]; apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mul, pC, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly,
      CPolynomial.toPoly_zero]; simp
  · rw [hQ]; simp [Nat.div_eq_of_lt (by omega : 1 < n)]

/-- Every `normSQ` output has `T = S·Qⁿ` and `Q ≠ 0` (for `T = 0` too: `S = 0`, `Q = 1`). -/
lemma normSQ_facts {n : ℕ} (hn : 2 ≤ n) {T S Q : PQ} (h : normSQ n T = some (S, Q)) :
    T = S * Q ^ n ∧ Q ≠ 0 := by
  by_cases hT : T = 0
  · subst hT; obtain ⟨rfl, rfl⟩ := normSQ_zero hn h; simp
  · obtain ⟨h1, -, h3⟩ := normSQ_spec n T S Q hT h; exact ⟨h1, h3⟩

lemma normC_eq {C C' : Curve} {Q : PQ} (h : normC C = some (C', Q)) :
    ∃ T S, superF C = some T ∧ normSQ C.n T = some (S, Q) ∧ C' = supC C.n S := by
  unfold normC at h
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Option.map_eq_some_iff] at h
    obtain ⟨⟨S, Q'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨T, S, rfl, h1, rfl⟩

lemma normIn_eq {inp : AlgInput} {C' : Curve} {Q : PQ} (h : normC inp.C = some (C', Q)) :
    normIn inp = ⟨C', (List.range inp.num.length).map fun i => inp.num.getD i 0 * Q ^ i, inp.den⟩ := by
  unfold normIn; rw [h]

/-! ## Evaluation in a realization -/

section Eval

variable {inp inp' : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma ratHom_eq : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L :=
  RingHom.ext_rat _ _

lemma vx_mul (R : AlgReal inp Ck L) (p q : PQ) : R.vx (p * q) = R.vx p * R.vx q := by
  simp [AlgReal.vx, CPolynomial.toPoly_mul, eval₂_mul]

lemma vx_pow (R : AlgReal inp Ck L) (p : PQ) (k : ℕ) : R.vx (p ^ k) = R.vx p ^ k := by
  simp [AlgReal.vx, CPolynomial.toPoly_pow, eval₂_pow]

/-- `p(x) ≠ 0` for `p ≠ 0`, in every realization (`x` is transcendental over the constants). -/
lemma vx_ne_zero3 (R : AlgReal inp Ck L) {p : PQ} (hp : p ≠ 0) : R.vx p ≠ 0 := by
  have h := R.aeval_x_ne_zero_Ck (p := (tp p).map (algebraMap ℚ Ck))
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 (Risch.Poly.toPoly_ne_zero hp))
  rwa [aeval_def, eval₂_map, ratHom_eq] at h

/-- `p(x)` lies in every intermediate field containing `x`. -/
lemma vx_mem (R : AlgReal inp Ck L) (F : IntermediateField Ck L) (hx : R.x ∈ F) (p : PQ) :
    R.vx p ∈ F := by
  unfold AlgReal.vx
  induction tp p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial k a =>
    rw [eval₂_monomial, ← ratHom_eq (Ck := Ck) (L := L), RingHom.comp_apply]
    exact mul_mem (IntermediateField.algebraMap_mem F (algebraMap ℚ Ck a)) (pow_mem hx k)

/-- The polynomial of a coefficient list at `z = ρ`, over `Ck`. -/
noncomputable def kpoly (ρ : Ck) (a : List PQ) : Ck[X] :=
  ∑ j ∈ Finset.range a.length, monomial j (cval ρ (a.getD j 0))

lemma coeff_kpoly (ρ : Ck) (a : List PQ) (j : ℕ) : (kpoly ρ a).coeff j = cval ρ (a.getD j 0) := by
  simp only [kpoly, finset_sum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [List.getD_eq_default _ _ h]; simp [cval, CPolynomial.toPoly_zero]

lemma kx_eq_kpoly (R : AlgReal inp Ck L) (ρ : Ck) (a : List PQ) :
    R.kx ρ a = (kpoly ρ a).eval₂ (algebraMap Ck L) R.x := by
  simp [AlgReal.kx, kpoly, eval₂_finset_sum, eval₂_monomial]

lemma cval_add (ρ : Ck) (p q : PQ) : cval ρ (p + q) = cval ρ p + cval ρ q := by
  simp [cval, CPolynomial.toPoly_add, eval₂_add]

lemma cval_mul (ρ : Ck) (p q : PQ) : cval ρ (p * q) = cval ρ p * cval ρ q := by
  simp [cval, CPolynomial.toPoly_mul, eval₂_mul]

lemma cval_pC (ρ : Ck) (c : ℚ) : cval ρ (pC c) = algebraMap ℚ Ck c := by
  simp [cval, pC, CPolynomial.C_toPoly]

lemma cval_sum_range (ρ : Ck) (f : ℕ → PQ) (m : ℕ) :
    cval ρ ((List.range m).map f).sum = ∑ i ∈ Finset.range m, cval ρ (f i) := by
  induction m with
  | zero => simp [cval, CPolynomial.toPoly_zero]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, cval_add, ih, Finset.sum_range_succ]; simp

/-- `xmulQ` is multiplication by `Q(x)`. -/
lemma kx_xmulQ (R : AlgReal inp Ck L) (ρ : Ck) (a : List PQ) (Q : PQ) :
    R.kx ρ (xmulQ a Q) = R.kx ρ a * R.vx Q := by
  set Qc : Ck[X] := (tp Q).map (algebraMap ℚ Ck)
  have hvx : R.vx Q = Qc.eval₂ (algebraMap Ck L) R.x := by
    simp only [Qc, AlgReal.vx, eval₂_map, ratHom_eq]
  have hpoly : kpoly ρ (xmulQ a Q) = kpoly ρ a * Qc := by
    ext m
    rw [coeff_kpoly, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_kpoly, Qc, coeff_map]
    by_cases hm : m < a.length + Q.natDegree
    · rw [xmulQ, List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range,
        cval_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cval_mul, cval_pC, CPolynomial.coeff_toPoly]
    · rw [List.getD_eq_default _ _ (by simp [xmulQ]; omega)]
      simp only [cval, CPolynomial.toPoly_zero, eval₂_zero]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [Finset.mem_range] at hj
      by_cases hja : j < a.length
      · have : (tp Q).coeff (m - j) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [← CPolynomial.natDegree_toPoly]; omega
        rw [this, map_zero, mul_zero]
      · rw [List.getD_eq_default _ _ (by omega)]
        simp [CPolynomial.toPoly_zero]
  rw [kx_eq_kpoly, kx_eq_kpoly, hpoly, eval₂_mul, hvx]

/-- `toYE`'s coefficients. -/
lemma toYE_num_getD (Q : PQ) (a : AElt) {k : ℕ} (hk : k < a.num.length) :
    (toYE Q a).num.getD k [] = xmulQ (a.num.getD k []) (Q ^ (a.num.length - 1 - k)) := by
  simp only [toYE]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

/-- **The one identity:** with the same `x` and `y = Q(x)·w`, reading `a` at `w` is reading
`toYE Q a` at `y`. -/
lemma eval_toYE (R : AlgReal inp Ck L) (R' : AlgReal inp' Ck L) (Q : PQ) (hx : R'.x = R.x)
    (hq : R.vx Q ≠ 0) (hy : R.y = R.vx Q * R'.y) (ρ : Ck) (a : AElt) :
    R'.eval ρ a = R.eval ρ (toYE Q a) := by
  have hkx : ∀ l, R'.kx ρ l = R.kx ρ l := fun l => by simp [AlgReal.kx, hx]
  set q := R.vx Q
  set M := a.num.length - 1
  have hnum : ∑ i ∈ Finset.range (toYE Q a).num.length, R.kx ρ ((toYE Q a).num.getD i []) * R.y ^ i =
      q ^ M * ∑ i ∈ Finset.range a.num.length, R.kx ρ (a.num.getD i []) * R'.y ^ i := by
    rw [Finset.mul_sum]
    have hl : (toYE Q a).num.length = a.num.length := by simp [toYE]
    rw [hl]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [toYE_num_getD Q a hk, kx_xmulQ, vx_pow, hy, mul_pow]
    have hkM : M = (a.num.length - 1 - k) + k := by omega
    rw [hkM, pow_add]; ring
  simp only [AlgReal.eval, hkx]
  rw [hnum, toYE, kx_xmulQ, vx_pow]
  simp only [M] at *
  rw [mul_comm (R.kx ρ a.den), mul_div_mul_left _ _ (pow_ne_zero _ hq)]

/-- The integrand is the same. -/
lemma gVal_normIn {C' : Curve} {Q : PQ} (hn : normC inp.C = some (C', Q)) (R : AlgReal inp Ck L)
    (R' : AlgReal (normIn inp) Ck L) (hx : R'.x = R.x) (hy : R.y = R.vx Q * R'.y) :
    R'.gVal = R.gVal := by
  have hvx : ∀ p, R'.vx p = R.vx p := fun p => by simp [AlgReal.vx, hx]
  have hnum : (normIn inp).num = (List.range inp.num.length).map fun i => inp.num.getD i 0 * Q ^ i := by
    rw [normIn_eq hn]
  have hden : (normIn inp).den = inp.den := by rw [normIn_eq hn]
  simp only [AlgReal.gVal, hvx]
  rw [hnum, hden]
  simp only [List.length_map, List.length_range]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range, vx_mul, vx_pow,
    hy, mul_pow]; ring

end Eval

/-! ## M3-S3, M3-S3b -/

section Real

variable {inp : AlgInput} {C' : Curve} {Q : PQ} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma eval_curve {C : Curve} {T : PQ} (hT : superF C = some T) (x y : L) :
    C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y =
      y ^ C.n - (tp T).eval₂ (algebraMap ℚ L) x := by
  rw [toPoly_of_superF C hT]; simp [eval₂_sub, eval₂_X_pow, eval₂_C]

/-- The normalized realization: the same `x`, `w = y/Q(x)`. -/
noncomputable def toNorm (hn : normC inp.C = some (C', Q)) (R : AlgReal inp Ck L) :
    AlgReal (normIn inp) Ck L where
  x := R.x
  y := R.y / R.vx Q
  x_deriv := R.x_deriv
  curve := by
    obtain ⟨T, S, hT, hSQ, rfl⟩ := normC_eq hn
    have hn2 := two_le_n_of_superF hT
    obtain ⟨hTSQ, hQ0⟩ := normSQ_facts hn2 hSQ
    have hq := vx_ne_zero3 R hQ0
    have hc := R.curve
    rw [eval_curve hT, sub_eq_zero] at hc
    rw [normIn_eq hn, eval_curve (superF_supC hn2 S), sub_eq_zero]
    show (R.y / R.vx Q) ^ inp.C.n = R.vx S
    rw [div_pow, hc]
    have : R.vx T = R.vx S * R.vx Q ^ inp.C.n := by
      show R.vx T = _; rw [hTSQ, vx_mul, vx_pow]
    show R.vx T / _ = _
    rw [this, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
  const := R.const
  constants := R.constants
  gen := by
    obtain ⟨T, S, hT, hSQ, -⟩ := normC_eq hn
    have hQ0 := (normSQ_facts (two_le_n_of_superF hT) hSQ).2
    have hq := vx_ne_zero3 R hQ0
    rw [eq_top_iff, ← R.gen, IntermediateField.adjoin_le_iff]
    have hx : R.x ∈ IntermediateField.adjoin Ck ({R.x, R.y / R.vx Q} : Set L) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    rintro z (rfl | rfl)
    · exact hx
    · have h := mul_mem (vx_mem R _ hx Q)
        (IntermediateField.subset_adjoin Ck ({R.x, R.y / R.vx Q} : Set L) (by simp : R.y / R.vx Q ∈ _))
      rwa [mul_div_cancel₀ _ hq] at h

lemma toNorm_facts (hn : normC inp.C = some (C', Q)) (R : AlgReal inp Ck L) :
    (toNorm hn R).x = R.x ∧ R.vx Q ≠ 0 ∧ R.y = R.vx Q * (toNorm hn R).y := by
  obtain ⟨T, S, hT, hSQ, -⟩ := normC_eq hn
  have hq := vx_ne_zero3 R (normSQ_facts (two_le_n_of_superF hT) hSQ).2
  exact ⟨rfl, hq, by show R.y = R.vx Q * (R.y / R.vx Q); field_simp⟩

/-- The realization read back: the same `x`, `y = Q(x)·w`. -/
noncomputable def ofNorm (hn : normC inp.C = some (C', Q)) (R' : AlgReal (normIn inp) Ck L) :
    AlgReal inp Ck L where
  x := R'.x
  y := R'.vx Q * R'.y
  x_deriv := R'.x_deriv
  curve := by
    obtain ⟨T, S, hT, hSQ, rfl⟩ := normC_eq hn
    have hn2 := two_le_n_of_superF hT
    obtain ⟨hTSQ, -⟩ := normSQ_facts hn2 hSQ
    have hc := R'.curve
    have hC : (normIn inp).C = supC inp.C.n S := by rw [normIn_eq hn]
    rw [hC, eval_curve (superF_supC hn2 S), sub_eq_zero] at hc
    rw [eval_curve hT, sub_eq_zero]
    show (R'.vx Q * R'.y) ^ inp.C.n = R'.vx T
    rw [mul_pow, show R'.y ^ inp.C.n = R'.vx S from hc, hTSQ, vx_mul, vx_pow]; ring
  const := R'.const
  constants := R'.constants
  gen := by
    obtain ⟨T, S, hT, hSQ, -⟩ := normC_eq hn
    have hQ0 := (normSQ_facts (two_le_n_of_superF hT) hSQ).2
    have hq := vx_ne_zero3 R' hQ0
    rw [eq_top_iff, ← R'.gen, IntermediateField.adjoin_le_iff]
    have hx : R'.x ∈ IntermediateField.adjoin Ck ({R'.x, R'.vx Q * R'.y} : Set L) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    rintro z (rfl | rfl)
    · exact hx
    · have h := div_mem
        (IntermediateField.subset_adjoin Ck ({R'.x, R'.vx Q * R'.y} : Set L) (by simp : R'.vx Q * R'.y ∈ _))
        (vx_mem R' _ hx Q)
      rwa [mul_div_cancel_left₀ _ hq] at h

/-- **M3-S3. Realizations of `inp` are realizations of `normIn inp`** (`w = y/Q`), with the same
integrand and the element map `toYE`. -/
theorem normIn_real {inp : AlgInput} {C' : Curve} {Q : PQ} (hn : normC inp.C = some (C', Q))
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    ∃ R' : AlgReal (normIn inp) Ck L, R'.gVal = R.gVal ∧
      ∀ (ρ : Ck) (a : AElt), R.kx ρ (toYE Q a).den ≠ 0 → R'.eval ρ a = R.eval ρ (toYE Q a) := by
  obtain ⟨hx, hq, hy⟩ := toNorm_facts hn R
  exact ⟨toNorm hn R, gVal_normIn hn R _ hx hy, fun ρ a _ => eval_toYE R _ Q hx hq hy ρ a⟩

/-- **M3-S3b. And conversely** (`y = Q·w`). -/
theorem normIn_real_inv {inp : AlgInput} {C' : Curve} {Q : PQ} (hn : normC inp.C = some (C', Q))
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R' : AlgReal (normIn inp) Ck L) :
    ∃ R : AlgReal inp Ck L, R'.gVal = R.gVal ∧
      ∀ (ρ : Ck) (a : AElt), R.kx ρ (toYE Q a).den ≠ 0 → R'.eval ρ a = R.eval ρ (toYE Q a) := by
  obtain ⟨T, S, hT, hSQ, -⟩ := normC_eq hn
  have hq : (ofNorm hn R').vx Q ≠ 0 :=
    vx_ne_zero3 (ofNorm hn R') (normSQ_facts (two_le_n_of_superF hT) hSQ).2
  have hx : R'.x = (ofNorm hn R').x := rfl
  have hy : (ofNorm hn R').y = (ofNorm hn R').vx Q * R'.y := rfl
  exact ⟨ofNorm hn R', gVal_normIn hn _ R' hx hy, fun ρ a _ => eval_toYE _ R' Q hx hq hy ρ a⟩

end Real

/-! ## M3-S3c -/

/-- **M3-S3c. Answers read back hold:** an answer on `normIn inp` that holds in every realization of
`normIn inp` holds, read back, in every realization of `inp`. -/
theorem mapAns_holds {inp : AlgInput} {C' : Curve} {Q : PQ} (hn : normC inp.C = some (C', Q))
    (r : AlgResult2 (normIn inp))
    (hr : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R' : AlgReal (normIn inp) Ck L), r.Holds R')
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (mapAns inp Q r).Holds R := by
  obtain ⟨hx, hq, hy⟩ := toNorm_facts hn R
  set R' := toNorm hn R
  have hg := gVal_normIn hn R R' hx hy
  have hev : ∀ ρ a, R'.eval ρ a = R.eval ρ (toYE Q a) := fun ρ a => eval_toYE R R' Q hx hq hy ρ a
  have hkx : ∀ ρ (a : AElt), R.kx ρ (toYE Q a).den = R'.kx ρ a.den * R.vx Q ^ (a.num.length - 1) := by
    intro ρ a
    rw [toYE, kx_xmulQ, vx_pow]
    simp [AlgReal.kx, hx]
  have h := hr Ck L R'
  cases r with
  | integral a =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨fun b hb => ?_, ?_, fun b hb ρ hρ cu hcu => ?_, ?_⟩
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact h1 b' hb'
    · rw [hkx]; exact mul_ne_zero h2 (pow_ne_zero _ hq)
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      obtain ⟨cu', hcu', rfl⟩ := List.mem_map.1 hcu
      obtain ⟨h5, h6⟩ := h3 b' hb' ρ hρ cu' hcu'
      exact ⟨by rw [hkx]; exact mul_ne_zero h5 (pow_ne_zero _ hq), by rw [← hev]; exact h6⟩
    · show R.gVal = (R.eval 0 (toYE Q a.v))′ + _
      rw [← hg, h4, ← hev, List.map_map]
      congr 2
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp, blockVal, List.map_map]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      congr 1
      refine List.map_congr_left fun cu _ => ?_
      simp only [Function.comp, hev]
  | notElementary =>
    show ¬ HasElementaryIntegralAnyConstants L R.gVal
    rw [← hg]; exact h
  | refused w => trivial

/-! ## M3-S3d and M3-S11: irreducibility (cyclic-specific) -/

/-- **Cyclic-specific.** On a K1 curve `yⁿ = T` (`T` squarefree, genus `≥ 1`) the Eisenstein witness
at `π = T` passes: M1-S1 (`checkEis_eisOf`) with `kumSqf` for `superM1` (the genus bound gives
`deg T ≥ 2`). -/
theorem checkEis_eisOf_kum (C : Curve) (h : kumSqf C = true) : checkEis C (eisOf C) = true := by
  unfold kumSqf at h
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsq, hg1⟩ := h
    have hd : 2 ≤ T.natDegree := by
      unfold kumGenus at hg1
      by_contra hlt
      interval_cases h2 : T.natDegree
      · simp at hg1; omega
      · simp at hg1
    unfold superF at hT
    split_ifs at hT with hV
    obtain ⟨hValid, hdrop⟩ := Bool.and_eq_true_iff.1 hV
    cases hT
    have hb := CPolynomial.normXgcd_bezout (-(C.low.getD 0 0))
      (CPolynomial.derivative (-(C.low.getD 0 0))) 0
    simp only [CPolynomial.Bezout] at hb
    unfold sqfreeQ at hsq
    rw [beq_iff_eq] at hsq
    unfold eisOf
    rw [superF, if_pos hV]
    simp only [checkEis, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨by omega, hValid⟩, ?_⟩, ?_⟩, ?_⟩, by ring⟩
    · show C.low.getD 0 0 = _; ring
    · intro i hi
      by_cases h0 : i = 0
      · exact Or.inl h0
      · right
        have hz : C.low.getD i 0 = 0 := by
          rw [List.all_eq_true] at hdrop
          rcases Nat.lt_or_ge i C.low.length with hl | hl
          · have hm : C.low.getD i 0 ∈ C.low.drop 1 := by
              rw [List.getD_eq_getElem _ _ hl, List.mem_iff_getElem]
              exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
            simpa using hdrop _ hm
          · exact List.getD_eq_default _ _ hl
        show C.low.getD i 0 = _
        rw [hz]; simp [lget]
    · rw [← hb, hsq]

/-- **Cyclic-specific.** `Y ↦ c·Y` (`c ≠ 0`) and a unit factor preserve irreducibility:
`Yⁿ − s·cⁿ = cⁿ·((Y/c)ⁿ − s)`. -/
lemma irreducible_pow_sub_mul_pow {K : Type*} [Field K] (n : ℕ) (s c : K) (hc : c ≠ 0)
    (h : Irreducible (X ^ n - Polynomial.C s : K[X])) :
    Irreducible (X ^ n - Polynomial.C (s * c ^ n) : K[X]) := by
  set e := algEquivOfCompEqX (Polynomial.C c⁻¹ * X) (Polynomial.C c * X)
    (by simp [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc])
    (by simp [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc])
  have he : e (X ^ n - Polynomial.C s) = Polynomial.C (c⁻¹ ^ n) * (X ^ n - Polynomial.C (s * c ^ n)) := by
    simp only [e, algEquivOfCompEqX_apply, map_sub, map_pow, aeval_X, aeval_C, algebraMap_eq]
    rw [mul_pow, ← Polynomial.C_pow, mul_sub, ← Polynomial.C_mul,
      show c⁻¹ ^ n * (s * c ^ n) = s by rw [mul_comm s, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]]
  have := (MulEquiv.irreducible_iff e).2 h
  rw [he] at this
  exact (irreducible_isUnit_mul (isUnit_C.2 (pow_ne_zero _ (inv_ne_zero hc)).isUnit)).1 this

/-- **Cyclic-specific.** The original curve `yⁿ = S·Qⁿ` is irreducible over `ℚ(x)` when `wⁿ = S` is. -/
lemma irreducible_of_normC {C C' : Curve} {Q : PQ} (hn : normC C = some (C', Q))
    (h : Irreducible C'.toPolyK) : Irreducible C.toPolyK := by
  obtain ⟨T, S, hT, hSQ, rfl⟩ := normC_eq hn
  have hn2 := two_le_n_of_superF hT
  obtain ⟨hTSQ, hQ0⟩ := normSQ_facts hn2 hSQ
  set ι := algebraMap ℚ[X] (RatFunc ℚ)
  have hK : ∀ (C₀ : Curve) (f : PQ), superF C₀ = some f →
      C₀.toPolyK = X ^ C₀.n - Polynomial.C (ι (tp f)) := fun C₀ f hf => by
    rw [Curve.toPolyK, toPoly_of_superF C₀ hf]; simp [Polynomial.map_sub, ι]
  rw [hK _ _ (superF_supC hn2 S)] at h
  rw [hK _ _ hT, hTSQ, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, map_mul, map_pow]
  exact irreducible_pow_sub_mul_pow _ _ _
    ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 (Risch.Poly.toPoly_ne_zero hQ0)) h

/-- **M3-S3d. Validity is preserved** both ways on the scope. -/
theorem valid_normIn (inp : AlgInput) (h : kumIn inp.C = true) :
    inp.Valid ↔ (normIn inp).Valid := by
  unfold kumIn at h
  cases hn : normC inp.C with
  | none => simp [hn] at h
  | some cq =>
    obtain ⟨C', Q⟩ := cq
    simp only [hn] at h
    obtain ⟨T, S, hT, hSQ, rfl⟩ := normC_eq hn
    have hn2 := two_le_n_of_superF hT
    have hirr' : Irreducible (supC inp.C.n S).toPolyK :=
      irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ h)
    have hirr : Irreducible inp.C.toPolyK := irreducible_of_normC hn hirr'
    have hV : inp.C.Valid = true := (superF_valid hT).1
    have hV' : (supC inp.C.n S).Valid = true := (superF_valid (superF_supC hn2 S)).1
    rw [normIn_eq hn]
    exact ⟨fun ⟨_, _, hd⟩ => ⟨hV', hirr', hd⟩, fun ⟨_, _, hd⟩ => ⟨hV, hirr, hd⟩⟩

/-- **M3-S11 (L-5 on `S₃`; checklist 10).** Realizations exist for every input whose curve
normalizes to a K1 curve (`AlgebraicClosure ℚ` and the function field of `yⁿ = T`, irreducible over
`ℚ̄(x)` by Eisenstein at a factor of `S`), so `CompleteOn2.sound` is not vacuous on `S₃`. -/
theorem exists_algReal3 (inp : AlgInput) (hk : kumIn inp.C = true) :
    ∃ (Ck L : Type) (_ : Field Ck) (_ : IsAlgClosed Ck) (_ : CharZero Ck) (_ : Field L)
      (_ : Differential L) (_ : Algebra Ck L) (_ : CharZero L), Nonempty (AlgReal inp Ck L) := by
  unfold kumIn at hk
  cases hn : normC inp.C with
  | none => simp [hn] at hk
  | some cq =>
    obtain ⟨C', Q⟩ := cq
    simp only [hn] at hk
    have hC' : (normIn inp).C = C' := by rw [normIn_eq hn]
    obtain ⟨L, i1, i2, i3, i4, ⟨G⟩⟩ := exists_gReal_of (inp := gin (normIn inp))
      (irreducible_of_checkEis (normIn inp).C _ (checkEis_eisOf_kum _ (hC' ▸ hk)) (AlgebraicClosure ℚ))
    let R' : AlgReal (normIn inp) (AlgebraicClosure ℚ) L :=
      ⟨G.x, G.y, G.x_deriv, G.curve, G.const, G.constants, G.gen⟩
    obtain ⟨R, -⟩ := normIn_real_inv hn R'
    exact ⟨AlgebraicClosure ℚ, L, inferInstance, inferInstance, inferInstance, i1, i2, i3, i4, ⟨R⟩⟩

end Risch.AlgC.M3

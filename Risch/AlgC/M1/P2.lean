import Risch.AlgC.M1.P1
import Risch.GC.Div.G4a
import Risch.GC.Div.G3b
import Risch.G5.IntBasis

/-!
# ADR 0054 stage P2: integral bases in closed form, the entry points

M1-D7a–D7d (`checkC01`, `mcDiag`, `infA`, `biInf`, `mcPow`, `mcInf`), M1-S4, M1-S4b, M1-S4c,
M1-D18a–D18c (`checkSuppP`, `checkLP`, `checkPrinP`), M1-S16 (`prinP_sound`), M1-S17 (`LP_basis`);
statements and definitions verbatim from ADR 0054 Appendix A (v3). The entry points' soundness goes
through `SuppFacts` (`Risch/GC/Div/G3a.lean`), `LSpec` and `checkPrinRest`: what the signed-off
checkers' soundness proofs read, with the global maximality as the span equality (M1-S4).
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain Polynomial
open scoped Differential

/-! ### P2. Integral bases, both sides, in closed form (review H-1 option (a), M-1)

The signed-off checkers (`checkSupp`, `checkL`, `checkPrin`) are **unchanged**. Milestone 1 calls
new entry points that take the closed-form bases, `powB` at the finite places and `biInf` at
infinity, with computed structure constants `mcPow`, `mcInf` checked by Round-2's cheap parts
(c0) and (c1). Their soundness goes through the span equality (M1-S4) and the local maximality at
infinity (M1-S4b) in place of `checkMax` / `checkMaxAt`'s (c2)–(c5). -/

/-- **M1-D7a. Round-2's (c0) and (c1)** (verbatim from `checkMaxAt`, `GC/Defs`): shape, nonzero
denominators, `det ≠ 0`, `1` in the span with coordinates `c.one`, and closure under
multiplication with structure constants `c.m`. These are what `checkPrin` reads (`prodCoords`,
`mc.one`; review H-1). -/
def checkC01 (C : Curve) (B : OrderBasis) (c : MaxCert) : Bool :=
  let n := C.n
  let num (j : ℕ) : List PQ := B.num.getD j []
  let dall := denExcept B n n
  -- (c0) shape, nonzero denominators, det ≠ 0, 1 in the span
  C.Valid && B.num.length == n && B.den.length == n &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  mdet ((List.range n).map fun i => (List.range n).map fun j => lget (num j) i) n != 0 &&
  leqN n ((List.range n).foldl (fun acc j =>
      ladd acc (lscale (lget c.one j * denExcept B n j) (num j))) []) [dall] &&
  -- (c1) closure under multiplication
  (List.range n).all (fun i => (List.range n).all fun j =>
    leqN n (lscale dall (yreduce n C.low (lmul (num i) (num j))))
      (lscale (lget B.den i * lget B.den j) ((List.range n).foldl (fun acc k =>
        ladd acc (lscale (m3 c i j k * denExcept B n k) (num k))) [])))

/-- `U / tᵉ` for `tᵉ ∣ U` (drop the `e` lowest coefficients). -/
def pshift (U : PQ) (e : ℕ) : PQ :=
  ((List.range (U.natDegree + 1 - e)).map fun i => pC (U.coeff (i + e)) * pX ^ i).sum

/-- The coordinate vector `c·e_k` of length `n`. -/
def uvec (n k : ℕ) (c : PQ) : List PQ := (List.range n).map fun i => if i = k then c else 0

/-- **M1-D7b. Structure constants of a diagonal basis** `bᵢ = wⁱ/t^{aᵢ}` on `wⁿ = U`
(`a₀ = 0`): `bᵢbⱼ = t^{a_{i+j} − aᵢ − aⱼ} b_{i+j}` for `i + j < n`, else
`(U/t^{aᵢ + aⱼ − a_k}) b_k` with `k = i + j − n`. -/
def mcDiag (n : ℕ) (U : PQ) (a : List ℕ) : MaxCert :=
  { (default : MaxCert) with
    one := [1]
    m := (List.range n).map fun i => (List.range n).map fun j =>
      if i + j < n then uvec n (i + j) (pX ^ (a.getD (i + j) 0 - a.getD i 0 - a.getD j 0))
      else uvec n (i + j - n) (pshift U (a.getD i 0 + a.getD j 0 - a.getD (i + j - n) 0)) }

/-- **M1-D7c. The exponents at infinity** `aᵢ = ⌊i·r/n⌋`, `r = n·⌈d/n⌉ − d` (Trager §2.3, p. 29,
with p. 30's `dᵢ`; review M-1). -/
def infA (C : Curve) : List ℕ :=
  match superF C with
  | some T => (List.range C.n).map fun i => i * (C.n * C.infExp - T.natDegree) / C.n
  | none => []

/-- **M1-D7d. The closed-form bases and their structure constants:** `powB` with `mcPow` at the
finite places; `biInf = {wⁱ/t^{aᵢ}}` with `mcInf` on `C.atInf` (`wⁿ = −low₀(C.atInf)`). -/
def biInf (C : Curve) : OrderBasis := ⟨(powB C.n).num, (infA C).map fun a => pX ^ a⟩

def mcPow (C : Curve) : MaxCert :=
  match superF C with
  | some T => mcDiag C.n T (List.replicate C.n 0)
  | none => default

def mcInf (C : Curve) : MaxCert := mcDiag C.n (-(C.atInf.low.getD 0 0)) (infA C)

/-- On G5's curves `T` is squarefree (from `sqfreeQ`'s Bézout identity). -/
lemma squarefree_of_superM1 {C : Curve} (h : superM1 C = true) :
    ∃ f, superF C = some f ∧ Squarefree (CPolynomial.toPoly f) := by
  unfold superM1 at h
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true] at h
    refine ⟨T, rfl, ?_⟩
    have hb := CPolynomial.normXgcd_bezout T (CPolynomial.derivative T) 0
    simp only [CPolynomial.Bezout] at hb
    have hsq := h.2
    unfold sqfreeQ at hsq
    rw [beq_iff_eq] at hsq
    refine squarefree_of_bezout T ⟨(CPolynomial.normXgcd T (CPolynomial.derivative T)).2.1,
      (CPolynomial.normXgcd T (CPolynomial.derivative T)).2.2⟩ ?_
    exact (hb.symm.trans hsq :)

/-- The power basis's `j`-th element is `yʲ`. -/
lemma powB_elem (C : Curve) [Fact (Irreducible C.toPolyK)] (j : Fin C.n) :
    (powB C.n).elem C j = yF C ^ (j : ℕ) := by
  have hnum : ∀ i, lget ((powB C.n).num.getD j []) i = if (j : ℕ) = i ∧ i < C.n then 1 else 0 := by
    intro i
    simp only [powB, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2,
      Option.map_some, Option.getD_some]
    by_cases hi : i < C.n
    · simp [hi]
    · simp [hi]
  have hden : lget (powB C.n).den j = 1 := by
    simp [powB, lget, List.getD_eq_getElem?_getD, j.2]
  rw [OrderBasis.elem, hden, CPolynomial.toPoly_one, map_one, map_one, inv_one, mul_one]
  rw [Finset.sum_eq_single (j : ℕ)]
  · rw [hnum]; simp [j.2]
  · intro i _ hij
    rw [hnum, if_neg (by omega), CPolynomial.toPoly_zero, map_zero, map_zero, zero_mul]
  · intro hj; exact absurd (Finset.mem_range.2 j.2) hj

/-- An integral element has polynomial coordinates in `1, y, …, y^{n−1}` (`inR_of_regular`'s
argument from integrality). -/
lemma inR_of_integral (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (hsq : Squarefree (CPolynomial.toPoly f))
    (z : FF C) (hzint : IsIntegral ℚ[X] z) : ∃ b : Fin C.n → Polynomial ℚ, InR C z b := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  set F := CPolynomial.toPoly f
  have hF0 : F ≠ 0 := hsq.ne_zero
  obtain ⟨c, hc, hdisc⟩ := discr_pbY C hf
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin (RatFunc ℚ) (B := pbY C)
    (by rw [pbY_gen]; exact G5.isIntegral_yF C) hzint
  rw [hdisc, pbY_gen, algebraMap_smul] at h1
  have hmem := mem_adjoin_of_smul C hf hsq _ (mul_ne_zero (Polynomial.C_ne_zero.2 hc)
    (pow_ne_zero _ hF0)) (fun q hq hqd => hq.dvd_of_dvd_pow
      ((Polynomial.isUnit_C.2 (Ne.isUnit hc)).dvd_mul_left.1 hqd)) z hzint h1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  have hdegT : C.toPoly.natDegree = C.n := by
    rw [toPoly_of_superF C hf, Polynomial.natDegree_X_pow_sub_C]
  have hQ : aeval (yF C) (P %ₘ C.toPoly) = z := by
    rw [aeval_modByMonic_eq_self_of_root (aeval_yF_toPoly C)]; exact hP
  have hdeg : (P %ₘ C.toPoly).natDegree < C.n := by
    have := natDegree_modByMonic_lt P (G5.toPoly_monic C) (fun h => by
      have := congrArg Polynomial.natDegree h; rw [hdegT, natDegree_one] at this; omega)
    rwa [hdegT] at this
  refine ⟨fun k => (P %ₘ C.toPoly).coeff k, ?_⟩
  unfold InR
  rw [← hQ, aeval_eq_sum_range' hdeg, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]

/-- `powB_span` from its inputs (generalized in place, ADR 0060 S3). -/
theorem powB_span_of (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f)) :
    (powB C.n).span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  apply le_antisymm
  · rw [OrderBasis.span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [powB_elem]
    exact (integralClosure (Polynomial ℚ) (FF C)).pow_mem (G5.isIntegral_yF C) _
  · intro z hz
    obtain ⟨b, hb⟩ := inR_of_integral C f hf hsq z hz
    rw [hb, OrderBasis.span]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ← powB_elem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **M1-S4 (P2, finite places).** On G5's curves the power basis spans the integral closure of
`ℚ[x]` (Trager's Proposition, p. 30, with squarefree `T`: `dᵢ = 1`; from G5's `inR_of_regular`). -/
theorem powB_span (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) :
    (powB C.n).span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  obtain ⟨f, hf, hsq⟩ := squarefree_of_superM1 h
  exact powB_span_of C hf hsq

/- M1-S4b (`biInf_max`) left M1⁰ by ADR 0054 amendment A (lead, 2026-11-22): M1-S16/S17 do not
need it; it moves to the first milestone-1 stage that consumes it. -/


local notation "tp" => CPolynomial.toPoly

section C01

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- Two coordinate lists of length `≤ n` with the same value in `FF C` pass `leqN`
(`1, y, …, y^{n−1}` are linearly independent over `ℚ(x)`). -/
lemma leqN_of_yval (hv : C.low.length = C.n) {u v : List PQ} (hu : u.length ≤ C.n)
    (hv' : v.length ≤ C.n) (h : yval C u = yval C v) : leqN C.n u v = true := by
  have e : ∑ i ∈ Finset.range C.n,
      (algebraMap ℚ[X] (RatFunc ℚ) (tp (lget u i) - tp (lget v i))) • yF C ^ i = 0 := by
    rw [yval_eq_sum C u C.n hu, yval_eq_sum C v C.n hv'] at h
    simp only [map_sub, Finset.sum_sub_distrib, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, sub_mul]
    rw [h, sub_self]
  have hz := powers_indep C hv _ e
  simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨⟨fun i hi => ?_, hu⟩, hv'⟩
  have := hz i hi
  rw [map_sub, sub_eq_zero] at this
  exact CPolynomial.toPoly_injective (IsFractionRing.injective _ _ this)

lemma length_foldl_ladd (g : ℕ → List PQ) (N : ℕ) :
    ∀ n, (∀ k < n, (g k).length ≤ N) →
      ((List.range n).foldl (fun acc k => ladd acc (g k)) []).length ≤ N := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hg
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [ladd, List.length_map, List.length_range]
    exact max_le (ih fun k hk => hg k (by omega)) (hg n (by omega))

lemma yval_uvec (k : ℕ) (hk : k < C.n) (c : PQ) :
    yval C (uvec C.n k c) = ιA (tp c) * yF C ^ k := by
  rw [yval_eq_sum C _ C.n (by simp [uvec]), Finset.sum_eq_single k]
  · simp [uvec, lget, List.getD_eq_getElem?_getD, hk]
  · intro i hi hik
    have hi' := Finset.mem_range.1 hi
    simp [uvec, lget, List.getD_eq_getElem?_getD, hi', hik]
  · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'

lemma lget_powB_num (n i k : ℕ) (hi : i < n) :
    lget ((powB n).num.getD i []) k = if i = k ∧ k < n then 1 else 0 := by
  simp only [powB, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  by_cases hk : k < n
  · simp [hk]
  · simp [hk]

lemma length_powB_num (n i : ℕ) (hi : i < n) : ((powB n).num.getD i []).length = n := by
  simp [powB, List.getD_eq_getElem?_getD, List.getElem?_range hi]

lemma lget_powB_den (n k : ℕ) (hk : k < n) : lget (powB n).den k = 1 := by
  simp [powB, lget, List.getD_eq_getElem?_getD, hk]

lemma toPoly_denExcept_powB (n k : ℕ) : tp (denExcept (powB n) n k) = 1 := by
  rw [toPoly_denExcept]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range.1 (List.mem_filter.1 hj).1
  rw [lget_powB_den n j this, CPolynomial.toPoly_one]

lemma yval_powB_num (i : ℕ) (hi : i < C.n) : yval C ((powB C.n).num.getD i []) = yF C ^ i := by
  rw [yval_eq_sum C _ C.n (length_powB_num C.n i hi).le, Finset.sum_eq_single i]
  · rw [lget_powB_num _ _ _ hi, if_pos ⟨rfl, hi⟩, CPolynomial.toPoly_one, map_one, one_mul]
  · intro k _ hki
    rw [lget_powB_num _ _ _ hi, if_neg (fun h => hki h.1.symm), CPolynomial.toPoly_zero, map_zero,
      zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

lemma yF_pow_n {T : PQ} (hT : superF C = some T) : yF C ^ C.n = ιA (tp T) := by
  have h := aeval_yF_toPoly C
  rw [toPoly_of_superF C hT, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  exact h

/-- `pshift U e` is `U / tᵉ` when `tᵉ ∣ U`. -/
lemma toPoly_pshift_mul (U : PQ) (e : ℕ) (h : ∀ i < e, (tp U).coeff i = 0) :
    tp (pshift U e) * X ^ e = tp U := by
  have hP : tp (pshift U e) = ∑ i ∈ Finset.range ((tp U).natDegree + 1 - e),
      Polynomial.C ((tp U).coeff (i + e)) * X ^ i := by
    rw [pshift, toPoly_list_sum, List.map_map, list_sum_range, CPolynomial.natDegree_toPoly]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pC, pX,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly, CPolynomial.toPoly_coeff]
  ext m
  rw [hP, Polynomial.coeff_mul_X_pow']
  split_ifs with hm
  · rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m - e)]
    · rw [if_pos rfl, Nat.sub_add_cancel hm]
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro hn
      rw [if_pos rfl, Nat.sub_add_cancel hm]
      rw [Finset.mem_range, not_lt] at hn
      have hlt : (tp U).natDegree < m := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  · exact (h m (by omega)).symm

lemma toPoly_pshift_zero (U : PQ) : tp (pshift U 0) = tp U := by
  simpa using toPoly_pshift_mul U 0 (fun i hi => absurd hi (Nat.not_lt_zero i))

end C01

/-- **M1-S4c, from its inputs** (ADR 0060 S3: generalized in place; `superM1` gave only these). -/
theorem checkC01_mcPow_of {C : Curve} {T : PQ} (hT : superF C = some T) [Fact (Irreducible C.toPolyK)] :
    checkC01 C (powB C.n) (mcPow C) = true := by
  have hV : C.Valid = true := by
    have hT' := hT
    unfold superF at hT'
    split_ifs at hT' with hV
    exact (Bool.and_eq_true_iff.1 hV).1
  have hv : C.low.length = C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have hmc : mcPow C = mcDiag C.n T (List.replicate C.n 0) := by simp [mcPow, hT]
  have hlen : (powB C.n).num.length = C.n := by simp [powB]
  have hdlen : (powB C.n).den.length = C.n := by simp [powB]
  rw [hmc]
  simp only [checkC01, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨hV, hlen⟩, hdlen⟩, (fun j hj => ⟨?_, (length_powB_num C.n j hj).le⟩)⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [lget_powB_den _ _ hj]; exact one_ne_zero
  · intro h0
    have h1 := congrArg CPolynomial.toPoly h0
    rw [toPoly_mdet, CPolynomial.toPoly_zero] at h1
    have hI : toMat ((List.range C.n).map fun i => (List.range C.n).map fun j =>
        lget ((powB C.n).num.getD j []) i) C.n = 1 := by
      refine Matrix.ext fun i j => ?_
      simp only [toMat, Matrix.of_apply, Matrix.one_apply]
      rw [mget_numMat _ _ _ _ i.2 j.2, lget_powB_num _ _ _ j.2]
      by_cases hij : (j : ℕ) = i
      · rw [if_pos ⟨hij, i.2⟩, if_pos (Fin.ext hij).symm, CPolynomial.toPoly_one]
      · rw [if_neg (fun h => hij h.1), if_neg (fun h => hij (congrArg Fin.val h).symm),
          CPolynomial.toPoly_zero]
    rw [hI, Matrix.det_one] at h1
    exact one_ne_zero h1
  · refine leqN_of_yval hv (length_foldl_ladd _ _ _ fun k hk => by
      rw [lscale, List.length_map, length_powB_num C.n k hk]) (by simp; omega) ?_
    rw [yval_foldl_ladd, Finset.sum_eq_single 0]
    · rw [yval_lscale, yval_powB_num 0 (by omega), CPolynomial.toPoly_mul,
        toPoly_denExcept_powB]
      simp [mcDiag, yval, toPolyY, lget, toPoly_denExcept_powB]
    · intro k hk hk0
      rw [yval_lscale]
      simp [mcDiag, lget, List.getD_eq_getElem?_getD, hk0]
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
  · intro i hi j hj
    have hyred : (yreduce C.n C.low (lmul ((powB C.n).num.getD i [])
        ((powB C.n).num.getD j []))).length = C.n := by simp [yreduce]
    refine leqN_of_yval hv (by rw [lscale, List.length_map, hyred]) (by
      rw [lscale, List.length_map]
      exact length_foldl_ladd _ _ _ fun k hk => by
        rw [lscale, List.length_map, length_powB_num C.n k hk]) ?_
    rw [yval_lscale, yval_yreduce C hv, yval_lmul, yval_powB_num i hi, yval_powB_num j hj,
      toPoly_denExcept_powB, map_one, one_mul, yval_lscale, lget_powB_den _ _ hi,
      lget_powB_den _ _ hj, mul_one, CPolynomial.toPoly_one, map_one, one_mul, yval_foldl_ladd]
    have hterm : ∀ k ∈ Finset.range C.n,
        yval C (lscale (m3 (mcDiag C.n T (List.replicate C.n 0)) i j k * denExcept (powB C.n) C.n k)
          ((powB C.n).num.getD k [])) =
        algebraMap (Polynomial ℚ) (FF C) (tp (lget (if i + j < C.n then uvec C.n (i + j) (pX ^ 0) else uvec C.n (i + j - C.n)
          (pshift T 0)) k)) * yF C ^ k := by
      intro k hk
      rw [yval_lscale, yval_powB_num k (Finset.mem_range.1 hk), CPolynomial.toPoly_mul,
        toPoly_denExcept_powB, mul_one]
      congr 3
      simp [m3, mcDiag, lget, List.getD_eq_getElem?_getD, hi, hj]
    rw [Finset.sum_congr rfl hterm, ← yval_eq_sum C _ C.n (by split_ifs <;> simp [uvec])]
    split_ifs with hij
    · rw [yval_uvec _ hij, pow_zero, CPolynomial.toPoly_one, map_one, one_mul, pow_add]
    · rw [yval_uvec _ (by omega), toPoly_pshift_zero, ← yF_pow_n hT]
      rw [← pow_add, show i + j = C.n + (i + j - C.n) by omega, pow_add, Nat.add_sub_cancel_left]



/-- **M1-S4c (the structure constants pass (c0) and (c1)).** -/
theorem checkC01_mcPow (C : Curve) (h : superM1 C = true) :
    checkC01 C (powB C.n) (mcPow C) = true := by
  obtain ⟨T, hT, -⟩ := squarefree_of_superM1 h
  haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf C h)⟩
  exact checkC01_mcPow_of hT
lemma recip_zero (k : ℕ) : recip (0 : PQ) k = 0 := by
  apply CPolynomial.toPoly_injective
  rw [toPoly_recip, CPolynomial.toPoly_zero]
  simp

lemma superF_valid {C : Curve} {T : PQ} (hT : superF C = some T) :
    C.Valid = true ∧ (C.low.drop 1).all (· == 0) = true ∧ T = -(C.low.getD 0 0) := by
  unfold superF at hT
  split_ifs at hT with hV
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hV
  exact ⟨h1, h2, (Option.some.inj hT).symm⟩

/-- On G5's curves the curve at infinity is `wⁿ = U` with `U = −low₀(C.atInf)`. -/
lemma superF_atInf {C : Curve} {T : PQ} (hT : superF C = some T) :
    superF C.atInf = some (-(C.atInf.low.getD 0 0)) := by
  obtain ⟨hV, hdrop, -⟩ := superF_valid hT
  have hlen : C.low.length = C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  unfold superF
  rw [if_pos]
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp [Curve.Valid, Curve.atInf, hn2]
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [Curve.atInf, List.length_drop, List.length_map, List.length_range] at hi
    have hz : C.low.getD (i + 1) 0 = 0 := by
      have hm : C.low[i + 1]'(by omega) ∈ C.low.drop 1 := by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using (List.all_eq_true.1 hdrop) _ hm
    rw [List.getD_eq_getElem?_getD] at hz
    simp [Curve.atInf, hz, recip_zero]

/-- The coefficients of `U`: the reversal of `T` at `k = n·E`. -/
lemma coeff_U_atInf {C : Curve} {T : PQ} (hT : superF C = some T) (m : ℕ) :
    (tp (-(C.atInf.low.getD 0 0))).coeff m =
      if m ≤ C.n * C.infExp then (tp T).coeff (C.n * C.infExp - m) else 0 := by
  obtain ⟨hV, -, hT0⟩ := superF_valid hT
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have h0 : C.atInf.low.getD 0 0 = recip (C.low.getD 0 0) ((C.n - 0) * C.infExp) := by
    simp [Curve.atInf, List.getD_eq_getElem?_getD, List.getElem?_range (by omega : 0 < C.n)]
  rw [h0, CPolynomial.toPoly_neg, toPoly_recip, Nat.sub_zero, Polynomial.coeff_neg,
    Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [hT0, CPolynomial.toPoly_neg]
  split_ifs with hm
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero]
    · simp
    · intro b hb
      rw [if_neg]
      intro h; subst h; exact hm (by have := Finset.mem_range.1 hb; omega)

lemma m3_mcDiag (n : ℕ) (U : PQ) (a : List ℕ) (i j k : ℕ) (hi : i < n) (hj : j < n) :
    m3 (mcDiag n U a) i j k = lget (if i + j < n then
      uvec n (i + j) (pX ^ (a.getD (i + j) 0 - a.getD i 0 - a.getD j 0)) else
      uvec n (i + j - n) (pshift U (a.getD i 0 + a.getD j 0 - a.getD (i + j - n) 0))) k := by
  simp only [m3, mcDiag, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

lemma lget_uvec (n t k : ℕ) (c : PQ) : lget (uvec n t c) k = if k = t ∧ k < n then c else 0 := by
  by_cases hk : k < n
  · simp [uvec, lget, List.getD_eq_getElem?_getD, hk]
  · simp [uvec, lget, List.getD_eq_getElem?_getD, hk]

/-- **M1-S4c at infinity, from its two inputs** (ADR 0060 S2: generalized in place; `superM1` gave only
these): on `yⁿ = T` with `C.toPolyK` irreducible, `mcInf` passes (c0)–(c1) on `biInf`, for every
`gcd(n, deg T)`. -/
theorem checkC01_mcInf_of {C : Curve} {T : PQ} (hT : superF C = some T) [Fact (Irreducible C.toPolyK)] :
    checkC01 C.atInf (biInf C) (mcInf C) = true := by
  have hTi := superF_atInf hT
  obtain ⟨hV, -, -⟩ := superF_valid hTi
  have hv : C.atInf.low.length = C.atInf.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hn2 : 2 ≤ C.atInf.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have hnn : C.atInf.n = C.n := rfl
  set r := C.n * C.infExp - T.natDegree with hr
  set a : ℕ → ℕ := fun i => i * r / C.n with ha
  set U := -(C.atInf.low.getD 0 0) with hUdef
  have hinfA : infA C = (List.range C.n).map a := by simp only [infA, hT, ha, hr]
  have hden : ∀ i < C.n, lget (biInf C).den i = pX ^ a i := by
    intro i hi
    simp [biInf, hinfA, lget, List.getD_eq_getElem?_getD, hi]
  have hdenT : ∀ i < C.n, tp (lget (biInf C).den i) = X ^ a i := by
    intro i hi; rw [hden i hi, pX, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  have hmc : mcInf C = mcDiag C.n U ((List.range C.n).map a) := by simp [mcInf, hinfA, hUdef]
  have hlen : (biInf C).num.length = C.n := by simp [biInf, powB]
  have hdlen : (biInf C).den.length = C.n := by simp [biInf, hinfA]
  have hnum : ∀ i, (biInf C).num.getD i [] = (powB C.n).num.getD i [] := fun i => rfl
  have hy : ∀ i < C.n, yval C.atInf ((powB C.n).num.getD i []) = yF C.atInf ^ i :=
    fun i hi => yval_powB_num (C := C.atInf) i hi
  have ha_get : ∀ i < C.n, ((List.range C.n).map a).getD i 0 = a i := by
    intro i hi; simp [List.getD_eq_getElem?_getD, hi]
  -- the dall factorization
  have hdall : ∀ t < C.n, tp (denExcept (biInf C) C.n t) * X ^ a t = tp (denExcept (biInf C) C.n C.n) := by
    intro t ht; rw [← hdenT t ht]; exact toPoly_denExcept_mul _ C.n t ht
  have hdall' : ∀ t < C.n, tp (denExcept (biInf C) C.atInf.n t) * X ^ a t =
      tp (denExcept (biInf C) C.atInf.n C.atInf.n) := hdall
  rw [hmc]
  simp only [checkC01, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨hV, hlen⟩, hdlen⟩, (fun j hj => ⟨?_, ?_⟩)⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hden j hj]; intro h0
    have := congrArg CPolynomial.toPoly h0
    rw [pX, CPolynomial.toPoly_pow, CPolynomial.X_toPoly, CPolynomial.toPoly_zero] at this
    exact pow_ne_zero _ Polynomial.X_ne_zero this
  · rw [hnum]; exact (length_powB_num C.n j hj).le
  · intro h0
    have h1 := congrArg CPolynomial.toPoly h0
    rw [toPoly_mdet, CPolynomial.toPoly_zero] at h1
    have hI : toMat ((List.range C.atInf.n).map fun i => (List.range C.atInf.n).map fun j =>
        lget ((biInf C).num.getD j []) i) C.atInf.n = 1 := by
      refine Matrix.ext fun i j => ?_
      simp only [toMat, Matrix.of_apply, Matrix.one_apply]
      rw [mget_numMat _ _ _ _ i.2 j.2, hnum, lget_powB_num C.n _ _ j.2]
      by_cases hij : (j : ℕ) = i
      · rw [if_pos ⟨hij, i.2⟩, if_pos (Fin.ext hij).symm, CPolynomial.toPoly_one]
      · rw [if_neg (fun h => hij h.1), if_neg (fun h => hij (congrArg Fin.val h).symm),
          CPolynomial.toPoly_zero]
    rw [hI, Matrix.det_one] at h1
    exact one_ne_zero h1
  · refine leqN_of_yval hv (length_foldl_ladd _ _ _ fun k hk => by
      rw [lscale, List.length_map, hnum]; exact (length_powB_num C.n k hk).le) (by simp; omega) ?_
    rw [yval_foldl_ladd, Finset.sum_eq_single 0]
    · rw [yval_lscale, hnum, hy 0 (by omega), CPolynomial.toPoly_mul]
      have h0 := hdall 0 (by omega)
      simp only [ha, zero_mul, Nat.zero_div, pow_zero, mul_one] at h0
      have h0' : denExcept (biInf C) C.atInf.n 0 = denExcept (biInf C) C.atInf.n C.atInf.n :=
        CPolynomial.toPoly_injective h0
      simp [mcDiag, yval, toPolyY, lget, h0']
    · intro k hk hk0
      rw [yval_lscale]
      simp [mcDiag, lget, List.getD_eq_getElem?_getD, hk0]
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
  · intro i hi j hj
    have hyred : (yreduce C.atInf.n C.atInf.low (lmul ((biInf C).num.getD i [])
        ((biInf C).num.getD j []))).length = C.atInf.n := by simp [yreduce]
    refine leqN_of_yval hv (by rw [lscale, List.length_map, hyred]) (by
      rw [lscale, List.length_map]
      exact length_foldl_ladd _ _ _ fun k hk => by
        rw [lscale, List.length_map, hnum]; exact (length_powB_num C.n k hk).le) ?_
    rw [yval_lscale, yval_yreduce C.atInf hv, yval_lmul, hnum, hnum, hy i hi, hy j hj, yval_lscale,
      yval_foldl_ladd, CPolynomial.toPoly_mul, hdenT i hi, hdenT j hj]
    have hn0 : 0 < C.n := by omega
    have hpos : ∀ k ∈ Finset.range C.atInf.n, k ≠ (if i + j < C.n then i + j else i + j - C.n) →
        yval C.atInf (lscale (m3 (mcDiag C.n U ((List.range C.n).map a)) i j k *
          denExcept (biInf C) C.atInf.n k) ((biInf C).num.getD k [])) = 0 := by
      intro k hk hkt
      have hk' : k < C.n := Finset.mem_range.1 hk
      rw [yval_lscale]
      have : m3 (mcDiag C.n U ((List.range C.n).map a)) i j k = 0 := by
        rw [m3_mcDiag C.n _ _ _ _ _ hi hj]
        split_ifs at hkt ⊢ <;> rw [lget_uvec, if_neg (fun h => hkt h.1)]
      rw [this, zero_mul, CPolynomial.toPoly_zero, map_zero, zero_mul]
    by_cases hij : i + j < C.n
    · have hF1 : a i + a j ≤ a (i + j) := by
        simp only [ha, add_mul]; exact Nat.add_div_le_add_div _ _ _
      rw [Finset.sum_eq_single (i + j) (fun k hk hkt => hpos k hk (by rwa [if_pos hij])) (fun h' =>
        absurd (Finset.mem_range.2 hij) h')]
      have hm3 : m3 (mcDiag C.n U ((List.range C.n).map a)) i j (i + j) =
          pX ^ (a (i + j) - a i - a j) := by
        rw [m3_mcDiag C.n _ _ _ _ _ hi hj, if_pos hij, lget_uvec, if_pos ⟨rfl, hij⟩,
          ha_get _ hij, ha_get _ hi, ha_get _ hj]
      rw [yval_lscale, hm3, hnum, hy _ hij, CPolynomial.toPoly_mul, pX, CPolynomial.toPoly_pow,
        CPolynomial.X_toPoly, ← hdall' _ hij]
      have h1 : (X : ℚ[X]) ^ a i * X ^ a j * X ^ (a (i + j) - a i - a j) = X ^ a (i + j) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      simp only [map_mul, map_pow]
      rw [pow_add]
      have h1' := congrArg (algebraMap ℚ[X] (FF C.atInf)) h1
      simp only [map_mul, map_pow] at h1'
      rw [← h1']
      ring
    · set t := i + j - C.n with ht
      have htn : t < C.n := by omega
      have hF2 : a t ≤ a i := Nat.div_le_div_right (Nat.mul_le_mul_right r (by omega))
      have hF3 : a i + a j ≤ r + a t := by
        have e1 : i * r + j * r = t * r + C.n * r := by
          rw [← add_mul, ← add_mul]; congr 1; omega
        have := Nat.add_div_le_add_div (i * r) (j * r) C.n
        rw [e1, Nat.add_mul_div_left _ _ hn0] at this
        simp only [ha]; omega
      rw [Finset.sum_eq_single t (fun k hk hkt => hpos k hk (by rwa [if_neg hij])) (fun h' =>
        absurd (Finset.mem_range.2 htn) h')]
      have hm3 : m3 (mcDiag C.n U ((List.range C.n).map a)) i j t =
          pshift U (a i + a j - a t) := by
        rw [m3_mcDiag C.n _ _ _ _ _ hi hj, if_neg hij, lget_uvec, if_pos ⟨ht, htn⟩,
          ha_get _ htn, ha_get _ hi, ha_get _ hj]
      have hU : tp (pshift U (a i + a j - a t)) * X ^ (a i + a j - a t) = tp U := by
        refine toPoly_pshift_mul U _ fun m hm => ?_
        rw [hUdef, coeff_U_atInf hT m]
        split_ifs with hmk
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [← CPolynomial.natDegree_toPoly]
          omega
        · rfl
      rw [yval_lscale, hm3, hnum, hy _ htn, CPolynomial.toPoly_mul, ← hdall' _ htn]
      have hyn : yF C.atInf ^ i * yF C.atInf ^ j = yF C.atInf ^ C.atInf.n * yF C.atInf ^ t := by
        rw [← pow_add, ← pow_add]; congr 1; show i + j = C.n + t; omega
      rw [hyn, yF_pow_n hTi, ← hU]
      have h1 : (X : ℚ[X]) ^ a i * X ^ a j = X ^ a t * X ^ (a i + a j - a t) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h1' := congrArg (algebraMap ℚ[X] (FF C.atInf)) h1
      simp only [map_mul, map_pow] at h1' ⊢
      rw [h1']
      ring



theorem checkC01_mcInf (C : Curve) (h : superM1 C = true) :
    checkC01 C.atInf (biInf C) (mcInf C) = true := by
  obtain ⟨T, hT, -⟩ := squarefree_of_superM1 h
  haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf C h)⟩
  exact checkC01_mcInf_of hT

/-- **M1-D18a. The support check on the closed-form bases** (`checkSupp` with `checkMax` /
`checkMaxAt` replaced by `superM1` and (c0)–(c1) on the computed constants). -/
def checkSuppP (C : Curve) (s : WSupp) : Bool :=
  let ps := s.fins.map (·.π)
  superM1 C && checkC01 C (powB C.n) (mcPow C) && checkC01 C.atInf (biInf C) (mcInf C) &&
  s.fins.all (checkFibre C (powB C.n)) && checkFibre C.atInf (biInf C) s.inf && s.inf.π == pX &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j => i == j || lget ps i != lget ps j

/-- **M1-D18b. The `L(D)` check on the closed-form bases** (`checkL`'s body verbatim, `B = powB`,
the support by `checkSuppP`). -/
def checkLP (C : Curve) (s : WSupp) (m : Mults) (lc : LCert) : Bool :=
  let n := C.n
  let B := powB C.n
  let ps := s.fins.map (·.π)
  let r := s.fins.length
  let δ := piPow ps lc.dexp
  let h := piPow ps lc.hexp
  checkSuppP C s && checkMults s m &&
  lc.N.length == n && lc.N.all (·.length == n) && lc.S.length == n && lc.S.all (·.length == n) &&
  lc.d.length == n && lc.dexp.length == r && lc.hexp.length == r && lc.gexp.length == r &&
  lc.L.length == r &&
  -- K4
  meq (mmul lc.N lc.S n n n) ((mid n).map (·.map (h * δ * ·))) n n &&
  -- K4g
  ((s.fins.zip m.fin).zip lc.gexp).all (fun fmg => (fmg.1.1.places.zip fmg.1.2).all
    fun wm => wm.2 ≤ (fmg.2 * wm.1.e : ℕ)) &&
  -- K2, K5 at each fibre
  ((s.fins.zip m.fin).zip lc.L).all (fun fmL =>
    let fw := fmL.1.1
    let ms := fmL.1.2
    (fw.places.zip ms).all (fun wm => (List.range n).all fun j => memFin C B δ wm.1 wm.2 (colN lc.N n j)) &&
    leftInv fmL.2 (psiFin C B lc.N δ fw ms)) &&
  -- K2∞, K6
  (let (S, As) := infCoords C B lc.N δ lc.d
   (s.inf.places.zip m.inf).all (fun wm => As.all fun a => memInf C S wm.1 wm.2 a) &&
   leftInv lc.Linf (psiInf C S As s.inf m.inf))

/-- **M1-D18c. The principal-divisor check on the closed-form bases** (`checkPrin`'s body
verbatim, `B = powB`, `mc = mcPow C`: the unit check reads the computed, (c1)-checked constants). -/
def checkPrinP (C : Curve) (s : WSupp) (mD mE : Mults) (pc : PCert) : Bool :=
  let n := C.n
  let B := powB C.n
  let mc := mcPow C
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSuppP C s && checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

/-! ### The entry points' soundness (M1-S16, M1-S17) through `SuppFacts`, `LSpec`, `checkPrinRest` -/

section EntrySound

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- (c0)–(c1) give the order facts (`checkMaxAt_order`'s proof, on `checkC01`, whose body is
`checkMaxAt`'s (c0)–(c1) verbatim). -/
lemma checkC01_order (h : checkC01 C B c = true) : OrderFacts C B c := by
  simp only [checkC01, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn2, hlow⟩, -⟩, -⟩, hden⟩, -⟩, hone⟩, hclos⟩ := h
  have hv : C.low.length = C.n := hlow
  have hD : ∀ k < C.n, ιA (CPolynomial.toPoly (lget B.den k)) ≠ 0 := fun k hk h0 =>
    (hden k hk).1 (CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_zero]; exact (algebraMap_injective C) (by rw [h0, map_zero])))
  set Dall := ιA (CPolynomial.toPoly (denExcept B C.n C.n)) with hDall
  have hE : ∀ k < C.n, ιA (CPolynomial.toPoly (denExcept B C.n k)) =
      Dall * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹ := fun k hk => by
    rw [hDall, ← toPoly_denExcept_mul B C.n k hk, map_mul, mul_assoc, mul_inv_cancel₀ (hD k hk),
      mul_one]
  have hDall0 : Dall ≠ 0 := by
    rw [hDall, toPoly_denAll, map_list_prod, List.map_map]
    exact List.prod_ne_zero (by
      simp only [List.mem_map, List.mem_range, Function.comp_apply, not_exists, not_and]
      exact fun k hk h0 => hD k hk h0)
  refine ⟨⟨hv, hn2⟩, fun j hj => (hden j hj).2, fun j hj => (hden j hj).1, ?_, ?_⟩
  · intro i hi j hj
    have e := yval_eq_of_leqN C (hclos i hi j hj)
    rw [yval_lscale, yval_yreduce C hv, yval_lmul, yval_lscale, yval_foldl_ladd] at e
    simp only [yval_lscale, CPolynomial.toPoly_mul, map_mul] at e
    rw [Finset.sum_congr rfl fun k hk => by rw [hE k (Finset.mem_range.1 hk)], ← hDall] at e
    simp only [bE]
    set S := ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (m3 c i j k)) *
      (Dall * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹) * yval C (B.num.getD k []) with hS
    have hsum : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (m3 c i j k)) *
        (yval C (B.num.getD k []) * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹) = Dall⁻¹ * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc _ = ιA (CPolynomial.toPoly (m3 c i j k)) * yval C (B.num.getD k []) *
            (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹ * (Dall⁻¹ * Dall) := by
            rw [inv_mul_cancel₀ hDall0]; ring
        _ = _ := by ring
    have hi' := hD i hi
    have hj' := hD j hj
    rw [hsum]
    have hS' : S = (ιA (CPolynomial.toPoly (lget B.den i)) * ιA (CPolynomial.toPoly (lget B.den j)))⁻¹ *
        (Dall * (yval C (B.num.getD i []) * yval C (B.num.getD j []))) := by
      rw [e, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hi' hj'), one_mul]
    rw [hS']
    field_simp
  · have e := yval_eq_of_leqN C hone
    rw [yval_foldl_ladd] at e
    simp only [yval_lscale, CPolynomial.toPoly_mul, map_mul] at e
    have h1 : yval C [denExcept B C.n C.n] = Dall := by
      simp [yval, toPolyY, lget, hDall]
    rw [h1, Finset.sum_congr rfl fun k hk => by rw [hE k (Finset.mem_range.1 hk)]] at e
    simp only [bE]
    have hsum : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c.one k)) *
        (yval C (B.num.getD k []) * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹) =
        Dall⁻¹ * ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c.one k)) *
          (Dall * (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹) * yval C (B.num.getD k []) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc _ = ιA (CPolynomial.toPoly (lget c.one k)) * yval C (B.num.getD k []) *
            (ιA (CPolynomial.toPoly (lget B.den k)))⁻¹ * (Dall⁻¹ * Dall) := by
            rw [inv_mul_cancel₀ hDall0]; ring
        _ = _ := by ring
    rw [hsum, e, inv_mul_cancel₀ hDall0]

/-- (c0)–(c1) give `BasisFacts`. -/
lemma checkC01_basis (h : checkC01 C B c = true) : BasisFacts C B c := by
  refine ⟨checkC01_order h, ?_⟩
  simp only [checkC01, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hdet⟩, -⟩, -⟩ := h
  exact hdet

end EntrySound

/-- The closed-form support check gives `SuppFacts` (the span equality by M1-S4). -/
lemma checkSuppP_facts {C : Curve} [Fact (Irreducible C.toPolyK)] {s : WSupp}
    (hs : checkSuppP C s = true) :
    SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) s := by
  simp only [checkSuppP, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hsup, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  refine ⟨checkC01_basis h1, powB_span C hsup, checkC01_basis h2, h3, h4, h5,
    fun i j hi hj hij => ?_⟩
  have := h6 i (by simpa using hi) j (by simpa using hj)
  simp only [hij, false_or] at this
  simpa [lget, List.getD_eq_getElem?_getD, List.getElem?_map] using this

/-- The closed-form `L(D)` check, unpacked (`checkL_spec`'s proof on `checkLP`, whose body is
`checkL`'s verbatim with the support by `checkSuppP`). -/
lemma checkLP_spec {C : Curve} [Fact (Irreducible C.toPolyK)] {s : WSupp} {m : Mults} {lc : LCert}
    (h : checkLP C s m lc = true) :
    LSpec C (powB C.n) (mcPow C) (biInf C) (mcInf C) s m lc := by
  simp only [checkLP, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hm⟩, -⟩, -⟩, -⟩, -⟩, hdl⟩, hdxl⟩, hhxl⟩, hgl⟩, hLl⟩, hK4⟩, hK4g⟩, hfin⟩, hinf⟩ := h
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hm
  refine ⟨checkSuppP_facts hs, hm, hdl, hK4, ?_, ?_, ?_, ?_, hgl, hLl, hdxl, hhxl⟩
  · intro k hk i hi
    simp only [List.all_eq_true, decide_eq_true_eq] at hK4g
    have hmem : ((s.fins[k], m.fin[k]'(by omega)), lc.gexp[k]'(by omega)) ∈ (s.fins.zip m.fin).zip lc.gexp := by
      rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
    have := hK4g _ hmem
    have hlk : (m.fin[k]'(by omega)).length = s.fins[k].places.length := by
      have := hl2 k hk; rwa [List.getD_eq_getElem m.fin [] (by omega)] at this
    have hmem2 : (s.fins[k].places[i], (m.fin[k]'(by omega))[i]'(by omega)) ∈
        s.fins[k].places.zip (m.fin[k]'(by omega)) := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
    have h2 := this _ hmem2
    rw [List.getD_eq_getElem m.fin [] (by omega), List.getD_eq_getElem _ 0 (by omega),
      List.getD_eq_getElem lc.gexp 0 (by omega)]
    exact h2
  · intro k hk
    simp only [List.all_eq_true, Bool.and_eq_true] at hfin
    have hmem : ((s.fins[k], m.fin[k]'(by omega)), lc.L[k]'(by omega)) ∈ (s.fins.zip m.fin).zip lc.L := by
      rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
    obtain ⟨h1, h2⟩ := hfin _ hmem
    rw [List.getD_eq_getElem m.fin [] (by omega), List.getD_eq_getElem lc.L [] (by omega)]
    exact ⟨by simpa [List.all_eq_true] using h1, h2⟩
  · exact hinf.1
  · exact hinf.2

/-- **M1-S16 (the principal-divisor entry point is sound;** D-S6's conclusion, through M1-S4,
M1-S4b and (c0)–(c1) in place of `checkMax`). -/
theorem prinP_sound (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (mD mE : Mults)
    (pc : PCert) (h : checkPrinP C s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C (powB C.n) s pc) := by
  have e : checkPrinP C s mD mE pc =
      (checkSuppP C s && checkPrinRest C (powB C.n) (mcPow C) s mD mE pc) := by
    simp only [checkPrinP, checkPrinRest, Bool.and_assoc]
  rw [e, Bool.and_eq_true] at h
  exact prin_sound_of C (powB C.n) (mcPow C) (biInf C) (mcInf C) s mD mE pc
    (checkSuppP_facts h.1) h.2

/-- **M1-S17 (the `L(D)` entry point is sound;** G3b's `L_basis` conclusion, likewise). -/
theorem LP_basis (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (m : Mults) (lc : LCert)
    (h : checkLP C s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span ℚ (Set.range (basisL C (powB C.n) s lc)) ∧
      LinearIndependent ℚ (basisL C (powB C.n) s lc) :=
  L_basis_of C (powB C.n) (mcPow C) (biInf C) (mcInf C) s m lc (checkLP_spec h)


/-! ### The curve facts the realization lemmas read (ADR 0060 S6a)

`SupBase C`: the Eisenstein witness passes, `powB` is certified maximal (`checkC01`), and `T` is squarefree of
degree `≥ 2`. `superM1` gives it (`supBase_of_superM1`), and so does K1's `kumSqf` (`supBase_of_kumSqf`, in M3), so the
run lemmas stated with it serve both milestones. -/

/-- **The base facts of a curve** used by milestone 1's and 2's realization lemmas. -/
structure SupBase (C : Curve) : Prop where
  eis : checkEis C (eisOf C) = true
  mc : checkC01 C (powB C.n) (mcPow C) = true
  sup : ∃ T : PQ, superF C = some T ∧ Squarefree (CPolynomial.toPoly T) ∧ 2 ≤ T.natDegree

theorem SupBase.n2 {C : Curve} (h : SupBase C) : 2 ≤ C.n := by
  obtain ⟨T, hT, -⟩ := h.sup
  obtain ⟨hV, -, -⟩ := superF_valid hT
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1

theorem SupBase.low {C : Curve} (h : SupBase C) : C.low.length = C.n := by
  obtain ⟨T, hT, -⟩ := h.sup
  obtain ⟨hV, -, -⟩ := superF_valid hT
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2

theorem supBase_of_superM1 {C : Curve} (h : superM1 C = true) : SupBase C := by
  refine ⟨checkEis_eisOf C h, checkC01_mcPow C h, ?_⟩
  obtain ⟨T, hT, hsq⟩ := squarefree_of_superM1 h
  refine ⟨T, hT, hsq, ?_⟩
  unfold superM1 at h
  simp only [hT, Bool.and_eq_true] at h
  have hsc := h.1
  unfold inScope5 at hsc
  simp only [hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
  obtain ⟨_, hg1⟩ := hsc
  unfold supGenus at hg1
  by_contra hlt
  have : T.natDegree - 1 ≤ 1 := by omega
  have : (C.n - 1) * (T.natDegree - 1) / 2 ≤ (C.n - 1) * 1 / 2 := by
    apply Nat.div_le_div_right; exact Nat.mul_le_mul_left _ this
  interval_cases h2 : T.natDegree <;> simp_all

end Risch.AlgC.M1

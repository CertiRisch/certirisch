import Risch.GC.R2Total
import Risch.GC.R2Refuse
import Risch.GC.CheckMap

/-!
# C1: `Δ ≠ 0` on absolutely irreducible inputs, and the refusal soundness (ADR 0065 §11.5, §11.4 T9)

* `irreducible_toPolyK_of_absIrr`: `AbsIrr C` ⇒ `F` irreducible over `K(x)` (so `FF C` is a field).
* `discOf_powBasis_ne_zero`: `AbsIrr C` ⇒ the producer's discriminant of the power basis is nonzero (char 0).
* `const_iff`, `notConst_iff`: the checker's "c is not a constant" clause says exactly that `c = (Σ uᵢ yⁱ)/d`, in
  E's canonical representation over the power basis `1, y, …, y^{n−1}` of `K(x)[y]/(F)`, is not in (the image
  of) `K` (the lead's requirement, 2026-12-13).
* `checkConstants_sound`: the refusal certificate is sound: `checkConstants C c m = true → ¬ AbsIrr C`.
-/

namespace Risch.GC.R2

open CompPoly Risch.Diag Polynomial

variable {K : Type} [Field K] [DecidableEq K]

section Irr

/-- `AbsIrr C` ⇒ `F` is irreducible over `K[x]`, hence (Gauss, `F` monic) over `K(x)`. -/
theorem irreducible_toPolyK_of_absIrr {C : Curve K} (h : AbsIrr C) : Irreducible C.toPolyK := by
  have h1 : Irreducible C.toPoly :=
    Polynomial.Monic.irreducible_of_irreducible_map _ C.toPoly (Risch.GC.K.toPoly_monic C) h
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (Risch.GC.K.toPoly_monic C)).1 h1

end Irr

section Disc

variable {C : Curve K}

/-- The power basis satisfies the core invariant on any valid curve. -/
theorem powBasis_core (hn : 2 ≤ C.n) (hl : C.low.length = C.n) : R2Core C (powBasis C.n) := by
  have hsq : Squarefree (CPolynomial.toPoly (1 : Poly K)) := by
    rw [CPolynomial.toPoly_one]; exact squarefree_one
  have hM := pow_mem_spanR (K := K) hl (by omega)
  refine ⟨hn, hl, by simp [powBasis], by simp [powBasis], fun j hj => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [powBasis, lget, hj]
  · simp [powBasis, hj]
  · have : ofL (numMat (powBasis C.n : OrderBasis K) C.n) C.n C.n = 1 := by
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij; simp [ofL, numMat, mget, lget, powBasis]
      · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        simp [ofL, numMat, mget, lget, powBasis, Matrix.one_apply, hij, Ne.symm hv, hv]
    rw [this, Matrix.det_one]; exact one_ne_zero
  · simpa using hM 0
  · intro x hx z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      rw [elemR_powBasis, mul_comm]
      induction hx using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        rw [elemR_powBasis, ← pow_add]; exact hM _
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul a u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a w _ hw => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hw

/-- The producer's discriminant of the power basis is nonzero when `F` is irreducible over `K(x)` (char 0):
`FF C` is then a separable field extension and `det T` is the discriminant of the power basis (`KR.discr_bK`
with `bridgeCore`). -/
theorem discOf_powBasis_ne_zero_of_irr [CharZero K] (C : Curve K) (hirr : Irreducible C.toPolyK) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) : discOf C (powBasis C.n) ≠ 0 := by
  have core := powBasis_core (K := K) hn hl
  haveI : Nontrivial (FF C) := KR.nontrivial_FF C hl (by omega)
  have hF : KR.BasisFacts C (powBasis C.n) (c0Of C (powBasis C.n)) := bridge' core
  haveI : Fact (Irreducible C.toPolyK) := ⟨hirr⟩
  have hd := KR.discr_bK hF
  have hne := Algebra.discr_not_zero_of_basis (RatFunc K) (KR.bK hF)
  intro h0
  apply hne
  rw [hd]
  have : mdet (KR.Tlist (c0Of C (powBasis C.n)) C.n) C.n = discOf C (powBasis C.n) := by
    rw [discOf, ← traceT_eq_Tlist]; rfl
  rw [this, h0, CPolynomial.toPoly_zero, map_zero]

/-- **T9's `Δ ≠ 0`** (finite part): on an absolutely irreducible valid curve the producer's discriminant of the
power basis is nonzero. -/
theorem discOf_powBasis_ne_zero [CharZero K] (hA : AbsIrr C) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :
    discOf C (powBasis C.n) ≠ 0 :=
  discOf_powBasis_ne_zero_of_irr C (irreducible_toPolyK_of_absIrr hA) hn hl

end Disc

section Refuse

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F] (C : Curve F)

/-- The element `c = (Σ uᵢ yⁱ)/d` of `FF C` (E's canonical representation: coordinates `uᵢ/d` over the power basis). -/
noncomputable def cElt (u : List (Poly F)) (d : Poly F) : FF C := Risch.GC.K.yval C u * KR.invA C (tp d)

/-- The constants of `FF C`: the image of `F` (through `F → F[x] → FF C`). -/
def IsConst (z : FF C) : Prop := ∃ a : F, algebraMap (Polynomial F) (FF C) (Polynomial.C a) = z

/-- The checker's clause "c is not a constant" (`checkConstants`' last conjunct), on numerators `u` and denominator
`d`. -/
def notConstClause (n : ℕ) (u : List (Poly F)) (d : Poly F) : Bool :=
  (List.range n).any (fun i => i != 0 && lget u i != 0) ||
    lget u 0 * pCK d.leadingCoeff != pCK (lget u 0).leadingCoeff * d

/-- **E's canonical representation decides constancy.** For `u` of length `≤ n` and `d ≠ 0`, `c = (Σ uᵢ yⁱ)/d` is a
constant iff its coordinates over the power basis are `(a, 0, …, 0)` with `a ∈ F`, i.e. iff the checker's clause
fails. (The power basis is a `F(x)`-basis of `FF C`, `KR.powers_indep`, so coordinates are unique.) -/
theorem const_iff [Nontrivial (FF C)] (hv : C.low.length = C.n) (hn : 1 ≤ C.n) (u : List (Poly F)) (d : Poly F)
    (hu : u.length ≤ C.n) (hd : d ≠ 0) :
    IsConst C (cElt C u d) ↔ notConstClause C.n u d = false := by
  set κ := algebraMap (Polynomial F) (RatFunc F) with hκ
  have hκi : Function.Injective κ := IsFractionRing.injective _ _
  have hιA : ∀ q : Polynomial F, algebraMap (Polynomial F) (FF C) q = algebraMap (RatFunc F) (FF C) (κ q) :=
    fun q => IsScalarTower.algebraMap_apply _ _ _ q
  have htd : tp d ≠ 0 := fun h0 => hd (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hκd : κ (tp d) ≠ 0 := (map_ne_zero_iff _ hκi).2 htd
  have hc : cElt C u d = ∑ i ∈ Finset.range C.n,
      (κ (tp (lget u i)) * (κ (tp d))⁻¹) • yF C ^ i := by
    rw [cElt, KR.yval_eq_sum C u C.n hu, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hιA, KR.invA]; ring
  have hlc : (tp d).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 htd
  -- the clause, unfolded
  have hcl : notConstClause C.n u d = false ↔
      (∀ i < C.n, i ≠ 0 → lget u i = 0) ∧ lget u 0 * pCK d.leadingCoeff = pCK (lget u 0).leadingCoeff * d := by
    simp only [notConstClause, Bool.or_eq_false_iff, List.any_eq_false, List.mem_range, Bool.and_eq_true,
      bne_iff_ne, ne_eq, not_and, not_not, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun i hi hi0 => h1 i hi hi0, by simpa using h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun i hi hi0 => h1 i hi hi0, by simpa using h2⟩
  rw [hcl]
  have hy0 : yF C ^ 0 = 1 := pow_zero _
  constructor
  · rintro ⟨a, ha⟩
    have hsum : ∑ i ∈ Finset.range C.n, (κ (tp (lget u i)) * (κ (tp d))⁻¹ -
        if i = 0 then κ (Polynomial.C a) else 0) • yF C ^ i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hc, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq' (Finset.range C.n) 0, if_pos (Finset.mem_range.2 (by omega)), pow_zero,
        Algebra.smul_def, mul_one, ← hιA, ha, sub_self]
    have hg := KR.powers_indep C hv _ hsum
    have hcoef : ∀ i < C.n, κ (tp (lget u i)) = (if i = 0 then κ (Polynomial.C a) else 0) * κ (tp d) := by
      intro i hi
      have := hg i hi
      rw [sub_eq_zero] at this
      rw [← this, mul_assoc, inv_mul_cancel₀ hκd, mul_one]
    have hu0 : tp (lget u 0) = Polynomial.C a * tp d := by
      apply hκi; rw [map_mul, hcoef 0 (by omega), if_pos rfl]
    refine ⟨fun i hi hi0 => ?_, ?_⟩
    · have := hcoef i hi
      rw [if_neg hi0, zero_mul] at this
      exact CPolynomial.toPoly_injective (by rw [hκi (this.trans (map_zero κ).symm), CPolynomial.toPoly_zero])
    · apply CPolynomial.toPoly_injective
      simp only [CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly, hu0,
        leadingCoeff_mul, leadingCoeff_C]
      rw [map_mul]; ring
  · rintro ⟨h1, h2⟩
    have h2' : tp (lget u 0) * Polynomial.C (tp d).leadingCoeff = Polynomial.C (tp (lget u 0)).leadingCoeff * tp d := by
      have := congrArg CPolynomial.toPoly h2
      simpa [CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly] using this
    obtain ⟨a, ha⟩ : ∃ a : F, a = (tp (lget u 0)).leadingCoeff / (tp d).leadingCoeff := ⟨_, rfl⟩
    refine ⟨a, ?_⟩
    have hu0 : tp (lget u 0) = Polynomial.C a * tp d := by
      have hC : Polynomial.C (tp d).leadingCoeff ≠ 0 := Polynomial.C_ne_zero.2 hlc
      apply mul_right_cancel₀ hC
      rw [h2', show Polynomial.C (tp (lget u 0)).leadingCoeff = Polynomial.C a * Polynomial.C (tp d).leadingCoeff by
        rw [← map_mul, ha, div_mul_cancel₀ _ hlc]]
      ring
    rw [hc, Finset.sum_eq_single 0 (fun i hi hi0 => by
        rw [h1 i (Finset.mem_range.1 hi) hi0, CPolynomial.toPoly_zero, map_zero, zero_mul, zero_smul])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), pow_zero, Algebra.smul_def, mul_one, hu0]
    rw [map_mul κ, mul_assoc, mul_inv_cancel₀ hκd, mul_one, hιA]

/-- **The lead's reading of the clause** (2026-12-13): "c is not a constant" means `c ∉ F` in E's canonical
representation. -/
theorem notConst_iff [Nontrivial (FF C)] (hv : C.low.length = C.n) (hn : 1 ≤ C.n) (u : List (Poly F)) (d : Poly F)
    (hu : u.length ≤ C.n) (hd : d ≠ 0) :
    notConstClause C.n u d = true ↔ ¬ IsConst C (cElt C u d) := by
  rw [const_iff C hv hn u d hu hd]; simp

end Refuse

section Horner

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F] (C : Curve F)

local notation "ιA" => algebraMap (Polynomial F) (FF C)

lemma yval_single (a : Poly F) : Risch.GC.K.yval C [a] = ιA (tp a) := by
  simp [Risch.GC.K.yval, Risch.GC.K.toPolyY, lget]

lemma yval_zeros {u : List (Poly F)} (h : u.all (· == 0) = true) : Risch.GC.K.yval C u = 0 := by
  have hz : ∀ i, lget u i = 0 := fun i => by
    by_cases hi : i < u.length
    · have := List.all_eq_true.1 h (u.get ⟨i, hi⟩) (List.get_mem _ _)
      simp only [beq_iff_eq, List.get_eq_getElem] at this
      rw [lget, List.getD_eq_getElem _ _ hi, this]
    · exact Risch.GC.K.lget_eq_zero (by omega)
  rw [Risch.GC.K.yval, Risch.GC.K.toPolyY]
  simp [hz]

/-- **Horner** (`evalAtCoords`): its value at `y` is `Σ_{k ≤ N} m_k·Y^k·D^{N−k}` (`Y = yval u`, `D = d`, `N = deg m`). -/
lemma yval_evalAtCoords (hv : C.low.length = C.n) (u : List (Poly F)) (d m : Poly F) :
    Risch.GC.K.yval C (evalAtCoords C u d m) = ∑ k ∈ Finset.range (m.natDegree + 1),
      ιA (Polynomial.C (m.coeff k)) * Risch.GC.K.yval C u ^ k * ιA (tp d) ^ (m.natDegree - k) := by
  set N := m.natDegree
  set Y := Risch.GC.K.yval C u
  set f : ℕ → List (Poly F) → List (Poly F) := fun k acc =>
    ladd (yreduce C.n C.low (lmul acc u)) [pCK (m.coeff k) * d ^ (N - k)] with hf
  have hstep : ∀ k acc, Risch.GC.K.yval C (f k acc) =
      Risch.GC.K.yval C acc * Y + ιA (Polynomial.C (m.coeff k)) * ιA (tp d) ^ (N - k) := by
    intro k acc
    rw [hf]; dsimp only
    rw [Risch.GC.K.yval_ladd, Risch.GC.K.yval_yreduce C hv, Risch.GC.K.yval_lmul, yval_single,
      CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pCK, CPolynomial.C_toPoly, map_mul, map_pow]
  have key : ∀ j ≤ N, Risch.GC.K.yval C ((List.range' (N - j) j).foldr f [pCK (m.coeff N)]) =
      ∑ k ∈ Finset.range (j + 1), ιA (Polynomial.C (m.coeff (N - j + k))) * Y ^ k *
        ιA (tp d) ^ (N - (N - j + k)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [yval_single, pCK, CPolynomial.C_toPoly]
    | succ j ih =>
      intro hj
      have hr : List.range' (N - (j + 1)) (j + 1) = (N - (j + 1)) :: List.range' (N - j) j := by
        rw [List.range'_succ]; congr 2; omega
      rw [hr, List.foldr_cons, hstep, ih (by omega), Finset.sum_range_succ' _ (j + 1), Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [show N - (j + 1) + (k + 1) = N - j + k by omega, pow_succ]; ring
      · simp
  have := key N le_rfl
  rw [Nat.sub_self, ← List.range_eq_range'] at this
  rw [evalAtCoords]
  convert this using 2 with k hk
  simp

/-- A checked `evalAtCoords` makes `c` a root of `m`: `aeval c m = 0` in `FF C` (over `F[x]`, `m`'s coefficients
as constants). -/
lemma aeval_cElt_eq_zero [Nontrivial (FF C)] (hv : C.low.length = C.n) (u : List (Poly F)) (d m : Poly F)
    (hd : d ≠ 0) (h : (evalAtCoords C u d m).all (· == 0) = true) :
    Polynomial.aeval (cElt C u d) ((tp m).map Polynomial.C) = 0 := by
  have htd : tp d ≠ 0 := fun h0 => hd (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hu : ιA (tp d) * KR.invA C (tp d) = 1 := KR.mul_invA C htd
  have hD : IsUnit (ιA (tp d) ^ m.natDegree) := (IsUnit.of_mul_eq_one _ hu).pow _
  apply hD.mul_left_cancel
  rw [mul_zero, ← yval_zeros C h, yval_evalAtCoords C hv, Polynomial.aeval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective), CPolynomial.toPoly_natDegree, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Polynomial.coeff_map, ← CPolynomial.coeff_toPoly, Algebra.smul_def, cElt, mul_pow,
    show ιA (tp d) ^ m.natDegree = ιA (tp d) ^ (m.natDegree - k) * ιA (tp d) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk']]
  calc ιA (tp d) ^ (m.natDegree - k) * ιA (tp d) ^ k *
        (ιA (Polynomial.C (m.coeff k)) * (Risch.GC.K.yval C u ^ k * KR.invA C (tp d) ^ k))
      = ιA (Polynomial.C (m.coeff k)) * Risch.GC.K.yval C u ^ k * ιA (tp d) ^ (m.natDegree - k) *
          (ιA (tp d) * KR.invA C (tp d)) ^ k := by ring
    _ = _ := by rw [hu, one_pow, mul_one]

end Horner

section Roots

variable {F : Type} [Field F] [DecidableEq F] (C : Curve F)

local notation "ιA" => algebraMap (Polynomial F) (FF C)

/-- Over an algebraically closed `F`, in the field `FF C`, a root of a nonzero `g ∈ F[T]` is a constant. -/
lemma isConst_of_aeval [IsAlgClosed F] [Fact (Irreducible C.toPolyK)] {z : FF C} {g : Polynomial F} (hg : g ≠ 0)
    (h : Polynomial.aeval z (g.map Polynomial.C) = 0) : IsConst C z := by
  rw [(IsAlgClosed.splits g).eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map, map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd ((map_eq_zero_iff _ (KR.algebraMap_injective C)).1 h1)
      (Polynomial.C_ne_zero.2 (leadingCoeff_ne_zero.2 hg))
  · obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
    refine ⟨x, ?_⟩
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C] at hx0
    exact (sub_eq_zero.1 hx0).symm

end Roots

section MapK

variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L] (φ : K →+* L)

local notation "tp" => CPolynomial.toPoly

lemma toPoly_mapC (C : Curve K) : (CM.mapC φ C).toPoly = C.toPoly.map (Polynomial.mapRingHom φ) := by
  simp only [Curve.toPoly, CM.mapC, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  congr 2
  by_cases hi : i < C.low.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map,
      CM.toPoly_pm]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]; simp

lemma evalAtCoords_map (C : Curve K) (u : List (Poly K)) (d m : Poly K) :
    evalAtCoords (CM.mapC φ C) (CM.LM φ u) (CM.pm φ d) (CM.pm φ m) = CM.LM φ (evalAtCoords C u d m) := by
  simp only [evalAtCoords, CM.natDegree_pm, CM.coeff_pm]
  induction (List.range m.natDegree) with
  | nil => simp [CM.LM, CM.pCK_pm]
  | cons k ks ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, CM.lmul_LM]
    show ladd (yreduce C.n (CM.LM φ C.low) (CM.LM φ _)) [pCK (φ (m.coeff k)) * CM.pm φ d ^ (m.natDegree - k)] = _
    rw [CM.yreduce_LM, show [pCK (φ (m.coeff k)) * CM.pm φ d ^ (m.natDegree - k)] =
      CM.LM φ [pCK (m.coeff k) * d ^ (m.natDegree - k)] by simp [CM.LM, CM.pCK_pm], CM.ladd_LM]

lemma notConstClause_map (n : ℕ) (u : List (Poly K)) (d : Poly K) :
    notConstClause n (CM.LM φ u) (CM.pm φ d) = notConstClause n u d := by
  simp only [notConstClause, CM.lget_LM, CM.bne_pm, CM.leadingCoeff_pm, ← CM.pCK_pm, ← map_mul, map_zero]
  congr 1
  refine congrArg _ (funext fun i => ?_)
  rw [show (0 : Poly L) = CM.pm φ 0 from (map_zero _).symm, CM.bne_pm]

end MapK

section Sound

variable {K : Type} [Field K] [DecidableEq K]

local notation "tp" => CPolynomial.toPoly

/-- **The refusal is sound** (ADR 0065 §11.5 row "refuse, h ≥ 2"; `checkConstants` signed off 2026-12-13). If the
certificate checks, `F` is not absolutely irreducible. Proof: over `K̄`, if `AbsIrr C`, `FF C̄` is a field in which
`c` is a root of `m ≠ 0`, so `c` is a constant (`isConst_of_aeval`); by `const_iff` (E's canonical representation)
its coordinates are `(a, 0, …, 0)`, i.e. the checker's clause "c is not a constant" (`notConst_iff`: `c ∉ K`)
fails — over `K̄`, hence over `K` (`notConstClause_map`). -/
theorem checkConstants_sound (C : Curve K) (c : List (Poly K)) (m : Poly K) (h : checkConstants C c m = true) :
    ¬ AbsIrr C := by
  classical
  intro hA
  simp only [checkConstants, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn2, hlow⟩, hlen⟩, hd⟩, hm⟩, hev⟩, hcl⟩ := h
  set φ := algebraMap K (AlgebraicClosure K)
  set C' := CM.mapC φ C
  have hlow' : C'.low.length = C'.n := by simp [C', CM.mapC, CM.LM, hlow]
  have hn' : C'.n = C.n := rfl
  haveI : Nontrivial (FF C') := KR.nontrivial_FF C' hlow' (by rw [hn']; omega)
  have hirr : Irreducible C'.toPolyK := by
    have h1 : Irreducible C'.toPoly := by rw [toPoly_mapC]; exact hA
    exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (Risch.GC.K.toPoly_monic C')).1 h1
  haveI : Fact (Irreducible C'.toPolyK) := ⟨hirr⟩
  set u := c.take C.n
  set d := lget c C.n
  have hd' : CM.pm φ d ≠ 0 := by
    intro h0; apply hd; exact CM.pm_injective φ (by rw [h0, map_zero])
  have hev' : (evalAtCoords C' (CM.LM φ u) (CM.pm φ d) (CM.pm φ m)).all (· == 0) = true := by
    rw [evalAtCoords_map, CM.LM, List.all_map]
    refine List.all_eq_true.2 fun x hx => ?_
    have := List.all_eq_true.1 hev x hx
    simp only [Function.comp_apply, beq_iff_eq] at this ⊢
    rw [this, map_zero]
  have hroot := aeval_cElt_eq_zero C' hlow' (CM.LM φ u) (CM.pm φ d) (CM.pm φ m) hd' hev'
  have hm' : tp (CM.pm φ m) ≠ 0 := by
    intro h0; apply hm; apply CM.pm_injective φ; rw [map_zero]
    exact CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])
  have hconst := isConst_of_aeval C' hm' hroot
  have hulen : (CM.LM φ u).length ≤ C'.n := by simp [CM.LM, u, hn']
  have := (const_iff C' hlow' (by rw [hn']; omega) (CM.LM φ u) (CM.pm φ d) hulen hd').1 hconst
  rw [hn', notConstClause_map] at this
  have hcl' : notConstClause C.n u d = true := hcl
  rw [this] at hcl'
  exact Bool.false_ne_true hcl'

end Sound

section AtInf

variable {K : Type} [Field K] [DecidableEq K]

local notation "tp" => CPolynomial.toPoly

/-- `q ↦ q(1/t)`, `K[t] → K(t)`. -/
noncomputable def invXev : Polynomial K →+* RatFunc K :=
  Polynomial.eval₂RingHom (algebraMap K (RatFunc K)) (RatFunc.X⁻¹)

/-- `t^N · f(1/t) = reflect N f` (evaluated at `1/t`: `f(1/t) = reflect_N(f) · t^{−N}`). -/
lemma invXev_reflect (N : ℕ) (f : Polynomial K) (hf : f.natDegree ≤ N) :
    invXev (Polynomial.reflect N f) * RatFunc.X ^ N = algebraMap (Polynomial K) (RatFunc K) f := by
  haveI : Invertible (RatFunc.X : RatFunc K) := invertibleOfNonzero RatFunc.X_ne_zero
  have h := Polynomial.eval₂_reflect_mul_pow (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K) N f hf
  rw [invOf_eq_inv] at h
  rw [invXev, Polynomial.coe_eval₂RingHom, h, ← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_def]

lemma invXev_ne_zero {p : Polynomial K} (hp : p ≠ 0) : invXev p ≠ 0 := by
  intro h0
  set N := p.natDegree
  have hq : (Polynomial.reflect N p).natDegree ≤ N := by
    have := Polynomial.natDegree_reflect_le (N := N) (p := p); omega
  have h := invXev_reflect N (Polynomial.reflect N p) hq
  rw [Polynomial.reflect_reflect, h0, zero_mul] at h
  exact (Polynomial.reflect_eq_zero_iff.not.2 hp)
    ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).1 h.symm)

/-- `σ : K(t) → K(t)`, `t ↦ 1/t`. -/
lemma invXev_nzd : nonZeroDivisors (Polynomial K) ≤ Submonoid.comap invXev (nonZeroDivisors (RatFunc K)) :=
  fun p hp => mem_nonZeroDivisors_of_ne_zero (invXev_ne_zero (nonZeroDivisors.ne_zero hp))

noncomputable def sigmaInv : RatFunc K →+* RatFunc K := RatFunc.liftRingHom invXev invXev_nzd

lemma sigmaInv_algebraMap (q : Polynomial K) : sigmaInv (algebraMap (Polynomial K) (RatFunc K) q) = invXev q := by
  rw [sigmaInv, RatFunc.liftRingHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

lemma tp_recip (a : Poly K) (k : ℕ) (ha : a.natDegree ≤ k) : tp (recip a k) = Polynomial.reflect k (tp a) := by
  have hs : tp (recip a k) = ∑ j ∈ Finset.range (k + 1), Polynomial.C (a.coeff (k - j)) * Polynomial.X ^ j := by
    have h1 : tp (recip a k) = ((List.range (k + 1)).map fun j =>
        tp (pCK (a.coeff (k - j)) * pXK ^ j)).sum := by
      rw [recip]
      exact (map_list_sum (CPolynomial.ringEquiv (R := K)) _).trans (by rw [List.map_map]; rfl)
    rw [h1]
    simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pCK, pXK, CPolynomial.C_toPoly, CPolynomial.X_toPoly]
    exact Polynomial.coeff_inj.mp rfl
  rw [hs]
  ext i
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_reflect]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ≤ k
  · rw [Finset.sum_eq_single i (fun j _ hj => if_neg (Ne.symm hj)) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
      if_pos rfl, Polynomial.revAt_le hi, ← CPolynomial.coeff_toPoly]
  · have hrev : Polynomial.revAt k i = i := by
      show (if i ≤ k then k - i else i) = i
      rw [if_neg hi]
    rw [Finset.sum_eq_zero (fun j hj => if_neg (by intro h; subst h; simp at hj; omega)), hrev]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
    rw [CPolynomial.toPoly_natDegree]; omega

lemma sigmaInv_recip (a : Poly K) (k : ℕ) (ha : a.natDegree ≤ k) :
    sigmaInv (algebraMap (Polynomial K) (RatFunc K) (tp (recip a k))) =
      algebraMap (Polynomial K) (RatFunc K) (tp a) * (RatFunc.X⁻¹) ^ k := by
  rw [sigmaInv_algebraMap, tp_recip a k ha]
  have h := invXev_reflect k (tp a) (by rw [CPolynomial.toPoly_natDegree]; exact ha)
  rw [inv_pow, ← h, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), mul_one]

lemma foldl_maxif_ge {l : List ℕ} (P : ℕ → Prop) [DecidablePred P] (h : ℕ → ℕ) :
    ∀ init, init ≤ l.foldl (fun acc i => if P i then acc else max acc (h i)) init ∧
      ∀ i ∈ l, ¬ P i → h i ≤ l.foldl (fun acc i => if P i then acc else max acc (h i)) init := by
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, List.mem_cons]
    set init' := if P x then init else max init (h x)
    obtain ⟨h1, h2⟩ := ih init'
    refine ⟨le_trans (by simp only [init']; split_ifs <;> simp) h1, ?_⟩
    rintro i (rfl | hi) hPi
    · exact le_trans (by simp only [init', if_neg hPi]; exact le_max_right _ _) h1
    · exact h2 i hi hPi

/-- `deg aᵢ ≤ (n − i)·E` for `E = infExp` (the scaling exponent at infinity). -/
lemma natDegree_le_infExp (C : Curve K) (i : ℕ) (hi : i < C.n) :
    (C.low.getD i 0).natDegree ≤ (C.n - i) * C.infExp := by
  by_cases ha : C.low.getD i 0 = 0
  · rw [ha, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hm : 1 ≤ C.n - i := by omega
  set d := (C.low.getD i 0).natDegree
  have key := (foldl_maxif_ge (l := List.range C.n) (fun i => C.low.getD i 0 = 0)
    (fun i => ((C.low.getD i 0).natDegree + (C.n - i) - 1) / (C.n - i)) 0).2 i (List.mem_range.2 hi) ha
  have hE : (d + (C.n - i) - 1) / (C.n - i) ≤ C.infExp := by
    refine le_trans key (le_of_eq ?_)
    rw [Curve.infExp]
    congr 1; funext acc j
    by_cases hj : C.low.getD j 0 = 0 <;> simp [hj]
  have hdm := Nat.div_add_mod (d + (C.n - i) - 1) (C.n - i)
  have hmod := Nat.mod_lt (d + (C.n - i) - 1) (show 0 < C.n - i by omega)
  calc d ≤ (C.n - i) * ((d + (C.n - i) - 1) / (C.n - i)) := by omega
    _ ≤ (C.n - i) * C.infExp := Nat.mul_le_mul_left _ hE

lemma atInf_low_length (C : Curve K) : C.atInf.low.length = C.atInf.n := by
  simp [Curve.atInf]

lemma lget_atInf (C : Curve K) (j : ℕ) :
    lget C.atInf.low j = if j < C.n then recip (C.low.getD j 0) ((C.n - j) * C.infExp) else 0 := by
  by_cases hj : j < C.n
  · simp [Curve.atInf, lget, hj]
  · rw [if_neg hj, lget, List.getD_eq_default]; simp [Curve.atInf]; omega

/-- **The curve at infinity under `t ↦ 1/t`** is `F` with its roots scaled by `t^{−E}`:
`σ(F∞) = scaleRoots F (t^{−E})` (coefficientwise: `σ(t^{(n−i)E} aᵢ(1/t)) = aᵢ·t^{−(n−i)E}`). -/
lemma map_atInf (C : Curve K) (hv : C.low.length = C.n) :
    C.atInf.toPolyK.map sigmaInv = Polynomial.scaleRoots C.toPolyK ((RatFunc.X⁻¹) ^ C.infExp) := by
  have hv' : C.atInf.low.length = C.atInf.n := atInf_low_length C
  have hn : C.atInf.n = C.n := rfl
  ext j
  rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, KR.natDegree_toPolyK'' C hv, Curve.toPolyK,
    Curve.toPolyK, Polynomial.coeff_map, Polynomial.coeff_map, Risch.GC.K.coeff_toPoly_curve C.atInf hv',
    Risch.GC.K.coeff_toPoly_curve C hv, hn]
  by_cases hjn : j = C.n
  · subst hjn; simp
  rw [if_neg hjn, if_neg hjn, lget_atInf]
  by_cases hj : j < C.n
  · rw [if_pos hj, sigmaInv_recip _ _ (natDegree_le_infExp C j hj), ← pow_mul, mul_comm C.infExp]
    rfl
  · rw [if_neg hj, lget, List.getD_eq_default _ _ (by omega)]; simp

lemma irreducible_scaleRoots {k : Type} [Field k] {p : Polynomial k} (hp : Irreducible p) {s : k} (hs : s ≠ 0) :
    Irreducible (p.scaleRoots s) := by
  have hinv : ∀ q : Polynomial k, (q.scaleRoots s).scaleRoots s⁻¹ = q := fun q => by
    rw [← Polynomial.scaleRoots_mul, mul_inv_cancel₀ hs, Polynomial.scaleRoots_one]
  refine ⟨fun hu => hp.not_isUnit ?_, fun a b hab => ?_⟩
  · rw [Polynomial.isUnit_iff_degree_eq_zero] at hu ⊢
    have h0 : p ≠ 0 := hp.ne_zero
    rw [Polynomial.degree_eq_natDegree h0]
    rw [Polynomial.degree_eq_natDegree (fun h => by simp [h] at hu), Polynomial.natDegree_scaleRoots] at hu
    exact hu
  · have hp' : p = a.scaleRoots s⁻¹ * b.scaleRoots s⁻¹ := by
      rw [← Polynomial.mul_scaleRoots_of_noZeroDivisors, ← hab, hinv]
    rcases hp.isUnit_or_isUnit hp' with h | h
    · left
      have ha0 : a ≠ 0 := fun h0 => by simp [h0] at h
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at h),
        Polynomial.natDegree_scaleRoots] at h
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0]; exact h
    · right
      have hb0 : b ≠ 0 := fun h0 => by simp [h0] at h
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at h),
        Polynomial.natDegree_scaleRoots] at h
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0]; exact h

/-- Irreducibility over `K(x)` passes to the curve at infinity (over `K(t)`). -/
theorem irreducible_atInf (C : Curve K) (hv : C.low.length = C.n) (hirr : Irreducible C.toPolyK) :
    Irreducible C.atInf.toPolyK := by
  have hm : C.atInf.toPolyK.Monic := Polynomial.Monic.map _ (Risch.GC.K.toPoly_monic C.atInf)
  refine Polynomial.Monic.irreducible_of_irreducible_map sigmaInv _ hm ?_
  rw [map_atInf C hv]
  exact irreducible_scaleRoots hirr (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))

/-- **T9's `Δ ≠ 0` at infinity**: on an absolutely irreducible valid curve the producer's discriminant of the power
basis of `C.atInf` is nonzero (`F∞` is irreducible over `K(t)`, `irreducible_atInf`). -/
theorem discOf_atInf_powBasis_ne_zero [CharZero K] {C : Curve K} (hA : AbsIrr C) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) : discOf C.atInf (powBasis C.n) ≠ 0 :=
  discOf_powBasis_ne_zero_of_irr C.atInf (irreducible_atInf C hl (irreducible_toPolyK_of_absIrr hA)) hn
    (atInf_low_length C)

end AtInf

end Risch.GC.R2

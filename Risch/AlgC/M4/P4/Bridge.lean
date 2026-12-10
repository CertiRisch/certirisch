import Risch.AlgC.M4.P4.ResPoly

/-!
# ADR 0062 P4: the bridge `ρ(β) = res_{p₀}(g)`

Lists of `PQ` (series in `t` over `ℚ[Y]/(topF)`) evaluated at a root `β` of `topF` give power series over `Ck` (`evS`).
Below `t^K`, the list operations agree with power-series arithmetic (`topF(β) = 0` makes `amod` harmless); the computed
branch `infSerP` is the Hensel branch at `β`; and `rhoP` at `β` is the residue at the normalized place over `β`.
-/

open Polynomial

namespace Risch.AlgC.M4.P4

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P3

local notation "tp" => CPolynomial.toPoly

section Ev

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (C : Curve) (β : Ck)

/-- `p(β)`. -/
noncomputable def evB (p : PQ) : Ck := (tp p).eval₂ (algebraMap ℚ Ck) β

/-- A list series evaluated at `β`. -/
noncomputable def evS (s : List PQ) : PowerSeries Ck := PowerSeries.mk fun m => evB β (lget s m)

variable {C β}
variable (hβ : (tp (topB C)).eval₂ (algebraMap ℚ Ck) β = 0) (hv : C.low.length = C.n)

include hβ hv in
theorem evB_amod (p : PQ) : evB β (amod C p) = evB β p := by
  have hm := topB_monic C hv
  rw [evB, evB, amod, Risch.GC.toPoly_mod_monic hm, Polynomial.mod_def, hm.leadingCoeff, inv_one, Polynomial.C_1,
    mul_one]
  conv_rhs => rw [← Polynomial.modByMonic_add_div (tp p) (tp (topB C))]
  rw [eval₂_add, eval₂_mul, hβ, zero_mul, add_zero]

theorem evB_add (p q : PQ) : evB β (p + q) = evB β p + evB β q := by
  rw [evB, evB, evB, CPolynomial.toPoly_add, eval₂_add]
theorem evB_mul (p q : PQ) : evB β (p * q) = evB β p * evB β q := by
  rw [evB, evB, evB, CPolynomial.toPoly_mul, eval₂_mul]
theorem evB_neg (p : PQ) : evB β (-p) = -evB β p := by
  rw [evB, evB, CPolynomial.toPoly_neg, eval₂_neg]
theorem evB_zero : evB β (0 : PQ) = 0 := by rw [evB, CPolynomial.toPoly_zero, eval₂_zero]
theorem evB_one : evB β (1 : PQ) = 1 := by rw [evB, CPolynomial.toPoly_one, eval₂_one]
theorem evB_pC (c : ℚ) : evB β (pC c) = algebraMap ℚ Ck c := by rw [evB, pC, CPolynomial.C_toPoly, eval₂_C]
theorem evB_sum (l : List PQ) : evB β l.sum = (l.map (evB β)).sum := by
  induction l with
  | nil => simp [evB_zero]
  | cons a l ih => rw [List.sum_cons, evB_add, ih, List.map_cons, List.sum_cons]

theorem coeff_evS (s : List PQ) (m : ℕ) : PowerSeries.coeff m (evS β s) = evB β (lget s m) := by
  rw [evS, PowerSeries.coeff_mk]

/-- `s` agrees with `A` below `t^K`. -/
def Agree (b : Ck) (K : ℕ) (s : List PQ) (A : PowerSeries Ck) : Prop :=
  ∀ m ≤ K, PowerSeries.coeff m (evS b s) = PowerSeries.coeff m A

theorem lget_range_map {f : ℕ → PQ} {K m : ℕ} (hm : m ≤ K) : lget ((List.range (K + 1)).map f) m = f m := by
  rw [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl

include hβ hv in
theorem agree_sMul {K : ℕ} {a b : List PQ} {A B : PowerSeries Ck} (ha : Agree β K a A) (hb : Agree β K b B) :
    Agree β K (sMul C K a b) (A * B) := by
  intro m hm
  rw [coeff_evS, sMul, lget_range_map hm, evB_amod hβ hv, evB_sum, List.map_map, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, list_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Function.comp_apply, evB_mul]
  rw [← coeff_evS, ← coeff_evS, ha i (by omega), hb (m - i) (by omega)]

theorem agree_sAdd {K : ℕ} {a b : List PQ} {A B : PowerSeries Ck} (ha : Agree β K a A) (hb : Agree β K b B) :
    Agree β K (sAdd K a b) (A + B) := by
  intro m hm
  rw [coeff_evS, sAdd, lget_range_map hm, evB_add, ← coeff_evS, ← coeff_evS, ha m hm, hb m hm, map_add]

/-- A polynomial in `t` over `ℚ`, as a power series over `Ck`. -/
noncomputable def psQ (p : PQ) : PowerSeries Ck := ((tp p).map (algebraMap ℚ Ck) : PowerSeries Ck)

theorem agree_polySer (K : ℕ) (p : PQ) : Agree β K (polySer p) (psQ p) := by
  intro m _
  rw [coeff_evS, psQ, Polynomial.coeff_coe, coeff_map, polySer, lget, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  by_cases hm : m < p.natDegree + 1
  · rw [List.getElem?_range hm, Option.map_some, Option.getD_some, evB_pC, CPolynomial.coeff_toPoly]
  · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none, evB_zero,
      coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega), map_zero]

theorem agree_nil (K : ℕ) : Agree β K [] 0 := by
  intro m _; rw [coeff_evS, lget, List.getD_nil, evB_zero, map_zero]

/-- Horner. -/
theorem horner_fold (A : PowerSeries Ck) (c : ℕ → PowerSeries Ck) (n : ℕ) (S : PowerSeries Ck) :
    (List.range (n + 1)).reverse.foldl (fun acc j => acc * A + c j) S =
      S * A ^ (n + 1) + ∑ j ∈ Finset.range (n + 1), c j * A ^ j := by
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons, ih,
      Finset.sum_range_succ _ (n + 1)]
    ring

include hβ hv in
theorem agree_fEval {K : ℕ} {Y : List PQ} {A : PowerSeries Ck} (hY : Agree β K Y A) :
    Agree β K (fEval C K Y) (∑ j ∈ Finset.range (C.n + 1), psQ (ftil C j) * A ^ j) := by
  have hgen : ∀ (l : List ℕ) (acc : List PQ) (S : PowerSeries Ck), Agree β K acc S →
      Agree β K (l.foldl (fun acc j => sAdd K (sMul C K acc Y) (polySer (ftil C j))) acc)
        (l.foldl (fun acc j => acc * A + psQ (ftil C j)) S) := by
    intro l
    induction l with
    | nil => intro acc S h; exact h
    | cons j l ih =>
      intro acc S h
      exact ih _ _ (agree_sAdd (agree_sMul hβ hv h hY) (agree_polySer K _))
  have := hgen (List.range (C.n + 1)).reverse [] 0 (agree_nil K)
  rw [horner_fold, zero_mul, zero_add] at this
  exact this

/-- `ℚ[t] → Ck⟦t⟧`. -/
noncomputable abbrev ψQ : ℚ[X] →+* PowerSeries Ck := eval₂RingHom (algebraMap ℚ (PowerSeries Ck)) PowerSeries.X

theorem ψQ_eq : (ψQ : ℚ[X] →+* PowerSeries Ck) =
    (Polynomial.coeToPowerSeries.ringHom).comp (mapRingHom (algebraMap ℚ Ck)) := by
  refine Polynomial.ringHom_ext (fun q => ?_) ?_
  · exact congrArg (· q) (Subsingleton.elim ((ψQ : ℚ[X] →+* PowerSeries Ck).comp C)
      (((Polynomial.coeToPowerSeries.ringHom).comp (mapRingHom (algebraMap ℚ Ck))).comp C))
  · simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

theorem psQ_eq (p : PQ) : psQ (Ck := Ck) p = ψQ (tp p) := by
  rw [ψQ_eq, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, coe_mapRingHom]; rfl

theorem sum_ftil_eq (hv : C.low.length = C.n) (A : PowerSeries Ck) :
    ∑ j ∈ Finset.range (C.n + 1), psQ (ftil C j) * A ^ j = (C.atInf.toPoly.map ψQ).eval A := by
  have hvI : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf]
  rw [eval_map, eval₂_eq_sum_range' _ (n := C.n + 1) (by rw [Risch.GC.K.natDegree_curve _ hvI]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [psQ_eq, Risch.GC.K.coeff_toPoly_curve _ hvI, ftil, show C.atInf.n = C.n from rfl]
  split_ifs <;> simp [CPolynomial.toPoly_one]

/-- **One Newton step.** `[t^{j+1}] Q(A + t^{j+1}E) = [t^{j+1}] Q(A) + Q′(A)(0)·E(0)`. -/
theorem lin_step (Q : (PowerSeries Ck)[X]) (A E : PowerSeries Ck) (j : ℕ) :
    PowerSeries.coeff (j + 1) (Q.eval (A + PowerSeries.X ^ (j + 1) * E)) =
      PowerSeries.coeff (j + 1) (Q.eval A) +
        PowerSeries.constantCoeff ((derivative Q).eval A) * PowerSeries.constantCoeff E := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion Q A (PowerSeries.X ^ (j + 1) * E)
  rw [hk, map_add, map_add]
  have h1 : PowerSeries.coeff (j + 1) ((derivative Q).eval A * (PowerSeries.X ^ (j + 1) * E)) =
      PowerSeries.constantCoeff ((derivative Q).eval A) * PowerSeries.constantCoeff E := by
    rw [mul_left_comm, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  have h2 : PowerSeries.coeff (j + 1) (k * (PowerSeries.X ^ (j + 1) * E) ^ 2) = 0 := by
    rw [mul_pow, ← pow_mul, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [h1, h2, add_zero]

include hβ hv in
theorem evB_dInv (h2 : (topF C.n C.toPoly).Separable) :
    evB β (dInv C) * ((derivative (topF C.n C.toPoly)).map (algebraMap ℚ Ck)).eval β = 1 := by
  have hT := Risch.AlgC.M4.PB.toPoly_topB C hv
  have hcop : IsCoprime (tp (topB C)) (tp (CPolynomial.derivative (topB C))) := by
    rw [CPolynomial.derivative_toPoly, hT]; exact h2
  have hb := Risch.AlgC.M4.P3.normXgcd_inv hcop
  have := congrArg (eval₂ (algebraMap ℚ Ck) β) hb
  rw [eval₂_add, eval₂_mul, eval₂_mul, hβ, mul_zero, zero_add, eval₂_one, CPolynomial.derivative_toPoly, hT] at this
  rw [evB, dInv, eval_map]; exact this

/-- The truncation of `Z` below `t^{j+1}` plus the rest. -/
theorem split_trunc (Z A : PowerSeries Ck) (j : ℕ) (hA : ∀ i, PowerSeries.coeff i A = if i ≤ j then PowerSeries.coeff i Z else 0) :
    Z = A + PowerSeries.X ^ (j + 1) * PowerSeries.mk fun i => PowerSeries.coeff (i + j + 1) Z := by
  ext i
  rw [map_add, hA, PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · omega
  · rw [add_zero]
  · rw [PowerSeries.coeff_mk, zero_add, show i - (j + 1) + j + 1 = i by omega]
  · omega

include hβ hv in
/-- **The computed branch is the Hensel branch.** If `Z` is a root of `F̃(t, ·)` with `Z(0) = β`, then `infSerP C K`
evaluated at `β` agrees with `Z` below `t^K`. -/
theorem agree_infSerP (h2 : (topF C.n C.toPoly).Separable) (h0 : C.atInf.toPoly.map (evalRingHom 0) = topF C.n C.toPoly)
    (Z : PowerSeries Ck) (hZ : (C.atInf.toPoly.map ψQ).eval Z = 0) (hZ0 : PowerSeries.constantCoeff Z = β) (K : ℕ) :
    Agree β K (infSerP C K) Z := by
  set step : List PQ → ℕ → List PQ := fun Y m => Y ++ [amod C (-(lget (fEval C K Y) (m + 1)) * dInv C)]
  have hd : ((derivative (topF C.n C.toPoly)).map (algebraMap ℚ Ck)).eval β ≠ 0 := by
    have := evB_dInv hβ hv h2; intro h; rw [h, mul_zero] at this; exact zero_ne_one this
  -- `constantCoeff ∘ ψQ = (ℚ → Ck) ∘ eval 0`
  have hcψ : PowerSeries.constantCoeff.comp (ψQ : ℚ[X] →+* PowerSeries Ck) = (algebraMap ℚ Ck).comp (evalRingHom 0) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim
        ((PowerSeries.constantCoeff.comp (ψQ : ℚ[X] →+* PowerSeries Ck)).comp Polynomial.C)
        (((algebraMap ℚ Ck).comp (evalRingHom 0)).comp Polynomial.C))
    · simp
  have hinv : ∀ j ≤ K, (((List.range j).foldl step [amod C pX]).length = j + 1 ∧
      ∀ i ≤ j, evB β (lget ((List.range j).foldl step [amod C pX]) i) = PowerSeries.coeff i Z) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      rw [List.range_zero, List.foldl_nil, lget, List.getD_cons_zero, evB_amod hβ hv, evB, pX,
        CPolynomial.X_toPoly, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0]
    | succ j ih =>
      intro hj
      obtain ⟨hl, hc⟩ := ih (by omega)
      set Y := (List.range j).foldl step [amod C pX]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [List.length_append, hl]; rfl, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · rw [show lget (step Y j) i = lget Y i by
          simp only [step, lget, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]]
        exact hc i (by omega)
      · obtain rfl : i = j + 1 := by omega
        rw [show lget (step Y j) (j + 1) = amod C (-(lget (fEval C K Y) (j + 1)) * dInv C) by
          simp only [step, lget, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl]
        set A := evS β Y
        have hA : ∀ i, PowerSeries.coeff i A = if i ≤ j then PowerSeries.coeff i Z else 0 := fun i => by
          rw [coeff_evS]
          split_ifs with h
          · exact hc i h
          · rw [lget, List.getD_eq_default _ _ (by omega), evB_zero]
        have hsplit := split_trunc Z A j hA
        have hfe := agree_fEval hβ hv (show Agree β K Y A from fun m _ => rfl) (j + 1) hj
        rw [coeff_evS, sum_ftil_eq hv] at hfe
        have hlin := lin_step (C.atInf.toPoly.map ψQ) A (PowerSeries.mk fun i => PowerSeries.coeff (i + j + 1) Z) j
        rw [← hsplit, hZ, map_zero, PowerSeries.constantCoeff_mk, zero_add] at hlin
        have hcd : PowerSeries.constantCoeff ((derivative (C.atInf.toPoly.map ψQ)).eval A) =
            ((derivative (topF C.n C.toPoly)).map (algebraMap ℚ Ck)).eval β := by
          rw [derivative_map, eval_map, hom_eval₂, hcψ, ← eval₂_map, ← eval_map, ← derivative_map, h0]
          congr 1
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hA, if_pos (Nat.zero_le _),
            PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0]
        rw [hcd] at hlin
        rw [evB_amod hβ hv, evB_mul, evB_neg, hfe]
        have hdi := evB_dInv hβ hv h2
        linear_combination (evB β (dInv C)) * hlin + (PowerSeries.coeff (j + 1) Z) * hdi
  intro m hm
  have := (hinv K le_rfl).2 m hm
  rw [coeff_evS]
  exact this

theorem agree_one (K : ℕ) : Agree β K [1] 1 := by
  intro m _
  rw [coeff_evS, PowerSeries.coeff_one]
  rcases m with _ | m
  · rw [lget, List.getD_cons_zero, evB_one, if_pos rfl]
  · rw [lget, List.getD_cons_succ, List.getD_nil, evB_zero, if_neg (by omega)]

include hβ hv in
theorem agree_sPow {K : ℕ} {Y : List PQ} {A : PowerSeries Ck} (hY : Agree β K Y A) (k : ℕ) :
    Agree β K (sPow C K Y k) (A ^ k) := by
  induction k with
  | zero => exact agree_one K
  | succ k ih => rw [pow_succ]; exact agree_sMul hβ hv ih hY

theorem agree_foldSum {K : ℕ} (l : List (List PQ)) (L : List (PowerSeries Ck)) (hl : l.length = L.length)
    (h : ∀ i (hi : i < l.length), Agree β K (l[i]) (L[i]'(hl ▸ hi))) :
    Agree β K (l.foldl (sAdd K) []) L.sum := by
  have hgen : ∀ (l : List (List PQ)) (L : List (PowerSeries Ck)) (acc : List PQ) (S : PowerSeries Ck)
      (hlen : l.length = L.length), (∀ i (hi : i < l.length), Agree β K (l[i]) (L[i]'(hlen ▸ hi))) →
      Agree β K acc S → Agree β K (l.foldl (sAdd K) acc) (S + L.sum) := by
    intro l
    induction l with
    | nil =>
      intro L acc S hlen _ hacc
      obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
      simpa using hacc
    | cons a l ih =>
      intro L acc S hlen hel hacc
      obtain ⟨b, L', rfl⟩ : ∃ b L', L = b :: L' := by
        cases L with
        | nil => simp at hlen
        | cons b L' => exact ⟨b, L', rfl⟩
      rw [List.foldl_cons, List.sum_cons, ← add_assoc]
      exact ih L' _ _ (by simpa using hlen) (fun i hi => hel (i + 1) (by simp; omega))
        (agree_sAdd hacc (hel 0 (by simp)))
  have := hgen l L [] 0 hl h (agree_nil K)
  rwa [zero_add] at this

/-- **The inverse series.** If `a` agrees with `A` below `t^K` and `A(0) = 1`, `sInv1 K a` agrees with `A⁻¹`. -/
theorem agree_sInv1 {K : ℕ} {a : List PQ} {A : PowerSeries Ck} (ha : Agree β K a A)
    (hA0 : PowerSeries.constantCoeff A = 1) : Agree β K (sInv1 K a) A⁻¹ := by
  set W := A⁻¹
  have hAW : A * W = 1 := PowerSeries.mul_inv_cancel A (by rw [hA0]; exact one_ne_zero)
  set step : List PQ → ℕ → List PQ := fun v m =>
    v ++ [-(((List.range (m + 1)).map fun j => lget a (j + 1) * lget v (m - j)).sum)]
  have hinv : ∀ j ≤ K, (((List.range j).foldl step [1]).length = j + 1 ∧
      ∀ i ≤ j, evB β (lget ((List.range j).foldl step [1]) i) = PowerSeries.coeff i W) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      have h0 := congrArg PowerSeries.constantCoeff hAW
      rw [map_mul, hA0, one_mul, map_one] at h0
      rw [List.range_zero, List.foldl_nil, lget, List.getD_cons_zero, evB_one,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    | succ j ih =>
      intro hj
      obtain ⟨hl, hc⟩ := ih (by omega)
      set v := (List.range j).foldl step [1]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [List.length_append, hl]; rfl, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · rw [show lget (step v j) i = lget v i by
          simp only [step, lget, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]]
        exact hc i (by omega)
      · obtain rfl : i = j + 1 := by omega
        rw [show lget (step v j) (j + 1) = -(((List.range (j + 1)).map fun t => lget a (t + 1) * lget v (j - t)).sum) by
          simp only [step, lget, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl]
        have hco := congrArg (PowerSeries.coeff (j + 1)) hAW
        rw [PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hco
        simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA0, one_mul] at hco
        rw [evB_neg, evB_sum, List.map_map, list_sum_range]
        have hterm : ∀ t ∈ Finset.range (j + 1), (evB β ∘ fun t => lget a (t + 1) * lget v (j - t)) t =
            PowerSeries.coeff (t + 1) A * PowerSeries.coeff (j + 1 - (t + 1)) W := fun t ht => by
          rw [Finset.mem_range] at ht
          simp only [Function.comp_apply, evB_mul]
          rw [← coeff_evS, ha (t + 1) (by omega), hc (j - t) (by omega), show j + 1 - (t + 1) = j - t by omega]
        rw [Finset.sum_congr rfl hterm]
        linear_combination -hco
  intro m hm
  rw [coeff_evS]
  exact (hinv K le_rfl).2 m hm

/-- `Σ_{j ≤ k} a_{k−j} Xʲ` (`= X^k·a(1/X)` for `deg a ≤ k`). -/
noncomputable def revPoly (a : ℚ[X]) (k : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C (a.coeff (k - j)) * X ^ j

theorem coeff_ψQ (p : ℚ[X]) (j : ℕ) : PowerSeries.coeff j (ψQ (Ck := Ck) p) = algebraMap ℚ Ck (p.coeff j) := by
  rw [ψQ_eq, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, coe_mapRingHom,
    coeff_map]

theorem agree_revList (K : ℕ) (c : PQ) (m : ℕ) :
    Agree β K ((List.range (m + 1)).map fun j => pC (c.coeff (m - j))) (ψQ (revPoly (tp c) m)) := by
  intro j _
  rw [coeff_evS, coeff_ψQ, revPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < m + 1
  · rw [List.getElem?_range hj, Option.map_some, Option.getD_some, evB_pC, if_pos (Finset.mem_range.2 hj),
      CPolynomial.coeff_toPoly]
  · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none, evB_zero,
      if_neg (fun h => hj (Finset.mem_range.1 h)), map_zero]

end Ev

/-! ### The last step: `ρ(β)` is the residue at the normalized place -/

section Rho

open Risch.Hyp Risch.Hyp.Laurent Risch.AlgC.M1

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

theorem ofPS_ψQ (p : ℚ[X]) :
    HahnSeries.ofPowerSeries ℤ Ck (ψQ p) = p.eval₂ (algebraMap ℚ (LaurentSeries Ck)) T := by
  have : (HahnSeries.ofPowerSeries ℤ Ck).comp (ψQ : ℚ[X] →+* PowerSeries Ck) =
      eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) T := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim (((HahnSeries.ofPowerSeries ℤ Ck).comp ψQ).comp Polynomial.C)
        ((eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) T).comp Polynomial.C))
    · simp [T, HahnSeries.ofPowerSeries_X]
  exact RingHom.congr_fun this p

/-- At a place with `φ(x) = t⁻¹`, `φ(y)·t` is a power-series root of `F̃(t, ·)` with constant term `[t⁻¹]φ(y)`. -/
theorem branch_of_place (hC : ClassP inp.C) (q : DPlace Ck L) (hqx : q.φ R.x = T⁻¹) :
    ∃ Z : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck Z = q.φ R.y * T ∧
      (inp.C.atInf.toPoly.map ψQ).eval Z = 0 ∧ PowerSeries.constantCoeff Z = (q.φ R.y).coeff (-1) := by
  obtain ⟨⟨hn, hv, hsh⟩, h2, -⟩ := id hC
  have hE := infExp_eq_one inp.C ⟨hn, hv, hsh⟩ h2
  have hFt : inp.C.atInf.toPoly.eval₂ (eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) T) (q.φ R.y * T) = 0 := by
    rw [atInf_eval inp.C hv hE T _ T_ne_zero, mul_assoc, mul_inv_cancel₀ T_ne_zero, mul_one, ← hqx,
      Risch.AlgC.M4.P4.φ_curve R q, mul_zero]
  have hcomp : (HahnSeries.ofPowerSeries ℤ Ck).comp (ψQ : ℚ[X] →+* PowerSeries Ck) =
      eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) T := RingHom.ext fun p => ofPS_ψQ p
  have htop : (0 : WithTop ℤ) ≤ (q.φ R.y * T).orderTop := by
    refine Risch.AlgC.M3.orderTop_nonneg_of_root _ (inp.C.atInf.toPoly.map ψQ) ((Risch.GC.K.toPoly_monic _).map _) ?_
    rw [eval₂_map, show algebraMap (PowerSeries Ck) (LaurentSeries Ck) = HahnSeries.ofPowerSeries ℤ Ck from rfl,
      hcomp]
    exact hFt
  obtain ⟨Z, hZ⟩ := exists_ofPS htop
  refine ⟨Z, hZ, ?_, ?_⟩
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, ← hFt, ← hcomp, ← hZ, eval_map, hom_eval₂]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ), hZ,
      T, show ((0 : ℕ) : ℤ) = -1 + 1 by simp, HahnSeries.coeff_mul_single_add, mul_one]

theorem foldl_max_ge (f : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    acc ≤ l.foldl (fun a k => max a (f k)) acc ∧ ∀ k ∈ l, f k ≤ l.foldl (fun a k => max a (f k)) acc := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max acc (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact le_trans (le_max_right _ _) h1
    · exact h2 k hk

theorem bndG_ge (n : ℕ) (c : List PQ) (k : ℕ) (hk : k < n) : (lget c k).natDegree + k ≤ bndG n c := by
  rw [bndG, List.foldl_map]
  exact (foldl_max_ge (fun k => (lget c k).natDegree + k) (List.range n) 0).2 k (List.mem_range.2 hk)

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

/-- `c(t⁻¹)·t^{−k}·Zᵏ = t^{−B}·(rev_{B−k} c)(t)·Zᵏ` for `deg c + k ≤ B`. -/
theorem term_inf (c : ℚ[X]) (k B : ℕ) (hc : c.natDegree + k ≤ B) (Z : LaurentSeries Ck) :
    c.eval₂ (algebraMap ℚ (LaurentSeries Ck)) T⁻¹ * (Z * T⁻¹) ^ k =
      (T ^ B)⁻¹ * ((revPoly c (B - k)).eval₂ (algebraMap ℚ (LaurentSeries Ck)) T * Z ^ k) := by
  have h := recip_eval c (B - k) (by omega) (T : LaurentSeries Ck) T_ne_zero
  rw [← revPoly] at h
  rw [h]
  have hBk : (T : LaurentSeries Ck) ^ B = T ^ (B - k) * T ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hBk, mul_pow, inv_pow]
  field_simp [T_ne_zero]

/-- **The bridge.** At a place with `φ(x) = t⁻¹`, the residue of `g dx` is `ρ` evaluated at `β = [t⁻¹]φ(y)`. -/
theorem rho_res (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) (q : DPlace Ck L)
    (hqx : q.φ R.x = T⁻¹) :
    q.res R.gVal = evB ((q.φ R.y).coeff (-1)) (rhoP inp.C (hermP inp.C (gP inp)).r) := by
  obtain ⟨Z, hZ, hFZ, hZ0⟩ := branch_of_place R hC q hqx
  set β := (q.φ R.y).coeff (-1)
  set r := (hermP inp.C (gP inp)).r
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  have hy : q.φ R.y = HahnSeries.ofPowerSeries ℤ Ck Z * T⁻¹ := by
    rw [hZ, mul_assoc, mul_inv_cancel₀ T_ne_zero, mul_one]
  -- the residue, as a Laurent series computation
  have hφψ : ∀ p : ℚ[X], q.φ (R.ψ (ι (p.map (algebraMap ℚ Ck)))) = p.eval₂ (algebraMap ℚ (LaurentSeries Ck)) T⁻¹ :=
    fun p => by
      rw [R.ψ_algebraMap, DPlace.φ_aeval, hqx, aeval_def, eval₂_map]
      congr 1
      exact Subsingleton.elim _ _
  rw [gVal_herm R hC hd, DPlace.res_add, DPlace.res_deriv, zero_add, DPlace.res, map_div₀, map_sum,
    DPlace.w_eq R q, hqx]
  simp only [map_mul, map_pow, hφψ, hy]
  set B := bndG inp.C.n r.c
  set D := r.d.natDegree
  set rev : ℕ → ℚ[X] := fun k => revPoly (tp (lget r.c k)) (B - k)
  set Vt : PowerSeries Ck := ψQ (revPoly (tp r.d) D)
  set S : PowerSeries Ck := ∑ k ∈ Finset.range inp.C.n, ψQ (rev k) * Z ^ k
  have hVm : (tp r.d).Monic := hermV_monic inp.C hC inp.den hd
  have hDd : (tp r.d).natDegree = D := (CPolynomial.natDegree_toPoly _).symm
  have hVt0 : PowerSeries.constantCoeff Vt = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ψQ, revPoly, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.succ_pos _)), Nat.sub_zero, ← hDd,
      Polynomial.coeff_natDegree, hVm.leadingCoeff, map_one]
  -- the numerator and the denominator
  have hnum : (∑ k ∈ Finset.range inp.C.n, eval₂ (algebraMap ℚ (LaurentSeries Ck)) T⁻¹ (tp (lget r.c k)) *
      (HahnSeries.ofPowerSeries ℤ Ck Z * T⁻¹) ^ k) = (T ^ B)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck S := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [term_inf _ k B (by rw [← CPolynomial.natDegree_toPoly]; exact bndG_ge _ _ k (Finset.mem_range.1 hk)),
      map_mul, map_pow, ofPS_ψQ]
  have hden : eval₂ (algebraMap ℚ (LaurentSeries Ck)) T⁻¹ (tp r.d) = (T ^ D)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck Vt := by
    have := term_inf (Ck := Ck) (tp r.d) 0 D (by rw [hDd, add_zero]) 1
    rw [pow_zero, mul_one, pow_zero, mul_one, Nat.sub_zero] at this
    rw [this, ofPS_ψQ]
  have hVne : HahnSeries.ofPowerSeries ℤ Ck Vt ≠ 0 := fun h => by
    have := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h.trans (map_zero _).symm))
    rw [hVt0, map_zero] at this; exact one_ne_zero this
  have hinvV : HahnSeries.ofPowerSeries ℤ Ck Vt⁻¹ = (HahnSeries.ofPowerSeries ℤ Ck Vt)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, mul_comm, PowerSeries.mul_inv_cancel Vt (by rw [hVt0]; exact one_ne_zero), map_one]
  have hldT : ld (T⁻¹ : LaurentSeries Ck) = -(T ^ 2)⁻¹ := by
    rw [ld_inv T_ne_zero, ld_T, neg_div, one_div]
  rw [hnum, hden, hldT]
  have hform : (T ^ B)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck S / ((T ^ D)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck Vt) *
      -(T ^ 2)⁻¹ = -(HahnSeries.single ((D : ℤ) - B - 2) (1 : Ck) * HahnSeries.ofPowerSeries ℤ Ck (S * Vt⁻¹)) := by
    rw [map_mul, hinvV, single_eq_zpow]
    rw [show ((D : ℤ) - B - 2) = (D : ℤ) + (-(B : ℤ)) + (-2) by ring, zpow_add₀ T_ne_zero, zpow_add₀ T_ne_zero,
      zpow_natCast, zpow_neg, zpow_neg, zpow_natCast, zpow_ofNat]
    field_simp
  rw [hform]
  -- `β` is a root of `topF`
  obtain ⟨⟨hn, -, hsh⟩, h2, -⟩ := id hC
  have hE := infExp_eq_one inp.C ⟨hn, hv, hsh⟩ h2
  have h0 := atInf_eval_zero inp.C ⟨hn, hv, hsh⟩ hE
  have hcψ : PowerSeries.constantCoeff.comp (ψQ : ℚ[X] →+* PowerSeries Ck) = (algebraMap ℚ Ck).comp (evalRingHom 0) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim
        ((PowerSeries.constantCoeff.comp (ψQ : ℚ[X] →+* PowerSeries Ck)).comp Polynomial.C)
        (((algebraMap ℚ Ck).comp (evalRingHom 0)).comp Polynomial.C))
    · simp
  have hβ : (tp (topB inp.C)).eval₂ (algebraMap ℚ Ck) β = 0 := by
    have := congrArg PowerSeries.constantCoeff hFZ
    rw [eval_map, hom_eval₂, hcψ, ← eval₂_map, h0, hZ0, map_zero] at this
    rw [Risch.AlgC.M4.PB.toPoly_topB inp.C hv]; exact this
  have hres : ∀ (e : ℤ) (H : PowerSeries Ck), res (-(HahnSeries.single e (1 : Ck) * HahnSeries.ofPowerSeries ℤ Ck H)) =
      -(HahnSeries.ofPowerSeries ℤ Ck H).coeff (-1 - e) := fun e H => by
    have := HahnSeries.coeff_single_mul_add (r := (1 : Ck)) (x := HahnSeries.ofPowerSeries ℤ Ck H) (a := -1 - e) (b := e)
    rw [sub_add_cancel, one_mul] at this
    rw [res, HahnSeries.coeff_neg, this]
  rw [hres]
  unfold rhoP
  dsimp only
  split_ifs with hBD
  · -- no residue
    rw [evB_zero, neg_eq_zero]
    have hneg : (-1 - ((D : ℤ) - B - 2)) < 0 := by omega
    have h0' : (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ Ck (S * Vt⁻¹)).orderTop := by
      by_cases h : HahnSeries.ofPowerSeries ℤ Ck (S * Vt⁻¹) = 0
      · rw [h, HahnSeries.orderTop_zero]; exact le_top
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h]; exact_mod_cast Risch.Hyp.order_ofPowerSeries_nonneg _
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hneg) h0')
  · set K := B + 1 - D
    have hK : (-1 - ((D : ℤ) - B - 2)) = (K : ℤ) := by simp only [K]; omega
    rw [hK, HahnSeries.ofPowerSeries_apply_coeff, evB_amod hβ hv, evB_neg, neg_inj]
    -- the agreements
    have hY := agree_infSerP hβ hv h2 h0 Z hFZ hZ0 K
    have hS : Agree β K (((List.range inp.C.n).map fun k => sMul inp.C K ((List.range (B - k + 1)).map fun j =>
        pC ((lget r.c k).coeff (B - k - j))) (sPow inp.C K (infSerP inp.C K) k)).foldl (sAdd K) []) S := by
      rw [show S = ((List.range inp.C.n).map fun k => ψQ (rev k) * Z ^ k).sum by rw [Risch.GC.list_sum_range]]
      refine agree_foldSum _ _ (by simp) fun i hi => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact agree_sMul hβ hv (agree_revList K _ _) (agree_sPow hβ hv hY _)
    have hV := agree_sInv1 (agree_revList (β := β) K r.d D) hVt0
    rw [← coeff_evS]
    exact (agree_sMul hβ hv hS hV K le_rfl).symm

end Rho

end Risch.AlgC.M4.P4

import Risch.AlgC.M2.RB.Psi
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# ADR 0058 part B, stage B2: `psGen` computes power sums (Newton)

`psGen cast a d N` (Appendix A, B.5) is an imperative loop; here:
* `psGen_eq_foldl`: it is a left fold of `psStep` over `0, …, N − 1`;
* `psGen_map`: it commutes with ring maps;
* `psGen_get`: for a monic `f` of degree `d` with coefficients `a`, split over a field, entry `m` is
  `Σ_{f(β)=0} β^m` (Newton's identities, Mathlib's `psum_eq_mul_esymm_sub_sum`, and Vieta).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

/-- The new entry at step `m` (from the entries so far). -/
def psNext {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d : ℕ)
    (s : Array R) (m : ℕ) : R :=
  if m = 0 then cast d else
    (if m ≤ d then -(cast m * a[d - m]!) else 0) +
      -(List.range' 1 (min (m - 1) d)).foldl (fun b k => b + a[d - k]! * s[m - k]!) 0

/-- One step of `psGen`'s loop. -/
def psStep {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d : ℕ)
    (s : Array R) (m : ℕ) : Array R := s.push (psNext cast a d s m)

lemma psGen_eq_foldl {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d N : ℕ) :
    psGen cast a d N = (List.range' 0 N).foldl (psStep cast a d) #[] := by
  have h : psGen cast a d N = Id.run (forIn (List.range' 0 N) (#[] : Array R)
      (fun m s => pure (ForInStep.yield (psStep cast a d s m)))) := by
    unfold psGen
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
    simp
    rw [← List.forIn_pure_yield_eq_foldl (fun m s => psStep cast a d s m)]
    congr 1
    funext m s
    by_cases h0 : m = 0
    · simp [psStep, psNext, h0]
    · by_cases hd : m ≤ d
      · simp [psStep, psNext, h0, hd]
      · simp [psStep, psNext, h0, hd]
  rw [h]
  simp

/-! ## Newton's identities on a multiset -/

/-- A multiset as the values of an enumeration. -/
lemma multiset_univ_map {K : Type*} (s : Multiset K) :
    (Finset.univ.val.map fun i : Fin s.toList.length => s.toList.get i) = s := by
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- **Newton** for the power sums `Pₘ = Σ_{β ∈ s} βᵐ`, `0 < m ≤ |s|`. -/
theorem newton_multiset {K : Type*} [Field K] [CharZero K] (s : Multiset K) (m : ℕ) (hm : 0 < m) :
    (s.map (· ^ m)).sum = (-1) ^ (m + 1) * m * s.esymm m -
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 ∈ Set.Ioo 0 m,
        (-1) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum := by
  set n := s.toList.length
  set f : Fin n → K := fun i => s.toList.get i
  have hN := congrArg (MvPolynomial.aeval (R := ℚ) f)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℚ m hm)
  have hps : ∀ j, MvPolynomial.aeval (R := ℚ) f (MvPolynomial.psum (Fin n) ℚ j) = (s.map (· ^ j)).sum := by
    intro j
    rw [MvPolynomial.psum, map_sum]
    simp only [map_pow, MvPolynomial.aeval_X]
    conv_rhs => rw [← multiset_univ_map s]
    rw [Multiset.map_map]; rfl
  have hes : ∀ j, MvPolynomial.aeval (R := ℚ) f (MvPolynomial.esymm (Fin n) ℚ j) = s.esymm j := by
    intro j
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, multiset_univ_map]
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hps, hes] at hN
  exact hN

/-- The filtered antidiagonal as `k ↦ (k, m − k)`, `1 ≤ k < m`. -/
lemma sum_antidiag_Ioo {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 ∈ Set.Ioo 0 m, g a.1 a.2 =
      ∑ k ∈ Finset.Ico 1 m, g k (m - k) := by
  refine Finset.sum_nbij' (fun a => a.1) (fun k => (k, m - k)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
    simp only [Finset.mem_Ico]; omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]; omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
    exact Prod.ext rfl (by simp; omega)
  · intro k _; rfl
  · intro a ha
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
    congr 1; omega

section Roots

open Polynomial

variable {K : Type} [Field K] [CharZero K]

/-- Power sums of a polynomial's roots. -/
noncomputable def psumR (f : K[X]) (j : ℕ) : K := (f.roots.map (· ^ j)).sum

/-- **Newton's recurrence, low range** (`1 ≤ m ≤ d`), in the coefficients of a monic split `f`. -/
theorem psumR_rec_le (f : K[X]) (hf : f.Monic) (hs : f.Splits) (m : ℕ) (h1 : 1 ≤ m)
    (hmd : m ≤ f.natDegree) :
    psumR f m + ∑ k ∈ Finset.Ico 1 m, f.coeff (f.natDegree - k) * psumR f (m - k) +
      m * f.coeff (f.natDegree - m) = 0 := by
  have hcard : Multiset.card f.roots = f.natDegree := (splits_iff_card_roots.1 hs)
  have hv : ∀ k ≤ f.natDegree, f.coeff (f.natDegree - k) = (-1) ^ k * f.roots.esymm k := by
    intro k hk
    rw [coeff_eq_esymm_roots_of_splits hs (Nat.sub_le _ _), hf.leadingCoeff, one_mul,
      Nat.sub_sub_self hk]
  have hN := newton_multiset f.roots m (by omega)
  rw [sum_antidiag_Ioo m (fun i j => (-1) ^ i * f.roots.esymm i * (f.roots.map (· ^ j)).sum)] at hN
  have hsum2 : ∑ k ∈ Finset.Ico 1 m, f.coeff (f.natDegree - k) * psumR f (m - k) =
      ∑ k ∈ Finset.Ico 1 m, (-1) ^ k * f.roots.esymm k * (f.roots.map (· ^ (m - k))).sum :=
    Finset.sum_congr rfl fun k hk => by
      rw [hv k (by simp at hk; omega)]; rfl
  rw [hsum2, hv m hmd]
  simp only [psumR]
  rw [hN, pow_succ]
  ring

/-- **Newton's recurrence, high range** (`m > d`): `Σ_β β^{m−d} f(β) = 0`. -/
theorem psumR_rec_gt (f : K[X]) (hf : f.Monic) (m : ℕ) (hmd : f.natDegree < m) :
    psumR f m + ∑ k ∈ Finset.Icc 1 f.natDegree, f.coeff (f.natDegree - k) * psumR f (m - k) = 0 := by
  set d := f.natDegree
  have hroot : ∀ β ∈ f.roots, β ^ (m - d) * f.eval β = 0 := fun β hβ => by
    rw [(mem_roots hf.ne_zero).1 hβ, mul_zero]
  have hsum : (f.roots.map fun β => β ^ (m - d) * f.eval β).sum = 0 :=
    Multiset.sum_eq_zero fun x hx => by
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx; exact hroot β hβ
  rw [← hsum]
  have hexp : ∀ β : K, β ^ (m - d) * f.eval β =
      β ^ m + ∑ k ∈ Finset.Icc 1 d, f.coeff (d - k) * β ^ (m - k) := by
    intro β
    rw [eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul, mul_add,
      Finset.mul_sum, ← pow_add, Nat.sub_add_cancel hmd.le, add_comm]
    congr 1
    refine Finset.sum_nbij' (fun x => d - x) (fun k => d - k) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro x hx; simp only [Finset.mem_range] at hx; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro x hx
      simp only [Finset.mem_range] at hx
      rw [Nat.sub_sub_self hx.le, show m - (d - x) = (m - d) + x by omega, pow_add]
      ring
  simp only [Multiset.map_congr rfl (fun β _ => hexp β), Multiset.sum_map_add, psumR]
  congr 1
  simp only [Finset.sum_eq_multiset_sum]
  rw [Multiset.sum_map_sum_map]
  refine congrArg _ (Multiset.map_congr rfl fun k _ => ?_)
  rw [Multiset.sum_map_mul_left]

lemma push_get!_lt {R : Type} [Inhabited R] (xs : Array R) (x : R) {j : ℕ} (h : j < xs.size) :
    (xs.push x)[j]! = xs[j]! := by
  rw [getElem!_pos (xs.push x) j (by simp; omega), Array.getElem_push_lt h, getElem!_pos xs j h]

lemma push_get!_eq {R : Type} [Inhabited R] (xs : Array R) (x : R) {j : ℕ} (h : j = xs.size) :
    (xs.push x)[j]! = x := by
  subst h; rw [getElem!_pos (xs.push x) _ (by simp), Array.getElem_push_eq]

lemma foldl_range'_add {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ (L s : ℕ) (init : M), (List.range' s L).foldl (fun b k => b + g k) init =
      init + ∑ k ∈ Finset.Ico s (s + L), g k := by
  intro L
  induction L with
  | zero => intro s init; simp
  | succ L ih =>
    intro s init
    rw [List.range'_succ, List.foldl_cons, ih (s + 1), add_assoc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (L + 1)), show s + (L + 1) = s + 1 + L by omega]

/-- **`psGen` computes power sums.** For a monic `f` of degree `d`, split over `K`, with `a[k] = f_k`
for `k ≤ d`, entry `m < N` of `psGen` is `Σ_{f(β)=0} βᵐ`. -/
theorem psGen_get [Inhabited K] (f : K[X]) (hf : f.Monic) (hs : f.Splits) (a : Array K) (d : ℕ)
    (hd : f.natDegree = d) (ha : ∀ k ≤ d, a[k]! = f.coeff k) (N : ℕ) :
    ∀ m < N, (psGen (fun q : ℚ => (q : K)) a d N)[m]! = psumR f m := by
  rw [psGen_eq_foldl]
  set F : ℕ → Array K := fun n => (List.range' 0 n).foldl (psStep (fun q : ℚ => (q : K)) a d) #[]
  have hsize : ∀ n, (F n).size = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      show ((List.range' 0 (n + 1)).foldl _ #[]).size = n + 1
      rw [List.range'_concat, List.foldl_append]; simp [psStep]; exact ih
  have hstep : ∀ n, F (n + 1) = (F n).push (psNext (fun q : ℚ => (q : K)) a d (F n) n) := by
    intro n; show (List.range' 0 (n + 1)).foldl _ #[] = _
    rw [List.range'_concat, List.foldl_append]
    simp only [zero_add, one_mul, List.foldl_cons, List.foldl_nil]; rfl
  have key : ∀ n, ∀ j < n, (F n)[j]! = psumR f j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rw [hstep]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjn | rfl
      · rw [push_get!_lt _ _ (by rw [hsize]; exact hjn)]; exact ih j hjn
      · rw [push_get!_eq _ _ (by rw [hsize])]
        unfold psNext
        by_cases h0 : j = 0
        · subst h0
          simp only [↓reduceIte, psumR, pow_zero, Multiset.map_const', Multiset.sum_replicate,
            nsmul_eq_mul, mul_one, ← hd, (splits_iff_card_roots.1 hs)]
          push_cast; rfl
        simp only [h0, ↓reduceIte]
        rw [foldl_range'_add]
        have hterm : ∀ k ∈ Finset.Ico 1 (1 + min (j - 1) d),
            a[d - k]! * (F j)[j - k]! = f.coeff (f.natDegree - k) * psumR f (j - k) := by
          intro k hk
          simp only [Finset.mem_Ico] at hk
          rw [ha _ (Nat.sub_le _ _), ih _ (by omega), hd]
        rw [Finset.sum_congr rfl hterm, zero_add]
        by_cases hjd : j ≤ d
        · simp only [hjd, ↓reduceIte]
          rw [show 1 + min (j - 1) d = j by omega]
          have := psumR_rec_le f hf hs j (by omega) (by omega)
          rw [ha _ (Nat.sub_le _ _), ← hd]
          push_cast
          linear_combination (-1 : K) * this
        · simp only [hjd, ↓reduceIte]
          rw [show 1 + min (j - 1) d = d + 1 by omega]
          have := psumR_rec_gt f hf j (by omega)
          rw [show Finset.Ico 1 (d + 1) = Finset.Icc 1 f.natDegree by rw [hd]; rfl] 
          linear_combination (-1 : K) * this
  exact fun m hm => key N m hm

end Roots

/-- **`psGen` commutes with ring maps** (entries in range; `a` long enough). -/
theorem psGen_map {R S : Type} [CommRing R] [Inhabited R] [CommRing S] [Inhabited S] (g : R →+* S)
    (cast : ℚ → R) (a : Array R) (d : ℕ) (ha : d < a.size) (N : ℕ) :
    ∀ m < N, (psGen (fun q => g (cast q)) (a.map g) d N)[m]! = g ((psGen cast a d N)[m]!) := by
  rw [psGen_eq_foldl, psGen_eq_foldl]
  set G : ℕ → Array R := fun n => (List.range' 0 n).foldl (psStep cast a d) #[]
  set H : ℕ → Array S := fun n => (List.range' 0 n).foldl (psStep (fun q => g (cast q)) (a.map g) d) #[]
  have step : ∀ {T : Type} [CommRing T] [Inhabited T] (c : ℚ → T) (b : Array T) (n : ℕ),
      (List.range' 0 (n + 1)).foldl (psStep c b d) #[] =
        ((List.range' 0 n).foldl (psStep c b d) #[]).push
          (psNext c b d ((List.range' 0 n).foldl (psStep c b d) #[]) n) := by
    intro T _ _ c b n
    rw [List.range'_concat, List.foldl_append]
    simp only [zero_add, one_mul, List.foldl_cons, List.foldl_nil]; rfl
  have size : ∀ {T : Type} [CommRing T] [Inhabited T] (c : ℚ → T) (b : Array T) (n : ℕ),
      ((List.range' 0 n).foldl (psStep c b d) #[]).size = n := by
    intro T _ _ c b n
    induction n with
    | zero => rfl
    | succ n ih => rw [step]; simp [ih]
  have hga : ∀ k ≤ d, (a.map g)[k]! = g a[k]! := fun k hk => by
    rw [getElem!_pos (a.map g) k (by simp; omega), Array.getElem_map, getElem!_pos a k (by omega)]
  have key : ∀ n, ∀ j < n, (H n)[j]! = g ((G n)[j]!) := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      show ((List.range' 0 (n + 1)).foldl _ #[])[j]! = g (((List.range' 0 (n + 1)).foldl _ #[])[j]!)
      rw [step, step]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjn | rfl
      · rw [push_get!_lt _ _ (by rw [size]; exact hjn), push_get!_lt _ _ (by rw [size]; exact hjn)]
        exact ih j hjn
      · rw [push_get!_eq _ _ (by rw [size]), push_get!_eq _ _ (by rw [size])]
        unfold psNext
        by_cases h0 : j = 0
        · simp [h0]
        simp only [h0, ↓reduceIte]
        rw [foldl_range'_add, foldl_range'_add, zero_add, zero_add, map_add, map_neg, map_sum]
        congr 1
        · by_cases hjd : j ≤ d
          · simp only [hjd, ↓reduceIte, map_neg, map_mul, hga _ (Nat.sub_le _ _)]
          · simp [hjd]
        · congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_Ico] at hk
          rw [map_mul, hga _ (Nat.sub_le _ _), ih _ (by omega)]
  exact fun m hm => key N m hm

end Risch.AlgC.M2

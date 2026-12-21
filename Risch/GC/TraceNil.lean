import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.CharP.Algebra
import Risch.Lint.DroppedHyp

/-!
# T5: zero power traces ⇒ nilpotent mod `p`, in characteristic 0 (ADR 0065 §11.4, C1 totality)

* `pow_eq_zero_of_trace_pow`: over a field of characteristic 0, `tr(Mʲ) = 0` for `1 ≤ j ≤ n` ⇒ `Mⁿ = 0`.
  Proof without eigenvalues: with `χ = Xᵃ·g`, `g(0) ≠ 0`, Bézout `u·Xᵃ + v·g = 1` makes `e = (u·Xᵃ)(M)` an
  idempotent; every positive power has trace 0 (Cayley–Hamilton), so `tr e = 0`, hence `e = 0`
  (`LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero`, characteristic 0) and `Mᵃ = 0`; if `a = 0`,
  `tr χ(M) = χ(0)·n` forces `n = 0`.
* `dvd_pow_of_dvd_trace_pow`: over `K[x]`, `K` of characteristic 0, `p` squarefree: `p ∣ tr(Mʲ)` for
  `1 ≤ j ≤ n` ⇒ `p` divides every entry of `Mⁿ` (at each irreducible factor through `AdjoinRoot`).
* `pow_mem_of_mem_traceRadP`: in an algebra with a basis of `n` elements, every element `z` of the trace
  radical of `p·L` has `zⁿ ∈ p·L`; `prod_mem_of_traceRadP`: a product of `N > r(n − 1)` elements drawn from
  `r` elements of the trace radical lies in `p·L` (pigeonhole). The ideal bound `Iⁿ ⊆ p·L` is not proved.
-/

open Polynomial

namespace Risch.GC.TraceNil

variable {F : Type*} [Field F] {n : ℕ}

/-- If the traces of `M, …, Mⁿ` vanish, so do the traces of all positive powers (Cayley–Hamilton). -/
lemma trace_pow_eq_zero_all (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ j, 1 ≤ j → j ≤ n → (M ^ j).trace = 0) : ∀ j, 1 ≤ j → (M ^ j).trace = 0 := by
  have hm := M.charpoly_monic
  have hdeg : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  -- Mⁿ = −Σ_{k<n} c_k M^k
  have hCH : M ^ n = -∑ k ∈ Finset.range n, M.charpoly.coeff k • M ^ k := by
    have h0 := Matrix.aeval_self_charpoly M
    rw [hm.as_sum, hdeg] at h0
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hjn : j ≤ n
    · exact h j hj hjn
    · push Not at hjn
      have : M ^ j = -∑ k ∈ Finset.range n, M.charpoly.coeff k • M ^ (j - n + k) := by
        rw [show j = (j - n) + n by omega, pow_add, hCH, mul_neg, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_smul_comm, ← pow_add]; congr 2; omega
      rw [this, Matrix.trace_neg, Matrix.trace_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Matrix.trace_smul, ih _ (by omega) (by omega), smul_zero]

/-- Then `tr(q(M)) = q(0)·n` for every polynomial `q`. -/
lemma trace_aeval (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ j, 1 ≤ j → j ≤ n → (M ^ j).trace = 0) (q : F[X]) :
    (aeval M q).trace = q.coeff 0 * n := by
  rw [aeval_eq_sum_range, Matrix.trace_sum, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun k _ => by
    rw [Matrix.trace_smul, trace_pow_eq_zero_all M h (k + 1) (by omega), smul_zero]]
  simp [Matrix.trace_one]

/-- **Field case** (ADR 0065 C1, T5): in characteristic 0, if `tr(Mʲ) = 0` for `1 ≤ j ≤ n` then `Mⁿ = 0`. -/
theorem pow_eq_zero_of_trace_pow [CharZero F] (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ j, 1 ≤ j → j ≤ n → (M ^ j).trace = 0) : M ^ n = 0 := by
  have hχ0 : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  have hdeg : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨g, hg, hgX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly hχ0 0
  set a := rootMultiplicity 0 M.charpoly with ha
  simp only [map_zero, sub_zero] at hg hgX
  have hcop : IsCoprime (X ^ a : F[X]) g := ((irreducible_X).coprime_iff_not_dvd.2 hgX).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  -- a ≤ n
  have han : a ≤ n := by
    rw [← hdeg]
    have := natDegree_le_of_dvd (Dvd.intro _ hg.symm) hχ0
    rwa [natDegree_X_pow] at this
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · -- χ(0) ≠ 0: then tr(χ(M)) = χ(0)·n = 0 forces n = 0
    have h1 := trace_aeval M h M.charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.trace_zero] at h1
    have hc0 : M.charpoly.coeff 0 ≠ 0 := by
      intro hc
      apply hgX
      rw [X_dvd_iff]
      have : M.charpoly.coeff 0 = g.coeff 0 := by rw [hg, ha0, pow_zero, one_mul]
      rw [← this]; exact hc
    have hn : (n : F) = 0 := by
      rcases mul_eq_zero.1 h1.symm with h2 | h2
      · exact absurd h2 hc0
      · exact h2
    have : n = 0 := by exact_mod_cast hn
    subst this
    exact Subsingleton.elim _ _
  · -- e := (u Xᵃ)(M) is idempotent with trace 0, so e = 0 and Mᵃ = 0
    set e := aeval M (u * X ^ a) with he
    have hsum : e + aeval M (v * g) = 1 := by rw [he, ← map_add, huv, map_one]
    have hprod : e * aeval M (v * g) = 0 := by
      rw [he, ← map_mul, show u * X ^ a * (v * g) = u * v * (X ^ a * g) by ring, ← hg, map_mul,
        Matrix.aeval_self_charpoly, mul_zero]
    have hidem : IsIdempotentElem e := by
      unfold IsIdempotentElem
      have : aeval M (v * g) = 1 - e := by rw [← hsum, add_sub_cancel_left]
      rw [this, mul_sub, mul_one, sub_eq_zero] at hprod
      exact hprod.symm
    have htr : e.trace = 0 := by
      rw [he, trace_aeval M h, coeff_mul_X_pow', ite_eq_right_iff.2 (fun h => absurd h (by omega)), zero_mul]
    have he0 : e = 0 := by
      have hidem' : IsIdempotentElem (Matrix.toLin' e) := by
        show Matrix.toLin' e * Matrix.toLin' e = Matrix.toLin' e
        rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hidem.eq]
      have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hidem'
        (by rw [Matrix.trace_toLin'_eq]; exact htr)
      exact Matrix.toLin'.injective (by rw [this, map_zero])
    have hvg : aeval M (v * g) = 1 := by rw [← hsum, he0, zero_add]
    have hMa : M ^ a = 0 := by
      have : M ^ a = M ^ a * aeval M (v * g) := by rw [hvg, mul_one]
      rw [this, show M ^ a = aeval M (X ^ a : F[X]) by simp, ← map_mul,
        show (X ^ a : F[X]) * (v * g) = v * (X ^ a * g) by ring, ← hg, map_mul,
        Matrix.aeval_self_charpoly, mul_zero]
    exact pow_eq_zero_of_le han hMa

/-- The trace commutes with an entrywise ring map. -/
lemma trace_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    (A.map φ).trace = φ A.trace := by
  simp [Matrix.trace, map_sum]

/-- One irreducible factor: `q ∣ tr(Mʲ)` for `1 ≤ j ≤ n` ⇒ `q` divides every entry of `Mⁿ`. -/
lemma irred_dvd_pow {K : Type*} [Field K] [CharZero K] (M : Matrix (Fin n) (Fin n) K[X]) {q : K[X]}
    (hq : Irreducible q) (h : ∀ j, 1 ≤ j → j ≤ n → q ∣ (M ^ j).trace) (i k : Fin n) : q ∣ (M ^ n) i k := by
  have : Fact (Irreducible q) := ⟨hq⟩
  have : CharZero (AdjoinRoot q) :=
    charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot q)).injective
  set φ := AdjoinRoot.mk q
  have hmap : ∀ j, (M.map φ) ^ j = (M ^ j).map φ := fun j => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
  have h0 := pow_eq_zero_of_trace_pow (M.map φ) fun j hj hjn => by
    rw [hmap, trace_map_ringHom, AdjoinRoot.mk_eq_zero]; exact h j hj hjn
  have := congrFun (congrFun h0 i) k
  rw [hmap, Matrix.map_apply, Matrix.zero_apply, AdjoinRoot.mk_eq_zero] at this
  exact this

/-- A squarefree polynomial divides `y` once each of its irreducible factors does. -/
lemma squarefree_dvd_of_irred_dvd {K : Type*} [Field K] {p y : K[X]} (hp : Squarefree p)
    (h : ∀ q, Irreducible q → q ∣ p → q ∣ y) : p ∣ y := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hp0).1 hp
  set s := UniqueFactorizationMonoid.normalizedFactors p
  have hprod : s.toFinset.prod id = s.prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd, Multiset.map_id]
  refine (UniqueFactorizationMonoid.prod_normalizedFactors hp0).dvd_iff_dvd_left.1 ?_
  rw [← hprod]
  refine Finset.prod_dvd_of_coprime ?_ fun q hq => ?_
  · intro q₁ hq₁ q₂ hq₂ hne
    have hi₁ := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₁ (Multiset.mem_toFinset.1 hq₁)
    have hi₂ := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₂ (Multiset.mem_toFinset.1 hq₂)
    refine (hi₁.coprime_iff_not_dvd).2 fun hd => hne ?_
    have hass : Associated q₁ q₂ := hi₁.associated_of_dvd hi₂ hd
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q₁ (Multiset.mem_toFinset.1 hq₁),
      ← UniqueFactorizationMonoid.normalize_normalized_factor q₂ (Multiset.mem_toFinset.1 hq₂)]
    exact normalize_eq_normalize_iff.2 ⟨hass.dvd, hass.symm.dvd⟩
  · have hm := Multiset.mem_toFinset.1 hq
    exact h q (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hm)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm)

/-- **Mod p over `K[x]`** (ADR 0065 C1, T5): `K` of characteristic 0, `p` squarefree, `p ∣ tr(Mʲ)` for
`1 ≤ j ≤ n` ⇒ `p` divides every entry of `Mⁿ`. -/
theorem dvd_pow_of_dvd_trace_pow {K : Type*} [Field K] [CharZero K] (M : Matrix (Fin n) (Fin n) K[X])
    {p : K[X]} (hp : Squarefree p) (h : ∀ j, 1 ≤ j → j ≤ n → p ∣ (M ^ j).trace) (i k : Fin n) :
    p ∣ (M ^ n) i k :=
  squarefree_dvd_of_irred_dvd hp fun q hq hqp =>
    irred_dvd_pow M hq (fun j hj hjn => hqp.trans (h j hj hjn)) i k

section Algebra

variable {K : Type*} [Field K] {L : Type*} [CommRing L] [Algebra K[X] L]

/-- The trace radical of `p·L`: `{z | ∀ w, p ∣ Tr(z·w)}`. -/
def traceRadP (p : K[X]) : Set L := {z | ∀ w : L, p ∣ Algebra.trace K[X] L (z * w)}

lemma traceRadP_add {p : K[X]} {z z' : L} (hz : z ∈ traceRadP p) (hz' : z' ∈ traceRadP p) :
    z + z' ∈ traceRadP p := fun w => by rw [add_mul, map_add]; exact dvd_add (hz w) (hz' w)

lemma traceRadP_mul {p : K[X]} (l : L) {z : L} (hz : z ∈ traceRadP p) : l * z ∈ traceRadP p := fun w => by
  rw [mul_comm l z, mul_assoc]; exact hz (l * w)

lemma traceRadP_smul {p : K[X]} (c : K[X]) {z : L} (hz : z ∈ traceRadP p) : c • z ∈ traceRadP p := fun w => by
  rw [smul_mul_assoc, map_smul, smul_eq_mul]; exact dvd_mul_of_dvd_right (hz w) c

/-- **Algebra form** (ADR 0065 C1, T5; what Round 2 uses): with a basis of `n` elements, `K` of characteristic 0
and `p` squarefree, every element of the trace radical of `p·L` has `zⁿ ∈ p·L`. -/
theorem pow_mem_of_mem_traceRadP [CharZero K] (b : Module.Basis (Fin n) K[X] L) {p : K[X]}
    (hp : Squarefree p) {z : L} (hz : z ∈ traceRadP p) : ∃ o : L, z ^ n = algebraMap K[X] L p * o := by
  classical
  set M := Algebra.leftMulMatrix b z
  have hpow : ∀ j, M ^ j = Algebra.leftMulMatrix b (z ^ j) := fun j => (map_pow _ _ _).symm
  have hent := dvd_pow_of_dvd_trace_pow M hp fun j hj _ => by
    rw [hpow, ← Algebra.trace_eq_matrix_trace b, show z ^ j = z * z ^ (j - 1) by
      rw [← pow_succ']; congr 1; omega]
    exact hz _
  choose t ht using hent
  set r : Fin n → K[X] := fun i => ∑ k, t i k * b.repr 1 k
  have hrep : ∀ i, b.repr (z ^ n) i = p * r i := by
    intro i
    have := congrFun (Algebra.leftMulMatrix_mulVec_repr b (z ^ n) 1) i
    rw [mul_one] at this
    rw [← this, ← hpow, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [ht i k]; ring
  refine ⟨∑ i, r i • b i, ?_⟩
  rw [← b.sum_repr (z ^ n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrep i, mul_smul, Algebra.smul_def]

/-- **Products of generators** (pigeonhole): if `G₀, …, G_{r−1}` lie in the trace radical, every product of
`N > r·(n − 1)` of them lies in `p·L`. (The ideal bound `Iⁿ ⊆ p·L` is not proved here.) -/
theorem prod_mem_of_traceRadP [CharZero K] (b : Module.Basis (Fin n) K[X] L) {p : K[X]} (hp : Squarefree p)
    {r N : ℕ} (G : Fin r → L) (hG : ∀ a, G a ∈ traceRadP p) (f : Fin N → Fin r) (hN : r * (n - 1) < N) :
    ∃ o : L, ∏ i, G (f i) = algebraMap K[X] L p * o := by
  classical
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (by simpa using hN)
  rw [← Finset.prod_fiberwise Finset.univ f (fun i => G (f i))]
  have hfib : ∀ c, ∏ i ∈ Finset.univ.filter (fun i => f i = c), G (f i) =
      G c ^ (Finset.univ.filter (fun i => f i = c)).card := fun c => by
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.prod_const]
  simp only [hfib]
  obtain ⟨o, ho⟩ := pow_mem_of_mem_traceRadP b hp (hG a)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hle : n ≤ (Finset.univ.filter (fun i => f i = a)).card := by
    have : n - 1 < (Finset.univ.filter (fun i => f i = a)).card := by simpa using ha
    omega
  rw [show (Finset.univ.filter (fun i => f i = a)).card = n + ((Finset.univ.filter (fun i => f i = a)).card - n)
    by omega, pow_add, ho]
  exact ⟨o * G a ^ ((Finset.univ.filter (fun i => f i = a)).card - n) *
    ∏ x ∈ Finset.univ.erase a, G x ^ (Finset.univ.filter (fun i => f i = x)).card, by ring⟩

end Algebra

end Risch.GC.TraceNil

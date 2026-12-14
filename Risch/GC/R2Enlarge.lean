import Risch.GC.R2Inv
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Discriminant
import Risch.GC.R2Solve

/-!
# C1, P5: the enlarge case of a Round-2 round (ADR 0065 §11.4, T1–T3), pieces

* `isIntegral_of_mul_mem_fg`: an element multiplying a finitely generated submodule containing a unit into
  itself is integral — the Cayley–Hamilton core of Mathlib's `isIntegral_of_smul_mem_submodule` without its
  `IsDomain` (here `FF C` has zero divisors; the unit is `p·1`, a unit of the `RatFunc K`-algebra).
-/

namespace Risch.GC.R2

open Polynomial

/-- **The determinant trick without a domain.** -/
theorem isIntegral_of_mul_mem_fg {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] (I : Submodule A L)
    (hI : I.FG) (x : L) (hx : ∀ i ∈ I, x * i ∈ I) {u : L} (hu : u ∈ I) (hunit : IsUnit u) :
    IsIntegral A x := by
  haveI : Module.Finite A I := Module.Finite.iff_fg.2 hI
  let φ : Module.End A I := (LinearMap.mulLeft A x).restrict (fun i hi => hx i hi)
  have hφ : ∀ i : I, ((φ i : I) : L) = x * i := fun i => rfl
  have hpow : ∀ (k : ℕ) (i : I), (((φ ^ k) i : I) : L) = x ^ k * i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih => intro i; rw [pow_succ, Module.End.mul_apply, ih, hφ, pow_succ, mul_assoc]
  have key : ∀ (g : A[X]) (i : I), (((aeval φ g) i : I) : L) = aeval x g * i := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => intro i; simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq, add_mul]
    | monomial k a =>
      intro i
      rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
        Submodule.coe_smul, hpow, Algebra.smul_def, mul_assoc]
  obtain ⟨f, hm, hf⟩ := LinearMap.exists_monic_and_aeval_eq_zero A φ
  have h0 := key f ⟨u, hu⟩
  rw [hf, LinearMap.zero_apply, Submodule.coe_zero] at h0
  have : aeval x f = 0 := by
    have := congrArg (· * hunit.unit⁻¹.1) h0.symm
    simpa [mul_assoc] using this
  exact ⟨f, hm, by rwa [← aeval_def]⟩

/-- **The discriminant under a change of basis (T2).** If the old basis is `P` times the new one (old order
inside the new), `discr old = det P ² · discr new`. -/
theorem discr_old_eq {A B ι : Type*} [DecidableEq ι] [CommRing A] [CommRing B] [Algebra A B] [Fintype ι]
    (bnew : ι → B) (P : Matrix ι ι A) (bold : ι → B) (h : bold = (P.map (algebraMap A B)).mulVec bnew) :
    Algebra.discr A bold = P.det ^ 2 * Algebra.discr A bnew := by
  rw [h, Algebra.discr_of_matrix_mulVec]

/-- **The degree drop (T2).** `a = d²·a'`, `a ≠ 0`, `d` nonconstant ⇒ `deg a' + 2 ≤ deg a`. -/
theorem natDegree_drop {K : Type*} [Field K] {a a' d : K[X]} (h : a = d ^ 2 * a') (ha : a ≠ 0)
    (hd : 1 ≤ d.natDegree) : a'.natDegree + 2 ≤ a.natDegree := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have ha' : a' ≠ 0 := by rintro rfl; simp at h; exact ha h
  rw [h, natDegree_mul (pow_ne_zero 2 hd0) ha', natDegree_pow]
  omega

/-- **Columns of a unimodular matrix are primitive (T2).** If `Vi·V = 1`, no nonunit divides a whole column of
`V`. -/
theorem col_not_dvd {R : Type*} [CommRing R] {n : ℕ} (V Vi : Matrix (Fin n) (Fin n) R) (h : Vi * V = 1)
    (i : Fin n) {g : R} (hg : ∀ r, g ∣ V r i) : IsUnit g := by
  have : (Vi * V) i i = 1 := by rw [h, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at this
  exact isUnit_of_dvd_one (this ▸ Finset.dvd_sum fun r _ => Dvd.dvd.mul_left (hg r) _)

/-- **The kernel from a diagonal form (T1).** If `U·S·V = D` with `D` rectangular-diagonal and `U` has a left
inverse, then `S·(column i of V) = D_ii · (column i of U⁻¹)`; so every divisor of `D_ii` divides every entry of
`S·V_{·i}`. -/
theorem dvd_mulVec_col {R : Type*} [CommRing R] {m n : ℕ} (U Ui : Matrix (Fin m) (Fin m) R)
    (S : Matrix (Fin m) (Fin n) R) (V : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin m) (Fin n) R)
    (hUSV : U * S * V = D) (hUi : Ui * U = 1) (hD : ∀ (r : Fin m) (j : Fin n), r.1 ≠ j.1 → D r j = 0)
    (i : Fin n) (hi : i.1 < m) {g : R} (hg : g ∣ D ⟨i.1, hi⟩ i) (r : Fin m) :
    g ∣ Matrix.mulVec S (fun t => V t i) r := by
  have hSV : S * V = Ui * D := by
    calc S * V = Ui * U * S * V := by rw [hUi, Matrix.one_mul]
      _ = Ui * D := by rw [← hUSV]; simp only [Matrix.mul_assoc]
  have : Matrix.mulVec S (fun t => V t i) r = (S * V) r i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [this, hSV, Matrix.mul_apply]
  refine Finset.dvd_sum fun t _ => ?_
  by_cases ht : t.1 = i.1
  · have : t = ⟨i.1, hi⟩ := Fin.ext ht
    subst this; exact Dvd.dvd.mul_left hg _
  · rw [hD t i ht, mul_zero]; exact dvd_zero g

/-- The multiplier set of a submodule is closed under `+` and `·` and contains `1` (it is a subring). -/
theorem mult_mul {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] (I : Submodule A L) {x y : L}
    (hx : ∀ i ∈ I, x * i ∈ I) (hy : ∀ i ∈ I, y * i ∈ I) : ∀ i ∈ I, (x * y) * i ∈ I :=
  fun i hi => by rw [mul_assoc]; exact hx _ (hy i hi)

theorem mult_add {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] (I : Submodule A L) {x y : L}
    (hx : ∀ i ∈ I, x * i ∈ I) (hy : ∀ i ∈ I, y * i ∈ I) : ∀ i ∈ I, (x + y) * i ∈ I :=
  fun i hi => by rw [add_mul]; exact I.add_mem (hx i hi) (hy i hi)

open Risch.GC.Bridge in
/-- **The trace radical in coordinates (T1).** With `U·T·V = diag d`, `Ui·U = 1`, `Vi·V = 1`, `p = gᵢhᵢ`,
`gᵢ ∣ dᵢ` and the Bézout pairs: `p ∣ T·c` iff `c = V·(h ⊙ c')` for some `c'`. So `G_j = V_{·j}·h_j` is a
basis of the trace radical (the `→` half is `Bridge.smith_traceRad`). -/
theorem traceRad_coords_iff {A : Type*} [CommRing A] [IsDomain A] {n : ℕ} {p : A} (hp : p ≠ 0)
    (T U Ui V Vi : Matrix (Fin n) (Fin n) A) (d g h al be : Fin n → A)
    (hUT : U * T * V = Matrix.diagonal d) (hUi : Ui * U = 1) (hV : Vi * V = 1)
    (hph : ∀ i, p = g i * h i) (hb : ∀ i, al i * p + be i * d i = g i) (hgd : ∀ i, g i ∣ d i)
    (c : Fin n → A) :
    InP p (Matrix.mulVec T c) ↔ ∃ c' : Fin n → A, c = Matrix.mulVec V (fun i => h i * c' i) := by
  constructor
  · exact smith_traceRad hp T U V Vi d g h al be hUT hV hph hb c
  · rintro ⟨c', rfl⟩
    have hTV : T * V = Ui * Matrix.diagonal d := by
      calc T * V = Ui * U * T * V := by rw [hUi, Matrix.one_mul]
        _ = Ui * Matrix.diagonal d := by rw [← hUT]; simp only [Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, hTV, ← Matrix.mulVec_mulVec]
    refine inP_mulVec Ui fun i => ?_
    rw [Matrix.mulVec_diagonal]
    obtain ⟨q, hq⟩ := hgd i
    exact ⟨q * c' i, by rw [hq, hph i]; ring⟩

/-- **The cofactor divides (T1, the kernel's arithmetic).** `p` squarefree, `p = g·h`, `g` a greatest common
divisor of `D` and `p`: `p ∣ D·y ⇒ h ∣ y`. -/
theorem cofactor_dvd {K : Type*} [Field K] {p D y g h : K[X]} (hp : Squarefree p) (hpgh : p = g * h)
    (hgD : g ∣ D) (hgreat : ∀ z, z ∣ D → z ∣ p → z ∣ g) (hdiv : p ∣ D * y) : h ∣ y := by
  have hp0 : p ≠ 0 := by rintro rfl; exact not_squarefree_zero hp
  have hh0 : h ≠ 0 := by rintro rfl; exact hp0 (by rw [hpgh, mul_zero])
  have hcop : IsCoprime h D := by
    refine isCoprime_of_dvd h D (fun h0 => hh0 h0.1) fun z hz hz0 hzh hzD => ?_
    have hzp : z ∣ p := hpgh ▸ Dvd.dvd.mul_left hzh g
    have hzg := hgreat z hzD hzp
    exact hz (hp z (hpgh ▸ mul_dvd_mul hzg hzh))
  exact hcop.dvd_of_dvd_mul_left (dvd_trans (hpgh ▸ Dvd.intro_left g rfl) hdiv)

open Risch.GC.Bridge in
/-- **The kernel from the stacked diagonal form (T1).** `U·S·V = D` rectangular-diagonal, `Vi·V = 1`: if `p`
divides every entry of `S·x`, then `p ∣ D_ii · (Vi·x)_i` for every `i`. -/
theorem kernel_coords {R : Type*} [CommRing R] {m n : ℕ} {p : R} (U : Matrix (Fin m) (Fin m) R)
    (S : Matrix (Fin m) (Fin n) R) (V Vi : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin m) (Fin n) R)
    (hUSV : U * S * V = D) (hV : Vi * V = 1) (hD : ∀ (r : Fin m) (j : Fin n), r.1 ≠ j.1 → D r j = 0)
    (x : Fin n → R) (hx : InP p (Matrix.mulVec S x)) (i : Fin n) (hi : i.1 < m) :
    p ∣ D ⟨i.1, hi⟩ i * Matrix.mulVec Vi x i := by
  have hV' : V * Vi = 1 := mul_eq_one_comm.1 hV
  have hDy : Matrix.mulVec D (Matrix.mulVec Vi x) = Matrix.mulVec U (Matrix.mulVec S x) := by
    rw [← hUSV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1; rw [Matrix.mul_assoc (U * S), hV', Matrix.mul_one]
  have h1 := inP_mulVec U hx ⟨i.1, hi⟩
  rw [← hDy] at h1
  have : Matrix.mulVec D (Matrix.mulVec Vi x) ⟨i.1, hi⟩ = D ⟨i.1, hi⟩ i * Matrix.mulVec Vi x i := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · intro j _ hj; rw [hD _ j (fun h => hj (Fin.ext h.symm)), zero_mul]
    · simp
  rwa [this] at h1

/-- **The enlarged basis spans the generators (T1).** For an `n × 2n` generator matrix `M` with
`U·M·V = D` rectangular-diagonal, `Ui·U = 1`, `Vi·V = 1`: the last `n` columns of `M·V` are zero, so every
`M·y` is a combination of the first `n` columns of `M·V` (the `.enlarge` branch's new basis). -/
theorem colspan_first {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin (n + n)) R)
    (U Ui : Matrix (Fin n) (Fin n) R) (V Vi : Matrix (Fin (n + n)) (Fin (n + n)) R)
    (D : Matrix (Fin n) (Fin (n + n)) R) (hUMV : U * M * V = D) (hUi : Ui * U = 1) (hV : Vi * V = 1)
    (hD : ∀ (r : Fin n) (j : Fin (n + n)), r.1 ≠ j.1 → D r j = 0) (y : Fin (n + n) → R) :
    ∃ z : Fin n → R, Matrix.mulVec M y = fun r => ∑ j : Fin n, (M * V) r (Fin.castAdd n j) * z j := by
  have hV' : V * Vi = 1 := mul_eq_one_comm.1 hV
  have hMV : M * V = Ui * D := by
    calc M * V = Ui * U * M * V := by rw [hUi, Matrix.one_mul]
      _ = Ui * D := by rw [← hUMV]; simp only [Matrix.mul_assoc]
  have hzero : ∀ (r : Fin n) (j : Fin n), (M * V) r (Fin.natAdd n j) = 0 := by
    intro r j
    rw [hMV, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hD t _ (by simp [Fin.natAdd]; omega), mul_zero]
  refine ⟨fun j => Matrix.mulVec Vi y (Fin.castAdd n j), ?_⟩
  funext r
  have : Matrix.mulVec M y = Matrix.mulVec (M * V) (Matrix.mulVec Vi y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hV', Matrix.mul_one]
  rw [this, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero]

section Cw

variable {K : Type} [Field K] [DecidableEq K]

/-- **`Cw`'s coordinates are exact (T1, (c5)).** If `v = V·(h ⊙ c')` (the product `b_mm·G_j` in the span of the
`G`), then `round`'s `Cw` entry `(Vi·v)_l / h_l` is `c'_l`. -/
theorem cw_coords (V Vi : Mat K) (n : ℕ) (h c' v : List (Poly K))
    (hVi : ofL Vi n n * ofL V n n = 1) (hh : ∀ l < n, lget h l ≠ 0)
    (hv : ∀ r < n, lget v r = ∑ t ∈ Finset.range n, mget V r t * (lget h t * lget c' t)) :
    ∀ l < n, lget (mvec Vi n n v) l / lget h l = lget c' l := by
  intro l hl
  apply div_eq_of_mul (hh l hl)
  rw [mvec_get _ _ _ _ hl]
  have hδ : ∀ t < n, ∑ r ∈ Finset.range n, mget Vi l r * mget V r t = if l = t then 1 else 0 := by
    intro t ht
    have := congrFun (congrFun hVi ⟨l, hl⟩) ⟨t, ht⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [ofL, Matrix.of_apply] at this
    rw [← Fin.sum_univ_eq_sum_range (fun r => mget Vi l r * mget V r t), this]
    simp [Fin.ext_iff]
  calc ∑ r ∈ Finset.range n, mget Vi l r * lget v r
      = ∑ r ∈ Finset.range n, ∑ t ∈ Finset.range n, mget Vi l r * mget V r t * (lget h t * lget c' t) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hv r (Finset.mem_range.1 hr), Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t ∈ Finset.range n, (∑ r ∈ Finset.range n, mget Vi l r * mget V r t) * (lget h t * lget c' t) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
    _ = lget h l * lget c' l := by
        rw [Finset.sum_congr rfl fun t ht => by rw [hδ t (Finset.mem_range.1 ht)]]
        simp [Finset.mem_range.2 hl]

end Cw

end Risch.GC.R2

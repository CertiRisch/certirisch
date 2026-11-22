import Risch.AlgC.M1.ResPolyDef

/-!
# ADR 0054 stage P5 (M1⁰): computing `R(Z)` (M1-D14)

`rPoly n T D c` computes `R(Z) = res_x(D, res_y(yⁿ − T, Z·D′ − G))` without bivariate arithmetic:
at `Z = j` (`j ≤ deg D · n`) and `x = a` (`a ≤ B`) the inner resultant is a resultant over `ℚ`
(`resultantMN`); interpolation in `x` gives `res_y` at `Z = j`, a resultant over `ℚ` gives
`R(j)`, and interpolation in `Z` gives `R` (`toPoly_rPoly`), as `rtResultant` does for one level.
-/

namespace Risch.AlgC.M1

open CompPoly CPolynomial Risch.GC

/-- `yⁿ − t`. -/
def fYv (n : ℕ) (t : ℚ) : PQ := X ^ n - C t

/-- `z·D′(a) − Σ_{k<n} cₖ(a)·yᵏ`. -/
def gYv (n : ℕ) (zd : ℚ) (cv : ℕ → ℚ) : PQ := C zd - ∑ k ∈ Finset.range n, C (cv k) * X ^ k

/-- The `x`-degree bound. -/
def degBQ (n : ℕ) (T D : PQ) (c : List PQ) : ℕ :=
  n * ((Finset.range n).sup (fun k => (lget c k).natDegree) ⊔ D.natDegree) + (n - 1) * T.natDegree

/-- `res_y(yⁿ − T(a), j·D′(a) − G(a, y))`. -/
def hAt (n : ℕ) (T D : PQ) (c : List PQ) (j a : ℕ) : ℚ :=
  Risch.Poly.resultantMN (fYv n (T.eval (a : ℚ)))
    (gYv n ((j : ℚ) * (derivative D).eval (a : ℚ)) fun k => (lget c k).eval (a : ℚ)) n (n - 1)

/-- `res_y(yⁿ − T, j·D′ − G) ∈ ℚ[x]`, by interpolation in `x`. -/
def hPoly (n : ℕ) (T D : PQ) (c : List PQ) (j : ℕ) : PQ :=
  CLagrange.interpolate (Finset.range (degBQ n T D c + 1)) (fun a : ℕ => (a : ℚ)) (hAt n T D c j)

/-- **M1-D14's `R(Z)`, computed** (interpolation in `Z` through `j = 0, …, deg D · n`). -/
def rPoly (n : ℕ) (T D : PQ) (c : List PQ) : PQ :=
  CLagrange.interpolate (Finset.range (D.natDegree * n + 1)) (fun j : ℕ => (j : ℚ)) fun j =>
    Risch.Poly.resultantMN D (hPoly n T D c j) D.natDegree (degBQ n T D c)

section Spec

local notation "tp" => CPolynomial.toPoly

open Polynomial in
lemma degBQ_eq (n : ℕ) (T D : PQ) (c : List PQ) :
    degBQ n T D c = degB n (tp T) (tp D) (fun k => tp (lget c k)) := by
  simp only [degBQ, degB, CPolynomial.natDegree_toPoly]

lemma toPoly_fYv (n : ℕ) (t : ℚ) : tp (fYv n t) = Polynomial.X ^ n - Polynomial.C t := by
  simp [fYv, CPolynomial.toPoly_sub, CPolynomial.toPoly_pow, CPolynomial.X_toPoly, CPolynomial.C_toPoly]

lemma toPoly_gYv (n : ℕ) (zd : ℚ) (cv : ℕ → ℚ) :
    tp (gYv n zd cv) = Polynomial.C zd - ∑ k ∈ Finset.range n, Polynomial.C (cv k) * Polynomial.X ^ k := by
  simp [gYv, CPolynomial.toPoly_sub, CPolynomial.C_toPoly, CPolynomial.toPoly_sum,
    CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]

open Polynomial in
lemma toPoly_hPoly (n : ℕ) (T D : PQ) (c : List PQ) (j : ℕ) :
    tp (hPoly n T D c j) = (hMath n (tp T) (tp D) (fun k => tp (lget c k))).map (evalRingHom (j : ℚ)) := by
  set H := (hMath n (tp T) (tp D) (fun k => tp (lget c k))).map (evalRingHom (j : ℚ))
  have hval : ∀ a : ℕ, hAt n T D c j a = H.eval (a : ℚ) := by
    intro a
    set Θ : ℚ[X][X] →+* ℚ := (evalRingHom (a : ℚ)).comp (mapRingHom (evalRingHom (j : ℚ)))
    have hΘ : ∀ p : ℚ[X], Θ (p.map Polynomial.C) = p.eval (a : ℚ) := fun p => by
      simp only [Θ, RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom, Polynomial.map_map]
      rw [show (evalRingHom (j : ℚ)).comp Polynomial.C = RingHom.id ℚ from by ext; simp, Polynomial.map_id]
    have hΘX : Θ (Polynomial.C X) = (j : ℚ) := by simp [Θ]
    rw [show H.eval (a : ℚ) = Θ (hMath n (tp T) (tp D) (fun k => tp (lget c k))) from rfl, hMath,
      ← resultant_map_map, hAt]
    rw [Risch.Poly.toPoly_resultantMN _ _ (by rw [CPolynomial.natDegree_toPoly, toPoly_fYv]; exact Polynomial.natDegree_X_pow_sub_C.le)
      (by
        rw [CPolynomial.natDegree_toPoly, toPoly_gYv]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _) ?_)
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]; have := Finset.mem_range.1 hk; omega), toPoly_fYv, toPoly_gYv]
    have hf : (fY n (tp T)).map Θ = Polynomial.X ^ n - Polynomial.C (T.eval (a : ℚ)) := by
      rw [fY, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hΘ, CPolynomial.eval_toPoly]
    have hg : (gY n (tp D) (fun k => tp (lget c k))).map Θ = Polynomial.C ((j : ℚ) * (derivative D).eval (a : ℚ)) -
        ∑ k ∈ Finset.range n, Polynomial.C ((lget c k).eval (a : ℚ)) * Polynomial.X ^ k := by
      rw [gY, Polynomial.map_sub, map_C, map_mul, hΘX, hΘ, Polynomial.map_sum, CPolynomial.eval_toPoly,
        CPolynomial.derivative_toPoly]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.map_mul, map_C, hΘ, Polynomial.map_pow, map_X, CPolynomial.eval_toPoly]
    rw [hf, hg]
  rw [hPoly, CLagrange.cinterpolate_eq_interpolate]
  symm
  have hinj : Set.InjOn (fun a : ℕ => (a : ℚ)) ↑(Finset.range (degBQ n T D c + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ fun a _ => (hval a).symm
  rw [Finset.card_range]
  refine (degree_le_natDegree).trans_lt ?_
  have h1 : H.natDegree ≤ degBQ n T D c := by
    rw [degBQ_eq]; exact natDegree_map_le.trans (natDegree_hMath_le _ _ _ _)
  exact_mod_cast Nat.lt_succ_of_le h1

open Polynomial in
lemma natDegree_rMath_le (n : ℕ) (hn : 0 < n) (T D : ℚ[X]) (c : ℕ → ℚ[X]) :
    (rMath n T D c).natDegree ≤ D.natDegree * n := by
  set φ := algebraMap ℚ (AlgebraicClosure ℚ)
  rw [← Polynomial.natDegree_map_eq_of_injective φ.injective, rMath_map φ n hn T D c]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_multiset_prod_le _).trans ?_)
  rw [Multiset.map_map]
  have h1 : ∀ ab : AlgebraicClosure ℚ × AlgebraicClosure ℚ,
      (Polynomial.C ab.1 - Polynomial.X * Polynomial.C ab.2).natDegree ≤ 1 := fun ab => by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  refine (Multiset.sum_map_le_sum_map _ (fun _ => 1) fun ab _ => h1 ab).trans ?_
  rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, ptsPairs, Multiset.card_bind]
  refine (Multiset.sum_map_le_sum_map _ (fun _ => n) fun α _ => ?_).trans ?_
  · simp only [Function.comp, Multiset.card_map]
    exact (Polynomial.card_roots' _).trans (by rw [Polynomial.natDegree_X_pow_sub_C])
  · rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Polynomial.card_roots' _).trans (by rw [Polynomial.natDegree_map]))

/-- **`rPoly` computes `R(Z)`.** -/
theorem toPoly_rPoly (n : ℕ) (hn : 0 < n) (T D : PQ) (c : List PQ) :
    tp (rPoly n T D c) = rMath n (tp T) (tp D) (fun k => tp (lget c k)) := by
  have hd : D.natDegree = (tp D).natDegree := CPolynomial.natDegree_toPoly D
  have hval : ∀ j : ℕ, Risch.Poly.resultantMN D (hPoly n T D c j) D.natDegree (degBQ n T D c) =
      (rMath n (tp T) (tp D) (fun k => tp (lget c k))).eval (j : ℚ) := by
    intro j
    have hH : (hPoly n T D c j).natDegree ≤ degBQ n T D c := by
      rw [CPolynomial.natDegree_toPoly, toPoly_hPoly, degBQ_eq]
      exact Polynomial.natDegree_map_le.trans (natDegree_hMath_le _ _ _ _)
    rw [Risch.Poly.toPoly_resultantMN _ _ le_rfl hH, toPoly_hPoly, rMath, ← Polynomial.coe_evalRingHom,
      ← Polynomial.resultant_map_map, Polynomial.map_map, degBQ_eq, hd]
    congr 1
    rw [show (Polynomial.evalRingHom (j : ℚ)).comp Polynomial.C = RingHom.id ℚ from by ext; simp,
      Polynomial.map_id]
  rw [rPoly, CLagrange.cinterpolate_eq_interpolate]
  symm
  have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) ↑(Finset.range (D.natDegree * n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ fun j _ => (hval j).symm
  rw [Finset.card_range]
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  have h1 := natDegree_rMath_le n hn (tp T) (tp D) (fun k => tp (lget c k))
  rw [← hd] at h1
  exact_mod_cast Nat.lt_succ_of_le h1

end Spec

end Risch.AlgC.M1

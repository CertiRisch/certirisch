import Risch.GC.R2Prod

/-!
# C1, P2: the Round-2 producer's solver is correct (ADR 0065 §11.4)

`Solver.solve` (`Risch/GC/R2Prod.lean`) solves `N·(x ⊘ scale) = v / dv` through D1's diagonalization
`U·N·V = diag d` (`diag_spec`, `diag_U_inv`): `x = V·diag(D/d)·U·v` with `D = ∏ d`, then
`xₖ ↦ scaleₖ·xₖ / (D·dv)` by exact division. `solve_spec`: whenever the true solution `c` is polynomial, `solve`
returns it. The linear algebra is done in `RatFunc K` through `κ`, then pulled back by injectivity.
-/

namespace Risch.GC.R2

open CompPoly Risch.Diag
open scoped Matrix

variable {K : Type} [Field K] [DecidableEq K]

/-- `Poly K → RatFunc K`. -/
noncomputable def κ : Poly K →+* RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K)).comp (CPolynomial.ringEquiv (R := K)).toRingHom

lemma κ_apply (a : Poly K) : κ a = algebraMap (Polynomial K) (RatFunc K) a.toPoly := rfl

lemma κ_injective : Function.Injective (κ : Poly K → RatFunc K) := fun a b h =>
  CPolynomial.toPoly_injective (IsFractionRing.injective (Polynomial K) (RatFunc K) h)

lemma lsum_eq (l : List (Poly K)) : lsum l = l.sum := by
  have : ∀ (a : Poly K) (l : List (Poly K)), l.foldl (· + ·) a = a + l.sum := by
    intro a l
    induction l generalizing a with
    | nil => simp
    | cons b l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]
  rw [lsum, this, zero_add]

lemma lsum_map_range (f : ℕ → Poly K) (m : ℕ) :
    lsum ((List.range m).map f) = ∑ i ∈ Finset.range m, f i := by
  rw [lsum_eq]
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma lget_map_range (f : ℕ → Poly K) {m k : ℕ} (hk : k < m) : lget ((List.range m).map f) k = f k := by
  simp [lget, hk]

lemma mvec_get (M : Mat K) (r c : ℕ) (v : List (Poly K)) {i : ℕ} (hi : i < r) :
    lget (mvec M r c v) i = ∑ j ∈ Finset.range c, mget M i j * lget v j := by
  rw [mvec, lget_map_range _ hi, lsum_map_range]

lemma div_poly_eq (a b : Poly K) : (a / b).toPoly = a.toPoly / b.toPoly := CPolynomial.div_toPoly_eq_div a b

/-- Exact division: `b ≠ 0`, `a = b·q` ⇒ `a / b = q`. -/
lemma div_eq_of_mul {a b q : Poly K} (hb : b ≠ 0) (h : a = b * q) : a / b = q := by
  apply CPolynomial.toPoly_injective
  have hb' : b.toPoly ≠ 0 := fun h0 => hb (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  rw [div_poly_eq, h, CPolynomial.toPoly_mul, mul_comm, EuclideanDomain.mul_div_assoc _ (dvd_refl _),
    EuclideanDomain.div_self hb', mul_one]

lemma mul_div_of_dvd {a b : Poly K} (hb : b ≠ 0) (h : b.toPoly ∣ a.toPoly) : b * (a / b) = a := by
  apply CPolynomial.toPoly_injective
  have hb' : b.toPoly ≠ 0 := fun h0 => hb (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  rw [CPolynomial.toPoly_mul, div_poly_eq, EuclideanDomain.mul_div_cancel' hb' h]

/-- `solve` has length `n`. -/
lemma solve_length (S : Solver K) (scale v : List (Poly K)) (dv : Poly K) : (S.solve scale v dv).length = S.n := by
  simp [Solver.solve]

/-- **P2.** If the true solution `c` of `N·(c ⊘ scale) = v / dv` is polynomial, `solve` returns it. -/
theorem solve_spec (N : Mat K) (n : ℕ) (scale v c : List (Poly K)) (dv : Poly K)
    (hdet : (ofL N n n).det ≠ 0) (hdv : dv ≠ 0) (hsc : ∀ k < n, lget scale k ≠ 0)
    (hc : ∀ r < n, ∑ k ∈ Finset.range n, κ (mget N r k) * (κ (lget c k) / κ (lget scale k)) =
      κ (lget v r) / κ dv) :
    ∀ k < n, lget ((mkSolver N n).solve scale v dv) k = lget c k := by
  classical
  set A0 := ofL N n n with hA0
  set s := diag eucPoly A0 with hs
  obtain ⟨h1, h2, h3⟩ := diag_spec eucPoly A0
  obtain ⟨Ui, hUi⟩ := diag_U_inv eucPoly A0
  rw [← hs] at h1 h2 h3 hUi
  set d : Fin n → Poly K := fun i => s.A i i with hd
  set D : Poly K := (List.ofFn d).foldl (· * ·) 1 with hD
  have hDprod : D = ∏ i, d i := by rw [hD, ← List.prod_eq_foldl, List.prod_ofFn]
  -- `s.A` is diagonal
  have hAdiag : s.A = Matrix.diagonal d := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp [hd]
    · rw [Matrix.diagonal_apply_ne _ hij]; exact h3 i j (fun h => hij (Fin.ext h))
  -- `D ≠ 0`
  have hD0 : D ≠ 0 := by
    rw [hDprod, ← Matrix.det_diagonal, ← hAdiag, ← h1, Matrix.det_mul, Matrix.det_mul]
    have hU : s.U.det ≠ 0 := fun h0 => by
      have := congrArg Matrix.det hUi
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
    have hV : s.V.det ≠ 0 := fun h0 => by
      have := congrArg Matrix.det h2
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
    intro h0
    -- in RatFunc K (a field) the product of three nonzero determinants is nonzero
    have := congrArg κ h0
    rw [map_zero, map_mul, map_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hU (κ_injective (by rw [h, map_zero]))
      · exact hdet (κ_injective (by rw [h, map_zero]))
    · exact hV (κ_injective (by rw [h, map_zero]))
  have hd0 : ∀ i, d i ≠ 0 := fun i h0 => hD0 (by rw [hDprod]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hdD : ∀ i, d i * (D / d i) = D := fun i =>
    mul_div_of_dvd (hd0 i) (by
      obtain ⟨q, hq⟩ : d i ∣ D := by rw [hDprod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact ⟨q.toPoly, by rw [hq, CPolynomial.toPoly_mul]⟩)
  -- the true solution in RatFunc K
  set y : Fin n → RatFunc K := fun k => κ (lget c k) / κ (lget scale k) with hy
  set vv : Fin n → Poly K := fun j => lget v j with hvv
  have hNy : (A0.map κ) *ᵥ y = fun r => κ (vv r) / κ dv := by
    funext r
    rw [Matrix.mulVec, dotProduct]
    have := hc r r.2
    rw [← Fin.sum_univ_eq_sum_range (fun k => κ (mget N r k) * (κ (lget c k) / κ (lget scale k))) n] at this
    simpa [hA0, ofL, hy, hvv] using this
  have hVVi : s.V * s.Vi = 1 := mul_eq_one_comm.1 h2
  have hκdv : κ dv ≠ 0 := fun h0 => hdv (κ_injective (by rw [h0, map_zero]))
  have hVViκ : s.V.map κ * s.Vi.map κ = 1 := by
    rw [← Matrix.map_mul, hVVi, Matrix.map_one _ (map_zero κ) (map_one κ)]
  -- U v = dv · diag(d) · (Vi y)
  have hUv : ∀ l : Fin n, κ ((s.U *ᵥ vv) l) = κ dv * κ (d l) * ((s.Vi.map κ) *ᵥ y) l := by
    intro l
    have e1 : (κ ∘ vv) = κ dv • ((A0.map κ) *ᵥ y) := by
      funext r; rw [hNy]; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]; field_simp
    rw [RingHom.map_mulVec, e1, Matrix.mulVec_smul]
    have e2 : (s.U.map κ) *ᵥ ((A0.map κ) *ᵥ y) = (s.A.map κ) *ᵥ ((s.Vi.map κ) *ᵥ y) := by
      rw [← h1]; simp only [Matrix.map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hVViκ, Matrix.mul_one]
    rw [e2, hAdiag, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply, apply_ite κ, map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  -- x = D·dv·y
  set w : Fin n → Poly K := fun l => (s.U *ᵥ vv) l * (D / d l) with hw
  have hw' : ∀ l, κ (w l) = κ dv * κ D * ((s.Vi.map κ) *ᵥ y) l := by
    intro l
    have e := congrArg κ (hdD l); rw [map_mul] at e
    rw [hw, map_mul, hUv, ← e]; ring
  have hx : ∀ k : Fin n, κ ((s.V *ᵥ w) k) = κ dv * κ D * y k := by
    intro k
    rw [RingHom.map_mulVec]
    have : (κ ∘ w) = (κ dv * κ D) • ((s.Vi.map κ) *ᵥ y) := by funext l; simp [hw']
    rw [this, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, hVVi,
      Matrix.map_one _ (map_zero κ) (map_one κ), Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  -- the list computation is these functions
  have hUvL : ∀ j : Fin n, lget (mvec (toL s.U) n n v) j = (s.U *ᵥ vv) j := by
    intro j
    rw [mvec_get _ _ _ _ j.2, Finset.sum_range]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ => by rw [mget_toL _ _ _ j.2 t.2]
  have hdL : ∀ j : Fin n, lget (List.ofFn d) j = d j := by intro j; simp [lget]
  intro k hk
  simp only [mkSolver, Solver.solve, ← hA0, ← hs]
  rw [lget_map_range _ hk]
  have hxL : lget (mvec (toL s.V) n n ((List.range n).map fun l =>
      lget (mvec (toL s.U) n n v) l * ((List.ofFn d).foldl (· * ·) 1 / lget (List.ofFn d) l))) k =
      (s.V *ᵥ w) ⟨k, hk⟩ := by
    rw [mvec_get _ _ _ _ hk, Finset.sum_range]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mget_toL _ _ _ hk t.2, lget_map_range _ t.2, hUvL t, hdL t]
  rw [show (List.ofFn fun i : Fin n => s.A i i) = List.ofFn d from rfl, hxL]
  have hDdv : D * dv ≠ 0 := fun h0 => by
    have := congrArg κ h0; rw [map_mul, map_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hD0 (κ_injective (by rw [h, map_zero]))
    · exact hκdv h
  apply div_eq_of_mul hDdv
  apply κ_injective
  have hsk : κ (lget scale k) ≠ 0 := fun h0 => hsc k hk (κ_injective (by rw [h0, map_zero]))
  rw [map_mul, hx, map_mul, map_mul]
  simp only [hy]
  field_simp

/-- The coordinates of `1` returned by `tables` are the true ones, whenever those are polynomial. -/
theorem tables_one_spec (C : Curve K) (B : OrderBasis K) (c : List (Poly K))
    (hdet : (ofL (numMat B C.n) C.n C.n).det ≠ 0) (hden : ∀ k < C.n, lget B.den k ≠ 0)
    (hc : ∀ r < C.n, ∑ k ∈ Finset.range C.n, κ (mget (numMat B C.n) r k) * (κ (lget c k) / κ (lget B.den k)) =
      κ (lget [1] r) / κ 1) :
    ∀ k < C.n, lget (tables C B).1 k = lget c k :=
  solve_spec _ _ _ _ _ _ hdet one_ne_zero hden hc

/-- The structure constants returned by `tables` are the true ones, whenever those are polynomial. -/
theorem tables_m_spec (C : Curve K) (B : OrderBasis K) (i j : ℕ) (hi : i < C.n) (hj : j < C.n)
    (c : List (Poly K))
    (hdet : (ofL (numMat B C.n) C.n C.n).det ≠ 0) (hden : ∀ k < C.n, lget B.den k ≠ 0)
    (hc : ∀ r < C.n, ∑ k ∈ Finset.range C.n, κ (mget (numMat B C.n) r k) * (κ (lget c k) / κ (lget B.den k)) =
      κ (lget (yreduce C.n C.low (lmul (B.num.getD i []) (B.num.getD j []))) r) /
        κ (lget B.den i * lget B.den j)) :
    ∀ k < C.n, lget (((tables C B).2.getD i []).getD j []) k = lget c k := by
  have hdd : lget B.den i * lget B.den j ≠ 0 := fun h0 => by
    have := congrArg κ h0; rw [map_mul, map_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hden i hi (κ_injective (by rw [h, map_zero]))
    · exact hden j hj (κ_injective (by rw [h, map_zero]))
  intro k hk
  simp only [tables, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact solve_spec _ _ _ _ _ _ hdet hdd hden hc k hk

end Risch.GC.R2

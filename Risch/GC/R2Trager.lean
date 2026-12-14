import Risch.GC.R2AcceptStep
import Risch.GC.R2InfRel
import Risch.GC.R2Complete
import Risch.GC.R2Solve
import Mathlib.RingTheory.LaurentSeries

/-!
# C1 T8: Trager's normalization terminates (ADR 0065 §11.4)

Semantics of the producer's elements in `RatFunc K` (`ratOf`), of `eltNorm` and `eltComb`, of the coordinates at
infinity (`toInf`, `locCoords`), and the loop's termination within `tragerFuel`.
-/

namespace Risch.GC.R2

open CompPoly Polynomial Risch.GC.K Risch.Diag
open scoped Matrix

variable {K : Type} [Field K] [DecidableEq K]

local notation "tp" => CPolynomial.toPoly

/-! ## Elements as rational functions -/

/-- The `r`-th coordinate (in `yʳ`) of the element `(num, den)` over `K(x)`. -/
noncomputable def ratOf (e : Elt K) (r : ℕ) : RatFunc K := κ (lget e.1 r) / κ e.2

lemma κ_ne_zero {a : Poly K} (ha : a ≠ 0) : κ a ≠ 0 := fun h => ha (κ_injective (by rw [h, map_zero]))

lemma poly_mul_ne_zero {a b : Poly K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h =>
  mul_ne_zero (κ_ne_zero ha) (κ_ne_zero hb) (by rw [← map_mul, h, map_zero])

lemma tp_ne_zero {a : Poly K} (ha : a ≠ 0) : tp a ≠ 0 := fun h => ha (CPolynomial.toPoly_injective
  (by rw [h, CPolynomial.toPoly_zero]))

/-- `κ (a / g) = κ a / κ g` when `g ∣ a`. -/
lemma κ_div_of_dvd {a g : Poly K} (hg : g ≠ 0) (h : tp g ∣ tp a) : κ (a / g) = κ a / κ g := by
  rw [eq_div_iff (κ_ne_zero hg), ← map_mul]
  congr 1
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_mul]; exact tp_div_mul_cancel (tp_ne_zero hg) h

/-- The normalizing divisor of `eltNorm`, made nonzero. -/
lemma eltNorm_g (u : List (Poly K)) (d0 : Poly K) :
    let g0 := u.foldl (fun acc x => (gcdB acc x).1) d0
    let g := if g0 = 0 then 1 else g0
    g ≠ 0 ∧ tp g ∣ tp d0 ∧ ∀ r, tp g ∣ tp (lget u r) := by
  intro g0 g
  obtain ⟨hgd, hgu⟩ := foldl_gcd_dvd u d0
  refine ⟨?_, ?_, fun r => ?_⟩
  · show (if g0 = 0 then 1 else g0) ≠ 0
    split_ifs with h0
    · exact one_ne_zero
    · exact h0
  · show tp (if g0 = 0 then 1 else g0) ∣ tp d0
    split_ifs with h0
    · rw [CPolynomial.toPoly_one]; exact one_dvd _
    · exact hgd
  · show tp (if g0 = 0 then 1 else g0) ∣ tp (lget u r)
    split_ifs with h0
    · rw [CPolynomial.toPoly_one]; exact one_dvd _
    · by_cases hrl : r < u.length
      · have : lget u r = u[r] := by simp [lget, List.getD_eq_getElem?_getD, hrl]
        rw [this]; exact hgu _ (List.getElem_mem hrl)
      · have : lget u r = 0 := by
          simp only [lget, List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_none_iff.2 (by omega)]; rfl
        rw [this, CPolynomial.toPoly_zero]; exact dvd_zero _

/-- **`eltNorm` keeps the element** (and a nonzero denominator). -/
theorem eltNorm_spec (e : Elt K) (hd : e.2 ≠ 0) :
    (eltNorm e).2 ≠ 0 ∧ ∀ r, ratOf (eltNorm e) r = ratOf e r := by
  obtain ⟨u, d0⟩ := e
  obtain ⟨hg0, hgd, hgu⟩ := eltNorm_g u d0
  set g0 := u.foldl (fun acc x => (gcdB acc x).1) d0 with hg0d
  set g := if g0 = 0 then 1 else g0 with hgdef
  have hdg : d0 / g ≠ 0 := by
    intro h0
    have := tp_div_mul_cancel (tp_ne_zero hg0) hgd
    rw [h0, CPolynomial.toPoly_zero, zero_mul] at this
    exact hd (CPolynomial.toPoly_injective (by rw [← this, CPolynomial.toPoly_zero]))
  set c := CPolynomial.C (d0 / g).leadingCoeff⁻¹ with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; intro h0
    have := congrArg (fun q : Poly K => q.coeff 0) h0
    simp only [CPolynomial.coeff_C, if_pos, CPolynomial.coeff_zero] at this
    exact inv_ne_zero (CPolynomial.leadingCoeff_ne_zero hdg) (by simpa using this)
  have hnorm1 : ∀ r, lget (eltNorm (u, d0)).1 r = lget u r / g * c := by
    intro r
    show lget ((u.map (· / g)).map (· * c)) r = _
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hx : u[r]? with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      apply CPolynomial.toPoly_injective
      rw [CPolynomial.toPoly_zero, CPolynomial.toPoly_mul, show (0 : Poly K) / g = (0 : Poly K).div g from rfl,
        CPolynomial.div_toPoly_eq_div, CPolynomial.toPoly_zero, EuclideanDomain.zero_div, zero_mul]
    | some x => rfl
  have hnorm2 : (eltNorm (u, d0)).2 = d0 / g * c := rfl
  refine ⟨by rw [hnorm2]; exact poly_mul_ne_zero hdg hc0, fun r => ?_⟩
  simp only [ratOf, hnorm1, hnorm2, map_mul, κ_div_of_dvd hg0 hgd, κ_div_of_dvd hg0 (hgu r)]
  have h1 := κ_ne_zero hg0
  have h2 := κ_ne_zero hc0
  have h3 := κ_ne_zero hd
  field_simp

/-! ## `eltComb` -/

lemma lget_foldl_comb (a : ℕ → Poly K) (L : ℕ → List (Poly K)) (init : List (Poly K)) (r : ℕ) :
    ∀ m, lget ((List.range m).foldl (fun acc i => ladd acc (lscale (a i) (L i))) init) r =
      lget init r + ∑ i ∈ Finset.range m, a i * lget (L i) r := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lget_ladd, lget_lscale, ih,
      Finset.sum_range_succ, add_assoc]

lemma lget_zeros (n r : ℕ) : lget ((List.range n).map fun _ => (0 : Poly K)) r = 0 := by
  simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range n)[r]? <;> rfl

lemma foldl_den_prod (es : List (Elt K)) (a : Poly K) :
    (es.foldl (fun acc e => acc * e.2) a) = a * (es.map (·.2)).prod := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

lemma prod_ne_zero_poly (l : List (Poly K)) (h : ∀ x ∈ l, x ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons x l ih =>
    rw [List.prod_cons]
    exact poly_mul_ne_zero (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma dvd_prod_poly (l : List (Poly K)) {x : Poly K} (hx : x ∈ l) : tp x ∣ tp l.prod := by
  have : tp l.prod = (l.map tp).prod := map_list_prod (CPolynomial.ringEquiv (R := K)).toRingHom l
  rw [this]; exact List.dvd_prod (List.mem_map_of_mem hx)

/-- **`eltComb` is the linear combination** (for nonzero denominators). -/
theorem eltComb_spec (es : List (Elt K)) (coefs : List (Poly K)) (n : ℕ) (hd : ∀ e ∈ es, e.2 ≠ 0) :
    (eltComb es coefs n).2 ≠ 0 ∧ ∀ r, ratOf (eltComb es coefs n) r =
      ∑ i ∈ Finset.range es.length, κ (lget coefs i) * ratOf (es.getD i ([], 1)) r := by
  set D := es.foldl (fun acc e => acc * e.2) 1 with hD
  have hDp : D = (es.map (·.2)).prod := by rw [hD, foldl_den_prod, one_mul]
  have hD0 : D ≠ 0 := by
    rw [hDp]; refine prod_ne_zero_poly _ fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hd e he
  have hdi : ∀ i < es.length, (es.getD i ([], 1)).2 ≠ 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hd _ (List.getElem_mem hi)
  have hdvd : ∀ i < es.length, tp (es.getD i ([], 1)).2 ∣ tp D := fun i hi => by
    rw [hDp, List.getD_eq_getElem _ _ hi]
    exact dvd_prod_poly _ (List.mem_map_of_mem (List.getElem_mem hi))
  set num := (List.range es.length).foldl (fun acc i =>
    ladd acc (lscale (lget coefs i * (D / (es.getD i ([], 1)).2)) (es.getD i ([], 1)).1))
    ((List.range n).map fun _ => 0) with hnum
  have hc : eltComb es coefs n = eltNorm (num, D) := rfl
  obtain ⟨h1, h2⟩ := eltNorm_spec (num, D) hD0
  rw [hc]
  refine ⟨h1, fun r => ?_⟩
  rw [h2, ratOf]
  show κ (lget num r) / κ D = _
  rw [hnum, lget_foldl_comb, lget_zeros, zero_add, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [map_mul, map_mul, κ_div_of_dvd (hdi i hi') (hdvd i hi'), ratOf]
  have := κ_ne_zero hD0
  have := κ_ne_zero (hdi i hi')
  field_simp

/-! ## Coordinates at infinity as rational functions -/

/-- The rational function `P/Q·tˢ` of a `TF`. -/
noncomputable def rv (f : TF K) : RatFunc K := κ f.P / κ f.Q * (RatFunc.X : RatFunc K) ^ f.s

section LSsec
open scoped _root_.RatFunc

/-- The embedding `K(t) → K((t))`. -/
noncomputable abbrev LS : RatFunc K →+* LaurentSeries K := algebraMap (RatFunc K) (LaurentSeries K)

lemma single_one_zpow (s : ℤ) : (HahnSeries.single (1 : ℤ) (1 : K)) ^ s = HahnSeries.single s 1 := by
  rcases Int.eq_nat_or_neg s with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow]; simp
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel]; rfl

lemma lsP_eq (P : Polynomial K) : lsP P = LS (algebraMap (Polynomial K) (RatFunc K) P) := RatFunc.coe_coe P

lemma LS_X : LS (RatFunc.X : RatFunc K) = HahnSeries.single 1 1 := RatFunc.coe_X

/-- **`TF.ls` is the Laurent expansion of `rv`.** -/
theorem TF.ls_eq_rv (f : TF K) : TF.ls f = LS (rv f) := by
  rw [TF.ls, rv, map_mul, map_div₀, map_zpow₀, LS_X, single_one_zpow, lsP_eq, lsP_eq, div_eq_mul_inv]
  rfl

end LSsec

variable [CharZero K]

lemma κ_recip (a : Poly K) (k : ℕ) (hk : a.natDegree ≤ k) :
    κ (recip a k) = (RatFunc.X : RatFunc K) ^ k * sigK (κ a) := by
  rw [κ_apply, κ_apply]; exact ι_recip a k (by rw [CPolynomial.toPoly_natDegree]; exact hk)

/-- The coordinate `r` (in `wʳ`) at infinity of the element `e`: `σ(numᵣ/den)·t^{−E r}`. -/
noncomputable def uv (E : ℕ) (e : Elt K) (r : ℕ) : RatFunc K :=
  sigK (ratOf e r) * (RatFunc.X : RatFunc K) ^ (-((E * r : ℕ) : ℤ))

/-- **`toInf` computes `uv`.** -/
theorem rv_toInf (E n : ℕ) (e : Elt K) (hd : e.2 ≠ 0) (r : ℕ) (hr : r < n) :
    rv ((toInf E n e.1 e.2).getD r ⟨0, 1, 0⟩) = uv E e r := by
  rw [toInf_getD E n e.1 e.2 r hr, rv, uv, ratOf]
  dsimp only
  rw [κ_recip _ _ le_rfl, κ_recip _ _ le_rfl, map_div₀]
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hs : sigK (κ e.2) ≠ 0 := by
    intro h0; apply κ_ne_zero hd
    have := congrArg sigK h0; rwa [sigK_sigK, map_zero] at this
  have he : (RatFunc.X : RatFunc K) ^ (-((lget e.1 r).natDegree : ℤ) + (e.2.natDegree : ℤ) - ((E * r : ℕ) : ℤ)) =
      ((RatFunc.X : RatFunc K) ^ (lget e.1 r).natDegree)⁻¹ * (RatFunc.X : RatFunc K) ^ e.2.natDegree *
        ((RatFunc.X : RatFunc K) ^ (E * r))⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hX, zpow_add₀ hX, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
  rw [he, zpow_neg, zpow_natCast]
  have h1 : (RatFunc.X : RatFunc K) ^ (lget e.1 r).natDegree ≠ 0 := pow_ne_zero _ hX
  have h2 : (RatFunc.X : RatFunc K) ^ e.2.natDegree ≠ 0 := pow_ne_zero _ hX
  have h3 : (RatFunc.X : RatFunc K) ^ (E * r) ≠ 0 := pow_ne_zero _ hX
  field_simp

/-! ## The solver chain: `V·diag(D/d)·U·v = D·N⁻¹·v` -/

/-- **The solver's list computation is `D·N⁻¹·v`** (no divisibility assumed on `v`). -/
theorem solver_chain (N : Mat K) (n : ℕ) (hdet : (ofL N n n).det ≠ 0) (v : List (Poly K)) (k : Fin n) :
    κ (lget (mvec (mkSolver N n).V n n ((List.range n).map fun l =>
        lget (mvec (mkSolver N n).U n n v) l * ((mkSolver N n).D / lget (mkSolver N n).d l))) k) =
      κ (mkSolver N n).D * ((((ofL N n n).map κ)⁻¹) *ᵥ (fun r : Fin n => κ (lget v r))) k := by
  classical
  set A0 := ofL N n n with hA0
  set s := diag eucPoly A0 with hs
  obtain ⟨h1, h2, h3⟩ := diag_spec eucPoly A0
  obtain ⟨Ui, hUi⟩ := diag_U_inv eucPoly A0
  rw [← hs] at h1 h2 h3 hUi
  set d : Fin n → Poly K := fun i => s.A i i with hd
  set D : Poly K := (List.ofFn d).foldl (· * ·) 1 with hD
  have hDprod : D = ∏ i, d i := by rw [hD, ← List.prod_eq_foldl, List.prod_ofFn]
  have hAdiag : s.A = Matrix.diagonal d := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp [hd]
    · rw [Matrix.diagonal_apply_ne _ hij]; exact h3 i j (fun h => hij (Fin.ext h))
  have hU : s.U.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hUi
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
  have hV : s.V.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
  have hD0 : D ≠ 0 := by
    rw [hDprod, ← Matrix.det_diagonal, ← hAdiag, ← h1, Matrix.det_mul, Matrix.det_mul]
    intro h0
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
  have hVVi : s.V * s.Vi = 1 := mul_eq_one_comm.1 h2
  have hVViκ : s.V.map κ * s.Vi.map κ = 1 := by
    rw [← Matrix.map_mul, hVVi, Matrix.map_one _ (map_zero κ) (map_one κ)]
  -- `(V·diag(d)⁻¹·U)·N = 1` over `K(x)`
  set Dinv : Matrix (Fin n) (Fin n) (RatFunc K) := Matrix.diagonal fun i => (κ (d i))⁻¹ with hDinv
  have hDiA : Dinv * s.A.map κ = 1 := by
    rw [hAdiag, hDinv, Matrix.diagonal_map (map_zero κ), Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]; congr 1; funext i
    exact inv_mul_cancel₀ (κ_ne_zero (hd0 i))
  have hUN : s.U.map κ * A0.map κ = s.A.map κ * s.Vi.map κ := by
    have := congrArg (fun M => M.map κ * s.Vi.map κ) h1
    simp only [Matrix.map_mul] at this
    rw [← this, Matrix.mul_assoc, hVViκ, Matrix.mul_one]
  have hleft : (s.V.map κ * Dinv * s.U.map κ) * A0.map κ = 1 := by
    rw [Matrix.mul_assoc, hUN]
    calc s.V.map κ * Dinv * (s.A.map κ * s.Vi.map κ) = s.V.map κ * (Dinv * s.A.map κ) * s.Vi.map κ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDiA, Matrix.mul_one, hVViκ]
  have hinv : (A0.map κ)⁻¹ = s.V.map κ * Dinv * s.U.map κ := Matrix.inv_eq_left_inv hleft
  -- the list computation
  set vv : Fin n → Poly K := fun j => lget v j with hvv
  have hUvL : ∀ j : Fin n, lget (mvec (toL s.U) n n v) j = (s.U *ᵥ vv) j := by
    intro j
    rw [mvec_get _ _ _ _ j.2, Finset.sum_range]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ => by rw [mget_toL _ _ _ j.2 t.2]
  have hdL : ∀ j : Fin n, lget (List.ofFn d) j = d j := by intro j; simp [lget]
  set w : Fin n → Poly K := fun l => (s.U *ᵥ vv) l * (D / d l) with hw
  simp only [mkSolver, ← hA0, ← hs]
  have hxL : lget (mvec (toL s.V) n n ((List.range n).map fun l =>
      lget (mvec (toL s.U) n n v) l * ((List.ofFn d).foldl (· * ·) 1 / lget (List.ofFn d) l))) k =
      (s.V *ᵥ w) k := by
    rw [mvec_get _ _ _ _ k.2, Finset.sum_range]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mget_toL _ _ _ k.2 t.2, lget_map_range _ t.2, hUvL t, hdL t]
  rw [show (List.ofFn fun i : Fin n => s.A i i) = List.ofFn d from rfl, hxL, ← hD, hinv]
  have hwκ : (κ ∘ w) = κ D • (Dinv *ᵥ (s.U.map κ *ᵥ (κ ∘ vv))) := by
    funext l
    have e := congrArg κ (hdD l); rw [map_mul] at e
    simp only [Function.comp_apply, hw, map_mul, Pi.smul_apply, smul_eq_mul, hDinv, Matrix.mulVec_diagonal,
      ← RingHom.map_mulVec]
    rw [← e]; field_simp [κ_ne_zero (hd0 l)]
  rw [RingHom.map_mulVec, hwκ, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rfl

lemma solver_D_ne_zero (N : Mat K) (n : ℕ) (hdet : (ofL N n n).det ≠ 0) : (mkSolver N n).D ≠ 0 := by
  classical
  set A0 := ofL N n n with hA0
  set s := diag eucPoly A0 with hs
  obtain ⟨h1, h2, h3⟩ := diag_spec eucPoly A0
  obtain ⟨Ui, hUi⟩ := diag_U_inv eucPoly A0
  rw [← hs] at h1 h2 h3 hUi
  set d : Fin n → Poly K := fun i => s.A i i with hd
  have hAdiag : s.A = Matrix.diagonal d := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp [hd]
    · rw [Matrix.diagonal_apply_ne _ hij]; exact h3 i j (fun h => hij (Fin.ext h))
  have hU : s.U.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hUi
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
  have hV : s.V.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
  show (List.ofFn d).foldl (· * ·) 1 ≠ 0
  rw [← List.prod_eq_foldl, List.prod_ofFn, ← Matrix.det_diagonal, ← hAdiag, ← h1, Matrix.det_mul, Matrix.det_mul]
  intro h0
  have := congrArg κ h0
  rw [map_zero, map_mul, map_mul] at this
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hU (κ_injective (by rw [h, map_zero]))
    · exact hdet (κ_injective (by rw [h, map_zero]))
  · exact hV (κ_injective (by rw [h, map_zero]))

lemma getD_map_range {α : Type*} (f : ℕ → α) {n j : ℕ} (hj : j < n) (d : α) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp

lemma recip_ne_zero {a : Poly K} (ha : a ≠ 0) : recip a a.natDegree ≠ 0 := by
  intro h0
  have := κ_recip a a.natDegree le_rfl
  rw [h0, map_zero] at this
  have hs : sigK (κ a) ≠ 0 := by
    intro h1; apply κ_ne_zero ha
    have := congrArg sigK h1; rwa [sigK_sigK, map_zero] at this
  exact mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) hs this.symm

/-- **`locCoords` computes the coordinates at infinity in the local basis `Bi`:** `diag(den)·N⁻¹·uv`. -/
theorem rv_locCoords (Bi : OrderBasis K) (E n : ℕ) (e : Elt K) (hdet : (ofL (numMat Bi n) n n).det ≠ 0)
    (he : e.2 ≠ 0) (j : Fin n) :
    rv ((locCoords (mkSolver (numMat Bi n) n) Bi E n e).getD j ⟨0, 1, 0⟩) =
      κ (lget Bi.den j) * ((((ofL (numMat Bi n) n n).map κ)⁻¹) *ᵥ (fun r : Fin n => uv E e r)) j := by
  set Si := mkSolver (numMat Bi n) n with hSi
  set tg := toInf E n e.1 e.2 with htg
  set smin := (tg.map (·.s)).foldl min 0 with hsmin
  set Qall := tg.foldl (fun acc f => acc * f.Q) 1 with hQall
  set T := tg.map fun f => f.P * (Qall / f.Q) * pXK ^ (f.s - smin).toNat with hT
  set Q0 := recip e.2 e.2.natDegree with hQ0
  have hQ0ne : Q0 ≠ 0 := recip_ne_zero he
  have hQ : ∀ f ∈ tg, f.Q = Q0 := toInf_Q E n e.1 e.2
  have hQallp : Qall = Q0 ^ n := by
    rw [hQall, foldl_Q_const tg Q0 1 hQ, one_mul, htg, toInf_length]
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hQall0 : Qall ≠ 0 := by
    rw [hQallp]; intro h0; apply κ_ne_zero hQ0ne
    have := congrArg κ h0; rw [map_pow, map_zero] at this; exact pow_eq_zero_iff (by omega) |>.1 this
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hsle : ∀ r < n, smin ≤ (tg.getD r ⟨0, 1, 0⟩).s := by
    intro r hr
    refine (foldl_min_le _ 0).2 _ (List.mem_map.2 ⟨tg.getD r ⟨0, 1, 0⟩, ?_, rfl⟩)
    rw [List.getD_eq_getElem _ _ (by rw [htg, toInf_length]; exact hr)]; exact List.getElem_mem _
  -- `κ Tᵣ = uvᵣ · κ Qall · X^{−smin}`
  have hTr : ∀ r : Fin n, κ (lget T r) = uv E e r * κ Qall * (RatFunc.X : RatFunc K) ^ (-smin) := by
    intro r
    have hr := r.2
    have hlen : (r : ℕ) < tg.length := by rw [htg, toInf_length]; exact hr
    have hgr : tg.getD r ⟨0, 1, 0⟩ = tg[(r : ℕ)] := List.getD_eq_getElem _ _ hlen
    have hmem : tg.getD r ⟨0, 1, 0⟩ ∈ tg := by rw [hgr]; exact List.getElem_mem _
    have hTget : lget T r = (tg.getD r ⟨0, 1, 0⟩).P * (Qall / Q0) *
        pXK ^ ((tg.getD r ⟨0, 1, 0⟩).s - smin).toNat := by
      have hlenT : (r : ℕ) < T.length := by rw [hT, List.length_map]; exact hlen
      rw [show lget T r = T[(r : ℕ)] from List.getD_eq_getElem _ _ hlenT, hgr]
      simp only [hT, List.getElem_map]
      rw [hQ _ (List.getElem_mem hlen)]
    have hrv := rv_toInf E n e he r hr
    rw [← htg, rv, hQ _ hmem] at hrv
    have hdvd : tp Q0 ∣ tp Qall := by
      rw [hQallp, CPolynomial.toPoly_pow]; exact dvd_pow_self _ (by omega)
    rw [hTget, map_mul, map_mul, κ_div_of_dvd hQ0ne hdvd, map_pow, show κ pXK = (RatFunc.X : RatFunc K) by
      rw [κ_apply, pXK, CPolynomial.X_toPoly, RatFunc.algebraMap_X], ← hrv]
    have hnn : (0 : ℤ) ≤ (tg.getD r ⟨0, 1, 0⟩).s - smin := by have := hsle r hr; omega
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_sub₀ hX, zpow_neg]
    have := κ_ne_zero hQ0ne
    have hXs : (RatFunc.X : RatFunc K) ^ smin ≠ 0 := zpow_ne_zero _ hX
    field_simp
  -- the solver chain
  have hX' := solver_chain (numMat Bi n) n hdet T j
  have hgd : (locCoords Si Bi E n e).getD j ⟨0, 1, 0⟩ =
      ⟨lget Bi.den j * lget (mvec Si.V n n ((List.range n).map fun l =>
        lget (mvec Si.U n n T) l * (Si.D / lget Si.d l))) j, Si.D * Qall, smin⟩ := by
    simp only [locCoords]; rw [getD_map_range _ j.2]
  rw [hgd, rv]
  dsimp only
  rw [map_mul, hX', map_mul]
  have hκT : (fun r : Fin n => κ (lget T r)) = (κ Qall * (RatFunc.X : RatFunc K) ^ (-smin)) •
      (fun r : Fin n => uv E e r) := by
    funext r; rw [hTr, Pi.smul_apply, smul_eq_mul]; ring
  rw [hκT, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hD : κ Si.D ≠ 0 := κ_ne_zero (solver_D_ne_zero (numMat Bi n) n hdet)
  have hQa := κ_ne_zero hQall0
  rw [show (mkSolver (numMat Bi n) n).D = Si.D from rfl, zpow_neg]
  have hXs : (RatFunc.X : RatFunc K) ^ smin ≠ 0 := zpow_ne_zero _ hX
  field_simp

/-! ## Linearity of the coordinates at infinity; the row matrix -/

theorem uv_eltComb (E : ℕ) (es : List (Elt K)) (coefs : List (Poly K)) (n : ℕ) (hd : ∀ e ∈ es, e.2 ≠ 0) (r : ℕ) :
    uv E (eltComb es coefs n) r =
      ∑ i ∈ Finset.range es.length, sigK (κ (lget coefs i)) * uv E (es.getD i ([], 1)) r := by
  rw [uv, (eltComb_spec es coefs n hd).2 r, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, uv, mul_assoc]

/-- The matrix of the coordinates at infinity (in `wʳ`) of a list of elements. -/
noncomputable def UM (E n : ℕ) (W : List (Elt K)) : Matrix (Fin n) (Fin n) (RatFunc K) :=
  fun i r => uv E (W.getD i ([], 1)) r

lemma getD_set_self {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (a d : α) : (l.set i a).getD i d = a := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_set_self]

lemma getD_set_ne {α : Type*} (l : List α) {i j : ℕ} (hij : j ≠ i) (a d : α) : (l.set i a).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij)]

theorem UM_set (E n : ℕ) (W : List (Elt K)) (hW : W.length = n) (hd : ∀ e ∈ W, e.2 ≠ 0) (i0 : Fin n)
    (coefs : List (Poly K)) :
    UM E n (W.set i0 (eltComb W coefs n)) =
      (UM E n W).updateRow i0 (∑ i : Fin n, sigK (κ (lget coefs i)) • UM E n W i) := by
  funext i r
  by_cases hi : i = i0
  · subst hi
    rw [Matrix.updateRow_self, UM, getD_set_self _ (by rw [hW]; exact i.2), uv_eltComb E W coefs n hd, hW,
      ← Fin.sum_univ_eq_sum_range (fun k => sigK (κ (lget coefs k)) * uv E (W.getD k ([], 1)) r) n]
    simp [UM, Finset.sum_apply]
  · rw [Matrix.updateRow_ne hi, UM, UM, getD_set_ne _ (fun h => hi (Fin.ext h))]

/-- **A Trager step keeps the determinant** when the coefficient at `i₀` is `1`. -/
theorem det_UM_set (E n : ℕ) (W : List (Elt K)) (hW : W.length = n) (hd : ∀ e ∈ W, e.2 ≠ 0) (i0 : Fin n)
    (coefs : List (Poly K)) (h1 : lget coefs i0 = 1) :
    (UM E n (W.set i0 (eltComb W coefs n))).det = (UM E n W).det := by
  rw [UM_set E n W hW hd i0 coefs, Matrix.det_updateRow_sum, h1, map_one, map_one, one_smul]

/-! ## Elements in the function field -/

/-- The element `Σ_r (numᵣ/den)·yʳ` of `FF C`. -/
noncomputable def eltVal (C : Curve K) (e : Elt K) : FF C :=
  ∑ r ∈ Finset.range C.n, algebraMap (RatFunc K) (FF C) (ratOf e r) * yF C ^ r

theorem eltVal_eltComb (C : Curve K) (es : List (Elt K)) (coefs : List (Poly K)) (n : ℕ)
    (hd : ∀ e ∈ es, e.2 ≠ 0) :
    eltVal C (eltComb es coefs n) =
      ∑ i ∈ Finset.range es.length, algebraMap (Polynomial K) (FF C) (tp (lget coefs i)) * eltVal C (es.getD i ([], 1)) := by
  simp only [eltVal, (eltComb_spec es coefs n hd).2, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C), ← κ_apply]; ring

/-! ## The Laurent row matrix of the producer's coordinates -/

section Rows

variable (Bi : OrderBasis K) (E n : ℕ)

/-- The producer's coordinates at infinity as Laurent series. -/
noncomputable def RM (W : List (Elt K)) : Matrix (Fin n) (Fin n) (LaurentSeries K) :=
  fun i j => TF.ls ((locCoords (mkSolver (numMat Bi n) n) Bi E n (W.getD i ([], 1))).getD j ⟨0, 1, 0⟩)

/-- `diag(den)·N⁻¹`, transposed for right multiplication. -/
noncomputable def GM : Matrix (Fin n) (Fin n) (RatFunc K) :=
  fun r j => (((ofL (numMat Bi n) n n).map κ)⁻¹) j r * κ (lget Bi.den j)

variable {Bi E n}

theorem RM_eq (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W : List (Elt K))
    (hd : ∀ i : Fin n, (W.getD i ([], 1)).2 ≠ 0) : RM Bi E n W = ((UM E n W) * GM Bi n).map LS := by
  funext i j
  rw [RM, TF.ls_eq_rv, rv_locCoords Bi E n _ hdet (hd i) j, Matrix.map_apply, Matrix.mul_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, GM, UM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem det_RM (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W : List (Elt K))
    (hd : ∀ i : Fin n, (W.getD i ([], 1)).2 ≠ 0) :
    (RM Bi E n W).det = LS ((UM E n W).det * (GM Bi n).det) := by
  rw [RM_eq hdet W hd, show ((UM E n W * GM Bi n).map LS) = LS.mapMatrix (UM E n W * GM Bi n) from rfl,
    ← RingHom.map_det, Matrix.det_mul]

lemma locCoords_length (e : Elt K) : (locCoords (mkSolver (numMat Bi n) n) Bi E n e).length = n := by
  simp [locCoords]

lemma locCoords_Q (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (e : Elt K) (he : e.2 ≠ 0) :
    ∀ f ∈ locCoords (mkSolver (numMat Bi n) n) Bi E n e, f.Q ≠ 0 := by
  intro f hf
  simp only [locCoords, List.mem_map, List.mem_range] at hf
  obtain ⟨j, hj, rfl⟩ := hf
  dsimp only
  refine poly_mul_ne_zero (solver_D_ne_zero _ _ hdet) ?_
  rw [foldl_Q_const _ (recip e.2 e.2.natDegree) 1 (toInf_Q E n e.1 e.2), one_mul]
  intro h0; apply κ_ne_zero (recip_ne_zero he)
  have := congrArg κ h0; rw [map_pow, map_zero] at this
  exact pow_eq_zero_iff (by rw [toInf_length]; omega) |>.1 this

/-- The producer's `k` of row `i`. -/
noncomputable def kv (W : List (Elt K)) (i : ℕ) : ℤ :=
  (kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n (W.getD i ([], 1)))).1

theorem RM_LB (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W : List (Elt K))
    (hd : ∀ i : Fin n, (W.getD i ([], 1)).2 ≠ 0) (i j : Fin n) : LB (kv (Bi := Bi) (E := E) (n := n) W i) (RM Bi E n W i j) := by
  have hQ := locCoords_Q (Bi := Bi) (E := E) (n := n) hdet _ (hd i)
  refine (kRow_spec _ hQ).1 _ ?_
  have hj : (j : ℕ) < (locCoords (mkSolver (numMat Bi n) n) Bi E n (W.getD i ([], 1))).length := by
    rw [locCoords_length]; exact j.2
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _

theorem RM_lead (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W : List (Elt K))
    (hd : ∀ i : Fin n, (W.getD i ([], 1)).2 ≠ 0) (hW : W.length = n) (i j : Fin n) :
    kMat ((W.map fun e => kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n e)).map (·.2)) n i j =
      (RM Bi E n W i j).coeff (kv (Bi := Bi) (E := E) (n := n) W i) := by
  have hQ := locCoords_Q (Bi := Bi) (E := E) (n := n) hdet _ (hd i)
  have := (kRow_spec _ hQ).2 j (by rw [locCoords_length]; exact j.2)
  rw [RM, kv, this, kMat, Matrix.of_apply]
  congr 1
  rw [List.map_map, List.getD_eq_getElem _ _ (by simp [hW]), List.getD_eq_getElem _ _ (by rw [hW]; exact i.2)]
  simp

end Rows

/-! ## `kRow` from below; the coefficient of a step -/

lemma foldl_min_ge (l : List ℤ) (a b : ℤ) (ha : b ≤ a) (hl : ∀ x ∈ l, b ≤ x) : b ≤ l.foldl min a := by
  induction l generalizing a with
  | nil => simpa
  | cons x l ih =>
    rw [List.foldl_cons]
    exact ih _ (le_min ha (hl x (List.mem_cons_self ..))) (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- If every entry's Laurent series vanishes below `b` and some entry is nonzero, `kRow`'s `k` is at least `b`. -/
theorem kRow_ge (cs : List (TF K)) (hQ : ∀ f ∈ cs, f.Q ≠ 0) (b : ℤ) (hb : ∀ f ∈ cs, LB b (TF.ls f))
    (hne : ∃ f ∈ cs, f.P ≠ 0) : b ≤ (kRow cs).1 := by
  have hval : ∀ f ∈ cs, f.P ≠ 0 → b ≤ f.val := by
    intro f hf hP
    have hP' : TF.ls f ≠ 0 := by
      have := (TF.ls_order hP (hQ f hf)).1
      intro h0; rw [h0] at this
      have hP2 : f.P.toPoly ≠ 0 := tp_ne_zero hP
      have := lsP_ne_zero hP2
      have hQ2 : f.Q.toPoly ≠ 0 := tp_ne_zero (hQ f hf)
      have hQ0 := lsP_ne_zero hQ2
      apply mul_ne_zero (mul_ne_zero this (inv_ne_zero hQ0)) (HahnSeries.single_ne_zero one_ne_zero)
      exact h0
    have := (LB_iff.1 (hb f hf)).resolve_left hP'
    rwa [(TF.ls_order hP (hQ f hf)).1] at this
  simp only [kRow]
  obtain ⟨f0, hf0, hP0⟩ := hne
  have hnz : ∀ g ∈ cs.filter (fun f => f.P != 0), b ≤ g.val := by
    intro g hg
    rw [List.mem_filter] at hg
    exact hval g hg.1 (by simpa using hg.2)
  have hne' : cs.filter (fun f => f.P != 0) ≠ [] := by
    intro h0
    have : f0 ∈ cs.filter (fun f => f.P != 0) := List.mem_filter.2 ⟨hf0, by simpa using hP0⟩
    rw [h0] at this; simp at this
  refine foldl_min_ge _ _ _ ?_ ?_
  · obtain ⟨g, l, hgl⟩ := List.exists_cons_of_ne_nil hne'
    rw [hgl, List.headD_cons]
    exact hnz g (by rw [hgl]; exact List.mem_cons_self ..)
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    exact hnz g hg

/-- `σ(κ(C a·xᵐ))` in `K((t))` is `single (−m) a`. -/
lemma LS_sig_monomial (a : K) (m : ℕ) :
    LS (sigK (κ (CPolynomial.C a * pXK ^ m))) = HahnSeries.single (-(m : ℤ)) a := by
  have hκ : κ (CPolynomial.C a * pXK ^ m) = algebraMap K (RatFunc K) a * (RatFunc.X : RatFunc K) ^ m := by
    rw [map_mul, map_pow, κ_apply, κ_apply, CPolynomial.C_toPoly, pXK, CPolynomial.X_toPoly,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  rw [hκ, map_mul, map_pow, sigK_const, sigK_X, map_mul, inv_pow, ← zpow_natCast, ← zpow_neg, map_zpow₀, LS_X,
    single_one_zpow]
  have : LS (algebraMap K (RatFunc K) a) = HahnSeries.C a := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← lsP_eq, lsP, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  rw [this, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-! ## The producer's pivot -/

lemma argmin_foldl (key : ℕ → ℤ) : ∀ (l : List ℕ) (b : ℕ),
    ((l.foldl (fun b i => if key i < key b then i else b) b) = b ∨
        (l.foldl (fun b i => if key i < key b then i else b) b) ∈ l) ∧
      key (l.foldl (fun b i => if key i < key b then i else b) b) ≤ key b ∧
      ∀ i ∈ l, key (l.foldl (fun b i => if key i < key b then i else b) b) ≤ key i := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons x l ih =>
    intro b
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hx : key x < key b
    · rw [if_pos hx]
      obtain ⟨h1, h2, h3⟩ := ih x
      refine ⟨?_, by omega, h2, h3⟩
      rcases h1 with h | h
      · right; left; exact h
      · right; right; exact h
    · rw [if_neg hx]
      obtain ⟨h1, h2, h3⟩ := ih b
      refine ⟨?_, h2, by omega, h3⟩
      rcases h1 with h | h
      · left; exact h
      · right; right; exact h

/-- The producer's `i₀`: in the support of `c`, with the least `k` there. -/
theorem pivot_spec (c : List K) (kk : List ℤ) (n : ℕ) (hc : ∃ j < n, c.getD j 0 ≠ 0) :
    let idx := (List.range n).filter fun i => c.getD i 0 != 0
    let i0 := idx.foldl (fun b i => if kk.getD i 0 < kk.getD b 0 then i else b) (idx.headD 0)
    i0 < n ∧ c.getD i0 0 ≠ 0 ∧ ∀ i < n, c.getD i 0 ≠ 0 → kk.getD i0 0 ≤ kk.getD i 0 := by
  intro idx i0
  have hne : idx ≠ [] := by
    obtain ⟨j, hj, hcj⟩ := hc
    intro h0
    have : j ∈ idx := List.mem_filter.2 ⟨List.mem_range.2 hj, by simpa using hcj⟩
    rw [h0] at this; simp at this
  obtain ⟨g, l, hgl⟩ := List.exists_cons_of_ne_nil hne
  have hmem : i0 ∈ idx := by
    obtain ⟨h1, -, -⟩ := argmin_foldl (fun i => kk.getD i 0) idx (idx.headD 0)
    rcases h1 with h | h
    · show idx.foldl _ (idx.headD 0) ∈ idx
      rw [h, hgl, List.headD_cons]; exact List.mem_cons_self ..
    · exact h
  have hm := List.mem_filter.1 hmem
  refine ⟨List.mem_range.1 hm.1, by simpa using hm.2, fun i hi hci => ?_⟩
  exact (argmin_foldl (fun i => kk.getD i 0) idx (idx.headD 0)).2.2 i
    (List.mem_filter.2 ⟨List.mem_range.2 hi, by simpa using hci⟩)

/-! ## One Trager step -/

section Step

variable {Bi : OrderBasis K} {E n : ℕ}

lemma kk_getD (W : List (Elt K)) (hW : W.length = n) (i : ℕ) (hi : i < n) :
    ((W.map fun e => kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n e)).map (·.1)).getD i 0 =
      kv (Bi := Bi) (E := E) (n := n) W i := by
  rw [List.map_map, List.getD_eq_getElem _ _ (by simp [hW, hi]), kv, List.getD_eq_getElem _ _ (by rw [hW]; exact hi)]
  simp

/-- The Laurent row `i₀` after a step is the combination of `trager_step`. -/
theorem RM_set_row (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W : List (Elt K)) (hW : W.length = n)
    (hd : ∀ e ∈ W, e.2 ≠ 0) (i0 : Fin n) (coefs : List (Poly K)) (j : Fin n) :
    RM Bi E n (W.set i0 (eltComb W coefs n)) i0 j =
      ∑ i : Fin n, LS (sigK (κ (lget coefs i))) * RM Bi E n W i j := by
  have hdF : ∀ i : Fin n, (W.getD i ([], 1)).2 ≠ 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by rw [hW]; exact i.2)]; exact hd _ (List.getElem_mem _)
  have hW' : (W.set i0 (eltComb W coefs n)).length = n := by rw [List.length_set, hW]
  have hdF' : ∀ i : Fin n, ((W.set i0 (eltComb W coefs n)).getD i ([], 1)).2 ≠ 0 := by
    intro i
    by_cases hi : (i : ℕ) = i0
    · rw [hi, getD_set_self _ (by rw [hW]; exact i0.2)]; exact (eltComb_spec W coefs n hd).1
    · rw [getD_set_ne _ hi]; exact hdF i
  rw [RM_eq hdet _ hdF', RM_eq hdet _ hdF, Matrix.map_apply, UM_set E n W hW hd i0 coefs, Matrix.mul_apply]
  simp only [Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Finset.mul_sum, map_mul, mul_assoc]

end Step

section Step2

variable {Bi : OrderBasis K} {E n : ℕ}

set_option maxHeartbeats 800000 in
/-- **One Trager step:** the determinant is kept, the coefficient at `i₀` is `1`, and `Σ k` rises by at least 1. -/
theorem trager_step_spec (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W : List (Elt K)) (hW : W.length = n)
    (hd : ∀ e ∈ W, e.2 ≠ 0) (hdetW : (RM Bi E n W).det ≠ 0) (c : List K)
    (hc : leftKernel ((W.map fun e => kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n e)).map (·.2)) n = some c) :
    let kk := (W.map fun e => kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n e)).map (·.1)
    let idx := (List.range n).filter fun i => c.getD i 0 != 0
    let i0 := idx.foldl (fun b i => if kk.getD i 0 < kk.getD b 0 then i else b) (idx.headD 0)
    let k0 := kk.getD i0 0
    let coefs := (List.range n).map fun i =>
      if c.getD i 0 == 0 then 0 else CPolynomial.C (c.getD i 0 / c.getD i0 0) * pXK ^ (kk.getD i 0 - k0).toNat
    i0 < n ∧ lget coefs i0 = 1 ∧
      (∑ i : Fin n, kv (Bi := Bi) (E := E) (n := n) W i) + 1 ≤
        ∑ i : Fin n, kv (Bi := Bi) (E := E) (n := n) (W.set i0 (eltComb W coefs n)) i := by
  intro kk idx i0 k0 coefs
  obtain ⟨hcl, hcnz, hcsum⟩ := leftKernel_some hc
  obtain ⟨hi0n, hci0, hmin⟩ := pivot_spec c kk n hcnz
  set I0 : Fin n := ⟨i0, hi0n⟩ with hI0
  have hdF : ∀ i : Fin n, (W.getD i ([], 1)).2 ≠ 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by rw [hW]; exact i.2)]; exact hd _ (List.getElem_mem _)
  have hkk : ∀ i < n, kk.getD i 0 = kv (Bi := Bi) (E := E) (n := n) W i := fun i hi => kk_getD W hW i hi
  have hcg : ∀ i < n, lget coefs i = if c.getD i 0 == 0 then 0 else
      CPolynomial.C (c.getD i 0 / c.getD i0 0) * pXK ^ (kk.getD i 0 - k0).toNat := fun i hi => lget_map_range _ hi
  have hcoef1 : lget coefs i0 = 1 := by
    rw [hcg i0 hi0n]
    have : (c.getD i0 0 == 0) = false := beq_eq_false_iff_ne.2 hci0
    rw [this, if_neg (by simp), div_self hci0, show kk.getD i0 0 - k0 = 0 from sub_self _, Int.toNat_zero,
      pow_zero, mul_one]
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.C_toPoly, CPolynomial.toPoly_one, Polynomial.C_1]
  refine ⟨hi0n, hcoef1, ?_⟩
  set W' := W.set i0 (eltComb W coefs n) with hW'def
  have hW' : W'.length = n := by rw [hW'def, List.length_set, hW]
  have hd' : ∀ e ∈ W', e.2 ≠ 0 := by
    intro e he
    rcases List.mem_or_eq_of_mem_set he with h | h
    · exact hd e h
    · rw [h]; exact (eltComb_spec W coefs n hd).1
  have hdF' : ∀ i : Fin n, (W'.getD i ([], 1)).2 ≠ 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by rw [hW']; exact i.2)]; exact hd' _ (List.getElem_mem _)
  -- the new row `i₀` has no coefficient at orders `≤ k₀`
  have hk0 : k0 = kv (Bi := Bi) (E := E) (n := n) W I0 := hkk i0 hi0n
  have hLS : ∀ i : Fin n, LS (sigK (κ (lget coefs i))) =
      HahnSeries.single (kv (Bi := Bi) (E := E) (n := n) W I0 - kv (Bi := Bi) (E := E) (n := n) W i)
        (c.getD i 0 / c.getD i0 0) := by
    intro i
    rw [hcg i i.2]
    by_cases hci : c.getD i 0 = 0
    · have : (c.getD i 0 == 0) = true := beq_iff_eq.2 hci
      rw [this, if_pos rfl, hci, zero_div, HahnSeries.single_eq_zero, map_zero, map_zero, map_zero]
    · have : (c.getD i 0 == 0) = false := beq_eq_false_iff_ne.2 hci
      rw [this, if_neg (by simp), LS_sig_monomial]
      have hle : kk.getD i0 0 ≤ kk.getD i 0 := hmin i i.2 hci
      have e1 := hkk i i.2
      congr 1
      rw [Int.toNat_of_nonneg (by omega), ← e1, hk0]; ring
  have hstep := trager_step (RM Bi E n W) (fun i => kv (Bi := Bi) (E := E) (n := n) W i)
    (fun i j m hm => RM_LB hdet W hdF i j m hm) (fun i => c.getD i 0)
    (fun j => by
      have := hcsum j
      rw [Finset.sum_congr rfl (fun i _ => by rw [RM_lead hdet W hdF hW i j])] at this
      exact this)
    I0 hci0 (fun i hci => by have := hmin i i.2 hci; rwa [hkk i i.2, hkk i0 hi0n] at this)
  have hrow : ∀ j : Fin n, ∀ m ≤ kv (Bi := Bi) (E := E) (n := n) W I0, (RM Bi E n W' I0 j).coeff m = 0 := by
    intro j m hm
    rw [hW'def, RM_set_row hdet W hW hd I0 coefs j]
    simp only [hLS]
    exact hstep j m hm
  -- the new row is nonzero (the determinant is kept)
  have hdetW' : (RM Bi E n W').det ≠ 0 := by
    rw [det_RM hdet W' hdF', hW'def, det_UM_set E n W hW hd I0 coefs hcoef1, ← det_RM hdet W hdF]
    exact hdetW
  have hQ' := locCoords_Q (Bi := Bi) (E := E) (n := n) hdet _ (hdF' I0)
  have hne : ∃ f ∈ locCoords (mkSolver (numMat Bi n) n) Bi E n (W'.getD I0 ([], 1)), f.P ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hdetW'
    apply Matrix.det_eq_zero_of_row_eq_zero I0
    intro j
    simp only [RM]
    apply TF.ls_P_zero
    apply hcon
    have hj : (j : ℕ) < (locCoords (mkSolver (numMat Bi n) n) Bi E n (W'.getD I0 ([], 1))).length := by
      rw [locCoords_length]; exact j.2
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  have hge : kv (Bi := Bi) (E := E) (n := n) W I0 + 1 ≤ kv (Bi := Bi) (E := E) (n := n) W' I0 := by
    refine kRow_ge _ hQ' _ (fun f hf => ?_) hne
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    have hj' : j < n := by rwa [locCoords_length] at hj
    have e : RM Bi E n W' I0 ⟨j, hj'⟩ =
        TF.ls (locCoords (mkSolver (numMat Bi n) n) Bi E n (W'.getD I0 ([], 1)))[j] := by
      simp only [RM]; rw [List.getD_eq_getElem _ _ hj]
    intro m hm
    rw [← e]; exact hrow _ m (by omega)
  have hsame : ∀ i : Fin n, i ≠ I0 → kv (Bi := Bi) (E := E) (n := n) W' i = kv (Bi := Bi) (E := E) (n := n) W i := by
    intro i hi
    simp only [kv, hW'def]
    rw [getD_set_ne _ (fun h => hi (Fin.ext h))]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I0), ← Finset.add_sum_erase _ _ (Finset.mem_univ I0)]
  have : ∑ x ∈ Finset.univ.erase I0, kv (Bi := Bi) (E := E) (n := n) W' x =
      ∑ x ∈ Finset.univ.erase I0, kv (Bi := Bi) (E := E) (n := n) W x :=
    Finset.sum_congr rfl fun i hi => hsame i (Finset.ne_of_mem_erase hi)
  rw [this]
  omega

end Step2

/-! ## The loop terminates -/

section Loop

variable {Bi : OrderBasis K} {E n : ℕ}

lemma dF_of (W : List (Elt K)) (hW : W.length = n) (hd : ∀ e ∈ W, e.2 ≠ 0) (i : Fin n) : (W.getD i ([], 1)).2 ≠ 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [hW]; exact i.2)]; exact hd _ (List.getElem_mem _)

/-- `Σ k ≤ ord det` for the Laurent row matrix. -/
theorem sum_kv_le (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W : List (Elt K)) (hW : W.length = n)
    (hd : ∀ e ∈ W, e.2 ≠ 0) (h0 : (RM Bi E n W).det ≠ 0) :
    ∑ i : Fin n, kv (Bi := Bi) (E := E) (n := n) W i ≤ (RM Bi E n W).det.order := by
  have hLB := LB_det (RM Bi E n W) (fun i => kv (Bi := Bi) (E := E) (n := n) W i)
    (fun i j => RM_LB hdet W (dF_of W hW hd) i j)
  exact (LB_iff.1 hLB).resolve_left h0

/-- **Trager's loop terminates** with the determinant kept and a nonsingular leading-coefficient matrix, given
fuel above `ord det − Σ k`. -/
theorem trager_run (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (Δ : LaurentSeries K) (hΔ : Δ ≠ 0) :
    ∀ (fuel : ℕ) (W : List (Elt K)), W.length = n → (∀ e ∈ W, e.2 ≠ 0) → (RM Bi E n W).det = Δ →
      Δ.order - ∑ i : Fin n, kv (Bi := Bi) (E := E) (n := n) W i < fuel →
      ∃ W' kk, trager (mkSolver (numMat Bi n) n) Bi E n fuel W = some (W', kk) ∧ W'.length = n ∧
        (∀ e ∈ W', e.2 ≠ 0) ∧ (RM Bi E n W').det = Δ ∧
        leftKernel ((W'.map fun e => kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n e)).map (·.2)) n = none ∧
        kk = (W'.map fun e => kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n e)).map (·.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro W hW hd hΔW hf
    have := sum_kv_le hdet W hW hd (by rw [hΔW]; exact hΔ)
    rw [hΔW] at this; omega
  | succ f ih =>
    intro W hW hd hΔW hf
    rw [trager]
    dsimp only
    split
    · rename_i hnone
      exact ⟨W, _, rfl, hW, hd, hΔW, hnone, rfl⟩
    · rename_i c hc
      obtain ⟨hi0, hcoef1, hsum⟩ := trager_step_spec hdet W hW hd (by rw [hΔW]; exact hΔ) c hc
      refine ih _ (by rw [List.length_set, hW]) ?_ ?_ (by omega)
      · intro e he
        rcases List.mem_or_eq_of_mem_set he with h | h
        · exact hd e h
        · rw [h]; exact (eltComb_spec W _ n hd).1
      · rw [det_RM hdet _ (dF_of _ (by rw [List.length_set, hW]) (fun e he => by
            rcases List.mem_or_eq_of_mem_set he with h | h
            · exact hd e h
            · rw [h]; exact (eltComb_spec W _ n hd).1)),
          det_UM_set E n W hW hd ⟨_, hi0⟩ _ hcoef1, ← det_RM hdet W (dF_of W hW hd), hΔW]

end Loop

/-! ## `tragerFuel` is `ord det − Σ k + 2` -/

section Fuel

variable {Bi : OrderBasis K} {E n : ℕ}

/-- `lsP` as a ring homomorphism. -/
noncomputable def lsPHom : Polynomial K →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (Polynomial.coeToPowerSeries.ringHom)

lemma lsPHom_apply (P : Polynomial K) : lsPHom P = lsP P := rfl

lemma locCoords_getD (e : Elt K) (j : ℕ) (hj : j < n) :
    ((locCoords (mkSolver (numMat Bi n) n) Bi E n e).getD j ⟨0, 1, 0⟩).Q =
        ((locCoords (mkSolver (numMat Bi n) n) Bi E n e).getD 0 ⟨0, 1, 0⟩).Q ∧
      ((locCoords (mkSolver (numMat Bi n) n) Bi E n e).getD j ⟨0, 1, 0⟩).s =
        ((locCoords (mkSolver (numMat Bi n) n) Bi E n e).getD 0 ⟨0, 1, 0⟩).s := by
  have h0 : 0 < n := by omega
  simp only [locCoords]
  rw [getD_map_range _ hj, getD_map_range _ h0]
  exact ⟨rfl, rfl⟩

lemma list_sum_map_fin {α : Type*} (l : List α) (f : α → ℤ) (d : α) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.getD i d) := by
  conv_lhs => rw [← List.ofFn_getElem (xs := l)]
  rw [List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ i.2]; rfl

lemma list_sum_map_fin' {α : Type*} (l : List α) (f : α → ℤ) (d : α) {m : ℕ} (hl : l.length = m) :
    (l.map f).sum = ∑ i : Fin m, f (l.getD i d) := by
  subst hl; exact list_sum_map_fin l f d

/-- **The order of the determinant is what `tragerFuel` computes.** -/
theorem order_det_RM (hn : 0 < n) (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W : List (Elt K)) (hW : W.length = n)
    (hd : ∀ e ∈ W, e.2 ≠ 0) (h0 : (RM Bi E n W).det ≠ 0) :
    (RM Bi E n W).det.order = (lowIdx (mdet ((W.map fun e => locCoords (mkSolver (numMat Bi n) n) Bi E n e).map
        fun r => r.map (·.P)) n) : ℤ) +
      ((W.map fun e => locCoords (mkSolver (numMat Bi n) n) Bi E n e).map
        fun r => (r.headD ⟨0, 1, 0⟩).s - (lowIdx (r.headD ⟨0, 1, 0⟩).Q : ℤ)).sum := by
  set rows := W.map fun e => locCoords (mkSolver (numMat Bi n) n) Bi E n e with hrowsdef
  set P : Mat K := rows.map fun r => r.map (·.P) with hPdef
  set row : Fin n → List (TF K) := fun i => locCoords (mkSolver (numMat Bi n) n) Bi E n (W.getD i ([], 1))
    with hrow
  have hrows_get : ∀ i : Fin n, rows.getD i [] = row i := by
    intro i
    rw [hrowsdef, List.getD_eq_getElem _ _ (by simp [hW]), List.getElem_map]
    simp only [hrow]
    rw [List.getD_eq_getElem _ _ (by rw [hW]; exact i.2)]
  have hrowlen : ∀ i, (row i).length = n := fun i => locCoords_length _
  set Qr : Fin n → Poly K := fun i => ((row i).getD 0 ⟨0, 1, 0⟩).Q with hQr
  set sr : Fin n → ℤ := fun i => ((row i).getD 0 ⟨0, 1, 0⟩).s with hsr
  set Pm : Matrix (Fin n) (Fin n) (Polynomial K) := fun i j => tp ((row i).getD j ⟨0, 1, 0⟩).P with hPm
  have hQ0 : ∀ i, Qr i ≠ 0 := by
    intro i
    refine locCoords_Q (Bi := Bi) (E := E) (n := n) hdet _ (dF_of W hW hd i) _ ?_
    show (row i).getD 0 ⟨0, 1, 0⟩ ∈ row i
    rw [List.getD_eq_getElem _ _ (by rw [hrowlen]; exact hn)]; exact List.getElem_mem _
  set a : Fin n → LaurentSeries K := fun i => (lsP (tp (Qr i)))⁻¹ * HahnSeries.single (sr i) 1 with ha
  have hRM : RM Bi E n W = Matrix.diagonal a * (lsPHom.mapMatrix Pm) := by
    funext i j
    rw [Matrix.diagonal_mul]
    change TF.ls _ = a i * lsPHom (Pm i j)
    obtain ⟨hq, hs⟩ := locCoords_getD (Bi := Bi) (E := E) (n := n) (W.getD i ([], 1)) j j.2
    rw [lsPHom_apply, TF.ls]
    simp only [ha, hQr, hsr, hPm, hrow, hq, hs]
    ring
  have hPm_eq : toMat P n = Pm := by
    funext i j
    simp only [toMat, Matrix.of_apply, hPm, mget]
    rw [show P.getD i [] = (row i).map (·.P) by
      rw [hPdef, List.getD_eq_getElem _ _ (by simp [hrowsdef, hW]), List.getElem_map, ← hrows_get i,
        List.getD_eq_getElem _ _ (by simp [hrowsdef, hW])]]
    rw [List.getD_eq_getElem _ _ (by simp [hrowlen]), List.getElem_map,
      List.getD_eq_getElem _ _ (by rw [hrowlen]; exact j.2)]
  have hdetP : (lsPHom.mapMatrix Pm).det = lsP (tp (mdet P n)) := by
    rw [← RingHom.map_det, lsPHom_apply, toPoly_mdet, hPm_eq]
  rw [hRM, Matrix.det_mul, Matrix.det_diagonal, hdetP] at h0 ⊢
  have hmd : tp (mdet P n) ≠ 0 := by
    intro hz; apply h0; rw [hz]; simp [lsP]
  have hmd' : mdet P n ≠ 0 := fun hz => hmd (by rw [hz, CPolynomial.toPoly_zero])
  have hane : ∀ i, a i ≠ 0 := fun i =>
    mul_ne_zero (inv_ne_zero (lsP_ne_zero (tp_ne_zero (hQ0 i)))) (HahnSeries.single_ne_zero one_ne_zero)
  have hordA : ∀ i, (a i).order = sr i - (lowIdx (Qr i) : ℤ) := by
    intro i
    have hQne := lsP_ne_zero (tp_ne_zero (hQ0 i))
    have hoQ := (lsP_order (tp_ne_zero (hQ0 i))).1
    have hoQi : ((lsP (tp (Qr i)))⁻¹).order = -((tp (Qr i)).natTrailingDegree : ℤ) := by
      have := HahnSeries.order_mul hQne (inv_ne_zero hQne)
      rw [mul_inv_cancel₀ hQne, HahnSeries.order_one, hoQ] at this; omega
    rw [ha, HahnSeries.order_mul (inv_ne_zero hQne) (HahnSeries.single_ne_zero one_ne_zero), hoQi,
      HahnSeries.order_single one_ne_zero, (lowIdx_eq (hQ0 i)).1]; ring
  have hordProd : ∀ t : Finset (Fin n), (∏ i ∈ t, a i).order = ∑ i ∈ t, (sr i - (lowIdx (Qr i) : ℤ)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, HahnSeries.order_mul (hane x)
        (Finset.prod_ne_zero_iff.2 fun i _ => hane i), hordA, ih]
  have hprod0 : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hane i
  rw [HahnSeries.order_mul hprod0 (lsP_ne_zero hmd), hordProd, (lsP_order hmd).1, ← (lowIdx_eq hmd').1]
  have hsum : (rows.map fun r => (r.headD ⟨0, 1, 0⟩).s - (lowIdx (r.headD ⟨0, 1, 0⟩).Q : ℤ)).sum =
      ∑ i, (sr i - (lowIdx (Qr i) : ℤ)) := by
    have hlen : rows.length = n := by simp [hrowsdef, hW]
    rw [list_sum_map_fin' rows _ [] hlen]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrows_get i, hsr, hQr]
    simp only
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]
  rw [hsum]; ring

/-- **T8: Trager's normalization terminates within the producer's fuel**, keeping the determinant, with a
nonsingular matrix of leading coefficients at the end ("normal at infinity" in the producer's coordinates:
`leftKernel` of the final rows is `none`, so `det N ≠ 0` by `leftKernel_none`). -/
theorem trager_T8 (hn : 0 < n) (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (W0 : List (Elt K)) (hW : W0.length = n)
    (hd : ∀ e ∈ W0, e.2 ≠ 0) (h0 : (RM Bi E n W0).det ≠ 0) (tfuel : ℕ) :
    ∃ W kk, trager (mkSolver (numMat Bi n) n) Bi E n
        (max tfuel (tragerFuel (mkSolver (numMat Bi n) n) Bi E n W0)) W0 = some (W, kk) ∧ W.length = n ∧
      (∀ e ∈ W, e.2 ≠ 0) ∧ (RM Bi E n W).det = (RM Bi E n W0).det ∧
      (kMat ((W.map fun e => kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n e)).map (·.2)) n).det ≠ 0 ∧
      kk = (W.map fun e => kRow (locCoords (mkSolver (numMat Bi n) n) Bi E n e)).map (·.1) := by
  have hord := order_det_RM hn hdet W0 hW hd h0
  have hks : ((W0.map fun e => locCoords (mkSolver (numMat Bi n) n) Bi E n e).map fun r => (kRow r).1).sum =
      ∑ i : Fin n, kv (Bi := Bi) (E := E) (n := n) W0 i := by
    rw [List.map_map, list_sum_map_fin' W0 _ ([], 1) hW]
    rfl
  obtain ⟨W, kk, h1, h2, h3, h4, h5, h6⟩ := trager_run hdet _ h0
    (max tfuel (tragerFuel (mkSolver (numMat Bi n) n) Bi E n W0)) W0 hW hd rfl (by
    set S := mkSolver (numMat Bi n) n with hS
    set X : ℤ := (lowIdx (mdet ((W0.map fun e => locCoords S Bi E n e).map fun r => r.map (·.P)) n) : ℤ) +
      ((W0.map fun e => locCoords S Bi E n e).map
        fun r => (r.headD ⟨0, 1, 0⟩).s - (lowIdx (r.headD ⟨0, 1, 0⟩).Q : ℤ)).sum with hX
    set ks : ℤ := ((W0.map fun e => locCoords S Bi E n e).map fun r => (kRow r).1).sum with hksd
    have hf : tragerFuel S Bi E n W0 = (X - ks).toNat + 2 := rfl
    have hle : ((tragerFuel S Bi E n W0 : ℕ) : ℤ) ≤ ((max tfuel (tragerFuel S Bi E n W0) : ℕ) : ℤ) := by
      exact_mod_cast le_max_right _ _
    rw [hf] at hle
    have h1 := Int.self_le_toNat (X - ks)
    rw [hord, ← hks, hf]
    push_cast at hle ⊢
    omega)
  exact ⟨W, kk, h1, h2, h3, h4, leftKernel_none h5, h6⟩

end Fuel

/-! ## The starting determinant is nonzero -/

section Start

variable {Bi : OrderBasis K} {E n : ℕ}

lemma sigK_ne_zero {f : RatFunc K} (hf : f ≠ 0) : sigK f ≠ 0 := by
  intro h0; apply hf; have := congrArg sigK h0; rwa [sigK_sigK, map_zero] at this

theorem det_GM_ne_zero (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (hden : ∀ j < n, lget Bi.den j ≠ 0) :
    (GM Bi n).det ≠ 0 := by
  have hGM : GM Bi n = (((ofL (numMat Bi n) n n).map κ)⁻¹)ᵀ * Matrix.diagonal fun j : Fin n => κ (lget Bi.den j) := by
    funext r j; simp [GM, Matrix.mul_diagonal]
  have hN : ((ofL (numMat Bi n) n n).map κ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact κ_ne_zero hdet
  rw [hGM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Matrix.det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun j _ => κ_ne_zero (hden j j.2))
  rw [Ring.inverse_eq_inv']; exact inv_ne_zero hN

theorem det_UM_eltsOf_ne_zero (B : OrderBasis K) (hdetB : (ofL (numMat B n) n n).det ≠ 0)
    (hden : ∀ j < n, lget B.den j ≠ 0) : (UM E n (eltsOf B n)).det ≠ 0 := by
  have hget : ∀ i : Fin n, (eltsOf B n).getD i ([], 1) = (B.num.getD i [], lget B.den i) := fun i => by
    simp only [eltsOf]; rw [getD_map_range _ i.2]
  set a : Fin n → RatFunc K := fun i => (sigK (κ (lget B.den i)))⁻¹ with ha
  set b : Fin n → RatFunc K := fun r => (RatFunc.X : RatFunc K) ^ (-((E * r : ℕ) : ℤ)) with hb
  set M : Matrix (Fin n) (Fin n) (RatFunc K) := fun i r => sigK (κ (lget (B.num.getD i []) r)) with hM
  have hUM : UM E n (eltsOf B n) = Matrix.diagonal a * M * Matrix.diagonal b := by
    funext i r
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, UM, hget i, uv, ratOf]
    simp only [ha, hb, hM, map_div₀]
    rw [div_eq_inv_mul]
  have hM' : M = (sigK.mapMatrix ((ofL (numMat B n) n n).map κ))ᵀ := by
    funext i r
    simp [hM, ofL, numMat, mget, lget_map_range, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range r.2, List.getElem?_range i.2]
  rw [hUM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hM', Matrix.det_transpose,
    ← RingHom.map_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  refine mul_ne_zero (mul_ne_zero ?_ (sigK_ne_zero (κ_ne_zero hdetB))) ?_
  · exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (sigK_ne_zero (κ_ne_zero (hden i i.2)))
  · exact Finset.prod_ne_zero_iff.2 fun r _ => zpow_ne_zero _ RatFunc.X_ne_zero

theorem det_RM_eltsOf_ne_zero (B : OrderBasis K) (hdetB : (ofL (numMat B n) n n).det ≠ 0)
    (hden : ∀ j < n, lget B.den j ≠ 0) (hdet : (ofL (numMat Bi n) n n).det ≠ 0)
    (hdeni : ∀ j < n, lget Bi.den j ≠ 0) : (RM Bi E n (eltsOf B n)).det ≠ 0 := by
  have hd : ∀ i : Fin n, ((eltsOf B n).getD i ([], 1)).2 ≠ 0 := fun i => by
    simp only [eltsOf]; rw [getD_map_range _ i.2]; exact hden i i.2
  rw [det_RM hdet _ hd]
  intro h0
  have h1 : ((UM E n (eltsOf B n)).det * (GM Bi n).det) = 0 := by
    exact (LS : RatFunc K →+* LaurentSeries K).injective (show LS _ = LS 0 by rw [h0, map_zero])
  rcases mul_eq_zero.1 h1 with h | h
  · exact det_UM_eltsOf_ne_zero B hdetB hden h
  · exact det_GM_ne_zero hdet hdeni h

end Start

/-! ## Trager's result spans the same `K[x]`-module -/

section Span

variable {Bi : OrderBasis K} {E n : ℕ}

/-- The `K[x]`-span of a list of elements in `FF C`. -/
noncomputable def eltSpan (C : Curve K) (n : ℕ) (W : List (Elt K)) : Submodule (Polynomial K) (FF C) :=
  Submodule.span (Polynomial K) (Set.range fun i : Fin n => eltVal C (W.getD i ([], 1)))

theorem eltSpan_set (C : Curve K) (W : List (Elt K)) (hW : W.length = n) (hd : ∀ e ∈ W, e.2 ≠ 0) (i0 : Fin n)
    (coefs : List (Poly K)) (h1 : lget coefs i0 = 1) :
    eltSpan C n (W.set i0 (eltComb W coefs n)) = eltSpan C n W := by
  set v : Fin n → FF C := fun i => eltVal C (W.getD i ([], 1)) with hv
  have hnew : eltVal C (eltComb W coefs n) = ∑ i : Fin n, tp (lget coefs i) • v i := by
    rw [eltVal_eltComb C W coefs n hd, hW]
    rw [← Fin.sum_univ_eq_sum_range (fun i => algebraMap (Polynomial K) (FF C) (tp (lget coefs i)) *
      eltVal C (W.getD i ([], 1))) n]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
  have hget : ∀ i : Fin n, eltVal C ((W.set i0 (eltComb W coefs n)).getD i ([], 1)) =
      if i = i0 then ∑ j : Fin n, tp (lget coefs j) • v j else v i := by
    intro i
    by_cases hi : i = i0
    · rw [if_pos hi, hi, getD_set_self _ (by rw [hW]; exact i0.2), hnew]
    · rw [if_neg hi, getD_set_ne _ (fun h => hi (Fin.ext h))]
  apply le_antisymm
  · rw [eltSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    rw [hget i]
    split_ifs
    · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.subset_span ⟨i, rfl⟩
  · rw [eltSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    have hmem : ∀ j : Fin n, j ≠ i0 → v j ∈ eltSpan C n (W.set i0 (eltComb W coefs n)) := fun j hj => by
      have := hget j; rw [if_neg hj] at this
      rw [← this]; exact Submodule.subset_span ⟨j, rfl⟩
    by_cases hi : i = i0
    · have hsum : v i0 = (∑ j : Fin n, tp (lget coefs j) • v j) -
          ∑ j ∈ Finset.univ.erase i0, tp (lget coefs j) • v j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), h1, CPolynomial.toPoly_one, one_smul,
          add_sub_cancel_right]
      show v i ∈ _
      rw [hi, hsum]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (hmem j (Finset.ne_of_mem_erase hj)))
      have := hget i0; rw [if_pos rfl] at this
      rw [← this]; exact Submodule.subset_span ⟨i0, rfl⟩
    · exact hmem i hi

/-- **Trager's result has the starting span** (along the same run as `trager_run`). -/
theorem trager_span (C : Curve K) (hdet : (ofL (numMat Bi n) n n).det ≠ 0) (Δ : LaurentSeries K) (hΔ : Δ ≠ 0) :
    ∀ (fuel : ℕ) (W : List (Elt K)) (W' : List (Elt K)) (kk : List ℤ), W.length = n → (∀ e ∈ W, e.2 ≠ 0) →
      (RM Bi E n W).det = Δ → trager (mkSolver (numMat Bi n) n) Bi E n fuel W = some (W', kk) →
      eltSpan C n W' = eltSpan C n W := by
  intro fuel
  induction fuel with
  | zero => intro W W' kk _ _ _ h; simp [trager] at h
  | succ f ih =>
    intro W W' kk hW hd hΔW h
    rw [trager] at h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
    · rename_i c hc
      obtain ⟨hi0, hcoef1, -⟩ := trager_step_spec hdet W hW hd (by rw [hΔW]; exact hΔ) c hc
      have hdset : ∀ (i : ℕ) (cf : List (Poly K)), ∀ e ∈ W.set i (eltComb W cf n), e.2 ≠ 0 := fun i cf e he => by
        rcases List.mem_or_eq_of_mem_set he with h' | h'
        · exact hd e h'
        · rw [h']; exact (eltComb_spec W cf n hd).1
      refine (ih _ W' kk (by rw [List.length_set, hW]) (hdset _ _) ?_ h).trans
        (eltSpan_set C W hW hd ⟨_, hi0⟩ _ hcoef1)
      rw [det_RM hdet _ (dF_of _ (by rw [List.length_set, hW]) (hdset _ _)),
        det_UM_set E n W hW hd ⟨_, hi0⟩ _ hcoef1, ← det_RM hdet W (dF_of W hW hd), hΔW]

end Span

end Risch.GC.R2

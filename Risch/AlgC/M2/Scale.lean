import Risch.AlgC.M2.Defs
import Risch.K0.G5Compat
import Risch.G5.K.S5Prep
import Risch.G5.K.RankLeftInv
import Risch.G5.RankLeftInv
import Risch.G5.SheetInt
import Risch.G5.S5Prep
import Risch.AlgC.M2.Hensel

/-!
# ADR 0058 part A, S3: M2-S2 over ℚ and `K`, and the `leftInvPK` bridge (A.4, review M-3)

* **M2-S2K `taylorRowK_scale`**, **M2-S2K′ `detK_taylorMK_scale`**: row `(i, j)` of the Taylor matrix
  at `y_A` is `y_A⁻ʲ` times its value at `1`, so the determinant scales by `y_A^{−e}`.
* **M2-S2 `detQ_taylorM_scale`**: the same over ℚ (`taylorMK_eq`, `detK_eq`: over ℚ the generic
  definitions are G5's).
* **M2-S2b `taylorMK_baseChange`**: at a rational abscissa and `y_A = 1`, the Taylor matrix of `T`'s
  base change is the ℚ matrix mapped into `K`.
* **M2-S2c `leftInvPK_of_leftInvP`**: at a degree-1 prime `R` realized by `σ`, ℚ's left inverses mod
  `p` are left inverses mod `R`.
* **M2-S2d `leftInvPK_scale`**: for an `R`-unit `y_A`, a left inverse at `1` gives one at `y_A`
  (`scaleInvL`).
* **M2-S2e `leftInvPK_route_a`**: M2-S2b–d at `y_A = α`.

The determinant lemmas hold for any number of columns `N` (Laplace expansion along the first row is
multilinear in the rows whatever the shape).
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1

section OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ### Row scaling -/

open Risch.GC.K in
lemma sgetK_map_mul (c : K) (a : List K) (k : ℕ) : sgetK (a.map (· * c)) k = sgetK a k * c := by
  unfold sgetK
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[k]? <;> simp

open Risch.GC.K in
lemma sMulK_map_mul (N : ℕ) (c : K) (a b : List K) :
    sMulK N a (b.map (· * c)) = (sMulK N a b).map (c * ·) := by
  unfold sMulK
  rw [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, sgetK_map_mul, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  ring

/-- **M2-S2K (new).** Row `(i, j)` of the Taylor matrix over `K` is `y_A⁻ʲ` times its value at `1`. -/
theorem taylorRowK_scale (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) (ij : ℕ × ℕ) :
    Risch.GC.K.taylorRowK n f xA yA N ij =
      (Risch.GC.K.taylorRowK n f xA 1 N ij).map (yA⁻¹ ^ ij.2 * ·) := by
  unfold Risch.GC.K.taylorRowK
  simp only [inv_one, one_pow]
  rw [sMulK_map_mul, sMulK_map_mul, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply]
  ring

open Risch.GC.K in
/-- `detK` is multilinear in the rows: scaling row `r` by `c_r` scales it by `Π c_r`. -/
lemma detK_scaleRows : ∀ (M : List (List K)) (cs : List K), cs.length = M.length →
    detK (List.zipWith (fun c r => r.map (c * ·)) cs M) = cs.prod * detK M
  | [], [], _ => by simp [detK]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rs, c :: cs, h => by
    simp only [List.length_cons, add_left_inj] at h
    simp only [List.zipWith_cons_cons]
    rw [detK, detK, List.length_map, List.prod_cons]
    have hrec : ∀ j, ((List.zipWith (fun c r => r.map (c * ·)) cs rs).map fun row => row.eraseIdx j) =
        List.zipWith (fun c r => r.map (c * ·)) cs (rs.map fun row => row.eraseIdx j) := by
      intro j
      rw [List.map_zipWith, List.zipWith_map_right]
      congr 1
      funext c r
      exact List.eraseIdx_map _ _ _
    simp only [hrec]
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    rw [detK_scaleRows _ cs (by simpa using h)]
    have : sgetK (r.map (c * ·)) j = c * sgetK r j := by
      rw [show (fun x => c * x) = (fun x => x * c) from funext fun x => mul_comm c x, sgetK_map_mul,
        mul_comm]
    rw [this]
    ring

lemma prod_map_pow_snd (c : K) : ∀ l : List (ℕ × ℕ), (l.map fun ij => c ^ ij.2).prod = c ^ (l.map Prod.snd).sum
  | [] => by simp
  | a :: l => by simp [prod_map_pow_snd c l, pow_add]

/-- **M2-S2K′ (new).** So the determinant over `K` scales by `y_A^{−e}` (M2-S2 over `K`). -/
theorem detK_taylorMK_scale (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) :
    Risch.GC.K.detK (Risch.GC.K.taylorMK n f xA yA N) =
      yA⁻¹ ^ taylorExp n f.natDegree * Risch.GC.K.detK (Risch.GC.K.taylorMK n f xA 1 N) := by
  have hrows : Risch.GC.K.taylorMK n f xA yA N =
      List.zipWith (fun c r => r.map (c * ·)) ((holoIdx n f.natDegree).map fun ij => yA⁻¹ ^ ij.2)
        (Risch.GC.K.taylorMK n f xA 1 N) := by
    unfold Risch.GC.K.taylorMK
    rw [List.zipWith_map, List.zipWith_self]
    exact List.map_congr_left fun ij _ => taylorRowK_scale n f xA yA N ij
  rw [hrows, detK_scaleRows _ _ (by simp [Risch.GC.K.taylorMK]), taylorExp, prod_map_pow_snd]

/-! ### The base change of the Taylor matrix (M2-S2b) -/

open Risch.GC.K in
lemma sgetK_map_hom (φ : ℚ →+* K) (a : List ℚ) (k : ℕ) : sgetK (a.map φ) k = φ (sget a k) := by
  unfold sgetK sget
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[k]? <;> simp

open Risch.GC.K in
lemma sMulK_map_hom (φ : ℚ →+* K) (N : ℕ) (a b : List ℚ) :
    sMulK N (a.map φ) (b.map φ) = (sMul N a b).map φ := by
  unfold sMulK sMul
  rw [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, sgetK_map_hom, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp

lemma coeff_mapRingHom (φ : ℚ →+* K) (f : PQ) (i : ℕ) :
    (CPolynomial.mapRingHom φ f).coeff i = φ (f.coeff i) := by
  rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, CPolynomial.toPoly_mapRingHom,
    Polynomial.coeff_map]

lemma natDegree_mapRingHom (φ : ℚ →+* K) (f : PQ) :
    (CPolynomial.mapRingHom φ f).natDegree = f.natDegree := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_mapRingHom,
    Polynomial.natDegree_map_eq_of_injective φ.injective]

lemma eval_mapRingHom' (φ : ℚ →+* K) (f : PQ) (x : ℚ) :
    (CPolynomial.mapRingHom φ f).eval (φ x) = φ (f.eval x) := by
  rw [CPolynomial.eval_toPoly, CPolynomial.eval_toPoly, CPolynomial.toPoly_mapRingHom,
    Polynomial.eval_map, Polynomial.eval₂_at_apply]

open Risch.GC.K in
lemma shiftCK_map (φ : ℚ →+* K) (f : PQ) (a : ℚ) (N : ℕ) :
    shiftCK (CPolynomial.mapRingHom φ f) (φ a) N = (shiftC f a N).map φ := by
  unfold shiftCK shiftC
  rw [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, map_list_sum, List.map_map, natDegree_mapRingHom]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rw [coeff_mapRingHom, map_mul, map_mul, map_natCast, map_pow]
  · rw [map_zero]

open Risch.GC.K in
lemma powSerK_fold_map (φ : ℚ →+* K) (α : ℚ) (F : List ℚ) (N : ℕ) :
    ∀ (l : List ℕ) (s : List ℚ),
      l.foldl (fun s k =>
        if k + 1 < N then
          s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
            (φ α * ((i : K) + 1) - ((k : K) - i)) * sgetK (F.map φ) (i + 1) * sgetK s (k - i)).sum /
              ((k : K) + 1)]
        else s) (s.map φ) =
      (l.foldl (fun s k =>
        if k + 1 < N then
          s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
            (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)]
        else s) s).map φ
  | [], _ => rfl
  | k :: ks, s => by
    simp only [List.foldl_cons]
    rw [← powSerK_fold_map φ α F N ks]
    congr 1
    split_ifs
    · rw [List.map_append, List.map_singleton, map_div₀, map_list_sum, List.map_map]
      have hsum := congrArg List.sum (List.map_congr_left (l := List.range (k + 1))
        (f := fun i => (φ α * ((i : K) + 1) - ((k : K) - i)) * sgetK (F.map φ) (i + 1) *
          sgetK (s.map φ) (k - i))
        (g := ⇑φ ∘ fun i => (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i))
        fun i _ => by
          simp only [Function.comp_apply, sgetK_map_hom, map_mul, map_sub, map_add, map_natCast,
            map_one])
      rw [hsum, map_add, map_natCast, map_one]
    · rfl

open Risch.GC.K in
lemma powSerK_map (φ : ℚ →+* K) (α : ℚ) (F : List ℚ) (N : ℕ) :
    powSerK (φ α) (F.map φ) N = (powSer α F N).map φ := by
  unfold powSerK powSer
  have h1 : ([1] : List K) = ([1] : List ℚ).map φ := by simp
  rw [h1]
  exact powSerK_fold_map φ α F N _ _

lemma mapRingHom_pX_pow (φ : ℚ →+* K) (i : ℕ) :
    CPolynomial.mapRingHom φ (pX ^ i) = (pXK : Poly K) ^ i := by
  rw [map_pow]
  unfold pX pXK
  rw [CPolynomial.mapRingHom_X]

/-- **M2-S2b (new).** At a rational abscissa, `y_A = 1`, the Taylor matrix over `K` of the base
change of `f` is the ℚ matrix mapped into `K`. -/
theorem taylorMK_baseChange (n : ℕ) (f : PQ) (x₀ : ℚ) (N : ℕ) :
    Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (Rat.castHom K) f) (x₀ : K) 1 N =
      (taylorM n f x₀ 1 N).map (·.map (Rat.castHom K)) := by
  set φ := Rat.castHom K
  have hx : (x₀ : K) = φ x₀ := rfl
  unfold Risch.GC.K.taylorMK taylorM
  rw [natDegree_mapRingHom, List.map_map]
  refine List.map_congr_left fun ij _ => ?_
  unfold Risch.GC.K.taylorRowK taylorRow
  simp only [Function.comp_apply, inv_one, one_pow, mul_one]
  rw [hx, eval_mapRingHom', shiftCK_map, ← mapRingHom_pX_pow φ, shiftCK_map, List.map_map,
    List.map_id']
  have hF : (shiftC f x₀ N).map ((· / φ (f.eval x₀)) ∘ φ) =
      ((shiftC f x₀ N).map (· / f.eval x₀)).map φ := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => by simp [map_div₀]
  have hα : (-(ij.2 : K) / n) = φ (-(ij.2 : ℚ) / n) := by simp [φ]
  rw [hF, hα, powSerK_map, List.map_id', sMulK_map_hom]

end OverK

/-- **M2-S2 (new; row scaling).** Row `(i, j)` of the Taylor matrix carries the factor `y_A⁻ʲ`
(G5-D4), and `detQ` is multilinear in rows: the determinant at `y_A` is `y_A^{−e}` times its value
at `1`, for every `K` (so for `y_A` a lift in `ℤ_p` of `y` with `yⁿ = T(x₀)`, `Ŵ(x₀) ≠ 0` decides
"non-Weierstrass" for every point over `x₀`). -/
theorem detQ_taylorM_scale (n : ℕ) (f : PQ) (x₀ yA : ℚ) (K : ℕ) :
    detQ (taylorM n f x₀ yA K) = yA⁻¹ ^ taylorExp n f.natDegree * detQ (taylorM n f x₀ 1 K) := by
  have h := detK_taylorMK_scale n f x₀ yA K
  rwa [Risch.K0.G5C.detK_eq, Risch.K0.G5C.detK_eq, Risch.K0.G5C.taylorMK_eq,
    Risch.K0.G5C.taylorMK_eq] at h

section OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ### The left inverses mod a degree-1 prime (M2-S2c–e) -/

lemma pIntK_ratCast (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ) (q : ℚ) (h : pInt R.p q = true) : Risch.GC.K.pIntK R (q : K) = true :=
  Risch.G5.K.pInt_of_normσ R hR _ (by rw [map_ratCast]; exact norm_rat_le_one_of_pInt q h)

lemma pZeroK_ratCast (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ) (q : ℚ) (h : pZero R.p q = true) : Risch.GC.K.pZeroK R (q : K) = true :=
  Risch.G5.K.pZero_of_normσ R hR _ (by rw [map_ratCast]; exact norm_rat_lt_one_of_pZero q h)

/-- **M2-S2c (new; the mod-`p` bridge).** At a degree-1 prime `R` of `K` above `p` (realized by
`σ : K →+* ℚ_p`), ℚ's left inverses mod `p` are left inverses mod `R`. -/
theorem leftInvPK_of_leftInvP (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (L M : List (List ℚ)) (N : ℕ) (h : leftInvP R.p L M N = true) :
    Risch.GC.K.leftInvPK R (L.map (·.map (Rat.castHom K))) (M.map (·.map (Rat.castHom K))) N = true := by
  set φ := Rat.castHom K
  unfold leftInvP at h
  unfold Risch.GC.K.leftInvPK
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨⟨⟨hlen, hL⟩, hM⟩, hprod⟩ := h
  refine ⟨⟨⟨by simpa using hlen, ?_⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hl, hi⟩ := hL r0 hr0
    refine ⟨by simpa using hl, fun x hx => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact pIntK_ratCast R hR q (hi q hq)
  · intro r hr x hx
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact pIntK_ratCast R hR q (hM r0 hr0 q hq)
  · intro a ha b hb
    have hrow : (L.map (·.map φ)).getD a [] = (L.getD a []).map φ := by
      rw [← List.map_nil (f := φ), List.getD_map]
    have heq : ((((L.map (·.map φ)).getD a []).zip (M.map (·.map φ))).map fun lr =>
        lr.1 * Risch.GC.K.sgetK lr.2 b).sum - (if a = b then 1 else 0) =
        ((((((L.getD a []).zip M).map fun lr => lr.1 * sget lr.2 b).sum -
          if a = b then 1 else 0 : ℚ)) : K) := by
      rw [hrow, List.zip_map, List.map_map]
      push_cast [Rat.cast_list_sum, List.map_map]
      congr 2
      · refine List.map_congr_left fun lr _ => ?_
        simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, φ,
          Rat.coe_castHom, Rat.cast_mul]
        rw [← Rat.coe_castHom, sgetK_map_hom]
      · split_ifs <;> simp
    rw [heq]
    exact pZeroK_ratCast R hR _ (hprod a ha b hb)

lemma norm_sigma_eq_one (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ) {u : K} (hu : Risch.GC.K.pUnitK R u = true) : ‖σ u‖ = 1 := by
  simp only [Risch.GC.K.pUnitK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
  have h1 : ‖σ u‖ ≤ 1 := (hR.isInt_iff u).1 hu.1
  have h2 := hR.res_eq u h1
  rw [← h2] at hu
  have : ¬ ‖(⟨σ u, h1⟩ : ℤ_[R.p])‖ < 1 := fun h => hu.2 (hs_norm_lt_one_iff.1 h)
  exact le_antisymm h1 (not_lt.1 this)

lemma pIntK_of_norm_le (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ) {u : K} (h : ‖σ u‖ ≤ 1) : Risch.GC.K.pIntK R u = true :=
  Risch.G5.K.pInt_of_normσ R hR u h

lemma norm_sigma_le_of_pIntK (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ) {u : K} (h : Risch.GC.K.pIntK R u = true) : ‖σ u‖ ≤ 1 :=
  (hR.isInt_iff u).1 h

lemma mem_zipWith_scale {yA : K} {x : K} :
    ∀ (row : List K) (H : List (ℕ × ℕ)), x ∈ List.zipWith (fun c ij => c * yA ^ ij.2) row H →
      ∃ c ∈ row, ∃ j : ℕ, x = c * yA ^ j
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: row, ij :: H, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨c, List.mem_cons_self .., ij.2, rfl⟩
    · obtain ⟨c', hc', j, rfl⟩ := mem_zipWith_scale row H h
      exact ⟨c', List.mem_cons_of_mem _ hc', j, rfl⟩

/-- The scaled product: the `y_A`-factors cancel term by term. -/
lemma scaled_prod_sum {yA : K} (hy : yA ≠ 0) (g : ℕ × ℕ → List K) (b : ℕ) :
    ∀ (row : List K) (H : List (ℕ × ℕ)),
    (((List.zipWith (fun c ij => c * yA ^ ij.2) row H).zip
        (H.map fun ij => (g ij).map (yA⁻¹ ^ ij.2 * ·))).map fun lr =>
          lr.1 * Risch.GC.K.sgetK lr.2 b).sum =
      ((row.zip (H.map g)).map fun lr => lr.1 * Risch.GC.K.sgetK lr.2 b).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: row, ij :: H => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons, List.sum_cons]
    rw [scaled_prod_sum hy g b row H]
    congr 1
    have : (g ij).map (yA⁻¹ ^ ij.2 * ·) = (g ij).map (· * yA⁻¹ ^ ij.2) := by
      congr 1; funext x; ring
    rw [this, sgetK_map_mul]
    have hc : yA ^ ij.2 * yA⁻¹ ^ ij.2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
    linear_combination (c * Risch.GC.K.sgetK (g ij) b) * hc

/-- **M2-S2d (new; unit row scaling mod `R`).** For an `R`-unit `y_A`, a left inverse at `1` gives
one at `y_A` (`scaleInvL`). -/
theorem leftInvPK_scale (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) (L : List (List K))
    (hu : Risch.GC.K.pUnitK R yA = true)
    (h : Risch.GC.K.leftInvPK R L (Risch.GC.K.taylorMK n f xA 1 N) N = true) :
    Risch.GC.K.leftInvPK R (scaleInvL n f.natDegree yA L) (Risch.GC.K.taylorMK n f xA yA N) N = true := by
  have hn1 : ‖σ yA‖ = 1 := norm_sigma_eq_one R hR hu
  have hy : yA ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at hn1; exact zero_ne_one hn1
  have hninv : ‖σ yA⁻¹‖ = 1 := by rw [map_inv₀, norm_inv, hn1, inv_one]
  set H := holoIdx n f.natDegree
  set row1 := Risch.GC.K.taylorRowK n f xA 1 N
  have hM1 : Risch.GC.K.taylorMK n f xA 1 N = H.map row1 := rfl
  have hM : Risch.GC.K.taylorMK n f xA yA N = H.map fun ij => (row1 ij).map (yA⁻¹ ^ ij.2 * ·) := by
    unfold Risch.GC.K.taylorMK
    exact List.map_congr_left fun ij _ => taylorRowK_scale n f xA yA N ij
  rw [hM1] at h
  rw [hM]
  unfold scaleInvL
  unfold Risch.GC.K.leftInvPK at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.length_map] at h ⊢
  obtain ⟨⟨⟨hlen, hL⟩, hMi⟩, hprod⟩ := h
  refine ⟨⟨⟨hlen, ?_⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hl, hi⟩ := hL r0 hr0
    refine ⟨by rw [List.length_zipWith, hl]; simp [H], fun x hx => ?_⟩
    obtain ⟨c, hc, j, rfl⟩ := mem_zipWith_scale _ _ hx
    refine pIntK_of_norm_le R hR ?_
    rw [map_mul, map_pow, norm_mul, norm_pow, hn1, one_pow, mul_one]
    exact norm_sigma_le_of_pIntK R hR (hi c hc)
  · intro r hr x hx
    obtain ⟨ij, hij, rfl⟩ := List.mem_map.1 hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    refine pIntK_of_norm_le R hR ?_
    rw [map_mul, map_pow, norm_mul, norm_pow, hninv, one_pow, one_mul]
    exact norm_sigma_le_of_pIntK R hR (hMi _ (List.mem_map.2 ⟨ij, hij, rfl⟩) m hm)
  · intro a ha b hb
    have hrow : (L.map fun row => List.zipWith (fun c ij => c * yA ^ ij.2) row H).getD a [] =
        List.zipWith (fun c ij => c * yA ^ ij.2) (L.getD a []) H := by
      rw [← List.getD_map (d := []) (f := fun row => List.zipWith (fun c ij => c * yA ^ ij.2) row H)]
      simp
    rw [hrow, scaled_prod_sum hy row1 b]
    exact hprod a ha b hb

/-- **M2-S2e (new; step a3's hypothesis).** M1-S12ᵃ's ℚ hypothesis `hL` gives the `K`-side one at
`A = (x₀, α)`, `α` an `R`-unit with `αⁿ = T(x₀)` (M2-S2b, M2-S2c, M2-S2d). -/
theorem leftInvPK_route_a (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (n : ℕ) (f : PQ) (x₀ : ℤ) (α : K) (hu : Risch.GC.K.pUnitK R α = true)
    (d : ℕ) (hL : ∃ L, leftInvP R.p L (taylorM n f x₀ 1 d) d = true) :
    ∃ L, Risch.GC.K.leftInvPK R L
      (Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (Rat.castHom K) f) ((x₀ : ℚ) : K) α d) d = true := by
  obtain ⟨L, hL⟩ := hL
  have h1 := leftInvPK_of_leftInvP R σ hR L _ d hL
  rw [← taylorMK_baseChange] at h1
  exact ⟨_, leftInvPK_scale R σ hR n _ _ α d _ hu h1⟩

end OverK

end Risch.AlgC.M2

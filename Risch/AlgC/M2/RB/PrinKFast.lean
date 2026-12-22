import Risch.AlgC.M2.RB.PrinKDefs

/-!
# ADR 0065 C7a speed-up: `prinOfK`'s condition columns with each place's `y`-powers expanded once (`@[csimp]`)

Compiled code only (the lead, 2026-12-20; known debt `2026-12-19-c7a-pseudoelliptic-time`). The signed
body M2-D16 `prinOfK` (ADR 0058 part B) builds its matrix one column per unknown, `condAllK` on each
monomial, and each call expands, at every listed place, the series `yser^i` (`i < n`) inside
`PlaceWK.elemSeries`. Those powers do not depend on the element, so `prinOfKF` expands them once per
place (`supPre`) and reuses them for the zero row count and for every column. `prinOfK_eq_F` proves
`prinOfK = prinOfKF`, so the signed definition, its statements and its proofs are unchanged; the
`@[csimp]` changes only the compiled code of definitions compiled after this file is imported.
-/

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Risch.Linear

section Fast

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- The truncation `T` of `condVecK` at the place `w`. -/
def placeT (w : Risch.GC.K.PlaceWK K W) : ℕ := max (w.M + 1) (w.ys.length + 1)

/-- The `y`-series powers `yser^i`, `i < n`, at `w`, truncated at `T` (as `elemSeries`'s `ypow i`). -/
def ypowsK (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (T : ℕ) : List (List (Poly K)) :=
  let yser := (List.range T).map (lget w.ys)
  (List.range C.n).map fun i => (List.range i).foldl (fun p _ => Risch.GC.smul' w.μ T p yser) [1]

/-- `elemSeries`'s numerator series, with the `y`-powers given. -/
def numSerP (C : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (T : ℕ)
    (yp : List (List (Poly K))) (u : List (Poly K)) : List (Poly K) :=
  let n := C.n
  let xs := w.xs T
  let numPoly : List (Poly K) := (List.range n).foldl (fun acc j =>
    ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []
  (List.range n).foldl (fun acc i =>
    Risch.GC.sadd T acc (Risch.GC.smul' w.μ T (Risch.GC.sevalQ w.μ T (lget numPoly i) xs) (yp.getD i []))) []

omit [Inhabited W] in
theorem elemSeries_fst_eq (C : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (T : ℕ)
    (u : List (Poly K)) : (w.elemSeries C B T u).1 = numSerP C B w T (ypowsK C w T) u := by
  simp only [Risch.GC.K.PlaceWK.elemSeries, numSerP, ypowsK]
  refine List.foldl_ext _ _ _ fun acc i hi => ?_
  rw [List.mem_range] at hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

/-- `condVecK` with the `y`-powers given. -/
def condVecKP (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (yp : List (List (Poly K))) (t : ℕ)
    (u : List (Poly K)) : List K :=
  let num := numSerP C (powBK C.n) w (placeT w) yp u
  (List.range t).flatMap fun k => resCoords w.μ (lget num k)

omit [Inhabited W] in
theorem condVecK_eq (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (u : List (Poly K)) :
    condVecK C w t u = condVecKP C w (ypowsK C w (placeT w)) t u := by
  simp only [condVecK, condVecKP, placeT, elemSeries_fst_eq]

/-- Every listed place's `y`-powers, aligned with `s.fins` and their places. -/
def supPre (C : Curve K) (s : Risch.GC.K.WSuppK K W) : List (List (List (List (Poly K)))) :=
  s.fins.map fun fw => fw.places.map fun w => ypowsK C w (placeT w)

/-- `condAllK` with the places' `y`-powers given (`pre` aligned with `s.fins`). -/
def condAllKP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K)))))
    (mD : Mults) (u : List (Poly K)) : List K :=
  ((s.fins.zip pre).zip mD.fin).flatMap fun fd =>
    ((fd.1.1.places.zip fd.1.2).zip fd.2).flatMap fun wd =>
      condVecKP C wd.1.1 wd.1.2 ((((clearExpK fd.1.1 fd.2 * wd.1.1.e : ℕ) : ℤ) + wd.2).toNat) u

/-- Zipping a list with its own image, then with a third list. -/
theorem flatMap_zip_map {α β γ δ : Type} (l : List α) (g : α → γ) (ms : List β)
    (F : α → γ → β → List δ) :
    ((l.zip (l.map g)).zip ms).flatMap (fun p => F p.1.1 p.1.2 p.2) =
      (l.zip ms).flatMap (fun p => F p.1 (g p.1) p.2) := by
  induction l generalizing ms with
  | nil => simp
  | cons a l ih =>
    cases ms with
    | nil => simp
    | cons b ms => simp [List.flatMap_cons, ih]

omit [Inhabited W] in
theorem condAllK_eq (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) (u : List (Poly K)) :
    condAllK C s mD u = condAllKP C s (supPre C s) mD u := by
  simp only [condAllK, condAllKP, supPre]
  rw [flatMap_zip_map s.fins (fun fw => fw.places.map fun w => ypowsK C w (placeT w)) mD.fin
    (fun f p d => ((f.places.zip p).zip d).flatMap fun wd =>
      condVecKP C wd.1.1 wd.1.2 ((((clearExpK f d * wd.1.1.e : ℕ) : ℤ) + wd.2).toNat) u)]
  refine List.flatMap_congr fun fd _ => ?_
  rw [flatMap_zip_map fd.1.places (fun w => ypowsK C w (placeT w)) fd.2
    (fun w p e => condVecKP C w p ((((clearExpK fd.1 fd.2 * w.e : ℕ) : ℤ) + e).toNat) u)]
  refine List.flatMap_congr fun wd _ => ?_
  rw [condVecK_eq]

end Fast

/-! ## Monomial columns from shared series (C7a speed-up c1, ADR 0065 §29.20)

A column of `prinOfK`'s matrix is `condAllKP` on a monomial `xʲ yⁱ`. Over `powBK`, its numerator series at a place is
the single product of `xʲ`'s series and `yⁱ`'s (`lget_numSerP_mono`: the other entries are zero), and `xʲ`'s series
is Horner's step repeated (`sevalQ_X_pow`), so each place's `x`-powers are built once per call (`xpowsK`, one step
each) and every column costs one series product per place (`condMonoK_eq`). -/

section Mono

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-- One Horner step of `sevalQ` with coefficient `c`. -/
def hornerStep (μ : Poly K) (T : ℕ) (xs : List (Poly K)) (c : K) (acc : List (Poly K)) : List (Poly K) :=
  Risch.GC.sadd T (Risch.GC.smul' μ T acc xs) [pCK c]

/-- **Lemma A.** Horner's evaluation of `xʲ` is the step with coefficient `0` repeated `j` times after the
step with coefficient `1`. -/
theorem sevalQ_X_pow (μ : Poly K) (T : ℕ) (xs : List (Poly K)) (j : ℕ) :
    Risch.GC.sevalQ μ T (pXK ^ j) xs = (hornerStep μ T xs 0)^[j] (hornerStep μ T xs 1 []) := by
  have hdeg : (pXK ^ j : Poly K).natDegree = j := by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly,
      Polynomial.natDegree_X_pow]
  have hco : ∀ i, (pXK ^ j : Poly K).coeff i = if i = j then 1 else 0 := by
    intro i
    rw [CPolynomial.coeff_toPoly, CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly, Polynomial.coeff_X_pow]
  have key : ∀ (l : List ℕ), (∀ i ∈ l, i < j) → ∀ acc,
      l.foldl (fun acc i => Risch.GC.sadd T (Risch.GC.smul' μ T acc xs) [pCK ((pXK ^ j : Poly K).coeff i)]) acc
        = (hornerStep μ T xs 0)^[l.length] acc := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a l ih =>
      intro hl acc
      have hne : a ≠ j := Nat.ne_of_lt (hl a List.mem_cons_self)
      rw [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      simp only [hco a, hne, ↓reduceIte]
      exact ih (fun i hi => hl i (List.mem_cons_of_mem a hi)) _
  unfold Risch.GC.sevalQ
  rw [hdeg, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.foldl_cons]
  simp only [hco j, ↓reduceIte]
  rw [key _ (fun i hi => List.mem_range.mp (List.mem_reverse.mp hi)), List.length_reverse, List.length_range]
  rfl

/-- `xⁱ`'s series at `w`, `i < L`, truncated at `T`: each from the previous by one Horner step. -/
def xpowsK (w : Risch.GC.K.PlaceWK K W) (T L : ℕ) : List (List (Poly K)) :=
  List.iterate (hornerStep w.μ T (w.xs T) 0) (hornerStep w.μ T (w.xs T) 1 []) L

/-- `xʲ`'s series from `xp` (the place's `xpowsK`), or by Horner past its end. A `match`, not `List.getD`: compiled,
`getD`'s default argument is evaluated before the call, which would run Horner on every column. -/
def xpowAt (w : Risch.GC.K.PlaceWK K W) (T : ℕ) (xp : List (List (Poly K))) (j : ℕ) : List (Poly K) :=
  match xp[j]? with
  | some v => v
  | none => Risch.GC.sevalQ w.μ T (pXK ^ j) (w.xs T)

theorem xpowAt_xpowsK (w : Risch.GC.K.PlaceWK K W) (T L j : ℕ) :
    xpowAt w T (xpowsK w T L) j = Risch.GC.sevalQ w.μ T (pXK ^ j) (w.xs T) := by
  unfold xpowAt xpowsK
  by_cases h : j < L
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_iterate, sevalQ_X_pow]
  · rw [List.getElem?_eq_none (by simpa using h)]

theorem lget_sadd (T : ℕ) (u v : List (Poly K)) (k : ℕ) :
    lget (Risch.GC.sadd T u v) k = if k < T then lget u k + lget v k else 0 := by
  unfold Risch.GC.sadd
  conv_lhs => unfold lget
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp [lget, List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem nred_zero (μ : Poly K) : nred μ 0 = 0 := by
  apply CPolynomial.toPoly_injective
  rw [nred]
  show (CPolynomial.mod 0 μ).toPoly = _
  rw [CPolynomial.mod_toPoly_eq_smul_mod, CPolynomial.toPoly_zero, EuclideanDomain.zero_mod, smul_zero]

theorem lget_smul'_of_ge (μ : Poly K) (T : ℕ) (u v : List (Poly K)) (k : ℕ) (hk : T ≤ k) :
    lget (Risch.GC.smul' μ T u v) k = 0 := by
  unfold Risch.GC.smul' lget
  rw [List.getD_eq_default _ _ (by simpa using hk)]

theorem lget_smul'_of_zero (μ : Poly K) (T : ℕ) (u v : List (Poly K)) (hu : ∀ i, lget u i = 0) (k : ℕ) :
    lget (Risch.GC.smul' μ T u v) k = 0 := by
  by_cases hk : k < T
  · unfold Risch.GC.smul'
    conv_lhs => unfold lget
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    have hu' : ∀ i : ℕ, u[i]?.getD 0 = 0 := fun i => by simpa [lget, List.getD_eq_getElem?_getD] using hu i
    simp [hu', nred_zero]
  · exact lget_smul'_of_ge μ T u v k (Nat.le_of_not_lt hk)

theorem lget_sevalQ_zero (μ : Poly K) (T : ℕ) (xs : List (Poly K)) (k : ℕ) :
    lget (Risch.GC.sevalQ μ T 0 xs) k = 0 := by
  unfold Risch.GC.sevalQ
  rw [CPolynomial.natDegree_zero]
  simp only [zero_add, List.range_one, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
    CPolynomial.coeff_zero, pCK, CPolynomial.C_zero, lget_sadd]
  split_ifs
  · rw [lget_smul'_of_zero μ T [] xs (fun i => rfl)]
    cases k <;> simp [lget]
  · rfl


theorem lget_laddC (u v : List (Poly K)) (k : ℕ) : lget (ladd u v) k = lget u k + lget v k := by
  simp only [ladd, lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : k < max u.length v.length
  · simp [List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (show u.length ≤ k by omega),
      List.getElem?_eq_none (show v.length ≤ k by omega)]
    simp

theorem lget_lscaleC (a : Poly K) (u : List (Poly K)) (k : ℕ) : lget (lscale a u) k = a * lget u k := by
  unfold lscale lget
  by_cases h : k < u.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]; simp

theorem denExcept_powBK (n j : ℕ) : denExcept (powBK (K := K) n) n j = 1 := by
  unfold denExcept
  have : ∀ (l : List ℕ), (∀ k ∈ l, k < n) → ∀ a : Poly K,
      l.foldl (fun a k => a * lget (powBK (K := K) n).den k) a = a := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons b l ih =>
      intro hl a
      rw [List.foldl_cons]
      have hb : lget (powBK (K := K) n).den b = 1 := by
        simp [powBK, lget, hl b List.mem_cons_self]
      rw [hb, mul_one]
      exact ih (fun k hk => hl k (List.mem_cons_of_mem b hk)) a
  exact this _ (fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1) 1

/-- `numSerP`'s numerator polynomial over `powBK`: its `k`-th entry is `u`'s, for `k < n`. -/
theorem lget_numPoly_powBK (n : ℕ) (u : List (Poly K)) (k : ℕ) (hk : k < n) :
    lget ((List.range n).foldl (fun acc j =>
      ladd acc (lscale (lget u j * denExcept (powBK (K := K) n) n j) ((powBK (K := K) n).num.getD j []))) []) k
      = lget u k := by
  have : ∀ m, m ≤ n → lget ((List.range m).foldl (fun acc j =>
      ladd acc (lscale (lget u j * denExcept (powBK (K := K) n) n j) ((powBK (K := K) n).num.getD j []))) []) k
      = if k < m then lget u k else 0 := by
    intro m
    induction m with
    | zero => intro; simp [lget]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lget_laddC, lget_lscaleC,
        ih (by omega), denExcept_powBK, mul_one]
      have hrow : lget ((powBK (K := K) n).num.getD m []) k = if m = k then 1 else 0 := by
        simp [powBK, lget, List.getElem?_range (show m < n by omega), List.getElem?_range hk]
      rw [hrow]
      by_cases h : m = k
      · subst h; simp
      · have : (k < m + 1) = (k < m) := by apply propext; omega
        simp [h, this]
  rw [this n le_rfl]; simp [hk]

/-- `monoUK`'s entries. -/
theorem lget_monoUKC (n i j k : ℕ) (hk : k < n) :
    lget (monoUK (K := K) n i j) k = if k = i then pXK ^ j else 0 := by
  simp [monoUK, lget, List.getElem?_range hk]

/-- **A monomial column's numerator series** is the one product `xʲ`'s series times `yⁱ`'s (entrywise). -/
theorem lget_numSerP_mono (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (T : ℕ) (yp : List (List (Poly K)))
    (i j : ℕ) (hi : i < C.n) (k : ℕ) :
    lget (numSerP C (powBK C.n) w T yp (monoUK C.n i j)) k =
      lget (Risch.GC.smul' w.μ T (Risch.GC.sevalQ w.μ T (pXK ^ j) (w.xs T)) (yp.getD i [])) k := by
  unfold numSerP
  simp only
  rw [List.foldl_ext _ (fun acc i' => Risch.GC.sadd T acc (Risch.GC.smul' w.μ T
      (Risch.GC.sevalQ w.μ T (if i' = i then pXK ^ j else 0) (w.xs T)) (yp.getD i' []))) _ (fun acc i' hi' => by
        rw [lget_numPoly_powBK C.n _ i' (List.mem_range.mp hi'), lget_monoUKC C.n i j i' (List.mem_range.mp hi')])]
  have : ∀ m, m ≤ C.n → lget ((List.range m).foldl (fun acc i' => Risch.GC.sadd T acc (Risch.GC.smul' w.μ T
      (Risch.GC.sevalQ w.μ T (if i' = i then pXK ^ j else 0) (w.xs T)) (yp.getD i' []))) []) k =
      if k < T ∧ i < m then
        lget (Risch.GC.smul' w.μ T (Risch.GC.sevalQ w.μ T (pXK ^ j) (w.xs T)) (yp.getD i [])) k else 0 := by
    intro m
    induction m with
    | zero => intro; simp [lget]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lget_sadd, ih (by omega)]
      by_cases hmi : m = i
      · subst hmi
        by_cases hkT : k < T <;> simp [hkT]
      · simp only [hmi, ↓reduceIte]
        rw [lget_smul'_of_zero _ _ _ _ (lget_sevalQ_zero _ _ _)]
        have : (i < m + 1) = (i < m) := by apply propext; omega
        by_cases hkT : k < T <;> simp [hkT, this]
  rw [this C.n le_rfl]
  by_cases hkT : k < T
  · simp [hkT, hi]
  · simp [hkT, lget_smul'_of_ge _ _ _ _ k (Nat.le_of_not_lt hkT)]

/-- `condVecKP` on a monomial: `xʲ`'s series read from `xp` (the place's `xpowsK`). -/
def monoCol (w : Risch.GC.K.PlaceWK K W) (yp xp : List (List (Poly K))) (t i j : ℕ) : List K :=
  let T := placeT w
  let num := Risch.GC.smul' w.μ T (xpowAt w T xp j) (yp.getD i [])
  (List.range t).flatMap fun k => resCoords w.μ (lget num k)

theorem condVecKP_mono (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (yp : List (List (Poly K))) (L t i j : ℕ)
    (hi : i < C.n) :
    condVecKP C w yp t (monoUK C.n i j) = monoCol w yp (xpowsK w (placeT w) L) t i j := by
  unfold condVecKP monoCol
  simp only [xpowAt_xpowsK]
  refine List.flatMap_congr fun k _ => ?_
  rw [lget_numSerP_mono C w _ yp i j hi k]

/-- Zipping three lists, either way round, under a `flatMap`. -/
theorem flatMap_zip_assoc {α β γ δ : Type} (a : List α) (b : List β) (c : List γ) (G : α → β → γ → List δ) :
    ((a.zip b).zip c).flatMap (fun p => G p.1.1 p.1.2 p.2) = (a.zip (b.zip c)).flatMap (fun p => G p.1 p.2.1 p.2.2) := by
  induction a generalizing b c with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      cases c with
      | nil => simp
      | cons z c => simp [List.flatMap_cons, ih]

/-- Every listed place's `xⁱ`-series, `i < L` (aligned with `s.fins` and their places). -/
def supPreX (s : Risch.GC.K.WSuppK K W) (L : ℕ) : List (List (List (List (Poly K)))) :=
  s.fins.map fun fw => fw.places.map fun w => xpowsK w (placeT w) L

/-- `condAllKP` on the monomial `xʲ yⁱ`, from the places' `y`-powers `pre` and `x`-powers `preX`. -/
def condAllKX (s : Risch.GC.K.WSuppK K W) (pre preX : List (List (List (List (Poly K))))) (mD : Mults)
    (i j : ℕ) : List K :=
  ((s.fins.zip preX).zip (pre.zip mD.fin)).flatMap fun p =>
    ((p.1.1.places.zip p.1.2).zip (p.2.1.zip p.2.2)).flatMap fun q =>
      monoCol q.1.1 q.2.1 q.1.2 ((((clearExpK p.1.1 p.2.2 * q.1.1.e : ℕ) : ℤ) + q.2.2).toNat) i j

theorem condAllKX_eq (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K)))))
    (mD : Mults) (L i j : ℕ) (hi : i < C.n) :
    condAllKX s pre (supPreX s L) mD i j = condAllKP C s pre mD (monoUK C.n i j) := by
  unfold condAllKX supPreX condAllKP
  rw [flatMap_zip_map s.fins (fun fw => fw.places.map fun w => xpowsK w (placeT w) L) (pre.zip mD.fin)
    (fun f x pd => ((f.places.zip x).zip (pd.1.zip pd.2)).flatMap fun q =>
      monoCol q.1.1 q.2.1 q.1.2 ((((clearExpK f pd.2 * q.1.1.e : ℕ) : ℤ) + q.2.2).toNat) i j),
    flatMap_zip_assoc s.fins pre mD.fin (fun f yp d => ((f.places.zip yp).zip d).flatMap fun wd =>
      condVecKP C wd.1.1 wd.1.2 ((((clearExpK f d * wd.1.1.e : ℕ) : ℤ) + wd.2).toNat) (monoUK C.n i j))]
  refine List.flatMap_congr fun p _ => ?_
  rw [flatMap_zip_map p.1.places (fun w => xpowsK w (placeT w) L) (p.2.1.zip p.2.2)
    (fun w x yd => monoCol w yd.1 x ((((clearExpK p.1 p.2.2 * w.e : ℕ) : ℤ) + yd.2).toNat) i j),
    flatMap_zip_assoc p.1.places p.2.1 p.2.2 (fun w yp d =>
      condVecKP C w yp ((((clearExpK p.1 p.2.2 * w.e : ℕ) : ℤ) + d).toNat) (monoUK C.n i j))]
  refine List.flatMap_congr fun q _ => ?_
  rw [condVecKP_mono C q.1 q.2.1 L _ i j hi]

/-- A monomial column: `condAllKX` for `i < n` (always, at the call sites), else `condAllKP`. -/
def condMonoK (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre preX : List (List (List (List (Poly K)))))
    (mD : Mults) (i j : ℕ) : List K :=
  if i < C.n then condAllKX s pre preX mD i j else condAllKP C s pre mD (monoUK C.n i j)

theorem condMonoK_eq (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K)))))
    (mD : Mults) (L i j : ℕ) :
    condMonoK C s pre (supPreX s L) mD i j = condAllKP C s pre mD (monoUK C.n i j) := by
  unfold condMonoK
  split_ifs with hi
  · exact condAllKX_eq C s pre mD L i j hi
  · rfl

/-- The `x`-power count for the unknowns `us`: `1 +` the largest `j`. -/
def xLen (us : List (ℕ × ℕ)) : ℕ := (us.map (·.2)).foldl max 0 + 1

end Mono

section MonoC2

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-! ## `checkPrinRest`'s finite orders from the shared `y`-powers (C7a speed-up c2, ADR 0065 §29.20)

`checkPrinRest`'s `ordFin` reads the element's numerator series at each finite place through `elemSeries`, which
expands the place's `y`-powers again; `checkPrinRestP` reads them from `pre` (`checkPrinRest_eq_P`, at
`pre = supPre C s`, the only `pre` the callers pass). -/

/-- `ordFin` over `powBK`, with the place's `y`-powers `yp` given (`ypowsK C w (placeT w)`). -/
def ordFinP (C : Curve K) (δ : Poly K) (w : Risch.GC.K.PlaceWK K W) (yp : List (List (Poly K)))
    (u : List (Poly K)) : Option ℤ :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let oD := sord w.μ T (Risch.GC.sevalQ w.μ T (denExcept (powBK C.n) C.n C.n) (w.xs T))
  let oδ := sord w.μ T (Risch.GC.sevalQ w.μ T δ (w.xs T))
  let lo : ℤ := (oD + oδ : ℕ) - 0
  let num := numSerP C (powBK C.n) w T yp u
  let k := sord w.μ N num
  if (oD < T && oδ < T && lo + w.e ≤ N) && k < N then some ((k : ℤ) - lo) else none

theorem ordFin_eq_P (C : Curve K) (δ : Poly K) (w : Risch.GC.K.PlaceWK K W) (u : List (Poly K)) :
    Risch.GC.K.ordFin C (powBK C.n) δ w u = ordFinP C δ w (ypowsK C w (placeT w)) u := by
  simp only [Risch.GC.K.ordFin, Risch.GC.K.finBand, ordFinP, placeT, elemSeries_fst_eq]
  rfl

/-- `all` over a list zipped with its own image, then with a third list. -/
theorem all_zip_map {α β γ : Type} (l : List α) (g : α → γ) (ms : List β) (F : α → γ → β → Bool) :
    ((l.zip (l.map g)).zip ms).all (fun p => F p.1.1 p.1.2 p.2) = (l.zip ms).all (fun p => F p.1 (g p.1) p.2) := by
  induction l generalizing ms with
  | nil => simp
  | cons a l ih =>
    cases ms with
    | nil => simp
    | cons b ms => simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih]

/-- Zipping three lists, either way round, under `all`. -/
theorem all_zip_assoc {α β γ : Type} (a : List α) (b : List β) (c : List γ) (G : α → β → γ → Bool) :
    ((a.zip b).zip c).all (fun p => G p.1.1 p.1.2 p.2) = (a.zip (b.zip c)).all (fun p => G p.1 p.2.1 p.2.2) := by
  induction a generalizing b c with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      cases c with
      | nil => simp
      | cons z c => simp only [List.zip_cons_cons, List.all_cons, ih]

/-- `checkPrinRest` over `powBK`, with the places' `y`-powers `pre` given (aligned with `s.fins`). -/
def checkPrinRestP (C : Curve K) (mc : MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (pre : List (List (List (List (Poly K))))) (mD mE : Mults) (pc : Risch.GC.PCert K) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  Risch.GC.K.checkMults s mD && Risch.GC.K.checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip pre).zip (mD.fin.zip mE.fin)).all fun p =>
    ((p.1.1.places.zip p.1.2).zip (p.2.1.zip p.2.2)).all fun q =>
      ordFinP C δ q.1.1 q.1.2 pc.u == some (q.2.1 - q.2.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      Risch.GC.K.ordInf C (powBK C.n) δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

theorem checkPrinRest_eq_P (C : Curve K) (mc : MaxCert K) (s : Risch.GC.K.WSuppK K W) (mD mE : Mults)
    (pc : Risch.GC.PCert K) :
    Risch.GC.K.checkPrinRest C (powBK C.n) mc s mD mE pc = checkPrinRestP C mc s (supPre C s) mD mE pc := by
  simp only [Risch.GC.K.checkPrinRest, checkPrinRestP, supPre]
  congr 2
  rw [all_zip_map s.fins (fun fw => fw.places.map fun w => ypowsK C w (placeT w)) (mD.fin.zip mE.fin)
      (fun f yp de => ((f.places.zip yp).zip (de.1.zip de.2)).all fun q =>
        ordFinP C (piPow (s.fins.map (·.π)) pc.aexp) q.1.1 q.1.2 pc.u == some (q.2.1 - q.2.2)),
    all_zip_assoc s.fins mD.fin mE.fin (fun f d e => ((f.places.zip d).zip e).all fun wde =>
      Risch.GC.K.ordFin C (powBK C.n) (piPow (s.fins.map (·.π)) pc.aexp) wde.1.1 pc.u == some (wde.1.2 - wde.2))]
  refine List.all_congr rfl fun p => ?_
  rw [all_zip_map p.1.places (fun w => ypowsK C w (placeT w)) (p.2.1.zip p.2.2)
      (fun w yp de => ordFinP C (piPow (s.fins.map (·.π)) pc.aexp) w yp pc.u == some (de.1 - de.2)),
    all_zip_assoc p.1.places p.2.1 p.2.2 (fun w d e =>
      Risch.GC.K.ordFin C (powBK C.n) (piPow (s.fins.map (·.π)) pc.aexp) w pc.u == some (d - e))]
  refine List.all_congr rfl fun q => ?_
  rw [ordFin_eq_P]

end MonoC2

/-! ## A memo for a map (C7a speed-up c3, ADR 0065 §29.19) -/

/-- `l.map f` computing `f` once per key: an element whose `key` is already in `cache` takes its cached value. -/
def memoMapAux {α κ β : Type} [DecidableEq κ] (key : α → κ) (f : α → β) : List α → List (κ × β) → List β
  | [], _ => []
  | a :: l, cache =>
    match cache.find? (fun p => decide (p.1 = key a)) with
    | some p => p.2 :: memoMapAux key f l cache
    | none => let b := f a; b :: memoMapAux key f l ((key a, b) :: cache)

/-- `memoMapAux` from the empty cache. -/
def memoMap {α κ β : Type} [DecidableEq κ] (key : α → κ) (f : α → β) (l : List α) : List β :=
  memoMapAux key f l []

theorem memoMapAux_eq {α κ β : Type} [DecidableEq κ] (key : α → κ) (f : α → β)
    (hk : ∀ a b, key a = key b → f a = f b) :
    ∀ (l : List α) (cache : List (κ × β)), (∀ p ∈ cache, ∃ a, key a = p.1 ∧ p.2 = f a) →
      memoMapAux key f l cache = l.map f
  | [], _, _ => rfl
  | a :: l, cache, hc => by
    unfold memoMapAux
    split
    · rename_i p hp
      obtain ⟨a', ha', hb⟩ := hc p (List.mem_of_find?_eq_some hp)
      have hkey : p.1 = key a := by simpa using List.find?_some hp
      rw [List.map_cons, memoMapAux_eq key f hk l cache hc, hb, hk a' a (ha'.trans hkey)]
    · show f a :: memoMapAux key f l ((key a, f a) :: cache) = _
      rw [List.map_cons, memoMapAux_eq key f hk l _ ?_]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨a, rfl, rfl⟩
      · exact hc p hp

/-- **A memoized map is the map**, whenever equal keys give equal values. -/
theorem memoMap_eq {α κ β : Type} [DecidableEq κ] (key : α → κ) (f : α → β)
    (hk : ∀ a b, key a = key b → f a = f b) (l : List α) : memoMap key f l = l.map f :=
  memoMapAux_eq key f hk l [] (by simp)

/-- The key of a multiplicity vector: its two lists (a `Mults` is determined by them). -/
def multsKey (m : Mults) : List (List ℤ) × List ℤ := (m.fin, m.inf)

theorem multsKey_inj {β : Type} (f : Mults → β) (a b : Mults) (h : multsKey a = multsKey b) : f a = f b := by
  cases a; cases b; simp only [multsKey, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-- `l.map (g ∘ h)`, computing `g` once per distinct `h a` (a `Mults`, keyed by its two lists). -/
def memoMapM {α β : Type} (h : α → Mults) (g : Mults → β) (l : List α) : List β :=
  memoMap (fun a => multsKey (h a)) (fun a => g (h a)) l

/-- **`memoMapM` is the map.** -/
theorem memoMapM_eq {α β : Type} (h : α → Mults) (g : Mults → β) (l : List α) :
    memoMapM h g l = l.map fun a => g (h a) :=
  memoMap_eq _ _ (fun a b hab => multsKey_inj g (h a) (h b) hab) l

/-- `prinOfK` with the places' `y`-powers `pre` given (`supPre C s`, computed by the caller: once per call in
`prinOfKF`, once per factor in `Run2.rbFactorS`), for the row count and every column; each monomial column from
the places' `x`-powers, built once per call (`supPreX`, c1); the final check's finite orders from `pre`
(`checkPrinRestP`, c2). -/
def prinOfKP {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K))))) (m : Mults) :
    Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let dinf := m.inf.getD 0 0
  let us := M1.unknowns n mdeg δ.natDegree dinf
  let preX := supPreX s (xLen us)
  let rows := (condAllKP C s pre m ((List.range n).map fun _ => 0)).length
  let cols : List (List K) := us.map fun c => condMonoK C s pre preX m c.1 c.2
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfK C u δ δ' dinf with
    | none => none
    | some u' =>
      let pc : Risch.GC.PCert K := ⟨u, aexp, u', aexp'⟩
      if checkPrinRestP C (mcPowK C) s pre m (zeroOnK s) pc then some pc else none

/-- `prinOfK` with the places' `y`-powers expanded once (`supPre`), for the row count and every column. -/
def prinOfKF {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  prinOfKP C s (supPre C s) m

/-- **`prinOfK = prinOfKF`** (compiled code only). -/
@[csimp] theorem prinOfK_eq_F : @prinOfK = @prinOfKF := by
  funext K _ _ _ W _ C s m
  have h : condAllK C s = fun mD u => condAllKP C s (supPre C s) mD u :=
    funext fun mD => funext fun u => condAllK_eq C s mD u
  simp only [prinOfK, prinOfKF, prinOfKP, condMonoK_eq, checkPrinRest_eq_P]
  rw [h]
  rfl

end Risch.AlgC.M2

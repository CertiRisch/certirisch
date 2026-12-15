import Risch.GC.R2Solve
import Risch.GC.K.OrderGlue

/-!
# C1, P4b: the chain producer meets (c4′) (ADR 0065 §11.4, D-C1-1)

`MaxCert.withChain` (`Risch/GC/ChainProd.lean`, untrusted) builds levels `L₀ = G`, `L_{j+1}` = a basis of the span
of the products `G_a · L_j[b]` reduced by `p`, together with the rows `p·eᵢ` (`spanBasis` on `modpList`: the level
`Iʲ⁺¹ + pΛ`, ADR 0065 amendment C, F1), with witnesses `witP` (`witP_coords`). Every level then lies in the span of
the products of `j + 1` generators plus `pΛ` (`lev_span`). This file proves that,
under (H) — every product of `N + 1` generators (in the left-fold order the chain uses, `prodF`) has all
coordinates divisible by `c.p`, for some `N ≤ n² + 2` — the chain it returns passes `checkChain`, and that
`withChain` changes only `k`, `ch`, `chW`. Everything is stated on coordinate vectors over `Poly K` with `cmul c n`
as the product: no function field. (H) is supplied in P6 from T5 (`prod_mem_of_traceRadP`).

No rank hypothesis is needed: `spanBasis` keeps exactly the nonzero diagonal entries.
-/

namespace Risch.GC

open CompPoly Matrix Risch.Diag

variable {K : Type} [Field K] [DecidableEq K]

/-! ## Coordinate vectors -/

/-- The first `n` coordinates of a list. -/
def cvec (n : ℕ) (v : List (Poly K)) : Fin n → Poly K := fun s => lget v s

lemma lget_finRange_map {n : ℕ} (f : Fin n → Poly K) (s : Fin n) : lget ((List.finRange n).map f) s = f s := by
  simp [lget, List.getD_eq_getElem?_getD]

lemma lget_map_finRange_of_ge {n : ℕ} (f : Fin n → Poly K) {s : ℕ} (hs : n ≤ s) :
    lget ((List.finRange n).map f) s = 0 := by
  have : (List.finRange n)[s]? = none := List.getElem?_eq_none (by simpa using hs)
  simp [lget, List.getD_eq_getElem?_getD, this]

/-! ## `spanBasis` -/

section SpanBasis

variable (n : ℕ) (P : List (List (Poly K)))

/-- The matrix whose rows are the vectors of `P`. -/
def pMat : Matrix (Fin P.length) (Fin n) (Poly K) := Matrix.of fun q i => lget (P.getD q []) i

lemma spanBasis_fst_len : ∀ g ∈ (spanBasis n P).1, g.length = n := by
  intro g hg
  simp only [spanBasis, List.mem_map] at hg
  obtain ⟨i, -, rfl⟩ := hg
  simp

lemma spanBasis_snd_len (v : List (Poly K)) : ((spanBasis n P).2 v).length = (spanBasis n P).1.length := by
  simp [spanBasis]

/-- A sum over list positions of a `map`ped list, as a list sum. -/
lemma sum_range_lget_map {α : Type*} (idx : List α) (a : α → Poly K) (b : α → List (Poly K)) (s : ℕ) :
    ∑ t ∈ Finset.range ((idx.map b).length), lget (idx.map a) t * lget ((idx.map b).getD t []) s =
      (idx.map fun i => a i * lget (b i) s).sum := by
  induction idx with
  | nil => simp
  | cons x l ih =>
    rw [List.length_map, List.length_cons, Finset.sum_range_succ']
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, List.length_map, add_comm]
    rfl

lemma sum_filter_map {α : Type*} (l : List α) (p : α → Bool) (h : α → Poly K) :
    ((l.filter p).map h).sum = (l.map fun i => if p i then h i else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]

lemma sum_finRange_map {n : ℕ} (f : Fin n → Poly K) : ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

section Facts

variable {n : ℕ} {P : List (List (Poly K))}

/-- The facts about `diag` on `pMat n P` that `spanBasis` uses. -/
structure SBFacts (n : ℕ) (P : List (List (Poly K))) (s : St (Poly K) P.length n)
    (Ui : Matrix (Fin P.length) (Fin P.length) (Poly K)) : Prop where
  hUMV : s.U * pMat n P * s.V = s.A
  hViV : s.Vi * s.V = 1
  hdiag : ∀ (i : Fin P.length) (j : Fin n), i.1 ≠ j.1 → s.A i j = 0
  hUi : Ui * s.U = 1

lemma sbFacts (n : ℕ) (P : List (List (Poly K))) :
    ∃ Ui, SBFacts n P (diag eucPoly (pMat n P)) Ui := by
  obtain ⟨h1, h2, h3⟩ := diag_spec eucPoly (pMat n P)
  obtain ⟨Ui, hUi⟩ := diag_U_inv eucPoly (pMat n P)
  exact ⟨Ui, h1, h2, h3, hUi⟩

variable {s : St (Poly K) P.length n} {Ui : Matrix (Fin P.length) (Fin P.length) (Poly K)}

lemma SBFacts.UM (h : SBFacts n P s Ui) : s.U * pMat n P = s.A * s.Vi := by
  have hVVi : s.V * s.Vi = 1 := mul_eq_one_comm.1 h.hViV
  calc s.U * pMat n P = s.U * pMat n P * (s.V * s.Vi) := by rw [hVVi, Matrix.mul_one]
    _ = s.A * s.Vi := by rw [← Matrix.mul_assoc, h.hUMV]

lemma SBFacts.MV (h : SBFacts n P s Ui) : pMat n P * s.V = Ui * s.A := by
  calc pMat n P * s.V = (Ui * s.U) * pMat n P * s.V := by rw [h.hUi, Matrix.one_mul]
    _ = Ui * s.A := by rw [← h.hUMV]; simp only [Matrix.mul_assoc]

lemma SBFacts.M (h : SBFacts n P s Ui) : pMat n P = Ui * s.A * s.Vi := by
  have hVVi : s.V * s.Vi = 1 := mul_eq_one_comm.1 h.hViV
  calc pMat n P = pMat n P * (s.V * s.Vi) := by rw [hVVi, Matrix.mul_one]
    _ = Ui * s.A * s.Vi := by rw [← Matrix.mul_assoc, h.MV]

/-- The diagonal entry at `i` (0 past the rows). -/
def dg (s : St (Poly K) P.length n) (i : Fin n) : Poly K := if h : i.1 < P.length then s.A ⟨i.1, h⟩ i else 0

/-- `Ui` read at column `i` (0 past the rows). -/
def uiAt (Ui : Matrix (Fin P.length) (Fin P.length) (Poly K)) (q : Fin P.length) (i : Fin n) : Poly K :=
  if h : i.1 < P.length then Ui q ⟨i.1, h⟩ else 0

lemma SBFacts.UiA (h : SBFacts n P s Ui) (q : Fin P.length) (i : Fin n) :
    (Ui * s.A) q i = uiAt Ui q i * dg s i := by
  rw [Matrix.mul_apply, uiAt, dg]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    intro l _ hl
    rw [h.hdiag l i (fun e => hl (Fin.ext e)), mul_zero]
    simp
  · rw [zero_mul]
    exact Finset.sum_eq_zero fun l _ => by rw [h.hdiag l i (fun e => hi (e ▸ l.2)), mul_zero]

lemma SBFacts.A_Vi (h : SBFacts n P s Ui) (i : Fin n) (hi : i.1 < P.length) (r : Fin n) :
    (s.A * s.Vi) ⟨i.1, hi⟩ r = dg s i * s.Vi i r := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i, dg, dif_pos hi]
  · intro l _ hl; rw [h.hdiag ⟨i.1, hi⟩ l (fun e => hl (Fin.ext e.symm)), zero_mul]
  · simp

end Facts

lemma spanBasis_eq (n : ℕ) (P : List (List (Poly K))) :
    spanBasis n P =
      (((List.finRange n).filter fun i => dg (diag eucPoly (pMat n P)) i != 0).map fun i =>
          (List.finRange n).map fun r => (diag eucPoly (pMat n P)).Vi i r * dg (diag eucPoly (pMat n P)) i,
       fun v => ((List.finRange n).filter fun i => dg (diag eucPoly (pMat n P)) i != 0).map fun i =>
          ((List.finRange n).map fun r => (diag eucPoly (pMat n P)).V r i * lget v r).sum /
            dg (diag eucPoly (pMat n P)) i) := rfl

/-- **The coordinates are exact** for every vector of `P`. -/
theorem spanBasis_coords (n : ℕ) (P : List (List (Poly K))) (v : List (Poly K)) (hv : v ∈ P) (t : ℕ) (ht : t < n) :
    ∑ u ∈ Finset.range ((spanBasis n P).1.length), lget ((spanBasis n P).2 v) u * lget ((spanBasis n P).1.getD u []) t =
      lget v t := by
  obtain ⟨Ui, h⟩ := sbFacts n P
  set s := diag eucPoly (pMat n P) with hs
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hv
  set qf : Fin P.length := ⟨q, hq⟩
  have hM : ∀ r : Fin n, lget P[q] r = pMat n P qf r := fun r => by simp [pMat, qf, List.getD_eq_getElem _ _ hq]
  rw [spanBasis_eq, ← hs]
  rw [sum_range_lget_map, sum_filter_map, sum_finRange_map]
  -- each coordinate is `uiAt Ui q i` where the diagonal entry is nonzero
  have hc : ∀ i : Fin n, dg s i ≠ 0 →
      ((List.finRange n).map fun r => s.V r i * lget P[q] r).sum / dg s i = uiAt Ui qf i := by
    intro i hi
    apply R2.div_eq_of_mul hi
    rw [sum_finRange_map]
    have : ∑ r : Fin n, s.V r i * lget P[q] r = (pMat n P * s.V) qf i := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun r _ => by rw [hM, mul_comm]
    rw [this, h.MV, h.UiA, mul_comm]
  have hsum : ∀ i : Fin n,
      (if (dg s i != 0) = true then
        ((List.finRange n).map fun r => s.V r i * lget P[q] r).sum / dg s i *
          lget ((List.finRange n).map fun r => s.Vi i r * dg s i) t else 0) =
      (Ui * s.A) qf i * s.Vi i ⟨t, ht⟩ := by
    intro i
    rw [h.UiA, show lget ((List.finRange n).map fun r => s.Vi i r * dg s i) t =
      s.Vi i ⟨t, ht⟩ * dg s i from lget_finRange_map (fun r => s.Vi i r * dg s i) ⟨t, ht⟩]
    by_cases hi : dg s i = 0
    · simp [hi]
    · simp only [bne_iff_ne, ne_eq, hi, not_false_eq_true, decide_true, if_true, hc i hi]; ring
  rw [Finset.sum_congr rfl fun i _ => hsum i]
  have : ∑ i : Fin n, (Ui * s.A) qf i * s.Vi i ⟨t, ht⟩ = (Ui * s.A * s.Vi) qf ⟨t, ht⟩ := by
    rw [Matrix.mul_apply]
  rw [this, ← h.M, show lget P[q] t = lget P[q] (⟨t, ht⟩ : Fin n) from rfl, hM]

/-- **The generators lie in the span of `P`.** -/
theorem spanBasis_span (n : ℕ) (P : List (List (Poly K))) :
    ∀ g ∈ (spanBasis n P).1,
      cvec n g ∈ Submodule.span (Poly K) (Set.range fun q : Fin P.length => cvec n (P.getD q [])) := by
  obtain ⟨Ui, h⟩ := sbFacts n P
  set s := diag eucPoly (pMat n P) with hs
  intro g hg
  rw [spanBasis_eq, ← hs] at hg
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  have him : i.1 < P.length := by
    by_contra hc; exact hi (by simp [dg, hc])
  have : cvec n ((List.finRange n).map fun r => s.Vi i r * dg s i) =
      ∑ q : Fin P.length, s.U ⟨i.1, him⟩ q • cvec n (P.getD q []) := by
    funext r
    rw [Finset.sum_apply]
    simp only [cvec, Pi.smul_apply, smul_eq_mul]
    rw [lget_finRange_map]
    have := congrFun (congrFun h.UM ⟨i.1, him⟩) r
    rw [Matrix.mul_apply, h.A_Vi i him r] at this
    rw [mul_comm, ← this]
    exact Finset.sum_congr rfl fun q _ => by simp [pMat]
  rw [this]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

end SpanBasis

/-! ## The product as a linear map -/

lemma sum_list_range (f : ℕ → Poly K) (m : ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma lget_cmul (c : MaxCert K) (n : ℕ) (u v : List (Poly K)) (s : Fin n) :
    lget (cmul c n u v) s = ∑ i : Fin n, ∑ j : Fin n, lget u i * lget v j * m3 c i j s := by
  have hs : (s : ℕ) < (List.range n).length := by simp
  rw [cmul, lget, List.getD_eq_getElem _ _ (by simpa using s.2), List.getElem_map, List.getElem_range,
    List.flatMap_def, List.sum_flatten, List.map_map, sum_list_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, sum_list_range, ← Fin.sum_univ_eq_sum_range (fun j => lget u i * lget v j * m3 c i j s)]

lemma length_cmul (c : MaxCert K) (n : ℕ) (u v : List (Poly K)) : (cmul c n u v).length = n := by simp [cmul]

/-- `v ↦ u·v` on the first `n` coordinates. -/
def cmulL (c : MaxCert K) (n : ℕ) (u : List (Poly K)) : (Fin n → Poly K) →ₗ[Poly K] (Fin n → Poly K) where
  toFun x s := ∑ i : Fin n, ∑ j : Fin n, lget u i * x j * m3 c i j s
  map_add' x y := by
    funext s; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma cmulL_cvec (c : MaxCert K) (n : ℕ) (u v : List (Poly K)) : cmulL c n u (cvec n v) = cvec n (cmul c n u v) := by
  funext s; rw [cvec, lget_cmul]; rfl

/-! ## Levels, witnesses, and `mkChain` -/

/-- A product of `j + 1` generators, in the chain's left-fold order. -/
def prodF (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) : (j : ℕ) → (Fin (j + 1) → Fin n) → List (Poly K)
  | 0, f => G.getD (f 0) []
  | j + 1, f => cmul c n (G.getD (f 0) []) (prodF c n G j (Fin.tail f))

/-- The products `G_a · L_b` that `mkChain` spans. -/
def chainProds (c : MaxCert K) (n : ℕ) (G L : List (List (Poly K))) : List (List (Poly K)) :=
  (List.range n).flatMap fun a => (List.range L.length).map fun b => cmul c n (G.getD a []) (L.getD b [])

/-- Level `j` (level 0 is `G`). -/
def lev (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) : ℕ → List (List (Poly K))
  | 0 => G
  | j + 1 => (spanBasis n (modpList c.p n (chainProds c n G (lev c n G j)))).1

/-- The witnesses from level `j` to level `j + 1`. -/
def wit (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) (j : ℕ) : List (List (List (Poly K))) :=
  (List.range n).map fun a => (List.range (lev c n G j).length).map fun b =>
    witP c.p n (spanBasis n (modpList c.p n (chainProds c n G (lev c n G j)))).2
      ((pRows c.p n).map (spanBasis n (modpList c.p n (chainProds c n G (lev c n G j)))).2)
      (spanBasis n (modpList c.p n (chainProds c n G (lev c n G j)))).1.length
      (cmul c n (G.getD a []) ((lev c n G j).getD b []))

/-- `mkChain`'s stopping test. -/
def stopP (c : MaxCert K) (L : List (List (Poly K))) : Bool := L.all (fun v => v.all fun x => x % c.p == 0)

lemma range_succ_rev {α : Type*} (f : ℕ → α) (j : ℕ) :
    ((List.range (j + 1)).map f).reverse = f j :: ((List.range j).map f).reverse := by
  simp [List.range_succ]

/-- **`mkChain` builds exactly the levels and witnesses**, stopping at the first stop. -/
theorem mkChain_lev (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) :
    ∀ (fuel j0 : ℕ), (∃ j, j0 ≤ j ∧ j ≤ j0 + fuel ∧ stopP c (lev c n G j) = true) →
      ∃ k, j0 ≤ k ∧ stopP c (lev c n G k) = true ∧
        mkChain c n G fuel (lev c n G j0) ((List.range j0).map fun i => lev c n G (i + 1)).reverse
          ((List.range j0).map (wit c n G)).reverse =
          some (k + 1, (List.range k).map fun i => lev c n G (i + 1), (List.range k).map (wit c n G)) := by
  intro fuel
  induction fuel with
  | zero =>
    rintro j0 ⟨j, h1, h2, h3⟩
    obtain rfl : j = j0 := by omega
    refine ⟨j, le_rfl, h3, ?_⟩
    rw [mkChain, if_pos (by simpa [stopP] using h3)]
    simp
  | succ f ih =>
    rintro j0 ⟨j, h1, h2, h3⟩
    by_cases hs : stopP c (lev c n G j0) = true
    · refine ⟨j0, le_rfl, hs, ?_⟩
      rw [mkChain, if_pos (by simpa [stopP] using hs)]
      simp
    · have hj : j0 + 1 ≤ j := by
        rcases Nat.lt_or_ge j0 j with h | h
        · omega
        · obtain rfl : j = j0 := by omega
          exact absurd h3 hs
      obtain ⟨k, hk1, hk2, hk3⟩ := ih (j0 + 1) ⟨j, hj, by omega, h3⟩
      refine ⟨k, by omega, hk2, ?_⟩
      rw [mkChain, if_neg (by simpa [stopP] using hs)]
      rw [range_succ_rev, range_succ_rev] at hk3
      exact hk3

/-! ## The levels span the products -/

/-- Vectors all of whose coordinates `c.p` divides. -/
def pDvd (c : MaxCert K) (n : ℕ) : Submodule (Poly K) (Fin n → Poly K) where
  carrier := {x | ∀ s, c.p ∣ x s}
  add_mem' hx hy s := dvd_add (hx s) (hy s)
  zero_mem' _ := dvd_zero _
  smul_mem' r _ hx s := (hx s).mul_left r

/-- The product map preserves `pΛ` (the structure constants are polynomial). -/
lemma cmulL_pDvd (c : MaxCert K) (n : ℕ) (u : List (Poly K)) {x : Fin n → Poly K} (hx : x ∈ pDvd c n) :
    cmulL c n u x ∈ pDvd c n := fun s => by
  show c.p ∣ ∑ i : Fin n, ∑ j : Fin n, lget u i * x j * m3 c i j s
  exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ((hx j).mul_left _).mul_right _

lemma remP_zero (p : Poly K) : remP p 0 = 0 := by
  apply CPolynomial.toPoly_injective
  rw [remP, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
    show ((0 / p : Poly K) : Polynomial K) = ((0 : Poly K) : Polynomial K) / (p : Polynomial K) from
      CPolynomial.div_toPoly_eq_div 0 p, CPolynomial.toPoly_zero, EuclideanDomain.zero_div, zero_mul, sub_zero]

lemma remP_add (p x : Poly K) : remP p x + x / p * p = x := by rw [remP, sub_add_cancel]

lemma lget_map_remP (p : Poly K) (v : List (Poly K)) (s : ℕ) : lget (v.map (remP p)) s = remP p (lget v s) := by
  simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[s]? <;> simp [remP_zero]

lemma cvec_map_remP (p : Poly K) (n : ℕ) (v : List (Poly K)) :
    cvec n (v.map (remP p)) = cvec n v - fun s : Fin n => lget v s / p * p := by
  funext s; simp only [cvec, Pi.sub_apply, lget_map_remP, remP]

omit [DecidableEq K] in
lemma lget_pRows (p : Poly K) (n i t : ℕ) (hi : i < n) (ht : t < n) :
    lget ((pRows p n).getD i []) t = if i = t then p else 0 := by
  simp [pRows, lget, List.getD_eq_getElem?_getD, hi, ht]

lemma pRows_mem_pDvd (c : MaxCert K) (n : ℕ) {v : List (Poly K)} (hv : v ∈ pRows c.p n) : cvec n v ∈ pDvd c n := by
  intro s
  simp only [pRows, List.mem_map, List.mem_range] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  have hs := s.2
  simp only [cvec, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs, Option.map_some,
    Option.getD_some]
  split_ifs <;> simp


lemma mem_chainProds {c : MaxCert K} {n : ℕ} {G L : List (List (Poly K))} {v : List (Poly K)}
    (hv : v ∈ chainProds c n G L) :
    ∃ a < n, ∃ b < L.length, v = cmul c n (G.getD a []) (L.getD b []) := by
  simp only [chainProds, List.mem_flatMap, List.mem_range, List.mem_map] at hv
  obtain ⟨a, ha, b, hb, rfl⟩ := hv
  exact ⟨a, ha, b, hb, rfl⟩

lemma getD_mem {α : Type*} {L : List α} {d : α} {q : ℕ} (hq : q < L.length) : L.getD q d ∈ L := by
  rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq

/-- The span of the `(j + 1)`-fold products. -/
def prodSpan (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) (j : ℕ) : Submodule (Poly K) (Fin n → Poly K) :=
  Submodule.span (Poly K) (Set.range fun f : Fin (j + 1) → Fin n => cvec n (prodF c n G j f))

/-- The products of `G_a` with an element of `prodSpan j ⊔ pΛ` lie in `prodSpan (j + 1) ⊔ pΛ`. -/
lemma cmulL_sup (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) (j : ℕ) (a : ℕ) (ha : a < n) (hG : G.length = n)
    {x : Fin n → Poly K} (hx : x ∈ prodSpan c n G j ⊔ pDvd c n) :
    cmulL c n (G.getD a []) x ∈ prodSpan c n G (j + 1) ⊔ pDvd c n := by
  have hmap : cmulL c n (G.getD a []) x ∈ (prodSpan c n G j ⊔ pDvd c n).map (cmulL c n (G.getD a [])) :=
    Submodule.mem_map_of_mem hx
  rw [Submodule.map_sup] at hmap
  have h1 : (prodSpan c n G j).map (cmulL c n (G.getD a [])) ≤ prodSpan c n G (j + 1) := by
    rw [prodSpan, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons ⟨a, ha⟩ f, ?_⟩
    simp only [prodF, Fin.cons_zero, Fin.tail_cons, cmulL_cvec]
  have h2 : (pDvd c n).map (cmulL c n (G.getD a [])) ≤ pDvd c n := by
    rintro _ ⟨y, hy, rfl⟩
    exact cmulL_pDvd c n _ hy
  exact sup_le_sup h1 h2 hmap

/-- **The levels lie in the products' span plus `pΛ`** (amendment C, F1). -/
theorem lev_span (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) (hG : G.length = n) :
    ∀ j, ∀ g ∈ lev c n G j, cvec n g ∈ prodSpan c n G j ⊔ pDvd c n := by
  intro j
  induction j with
  | zero =>
    intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hg
    refine Submodule.mem_sup_left (Submodule.subset_span ⟨fun _ => ⟨a, hG ▸ ha⟩, ?_⟩)
    exact congrArg (cvec n) (List.getD_eq_getElem _ _ ha)
  | succ j ih =>
    intro g hg
    refine Submodule.span_le.2 ?_ (spanBasis_span n _ g hg)
    rintro _ ⟨q, rfl⟩
    have hq := getD_mem (d := ([] : List (Poly K))) q.2
    rcases List.mem_append.1 hq with hq1 | hpr
    · obtain ⟨v, hv, hve⟩ := List.mem_map.1 hq1
      dsimp only
      rw [← hve, cvec_map_remP]
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_chainProds hv
      refine Submodule.sub_mem _ ?_ (Submodule.mem_sup_right fun s => dvd_mul_left _ _)
      rw [← cmulL_cvec]
      exact cmulL_sup c n G j a ha hG (ih _ (getD_mem hb))
    · exact Submodule.mem_sup_right (pRows_mem_pDvd c n hpr)

/-! ## Divisibility by `p` -/

lemma mod_eq_zero_of_dvd {x p : Poly K} (h : p ∣ x) : x % p = 0 := by
  apply CPolynomial.toPoly_injective
  show (x.mod p).toPoly = _
  rw [CPolynomial.mod_toPoly_eq_smul_mod, CPolynomial.toPoly_zero]
  obtain ⟨y, rfl⟩ := h
  rw [CPolynomial.toPoly_mul, EuclideanDomain.mod_eq_zero.2 (dvd_mul_right _ _), smul_zero]

lemma lev_len (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) (hGl : ∀ g ∈ G, g.length = n) :
    ∀ j, ∀ g ∈ lev c n G j, g.length = n
  | 0 => hGl
  | j + 1 => spanBasis_fst_len n _

/-- **(H) stops the chain** at level `N`. -/
theorem stopP_of_H (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) (hG : G.length = n)
    (hGl : ∀ g ∈ G, g.length = n) (N : ℕ)
    (H : ∀ f : Fin (N + 1) → Fin n, ∀ s : Fin n, c.p ∣ lget (prodF c n G N f) s) :
    stopP c (lev c n G N) = true := by
  have hle : prodSpan c n G N ⊔ pDvd c n ≤ pDvd c n := by
    refine sup_le ?_ le_rfl
    rw [prodSpan, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact H f
  simp only [stopP, List.all_eq_true, beq_iff_eq]
  intro v hv x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hx
  have hsn : s < n := lev_len c n G hGl N v hv ▸ hs
  have := hle (lev_span c n G hG N v hv) ⟨s, hsn⟩
  apply mod_eq_zero_of_dvd
  simpa [cvec, lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] using this

/-! ## `checkChain` -/

lemma lget_foldl_ladd (L : List (List (Poly K))) (wt : List (Poly K)) (m i : ℕ) :
    lget ((List.range m).foldl (fun acc t => ladd acc (lscale (lget wt t) (L.getD t []))) []) i =
      ∑ t ∈ Finset.range m, lget wt t * lget (L.getD t []) i := by
  induction m with
  | zero => simp [lget]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Risch.GC.K.lget_ladd,
      Risch.GC.K.lget_lscale, ih, Finset.sum_range_succ]

lemma length_foldl_ladd (L : List (List (Poly K))) (wt : List (Poly K)) (n : ℕ) :
    ∀ m, (∀ t < m, (L.getD t []).length ≤ n) →
      ((List.range m).foldl (fun acc t => ladd acc (lscale (lget wt t) (L.getD t []))) []).length ≤ n := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hl : ∀ u v : List (Poly K), (ladd u v).length = max u.length v.length := by intro u v; simp [ladd]
    have hs : ∀ (a : Poly K) (u : List (Poly K)), (lscale a u).length = u.length := by intro a u; simp [lscale]
    rw [hl, hs]
    exact max_le (ih fun t ht => h t (by omega)) (h m (by omega))

lemma chLevel_lev (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) (k j : ℕ) (hj : j ≤ k) :
    chLevel ((List.range k).map fun i => lev c n G (i + 1)) G j = lev c n G j := by
  rcases j with _ | i
  · rfl
  · simp only [chLevel, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp

lemma chainLget_range (g : ℕ → Poly K) (m u : ℕ) (hu : u < m) : lget ((List.range m).map g) u = g u := by
  simp [lget, List.getD_eq_getElem?_getD, hu]

/-- **The witness identity** (amendment C, F1): over a level built from `modpList`, `witP`'s coordinates reproduce
`v`, whenever `v` reduced by `p` is one of the spanned vectors. -/
theorem witP_coords (p : Poly K) (n : ℕ) (P : List (List (Poly K))) (v : List (Poly K))
    (hv : v.map (remP p) ∈ modpList p n P) (t : ℕ) (ht : t < n) :
    ∑ u ∈ Finset.range (spanBasis n (modpList p n P)).1.length,
        lget (witP p n (spanBasis n (modpList p n P)).2 ((pRows p n).map (spanBasis n (modpList p n P)).2)
          (spanBasis n (modpList p n P)).1.length v) u * lget ((spanBasis n (modpList p n P)).1.getD u []) t =
      lget v t := by
  set Q := modpList p n P
  set f := (spanBasis n Q).2
  set L := (spanBasis n Q).1
  have hrow : ∀ i < n, ∑ u ∈ Finset.range L.length, lget (((pRows p n).map f).getD i []) u * lget (L.getD u []) t =
      if i = t then p else 0 := by
    intro i hi
    have hmem : (pRows p n).getD i [] ∈ Q :=
      List.mem_append_right _ (getD_mem (by simpa [pRows] using hi))
    have hget : ((pRows p n).map f).getD i [] = f ((pRows p n).getD i []) := by
      rw [List.getD_eq_getElem _ _ (by simpa [pRows] using hi), List.getD_eq_getElem _ _ (by simpa [pRows] using hi)]
      simp
    rw [hget, spanBasis_coords n Q _ hmem t ht, lget_pRows p n i t hi ht]
  have hw : ∀ u ∈ Finset.range L.length, lget (witP p n f ((pRows p n).map f) L.length v) u * lget (L.getD u []) t =
      lget (f (v.map (remP p))) u * lget (L.getD u []) t +
        ∑ i ∈ Finset.range n, lget v i / p * (lget (((pRows p n).map f).getD i []) u * lget (L.getD u []) t) := by
    intro u hu
    rw [witP, chainLget_range _ _ _ (Finset.mem_range.1 hu), sum_list_range, add_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib, spanBasis_coords n Q _ hv t ht, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, hrow i (Finset.mem_range.1 hi)]]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, ht, if_true, lget_map_remP]
  exact remP_add p _

/-- **The levels and witnesses pass `checkChain`** once level `k` stops. -/
theorem checkChain_lev (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) (hG : G.length = n)
    (hGl : ∀ g ∈ G, g.length = n) (k : ℕ) (hk : stopP c (lev c n G k) = true) :
    checkChain c (k + 1) ((List.range k).map fun i => lev c n G (i + 1)) ((List.range k).map (wit c n G)) n G =
      true := by
  simp only [checkChain, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq,
    List.length_map, List.length_range, Nat.add_sub_cancel]
  refine ⟨⟨⟨⟨by omega, by trivial⟩, hG⟩, ?_⟩, ?_⟩
  · intro j hj a ha b hb
    have hjk : j < k := by omega
    rw [chLevel_lev c n G k j hj.le] at hb ⊢
    rw [chLevel_lev c n G k (j + 1) hj]
    have hw : ((((List.range k).map (wit c n G)).getD j []).getD a []).getD b [] =
        witP c.p n (spanBasis n (modpList c.p n (chainProds c n G (lev c n G j)))).2
          ((pRows c.p n).map (spanBasis n (modpList c.p n (chainProds c n G (lev c n G j)))).2)
          (spanBasis n (modpList c.p n (chainProds c n G (lev c n G j)))).1.length
          (cmul c n (G.getD a []) ((lev c n G j).getD b [])) := by
      simp [wit, List.getD_eq_getElem?_getD, List.getElem?_range, hjk, ha, hb]
    rw [hw]
    have hmem : (cmul c n (G.getD a []) ((lev c n G j).getD b [])).map (remP c.p) ∈
        modpList c.p n (chainProds c n G (lev c n G j)) := by
      refine List.mem_append_left _ (List.mem_map_of_mem ?_)
      simp only [chainProds, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨a, ha, b, hb, rfl⟩
    refine ⟨by simp [witP, lev], ?_⟩
    simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨fun i hi => ?_, by rw [length_cmul]⟩, ?_⟩
    · rw [lget_foldl_ladd]
      exact (witP_coords c.p n _ _ hmem i hi).symm
    · exact length_foldl_ladd _ _ n _ fun t ht => (spanBasis_fst_len n _ _ (getD_mem ht)).le
  · rw [chLevel_lev c n G k k le_rfl]
    intro v hv
    refine ⟨(lev_len c n G hGl k v hv).le, ?_⟩
    simp only [stopP, List.all_eq_true] at hk
    simpa using hk v hv

/-! ## `withChain` -/

lemma chainGens_length (c : MaxCert K) (n : ℕ) : (chainGens c n).length = n := by simp [chainGens]

lemma chainGens_len (c : MaxCert K) (n : ℕ) : ∀ g ∈ chainGens c n, g.length = n := by
  intro g hg; simp only [chainGens, List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp

/-- `withChain` changes only `k`, `ch`, `chW`. -/
theorem withChain_fields (c : MaxCert K) (n : ℕ) :
    ∃ k ch chW, c.withChain n = { c with k := k, ch := ch, chW := chW } := by
  unfold MaxCert.withChain
  split
  · rename_i k ch chW _; exact ⟨k, ch, chW, rfl⟩
  · exact ⟨c.k, c.ch, c.chW, rfl⟩

/-- **P4b.** Under (H) at some `N ≤ n² + 2`, the certificate `withChain` returns passes (c4′), and differs from
`c` only in `k`, `ch`, `chW`. -/
theorem withChain_checkChain (c : MaxCert K) (n N : ℕ) (hN : N ≤ n * n + 2)
    (H : ∀ f : Fin (N + 1) → Fin n, ∀ s : Fin n, c.p ∣ lget (prodF c n (chainGens c n) N f) s) :
    checkChain (c.withChain n) (c.withChain n).k (c.withChain n).ch (c.withChain n).chW n
        (chainGens (c.withChain n) n) = true ∧
      ∃ k ch chW, c.withChain n = { c with k := k, ch := ch, chW := chW } := by
  refine ⟨?_, withChain_fields c n⟩
  set G := chainGens c n with hGdef
  have hstop := stopP_of_H c n G (chainGens_length c n) (chainGens_len c n) N H
  obtain ⟨k, -, hk, hmk⟩ := mkChain_lev c n G (n * n + 2) 0 ⟨N, Nat.zero_le _, by omega, hstop⟩
  simp only [List.range_zero, List.map_nil, List.reverse_nil] at hmk
  have hw : c.withChain n =
      { c with k := k + 1, ch := (List.range k).map fun i => lev c n G (i + 1), chW := (List.range k).map (wit c n G) } := by
    unfold MaxCert.withChain
    rw [show lev c n G 0 = G from rfl] at hmk
    rw [hmk]
  rw [hw]
  exact checkChain_lev c n G (chainGens_length c n) (chainGens_len c n) k hk

end Risch.GC

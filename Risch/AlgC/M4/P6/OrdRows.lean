import Risch.AlgC.M1.OrdRedComp

/-!
# ADR 0062 P6-D8 (§2.27.3 C): the rows of `ordRedP` at a place, computation

At a place `w` of the support (`μ, α, e, ys` after the lift), with `c` conditions:
* `e = 1`: the y-branch. `x = ᾱ + t` and `Y(t)` with `F̄(ᾱ + t, Y) = 0`, `Y(0) = ȳ₀`, by Hensel's linear step with
  `κ = F̄_y(ᾱ, ȳ₀)⁻¹` mod `μ̄` (`normXgcd`).
* `e > 1`: the x-branch. `y = ȳ₀ + t` and `X(t)` with `F̄(X, ȳ₀ + t) = 0`, `X(0) = ᾱ`, with `κ = F̄_x(ᾱ, ȳ₀)⁻¹`.

This is the choice `parP` makes on the reduced curve (§2.27.3 B), under the reduction hypotheses of P6-S4.
The rows say: the first `c` coefficients of `b(X(t), Y(t)) = Σ_{(k,l)} v_{kl}·X(t)ˡ·Y(t)ᵏ` vanish in
`𝔽_p[θ]/(μ̄)`. The same routine gives the rows at infinity, on `F̄*`.

Milestone 1's truncated series arithmetic (`oMul`, `oPow`, `oRedP`) is reused unchanged. `F̄` is the list of its
`y`-coefficients `F̄_k ∈ 𝔽_p[x]`.
-/

namespace Risch.AlgC.M4.P6

open CompPoly Risch.GC Risch.AlgC.M1

section OrdRows

variable (p : ℕ) [Fact p.Prime]

/-- `P(X)` for `P ∈ 𝔽_p[x]` and a truncated series `X`, to `c` terms, mod `μ`. -/
def oCompX (c : ℕ) (μ : PF p) (P : PF p) (X : List (PF p)) : List (PF p) :=
  (List.range c).map fun i =>
    (((List.range (P.natDegree + 1)).map fun j =>
      CPolynomial.C (P.coeff j) * (oPow p c μ X j).getD i 0).sum).modByMonic μ

lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (j : ℕ) (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

/-- `oCompX` with each power `Xʲ` computed once (the signed body recomputes it for every coefficient). -/
def oCompXF (c : ℕ) (μ : PF p) (P : PF p) (X : List (PF p)) : List (PF p) :=
  let ps := ((List.range (P.natDegree + 1)).map fun j => oPow p c μ X j).toArray
  (List.range c).map fun i =>
    (((List.range (P.natDegree + 1)).map fun j =>
      CPolynomial.C (P.coeff j) * (ps.getD j []).getD i 0).sum).modByMonic μ

/-- **`oCompX = oCompXF`** (ADR 0062 §2.29.17; compiled code only). -/
@[csimp] theorem oCompX_eq_oCompXF : @oCompX = @oCompXF := by
  funext p _ c μ P X
  simp only [oCompX, oCompXF, array_getD_toArray]
  refine List.map_congr_left fun i _ => ?_
  congr 2
  refine List.map_congr_left fun j hj => ?_
  rw [getD_map_range _ _ _ _ (List.mem_range.1 hj)]

/-- `F(X, Y) = Σ_k F_k(X)·Yᵏ`, to `c` terms, mod `μ`. -/
def oEvalF (c : ℕ) (μ : PF p) (F : List (PF p)) (X Y : List (PF p)) : List (PF p) :=
  (List.range c).map fun i =>
    (((List.range F.length).map fun k =>
      (oMul p c μ (oCompX p c μ (F.getD k 0) X) (oPow p c μ Y k)).getD i 0).sum).modByMonic μ

/-- `oEvalF` with each term `F_k(X)·Yᵏ` computed once (the signed body recomputes it for every coefficient). -/
def oEvalFF (c : ℕ) (μ : PF p) (F : List (PF p)) (X Y : List (PF p)) : List (PF p) :=
  let ts := ((List.range F.length).map fun k => oMul p c μ (oCompX p c μ (F.getD k 0) X) (oPow p c μ Y k)).toArray
  (List.range c).map fun i =>
    (((List.range F.length).map fun k => (ts.getD k []).getD i 0).sum).modByMonic μ

/-- **`oEvalF = oEvalFF`** (ADR 0062 §2.29.17; compiled code only). -/
@[csimp] theorem oEvalF_eq_oEvalFF : @oEvalF = @oEvalFF := by
  funext p _ c μ F X Y
  simp only [oEvalF, oEvalFF, array_getD_toArray]
  refine List.map_congr_left fun i _ => ?_
  congr 2
  refine List.map_congr_left fun k hk => ?_
  rw [getD_map_range _ _ _ _ (List.mem_range.1 hk)]

/-- `∂F/∂y` as a list. -/
def dYList (F : List (PF p)) : List (PF p) :=
  (List.range (F.length - 1)).map fun k => CPolynomial.C ((k + 1 : ℕ) : ZMod p) * F.getD (k + 1) 0

/-- `∂F/∂x` as a list. -/
def dXList (F : List (PF p)) : List (PF p) := F.map CPolynomial.derivative

/-- `G(α, y₀)` mod `μ`. -/
def oEvalPt (μ : PF p) (G : List (PF p)) (α y₀ : PF p) : PF p :=
  (oEvalF p 1 μ G [α] [y₀]).getD 0 0

/-- An inverse mod `μ` (`normXgcd`'s first cofactor), as M1's `oInv`. -/
def oInvP (μ d : PF p) : PF p := (CPolynomial.normXgcd d μ 0).2.1.modByMonic μ

/-- One Hensel step: `Zᵢ = −κ·[tⁱ] G(Z<ᵢ)`. -/
def hStep (μ κ z₀ : PF p) (ev : ℕ → List (PF p) → List (PF p)) (Z : List (PF p)) (i : ℕ) :
    List (PF p) :=
  if i = 0 then [z₀.modByMonic μ] else Z ++ [(-(κ * (ev (i + 1) Z).getD i 0)).modByMonic μ]

/-- The branch to `c` terms. -/
def hList (c : ℕ) (μ κ z₀ : PF p) (ev : ℕ → List (PF p) → List (PF p)) : List (PF p) :=
  (List.range c).foldl (hStep p μ κ z₀ ev) []

/-- The parametrization at a place, to `c` terms: `(X(t), Y(t))`. -/
def branchP (c : ℕ) (F : List (PF p)) (w : PlaceW) : List (PF p) × List (PF p) :=
  let μ := oRedP p w.μ
  let α := (oRedP p w.α).modByMonic μ
  let y₀ := (oRedP p (lget w.ys 0)).modByMonic μ
  if w.e = 1 then
    ([α, 1], hList p c μ (oInvP p μ (oEvalPt p μ (dYList p F) α y₀)) y₀
      fun c' Z => oEvalF p c' μ F [α, 1] Z)
  else
    (hList p c μ (oInvP p μ (oEvalPt p μ (dXList p F) α y₀)) α (fun c' Z => oEvalF p c' μ F Z [y₀, 1]),
      [y₀, 1])

/-! ### Compiled form of the branch (ADR 0062 §2.29.23 (a); compiled code only)

`hList` evaluates all of `F(X, Z<ᵢ)` to `i + 1` terms at every step `i`, so a branch to `c` terms costs `O(c³)`. For the
`y`-branch (`e = 1`: `X = ᾱ + t` fixed, `Z = Y` unknown), `hListY` keeps the columns `j < i` of `Z`'s powers and adds
column `i` at each step: twice, once with `Zᵢ = 0` (giving `[tⁱ] F(X, Z<ᵢ)`) and once with the new `Zᵢ`. `O(c²)` per
power. `hList_eq_Y` proves it equal through the coefficient functions `mulC`, `powC`, `compC`, `evalC`: the `i`-th
coefficient of a truncated product, power, composition and evaluation depends only on the coefficients `≤ i`, and not
on the truncation. The `x`-branch (`e > 1`) keeps `hList`. -/

/-- The `i`-th coefficient of a truncated product, on coefficient functions. -/
def mulC (μ : PF p) (a b : ℕ → PF p) (i : ℕ) : PF p :=
  (((List.range (i + 1)).map fun j => a j * b (i - j)).sum).modByMonic μ

/-- The coefficients of `aᵏ`. -/
def powC (μ : PF p) (a : ℕ → PF p) : ℕ → ℕ → PF p
  | 0, i => if i = 0 then (1 : PF p).modByMonic μ else 0
  | k + 1, i => mulC p μ (powC μ a k) a i

lemma mulC_congr (μ : PF p) (a a' b b' : ℕ → PF p) (i : ℕ) (ha : ∀ j ≤ i, a j = a' j)
    (hb : ∀ j ≤ i, b j = b' j) : mulC p μ a b i = mulC p μ a' b' i := by
  unfold mulC
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [ha j (by omega), hb (i - j) (by omega)]

lemma powC_congr (μ : PF p) (a a' : ℕ → PF p) (i : ℕ) (ha : ∀ j ≤ i, a j = a' j) (k : ℕ) :
    ∀ i' ≤ i, powC p μ a k i' = powC p μ a' k i' := by
  induction k with
  | zero => intro i' _; rfl
  | succ k ih =>
    intro i' hi'
    exact mulC_congr p μ _ _ _ _ i' (fun j hj => ih j (by omega)) (fun j hj => ha j (by omega))

lemma oMul_getD (c : ℕ) (μ : PF p) (a b : List (PF p)) (i : ℕ) :
    (oMul p c μ a b).getD i 0 = if i < c then mulC p μ (a.getD · 0) (b.getD · 0) i else 0 := by
  split_ifs with h
  · rw [oMul, getD_map_range _ _ _ _ h]; rfl
  · rw [List.getD_eq_default _ _ (by simp [oMul]; omega)]

lemma oPow_getD (c : ℕ) (μ : PF p) (a : List (PF p)) (k i : ℕ) :
    (oPow p c μ a k).getD i 0 = if i < c then powC p μ (a.getD · 0) k i else 0 := by
  induction k generalizing i with
  | zero =>
    split_ifs with h
    · rw [oPow, getD_map_range _ _ _ _ h]; rfl
    · rw [List.getD_eq_default _ _ (by simp [oPow]; omega)]
  | succ k ih =>
    rw [oPow, oMul_getD]
    split_ifs with h
    · exact mulC_congr p μ _ _ _ _ i (fun j hj => by rw [ih j]; simp only [show j < c by omega, ↓reduceIte]) (fun _ _ => rfl)
    · rfl

/-- The coefficients of `P(X)`. -/
def compC (μ : PF p) (P : PF p) (X : ℕ → PF p) (j : ℕ) : PF p :=
  (((List.range (P.natDegree + 1)).map fun l => CPolynomial.C (P.coeff l) * powC p μ X l j).sum).modByMonic μ

lemma oCompX_getD (c : ℕ) (μ : PF p) (P : PF p) (X : List (PF p)) (j : ℕ) :
    (oCompX p c μ P X).getD j 0 = if j < c then compC p μ P (X.getD · 0) j else 0 := by
  split_ifs with h
  · rw [oCompX, getD_map_range _ _ _ _ h, compC]
    congr 2
    refine List.map_congr_left fun l _ => ?_
    rw [oPow_getD]; simp only [h, ↓reduceIte]
  · rw [List.getD_eq_default _ _ (by simp [oCompX]; omega)]

/-- The `i`-th coefficient of `F(X, Y)`. -/
def evalC (μ : PF p) (F : List (PF p)) (X Y : ℕ → PF p) (i : ℕ) : PF p :=
  (((List.range F.length).map fun k => mulC p μ (compC p μ (F.getD k 0) X) (powC p μ Y k) i).sum).modByMonic μ

lemma oEvalF_getD (c : ℕ) (μ : PF p) (F : List (PF p)) (X Y : List (PF p)) (i : ℕ) (h : i < c) :
    (oEvalF p c μ F X Y).getD i 0 = evalC p μ F (X.getD · 0) (Y.getD · 0) i := by
  rw [oEvalF, getD_map_range _ _ _ _ h, evalC]
  congr 2
  refine List.map_congr_left fun k _ => ?_
  rw [oMul_getD]; simp only [h, ↓reduceIte]
  exact mulC_congr p μ _ _ _ _ i (fun j hj => by rw [oCompX_getD]; simp only [show j < c by omega, ↓reduceIte])
    (fun j hj => by rw [oPow_getD]; simp only [show j < c by omega, ↓reduceIte])

/-! ### The incremental branch (`e = 1`: `Y` unknown, `X` fixed) -/

/-- The column `i` of the powers `g⁰, …, g^{L−1}`, from the columns `j < i` (`P[k][j]`). -/
def colAt (μ : PF p) (P : Array (Array (PF p))) (g : Array (PF p)) (i L : ℕ) : Array (PF p) :=
  (List.range L).foldl (fun acc k =>
    if k = 0 then acc.push (if i = 0 then (1 : PF p).modByMonic μ else 0)
    else acc.push ((((List.range (i + 1)).map fun j =>
      (if j < i then (P.getD (k - 1) #[]).getD j 0 else acc.getD (k - 1) 0) * g.getD (i - j) 0).sum).modByMonic μ))
    #[]

lemma colAt_spec (μ : PF p) (P : Array (Array (PF p))) (g : Array (PF p)) (i L : ℕ)
    (hP : ∀ k < L, ∀ j < i, (P.getD k #[]).getD j 0 = powC p μ (g.getD · 0) k j) :
    (colAt p μ P g i L).size = L ∧ ∀ k < L, (colAt p μ P g i L).getD k 0 = powC p μ (g.getD · 0) k i := by
  unfold colAt
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨hs, hv⟩ := ih (fun k hk j hj => hP k (by omega) j hj)
    have hr : List.range (L + 1) = List.range L ++ [L] := by rw [List.range_succ]
    rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range L).foldl _ #[] with hacc
    have key : ∀ x : PF p, (acc.push x).size = L + 1 ∧ ∀ k < L + 1, (acc.push x).getD k 0 =
        if k < L then powC p μ (g.getD · 0) k i else x := by
      intro x
      refine ⟨by simp [hs], fun k hk => ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hs]
      by_cases h : k < L
      · simp only [show k ≠ L by omega, ↓reduceIte, h]
        rw [← hv k h, Array.getD_eq_getD_getElem?]
      · obtain rfl : k = L := by omega
        simp
    by_cases hL : L = 0
    · subst hL
      simp only [↓reduceIte]
      refine ⟨(key _).1, fun k hk => ?_⟩
      rw [(key _).2 k hk]
      obtain rfl : k = 0 := by omega
      simp only [lt_irrefl, ↓reduceIte, powC]
    · simp only [hL, ↓reduceIte]
      refine ⟨(key _).1, fun k hk => ?_⟩
      rw [(key _).2 k hk]
      by_cases h : k < L
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        obtain rfl : k = L := by omega
        obtain ⟨L', rfl⟩ : ∃ L', k = L' + 1 := ⟨k - 1, by omega⟩
        simp only [powC, mulC, Nat.add_sub_cancel]
        congr 2
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range.1 hj
        by_cases hj' : j < i
        · simp only [hj', ↓reduceIte]
          rw [hP L' (by omega) j hj']
        · simp only [hj', ↓reduceIte]
          obtain rfl : j = i := by omega
          rw [hv L' (by omega)]

lemma array_getD_push (A : Array (PF p)) (x : PF p) (j : ℕ) :
    (A.push x).getD j 0 = if j < A.size then A.getD j 0 else if j = A.size then x else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h : j < A.size
  · simp only [show j ≠ A.size by omega, ↓reduceIte, h, Array.getD_eq_getD_getElem?]
  · by_cases h' : j = A.size
    · simp [h']
    · simp only [h', ↓reduceIte, h]
      rw [Array.getElem?_eq_none (by omega)]
      rfl

lemma array_toList_getD (Z : Array (PF p)) (j : ℕ) : Z.toList.getD j 0 = Z.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]

/-- Push a column. -/
def pushCol (P : Array (Array (PF p))) (R : Array (PF p)) (L : ℕ) : Array (Array (PF p)) :=
  ((List.range L).map fun k => (P.getD k #[]).push (R.getD k 0)).toArray

lemma pushCol_getD (P : Array (Array (PF p))) (R : Array (PF p)) (L k : ℕ) (hk : k < L) :
    (pushCol p P R L).getD k #[] = (P.getD k #[]).push (R.getD k 0) := by
  rw [pushCol, array_getD_toArray, getD_map_range _ _ _ _ hk]

/-- One step of the incremental branch: `Z` (the branch so far) and `P` (the columns `j < i` of `Z`'s powers). -/
def stepY (μ κ z₀ : PF p) (FX : Array (Array (PF p))) (L : ℕ) (st : Array (PF p) × Array (Array (PF p))) (i : ℕ) :
    Array (PF p) × Array (Array (PF p)) :=
  if i = 0 then
    let Z' := #[z₀.modByMonic μ]
    (Z', pushCol p st.2 (colAt p μ st.2 Z' 0 L) L)
  else
    let P' := pushCol p st.2 (colAt p μ st.2 st.1 i L) L
    let G := (((List.range L).map fun k =>
      mulC p μ (fun j => (FX.getD k #[]).getD j 0) (fun j => (P'.getD k #[]).getD j 0) i).sum).modByMonic μ
    let Z' := st.1.push ((-(κ * G)).modByMonic μ)
    (Z', pushCol p st.2 (colAt p μ st.2 Z' i L) L)

/-- `hList` for `F(X, Z) = 0` with `X` fixed, in `O(c²)`: the powers of `Z` kept column by column. -/
def hListY (c : ℕ) (μ κ z₀ : PF p) (F X : List (PF p)) : List (PF p) :=
  let L := F.length
  let FX := ((List.range L).map fun k => (oCompX p c μ (F.getD k 0) X).toArray).toArray
  ((List.range c).foldl (stepY p μ κ z₀ FX L) (#[], ((List.range L).map fun _ => #[]).toArray)).1.toList

/-- The invariant after `n` steps. -/
def InvY (μ : PF p) (L n : ℕ) (Z : Array (PF p)) (P : Array (Array (PF p))) : Prop :=
  Z.size = n ∧ ∀ k < L, (P.getD k #[]).size = n ∧ ∀ j < n, (P.getD k #[]).getD j 0 = powC p μ (Z.getD · 0) k j

lemma invY_push (μ : PF p) (L n : ℕ) (Z : Array (PF p)) (P : Array (Array (PF p))) (h : InvY p μ L n Z P)
    (z : PF p) : InvY p μ L (n + 1) (Z.push z) (pushCol p P (colAt p μ P (Z.push z) n L) L) := by
  obtain ⟨hZ, hP⟩ := h
  have hag : ∀ j < n, ∀ k, powC p μ (Z.getD · 0) k j = powC p μ ((Z.push z).getD · 0) k j := by
    intro j hj k
    refine powC_congr p μ _ _ j (fun j' hj' => ?_) k j le_rfl
    rw [array_getD_push]
    simp only [show j' < Z.size by omega, ↓reduceIte]
  have hP' : ∀ k < L, ∀ j < n, (P.getD k #[]).getD j 0 = powC p μ ((Z.push z).getD · 0) k j :=
    fun k hk j hj => by rw [(hP k hk).2 j hj, hag j hj]
  obtain ⟨hs, hv⟩ := colAt_spec p μ P (Z.push z) n L hP'
  refine ⟨by simp [hZ], fun k hk => ⟨?_, fun j hj => ?_⟩⟩
  · rw [pushCol_getD p P _ L k hk, Array.size_push, (hP k hk).1]
  · rw [pushCol_getD p P _ L k hk, array_getD_push, (hP k hk).1]
    by_cases hjn : j < n
    · simp only [hjn, ↓reduceIte]
      rw [hP' k hk j hjn]
    · obtain rfl : j = n := by omega
      simp only [lt_irrefl, ↓reduceIte]
      rw [hv k hk]

lemma stepY_G (c : ℕ) (μ : PF p) (F X : List (PF p)) (FX : Array (Array (PF p))) (n : ℕ) (hn : n < c)
    (Z : Array (PF p)) (P : Array (Array (PF p))) (h : InvY p μ F.length n Z P)
    (hFX : ∀ k < F.length, ∀ j < c, (FX.getD k #[]).getD j 0 = compC p μ (F.getD k 0) (X.getD · 0) j) :
    (((List.range F.length).map fun k => mulC p μ (fun j => (FX.getD k #[]).getD j 0)
      (fun j => ((pushCol p P (colAt p μ P Z n F.length) F.length).getD k #[]).getD j 0) n).sum).modByMonic μ =
      (oEvalF p (n + 1) μ F X Z.toList).getD n 0 := by
  obtain ⟨hZ, hP⟩ := h
  rw [oEvalF_getD p _ _ _ _ _ _ (Nat.lt_succ_self n), evalC]
  refine congrArg (fun S => CPolynomial.modByMonic S μ) (congrArg List.sum (List.map_congr_left fun k hk => ?_))
  have hk' := List.mem_range.1 hk
  obtain ⟨_, hv⟩ := colAt_spec p μ P Z n F.length (fun k hk j hj => (hP k hk).2 j hj)
  have hZl : (fun j => Z.toList.getD j 0) = (fun j => Z.getD j 0) := funext fun j => array_toList_getD p Z j
  rw [hZl]
  refine mulC_congr p μ _ _ _ _ n (fun j hj => ?_) (fun j hj => ?_)
  · rw [hFX k hk' j (by omega)]
  · rw [pushCol_getD p _ _ _ k hk', array_getD_push, (hP k hk').1]
    by_cases hjn : j < n
    · simp only [hjn, ↓reduceIte]
      rw [(hP k hk').2 j hjn]
    · obtain rfl : j = n := by omega
      simp only [lt_irrefl, ↓reduceIte]
      rw [hv k hk']

theorem hList_eq_Y (c : ℕ) (μ κ z₀ : PF p) (F X : List (PF p)) :
    hList p c μ κ z₀ (fun c' Z => oEvalF p c' μ F X Z) = hListY p c μ κ z₀ F X := by
  unfold hList hListY
  set L := F.length
  set FX := ((List.range L).map fun k => (oCompX p c μ (F.getD k 0) X).toArray).toArray
  set init : Array (PF p) × Array (Array (PF p)) := (#[], ((List.range L).map fun _ => #[]).toArray)
  have hFX : ∀ k < L, ∀ j < c, (FX.getD k #[]).getD j 0 = compC p μ (F.getD k 0) (X.getD · 0) j := by
    intro k hk j hj
    simp only [FX, array_getD_toArray, getD_map_range _ _ _ _ hk, oCompX_getD, hj, ↓reduceIte]
  have main : ∀ n ≤ c, InvY p μ L n ((List.range n).foldl (stepY p μ κ z₀ FX L) init).1
      ((List.range n).foldl (stepY p μ κ z₀ FX L) init).2 ∧
      ((List.range n).foldl (stepY p μ κ z₀ FX L) init).1.toList =
        (List.range n).foldl (hStep p μ κ z₀ (fun c' Z => oEvalF p c' μ F X Z)) [] := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨⟨rfl, fun k hk => ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩, rfl⟩
      simp only [List.range_zero, List.foldl_nil, init]
      rw [array_getD_toArray, getD_map_range _ _ _ _ hk]
      rfl
    | succ n ih =>
      intro hn
      obtain ⟨⟨hZ, hP⟩, hl⟩ := ih (by omega)
      have hr : List.range (n + 1) = List.range n ++ [n] := by rw [List.range_succ]
      rw [hr, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons,
        List.foldl_nil, ← hl]
      set st := (List.range n).foldl (stepY p μ κ z₀ FX L) init
      by_cases h0 : n = 0
      · subst h0
        have hZ0 : st.1 = #[] := Array.eq_empty_of_size_eq_zero hZ
        have := invY_push p μ L 0 st.1 st.2 ⟨hZ, hP⟩ (z₀.modByMonic μ)
        rw [hZ0] at this
        refine ⟨this, ?_⟩
        simp only [stepY, hStep, ↓reduceIte]
      · simp only [stepY, h0, ↓reduceIte]
        refine ⟨invY_push p μ L n st.1 st.2 ⟨hZ, hP⟩ _, ?_⟩
        simp only [hStep, h0, ↓reduceIte, Array.toList_push]
        rw [stepY_G p c μ F X FX n (by omega) st.1 st.2 ⟨hZ, hP⟩ hFX]
  exact (main c le_rfl).2.symm

/-- `branchP` with the `y`-branch through `hListY`. -/
def branchPF (c : ℕ) (F : List (PF p)) (w : PlaceW) : List (PF p) × List (PF p) :=
  let μ := oRedP p w.μ
  let α := (oRedP p w.α).modByMonic μ
  let y₀ := (oRedP p (lget w.ys 0)).modByMonic μ
  if w.e = 1 then
    ([α, 1], hListY p c μ (oInvP p μ (oEvalPt p μ (dYList p F) α y₀)) y₀ F [α, 1])
  else
    (hList p c μ (oInvP p μ (oEvalPt p μ (dXList p F) α y₀)) α (fun c' Z => oEvalF p c' μ F Z [y₀, 1]),
      [y₀, 1])

/-- **`branchP = branchPF`** (ADR 0062 §2.29.23 (a); compiled code only). -/
@[csimp] theorem branchP_eq_F : @branchP = @branchPF := by
  funext p _ c F w
  simp only [branchP, branchPF, hList_eq_Y]

/-- The columns: `X(t)ˡ·Y(t)ᵏ` for each unknown `(k, l)`. -/
def colsP (c : ℕ) (μ : PF p) (U : List (ℕ × ℕ)) (XY : List (PF p) × List (PF p)) : List (List (PF p)) :=
  U.map fun kl => oMul p c μ (oPow p c μ XY.1 kl.2) (oPow p c μ XY.2 kl.1)

/-- The powers `a⁰, …, a^L`, each from the previous one. -/
def powsUpTo (c : ℕ) (μ : PF p) (a : List (PF p)) : ℕ → List (List (PF p))
  | 0 => [oPow p c μ a 0]
  | L + 1 => powsUpTo c μ a L ++ [oMul p c μ ((powsUpTo c μ a L).getD L []) a]

lemma powsUpTo_spec (c : ℕ) (μ : PF p) (a : List (PF p)) :
    ∀ L, (powsUpTo p c μ a L).length = L + 1 ∧ ∀ l ≤ L, (powsUpTo p c μ a L).getD l [] = oPow p c μ a l := by
  intro L
  induction L with
  | zero =>
    refine ⟨rfl, fun l hl => ?_⟩
    obtain rfl : l = 0 := by omega
    rfl
  | succ L ih =>
    obtain ⟨hlen, hget⟩ := ih
    refine ⟨by simp [powsUpTo, hlen], fun l hl => ?_⟩
    rcases Nat.lt_or_ge l (L + 1) with h | h
    · rw [powsUpTo, List.getD_append _ _ _ _ (by omega), hget l (by omega)]
    · obtain rfl : l = L + 1 := by omega
      rw [powsUpTo, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [hget L le_rfl]
      rfl

lemma le_foldl_max' {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max 0 := by
  have key : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ y ∈ l, y ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a b)
      refine ⟨le_trans (le_max_left a b) h1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_trans (le_max_right a y) h1
      · exact h2 y hy
  exact (key l 0).2 x hx

/-- `colsP` with the powers of `X` and `Y` built once, each from the previous one. -/
def colsPF (c : ℕ) (μ : PF p) (U : List (ℕ × ℕ)) (XY : List (PF p) × List (PF p)) : List (List (PF p)) :=
  let px := (powsUpTo p c μ XY.1 ((U.map (·.2)).foldl max 0)).toArray
  let py := (powsUpTo p c μ XY.2 ((U.map (·.1)).foldl max 0)).toArray
  U.map fun kl => oMul p c μ (px.getD kl.2 []) (py.getD kl.1 [])

/-- **`colsP = colsPF`** (ADR 0062 §2.29.17; compiled code only). -/
@[csimp] theorem colsP_eq_colsPF : @colsP = @colsPF := by
  funext p _ c μ U XY
  simp only [colsP, colsPF, array_getD_toArray]
  refine List.map_congr_left fun kl hkl => ?_
  rw [(powsUpTo_spec p c μ XY.1 _).2 kl.2 (le_foldl_max' (List.mem_map.2 ⟨kl, hkl, rfl⟩)),
    (powsUpTo_spec p c μ XY.2 _).2 kl.1 (le_foldl_max' (List.mem_map.2 ⟨kl, hkl, rfl⟩))]

/-- The rows of a place: coordinates in `𝔽_p[θ]/(μ̄)` of the first `c` coefficients. -/
def rowsPlaceP (F : List (PF p)) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ)) : List (List (ZMod p)) :=
  let μ := oRedP p w.μ
  let cols := colsP p c μ U (branchP p c F w)
  (List.range c).flatMap fun i => (List.range μ.natDegree).map fun r =>
    cols.map fun S => (S.getD i 0).coeff r

/-- The number of conditions at a finite place: `ord q̄ + N·m = e·a + N·m` (`e = 1`: `a + N·m`). -/
def condP (e a : ℕ) (N : ℕ) (m : ℤ) : ℕ := ((e : ℤ) * a + N * m).toNat

/-- All finite rows for `N·D`. -/
def rowsFinP (F : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) (U : List (ℕ × ℕ)) :
    List (List (ZMod p)) :=
  (List.range s.fins.length).flatMap fun i =>
    let fw := s.fins.getD i default
    let a := (denExp s m N).getD i 0
    (List.range fw.places.length).flatMap fun j =>
      let w := fw.places.getD j default
      rowsPlaceP p F w (condP w.e a N ((m.fin.getD i []).getD j 0)) U

/-- A place's rows are among all the finite rows. -/
lemma rowsPlace_sub_fin (F : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) (U : List (ℕ × ℕ)) (i j : ℕ)
    (hi : i < s.fins.length) (hj : j < (s.fins.getD i default).places.length) (ρ : List (ZMod p))
    (hρ : ρ ∈ rowsPlaceP p F ((s.fins.getD i default).places.getD j default)
      (condP ((s.fins.getD i default).places.getD j default).e ((denExp s m N).getD i 0) N
        ((m.fin.getD i []).getD j 0)) U) :
    ρ ∈ rowsFinP p F s m N U := by
  rw [rowsFinP, List.mem_flatMap]
  exact ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hρ⟩⟩

end OrdRows

end Risch.AlgC.M4.P6

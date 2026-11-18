import Risch.G5.Defs

/-!
# ADR 0038 G5b: Taylor rows do not depend on the truncation

`taylorRow n f x_A y_A K` lists the first `K` Taylor coefficients; its entries below `K` agree with
those of `taylorRow … K'` for `K ≤ K'` (`sget_taylorRow_mono`). So the `d` columns that `checkK5`
reads are the first `d` columns of the `g × g` matrix in `nonWeier5`.
-/

namespace Risch.G5

open Risch.GC CompPoly

lemma sget_map_mul (l : List ℚ) (c : ℚ) (k : ℕ) : sget (l.map (· * c)) k = sget l k * c := by
  unfold sget
  by_cases h : k < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega), zero_mul]

lemma sget_map_div (l : List ℚ) (c : ℚ) (k : ℕ) : sget (l.map (· / c)) k = sget l k / c := by
  simpa [div_eq_mul_inv] using sget_map_mul l c⁻¹ k

lemma sget_range_map (K k : ℕ) (h : ℕ → ℚ) (hk : k < K) :
    sget ((List.range K).map h) k = h k := by
  unfold sget
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

/-- Lists that agree below `K`. -/
def AgreeBelow (K : ℕ) (a b : List ℚ) : Prop := ∀ k < K, sget a k = sget b k

lemma agree_shiftC (f : PQ) (a : ℚ) (K K' : ℕ) (hK : K ≤ K') :
    AgreeBelow K (shiftC f a K) (shiftC f a K') := by
  intro k hk
  unfold shiftC
  rw [sget_range_map _ _ _ hk, sget_range_map _ _ _ (by omega)]

lemma agree_sMul (K K' : ℕ) (hK : K ≤ K') (a a' b b' : List ℚ) (ha : AgreeBelow K a a')
    (hb : AgreeBelow K b b') : AgreeBelow K (sMul K a b) (sMul K' a' b') := by
  intro k hk
  unfold sMul
  rw [sget_range_map _ _ _ hk, sget_range_map _ _ _ (by omega)]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [ha i (by omega), hb (k - i) (by omega)]

/-! ### `powSer` as an unconditional recursion -/

/-- One step of `powSer`'s recursion (the new coefficient `s_{k+1}`). -/
def psStep (α : ℚ) (F : List ℚ) (s : List ℚ) (k : ℕ) : List ℚ :=
  s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
    (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)]

/-- `m` unconditional steps. -/
def psIter (α : ℚ) (F : List ℚ) (m : ℕ) : List ℚ := (List.range m).foldl (psStep α F) [1]

lemma psIter_succ (α : ℚ) (F : List ℚ) (m : ℕ) :
    psIter α F (m + 1) = psStep α F (psIter α F m) m := by
  unfold psIter
  rw [List.range_succ, List.foldl_append]
  rfl

lemma length_psIter (α : ℚ) (F : List ℚ) : ∀ m, (psIter α F m).length = m + 1
  | 0 => rfl
  | m + 1 => by rw [psIter_succ, psStep, List.length_append, length_psIter α F m]; rfl

private lemma foldl_congr {β γ : Type*} (f g : β → γ → β) :
    ∀ (l : List γ) (b : β), (∀ x ∈ l, ∀ y, f y x = g y x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self b]
    exact foldl_congr f g l _ fun y hy => h y (List.mem_cons_of_mem _ hy)

lemma powSer_eq_psIter (α : ℚ) (F : List ℚ) (K : ℕ) : powSer α F K = psIter α F (K - 1) := by
  unfold powSer
  rcases K with _ | K
  · rfl
  · rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel]
    unfold psIter
    exact foldl_congr _ _ _ _ fun x hx y => by
      rw [List.mem_range] at hx
      simp only [show x + 1 < K + 1 by omega, ↓reduceIte]
      rfl

lemma sget_psIter_succ (α : ℚ) (F : List ℚ) (m k : ℕ) (hk : k ≤ m) :
    sget (psIter α F (m + 1)) k = sget (psIter α F m) k := by
  rw [psIter_succ, psStep]
  unfold sget
  have hl := length_psIter α F m
  rw [List.getD_eq_getElem _ _ (by simp [hl]; omega), List.getD_eq_getElem _ _ (by omega),
    List.getElem_append_left (by omega)]

lemma sget_psIter_mono (α : ℚ) (F : List ℚ) (m : ℕ) :
    ∀ m', m ≤ m' → ∀ k ≤ m, sget (psIter α F m') k = sget (psIter α F m) k := by
  intro m' hm
  induction m', hm using Nat.le_induction with
  | base => intros; rfl
  | succ m' hm ih => intro k hk; rw [sget_psIter_succ _ _ _ _ (by omega), ih k hk]

lemma psIter_congr (α : ℚ) (F F' : List ℚ) : ∀ m, AgreeBelow (m + 1) F F' →
    psIter α F m = psIter α F' m
  | 0, _ => rfl
  | m + 1, h => by
    rw [psIter_succ, psIter_succ, psIter_congr α F F' m fun k hk => h k (by omega)]
    unfold psStep
    congr 4
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [h (i + 1) (by omega)]

lemma agree_powSer (α : ℚ) (F F' : List ℚ) (K K' : ℕ) (hK : K ≤ K') (hF : AgreeBelow K F F') :
    AgreeBelow K (powSer α F K) (powSer α F' K') := by
  intro k hk
  rw [powSer_eq_psIter, powSer_eq_psIter,
    psIter_congr α F F' (K - 1) fun j hj => hF j (by omega),
    sget_psIter_mono α F' (K - 1) (K' - 1) (by omega) k (by omega)]

/-- **Truncation:** the first `K` Taylor coefficients do not depend on how many are computed. -/
theorem sget_taylorRow_mono (n : ℕ) (f : PQ) (xA yA : ℚ) (K K' : ℕ) (hK : K ≤ K') (ij : ℕ × ℕ)
    (b : ℕ) (hb : b < K) :
    sget (taylorRow n f xA yA K ij) b = sget (taylorRow n f xA yA K' ij) b := by
  unfold taylorRow
  refine agree_sMul K K' hK _ _ _ _ (agree_shiftC _ _ K K' hK) ?_ b hb
  intro k hk
  rw [sget_map_mul, sget_map_mul]
  congr 1
  refine agree_powSer _ _ _ K K' hK ?_ k hk
  intro j hj
  rw [sget_map_div, sget_map_div, agree_shiftC _ _ K K' hK j hj]

/-- Every row of `taylorM … K` has `K` entries. -/
lemma length_taylorRow (n : ℕ) (f : PQ) (xA yA : ℚ) (K : ℕ) (ij : ℕ × ℕ) :
    (taylorRow n f xA yA K ij).length = K := by
  simp [taylorRow, sMul]

end Risch.G5

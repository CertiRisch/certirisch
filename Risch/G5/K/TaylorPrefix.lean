import Risch.G5.K.Defs

/-!
# K0-3 (G5 `TaylorPrefix` over `K`): Taylor rows do not depend on the truncation

`taylorRowK n f x_A y_A Kc` lists the first `Kc` Taylor coefficients; its entries below `Kc` agree with
those of `taylorRowK … Kc'` for `Kc ≤ Kc'` (`sget_taylorRow_monoK`). So the `d` columns that `checkK5`
reads are the first `d` columns of the `g × g` matrix in `nonWeier5`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

open CompPoly

lemma sget_map_mulK (l : List K) (c : K) (k : ℕ) : sgetK (l.map (· * c)) k = sgetK l k * c := by
  unfold sgetK
  by_cases h : k < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega), zero_mul]

lemma sget_map_divK (l : List K) (c : K) (k : ℕ) : sgetK (l.map (· / c)) k = sgetK l k / c := by
  simpa [div_eq_mul_inv] using sget_map_mulK l c⁻¹ k

lemma sget_range_mapK (Kc k : ℕ) (h : ℕ → K) (hk : k < Kc) :
    sgetK ((List.range Kc).map h) k = h k := by
  unfold sgetK
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

/-- Lists that agree below `Kc`. -/
def AgreeBelow (Kc : ℕ) (a b : List K) : Prop := ∀ k < Kc, sgetK a k = sgetK b k

lemma agree_shiftCK (f : (Poly K)) (a : K) (Kc Kc' : ℕ) (hK : Kc ≤ Kc') :
    AgreeBelow Kc (shiftCK f a Kc) (shiftCK f a Kc') := by
  intro k hk
  unfold shiftCK
  rw [sget_range_mapK _ _ _ hk, sget_range_mapK _ _ _ (by omega)]

lemma agree_sMulK (Kc Kc' : ℕ) (hK : Kc ≤ Kc') (a a' b b' : List K) (ha : AgreeBelow Kc a a')
    (hb : AgreeBelow Kc b b') : AgreeBelow Kc (sMulK Kc a b) (sMulK Kc' a' b') := by
  intro k hk
  unfold sMulK
  rw [sget_range_mapK _ _ _ hk, sget_range_mapK _ _ _ (by omega)]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [ha i (by omega), hb (k - i) (by omega)]

/-! ### `powSer` as an unconditional recursion -/

/-- One step of `powSer`'s recursion (the new coefficient `s_{k+1}`). -/
def psStep (α : K) (F : List K) (s : List K) (k : ℕ) : List K :=
  s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
    (α * ((i : K) + 1) - ((k : K) - i)) * sgetK F (i + 1) * sgetK s (k - i)).sum / ((k : K) + 1)]

/-- `m` unconditional steps. -/
def psIter (α : K) (F : List K) (m : ℕ) : List K := (List.range m).foldl (psStep α F) [1]

lemma psIter_succK (α : K) (F : List K) (m : ℕ) :
    psIter α F (m + 1) = psStep α F (psIter α F m) m := by
  unfold psIter
  rw [List.range_succ, List.foldl_append]
  rfl

lemma length_psIterK (α : K) (F : List K) : ∀ m, (psIter α F m).length = m + 1
  | 0 => rfl
  | m + 1 => by rw [psIter_succK, psStep, List.length_append, length_psIterK α F m]; rfl

private lemma foldl_congr {β γ : Type*} (f g : β → γ → β) :
    ∀ (l : List γ) (b : β), (∀ x ∈ l, ∀ y, f y x = g y x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self b]
    exact foldl_congr f g l _ fun y hy => h y (List.mem_cons_of_mem _ hy)

lemma powSer_eq_psIterK (α : K) (F : List K) (Kc : ℕ) : powSerK α F Kc = psIter α F (Kc - 1) := by
  unfold powSerK
  rcases Kc with _ | Kc
  · rfl
  · rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel]
    unfold psIter
    exact foldl_congr _ _ _ _ fun x hx y => by
      rw [List.mem_range] at hx
      simp only [show x + 1 < Kc + 1 by omega, ↓reduceIte]
      rfl

lemma sget_psIter_succK (α : K) (F : List K) (m k : ℕ) (hk : k ≤ m) :
    sgetK (psIter α F (m + 1)) k = sgetK (psIter α F m) k := by
  rw [psIter_succK, psStep]
  unfold sgetK
  have hl := length_psIterK α F m
  rw [List.getD_eq_getElem _ _ (by simp [hl]; omega), List.getD_eq_getElem _ _ (by omega),
    List.getElem_append_left (by omega)]

lemma sget_psIter_monoK (α : K) (F : List K) (m : ℕ) :
    ∀ m', m ≤ m' → ∀ k ≤ m, sgetK (psIter α F m') k = sgetK (psIter α F m) k := by
  intro m' hm
  induction m', hm using Nat.le_induction with
  | base => intros; rfl
  | succ m' hm ih => intro k hk; rw [sget_psIter_succK _ _ _ _ (by omega), ih k hk]

lemma psIter_congrK (α : K) (F F' : List K) : ∀ m, AgreeBelow (m + 1) F F' →
    psIter α F m = psIter α F' m
  | 0, _ => rfl
  | m + 1, h => by
    rw [psIter_succK, psIter_succK, psIter_congrK α F F' m fun k hk => h k (by omega)]
    unfold psStep
    congr 4
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [h (i + 1) (by omega)]

lemma agree_powSerK (α : K) (F F' : List K) (Kc Kc' : ℕ) (hK : Kc ≤ Kc') (hF : AgreeBelow Kc F F') :
    AgreeBelow Kc (powSerK α F Kc) (powSerK α F' Kc') := by
  intro k hk
  rw [powSer_eq_psIterK, powSer_eq_psIterK,
    psIter_congrK α F F' (Kc - 1) fun j hj => hF j (by omega),
    sget_psIter_monoK α F' (Kc - 1) (Kc' - 1) (by omega) k (by omega)]

/-- **Truncation:** the first `Kc` Taylor coefficients do not depend on how many are computed. -/
theorem sget_taylorRow_monoK (n : ℕ) (f : (Poly K)) (xA yA : K) (Kc Kc' : ℕ) (hK : Kc ≤ Kc') (ij : ℕ × ℕ)
    (b : ℕ) (hb : b < Kc) :
    sgetK (taylorRowK n f xA yA Kc ij) b = sgetK (taylorRowK n f xA yA Kc' ij) b := by
  unfold taylorRowK
  refine agree_sMulK Kc Kc' hK _ _ _ _ (agree_shiftCK _ _ Kc Kc' hK) ?_ b hb
  intro k hk
  rw [sget_map_mulK, sget_map_mulK]
  congr 1
  refine agree_powSerK _ _ _ Kc Kc' hK ?_ k hk
  intro j hj
  rw [sget_map_divK, sget_map_divK, agree_shiftCK _ _ Kc Kc' hK j hj]

/-- Every row of `taylorMK … Kc` has `Kc` entries. -/
lemma length_taylorRowK (n : ℕ) (f : (Poly K)) (xA yA : K) (Kc : ℕ) (ij : ℕ × ℕ) :
    (taylorRowK n f xA yA Kc ij).length = Kc := by
  simp [taylorRowK, sMulK]

end Risch.G5.K

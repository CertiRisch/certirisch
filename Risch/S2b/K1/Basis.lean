import Risch.S2b.B1K

/-!
# E1b-K: the `ℚ`-basis of the coefficients' span (`selBasisK`, `coordsK`; for E1b-S2)

`selBasisK cs` is a list starting with `1`, inside `1 :: cs`, `ℚ`-linearly independent, whose span
holds every element of `1 :: cs`, and `coordsK cs B c` are `c`'s coordinates along it. Proved through
the frame of `1 :: cs` (`ConstSpan`: `ℚ`-linear and injective on the family's span).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.S2b.E1b

open Risch Risch.Linear Risch.S2 Matrix

/-! ## `solveArr` over `ℚ`, both exits -/

theorem solveArr_inl' {m n : ℕ} {A : Array (Array ℚ)} {u : Array ℚ} {x : Array ℚ}
    (h : solveArr m n A u = .inl x) : Arr.toMatrix m n A *ᵥ Arr.toVec n x = Arr.toVec m u := by
  have e := solveArr_eq m n A u
  have s := solve_spec m n (Arr.toMatrix m n A) (Arr.toVec m u)
  rw [h] at e
  rw [← e] at s
  exact s

theorem solveArr_inr' {m n : ℕ} {A : Array (Array ℚ)} {u : Array ℚ} {y : Array ℚ}
    (h : solveArr m n A u = .inr y) : ¬ ∃ x, Arr.toMatrix m n A *ᵥ x = Arr.toVec m u := by
  have e := solveArr_eq m n A u
  have s := solve_spec m n (Arr.toMatrix m n A) (Arr.toVec m u)
  rw [h] at e
  rw [← e] at s
  rintro ⟨x, hx⟩
  obtain ⟨h1, h2⟩ := s
  apply h2
  rw [← hx, dotProduct_mulVec, h1, zero_dotProduct]

/-- The column matrix built in `selBasisK`/`coordsK`. -/
theorem toMatrix_cols {K : Type} (w : ℕ) (acc : List K) (vec : K → Array ℚ) (i : Fin w)
    (a : Fin acc.length) :
    Arr.toMatrix w acc.length ((Array.range w).map fun i =>
      (acc.map fun a => (vec a).getD i 0).toArray) i a = (vec (acc.get a)).getD i 0 := by
  simp [Arr.toMatrix, Array.getD_eq_getD_getElem?, i.2, a.2]

/-! ## The frame on combinations of the family -/

section Frame
variable {K₀ : Type} [Field K₀] [CharZero K₀] [ConstSpan K₀]

/-- A `ℚ`-combination of elements of `F` is a combination of `F`'s own entries. -/
theorem exists_comb (F : List K₀) [DecidableEq K₀] {k : ℕ} (e : Fin k → K₀) (he : ∀ a, e a ∈ F)
    (x : Fin k → ℚ) : ∃ q : Fin F.length → ℚ,
      ∑ a, (x a : K₀) * e a = ∑ i, (q i : K₀) * F.get i ∧
      ∑ a, x a • ConstSpan.frame F (e a) = ∑ i, q i • ConstSpan.frame F (F.get i) := by
  let idx : Fin k → Fin F.length := fun a => ⟨F.idxOf (e a), List.idxOf_lt_length_of_mem (he a)⟩
  have hidx : ∀ a, F[(idx a : ℕ)] = e a := fun a => List.getElem_idxOf _
  refine ⟨fun i => ∑ a, if idx a = i then x a else 0, ?_, ?_⟩
  · simp only [Rat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (idx a)]
    · simp [hidx]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (idx a)]
    · simp [hidx]
    · intro b _ hb; simp [Ne.symm hb]
    · simp

/-- The frame is `ℚ`-linear on combinations of elements of `F`. -/
theorem frame_comb (F : List K₀) [DecidableEq K₀] {k : ℕ} (e : Fin k → K₀) (he : ∀ a, e a ∈ F)
    (x : Fin k → ℚ) :
    ConstSpan.frame F (∑ a, (x a : K₀) * e a) = ∑ a, x a • ConstSpan.frame F (e a) := by
  obtain ⟨q, h1, h2⟩ := exists_comb F e he x
  rw [h1, h2, ConstSpan.frame_lin]

/-- **The frame is injective on combinations of elements of `F`.** -/
theorem frame_comb_eq (F : List K₀) [DecidableEq K₀] {k : ℕ} (e : Fin k → K₀) (he : ∀ a, e a ∈ F)
    (x : Fin k → ℚ) (c : K₀) (hc : c ∈ F)
    (h : ∑ a, x a • ConstSpan.frame F (e a) = ConstSpan.frame F c) :
    ∑ a, (x a : K₀) * e a = c := by
  have he' : ∀ a, (Fin.snoc e c : Fin (k + 1) → K₀) a ∈ F := by
    intro a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simpa using hc
    · simpa using he a
  obtain ⟨q, h1, h2⟩ := exists_comb F (Fin.snoc e c) he' (Fin.snoc x (-1))
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have h0 : ConstSpan.frame F (∑ i, (q i : K₀) * F.get i) = 0 := by
    rw [ConstSpan.frame_lin, ← h2, h, neg_one_smul, add_neg_cancel]
  have := ConstSpan.frame_inj F q h0
  rw [← h1] at this
  push_cast at this
  linear_combination this

end Frame

/-! ## `selBasisK` -/

section Sel
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- One step of `selBasisK`'s fold. -/
def selStep (F : List K₀) (acc : List K₀) (c : K₀) : List K₀ :=
  let vec (c : K₀) : Array ℚ := Array.ofFn (ConstSpan.frame F c)
  let A : Array (Array ℚ) :=
    (Array.range (ConstSpan.width F)).map fun i => (acc.map fun a => (vec a).getD i 0).toArray
  match Risch.Linear.solveArr (ConstSpan.width F) acc.length A (vec c) with
  | .inl _ => acc
  | .inr _ => acc ++ [c]

theorem selBasisK_eq (cs : List K₀) : selBasisK cs = (1 :: cs).foldl (selStep (1 :: cs)) [] := rfl

/-- The span test of a step, as a statement on frame vectors. -/
theorem selStep_cases (F acc : List K₀) (c : K₀) :
    (selStep F acc c = acc ∧ ∃ x : Fin acc.length → ℚ,
        ∑ a, x a • ConstSpan.frame F (acc.get a) = ConstSpan.frame F c) ∨
    (selStep F acc c = acc ++ [c] ∧ ¬ ∃ x : Fin acc.length → ℚ,
        ∑ a, x a • ConstSpan.frame F (acc.get a) = ConstSpan.frame F c) := by
  have hM : ∀ (x : Fin acc.length → ℚ),
      Arr.toMatrix (ConstSpan.width F) acc.length ((Array.range (ConstSpan.width F)).map fun i =>
        (acc.map fun a => (Array.ofFn (ConstSpan.frame F a)).getD i 0).toArray) *ᵥ x =
        ∑ a, x a • ConstSpan.frame F (acc.get a) := by
    intro x
    funext i
    simp only [mulVec, dotProduct, toMatrix_cols, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Array.getD_eq_getD_getElem?]
    simp [i.2, mul_comm]
  unfold selStep
  simp only
  split
  · rename_i x hx
    refine Or.inl ⟨rfl, Arr.toVec acc.length x, ?_⟩
    have := solveArr_inl' hx
    rw [hM, Arr.toVec_ofFn] at this
    exact this
  · rename_i y hy
    refine Or.inr ⟨rfl, fun ⟨x, hx⟩ => solveArr_inr' hy ⟨x, ?_⟩⟩
    rw [hM, Arr.toVec_ofFn]
    exact hx

/-- The fold's invariant: inside `F`, frame vectors independent, and everything processed in
their span. -/
def SelInv (F acc done : List K₀) : Prop :=
  (∀ a ∈ acc, a ∈ F) ∧
  LinearIndependent ℚ (fun a : Fin acc.length => ConstSpan.frame F (acc.get a)) ∧
  ∀ c ∈ done, ∃ x : Fin acc.length → ℚ,
    ∑ a, x a • ConstSpan.frame F (acc.get a) = ConstSpan.frame F c

theorem selInv_step (F acc done : List K₀) (c : K₀) (hc : c ∈ F) (hI : SelInv F acc done) :
    SelInv F (selStep F acc c) (done ++ [c]) := by
  obtain ⟨hsub, hli, hspan⟩ := hI
  rcases selStep_cases F acc c with ⟨he, hx⟩ | ⟨he, hx⟩
  · rw [he]
    refine ⟨hsub, hli, fun d hd => ?_⟩
    rcases List.mem_append.mp hd with hd | hd
    · exact hspan d hd
    · rw [List.mem_singleton.mp hd]; exact hx
  · rw [he]
    have hlen : (acc ++ [c]).length = acc.length + 1 := by simp
    have hget : (fun a : Fin (acc ++ [c]).length => ConstSpan.frame F ((acc ++ [c]).get a)) =
        (Fin.snoc (fun a : Fin acc.length => ConstSpan.frame F (acc.get a))
          (ConstSpan.frame F c)) ∘ Fin.cast hlen := by
      funext a
      simp only [Function.comp_apply]
      rcases Fin.eq_castSucc_or_eq_last (Fin.cast hlen a) with ⟨b, hb⟩ | hb
      · rw [hb, Fin.snoc_castSucc]
        have : (a : ℕ) = b := by have := congrArg Fin.val hb; simpa using this
        simp [List.getElem_append_left (by omega : (a : ℕ) < acc.length), this]
      · rw [hb, Fin.snoc_last]
        have : (a : ℕ) = acc.length := by have := congrArg Fin.val hb; simpa using this
        simp [this]
    refine ⟨fun a ha => ?_, ?_, fun d hd => ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact hsub a ha
      · rw [List.mem_singleton.mp ha]; exact hc
    · rw [hget]
      refine LinearIndependent.comp ?_ _ (Fin.cast_injective hlen)
      exact linearIndependent_finSnoc.mpr ⟨hli, fun hm => hx (by
        obtain ⟨x, hx'⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hm
        exact ⟨x, hx'⟩)⟩
    · have hext : ∀ x : Fin acc.length → ℚ, ∃ x' : Fin (acc ++ [c]).length → ℚ,
          ∑ a, x' a • ConstSpan.frame F ((acc ++ [c]).get a) =
            ∑ a, x a • ConstSpan.frame F (acc.get a) := by
        intro x
        refine ⟨fun a => if h : (a : ℕ) < acc.length then x ⟨a, h⟩ else 0, ?_⟩
        rw [← Fin.sum_congr' _ hlen.symm, Fin.sum_univ_castSucc]
        simp only [Fin.coe_cast, Fin.coe_castSucc, Fin.is_lt, dite_true, Fin.val_last,
          lt_self_iff_false, dite_false, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [List.getElem_append_left a.2]
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨x, hx'⟩ := hspan d hd
        obtain ⟨x', hx''⟩ := hext x
        exact ⟨x', hx''.trans hx'⟩
      · rw [List.mem_singleton.mp hd]
        refine ⟨fun a => if (a : ℕ) = acc.length then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨acc.length, by simp⟩]
        · simp
        · intro b _ hb
          have : (b : ℕ) ≠ acc.length := fun h => hb (Fin.ext h)
          simp [this]
        · simp

theorem selInv_fold (F : List K₀) : ∀ (l acc done : List K₀), (∀ c ∈ l, c ∈ F) →
    SelInv F acc done → SelInv F (l.foldl (selStep F) acc) (done ++ l)
  | [], acc, done, _, h => by simpa using h
  | c :: l, acc, done, hl, h => by
    rw [List.foldl_cons, show done ++ c :: l = (done ++ [c]) ++ l by simp]
    exact selInv_fold F l _ _ (fun d hd => hl d (List.mem_cons_of_mem _ hd))
      (selInv_step F acc done c (hl c List.mem_cons_self) h)

theorem selStep_prefix (F : List K₀) : ∀ (l acc : List K₀), ∃ r, l.foldl (selStep F) acc = acc ++ r
  | [], acc => ⟨[], by simp⟩
  | c :: l, acc => by
    rw [List.foldl_cons]
    obtain ⟨r, hr⟩ := selStep_prefix F l (selStep F acc c)
    rcases selStep_cases F acc c with ⟨he, -⟩ | ⟨he, -⟩
    · exact ⟨r, by rw [hr, he]⟩
    · exact ⟨c :: r, by rw [hr, he]; simp⟩

theorem frame_one_ne_zero (F : List K₀) (h1 : (1 : K₀) ∈ F) : ConstSpan.frame F 1 ≠ 0 := by
  intro h0
  have := frame_comb_eq F (fun _ : Fin 0 => (0 : K₀)) (fun a => a.elim0) (fun _ => 0) 1 h1
    (by simp [h0])
  simp at this

/-- **`selBasisK`'s spec.** -/
theorem selBasisK_spec (cs : List K₀) :
    ∃ rest, selBasisK cs = 1 :: rest ∧
      (∀ a ∈ selBasisK cs, a ∈ 1 :: cs) ∧
      LinearIndependent ℚ (selBasisK cs).get ∧
      ∀ c ∈ 1 :: cs, ∃ x : Fin (selBasisK cs).length → ℚ,
        ∑ a, (x a : K₀) * (selBasisK cs).get a = c ∧
        ∑ a, x a • ConstSpan.frame (1 :: cs) ((selBasisK cs).get a) = ConstSpan.frame (1 :: cs) c := by
  set F := 1 :: cs
  have h1 : selStep F [] 1 = [1] := by
    rcases selStep_cases F [] 1 with ⟨-, x, hx⟩ | ⟨he, -⟩
    · exfalso
      exact frame_one_ne_zero F List.mem_cons_self (by rw [← hx]; simp)
    · simpa using he
  have hB : selBasisK cs = cs.foldl (selStep F) [1] := by
    rw [selBasisK_eq, List.foldl_cons, h1]
  obtain ⟨rest, hrest⟩ := selStep_prefix F cs [1]
  have hI0 : SelInv F [] [] := ⟨by simp, by
    rw [Fintype.linearIndependent_iff]; intro g _ i; exact absurd i.2 (by simp), by simp⟩
  have hI := selInv_fold F F [] [] (fun c hc => hc) hI0
  rw [← selBasisK_eq] at hI
  obtain ⟨hsub, hli, hspan⟩ := hI
  refine ⟨rest, by rw [hB, hrest]; rfl, hsub, ?_, fun c hc => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz : ConstSpan.frame F 0 = 0 := by simpa using ConstSpan.frame_lin F (fun _ => 0)
    have hg' : ∑ a, ((g a : ℚ) : K₀) * (selBasisK cs).get a = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Rat.smul_def]
    have hf : ∑ a, g a • ConstSpan.frame F ((selBasisK cs).get a) = 0 := by
      rw [← frame_comb F (selBasisK cs).get (fun a => hsub _ (List.get_mem _ _)) g, hg', hz]
    exact (Fintype.linearIndependent_iff.mp hli) g hf
  · obtain ⟨x, hx⟩ := hspan c (by simpa using hc)
    exact ⟨x, frame_comb_eq F _ (fun a => hsub _ (List.get_mem _ _)) x c hc hx, hx⟩

/-- The column matrix times a vector, on frame vectors. -/
theorem cols_mulVec (F acc : List K₀) (x : Fin acc.length → ℚ) :
    Arr.toMatrix (ConstSpan.width F) acc.length ((Array.range (ConstSpan.width F)).map fun i =>
      (acc.map fun a => (Array.ofFn (ConstSpan.frame F a)).getD i 0).toArray) *ᵥ x =
      ∑ a, x a • ConstSpan.frame F (acc.get a) := by
  funext i
  simp only [mulVec, dotProduct, toMatrix_cols, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Array.getD_eq_getD_getElem?]
  simp [i.2, mul_comm]

/-- **`coordsK`'s spec**: the coordinates of an element of `1 :: cs` along `selBasisK cs`. -/
theorem coordsK_spec (cs : List K₀) (c : K₀) (hc : c ∈ 1 :: cs) :
    ∑ l, (coordsK cs (selBasisK cs) c l : K₀) * (selBasisK cs).get l = c := by
  obtain ⟨-, -, hsub, -, hspan⟩ := selBasisK_spec cs
  obtain ⟨x₀, -, hx₀⟩ := hspan c hc
  unfold coordsK
  simp only
  generalize hs : Risch.Linear.solveArr (K := ℚ) _ _ _ _ = r
  rcases r with x | y
  · have h := solveArr_inl' hs
    rw [cols_mulVec, Arr.toVec_ofFn] at h
    exact frame_comb_eq _ _ (fun a => hsub _ (List.get_mem _ _)) _ c hc h
  · exact absurd ⟨x₀, by rw [cols_mulVec, Arr.toVec_ofFn]; exact hx₀⟩ (solveArr_inr' hs)

end Sel

end Risch.S2b.E1b

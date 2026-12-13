import Risch.S2b.RadDyn


/-!
# N1-S4: `gaussSolve`'s completeness

On `c` augmented rows of length `c + 1` whose coefficient matrix has trivial kernel, `gaussSolve`
returns a solution (`gaussSolve_complete`). Used for the split's box inverse.
-/

namespace Risch.S2b.RadDyn

variable {F : Type} [Field F] [DecidableEq F]

/-- The dot product of two lists (truncated at the shorter). -/
def dotL (a b : List F) : F := ((a.zip b).map fun p => p.1 * p.2).sum

theorem dotL_nil_right (a : List F) : dotL a [] = 0 := by simp [dotL]

theorem dotL_cons (x y : F) (a b : List F) : dotL (x :: a) (y :: b) = x * y + dotL a b := by
  simp [dotL]

theorem foldl_dot (a b : List F) (z : F) :
    (a.zip b).foldl (fun acc ab => acc + ab.1 * ab.2) z = z + dotL a b := by
  induction a generalizing b z with
  | nil => simp [dotL]
  | cons x a ih =>
    cases b with
    | nil => simp [dotL]
    | cons y b => rw [List.zip_cons_cons, List.foldl_cons, ih, dotL_cons]; ring

/-- `r − s·pr` entrywise (as the elimination step). -/
theorem dotL_zip_sub (r pr x : List F) (s : F) (hl : r.length = pr.length) :
    dotL ((r.zip pr).map fun ab => ab.1 - s * ab.2) x = dotL r x - s * dotL pr x := by
  induction r generalizing pr x with
  | nil => cases pr with
    | nil => simp [dotL]
    | cons _ _ => simp at hl
  | cons a r ih =>
    cases pr with
    | nil => simp at hl
    | cons b pr =>
      cases x with
      | nil => simp [dotL]
      | cons y x =>
        simp only [List.zip_cons_cons, List.map_cons, dotL_cons]
        rw [ih pr x (by simpa using hl)]; ring

theorem dotL_map_div (r x : List F) (d : F) : dotL (r.map (· / d)) x = dotL r x / d := by
  induction r generalizing x with
  | nil => simp [dotL]
  | cons a r ih =>
    cases x with
    | nil => simp [dotL]
    | cons y x => simp only [List.map_cons, dotL_cons, ih]; ring

theorem dotL_dropLast : ∀ (a b : List F), a.length = b.length + 1 → dotL a b = dotL a.dropLast b
  | [_], [], _ => by simp [dotL]
  | x :: y :: a, w :: b, h => by
    rw [List.dropLast_cons_cons, dotL_cons, dotL_cons, dotL_dropLast (y :: a) b (by simpa using h)]
  | [], _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h

theorem getLastD_eq_getD (l : List F) : l.getLastD 0 = l.getD (l.length - 1) 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

theorem getLastD_zip_map (f : F × F → F) (r p : List F) (hl : r.length = p.length) (hne : r ≠ []) :
    ((r.zip p).map f).getLastD 0 = f (r.getLastD 0, p.getLastD 0) := by
  have hpos : 0 < r.length := List.length_pos_iff.mpr hne
  rw [getLastD_eq_getD, getLastD_eq_getD, getLastD_eq_getD]
  simp only [List.length_map, List.length_zip, ← hl, min_self]
  rw [List.getD_eq_getElem _ _ (by simp [← hl]; omega), List.getElem_map, List.getElem_zip,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

theorem mem_eraseIdx_or {α : Type} {l : List α} {i : ℕ} (hi : i < l.length) {r : α} (hr : r ∈ l) :
    r = l[i] ∨ r ∈ l.eraseIdx i := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
  by_cases hji : j = i
  · subst hji; exact Or.inl rfl
  · right
    rw [List.mem_iff_getElem]
    by_cases hlt : j < i
    · exact ⟨j, by rw [List.length_eraseIdx_of_lt hi]; omega, by rw [List.getElem_eraseIdx]; simp [hlt]⟩
    · refine ⟨j - 1, by rw [List.length_eraseIdx_of_lt hi]; omega, ?_⟩
      rw [List.getElem_eraseIdx]
      simp only [show ¬ j - 1 < i by omega, dite_false]
      congr 1; omega

theorem getLastD_map_div (t : List F) (a d : F) : (t.map (· / d)).getLastD (a / d) = t.getLastD a / d := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => simp only [List.map_cons, List.getLastD_cons]; exact ih b

/-- **`gaussSolve`'s completeness**: on `c` augmented rows of length `c + 1` whose coefficient
matrix has trivial kernel, it finds a solution. -/
theorem gaussSolve_complete : ∀ (c : ℕ) (rows : List (List F)), rows.length = c →
    (∀ r ∈ rows, r.length = c + 1) →
    (∀ x : List F, x.length = c → (∀ r ∈ rows, dotL r x = 0) → ∀ v ∈ x, v = 0) →
    ∃ z, gaussSolve c rows = some z ∧ z.length = c ∧ ∀ r ∈ rows, dotL r z = r.getLastD 0
  | 0, rows, hl, hr, _ => by
    refine ⟨[], rfl, rfl, fun r hr' => ?_⟩
    rw [List.length_eq_zero_iff.mp hl] at hr'; simp at hr'
  | c + 1, rows, hl, hr, hk => by
    -- a pivot exists
    obtain ⟨i, hi⟩ : ∃ i, rows.findIdx? (fun r => r.headD 0 ≠ 0) = some i := by
      cases h : rows.findIdx? (fun r => r.headD 0 ≠ 0) with
      | some i => exact ⟨i, rfl⟩
      | none =>
        exfalso
        have h0 : ∀ r ∈ rows, r.headD 0 = 0 := by
          intro r hr'
          have := List.findIdx?_eq_none_iff.mp h r hr'
          simpa using this
        have := hk (1 :: List.replicate c 0) (by simp) (fun r hr' => by
          have hrl := hr r hr'
          cases r with
          | nil => simp at hrl
          | cons a r =>
            have ha : a = 0 := by simpa using h0 _ hr'
            rw [dotL_cons, ha, zero_mul, zero_add]
            unfold dotL
            refine List.sum_eq_zero fun y hy => ?_
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
            have := (List.of_mem_zip hp).2
            simp [List.eq_of_mem_replicate this]) 1 List.mem_cons_self
        exact one_ne_zero this
    obtain ⟨hil, hip, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    simp only [decide_eq_true_eq, ne_eq] at hip
    set pr := rows.getD i []
    have hpr : pr = rows[i] := List.getD_eq_getElem _ _ hil
    have hprl : pr.length = c + 2 := by rw [hpr]; exact hr _ (List.getElem_mem hil)
    set d := pr.headD 0
    have hd : d ≠ 0 := by simp only [d, hpr]; exact hip
    set pr' := pr.map (· / d)
    set rest := (rows.eraseIdx i).map fun r => (r.zip pr').map fun ab => ab.1 - r.headD 0 * ab.2
    have hrestl : (rest.map List.tail).length = c := by
      simp only [rest, List.length_map, List.length_eraseIdx_of_lt hil, hl]; omega
    have hrestr : ∀ r ∈ rest.map List.tail, r.length = c + 1 := by
      intro r hr'
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hr0
      have := hr r1 (List.mem_of_mem_eraseIdx hr1)
      simp [this, pr', hprl]
    have hpr'l : pr'.length = c + 2 := by simp [pr', hprl]
    -- the tail rows: entrywise `r.tail − r.head·pr'.tail`
    have htail : ∀ r : List F, ((r.zip pr').map fun ab => ab.1 - r.headD 0 * ab.2).tail =
        (r.tail.zip pr'.tail).map fun ab => ab.1 - r.headD 0 * ab.2 := by
      intro r
      cases r with
      | nil => simp
      | cons a r =>
        obtain ⟨b, p', hb⟩ : ∃ b p', pr' = b :: p' := by
          cases hh : pr' with
          | nil => rw [hh] at hpr'l; simp at hpr'l
          | cons b p' => exact ⟨b, p', rfl⟩
        rw [hb]; simp
    have hdiv : pr'.tail = pr.tail.map (· / d) := by
      simp only [pr']; cases pr <;> rfl
    have hpr'head : pr = d :: pr.tail := by
      cases hh : pr with
      | nil => rw [hh] at hprl; simp at hprl
      | cons a t => simp [d, hh]
    -- trivial kernel below
    have hk' : ∀ y : List F, y.length = c → (∀ r ∈ rest.map List.tail, dotL r y = 0) → ∀ v ∈ y, v = 0 := by
      intro y hy hry
      have hx := hk ((-dotL pr'.tail y) :: y) (by simp [hy]) (fun r hr' => by
        rcases mem_eraseIdx_or hil hr' with rfl | hre
        · rw [← hpr, hpr'head, dotL_cons, hdiv, dotL_map_div]
          field_simp
          ring
        · have hrl := hr r (List.mem_of_mem_eraseIdx hre)
          have h0 := hry _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hre, rfl⟩, rfl⟩)
          rw [htail, dotL_zip_sub _ _ _ _ (by simp [hrl, hpr'l])] at h0
          cases r with
          | nil => simp at hrl
          | cons a r =>
            simp only [List.tail_cons, List.headD_cons] at h0
            rw [dotL_cons]
            linear_combination h0)
      exact fun v hv => hx v (List.mem_cons_of_mem _ hv)
    obtain ⟨sub, hsub, hsubl, hsubr⟩ := gaussSolve_complete c (rest.map List.tail) hrestl hrestr hk'
    have htl : pr'.tail.length = c + 1 := by simp [hpr'l]
    refine ⟨(pr'.tail.getLastD 0 - dotL pr'.tail.dropLast sub) :: sub, ?_, by simp [hsubl], ?_⟩
    · rw [gaussSolve]
      simp only [bind, Option.bind, hi, pure]
      rw [show rows.getD i [] = pr from rfl]
      rw [hsub]
      simp only [foldl_dot, zero_add, pr']
      rfl
    · have hz0 : dotL pr'.tail sub = dotL pr'.tail.dropLast sub := dotL_dropLast _ _ (by rw [htl, hsubl])
      have hlast : pr'.tail.getLastD 0 = pr.getLastD 0 / d := by
        rw [hdiv]
        rw [hpr'head]
        simp only [List.tail_cons]
        cases ht : pr.tail with
        | nil => rw [hpr'head, ht] at hprl; simp at hprl
        | cons a t =>
          rw [List.getLastD_cons]
          simp only [List.map_cons, List.getLastD_cons]
          exact getLastD_map_div t a d
      intro r hr'
      rcases mem_eraseIdx_or hil hr' with rfl | hre
      · rw [← hpr, hpr'head, dotL_cons]
        have h1 : dotL pr.tail sub = d * dotL pr'.tail sub := by
          rw [hdiv, dotL_map_div]; field_simp
        rw [h1, hz0, hlast, ← hpr'head]
        field_simp
        ring
      · have hrl := hr r (List.mem_of_mem_eraseIdx hre)
        have h0 := hsubr _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hre, rfl⟩, rfl⟩)
        rw [htail, dotL_zip_sub _ _ _ _ (by simp [hrl, hpr'l])] at h0
        cases r with
        | nil => simp at hrl
        | cons a r =>
          simp only [List.tail_cons, List.headD_cons] at h0
          rw [getLastD_zip_map _ _ _ (by simp at hrl; simp [hrl, hpr'l]) (by
            intro h; rw [h] at hrl; simp at hrl)] at h0
          simp only at h0
          rw [dotL_cons, ← hz0]
          have hlr : (a :: r).getLastD 0 = r.getLastD 0 := by
            cases r with
            | nil => simp at hrl
            | cons b r => rfl
          rw [hlr]
          linear_combination h0

end Risch.S2b.RadDyn

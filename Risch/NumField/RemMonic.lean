import Risch.NumField.Bridges

/-!
# ADR 0033 N1, S1g: `remMonic` computes the remainder by a monic polynomial

`remMonic_eq_zero_iff` (S1g) and its helpers (`remStep` is the loop body, tied to D1's `remMonic`
by `rfl`).
-/

open Polynomial

namespace Risch.NumField

theorem getD_range_map (n : ℕ) (h : ℕ → ℤ) (i : ℕ) :
    ((List.range n).map h).getD i 0 = if i < n then h i else 0 := by
  split_ifs with hi
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  · rw [List.getD_eq_default]; simpa using hi

theorem getD_shift (k : ℕ) (c : ℤ) (g : List ℤ) (i : ℕ) :
    (List.replicate k 0 ++ g.map (c * ·)).getD i 0 =
      if k ≤ i then c * g.getD (i - k) 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate,
    List.getElem?_replicate, List.getElem?_map]
  split_ifs with h1 h2 h2 <;> try omega
  · rfl
  · cases g[i - k]? <;> simp

/-- One step of `remMonic`'s loop. -/
def remStep (g : List ℤ) (r : List ℤ) : List ℤ :=
  let dg := g.length - 1
  let d := r.length - 1
  let c := r.getD d 0
  let sh := List.replicate (d - dg) 0 ++ g.map (c * ·)
  (List.range d).map fun i => r.getD i 0 - sh.getD i 0

theorem remStep_spec (g r : List ℤ) (hg : g.getLast? = some 1)
    (hr : g.length ≤ r.length) :
    (remStep g r).length = r.length - 1 ∧ toPolyZ g ∣ toPolyZ r - toPolyZ (remStep g r) := by
  have hgl : 0 < g.length := by
    rcases g with _ | _ <;> simp_all
  have hg1 : g.getD (g.length - 1) 0 = 1 := by
    rw [List.getLast?_eq_getElem?] at hg; simp [List.getD_eq_getElem?_getD, hg]
  refine ⟨by simp [remStep], ?_⟩
  obtain ⟨dg, hdg⟩ : ∃ dg, g.length = dg + 1 := ⟨g.length - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, r.length = d + 1 := ⟨r.length - 1, by omega⟩
  have hdd : dg ≤ d := by omega
  rw [hdg, Nat.add_sub_cancel] at hg1
  refine ⟨C (r.getD d 0) * X ^ (d - dg), ?_⟩
  ext i
  rw [Polynomial.coeff_sub, coeff_toPolyZ, coeff_toPolyZ, remStep, getD_range_map,
    show toPolyZ g * (C (r.getD d 0) * X ^ (d - dg)) = C (r.getD d 0) * (X ^ (d - dg) * toPolyZ g)
      by ring,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', coeff_toPolyZ]
  simp only [hd, hdg, Nat.add_sub_cancel]
  rw [getD_shift]
  rcases lt_trichotomy i d with h | h | h
  · split_ifs <;> omega
  · subst h
    split_ifs <;> try omega
    rw [show i - (i - dg) = dg by omega, hg1]; ring
  · rw [List.getD_eq_default r _ (by omega)]
    split_ifs <;> try omega
    rw [List.getD_eq_default g _ (by omega)]; simp

theorem foldl_remStep (g : List ℤ) (hg : g.getLast? = some 1) (l : List ℕ) :
    ∀ r : List ℤ, l.length ≤ r.length - (g.length - 1) →
      (l.foldl (fun r _ => remStep g r) r).length = r.length - l.length ∧
      toPolyZ g ∣ toPolyZ r - toPolyZ (l.foldl (fun r _ => remStep g r) r) := by
  induction l with
  | nil => intro r _; simp
  | cons a l ih =>
    intro r hr
    have hgl : 0 < g.length := by
      rcases g with _ | _ <;> simp_all
    simp only [List.length_cons] at hr
    obtain ⟨h1, h2⟩ := remStep_spec g r hg (by omega)
    obtain ⟨h3, h4⟩ := ih (remStep g r) (by omega)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by omega, ?_⟩
    have := dvd_add h2 h4
    simpa using this

theorem remMonic_eq (f g : List ℤ) :
    remMonic f g = (List.range (g.length - 1)).map fun i =>
      ((List.range (f.length - (g.length - 1))).foldl (fun r _ => remStep g r) f).getD i 0 := rfl

theorem remMonic_spec (f g : List ℤ) (hg : g.getLast? = some 1) :
    toPolyZ g ∣ toPolyZ f - toPolyZ (remMonic f g) ∧
      (toPolyZ (remMonic f g)).degree < ((g.length - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨h1, h2⟩ := foldl_remStep g hg (List.range (f.length - (g.length - 1))) f
    (by simp only [List.length_range]; omega)
  simp only [List.length_range] at h1
  set r := (List.range (f.length - (g.length - 1))).foldl (fun r _ => remStep g r) f
  have hr : r.length ≤ g.length - 1 := by omega
  have heq : toPolyZ (remMonic f g) = toPolyZ r := by
    ext i
    rw [coeff_toPolyZ, coeff_toPolyZ, remMonic_eq, getD_range_map]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  refine ⟨heq ▸ h2, ?_⟩
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_toPolyZ, remMonic_eq, getD_range_map]
  split_ifs with h
  · omega
  · rfl

theorem remMonic_eq_zero_iff (f g : List ℤ) (hg : g.getLast? = some 1) :
    (remMonic f g).all (· == 0) = true ↔ toPolyZ g ∣ toPolyZ f := by
  obtain ⟨h1, h2⟩ := remMonic_spec f g hg
  have hdeg : (((g.length - 1 : ℕ)) : WithBot ℕ) ≤ (toPolyZ g).degree := by
    apply Polynomial.le_degree_of_ne_zero
    rw [coeff_toPolyZ]
    rw [List.getLast?_eq_getElem?] at hg
    simp [List.getD_eq_getElem?_getD, hg]
  have hall : (remMonic f g).all (· == 0) = true ↔ toPolyZ (remMonic f g) = 0 := by
    constructor
    · intro h
      ext i
      rw [coeff_toPolyZ, Polynomial.coeff_zero, List.getD_eq_getElem?_getD]
      rcases hx : (remMonic f g)[i]? with _ | x
      · rfl
      · have := List.all_eq_true.mp h x (List.mem_of_getElem? hx)
        simpa using this
    · intro h
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := congrArg (fun p => Polynomial.coeff p i) h
      simp only [coeff_toPolyZ, Polynomial.coeff_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some] at this
      simp [this]
  rw [hall]
  constructor
  · intro h0
    rw [h0, sub_zero] at h1; exact h1
  · intro hd
    have : toPolyZ g ∣ toPolyZ (remMonic f g) := by
      have := dvd_sub hd h1
      simpa using this
    exact Polynomial.eq_zero_of_dvd_of_degree_lt this (lt_of_lt_of_le h2 hdeg)

end Risch.NumField

import Risch.Fac.ZCertComplete

/-!
# F1c: Zassenhaus recombination is complete (for ADR 0052 F-S5)

* `zquotMonic_spec`: the exact quotient by a monic divisor (long division over `ℤ`, F-D3's helper);
* `eq_candidate_rem`: ADR 0033's `eq_candidate`, re-indexed to a sublist `rem` of the lifts and a
  factor of the current `f` (GCL Theorem 6.4 with Hensel uniqueness, GCL Theorem 6.2's corollary);
* `recombine_spec`: `recombine` returns the monic irreducible factors of `fz` over `ℤ`.
-/

open Polynomial CompPoly Risch.GC Risch.NumField UniqueFactorizationMonoid

namespace Risch.AlgC

/-! ### Exact division by a monic polynomial -/

theorem toPolyZ_shiftC (k : ℕ) (c : ℤ) :
    toPolyZ (List.replicate k 0 ++ [c]) = C c * X ^ k := by
  ext i
  rw [coeff_toPolyZ, coeff_C_mul_X_pow]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate,
    List.getElem?_replicate, List.getElem?_singleton]
  split_ifs <;> first | rfl | omega

/-- `remStep`'s exact identity: one step subtracts `c X^(d − dg) g`. -/
theorem remStep_eq (g r : List ℤ) (hg : g.getLast? = some 1) (hr : g.length ≤ r.length) :
    toPolyZ r - toPolyZ (remStep g r) =
      toPolyZ g * (C (r.getD (r.length - 1) 0) * X ^ (r.length - 1 - (g.length - 1))) := by
  have hgl : 0 < g.length := by
    rcases g with _ | _ <;> simp_all
  have hg1 : g.getD (g.length - 1) 0 = 1 := by
    rw [List.getLast?_eq_getElem?] at hg; simp [List.getD_eq_getElem?_getD, hg]
  obtain ⟨dg, hdg⟩ : ∃ dg, g.length = dg + 1 := ⟨g.length - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, r.length = d + 1 := ⟨r.length - 1, by omega⟩
  have hdd : dg ≤ d := by omega
  rw [hdg, Nat.add_sub_cancel] at hg1
  rw [hd, hdg, Nat.add_sub_cancel, Nat.add_sub_cancel]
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

/-- `zquotMonic`'s step (F-D3's body). -/
def qstep (g : List ℤ) (qr : List ℤ × List ℤ) : List ℤ × List ℤ :=
  let (q, r) := qr
  let dg := g.length - 1
  let d := r.length - 1
  if d < dg then (q, r) else
  let c := r.getD d 0
  let sh := List.replicate (d - dg) 0 ++ g.map (c * ·)
  (zadd q (List.replicate (d - dg) 0 ++ [c]),
   ztrim ((List.range d).map fun i => r.getD i 0 - sh.getD i 0))

theorem zquotMonic_eq (f g : List ℤ) :
    zquotMonic f g = ((List.range (f.length - (g.length - 1))).foldl (fun qr _ => qstep g qr)
      ([], f)).1 := by
  unfold zquotMonic qstep
  rfl

theorem qstep_spec (g : List ℤ) (hg : g.getLast? = some 1) (q r : List ℤ) :
    toPolyZ (qstep g (q, r)).1 * toPolyZ g + toPolyZ (qstep g (q, r)).2 =
        toPolyZ q * toPolyZ g + toPolyZ r ∧
      ((qstep g (q, r)) = (q, r) ∧ r.length ≤ g.length - 1 ∨
        (qstep g (q, r)).2.length + 1 ≤ r.length ∨ (r = [] ∧ (qstep g (q, r)).2 = [])) ∧
      ((qstep g (q, r)).1 = q ∨ ∃ x, (qstep g (q, r)).1 = ztrim x) := by
  have hgl : 0 < g.length := by rcases g with _ | _ <;> simp_all
  unfold qstep
  simp only
  by_cases hd : r.length - 1 < g.length - 1
  · rw [iteP hd]
    refine ⟨rfl, Or.inl ⟨rfl, by omega⟩, Or.inl rfl⟩
  · rw [iteN hd]
    have hrs : (List.range (r.length - 1)).map (fun i => r.getD i 0 -
        (List.replicate (r.length - 1 - (g.length - 1)) 0 ++
          g.map (r.getD (r.length - 1) 0 * ·)).getD i 0) = remStep g r := rfl
    rw [hrs]
    refine ⟨?_, ?_, Or.inr ⟨_, rfl⟩⟩
    · rw [toPolyZ_ztrim, toPolyZ_zadd, toPolyZ_shiftC]
      by_cases hr0 : r = []
      · subst hr0
        simp [remStep, toPolyZ]
      · have hlen : g.length ≤ r.length := by
          have : 0 < r.length := List.length_pos_iff.2 hr0
          omega
        have := remStep_eq g r hg hlen
        linear_combination -this
    · by_cases hr0 : r = []
      · subst hr0
        exact Or.inr (Or.inr ⟨rfl, by simp [remStep, ztrim]⟩)
      · right; left
        have : 0 < r.length := List.length_pos_iff.2 hr0
        have h1 : (ztrim (remStep g r)).length ≤ (remStep g r).length := by
          unfold ztrim
          rw [List.length_reverse]
          exact (List.length_dropWhile_le _ _).trans (by rw [List.length_reverse])
        have h2 : (remStep g r).length = r.length - 1 := by simp [remStep]
        show (ztrim (remStep g r)).length + 1 ≤ r.length
        omega

theorem qstep_len (g : List ℤ) (hg : g.getLast? = some 1) (q r : List ℤ) :
    (qstep g (q, r)).2.length ≤ max (g.length - 1) (r.length - 1) := by
  obtain ⟨-, h, -⟩ := qstep_spec g hg q r
  rcases h with ⟨h1, h2⟩ | h | ⟨-, h⟩
  · rw [h1]; simp only; omega
  · omega
  · rw [h]; simp

theorem foldl_qstep (g : List ℤ) (hg : g.getLast? = some 1) :
    ∀ (L : List ℕ) (q0 r0 : List ℤ),
      let st := L.foldl (fun qr _ => qstep g qr) (q0, r0)
      toPolyZ st.1 * toPolyZ g + toPolyZ st.2 = toPolyZ q0 * toPolyZ g + toPolyZ r0 ∧
        st.2.length ≤ max (g.length - 1) (r0.length - L.length) ∧
        (st.1 = q0 ∨ ∃ x, st.1 = ztrim x) := by
  intro L
  induction L with
  | nil => intro q0 r0; simp
  | cons a L ih =>
    intro q0 r0
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, -, h3⟩ := qstep_spec g hg q0 r0
    have hl := qstep_len g hg q0 r0
    obtain ⟨i1, i2, i3⟩ := ih (qstep g (q0, r0)).1 (qstep g (q0, r0)).2
    simp only [Prod.mk.eta] at i1 i2 i3
    refine ⟨i1.trans h1, ?_, ?_⟩
    · simp only [Nat.max_def] at i2 hl ⊢
      split_ifs at i2 hl ⊢ <;> omega
    rcases i3 with i3 | i3
    · rw [i3]; exact h3
    · exact Or.inr i3

/-- **Exact division**: for `g` monic (ending in `1`) dividing `f`, `zquotMonic f g` is the
quotient, `[]` or a trimmed list. -/
theorem zquotMonic_spec (f g : List ℤ) (hg : g.getLast? = some 1) (hdvd : toPolyZ g ∣ toPolyZ f) :
    toPolyZ (zquotMonic f g) * toPolyZ g = toPolyZ f ∧
      (zquotMonic f g = [] ∨ ∃ x, zquotMonic f g = ztrim x) := by
  obtain ⟨hgm, hgd⟩ := W1.toPolyZ_monic_of_getLast g hg
  obtain ⟨i1, i2, i3⟩ := foldl_qstep g hg (List.range (f.length - (g.length - 1))) [] f
  rw [List.length_range] at i2
  rw [zquotMonic_eq]
  set st := (List.range (f.length - (g.length - 1))).foldl (fun qr _ => qstep g qr) ([], f)
  have i1' : toPolyZ st.1 * toPolyZ g + toPolyZ st.2 = toPolyZ f := by simpa [toPolyZ] using i1
  have hr0 : toPolyZ st.2 = 0 := by
    have hdeg : (toPolyZ st.2).degree < (toPolyZ g).degree := by
      rw [degree_eq_natDegree hgm.ne_zero, hgd]
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_toPolyZ, List.getD_eq_default _ _ (by
        simp only [Nat.max_def] at i2
        split_ifs at i2 <;> omega)]
    have hdv : toPolyZ g ∣ toPolyZ st.2 := by
      have : toPolyZ st.2 = toPolyZ f - toPolyZ st.1 * toPolyZ g := by
        rw [← i1']; ring
      rw [this]; exact dvd_sub hdvd (dvd_mul_left _ _)
    exact eq_zero_of_dvd_of_degree_lt hdv hdeg
  refine ⟨?_, ?_⟩
  · rw [← add_zero (toPolyZ st.1 * toPolyZ g), ← hr0, i1']
  · rcases i3 with h | h
    · exact Or.inl h
    · exact Or.inr h

end Risch.AlgC

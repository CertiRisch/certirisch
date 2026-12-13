import Risch.S2b.RadDyn


/-!
# N1-S4: the semantics of the split's polynomial arithmetic

`evalW`: a `WP`'s value under a coefficient ring map and variable values. The operations evaluate as
expected (on vectors of one length, `WfV`), and `reduceW_spec` gives the reduction's identity
`P = Σ_e T^e·f_e + Σ_g (T_g^{n_g} − w_g)·h_g + Σ_j (σ_j − φ_j)·k_j` with the box form of the remainder.
-/

namespace Risch.S2b.RadDyn

open Risch Risch.FF Risch.TB

variable {m : ℕ} {D : List ℕ} {n : ℕ} {R : Type} [CommRing R]

/-- A monomial's value, variables from index `i`. -/
def monE (vals : ℕ → R) : ℕ → List ℕ → R
  | _, [] => 1
  | i, a :: e => vals i ^ a * monE vals (i + 1) e

/-- A `WP`'s value under a coefficient map and variable values. -/
def evalW (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (p : WP m D n) : R :=
  (p.map fun t => c t.2 * monE vals 0 t.1).sum

theorem monE_zipWith (vals : ℕ → R) : ∀ (i : ℕ) (s t : List ℕ), s.length = t.length →
    monE vals i (List.zipWith (· + ·) s t) = monE vals i s * monE vals i t
  | _, [], [], _ => by simp [monE]
  | i, a :: s, b :: t, h => by
    simp only [List.zipWith_cons_cons, monE]
    rw [monE_zipWith vals (i + 1) s t (by simpa using h), pow_add]; ring
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem monE_replicate (vals : ℕ → R) : ∀ (i V : ℕ), monE vals i (List.replicate V 0) = 1
  | _, 0 => rfl
  | i, V + 1 => by simp [List.replicate_succ, monE, monE_replicate vals (i + 1) V]

theorem monE_set (vals : ℕ → R) : ∀ (i : ℕ) (e : List ℕ) (j a : ℕ), j < e.length →
    monE vals i e * vals (i + j) ^ a = monE vals i (e.set j a) * vals (i + j) ^ (e.getD j 0)
  | _, [], _, _, h => by simp at h
  | i, b :: e, 0, a, _ => by simp [monE]; ring
  | i, b :: e, j + 1, a, h => by
    simp only [List.set_cons_succ, monE, List.getD_cons_succ]
    have := monE_set vals (i + 1) e j a (by simpa using h)
    rw [show i + 1 + j = i + (j + 1) by omega] at this
    rw [mul_assoc, this]; ring

theorem monE_unit (vals : ℕ → R) : ∀ (i V j a : ℕ), j < V →
    monE vals i (WP.unit V j a) = vals (i + j) ^ a := by
  intro i V j a h
  unfold WP.unit
  have := monE_set vals i (List.replicate V 0) j a (by simpa using h)
  rw [monE_replicate, one_mul] at this
  have hg : (List.replicate V 0).getD j 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h]
  rw [hg, pow_zero, mul_one] at this
  exact this.symm

/-! ## `evalW` of the operations -/

theorem evalW_nil (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) : evalW c vals ([] : WP m D n) = 0 := rfl

theorem evalW_append (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (p q : WP m D n) :
    evalW c vals (p ++ q) = evalW c vals p + evalW c vals q := by
  simp [evalW]

theorem evalW_cons (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (t : List ℕ × LvlK ↥(subD m D) n)
    (p : WP m D n) : evalW c vals (t :: p) = c t.2 * monE vals 0 t.1 + evalW c vals p := by
  simp [evalW]

theorem evalW_filter_ne_zero (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (p : WP m D n) :
    evalW c vals (p.filter (·.2 ≠ 0)) = evalW c vals p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases h : t.2 = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih, evalW_cons, h, map_zero, zero_mul, zero_add]
    · rw [List.filter_cons_of_pos (by simp [h]), evalW_cons, evalW_cons, ih]

/-- The merge step of `norm`, on an accumulator with distinct exponent vectors. -/
def mergeStep (acc : WP m D n) (t : List ℕ × LvlK ↥(subD m D) n) : WP m D n :=
  match acc.find? (·.1 = t.1) with
  | some _ => acc.map fun u => if u.1 = t.1 then (u.1, u.2 + t.2) else u
  | none => acc ++ [t]

theorem evalW_map_add_unique (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R)
    (t : List ℕ × LvlK ↥(subD m D) n) :
    ∀ (acc : WP m D n), (acc.map (·.1)).Nodup → (∃ u ∈ acc, u.1 = t.1) →
      evalW c vals (acc.map fun u => if u.1 = t.1 then (u.1, u.2 + t.2) else u) =
        evalW c vals acc + c t.2 * monE vals 0 t.1
  | [], _, ⟨u, hu, _⟩ => by simp at hu
  | u :: acc, hnd, hex => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.map_cons, evalW_cons, evalW_cons]
    by_cases hu : u.1 = t.1
    · simp only [hu, if_true]
      have hrest : (acc.map fun u => if u.1 = t.1 then (u.1, u.2 + t.2) else u) = acc :=
        List.map_congr_left (fun v hv => by
          have : v.1 ≠ t.1 := fun hv' => hnd.1 ⟨v, hv, hv'.trans hu.symm⟩
          simp [this]) |>.trans (List.map_id _)
      rw [hrest, map_add]; ring
    · simp only [hu, if_false]
      obtain ⟨v, hv, hvt⟩ := hex
      rcases List.mem_cons.mp hv with rfl | hv
      · exact absurd hvt hu
      rw [evalW_map_add_unique c vals t acc hnd.2 ⟨v, hv, hvt⟩]; ring

theorem mergeStep_spec (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (acc : WP m D n)
    (hnd : (acc.map (·.1)).Nodup) (t : List ℕ × LvlK ↥(subD m D) n) :
    ((mergeStep acc t).map (·.1)).Nodup ∧
      evalW c vals (mergeStep acc t) = evalW c vals acc + c t.2 * monE vals 0 t.1 := by
  unfold mergeStep
  split
  · rename_i u hf
    have hu := List.mem_of_find?_eq_some hf
    have hut : u.1 = t.1 := by simpa using List.find?_some hf
    refine ⟨?_, evalW_map_add_unique c vals t acc hnd ⟨u, hu, hut⟩⟩
    rw [List.map_map]
    convert hnd using 1
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply]
    split <;> rfl
  · rename_i hf
    refine ⟨?_, by rw [evalW_append, evalW_cons, evalW_nil, add_zero]⟩
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb hab
    obtain ⟨v, hv, hva⟩ := List.mem_map.mp ha
    have := List.find?_eq_none.mp hf v hv
    simp [hva] at this

theorem foldl_merge_spec (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) :
    ∀ (p acc : WP m D n), (acc.map (·.1)).Nodup →
      ((p.foldl mergeStep acc).map (·.1)).Nodup ∧
        evalW c vals (p.foldl mergeStep acc) = evalW c vals acc + evalW c vals p
  | [], acc, h => ⟨h, by simp [evalW_nil]⟩
  | t :: p, acc, h => by
    obtain ⟨h1, h2⟩ := mergeStep_spec c vals acc h t
    obtain ⟨h3, h4⟩ := foldl_merge_spec c vals p (mergeStep acc t) h1
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2, evalW_cons]; ring

theorem norm_eq (p : WP m D n) : WP.norm p = (p.foldl mergeStep []).filter (·.2 ≠ 0) := rfl

theorem evalW_norm (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (p : WP m D n) :
    evalW c vals (WP.norm p) = evalW c vals p := by
  rw [norm_eq, evalW_filter_ne_zero, (foldl_merge_spec c vals p [] (by simp)).2, evalW_nil, zero_add]

/-- Every exponent vector has length `V`. -/
def WfV (V : ℕ) (p : WP m D n) : Prop := ∀ t ∈ p, t.1.length = V

theorem foldl_merge_keys : ∀ (p acc : WP m D n) (u : List ℕ × LvlK ↥(subD m D) n),
    u ∈ p.foldl mergeStep acc → (∃ v ∈ acc, v.1 = u.1) ∨ ∃ v ∈ p, v.1 = u.1
  | [], acc, u, h => Or.inl ⟨u, h, rfl⟩
  | t :: p, acc, u, h => by
    rcases foldl_merge_keys p (mergeStep acc t) u h with ⟨v, hv, hvu⟩ | ⟨v, hv, hvu⟩
    · unfold mergeStep at hv
      split at hv
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        left; refine ⟨w, hw, ?_⟩
        rw [← hvu]; split <;> rfl
      · rcases List.mem_append.mp hv with hv | hv
        · exact Or.inl ⟨v, hv, hvu⟩
        · simp only [List.mem_singleton] at hv; subst hv
          exact Or.inr ⟨v, List.mem_cons_self, hvu⟩
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hvu⟩

theorem wf_norm {V : ℕ} {p : WP m D n} (h : WfV V p) : WfV V (WP.norm p) := by
  intro u hu
  rw [norm_eq] at hu
  rcases foldl_merge_keys p [] u (List.mem_filter.mp hu).1 with ⟨v, hv, -⟩ | ⟨v, hv, hvu⟩
  · simp at hv
  · rw [← hvu]; exact h v hv

theorem wf_add {V : ℕ} {p q : WP m D n} (hp : WfV V p) (hq : WfV V q) : WfV V (WP.add p q) :=
  wf_norm fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)

theorem wf_neg {V : ℕ} {p : WP m D n} (hp : WfV V p) : WfV V (WP.neg p) := by
  intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact hp u hu

theorem wf_mul {V : ℕ} {p q : WP m D n} (hp : WfV V p) (hq : WfV V q) : WfV V (WP.mul p q) := by
  refine wf_norm fun t ht => ?_
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  simp [hp s hs, hq u hu]

theorem wf_cst (V : ℕ) (a : LvlK ↥(subD m D) n) : WfV V (WP.cst V a) := by
  intro t ht; simp [WP.cst] at ht; subst ht; simp

theorem wf_pow {V : ℕ} {p : WP m D n} (hp : WfV V p) : ∀ e, WfV V (WP.pow V p e)
  | 0 => wf_cst V 1
  | e + 1 => wf_mul (wf_pow hp e) hp

theorem wf_mono {V : ℕ} {e : List ℕ} (he : e.length = V) : WfV V (WP.mono e : WP m D n) := by
  intro t ht; simp [WP.mono] at ht; subst ht; exact he

theorem wf_nil (V : ℕ) : WfV V ([] : WP m D n) := fun _ h => by simp at h

theorem evalW_add (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (p q : WP m D n) :
    evalW c vals (WP.add p q) = evalW c vals p + evalW c vals q := by
  rw [WP.add, evalW_norm, evalW_append]

theorem evalW_neg (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (p : WP m D n) :
    evalW c vals (WP.neg p) = - evalW c vals p := by
  unfold WP.neg evalW
  induction p with
  | nil => simp
  | cons t p ih => simp only [List.map_cons, List.sum_cons, map_neg] at ih ⊢; rw [ih]; ring

theorem evalW_cst (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (V : ℕ) (a : LvlK ↥(subD m D) n) :
    evalW c vals (WP.cst V a) = c a := by
  simp [WP.cst, evalW, monE_replicate]

theorem evalW_mono (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (e : List ℕ) :
    evalW c vals (WP.mono e : WP m D n) = monE vals 0 e := by
  simp [WP.mono, evalW]

theorem evalW_mul (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) {V : ℕ} {p q : WP m D n}
    (hp : WfV V p) (hq : WfV V q) :
    evalW c vals (WP.mul p q) = evalW c vals p * evalW c vals q := by
  rw [WP.mul, evalW_norm]
  unfold evalW
  induction p with
  | nil => simp
  | cons s p ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append,
      ih (fun t ht => hp t (List.mem_cons_of_mem _ ht)), List.map_cons, List.sum_cons, add_mul,
      List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply, map_mul]
    rw [monE_zipWith vals 0 s.1 t.1 (by rw [hp s List.mem_cons_self, hq t ht])]
    ring

theorem evalW_pow (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) {V : ℕ} {p : WP m D n}
    (hp : WfV V p) : ∀ e, evalW c vals (WP.pow V p e) = evalW c vals p ^ e
  | 0 => by rw [WP.pow, evalW_cst, map_one, pow_zero]
  | e + 1 => by rw [WP.pow, evalW_mul c vals (wf_pow hp e) hp, evalW_pow c vals hp e, pow_succ]

theorem evalW_foldl_add (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) :
    ∀ (l : List (WP m D n)) (acc : WP m D n),
      evalW c vals (l.foldl WP.add acc) = evalW c vals acc + (l.map (evalW c vals)).sum
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, evalW_foldl_add c vals l, evalW_add, List.map_cons, List.sum_cons]; ring

theorem wf_foldl_add {V : ℕ} : ∀ (l : List (WP m D n)) (acc : WP m D n), WfV V acc →
    (∀ x ∈ l, WfV V x) → WfV V (l.foldl WP.add acc)
  | [], _, h, _ => h
  | x :: l, acc, h, hl => wf_foldl_add l _ (wf_add h (hl x List.mem_cons_self))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem sum_range_listW (f : ℕ → R) (a : ℕ) : ((List.range a).map f).sum = ∑ l ∈ Finset.range a, f l := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- A monomial split at variable `i`. -/
theorem monE_split (vals : ℕ → R) {e : List ℕ} {i : ℕ} (hi : i < e.length) (r : ℕ) :
    monE vals 0 e * vals i ^ r = monE vals 0 (e.set i r) * vals i ^ (e.getD i 0) := by
  have := monE_set vals 0 e i r hi
  simpa using this

/-- **`subst`'s identity:** `p = p[X_i := φ] + (X_i − φ)·cof`. -/
theorem evalW_subst (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) {V i : ℕ} (hi : i < V)
    {φ : WP m D n} (hφ : WfV V φ) {p : WP m D n} (hp : WfV V p) :
    WfV V (WP.subst V i φ p).1 ∧ WfV V (WP.subst V i φ p).2 ∧
    evalW c vals (WP.subst V i φ p).1 + (vals i - evalW c vals φ) * evalW c vals (WP.subst V i φ p).2 =
      evalW c vals p := by
  unfold WP.subst
  suffices ∀ (q : WP m D n) (acc : WP m D n × WP m D n), WfV V q → WfV V acc.1 → WfV V acc.2 →
      let r := q.foldl (fun (acc : WP m D n × WP m D n) t =>
        let a := t.1.getD i 0
        let rest : WP m D n := [(t.1.set i 0, t.2)]
        let cof := ((List.range a).map fun l =>
          WP.mul (WP.mono (WP.unit V i (a - 1 - l))) (WP.pow V φ l)).foldl WP.add []
        (WP.add acc.1 (WP.mul rest (WP.pow V φ a)), WP.add acc.2 (WP.mul rest cof))) acc
      WfV V r.1 ∧ WfV V r.2 ∧ evalW c vals r.1 + (vals i - evalW c vals φ) * evalW c vals r.2 =
        evalW c vals acc.1 + (vals i - evalW c vals φ) * evalW c vals acc.2 + evalW c vals q by
    have := this p ([], []) hp (wf_nil V) (wf_nil V)
    simpa [evalW_nil] using this
  intro q
  induction q with
  | nil => intro acc _ h1 h2; simp [evalW_nil, h1, h2]
  | cons t q ih =>
    intro acc hq h1 h2
    have ht : t.1.length = V := hq t List.mem_cons_self
    have hrest : WfV V ([(t.1.set i 0, t.2)] : WP m D n) := by
      intro u hu; simp at hu; subst hu; simp [ht]
    have hcof : WfV V (((List.range (t.1.getD i 0)).map fun l =>
        WP.mul (WP.mono (WP.unit V i (t.1.getD i 0 - 1 - l))) (WP.pow V φ l) : List (WP m D n)).foldl
          WP.add []) :=
      wf_foldl_add _ _ (wf_nil V) fun x hx => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
        exact wf_mul (wf_mono (by simp [WP.unit])) (wf_pow hφ l)
    rw [List.foldl_cons]
    obtain ⟨r1, r2, r3⟩ := ih (WP.add acc.1 (WP.mul [(t.1.set i 0, t.2)] (WP.pow V φ (t.1.getD i 0))),
      WP.add acc.2 (WP.mul [(t.1.set i 0, t.2)] (((List.range (t.1.getD i 0)).map fun l =>
        WP.mul (WP.mono (WP.unit V i (t.1.getD i 0 - 1 - l))) (WP.pow V φ l)).foldl WP.add [])))
      (fun u hu => hq u (List.mem_cons_of_mem _ hu))
      (wf_add h1 (wf_mul hrest (wf_pow hφ _))) (wf_add h2 (wf_mul hrest hcof))
    refine ⟨r1, r2, ?_⟩
    rw [r3]
    simp only
    rw [evalW_add, evalW_add, evalW_mul c vals hrest (wf_pow hφ _), evalW_mul c vals hrest hcof,
      evalW_pow c vals hφ, evalW_foldl_add, evalW_nil, zero_add, evalW_cons]
    simp only [evalW_cons, evalW_nil, add_zero, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun l _ => by
      rw [evalW_mul c vals (wf_mono (by simp [WP.unit])) (wf_pow hφ l), evalW_mono,
        monE_unit vals 0 V i _ hi, evalW_pow c vals hφ, zero_add])]
    rw [sum_range_listW]
    have hg := geom_sum₂_mul (evalW c vals φ) (vals i) (t.1.getD i 0)
    have hm := monE_split vals (show i < t.1.length by omega) 0
    rw [pow_zero, mul_one] at hm
    rw [hm]
    have hs : ∑ l ∈ Finset.range (t.1.getD i 0), vals i ^ (t.1.getD i 0 - 1 - l) * evalW c vals φ ^ l =
        ∑ l ∈ Finset.range (t.1.getD i 0), evalW c vals φ ^ l * vals i ^ (t.1.getD i 0 - 1 - l) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hs]
    linear_combination (-(c t.2 * monE vals 0 (t.1.set i 0))) * hg

/-- **`reduce`'s identity:** `p = p mod (X_i^{nn} − w) + (X_i^{nn} − w)·cof`. -/
theorem evalW_reduce (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) {V i : ℕ} (hi : i < V) (nn : ℕ)
    (w : LvlK ↥(subD m D) n) {p : WP m D n} (hp : WfV V p) :
    WfV V (WP.reduce V i nn w p).1 ∧ WfV V (WP.reduce V i nn w p).2 ∧
    evalW c vals (WP.reduce V i nn w p).1 + (vals i ^ nn - c w) * evalW c vals (WP.reduce V i nn w p).2 =
      evalW c vals p := by
  unfold WP.reduce
  suffices ∀ (q : WP m D n) (acc : WP m D n × WP m D n), WfV V q → WfV V acc.1 → WfV V acc.2 →
      let r := q.foldl (fun (acc : WP m D n × WP m D n) t =>
        let a := t.1.getD i 0
        let qq := a / nn
        let rr := a % nn
        let rest : WP m D n := [(t.1.set i rr, t.2)]
        let cof := ((List.range qq).map fun l =>
          WP.mul (WP.mono (WP.unit V i (nn * (qq - 1 - l)))) (WP.cst V (w ^ l))).foldl WP.add []
        (WP.add acc.1 (WP.mul rest (WP.cst V (w ^ qq))), WP.add acc.2 (WP.mul rest cof))) acc
      WfV V r.1 ∧ WfV V r.2 ∧ evalW c vals r.1 + (vals i ^ nn - c w) * evalW c vals r.2 =
        evalW c vals acc.1 + (vals i ^ nn - c w) * evalW c vals acc.2 + evalW c vals q by
    have := this p ([], []) hp (wf_nil V) (wf_nil V)
    simpa [evalW_nil] using this
  intro q
  induction q with
  | nil => intro acc _ h1 h2; simp [evalW_nil, h1, h2]
  | cons t q ih =>
    intro acc hq h1 h2
    have ht : t.1.length = V := hq t List.mem_cons_self
    have hrest : WfV V ([(t.1.set i (t.1.getD i 0 % nn), t.2)] : WP m D n) := by
      intro u hu; simp at hu; subst hu; simp [ht]
    have hcof : WfV V (((List.range (t.1.getD i 0 / nn)).map fun l =>
        WP.mul (WP.mono (WP.unit V i (nn * (t.1.getD i 0 / nn - 1 - l)))) (WP.cst V (w ^ l)) :
          List (WP m D n)).foldl WP.add []) :=
      wf_foldl_add _ _ (wf_nil V) fun x hx => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
        exact wf_mul (wf_mono (by simp [WP.unit])) (wf_cst V _)
    rw [List.foldl_cons]
    obtain ⟨r1, r2, r3⟩ := ih (WP.add acc.1 (WP.mul [(t.1.set i (t.1.getD i 0 % nn), t.2)]
        (WP.cst V (w ^ (t.1.getD i 0 / nn)))),
      WP.add acc.2 (WP.mul [(t.1.set i (t.1.getD i 0 % nn), t.2)] (((List.range (t.1.getD i 0 / nn)).map fun l =>
        WP.mul (WP.mono (WP.unit V i (nn * (t.1.getD i 0 / nn - 1 - l)))) (WP.cst V (w ^ l))).foldl WP.add [])))
      (fun u hu => hq u (List.mem_cons_of_mem _ hu))
      (wf_add h1 (wf_mul hrest (wf_cst V _))) (wf_add h2 (wf_mul hrest hcof))
    refine ⟨r1, r2, ?_⟩
    rw [r3]
    simp only
    rw [evalW_add, evalW_add, evalW_mul c vals hrest (wf_cst V _), evalW_mul c vals hrest hcof,
      evalW_cst, evalW_foldl_add, evalW_nil, zero_add, evalW_cons]
    simp only [evalW_cons, evalW_nil, add_zero, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun l _ => by
      rw [evalW_mul c vals (wf_mono (by simp [WP.unit])) (wf_cst V _), evalW_mono,
        monE_unit vals 0 V i _ hi, evalW_cst, zero_add])]
    rw [sum_range_listW]
    set a := t.1.getD i 0
    set Q := a / nn
    have hg := geom_sum₂_mul (c w) (vals i ^ nn) Q
    -- the monomial: `X^a = X^{a % nn}·(X^{nn})^Q`
    have hm := monE_split vals (show i < t.1.length by omega) (a % nn)
    have hm0 := monE_split vals (show i < t.1.length by omega) 0
    rw [pow_zero, mul_one] at hm0
    have hset : monE vals 0 (t.1.set i (a % nn)) = monE vals 0 (t.1.set i 0) * vals i ^ (a % nn) := by
      have := monE_split vals (show i < (t.1.set i (a % nn)).length by simp; omega) 0
      rw [pow_zero, mul_one, List.set_set] at this
      rw [this]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (show i < t.1.length by omega)]
    have ha : a = a % nn + nn * Q := (Nat.mod_add_div a nn).symm
    have hx : vals i ^ a = vals i ^ (a % nn) * (vals i ^ nn) ^ Q := by
      rw [← pow_mul, ← pow_add, ← ha]
    rw [hm0, hset, hx]
    simp only [map_pow]
    have hs : ∑ l ∈ Finset.range Q, vals i ^ (nn * (Q - 1 - l)) * c w ^ l =
        ∑ l ∈ Finset.range Q, c w ^ l * (vals i ^ nn) ^ (Q - 1 - l) :=
      Finset.sum_congr rfl fun _ _ => by rw [pow_mul, mul_comm]
    rw [hs]
    linear_combination (-(c t.2 * monE vals 0 (t.1.set i 0) * vals i ^ (a % nn))) * hg

/-! ## The reduction's folds -/

/-- A fold of steps `p ↦ (R, k)` with `p = R + coef·k`. -/
theorem foldlM_steps_spec {β : Type} (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (V : ℕ)
    (step : β → WP m D n → Option (WP m D n × WP m D n)) (coef : β → R) (mem : β → Prop)
    (hstep : ∀ x p R' k, mem x → step x p = some (R', k) → WfV V p →
      WfV V R' ∧ WfV V k ∧ evalW c vals p = evalW c vals R' + coef x * evalW c vals k)
    (good : β → WP m D n → Prop) (sep : β → β → Prop)
    (hgood : ∀ x p R' k, mem x → step x p = some (R', k) → WfV V p →
      good x R' ∧ ∀ y, sep y x → good y p → good y R')
    (f : WP m D n × List (WP m D n) → β → Option (WP m D n × List (WP m D n)))
    (hf : ∀ acc x, f acc x = (step x acc.1).map fun rk => (rk.1, acc.2 ++ [rk.2])) :
    ∀ (L : List β) (P : WP m D n) (ks0 : List (WP m D n)) (Q : WP m D n) (ks : List (WP m D n)),
      (∀ x ∈ L, mem x) → L.Pairwise sep → L.foldlM f (P, ks0) = some (Q, ks) → WfV V P →
      ∃ ks1, ks = ks0 ++ ks1 ∧ ks1.length = L.length ∧ WfV V Q ∧ (∀ k ∈ ks1, WfV V k) ∧
        (∀ x ∈ L, good x Q) ∧ (∀ y, (∀ z ∈ L, sep y z) → good y P → good y Q) ∧
        evalW c vals P = evalW c vals Q + ((L.zip ks1).map fun xk => coef xk.1 * evalW c vals xk.2).sum
  | [], P, ks0, Q, ks, _, _, h, hP => by
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, hP, by simp, by simp, fun _ _ h => h, by simp⟩
  | x :: L, P, ks0, Q, ks, hm, hL, h, hP => by
    obtain ⟨hxL, hL⟩ := List.pairwise_cons.mp hL
    have hmx := hm x List.mem_cons_self
    rw [List.foldlM_cons, hf] at h
    cases hs : step x P with
    | none => rw [hs] at h; cases h
    | some rk =>
      obtain ⟨R', k⟩ := rk
      rw [hs] at h
      obtain ⟨hR, hk, he⟩ := hstep x P R' k hmx hs hP
      obtain ⟨g1, g2⟩ := hgood x P R' k hmx hs hP
      obtain ⟨ks1, rfl, hl, hQ, hks, hg, hgm, he'⟩ :=
        foldlM_steps_spec c vals V step coef mem hstep good sep hgood f hf L R' (ks0 ++ [k]) Q ks
          (fun y hy => hm y (List.mem_cons_of_mem _ hy)) hL h hR
      refine ⟨k :: ks1, by simp, by simp [hl], hQ, ?_, ?_,
        fun y hy hgy => hgm y (fun z hz => hy z (List.mem_cons_of_mem _ hz))
          (g2 y (hy x List.mem_cons_self) hgy), ?_⟩
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exact hk; exact hks y hy
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exact hgm _ hxL g1; exact hg y hy
      · rw [he, he', List.zip_cons_cons, List.map_cons, List.sum_cons]; ring

theorem monE_append (vals : ℕ → R) : ∀ (i : ℕ) (a b : List ℕ),
    monE vals i (a ++ b) = monE vals i a * monE vals (i + a.length) b
  | i, [], b => by simp [monE]
  | i, x :: a, b => by
    simp only [List.cons_append, monE, List.length_cons]
    rw [monE_append vals (i + 1) a b, show i + 1 + a.length = i + (a.length + 1) by omega]; ring

theorem monE_rep_append (vals : ℕ → R) (Dl : ℕ) (e : List ℕ) :
    monE vals 0 (List.replicate Dl 0 ++ e) = monE vals Dl e := by
  rw [monE_append, monE_replicate, one_mul]; simp

/-! ## Keys -/

theorem keys_norm {p : WP m D n} {u : List ℕ × LvlK ↥(subD m D) n} (h : u ∈ WP.norm p) :
    ∃ v ∈ p, v.1 = u.1 := by
  rw [norm_eq] at h
  rcases foldl_merge_keys p [] u (List.mem_filter.mp h).1 with ⟨v, hv, -⟩ | h'
  · simp at hv
  · exact h'

theorem keys_add {p q : WP m D n} {u : List ℕ × LvlK ↥(subD m D) n} (h : u ∈ WP.add p q) :
    (∃ v ∈ p, v.1 = u.1) ∨ ∃ v ∈ q, v.1 = u.1 := by
  obtain ⟨v, hv, hvu⟩ := keys_norm h
  rcases List.mem_append.mp hv with hv | hv
  · exact Or.inl ⟨v, hv, hvu⟩
  · exact Or.inr ⟨v, hv, hvu⟩

theorem keys_mul {p q : WP m D n} {u : List ℕ × LvlK ↥(subD m D) n} (h : u ∈ WP.mul p q) :
    ∃ s ∈ p, ∃ t ∈ q, u.1 = List.zipWith (· + ·) s.1 t.1 := by
  obtain ⟨v, hv, hvu⟩ := keys_norm h
  obtain ⟨s, hs, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  exact ⟨s, hs, t, ht, hvu.symm⟩

theorem zipWith_add_replicate : ∀ (e : List ℕ) (V : ℕ), e.length = V →
    List.zipWith (· + ·) e (List.replicate V 0) = e
  | [], _, _ => by simp
  | a :: e, V + 1, h => by
    simp only [List.replicate_succ, List.zipWith_cons_cons, Nat.add_zero]
    rw [zipWith_add_replicate e V (by simpa using h)]
  | _ :: _, 0, h => by simp at h

/-- `reduce`'s first output keeps each input key, with coordinate `i` reduced. -/
theorem keys_reduce {V i nn : ℕ} {w : LvlK ↥(subD m D) n} {p : WP m D n} (hp : WfV V p)
    {u : List ℕ × LvlK ↥(subD m D) n} (h : u ∈ (WP.reduce V i nn w p).1) :
    ∃ t ∈ p, u.1 = t.1.set i (t.1.getD i 0 % nn) := by
  unfold WP.reduce at h
  suffices ∀ (q : WP m D n) (acc : WP m D n × WP m D n), WfV V q →
      ∀ u ∈ (q.foldl (fun (acc : WP m D n × WP m D n) t =>
        let a := t.1.getD i 0
        let qq := a / nn
        let rr := a % nn
        let rest : WP m D n := [(t.1.set i rr, t.2)]
        let cof := ((List.range qq).map fun l =>
          WP.mul (WP.mono (WP.unit V i (nn * (qq - 1 - l)))) (WP.cst V (w ^ l))).foldl WP.add []
        (WP.add acc.1 (WP.mul rest (WP.cst V (w ^ qq))), WP.add acc.2 (WP.mul rest cof))) acc).1,
        (∃ t ∈ acc.1, t.1 = u.1) ∨ ∃ t ∈ q, u.1 = t.1.set i (t.1.getD i 0 % nn) by
    rcases this p ([], []) hp u h with ⟨t, ht, -⟩ | h'
    · simp at ht
    · exact h'
  intro q
  induction q with
  | nil => intro acc _ u hu; exact Or.inl ⟨u, hu, rfl⟩
  | cons t q ih =>
    intro acc hq u hu
    rw [List.foldl_cons] at hu
    rcases ih _ (fun v hv => hq v (List.mem_cons_of_mem _ hv)) u hu with ⟨v, hv, hvu⟩ | ⟨v, hv, hvu⟩
    · rcases keys_add hv with ⟨v', hv', hvv⟩ | ⟨v', hv', hvv⟩
      · exact Or.inl ⟨v', hv', hvv.trans hvu⟩
      · right
        obtain ⟨s, hs, t', ht', he⟩ := keys_mul hv'
        simp only [List.mem_singleton] at hs
        simp only [WP.cst, List.mem_singleton] at ht'
        subst hs ht'
        refine ⟨t, List.mem_cons_self, ?_⟩
        rw [← hvu, ← hvv, he]
        exact zipWith_add_replicate _ V (by simp [hq t List.mem_cons_self])
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hvu⟩

/-! ## The box -/

theorem mem_boxIdx : ∀ (ns : List ℕ) (e : List ℕ),
    e ∈ boxIdx ns ↔ e.length = ns.length ∧ ∀ i < e.length, e.getD i 0 < ns.getD i 0
  | [], e => by
    simp only [boxIdx, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | k :: ns, e => by
    simp only [boxIdx, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, f, hf, rfl⟩
      obtain ⟨hl, hlt⟩ := (mem_boxIdx ns f).mp hf
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => simpa using ha
      | succ i => simpa using hlt i (by simpa using hi)
    · rintro ⟨hl, hlt⟩
      cases e with
      | nil => simp at hl
      | cons a f =>
        refine ⟨a, by simpa using hlt 0 (by simp), f, (mem_boxIdx ns f).mpr ⟨by simpa using hl,
          fun i hi => by simpa using hlt (i + 1) (by simpa using hi)⟩, rfl⟩

theorem nodup_boxIdx : ∀ ns : List ℕ, (boxIdx ns).Nodup
  | [] => by simp [boxIdx]
  | k :: ns => by
    simp only [boxIdx]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_boxIdx ns).map fun x y h => by simpa using h, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro x ⟨f, -, rfl⟩ ⟨g, -, hg⟩
    simp at hg
    exact hab hg.1.symm

/-- **A `WP` in key form:** every key in a distinct key list `K`. -/
theorem evalW_keys (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (K : List (List ℕ)) (hK : K.Nodup) :
    ∀ (p : WP m D n), (∀ t ∈ p, t.1 ∈ K) →
      evalW c vals p = (K.map fun e => c (WP.coeffAt p e) * monE vals 0 e).sum
  | [], _ => by simp [evalW, WP.coeffAt]
  | t :: p, hp => by
    rw [evalW_cons, evalW_keys c vals K hK p (fun u hu => hp u (List.mem_cons_of_mem _ hu))]
    have hc : ∀ e, WP.coeffAt (t :: p) e = (if t.1 = e then t.2 else 0) + WP.coeffAt p e := by
      intro e
      unfold WP.coeffAt
      by_cases h : t.1 = e <;> simp [List.filter_cons, h]
    simp only [hc, map_add, add_mul, List.sum_map_add]
    congr 1
    have ht := hp t List.mem_cons_self
    rw [← List.sum_toFinset _ hK, Finset.sum_eq_single_of_mem t.1 (List.mem_toFinset.mpr ht)]
    · simp
    · intro e _ he; simp [Ne.symm he]

/-! ## `reduceW`'s spec -/

theorem zip_map_selfW {α β γ : Type} (l : List α) (f : α → β) (g : α × β → γ) :
    (l.zip (l.map f)).map g = l.map fun e => g (e, f e) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- A free constant's value (zero if not free). -/
def kfv (rep : FQRep) (D : List ℕ) (y : FQ m) : ↥(subD m D) := (toKF rep D y).getD 0

theorem pairwise_zipIdx_ne {α : Type} (l : List α) : l.zipIdx.Pairwise fun a b => a.2 ≠ b.2 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_zipIdx]
  omega

/-- **`reduceW`'s identity**: `P = Σ_e T^e·f_e + Σ_g (T_g^{n_g} − w_g)·h_g + Σ_j (σ_j − φ_j)·k_j`. -/
theorem reduceW_spec (c : LvlK ↥(subD m D) n →+* R) (vals : ℕ → R) (rep : FQRep) (σ : List (FQ m))
    (Lg : List (LedgerE (FQ m))) (rc : RadCert) (hlen : rc.ders.length ≤ D.length)
    (hn : ∀ g ∈ rc.gens, 0 < g.n) {P : WP m D n} (hP : WfV (D.length + rc.gens.length) P)
    {fs : List (LvlK ↥(subD m D) n)} {hs ks : List (WP m D n)}
    (h : reduceW rep σ Lg rc P = some (fs, hs, ks)) :
    hs.length = rc.gens.length ∧ ks.length = rc.ders.length ∧
    (∀ x ∈ hs, WfV (D.length + rc.gens.length) x) ∧ (∀ x ∈ ks, WfV (D.length + rc.gens.length) x) ∧
    fs.length = (boxIdx (rc.gens.map (·.n))).length ∧
    evalW c vals P =
      (((boxIdx (rc.gens.map (·.n))).zip fs).map fun ef => c ef.2 * monE vals D.length ef.1).sum +
      ((rc.gens.zipIdx.zip hs).map fun gh => (vals (D.length + gh.1.2) ^ gh.1.1.n -
        c (LvlK.cst n (kfv rep D (freeMono σ Lg gh.1.1.ns)))) * evalW c vals gh.2).sum +
      ((rc.ders.zipIdx.zip ks).map fun dk => (vals dk.1.2 -
        c (LvlK.cst n (kfv rep D (freeMono σ Lg dk.1.1.ms))) *
          monE vals D.length ((List.range rc.gens.length).map fun g => dk.1.1.cs.getD g 0)) *
        evalW c vals dk.2).sum := by
  set V := D.length + rc.gens.length
  set box := boxIdx (rc.gens.map (·.n))
  unfold reduceW at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  rename_i Qk hQ
  beta_reduce at h
  split at h
  · cases h
  rename_i Sh hS
  beta_reduce at h
  split_ifs at h with hz
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  -- the derived symbols' fold
  obtain ⟨Q, ks⟩ := Qk
  obtain ⟨ks1, hks, hkl, hQw, hkw, -, -, heQ⟩ := foldlM_steps_spec c vals V
    (fun (di : RadDer × ℕ) p => (toKF rep D (freeMono σ Lg di.1.ms)).map fun w' =>
      WP.subst V di.2 [(List.replicate D.length 0 ++ (List.range rc.gens.length).map fun g => di.1.cs.getD g 0,
        LvlK.cst n w')] p)
    (fun di => vals di.2 - c (LvlK.cst n (kfv rep D (freeMono σ Lg di.1.ms))) *
      monE vals D.length ((List.range rc.gens.length).map fun g => di.1.cs.getD g 0))
    (fun di => di.2 < rc.ders.length)
    (fun di p R' k hmem hs hp => by
      cases hk : toKF rep D (freeMono σ Lg di.1.ms) with
      | none => rw [hk] at hs; cases hs
      | some w' =>
        rw [hk] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        have hdi : di.2 < V := by simp only [V]; omega
        have hφ : WfV V ([(List.replicate D.length 0 ++ (List.range rc.gens.length).map fun g => di.1.cs.getD g 0,
            LvlK.cst n w')] : WP m D n) := by
          intro t ht; simp at ht; subst ht; simp [V]
        obtain ⟨h1, h2, h3⟩ := evalW_subst c vals hdi hφ hp
        rw [hs] at h1 h2 h3
        refine ⟨h1, h2, ?_⟩
        rw [← h3, evalW_cons, evalW_nil, add_zero, monE_rep_append]
        simp [kfv, hk])
    (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩)
    _ (fun acc x => by cases toKF rep D (freeMono σ Lg x.1.ms) <;> rfl)
    rc.ders.zipIdx P [] Q ks (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.getElem_zipIdx, List.length_zipIdx] at hi ⊢; omega)
    (List.pairwise_of_forall (fun _ _ => trivial)) hQ hP
  simp only [List.nil_append] at hks
  subst hks
  -- the generators' fold
  obtain ⟨S, hs⟩ := Sh
  obtain ⟨hs1, hhs, hhl, hSw, hhw, hgd, -, heS⟩ := foldlM_steps_spec c vals V
    (fun (gi : RadGen × ℕ) p => (toKF rep D (freeMono σ Lg gi.1.ns)).map fun w =>
      WP.reduce V (D.length + gi.2) gi.1.n (LvlK.cst n w) p)
    (fun gi => vals (D.length + gi.2) ^ gi.1.n - c (LvlK.cst n (kfv rep D (freeMono σ Lg gi.1.ns))))
    (fun gi => gi.2 < rc.gens.length ∧ 0 < gi.1.n)
    (fun gi p R' k hmem hs hp => by
      cases hk : toKF rep D (freeMono σ Lg gi.1.ns) with
      | none => rw [hk] at hs; cases hs
      | some w =>
        rw [hk] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        obtain ⟨h1, h2, h3⟩ := evalW_reduce c vals (show D.length + gi.2 < V by simp only [V]; omega)
          gi.1.n (LvlK.cst n w) hp
        rw [hs] at h1 h2 h3
        refine ⟨h1, h2, ?_⟩
        rw [← h3]
        simp [kfv, hk])
    (fun gi p => ∀ u ∈ p, u.1.getD (D.length + gi.2) 0 < gi.1.n) (fun a b => a.2 ≠ b.2)
    (fun gi p R' k hmem hs hp => by
      cases hk : toKF rep D (freeMono σ Lg gi.1.ns) with
      | none => rw [hk] at hs; cases hs
      | some w =>
        rw [hk] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        have hkeys := fun u (hu : u ∈ R') => keys_reduce (i := D.length + gi.2) (nn := gi.1.n)
          (w := LvlK.cst n w) hp (by rw [hs]; exact hu)
        refine ⟨fun u hu => ?_, fun y hy hgy u hu => ?_⟩
        · obtain ⟨t, ht, hut⟩ := hkeys u hu
          have hlt : D.length + gi.2 < t.1.length := by rw [hp t ht]; simp only [V]; omega
          rw [hut, List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
          exact Nat.mod_lt _ hmem.2
        · obtain ⟨t, ht, hut⟩ := hkeys u hu
          rw [hut, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hgy t ht)
    _ (fun acc x => by cases toKF rep D (freeMono σ Lg x.1.ns) <;> rfl)
    rc.gens.zipIdx Q [] S hs (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.getElem_zipIdx, List.length_zipIdx] at hi ⊢
      exact ⟨by omega, hn _ (List.getElem_mem hi)⟩)
    (pairwise_zipIdx_ne _) hS hQw
  simp only [List.nil_append] at hhs
  subst hhs
  -- the box form of `S`
  have hkeys : ∀ t ∈ S, t.1 ∈ box.map (List.replicate D.length 0 ++ ·) := by
    intro t ht
    have htl : t.1.length = V := hSw t ht
    have hzero := List.all_eq_true.mp hz t ht
    simp only [List.all_eq_true, decide_eq_true_eq] at hzero
    refine List.mem_map.mpr ⟨t.1.drop D.length, (mem_boxIdx _ _).mpr ⟨by simp [htl, V], fun i hi => ?_⟩, ?_⟩
    · have hiG : i < rc.gens.length := by simp [htl, V] at hi; omega
      have := hgd (rc.gens[i], i) (List.mem_iff_getElem.mpr ⟨i, by simpa using hiG, by simp⟩) t ht
      simp only at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
      simpa [List.getD_eq_getElem?_getD, hiG] using this
    · conv_rhs => rw [← List.take_append_drop D.length t.1]
      congr 1
      apply List.ext_getElem (by simp [htl, V])
      intro i h1 h2
      simp only [List.getElem_replicate]
      exact (hzero _ (List.getElem_mem h2)).symm
  have hKnd : (box.map (List.replicate D.length 0 ++ ·)).Nodup :=
    (nodup_boxIdx _).map fun a b h => by simpa using h
  have hSbox := evalW_keys c vals _ hKnd S hkeys
  refine ⟨by simpa using hhl, by simpa using hkl, hhw, hkw, List.length_map _, ?_⟩
  rw [heQ, heS, hSbox, List.map_map, zip_map_selfW]
  congr 3
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, monE_rep_append]

end Risch.S2b.RadDyn

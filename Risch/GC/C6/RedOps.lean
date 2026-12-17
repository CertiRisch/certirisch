import Risch.GC.C6.RedHom

/-!
# ADR 0065 C5a-S2, the list layer: reduction commutes with the checker's list and matrix operations on `q`-integral data

`IL u`: every entry of `u` is `q`-integral; `rcL u = u.map rc`. For each operation of `checkMaxAt` the output is
`q`-integral and its reduction is the operation on the reduced inputs (`CheckMap`'s lemmas, with integrality carried).
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC

namespace Risch.GC.C6

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-- Every entry is `q`-integral. -/
def IL (u : List (Poly K)) : Prop := ∀ x ∈ u, x ∈ PI q
def IM (A : Mat K) : Prop := ∀ r ∈ A, IL q r
noncomputable abbrev rcL (u : List (Poly K)) : List (Poly Fk) := u.map (rc q)
noncomputable abbrev rcM (A : Mat K) : Mat Fk := A.map (rcL q)

lemma lget_mem {u : List (Poly K)} (hu : IL q u) (i : ℕ) : lget u i ∈ PI q := by
  simp only [lget, List.getD_eq_getElem?_getD]
  cases h : u[i]? with
  | none => exact (PI q).zero_mem
  | some x => exact hu x (List.mem_of_getElem? h)

lemma lget_rcL (u : List (Poly K)) (i : ℕ) : lget (rcL q u) i = rc q (lget u i) := by
  simp only [lget, rcL, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases u[i]? <;> simp [rc_zero]

lemma IL_map {α : Type*} (l : List α) (f : α → Poly K) (h : ∀ a ∈ l, f a ∈ PI q) : IL q (l.map f) := by
  intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha

lemma sum_mem' (l : List (Poly K)) (h : IL q l) : l.sum ∈ PI q := (PI q).list_sum_mem h

lemma rc_sum : ∀ (l : List (Poly K)), IL q l → rc q l.sum = (rcL q l).sum
  | [], _ => by simp [rc_zero]
  | x :: l, h => by
    rw [List.sum_cons, rc_add q (h x List.mem_cons_self) (sum_mem' q l fun y hy => h y (List.mem_cons_of_mem _ hy)),
      rc_sum l fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp

lemma ladd_mem {u v : List (Poly K)} (hu : IL q u) (hv : IL q v) : IL q (ladd u v) :=
  IL_map q _ _ fun i _ => (PI q).add_mem (lget_mem q hu i) (lget_mem q hv i)

lemma ladd_rcL {u v : List (Poly K)} (hu : IL q u) (hv : IL q v) : ladd (rcL q u) (rcL q v) = rcL q (ladd u v) := by
  simp only [ladd, rcL, List.length_map, List.map_map]
  congr 1; funext i; simp [lget_rcL, rc_add q (lget_mem q hu i) (lget_mem q hv i)]

lemma lscale_mem {a : Poly K} {u : List (Poly K)} (ha : a ∈ PI q) (hu : IL q u) : IL q (lscale a u) :=
  IL_map q _ _ fun x hx => (PI q).mul_mem ha (hu x hx)

lemma lscale_rcL {a : Poly K} {u : List (Poly K)} (ha : a ∈ PI q) (hu : IL q u) :
    lscale (rc q a) (rcL q u) = rcL q (lscale a u) := by
  simp only [lscale, rcL, List.map_map]
  exact List.map_congr_left fun x hx => by simp [rc_mul q ha (hu x hx)]

lemma lmul_mem {u v : List (Poly K)} (hu : IL q u) (hv : IL q v) : IL q (lmul u v) :=
  IL_map q _ _ fun _ _ => sum_mem' q _ (IL_map q _ _ fun i _ => (PI q).mul_mem (lget_mem q hu i) (lget_mem q hv _))

lemma lmul_rcL {u v : List (Poly K)} (hu : IL q u) (hv : IL q v) : lmul (rcL q u) (rcL q v) = rcL q (lmul u v) := by
  simp only [lmul, rcL, List.length_map, List.map_map]
  congr 1; funext k
  simp only [Function.comp_apply]
  rw [rc_sum q _ (IL_map q _ _ fun i _ => (PI q).mul_mem (lget_mem q hu i) (lget_mem q hv _)), rcL, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by
    simp [lget_rcL, rc_mul q (lget_mem q hu i) (lget_mem q hv _)]

/-- Equality tests: true over `ℚ` gives true after reduction (no integrality needed). -/
lemma leqN_rcL {n : ℕ} {u v : List (Poly K)} (h : leqN n u v = true) : leqN n (rcL q u) (rcL q v) = true := by
  simp only [leqN, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range,
    List.length_map, lget_rcL] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨fun i hi => by rw [h1 i hi], h2⟩, h3⟩

lemma take_mem {u : List (Poly K)} (hu : IL q u) (d : ℕ) : IL q (u.take d) := fun x hx => hu x (List.mem_of_mem_take hx)

lemma IL_append {u v : List (Poly K)} (hu : IL q u) (hv : IL q v) : IL q (u ++ v) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact hu x h
  · exact hv x h

lemma IL_replicate (k : ℕ) : IL q (List.replicate k 0) := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; exact (PI q).zero_mem

lemma yreduce_mem {n : ℕ} {low u : List (Poly K)} (hl : IL q low) (hu : IL q u) : IL q (yreduce n low u) := by
  simp only [yreduce]
  have key : ∀ (l : List ℕ) (w : List (Poly K)), IL q w → IL q (l.foldl (fun w _ =>
      let d := w.length - 1
      let c := lget w d
      ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))) w) := by
    intro l; induction l with
    | nil => intro w hw; exact hw
    | cons x l ih =>
      intro w hw; simp only [List.foldl_cons]
      refine ih _ (ladd_mem q (take_mem q hw _) (IL_append q (IL_replicate q _) (IL_map q _ _ fun a ha =>
        (PI q).neg_mem ((PI q).mul_mem (lget_mem q hw _) (hl a ha)))))
  exact IL_map q _ _ fun i _ => lget_mem q (key _ _ hu) i

lemma yreduce_rcL {n : ℕ} {low u : List (Poly K)} (hl : IL q low) (hu : IL q u) :
    yreduce n (rcL q low) (rcL q u) = rcL q (yreduce n low u) := by
  simp only [yreduce]
  have key : ∀ (l : List ℕ) (w : List (Poly K)), IL q w →
      (l.foldl (fun w _ =>
          let d := w.length - 1
          let c := lget w d
          ladd (w.take d) (List.replicate (d - n) 0 ++ (rcL q low).map fun a => -(c * a))) (rcL q w) =
        rcL q (l.foldl (fun w _ =>
          let d := w.length - 1
          let c := lget w d
          ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))) w)) ∧
      IL q (l.foldl (fun w _ =>
          let d := w.length - 1
          let c := lget w d
          ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))) w) := by
    intro l; induction l with
    | nil => intro w hw; exact ⟨rfl, hw⟩
    | cons x l ih =>
      intro w hw; simp only [List.foldl_cons]
      have hstep : IL q (List.replicate (w.length - 1 - n) 0 ++ low.map fun a => -(lget w (w.length - 1) * a)) :=
        IL_append q (IL_replicate q _) (IL_map q _ _ fun a ha => (PI q).neg_mem ((PI q).mul_mem (lget_mem q hw _) (hl a ha)))
      have hw' := ladd_mem q (take_mem q hw (w.length - 1)) hstep
      refine ⟨?_, (ih _ hw').2⟩
      rw [← (ih _ hw').1]
      congr 1
      simp only [rcL, List.length_map, lget_rcL]
      have hl2 := ladd_rcL q (take_mem q hw (w.length - 1)) hstep
      simp only [rcL] at hl2
      rw [← hl2]
      congr 1
      · simp [List.map_take]
      · simp only [List.map_append, List.map_replicate, rc_zero, List.map_map]
        congr 1
        exact (List.map_congr_left fun a ha => by
          simp [rc_neg q ((PI q).mul_mem (lget_mem q hw _) (hl a ha)), rc_mul q (lget_mem q hw _) (hl a ha)]).symm
  obtain ⟨h1, h2⟩ := key (List.range (u.length - n)) u hu
  simp only [rcL, List.length_map] at h1 ⊢
  rw [h1]
  simp [List.map_map, Function.comp_def, lget_rcL]

lemma mget_mem {A : Mat K} (hA : IM q A) (i j : ℕ) : mget A i j ∈ PI q := by
  simp only [mget, List.getD_eq_getElem?_getD]
  cases h : A[i]? with
  | none => simpa using (PI q).zero_mem
  | some r => simpa [lget, List.getD_eq_getElem?_getD] using lget_mem q (hA r (List.mem_of_getElem? h)) j

lemma mget_rcM (A : Mat K) (i j : ℕ) : mget (rcM q A) i j = rc q (mget A i j) := by
  simp only [mget, rcM, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : A[i]? with
  | none => simp [rc_zero]
  | some r => simpa [lget, List.getD_eq_getElem?_getD] using lget_rcL q r j

lemma mmul_mem {A B : Mat K} (hA : IM q A) (hB : IM q B) (r s c : ℕ) : IM q (mmul A B r s c) := by
  intro row hrow
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
  exact IL_map q _ _ fun j _ => sum_mem' q _ (IL_map q _ _ fun t _ => (PI q).mul_mem (mget_mem q hA i t) (mget_mem q hB t j))

lemma mmul_rcM {A B : Mat K} (hA : IM q A) (hB : IM q B) (r s c : ℕ) :
    mmul (rcM q A) (rcM q B) r s c = rcM q (mmul A B r s c) := by
  simp only [mmul, rcM, rcL, List.map_map]
  congr 1; funext i; simp only [Function.comp_apply, List.map_map]; congr 1; funext j
  simp only [Function.comp_apply, mget_rcM]
  rw [rc_sum q _ (IL_map q _ _ fun t _ => (PI q).mul_mem (mget_mem q hA i t) (mget_mem q hB t j)), rcL, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => by simp [rc_mul q (mget_mem q hA i t) (mget_mem q hB t j)]

lemma meq_rcM {A B : Mat K} {r c : ℕ} (h : meq A B r c = true) : meq (rcM q A) (rcM q B) r c = true := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq, mget_rcM] at h ⊢
  intro i hi j hj; rw [h i hi j hj]

lemma mid_rcM (n : ℕ) : (mid n : Mat Fk) = rcM q (mid n) := by
  simp only [mid, rcM, rcL, List.map_map]
  congr 1; funext i; simp only [Function.comp_apply, List.map_map]; congr 1; funext j
  simp only [Function.comp_apply]; split_ifs <;> simp [rc_one, rc_zero]

lemma IM_mid (n : ℕ) : IM q (mid n) := by
  intro r hr; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact IL_map q _ _ fun j _ => by split_ifs; exacts [(PI q).one_mem, (PI q).zero_mem]

lemma detAux_mem (a : ℕ → ℕ → Poly K) (ha : ∀ i j, a i j ∈ PI q) :
    ∀ rs cols, detAux a rs cols ∈ PI q
  | [], _ => by simp [detAux, (PI q).one_mem]
  | r :: rs, cols => by
    simp only [detAux]
    refine sum_mem' q _ (IL_map q _ _ fun j _ => (PI q).mul_mem ((PI q).mul_mem ?_ (ha _ _)) (detAux_mem a ha rs _))
    split_ifs; exacts [(PI q).one_mem, (PI q).neg_mem (PI q).one_mem]

lemma detAux_rc (a : ℕ → ℕ → Poly K) (ha : ∀ i j, a i j ∈ PI q) :
    ∀ rs cols, detAux (fun i j => rc q (a i j)) rs cols = rc q (detAux a rs cols)
  | [], _ => by simp [detAux, rc_one]
  | r :: rs, cols => by
    simp only [detAux]
    have hsign : ∀ j : ℕ, (if j % 2 = 0 then (1 : Poly K) else -1) ∈ PI q := fun j => by
      split_ifs; exacts [(PI q).one_mem, (PI q).neg_mem (PI q).one_mem]
    rw [rc_sum q _ (IL_map q _ _ fun j _ => (PI q).mul_mem ((PI q).mul_mem (hsign j) (ha _ _)) (detAux_mem q a ha rs _)),
      rcL, List.map_map]
    congr 1
    apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, detAux_rc a ha rs]
    rw [rc_mul q ((PI q).mul_mem (hsign j) (ha _ _)) (detAux_mem q a ha rs _), rc_mul q (hsign j) (ha _ _)]
    split_ifs <;> simp [rc_one, rc_neg q (PI q).one_mem]

lemma mdet_mem {A : Mat K} (hA : IM q A) (n : ℕ) : mdet A n ∈ PI q :=
  detAux_mem q (mget A) (mget_mem q hA) _ _

lemma mdet_rcM {A : Mat K} (hA : IM q A) (n : ℕ) : mdet (rcM q A) n = rc q (mdet A n) := by
  simp only [mdet]
  have : mget (rcM q A) = fun i j => rc q (mget A i j) := by funext i j; exact mget_rcM q A i j
  rw [this, detAux_rc q _ (mget_mem q hA)]

end Risch.GC.C6

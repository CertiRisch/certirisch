import Risch.GC.C5.RedMod

/-!
# ADR 0065 C5a-S2: `denExcept`, `m3`, `cmul`, the `ladd` folds and `checkChain` under reduction
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC

namespace Risch.GC.C5

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma foldl_ladd_mem {α : Type*} (l : List α) (f : α → List (Poly ℚ)) (hf : ∀ a ∈ l, IL q (f a)) :
    ∀ init, IL q init → IL q (l.foldl (fun acc j => ladd acc (f j)) init) := by
  induction l with
  | nil => intro init h; exact h
  | cons x l ih =>
    intro init h; simp only [List.foldl_cons]
    exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) _ (ladd_mem q h (hf x List.mem_cons_self))

lemma foldl_ladd_rc {α : Type*} (l : List α) (f : α → List (Poly ℚ)) (hf : ∀ a ∈ l, IL q (f a)) :
    ∀ init, IL q init → l.foldl (fun acc j => ladd acc (rcL q (f j))) (rcL q init) =
      rcL q (l.foldl (fun acc j => ladd acc (f j)) init) := by
  induction l with
  | nil => intro init _; rfl
  | cons x l ih =>
    intro init h; simp only [List.foldl_cons]
    rw [ladd_rcL q h (hf x List.mem_cons_self)]
    exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) _ (ladd_mem q h (hf x List.mem_cons_self))

lemma denExcept_mem {B : OrderBasis ℚ} (hB : IB q B) (n j : ℕ) : denExcept B n j ∈ PI q := by
  simp only [denExcept]
  have : ∀ (l : List ℕ) (a : Poly ℚ), a ∈ PI q → l.foldl (fun a k => a * lget B.den k) a ∈ PI q := by
    intro l; induction l with
    | nil => intro a ha; exact ha
    | cons x l ih => intro a ha; exact ih _ ((PI q).mul_mem ha (lget_mem q hB.2 x))
  exact this _ _ (PI q).one_mem

lemma denExcept_rc {B : OrderBasis ℚ} (hB : IB q B) (n j : ℕ) : denExcept (rcB q B) n j = rc q (denExcept B n j) := by
  simp only [denExcept, rcB, lget_rcL]
  have : ∀ (l : List ℕ) (a : Poly ℚ), a ∈ PI q → l.foldl (fun a k => a * rc q (lget B.den k)) (rc q a) =
      rc q (l.foldl (fun a k => a * lget B.den k) a) := by
    intro l; induction l with
    | nil => intro a _; rfl
    | cons x l ih =>
      intro a ha; simp only [List.foldl_cons]
      rw [← rc_mul q ha (lget_mem q hB.2 x)]; exact ih _ ((PI q).mul_mem ha (lget_mem q hB.2 x))
  rw [← rc_one q, this _ _ (PI q).one_mem]

lemma m3_mem {c : MaxCert ℚ} (hm : I3 q c.m) (i j k : ℕ) : m3 c i j k ∈ PI q := by
  simp only [m3]
  have hA : IM q (c.m.getD i []) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : c.m[i]? with
    | none => intro r hr; simp at hr
    | some A => exact hm A (List.mem_of_getElem? h)
  have hr : IL q ((c.m.getD i []).getD j []) := by
    set A := c.m.getD i []
    rw [List.getD_eq_getElem?_getD]
    cases h : A[j]? with
    | none => intro r hr; simp at hr
    | some r => simpa using hA r (List.mem_of_getElem? h)
  exact lget_mem q hr k

lemma m3_rc (c : MaxCert ℚ) (i j k : ℕ) : m3 (rcMC q c) i j k = rc q (m3 c i j k) := by
  simp only [m3, rcMC, rc3, rcM, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c.m[i]? with
  | none => simp [lget, rc_zero]
  | some A =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases A[j]? with
    | none => simp [lget, rc_zero]
    | some r => simpa [lget, List.getD_eq_getElem?_getD] using lget_rcL q r k

lemma cmul_mem {c : MaxCert ℚ} (hm : I3 q c.m) (n : ℕ) {u v : List (Poly ℚ)} (hu : IL q u) (hv : IL q v) :
    IL q (cmul c n u v) :=
  IL_map q _ _ fun s _ => sum_mem' q _ fun x hx => by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, j, -, rfl⟩ := hx
    exact (PI q).mul_mem ((PI q).mul_mem (lget_mem q hu i) (lget_mem q hv j)) (m3_mem q hm i j s)

lemma cmul_rc {c : MaxCert ℚ} (hm : I3 q c.m) (n : ℕ) {u v : List (Poly ℚ)} (hu : IL q u) (hv : IL q v) :
    cmul (rcMC q c) n (rcL q u) (rcL q v) = rcL q (cmul c n u v) := by
  simp only [cmul, rcL, List.map_map]
  congr 1; funext s
  simp only [Function.comp_apply]
  have hmem : IL q ((List.range n).flatMap fun i => (List.range n).map fun j => lget u i * lget v j * m3 c i j s) :=
    fun x hx => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨i, -, j, -, rfl⟩ := hx
      exact (PI q).mul_mem ((PI q).mul_mem (lget_mem q hu i) (lget_mem q hv j)) (m3_mem q hm i j s)
  rw [rc_sum q _ hmem, rcL, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun i _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, lget_rcL, m3_rc]
  rw [rc_mul q ((PI q).mul_mem (lget_mem q hu i) (lget_mem q hv j)) (m3_mem q hm i j s),
    rc_mul q (lget_mem q hu i) (lget_mem q hv j)]

end Risch.GC.C5

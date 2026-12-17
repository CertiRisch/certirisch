import Risch.GC.C6.RedMod

/-!
# ADR 0065 C5a-S2: `denExcept`, `m3`, `cmul`, the `ladd` folds and `checkChain` under reduction
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC

namespace Risch.GC.C6

local notation "tp" => CPolynomial.toPoly

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma foldl_ladd_mem {α : Type*} (l : List α) (f : α → List (Poly K)) (hf : ∀ a ∈ l, IL q (f a)) :
    ∀ init, IL q init → IL q (l.foldl (fun acc j => ladd acc (f j)) init) := by
  induction l with
  | nil => intro init h; exact h
  | cons x l ih =>
    intro init h; simp only [List.foldl_cons]
    exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) _ (ladd_mem q h (hf x List.mem_cons_self))

lemma foldl_ladd_rc {α : Type*} (l : List α) (f : α → List (Poly K)) (hf : ∀ a ∈ l, IL q (f a)) :
    ∀ init, IL q init → l.foldl (fun acc j => ladd acc (rcL q (f j))) (rcL q init) =
      rcL q (l.foldl (fun acc j => ladd acc (f j)) init) := by
  induction l with
  | nil => intro init _; rfl
  | cons x l ih =>
    intro init h; simp only [List.foldl_cons]
    rw [ladd_rcL q h (hf x List.mem_cons_self)]
    exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) _ (ladd_mem q h (hf x List.mem_cons_self))

lemma denExcept_mem {B : OrderBasis K} (hB : IB q B) (n j : ℕ) : denExcept B n j ∈ PI q := by
  simp only [denExcept]
  have : ∀ (l : List ℕ) (a : Poly K), a ∈ PI q → l.foldl (fun a k => a * lget B.den k) a ∈ PI q := by
    intro l; induction l with
    | nil => intro a ha; exact ha
    | cons x l ih => intro a ha; exact ih _ ((PI q).mul_mem ha (lget_mem q hB.2 x))
  exact this _ _ (PI q).one_mem

lemma denExcept_rc {B : OrderBasis K} (hB : IB q B) (n j : ℕ) : denExcept (rcB q B) n j = rc q (denExcept B n j) := by
  simp only [denExcept, rcB, lget_rcL]
  have : ∀ (l : List ℕ) (a : Poly K), a ∈ PI q → l.foldl (fun a k => a * rc q (lget B.den k)) (rc q a) =
      rc q (l.foldl (fun a k => a * lget B.den k) a) := by
    intro l; induction l with
    | nil => intro a _; rfl
    | cons x l ih =>
      intro a ha; simp only [List.foldl_cons]
      rw [← rc_mul q ha (lget_mem q hB.2 x)]; exact ih _ ((PI q).mul_mem ha (lget_mem q hB.2 x))
  rw [← rc_one q, this _ _ (PI q).one_mem]

lemma m3_mem {c : MaxCert K} (hm : I3 q c.m) (i j k : ℕ) : m3 c i j k ∈ PI q := by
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

lemma m3_rc (c : MaxCert K) (i j k : ℕ) : m3 (rcMC q c) i j k = rc q (m3 c i j k) := by
  simp only [m3, rcMC, rc3, rcM, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c.m[i]? with
  | none => simp [lget, rc_zero]
  | some A =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases A[j]? with
    | none => simp [lget, rc_zero]
    | some r => simpa [lget, List.getD_eq_getElem?_getD] using lget_rcL q r k

lemma cmul_mem {c : MaxCert K} (hm : I3 q c.m) (n : ℕ) {u v : List (Poly K)} (hu : IL q u) (hv : IL q v) :
    IL q (cmul c n u v) :=
  IL_map q _ _ fun s _ => sum_mem' q _ fun x hx => by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, j, -, rfl⟩ := hx
    exact (PI q).mul_mem ((PI q).mul_mem (lget_mem q hu i) (lget_mem q hv j)) (m3_mem q hm i j s)

lemma cmul_rc {c : MaxCert K} (hm : I3 q c.m) (n : ℕ) {u v : List (Poly K)} (hu : IL q u) (hv : IL q v) :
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

lemma getD_rcM (A : Mat K) (j : ℕ) : (rcM q A).getD j [] = rcL q (A.getD j []) := by
  simp only [rcM, List.getD_eq_getElem?_getD, List.getElem?_map]; cases A[j]? <;> simp

lemma getD_rc3 (T : List (Mat K)) (j : ℕ) : (rc3 q T).getD j [] = rcM q (T.getD j []) := by
  simp only [rc3, List.getD_eq_getElem?_getD, List.getElem?_map]; cases T[j]? <;> simp

lemma getD_mapRc3 (T : List (List (Mat K))) (j : ℕ) :
    (T.map (rc3 q)).getD j [] = rc3 q (T.getD j []) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases T[j]? <;> simp

lemma IL_getD {A : Mat K} (hA : IM q A) (j : ℕ) : IL q (A.getD j []) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : A[j]? with
  | none => intro r hr; simp at hr
  | some r => simpa using hA r (List.mem_of_getElem? h)

lemma IM_getD {T : List (Mat K)} (hT : I3 q T) (j : ℕ) : IM q (T.getD j []) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : T[j]? with
  | none => intro r hr; simp at hr
  | some r => simpa using hT r (List.mem_of_getElem? h)

lemma I3_getD {T : List (List (Mat K))} (hT : ∀ X ∈ T, I3 q X) (j : ℕ) : I3 q (T.getD j []) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : T[j]? with
  | none => intro r hr; simp at hr
  | some r => simpa using hT r (List.mem_of_getElem? h)

lemma chLevel_mem {ch : List (Mat K)} {G : Mat K} (hch : I3 q ch) (hG : IM q G) (j : ℕ) : IM q (chLevel ch G j) := by
  simp only [chLevel]; split_ifs
  · exact hG
  · exact IM_getD q hch _

lemma chLevel_rc (ch : List (Mat K)) (G : Mat K) (j : ℕ) : chLevel (rc3 q ch) (rcM q G) j = rcM q (chLevel ch G j) := by
  simp only [chLevel]; split_ifs
  · rfl
  · exact getD_rc3 q ch (j - 1)

lemma foldl_lscale_rc (wt : List (Poly K)) (L' : Mat K) (l : List ℕ) (hwt : IL q wt) (hL' : IM q L') :
    List.foldl (fun acc t => ladd acc (lscale (lget (rcL q wt) t) ((L'.map (rcL q)).getD t []))) [] l =
      rcL q (List.foldl (fun acc t => ladd acc (lscale (lget wt t) (L'.getD t []))) [] l) := by
  have := foldl_ladd_rc q l (fun t => lscale (lget wt t) (L'.getD t []))
    (fun t _ => lscale_mem q (lget_mem q hwt t) (IL_getD q hL' t)) [] (fun x hx => by simp at hx)
  rw [← this]
  congr 1; funext acc t
  rw [lget_rcL, show (L'.map (rcL q)).getD t [] = rcL q (L'.getD t []) from getD_rcM q L' t,
    lscale_rcL q (lget_mem q hwt t) (IL_getD q hL' t)]

/-- **`checkChain` transfers** (true over `ℚ` ⇒ true over `𝔽_q`), given integral data and `lc(c.p)` a `q`-unit. -/
lemma checkChain_rc {c : MaxCert K} (hm : I3 q c.m) {k n : ℕ} {ch : List (Mat K)} {chW : List (List (Mat K))}
    {G : Mat K} (hch : I3 q ch) (hchW : ∀ T ∈ chW, I3 q T) (hG : IM q G) (hp : c.p ∈ PI q) (hp0 : c.p ≠ 0)
    (hnum : q.ρ (tp c.p).leadingCoeff ≠ 0) (h : checkChain c k ch chW n G = true) :
    checkChain (rcMC q c) k (rc3 q ch) (chW.map (rc3 q)) n (rcM q G) = true := by
  simp only [checkChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨h1, by simpa [rc3] using h2⟩, by simpa [rcM] using h3⟩, ?_⟩, ?_⟩
  · intro j hj a ha b hb
    rw [chLevel_rc, rcM, List.length_map] at hb
    have hL := chLevel_mem q hch hG j
    have hL' := chLevel_mem q hch hG (j + 1)
    have hwt : IM q ((chW.getD j []).getD a []) := IM_getD q (I3_getD q hchW j) a
    obtain ⟨hlen, hleq⟩ := h4 j hj a ha b hb
    have hwtL : IL q (((chW.getD j []).getD a []).getD b []) := IL_getD q hwt b
    rw [chLevel_rc, chLevel_rc, getD_mapRc3, getD_rc3, getD_rcM]
    refine ⟨by simp only [rcL, rcM, List.length_map]; exact hlen, ?_⟩
    rw [getD_rcM, getD_rcM, cmul_rc q hm n (IL_getD q hG a) (IL_getD q hL b), rcM, List.length_map,
      foldl_lscale_rc q _ _ _ hwtL hL']
    exact leqN_rcL q hleq
  · intro v hv
    rw [chLevel_rc] at hv
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hl, hx⟩ := h5 v0 hv0
    refine ⟨by simpa using hl, fun x hx' => ?_⟩
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx'
    have hmem : x0 ∈ PI q := chLevel_mem q hch hG (k - 1) v0 hv0 x0 hx0
    exact rc_mod_zero q hmem hp hp0 hnum (hx x0 hx0)

end Risch.GC.C6

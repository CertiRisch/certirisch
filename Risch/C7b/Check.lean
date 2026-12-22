import Risch.C7b.Defs
/-!
# ADR 0065 C7b: the check's statements (S3, S4)

Statements signed off as draft v1.1 (ADR 0065 §28.41, §28.42), copied verbatim from
`~/scratch/adr65/c7b/d1/stmt/Draft.v1.1.lean`.
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

namespace Hlp

/-! ### Index lemmas -/

lemma vecOf_length : ∀ (n : List ℕ) (j : ℕ), (vecOf n j).length = n.length
  | [], _ => rfl
  | _ :: ns, j => by simp [vecOf, vecOf_length ns]

lemma idxOf_spec : ∀ (n ρ : List ℕ), (∀ i < n.length, ρ.getD i 0 < n.getD i 1) →
    idxOf n ρ < n.prod ∧ ∀ i < n.length, (vecOf n (idxOf n ρ)).getD i 0 = ρ.getD i 0
  | [], ρ, _ => by simp [idxOf]
  | n0 :: ns, ρ, h => by
    have h0 : ρ.headD 0 < n0 := by
      have := h 0 (by simp); cases ρ <;> simpa using this
    have ht : ∀ i < ns.length, ρ.tail.getD i 0 < ns.getD i 1 := by
      intro i hi
      have := h (i + 1) (by simp; omega)
      cases ρ <;> simpa using this
    obtain ⟨hlt, hv⟩ := idxOf_spec ns ρ.tail ht
    have hmod : (ρ.headD 0 + n0 * idxOf ns ρ.tail) % n0 = ρ.headD 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (ρ.headD 0 + n0 * idxOf ns ρ.tail) / n0 = idxOf ns ρ.tail := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, zero_add]
    refine ⟨?_, ?_⟩
    · simp only [idxOf, List.prod_cons]
      have : idxOf ns ρ.tail + 1 ≤ ns.prod := hlt
      calc ρ.headD 0 + n0 * idxOf ns ρ.tail < n0 + n0 * idxOf ns ρ.tail := by omega
        _ = n0 * (idxOf ns ρ.tail + 1) := by ring
        _ ≤ n0 * ns.prod := Nat.mul_le_mul_left _ this
    · intro i hi
      simp only [idxOf, vecOf]
      cases i with
      | zero => rw [List.getD_cons_zero, hmod]; cases ρ <;> simp
      | succ i =>
        rw [List.getD_cons_succ, hdiv, hv i (by simp at hi; omega)]
        cases ρ <;> simp

/-! ### `AP` lemmas -/

lemma apGet_beyond (u : AP) (j : ℕ) (h : u.length ≤ j) : apGet u j = 0 :=
  List.getD_eq_default _ _ h

lemma apGet_apAdd (u v : AP) (j : ℕ) : apGet (apAdd u v) j = apGet u j + apGet v j := by
  unfold apAdd
  by_cases h : j < max u.length v.length
  · unfold apGet
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
  · have h1 : u.length ≤ j := le_trans (le_max_left _ _) (not_lt.1 h)
    have h2 : v.length ≤ j := le_trans (le_max_right _ _) (not_lt.1 h)
    rw [apGet_beyond _ _ (by simpa using not_lt.1 h), apGet_beyond _ _ h1, apGet_beyond _ _ h2,
      add_zero]

lemma apGet_map (f : Lvl 0 → Lvl 0) (hf : f 0 = 0) (u : AP) (j : ℕ) :
    apGet (u.map f) j = f (apGet u j) := by
  unfold apGet
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases u[j]? <;> simp [hf]

lemma apAdd_length (u v : AP) : (apAdd u v).length = max u.length v.length := by simp [apAdd]

lemma apMono_length (n : List ℕ) (a : List (Lvl 0)) (α : List ℕ) (c : Lvl 0) :
    (apMono n a α c).length = n.prod := by simp [apMono, apZero]

lemma foldl_wf {β : Type} (P : AP → Prop) (F : AP → β → AP) (hF : ∀ acc j, P acc → P (F acc j)) :
    ∀ (l : List β) (init : AP), P init → P (l.foldl F init)
  | [], _, h => h
  | _ :: l, _, h => foldl_wf P F hF l _ (hF _ _ h)

lemma apMul_wf (n : List ℕ) (a : List (Lvl 0)) (u v : AP) : (apMul n a u v).length ≤ n.prod := by
  unfold apMul
  refine foldl_wf (fun acc => acc.length ≤ n.prod) _ (fun acc j h => ?_) _ _ (by simp [apZero])
  exact foldl_wf (fun acc => acc.length ≤ n.prod) _
    (fun acc' l h' => by simp only [apAdd_length, apMono_length]; exact max_le h' le_rfl) _ _ h

lemma apPow_wf (n : List ℕ) (a : List (Lvl 0)) (u : AP) : ∀ k, (apPow n a u k).length ≤ n.prod
  | 0 => by simp [apPow, apMono_length]
  | k + 1 => by simp only [apPow]; exact apMul_wf _ _ _ _

section Eval
variable {L : Type} [Field L] (ev : Lvl 0 →+* L)

/-- The monomial of index `j`. -/
def mon (n : List ℕ) (r : ℕ → L) (j : ℕ) : L :=
  ∏ i ∈ Finset.range n.length, r i ^ (vecOf n j).getD i 0

/-- The value of an element of `A`. -/
def apEval (n : List ℕ) (r : ℕ → L) (u : AP) : L :=
  ∑ j ∈ Finset.range n.prod, ev (apGet u j) * mon n r j

variable {ev}

lemma apEval_add (n : List ℕ) (r : ℕ → L) (u v : AP) :
    apEval ev n r (apAdd u v) = apEval ev n r u + apEval ev n r v := by
  simp only [apEval, apGet_apAdd, map_add, add_mul, Finset.sum_add_distrib]

lemma apEval_neg (n : List ℕ) (r : ℕ → L) (u : AP) :
    apEval ev n r (apNeg u) = - apEval ev n r u := by
  simp only [apEval, apNeg, apGet_map _ neg_zero, map_neg, neg_mul, Finset.sum_neg_distrib]

lemma apEval_scale (n : List ℕ) (r : ℕ → L) (c : Lvl 0) (u : AP) :
    apEval ev n r (apScale c u) = ev c * apEval ev n r u := by
  simp only [apEval, apScale, apGet_map _ (mul_zero c), map_mul, Finset.mul_sum, mul_assoc]

lemma apEval_of_isZero (n : List ℕ) (r : ℕ → L) (u : AP) (h : apIsZero u = true) :
    apEval ev n r u = 0 := by
  have hz : ∀ j, apGet u j = 0 := by
    intro j; unfold apGet; rw [List.getD_eq_getElem?_getD]
    cases hj : u[j]? with
    | none => rfl
    | some x =>
      have := List.all_eq_true.1 h x (List.mem_of_getElem? hj)
      simpa using this
  simp [apEval, hz]

lemma apEval_zero (n : List ℕ) (r : ℕ → L) : apEval ev n r (apZero n) = 0 :=
  apEval_of_isZero n r _ (by simp [apIsZero, apZero])

lemma apEval_eq_short (n : List ℕ) (r : ℕ → L) (u : AP) (hu : u.length ≤ n.prod) :
    apEval ev n r u = ∑ j ∈ Finset.range u.length, ev (apGet u j) * mon n r j := by
  unfold apEval
  refine (Finset.sum_subset (Finset.range_subset_range.2 hu) (fun j _ hj => ?_)).symm
  rw [apGet_beyond _ _ (by simpa using hj), map_zero, zero_mul]

lemma foldl_range_eval (n : List ℕ) (r : ℕ → L) (F : AP → ℕ → AP) (h : ℕ → L)
    (hF : ∀ acc j, apEval ev n r (F acc j) = apEval ev n r acc + h j) (init : AP) (N : ℕ) :
    apEval ev n r ((List.range N).foldl F init) = apEval ev n r init + ∑ j ∈ Finset.range N, h j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hF, ih,
      Finset.sum_range_succ, add_assoc]

lemma apEval_set (n : List ℕ) (r : ℕ → L) (i : ℕ) (hi : i < n.prod) (x : Lvl 0) :
    apEval ev n r ((apZero n).set i x) = ev x * mon n r i := by
  unfold apEval
  rw [Finset.sum_eq_single i]
  · congr 2
    unfold apGet; rw [List.getD_eq_getElem?_getD, List.getElem?_set]; simp [apZero, hi]
  · intro j _ hj
    unfold apGet
    rw [List.getD_eq_getElem?_getD, List.getElem?_set, ite_eq_right (Ne.symm hj)]
    simp only [apZero, List.getElem?_replicate]
    split_ifs <;> simp
  · intro h; exact absurd (Finset.mem_range.2 hi) h

lemma foldl_zip_pow : ∀ (as : List (Lvl 0)) (qs : List ℕ) (c : Lvl 0),
    ev ((qs.zip as).foldl (fun acc z => acc * z.2 ^ z.1) c) =
      ev c * ∏ i ∈ Finset.range as.length, ev (as.getD i 0) ^ (qs.getD i 0)
  | [], qs, c => by simp
  | a0 :: as, [], c => by simp
  | a0 :: as, q0 :: qs, c => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_pow as qs, List.length_cons,
      Finset.prod_range_succ']
    simp only [map_mul, map_pow, List.getD_cons_succ, List.getD_cons_zero]
    ring

lemma getD_zipWith_nat (f : ℕ → ℕ → ℕ) (hf : ∀ y, f 0 y = 0) (α n : List ℕ) (i : ℕ)
    (hi : i < n.length) : (List.zipWith f α n).getD i 0 = f (α.getD i 0) (n.getD i 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getD_eq_getElem?_getD (l := α),
    List.getD_eq_getElem?_getD (l := n), List.getElem?_eq_getElem hi]
  cases α[i]? <;> simp [hf]

lemma apEval_apMono (n : List ℕ) (a : List (Lvl 0)) (r : ℕ → L) (ha : a.length = n.length)
    (hn : ∀ i < n.length, 0 < n.getD i 1)
    (hr : ∀ i < n.length, r i ^ n.getD i 1 = ev (a.getD i 0)) (α : List ℕ) (c : Lvl 0) :
    apEval ev n r (apMono n a α c) = ev c * ∏ i ∈ Finset.range n.length, r i ^ α.getD i 0 := by
  have hρi := getD_zipWith_nat (· % ·) Nat.zero_mod α n
  have hqi := getD_zipWith_nat (· / ·) Nat.zero_div α n
  obtain ⟨hlt, hv⟩ := idxOf_spec n (List.zipWith (· % ·) α n)
    (fun i hi => by rw [hρi i hi]; exact Nat.mod_lt _ (hn i hi))
  show apEval ev n r ((apZero n).set (idxOf n (List.zipWith (· % ·) α n))
    ((List.zip (List.zipWith (· / ·) α n) a).foldl (fun acc z => acc * z.2 ^ z.1) c)) = _
  rw [apEval_set n r _ hlt, foldl_zip_pow, ha, mul_assoc]
  congr 1
  unfold mon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [hv i hi', hρi i hi', hqi i hi', ← hr i hi', ← pow_mul, ← pow_add, Nat.div_add_mod]

lemma mon_mul (n : List ℕ) (r : ℕ → L) (j l : ℕ) :
    ∏ i ∈ Finset.range n.length, r i ^ (List.zipWith (· + ·) (vecOf n j) (vecOf n l)).getD i 0 =
      mon n r j * mon n r l := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h1 : i < (vecOf n j).length := by rw [vecOf_length]; exact hi'
  have h2 : i < (vecOf n l).length := by rw [vecOf_length]; exact hi'
  rw [← pow_add, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  rfl

lemma apEval_apMul (n : List ℕ) (a : List (Lvl 0)) (r : ℕ → L) (ha : a.length = n.length)
    (hn : ∀ i < n.length, 0 < n.getD i 1)
    (hr : ∀ i < n.length, r i ^ n.getD i 1 = ev (a.getD i 0)) (u v : AP)
    (hu : u.length ≤ n.prod) (hv : v.length ≤ n.prod) :
    apEval ev n r (apMul n a u v) = apEval ev n r u * apEval ev n r v := by
  unfold apMul
  rw [foldl_range_eval n r _ (fun j => ∑ l ∈ Finset.range v.length,
      ev (apGet u j) * mon n r j * (ev (apGet v l) * mon n r l)), apEval_zero, zero_add,
    apEval_eq_short n r u hu, apEval_eq_short n r v hv, Finset.sum_mul_sum]
  intro acc j
  rw [foldl_range_eval n r _ (fun l => ev (apGet u j) * mon n r j * (ev (apGet v l) * mon n r l))]
  intro acc' l
  rw [apEval_add, apEval_apMono n a r ha hn hr, mon_mul, map_mul]
  ring

lemma apEval_apPow (n : List ℕ) (a : List (Lvl 0)) (r : ℕ → L) (ha : a.length = n.length)
    (hn : ∀ i < n.length, 0 < n.getD i 1)
    (hr : ∀ i < n.length, r i ^ n.getD i 1 = ev (a.getD i 0)) (u : AP) (hu : u.length ≤ n.prod) :
    ∀ k, apEval ev n r (apPow n a u k) = apEval ev n r u ^ k
  | 0 => by rw [apPow, apEval_apMono n a r ha hn hr]; simp
  | k + 1 => by
    rw [apPow, apEval_apMul n a r ha hn hr _ _ (apPow_wf n a u k) hu,
      apEval_apPow n a r ha hn hr u hu k, pow_succ]

end Eval

section Frac
variable {L : Type} [Field L] {ev : Lvl 0 →+* L}

theorem fracGCm_eval (n : List ℕ) (a : List (Lvl 0)) (r : ℕ → L) (ha : a.length = n.length)
    (hn : ∀ i < n.length, 0 < n.getD i 1)
    (hr : ∀ i < n.length, r i ^ n.getD i 1 = ev (a.getD i 0)) (X : L) (hX : ev (Lvl.x 0) = X)
    (θ : ℕ → L) : ∀ (f : MExpr) (N M : AP), fracGCm n a f = some (N, M) → MDef X r θ f →
      N.length ≤ n.prod ∧ M.length ≤ n.prod ∧ apEval ev n r M ≠ 0 ∧
        f.eval X r θ = apEval ev n r N / apEval ev n r M
  | .x, N, M, h, _ => by
    simp only [fracGCm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(apMono_length _ _ _ _).le, (apMono_length _ _ _ _).le, ?_, ?_⟩ <;>
      simp [apEval_apMono n a r ha hn hr, hX, MExpr.eval]
  | .r i, N, M, h, _ => by
    by_cases hi : i < n.length
    · simp only [fracGCm, hi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨(apMono_length _ _ _ _).le, (apMono_length _ _ _ _).le, ?_, ?_⟩
      · simp [apEval_apMono n a r ha hn hr]
      · rw [apEval_apMono n a r ha hn hr, apEval_apMono n a r ha hn hr]
        have : ∀ j ∈ Finset.range n.length,
            r j ^ (((List.range n.length).map fun j => if j = i then 1 else 0).getD j 0) =
              if j = i then r j else 1 := by
          intro j hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (Finset.mem_range.1 hj)]
          split_ifs <;> simp [*]
        rw [Finset.prod_congr rfl this, Finset.prod_ite_eq' (Finset.range n.length) i r]
        simp [Finset.mem_range.2 hi, MExpr.eval]
    · simp [fracGCm, hi] at h
  | .gen _, N, M, h, _ => by simp [fracGCm] at h
  | .rat q, N, M, h, _ => by
    simp only [fracGCm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(apMono_length _ _ _ _).le, (apMono_length _ _ _ _).le, ?_, ?_⟩ <;>
      simp [apEval_apMono n a r ha hn hr, MExpr.eval, map_ratCast]
  | .add u v, N, M, h, hd => by
    cases hu : fracGCm n a u with
    | none => simp [fracGCm, hu] at h
    | some pu =>
    cases hv : fracGCm n a v with
    | none => simp [fracGCm, hu, hv] at h
    | some pv =>
    obtain ⟨nu, mu⟩ := pu
    obtain ⟨nv, mv⟩ := pv
    simp only [fracGCm, hu, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hnu, hmu, hmu0, heu⟩ := fracGCm_eval n a r ha hn hr X hX θ u nu mu hu hd.1
    obtain ⟨hnv, hmv, hmv0, hev⟩ := fracGCm_eval n a r ha hn hr X hX θ v nv mv hv hd.2
    refine ⟨?_, apMul_wf _ _ _ _, ?_, ?_⟩
    · rw [apAdd_length]; exact max_le (apMul_wf _ _ _ _) (apMul_wf _ _ _ _)
    · rw [apEval_apMul n a r ha hn hr _ _ hmu hmv]; exact mul_ne_zero hmu0 hmv0
    · rw [apEval_add, apEval_apMul n a r ha hn hr _ _ hnu hmv,
        apEval_apMul n a r ha hn hr _ _ hnv hmu, apEval_apMul n a r ha hn hr _ _ hmu hmv]
      simp only [MExpr.eval, heu, hev]
      field_simp
  | .neg u, N, M, h, hd => by
    cases hu : fracGCm n a u with
    | none => simp [fracGCm, hu] at h
    | some pu =>
    obtain ⟨nu, mu⟩ := pu
    simp only [fracGCm, hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hnu, hmu, hmu0, heu⟩ := fracGCm_eval n a r ha hn hr X hX θ u nu mu hu hd
    refine ⟨by simpa [apNeg] using hnu, hmu, hmu0, ?_⟩
    rw [apEval_neg]; simp only [MExpr.eval, heu, neg_div]
  | .mul u v, N, M, h, hd => by
    cases hu : fracGCm n a u with
    | none => simp [fracGCm, hu] at h
    | some pu =>
    cases hv : fracGCm n a v with
    | none => simp [fracGCm, hu, hv] at h
    | some pv =>
    obtain ⟨nu, mu⟩ := pu
    obtain ⟨nv, mv⟩ := pv
    simp only [fracGCm, hu, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hnu, hmu, hmu0, heu⟩ := fracGCm_eval n a r ha hn hr X hX θ u nu mu hu hd.1
    obtain ⟨hnv, hmv, hmv0, hev⟩ := fracGCm_eval n a r ha hn hr X hX θ v nv mv hv hd.2
    refine ⟨apMul_wf _ _ _ _, apMul_wf _ _ _ _, ?_, ?_⟩
    · rw [apEval_apMul n a r ha hn hr _ _ hmu hmv]; exact mul_ne_zero hmu0 hmv0
    · rw [apEval_apMul n a r ha hn hr _ _ hnu hnv, apEval_apMul n a r ha hn hr _ _ hmu hmv]
      simp only [MExpr.eval, heu, hev, div_mul_div_comm]
  | .inv u, N, M, h, hd => by
    cases hu : fracGCm n a u with
    | none => simp [fracGCm, hu] at h
    | some pu =>
    obtain ⟨nu, mu⟩ := pu
    by_cases hz : apIsZero nu = true
    · simp [fracGCm, hu, hz] at h
    · simp only [fracGCm, hu, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hnu, hmu, hmu0, heu⟩ := fracGCm_eval n a r ha hn hr X hX θ u nu mu hu hd.1
      have hne : apEval ev n r nu ≠ 0 := by
        intro h0; apply hd.2; rw [heu, h0, zero_div]
      refine ⟨hmu, hnu, hne, ?_⟩
      simp only [MExpr.eval, heu, inv_div]
  | .pow u k, N, M, h, hd => by
    cases hu : fracGCm n a u with
    | none => simp [fracGCm, hu] at h
    | some pu =>
    obtain ⟨nu, mu⟩ := pu
    simp only [fracGCm, hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hnu, hmu, hmu0, heu⟩ := fracGCm_eval n a r ha hn hr X hX θ u nu mu hu hd
    refine ⟨apPow_wf _ _ _ _, apPow_wf _ _ _ _, ?_, ?_⟩
    · rw [apEval_apPow n a r ha hn hr _ hmu]; exact pow_ne_zero _ hmu0
    · rw [apEval_apPow n a r ha hn hr _ hnu, apEval_apPow n a r ha hn hr _ hmu]
      simp only [MExpr.eval, heu, div_pow]

end Frac


section Fold
variable {L : Type} [Field L] [CharZero L] (X : L)

/-- `p(X)`. -/
noncomputable def phi (p : PQ) : L := (CPolynomial.toPoly p).eval₂ (algebraMap ℚ L) X

lemma phi_mul (p q : PQ) : phi X (p * q) = phi X p * phi X q := by
  simp [phi, CPolynomial.toPoly_mul]

lemma phi_pow (p : PQ) (k : ℕ) : phi X (p ^ k) = phi X p ^ k := by
  simp [phi, CPolynomial.toPoly_pow]

lemma phi_one : phi X (1 : PQ) = 1 := by simp [phi, CPolynomial.toPoly_one]

lemma qfold_eval : ∀ (as : List (Lvl 0)) (es : List ℕ) (c : PQ),
    phi X (((as.zip es).filter (fun z => 0 < z.2)).foldl (fun acc z => acc * z.1.1.den) c) =
      phi X c * ∏ i ∈ Finset.range as.length,
        (if 0 < es.getD i 0 then phi X (as.getD i 0).1.den else 1)
  | [], es, c => by simp
  | a0 :: as, [], c => by simp
  | a0 :: as, e0 :: es, c => by
    rw [List.zip_cons_cons, List.filter_cons, List.length_cons, Finset.prod_range_succ']
    by_cases h0 : 0 < e0
    · simp only [h0, decide_true, ↓reduceIte, List.foldl_cons]
      rw [qfold_eval as es, phi_mul]
      simp only [List.getD_cons_succ, List.getD_cons_zero, h0, ↓reduceIte]
      ring
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [qfold_eval as es]
      simp only [List.getD_cons_succ, List.getD_cons_zero, h0, ↓reduceIte, mul_one]

lemma tfold_eval (m : ℕ) : ∀ (as : List (Lvl 0)) (ns es : List ℕ) (c : PQ), as.length = ns.length →
    phi X ((List.zip (List.zip as ns) es).foldl (fun acc z =>
      if z.2 = 0 then acc else
      acc * z.1.1.1.num ^ (m * z.2 / z.1.2) * z.1.1.1.den ^ (m - m * z.2 / z.1.2)) c) =
      phi X c * ∏ i ∈ Finset.range as.length, (if es.getD i 0 = 0 then 1 else
        phi X (as.getD i 0).1.num ^ (m * es.getD i 0 / ns.getD i 1) *
        phi X (as.getD i 0).1.den ^ (m - m * es.getD i 0 / ns.getD i 1))
  | [], _, _, c, _ => by simp
  | a0 :: as, [], _, c, h => by simp at h
  | a0 :: as, n0 :: ns, [], c, _ => by simp
  | a0 :: as, n0 :: ns, e0 :: es, c, h => by
    rw [List.zip_cons_cons, List.zip_cons_cons, List.foldl_cons,
      tfold_eval m as ns es _ (by simpa using h), List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_cases h0 : e0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, phi_mul, phi_pow]
      ring

lemma foldl_lcm_dvd : ∀ (l : List ℕ) (c : ℕ), c ∣ l.foldl Nat.lcm c ∧ ∀ x ∈ l, x ∣ l.foldl Nat.lcm c
  | [], c => by simp
  | y :: l, c => by
    obtain ⟨h1, h2⟩ := foldl_lcm_dvd l (Nat.lcm c y)
    refine ⟨(Nat.dvd_lcm_left c y).trans h1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (Nat.dvd_lcm_right c x).trans h1
    · exact h2 x hx

lemma dvd_mergeM (n e : List ℕ) (i : ℕ) (hi : i < n.length) (he : i < e.length) :
    n.getD i 1 ∣ mergeM n e * e.getD i 0 := by
  have hx : n.getD i 1 / Nat.gcd (n.getD i 1) (e.getD i 0) ∣ mergeM n e := by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ he]
    unfold mergeM
    apply (foldl_lcm_dvd _ 1).2
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hi, he], ?_⟩
    simp [List.getElem_zipWith]
  have := Nat.mul_dvd_mul hx (Nat.gcd_dvd_right (n.getD i 1) (e.getD i 0))
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at this

variable {X}

lemma ev_ofP' (ev : Lvl 0 →+* L) (hX : ev (Lvl.x 0) = X) (p : PQ) :
    ev (GCRoute.lofP p) = phi X p := GCRoute.ev_ofP ev hX p

omit [CharZero L] in
lemma ofP_ne_zero (ev : Lvl 0 →+* L) (p : PQ) (hp : p ≠ 0) : ev (GCRoute.lofP p) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ ev.injective]
  intro h0
  have := congrArg GCRoute.eRF h0
  erw [GCRoute.eRF_ofP] at this
  rw [map_zero, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at this
  exact hp (CPolynomial.toPoly_injective (by rw [this, CPolynomial.toPoly_zero]))

lemma ev_eq_div (ev : Lvl 0 →+* L) (hX : ev (Lvl.x 0) = X) (a : Lvl 0) :
    ev a = phi X a.1.num / phi X a.1.den := by
  have h : a = GCRoute.lofP a.1.num / GCRoute.lofP a.1.den := by
    apply GCRoute.eRF.injective
    rw [map_div₀]
    erw [GCRoute.eRF_ofP, GCRoute.eRF_ofP]
    rfl
  calc ev a = ev (GCRoute.lofP a.1.num / GCRoute.lofP a.1.den) := congrArg ev h
    _ = _ := by rw [map_div₀, ev_ofP' ev hX, ev_ofP' ev hX]

lemma pow_aux {F : Type} [Field F] (D N : F) (hD : D ≠ 0) (K m : ℕ) (h : K ≤ m) :
    D ^ m * (N / D) ^ K = N ^ K * D ^ (m - K) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

lemma partA (p : XYMProblem) (ex : List ℕ) (ev : Lvl 0 →+* L) (hX : ev (Lvl.x 0) = X) (r : ℕ → L)
    (hlen : ex.length = p.n.length) (halen : p.a.length = p.n.length)
    (hlt : ∀ i < p.n.length, ex.getD i 0 < p.n.getD i 1)
    (hr : ∀ i < p.n.length, r i ^ p.n.getD i 1 = ev (p.a.getD i 0)) :
    (ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0) ^ mergeM p.n ex =
      ev (Frac.ofP (curveTM p ex)) := by
  rw [ev_ofP' ev hX, ev_ofP' ev hX]
  have hq : phi X (qM p ex) = ∏ i ∈ Finset.range p.n.length,
      (if 0 < ex.getD i 0 then phi X (p.a.getD i 0).1.den else 1) := by
    unfold qM; rw [qfold_eval, phi_one, one_mul, halen]
  have hT : phi X (curveTM p ex) = ∏ i ∈ Finset.range p.n.length, (if ex.getD i 0 = 0 then 1 else
        phi X (p.a.getD i 0).1.num ^ (mergeM p.n ex * ex.getD i 0 / p.n.getD i 1) *
        phi X (p.a.getD i 0).1.den ^ (mergeM p.n ex - mergeM p.n ex * ex.getD i 0 / p.n.getD i 1)) := by
    simp only [curveTM]
    rw [tfold_eval X (mergeM p.n ex) p.a p.n ex 1 halen, phi_one, one_mul, halen]
  rw [hq, hT, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases he : ex.getD i 0 = 0
  · simp only [he, lt_self_iff_false, ↓reduceIte, pow_zero, one_pow, mul_one]
  · have hpos : 0 < ex.getD i 0 := Nat.pos_of_ne_zero he
    rw [ite_eq_left hpos, ite_eq_right he]
    have hdvd := dvd_mergeM p.n ex i hi' (by omega)
    have hK := Nat.mul_div_cancel' hdvd
    have hKm : mergeM p.n ex * ex.getD i 0 / p.n.getD i 1 ≤ mergeM p.n ex :=
      Nat.div_le_of_le_mul (by
        have := hlt i hi'
        calc mergeM p.n ex * ex.getD i 0 ≤ mergeM p.n ex * p.n.getD i 1 :=
              Nat.mul_le_mul_left _ this.le
          _ = p.n.getD i 1 * mergeM p.n ex := mul_comm _ _)
    have hden : phi X (p.a.getD i 0).1.den ≠ 0 := by
      rw [← ev_ofP' ev hX]; exact ofP_ne_zero ev _ (p.a.getD i 0).1.den_ne_zero
    have hrA : r i ^ (ex.getD i 0 * mergeM p.n ex) = (phi X (p.a.getD i 0).1.num /
        phi X (p.a.getD i 0).1.den) ^ (mergeM p.n ex * ex.getD i 0 / p.n.getD i 1) := by
      have h' : ex.getD i 0 * mergeM p.n ex =
          p.n.getD i 1 * (mergeM p.n ex * ex.getD i 0 / p.n.getD i 1) := by rw [hK, mul_comm]
      rw [h', pow_mul, hr i hi', ev_eq_div ev hX]
    rw [← pow_mul, hrA, pow_aux _ _ hden _ _ hKm]

end Fold

section S3

lemma toPoly_curve (m : ℕ) (hm : 1 ≤ m) (T : PQ) :
    (⟨m, (-T) :: List.replicate (m - 1) 0⟩ : Curve).toPoly =
      Polynomial.X ^ m - Polynomial.C (CPolynomial.toPoly T) := by
  simp only [Curve.toPoly]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun i _ => by simp [List.getD_eq_getElem?_getD])]
  simp [CPolynomial.toPoly_neg, sub_eq_add_neg]

lemma not_irred_pow (K : Type) [Field K] [IsAlgClosed K] (m d k : ℕ) (hd : 2 ≤ d) (hk : m = d * k)
    (hk1 : 1 ≤ k) (c : K) (U : K[X]) :
    ¬ Irreducible ((Polynomial.X : K[X][X]) ^ m - Polynomial.C (Polynomial.C c * U ^ d)) := by
  intro hA
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < d)
  set V : K[X] := Polynomial.C γ * U with hV
  have hF : (Polynomial.X : K[X][X]) ^ m - Polynomial.C (Polynomial.C c * U ^ d) =
      (Polynomial.X ^ k) ^ d - (Polynomial.C V) ^ d := by
    rw [← pow_mul, mul_comm k d, ← hk, ← Polynomial.C_pow, hV, mul_pow, ← Polynomial.C_pow, hγ]
  obtain ⟨g, hg⟩ := sub_dvd_pow_sub_pow (Polynomial.X ^ k : K[X][X]) (Polynomial.C V) d
  rw [← hF] at hg
  have hdeg1 : ((Polynomial.X : K[X][X]) ^ k - Polynomial.C V).natDegree = k :=
    Polynomial.natDegree_X_pow_sub_C
  rcases hA.isUnit_or_isUnit hg with h | h
  · have := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  · obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 h
    have := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_mul_C hu.ne_zero, hdeg1, Polynomial.natDegree_X_pow_sub_C] at this
    have : d * k ≤ 1 * k := by omega
    have := Nat.le_of_mul_le_mul_right this (by omega)
    omega

end S3

end Hlp

section Statements

variable {L : Type} [Field L] [Differential L]

local notation "τ" => CPolynomial.toPoly

/-- **C7b-S3 (dependent radicals are outside class C).** If `T` is a constant times a `d`-th power with
`d ≥ 2`, `d ∣ m` (e.g. `√x·√(4x)`: `T = 4x²`; `√(4x²+2)·√(6x²+3)`: `T = 12·(2x²+1)²`), the curve is not absolutely
irreducible, so the input is not in `SC` (the run's `total` makes no promise; an answer it gives still reads, S6). -/
theorem notAbsIrr_of_pow (p : XYMProblem) (ex : List ℕ) (c : ℚ) (U : ℚ[X]) (d : ℕ) (hd : 2 ≤ d)
    (hdm : d ∣ mergeM p.n ex) (hT : τ (curveTM p ex) = Polynomial.C c * U ^ d) :
    ¬ Risch.GC.C6c.SC ⟨curveM p ex, [], 1⟩ := by
  rintro ⟨⟨hV, -, -⟩, hA⟩
  have hm2 : 2 ≤ mergeM p.n ex := by
    simp only [Curve.Valid, curveM, Bool.and_eq_true] at hV
    exact of_decide_eq_true hV.1
  obtain ⟨k, hk⟩ := hdm
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk; omega
    · exact h
  unfold AbsIrr at hA
  simp only [curveM] at hA
  rw [Hlp.toPoly_curve _ (by omega), hT] at hA
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.coe_mapRingHom, Polynomial.map_mul] at hA
  exact Hlp.not_irred_pow _ _ _ _ hd hk hk1 _ _ hA

/-- **C7b-S4 (the check's meaning; trusted).** For any values `rᵢ` with `rᵢ^nᵢ = aᵢ(X)` (every branch), a passing
check gives `w^m = T(X)` for `w = q(X)·∏ rᵢ^eᵢ`, and the source's value is `Σ numⱼ(X)·w^j / den(X)` wherever the
source is defined. No sign: the identity holds in `A`. -/
theorem checkSrcM_eval [CharZero L] (p : XYMProblem) (ex : List ℕ) (inp : AlgInput)
    (hc : checkSrcM p ex inp = true) (ev : Lvl 0 →+* L) (X : L) (hX : ev (Lvl.x 0) = X) (r θ : ℕ → L)
    (hr : ∀ i < p.n.length, r i ^ p.n.getD i 1 = ev (p.a.getD i 0)) (hd : MDef X r θ p.src.f) :
    (ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0) ^ mergeM p.n ex =
        ev (Frac.ofP (curveTM p ex)) ∧
      p.src.f.eval X r θ = (∑ j ∈ Finset.range inp.num.length, ev (Frac.ofP (inp.num.getD j 0)) *
        (ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0) ^ j) /
        ev (Frac.ofP inp.den) := by
  have hc' := hc
  simp only [checkSrcM, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, halen⟩, hall⟩, hm2⟩, hCn⟩, hClow⟩, hden⟩, hnum⟩, hmatch⟩ := hc'
  have hlt : ∀ i < p.n.length, ex.getD i 0 < p.n.getD i 1 := by
    intro i hi
    have hi' : i < (List.zipWith (fun ei ni => decide (ei < ni)) ex p.n).length := by
      simp [hlen, hi]
    have := List.all_eq_true.1 hall _ (List.getElem_mem hi')
    simp only [List.getElem_zipWith, id, decide_eq_true_eq] at this
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
    exact this
  have hn : ∀ i < p.n.length, 0 < p.n.getD i 1 := fun i hi => lt_of_le_of_lt (Nat.zero_le _) (hlt i hi)
  refine ⟨Hlp.partA p ex ev hX r hlen halen hlt hr, ?_⟩
  cases hf : fracGCm p.n p.a p.src.f with
  | none => rw [hf] at hmatch; simp at hmatch
  | some NM =>
    obtain ⟨N, M⟩ := NM
    rw [hf] at hmatch
    obtain ⟨hN, hM, hM0, hfe⟩ := Hlp.fracGCm_eval p.n p.a r halen hn hr X hX θ p.src.f N M hf hd
    have hw : Hlp.apEval ev p.n r (wA p ex) = ev (Frac.ofP (qM p ex)) *
        ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0 :=
      Hlp.apEval_apMono p.n p.a r halen hn hr ex _
    have hwl : (wA p ex).length ≤ p.n.prod := (Hlp.apMono_length _ _ _ _).le
    have hGe : Hlp.apEval ev p.n r ((List.range (mergeM p.n ex)).foldl (fun acc j =>
        apAdd acc (apScale (Frac.ofP (inp.num.getD j 0)) (apPow p.n p.a (wA p ex) j))) (apZero p.n)) =
        ∑ j ∈ Finset.range (mergeM p.n ex), ev (Frac.ofP (inp.num.getD j 0)) *
          Hlp.apEval ev p.n r (wA p ex) ^ j := by
      rw [Hlp.foldl_range_eval _ _ _ (fun j => ev (Frac.ofP (inp.num.getD j 0)) *
          Hlp.apEval ev p.n r (wA p ex) ^ j), Hlp.apEval_zero, zero_add]
      intro acc j
      rw [Hlp.apEval_add]
      erw [Hlp.apEval_scale]
      rw [Hlp.apEval_apPow p.n p.a r halen hn hr _ hwl]
    have hGl : ((List.range (mergeM p.n ex)).foldl (fun acc j =>
        apAdd acc (apScale (Frac.ofP (inp.num.getD j 0)) (apPow p.n p.a (wA p ex) j)))
          (apZero p.n)).length ≤ p.n.prod := by
      refine Hlp.foldl_wf (fun acc => acc.length ≤ p.n.prod) _ (fun acc j h => ?_) _ _
        (by simp [apZero])
      simp only [Hlp.apAdd_length, apScale, List.length_map]
      exact max_le h (Hlp.apPow_wf _ _ _ _)
    have h0 := Hlp.apEval_of_isZero (ev := ev) p.n r _ hmatch
    rw [Hlp.apEval_add, Hlp.apEval_apMul p.n p.a r halen hn hr _ _ hGl hM, Hlp.apEval_neg] at h0
    erw [Hlp.apEval_scale] at h0
    rw [hGe, hw] at h0
    have hd0 : ev (Frac.ofP inp.den) ≠ 0 := Hlp.ofP_ne_zero ev _ hden
    rw [hfe, hnum, div_eq_div_iff hM0 hd0]
    linear_combination -h0

end Statements

end Risch.C7b


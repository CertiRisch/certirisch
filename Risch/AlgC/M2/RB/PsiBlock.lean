import Risch.AlgC.M2.RB.PsiSem

/-!
# ADR 0058 part B, stage B2: `psiBlockNF`'s entries

`psiBlockNF`'s nested loops add, for each factor `fe` of `R_j` over `NF P` and each `(m, k, l)`, the
value `blkV fe m k l` to cell `(m·dᵢ + k, l)` (`psiBlockNF_eq`). Each loop level is an additive update
of a fixed-shape table (`Additive`), so the entry at `(r, c)` is `Σ_fe blkV fe (r / dᵢ) (r % dᵢ) c`
(`psiBlockNF_get`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch.NumField Risch.GC

/-- The value `psiBlockNF` adds at cell `(m·dᵢ + k, l)` for the factor `fe`. -/
noncomputable def blkV (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (Ri Rj : PQ) (fe : Poly (NF P) × ℕ) (m k l : ℕ) : ℚ :=
  let di := Ri.natDegree
  let dj := Rj.natDegree
  let psRi := psGen id ((List.range (di + 1)).map fun k => Ri.coeff k).toArray di di
  let trQ : NF P → ℚ := fun x =>
    ((List.range di).map fun k => (if h : k < P.d then x.coord ⟨k, h⟩ else 0) * psRi[k]!).sum
  let crd : NF P → ℕ → ℚ := fun x k => if h : k < P.d then x.coord ⟨k, h⟩ else 0
  let S := fe.1
  let d := S.natDegree
  let a : Array (NF P) := ((List.range (d + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray
  let pi := -(a[d - 1]!) * NF.ofRat ((d : ℚ)⁻¹)
  let ts := psGen NF.ofRat a d dj
  crd pi k * trQ (NF.gen ^ m * ts[l]!)

/-- Add `v` to cell `(i, l)`. -/
def cellAdd (blk : Array (Array ℚ)) (i l : ℕ) (v : ℚ) : Array (Array ℚ) :=
  blk.modify i fun row => row.modify l (· + v)

theorem psiBlockNF_eq (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (Ri Rj : PQ) :
    psiBlockNF F P Ri Rj =
      ((F P).factor (Risch.AlgC.F2.liftQ (P := P) Rj)).foldl (fun blk fe =>
        (List.range' 0 Ri.natDegree).foldl (fun blk m =>
          (List.range' 0 Ri.natDegree).foldl (fun blk k =>
            (List.range' 0 Rj.natDegree).foldl (fun blk l =>
              cellAdd blk (m * Ri.natDegree + k) l (blkV P Ri Rj fe m k l)) blk) blk) blk)
        (Array.replicate (Ri.natDegree * Ri.natDegree) (Array.replicate Rj.natDegree 0)) := by
  unfold psiBlockNF
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
  simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, bind_pure]
  rfl

/-! ### Additive updates of a fixed-shape table -/

/-- Entry `(r, c)`. -/
def cell (blk : Array (Array ℚ)) (r c : ℕ) : ℚ := (blk[r]!)[c]!

/-- `blk` has `N` rows of `M` entries. -/
def Shape (blk : Array (Array ℚ)) (N M : ℕ) : Prop := blk.size = N ∧ ∀ r < N, blk[r]!.size = M

/-- `U` keeps the shape and adds `D r c` to every cell. -/
def Additive (U : Array (Array ℚ) → Array (Array ℚ)) (D : ℕ → ℕ → ℚ) (N M : ℕ) : Prop :=
  ∀ blk, Shape blk N M → Shape (U blk) N M ∧ ∀ r < N, ∀ c < M, cell (U blk) r c = cell blk r c + D r c

lemma additive_cellAdd {N M i l : ℕ} (hi : i < N) (_hl : l < M) (v : ℚ) :
    Additive (fun blk => cellAdd blk i l v) (fun r c => if r = i ∧ c = l then v else 0) N M := by
  intro blk ⟨hN, hM⟩
  have hrow : ∀ r < N, (cellAdd blk i l v)[r]! =
      if r = i then blk[r]!.modify l (· + v) else blk[r]! := by
    intro r hr
    rw [cellAdd, getElem!_pos (blk.modify i _) r (by rw [Array.size_modify, hN]; exact hr),
      Array.getElem_modify, getElem!_pos blk r (by rw [hN]; exact hr)]
    by_cases h : i = r
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨⟨by show (cellAdd blk i l v).size = N; rw [cellAdd, Array.size_modify, hN], fun r hr => ?_⟩,
    fun r hr c hc => ?_⟩
  · show (cellAdd blk i l v)[r]!.size = M
    rw [hrow r hr]; split_ifs <;> simp [hM r hr]
  · show cell (cellAdd blk i l v) r c = _
    unfold cell
    rw [hrow r hr]
    by_cases hri : r = i
    · subst hri
      rw [ite_eq_left_of_eq_true _ _ (eq_self r), getElem!_pos (blk[r]!.modify l _) c (by rw [Array.size_modify, hM r hr]; exact hc),
        Array.getElem_modify, getElem!_pos blk[r]! c (by rw [hM r hr]; exact hc)]
      by_cases hcl : l = c
      · subst hcl; simp
      · simp [hcl, Ne.symm hcl]
    · simp [hri]

lemma additive_foldl {α : Type*} {N M : ℕ} (L : List α) (U : α → Array (Array ℚ) → Array (Array ℚ))
    (D : α → ℕ → ℕ → ℚ) (h : ∀ x ∈ L, Additive (U x) (D x) N M) :
    Additive (fun blk => L.foldl (fun b x => U x b) blk) (fun r c => (L.map fun x => D x r c).sum) N M := by
  induction L with
  | nil => intro blk hb; exact ⟨hb, fun r _ c _ => by simp⟩
  | cons x L ih =>
    intro blk hb
    obtain ⟨hs1, he1⟩ := h x List.mem_cons_self blk hb
    obtain ⟨hs2, he2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (U x blk) hs1
    refine ⟨hs2, fun r hr c hc => ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [he2 r hr c hc, he1 r hr c hc, add_assoc]

lemma list_sum_range'_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range' 0 n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.range_eq_range', Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
    Multiset.map_coe, Multiset.sum_coe]

/-- **`psiBlockNF`'s entries.** -/
theorem psiBlockNF_get (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (Ri Rj : PQ) (r c : ℕ) (hr : r < Ri.natDegree * Ri.natDegree)
    (hc : c < Rj.natDegree) :
    cell (psiBlockNF F P Ri Rj) r c =
      (((F P).factor (Risch.AlgC.F2.liftQ (P := P) Rj)).map fun fe =>
        blkV P Ri Rj fe (r / Ri.natDegree) (r % Ri.natDegree) c).sum := by
  set di := Ri.natDegree
  set dj := Rj.natDegree
  set L := (F P).factor (Risch.AlgC.F2.liftQ (P := P) Rj)
  have hdi : 0 < di := by
    rcases Nat.eq_zero_or_pos di with h | h
    · rw [h] at hr; simp at hr
    · exact h
  -- each level is additive
  have h4 : ∀ fe m k, m < di → k < di → Additive
      (fun blk => (List.range' 0 dj).foldl (fun b l => cellAdd b (m * di + k) l (blkV P Ri Rj fe m k l)) blk)
      (fun r c => ((List.range' 0 dj).map fun l =>
        if r = m * di + k ∧ c = l then blkV P Ri Rj fe m k l else 0).sum) (di * di) dj := by
    intro fe m k hm hk
    refine additive_foldl _ (fun l b => cellAdd b (m * di + k) l (blkV P Ri Rj fe m k l)) _ fun l hl => ?_
    simp only [List.mem_range'_1] at hl
    exact additive_cellAdd (by nlinarith) (by omega) _
  have h3 : ∀ fe m, m < di → Additive
      (fun blk => (List.range' 0 di).foldl (fun b k =>
        (List.range' 0 dj).foldl (fun b l => cellAdd b (m * di + k) l (blkV P Ri Rj fe m k l)) b) blk)
      (fun r c => ((List.range' 0 di).map fun k => ((List.range' 0 dj).map fun l =>
        if r = m * di + k ∧ c = l then blkV P Ri Rj fe m k l else 0).sum).sum) (di * di) dj := by
    intro fe m hm
    refine additive_foldl _ (fun k b => (List.range' 0 dj).foldl
      (fun b l => cellAdd b (m * di + k) l (blkV P Ri Rj fe m k l)) b) _ fun k hk => ?_
    simp only [List.mem_range'_1] at hk
    exact h4 fe m k hm (by omega)
  have h2 : ∀ fe, Additive
      (fun blk => (List.range' 0 di).foldl (fun b m => (List.range' 0 di).foldl (fun b k =>
        (List.range' 0 dj).foldl (fun b l => cellAdd b (m * di + k) l (blkV P Ri Rj fe m k l)) b) b) blk)
      (fun r c => ((List.range' 0 di).map fun m => ((List.range' 0 di).map fun k => ((List.range' 0 dj).map fun l =>
        if r = m * di + k ∧ c = l then blkV P Ri Rj fe m k l else 0).sum).sum).sum) (di * di) dj := by
    intro fe
    refine additive_foldl _ (fun m b => (List.range' 0 di).foldl (fun b k =>
      (List.range' 0 dj).foldl (fun b l => cellAdd b (m * di + k) l (blkV P Ri Rj fe m k l)) b) b) _
      fun m hm => ?_
    simp only [List.mem_range'_1] at hm
    exact h3 fe m (by omega)
  have h1 := additive_foldl L _ _ fun fe _ => h2 fe
  have hinit : Shape (Array.replicate (di * di) (Array.replicate dj (0 : ℚ))) (di * di) dj :=
    ⟨by simp, fun r hr => by rw [getElem!_pos _ r (by simpa using hr)]; simp⟩
  have hcell0 : cell (Array.replicate (di * di) (Array.replicate dj (0 : ℚ))) r c = 0 := by
    unfold cell
    rw [getElem!_pos _ r (by simpa using hr), Array.getElem_replicate,
      getElem!_pos _ c (by simpa using hc), Array.getElem_replicate]
  rw [psiBlockNF_eq]
  rw [(h1 _ hinit).2 r hr c hc, hcell0, zero_add]
  refine congrArg List.sum (List.map_congr_left fun fe _ => ?_)
  simp only [list_sum_range'_zero]
  rw [Finset.sum_eq_single (r / di)]
  · rw [Finset.sum_eq_single (r % di)]
    · rw [Finset.sum_eq_single c]
      · rw [if_pos ⟨(Nat.div_add_mod' r di).symm, rfl⟩]
      · intro l _ hl; rw [if_neg (fun h => hl h.2.symm)]
      · intro h; exact absurd (Finset.mem_range.2 hc) h
    · intro k hk hkr
      refine Finset.sum_eq_zero fun l _ => if_neg fun h => hkr ?_
      have := h.1; simp only [Finset.mem_range] at hk
      have e1 : r % di = k := by
        rw [this, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      exact e1.symm
    · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt r hdi)) h
  · intro m hm hmr
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => if_neg fun h => hmr ?_
    simp only [Finset.mem_range] at hk
    have := h.1
    rw [this, Nat.mul_comm, Nat.mul_add_div hdi, Nat.div_eq_of_lt hk, add_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.div_lt_of_lt_mul hr)) h

end Risch.AlgC.M2

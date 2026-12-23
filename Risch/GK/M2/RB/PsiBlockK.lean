import Risch.GK.M2.RB.EmbK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): `psiBlockNF`'s entries over `K`

Port of `Risch/AlgC/M2/RB/PsiBlock.lean`: `psiBlockNF`'s loops (over `K`, `Kᵢ = NF (presField w)`) add, for each
factor `fe` of `R_j` over `Kᵢ` (the run's `FDk`) and each `(m, k, l)`, the value `blkVK fe m k l` to cell
`(m·dᵢ + k, l)` (`psiBlockNFK_eq`); each loop level is an additive update of a fixed-shape table (`AdditiveK`), so
the entry at `(r, c)` is `Σ_fe blkVK fe (r / dᵢ) (r % dᵢ) c` (`psiBlockNFK_get`). Same proofs as ℚ's, over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.M2

open CompPoly Risch Risch.NumField Risch.GC Risch.AlgCK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `0` as the default. -/
local instance instInhabitedK' : Inhabited K := ⟨0⟩

/-- Add `v` to cellK `(i, l)`. -/
def cellAddK (blk : Array (Array K)) (i l : ℕ) (v : K) : Array (Array K) :=
  blk.modify i fun row => row.modify l (· + v)

/-! ### Additive updates of a fixed-shape table -/

/-- Entry `(r, c)`. -/
def cellK (blk : Array (Array K)) (r c : ℕ) : K := (blk[r]!)[c]!

/-- `blk` has `N` rows of `M` entries. -/
def ShapeK (blk : Array (Array K)) (N M : ℕ) : Prop := blk.size = N ∧ ∀ r < N, blk[r]!.size = M

/-- `U` keeps the shape and adds `D r c` to every cellK. -/
def AdditiveK (U : Array (Array K) → Array (Array K)) (D : ℕ → ℕ → K) (N M : ℕ) : Prop :=
  ∀ blk, ShapeK blk N M → ShapeK (U blk) N M ∧ ∀ r < N, ∀ c < M, cellK (U blk) r c = cellK blk r c + D r c

lemma additive_cellAddK {N M i l : ℕ} (hi : i < N) (_hl : l < M) (v : K) :
    AdditiveK (fun blk => cellAddK blk i l v) (fun r c => if r = i ∧ c = l then v else 0) N M := by
  intro blk ⟨hN, hM⟩
  have hrow : ∀ r < N, (cellAddK blk i l v)[r]! =
      if r = i then blk[r]!.modify l (· + v) else blk[r]! := by
    intro r hr
    rw [cellAddK, getElem!_pos (blk.modify i _) r (by rw [Array.size_modify, hN]; exact hr),
      Array.getElem_modify, getElem!_pos blk r (by rw [hN]; exact hr)]
    by_cases h : i = r
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨⟨by show (cellAddK blk i l v).size = N; rw [cellAddK, Array.size_modify, hN], fun r hr => ?_⟩,
    fun r hr c hc => ?_⟩
  · show (cellAddK blk i l v)[r]!.size = M
    rw [hrow r hr]; split_ifs <;> simp [hM r hr]
  · show cellK (cellAddK blk i l v) r c = _
    unfold cellK
    rw [hrow r hr]
    by_cases hri : r = i
    · subst hri
      rw [ite_eq_left_of_eq_true _ _ (eq_self r), getElem!_pos (blk[r]!.modify l _) c (by rw [Array.size_modify, hM r hr]; exact hc),
        Array.getElem_modify, getElem!_pos blk[r]! c (by rw [hM r hr]; exact hc)]
      by_cases hcl : l = c
      · subst hcl; simp
      · simp [hcl, Ne.symm hcl]
    · simp [hri]

lemma additive_foldlK {α : Type*} {N M : ℕ} (L : List α) (U : α → Array (Array K) → Array (Array K))
    (D : α → ℕ → ℕ → K) (h : ∀ x ∈ L, AdditiveK (U x) (D x) N M) :
    AdditiveK (fun blk => L.foldl (fun b x => U x b) blk) (fun r c => (L.map fun x => D x r c).sum) N M := by
  induction L with
  | nil => intro blk hb; exact ⟨hb, fun r _ c _ => by simp⟩
  | cons x L ih =>
    intro blk hb
    obtain ⟨hs1, he1⟩ := h x List.mem_cons_self blk hb
    obtain ⟨hs2, he2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (U x blk) hs1
    refine ⟨hs2, fun r hr c hc => ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [he2 r hr c hc, he1 r hr c hc, add_assoc]

lemma list_sum_range'_zeroK {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range' 0 n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.range_eq_range', Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
    Multiset.map_coe, Multiset.sum_coe]

variable [ClassCBase K]

/-- The value `psiBlockNF` adds at cell `(m·dᵢ + k, l)` for the factor `fe`. -/
noncomputable def blkVK (Ri Rj : Poly K) (w : PresW) (h : checkPres Ri w = true) (fe : Poly (NF (presField w)) × ℕ)
    (m k l : ℕ) : K :=
  haveI := fact_presField Ri w h
  let di := Ri.natDegree
  let dj := Rj.natDegree
  let S := fe.1
  let d := S.natDegree
  let a : Array (NF (presField w)) := ((List.range (d + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray
  let pi := -(a[d - 1]!) * NF.ofRat ((d : ℚ)⁻¹)
  let ts := Risch.AlgC.M2.psGen NF.ofRat a d dj
  crdK di w pi k * trKi di w (psK Ri di) ((NF.ofCPoly w.θ : NF (presField w)) ^ m * ts[l]!)

theorem psiBlockNFK_eq (Ri Rj : Poly K) (w : PresW) (h : checkPres Ri w = true) :
    psiBlockNF Ri Rj w h =
      (haveI := fact_presField Ri w h
       (Risch.GK.C4.FDk (presField w)).factor (CM.pm (presHom Ri w h) Rj)).foldl (fun blk fe =>
        (List.range' 0 Ri.natDegree).foldl (fun blk m =>
          (List.range' 0 Ri.natDegree).foldl (fun blk k =>
            (List.range' 0 Rj.natDegree).foldl (fun blk l =>
              cellAddK blk (m * Ri.natDegree + k) l (blkVK Ri Rj w h fe m k l)) blk) blk) blk)
        (Array.replicate (Ri.natDegree * Ri.natDegree) (Array.replicate Rj.natDegree 0)) := by
  unfold psiBlockNF
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
  simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, bind_pure]
  rfl

/-- **`psiBlockNF`'s entries.** -/
theorem psiBlockNFK_get (Ri Rj : Poly K) (w : PresW) (h : checkPres Ri w = true) (r c : ℕ)
    (hr : r < Ri.natDegree * Ri.natDegree) (hc : c < Rj.natDegree) :
    cellK (psiBlockNF Ri Rj w h) r c =
      ((haveI := fact_presField Ri w h
        (Risch.GK.C4.FDk (presField w)).factor (CM.pm (presHom Ri w h) Rj)).map fun fe =>
        blkVK Ri Rj w h fe (r / Ri.natDegree) (r % Ri.natDegree) c).sum := by
  have := fact_presField Ri w h
  set di := Ri.natDegree
  set dj := Rj.natDegree
  set L := (Risch.GK.C4.FDk (presField w)).factor (CM.pm (presHom Ri w h) Rj)
  have hdi : 0 < di := by
    rcases Nat.eq_zero_or_pos di with h | h
    · rw [h] at hr; simp at hr
    · exact h
  -- each level is additive
  have h4 : ∀ fe m k, m < di → k < di → AdditiveK
      (fun blk => (List.range' 0 dj).foldl (fun b l => cellAddK b (m * di + k) l (blkVK Ri Rj w h fe m k l)) blk)
      (fun r c => ((List.range' 0 dj).map fun l =>
        if r = m * di + k ∧ c = l then blkVK Ri Rj w h fe m k l else 0).sum) (di * di) dj := by
    intro fe m k hm hk
    refine additive_foldlK _ (fun l b => cellAddK b (m * di + k) l (blkVK Ri Rj w h fe m k l)) _ fun l hl => ?_
    simp only [List.mem_range'_1] at hl
    exact additive_cellAddK (by nlinarith) (by omega) _
  have h3 : ∀ fe m, m < di → AdditiveK
      (fun blk => (List.range' 0 di).foldl (fun b k =>
        (List.range' 0 dj).foldl (fun b l => cellAddK b (m * di + k) l (blkVK Ri Rj w h fe m k l)) b) blk)
      (fun r c => ((List.range' 0 di).map fun k => ((List.range' 0 dj).map fun l =>
        if r = m * di + k ∧ c = l then blkVK Ri Rj w h fe m k l else 0).sum).sum) (di * di) dj := by
    intro fe m hm
    refine additive_foldlK _ (fun k b => (List.range' 0 dj).foldl
      (fun b l => cellAddK b (m * di + k) l (blkVK Ri Rj w h fe m k l)) b) _ fun k hk => ?_
    simp only [List.mem_range'_1] at hk
    exact h4 fe m k hm (by omega)
  have h2 : ∀ fe, AdditiveK
      (fun blk => (List.range' 0 di).foldl (fun b m => (List.range' 0 di).foldl (fun b k =>
        (List.range' 0 dj).foldl (fun b l => cellAddK b (m * di + k) l (blkVK Ri Rj w h fe m k l)) b) b) blk)
      (fun r c => ((List.range' 0 di).map fun m => ((List.range' 0 di).map fun k => ((List.range' 0 dj).map fun l =>
        if r = m * di + k ∧ c = l then blkVK Ri Rj w h fe m k l else 0).sum).sum).sum) (di * di) dj := by
    intro fe
    refine additive_foldlK _ (fun m b => (List.range' 0 di).foldl (fun b k =>
      (List.range' 0 dj).foldl (fun b l => cellAddK b (m * di + k) l (blkVK Ri Rj w h fe m k l)) b) b) _
      fun m hm => ?_
    simp only [List.mem_range'_1] at hm
    exact h3 fe m (by omega)
  have h1 := additive_foldlK L _ _ fun fe _ => h2 fe
  have hinit : ShapeK (Array.replicate (di * di) (Array.replicate dj (0 : K))) (di * di) dj :=
    ⟨by simp, fun r hr => by rw [getElem!_pos _ r (by simpa using hr)]; simp⟩
  have hcell0 : cellK (Array.replicate (di * di) (Array.replicate dj (0 : K))) r c = 0 := by
    unfold cellK
    rw [getElem!_pos _ r (by simpa using hr), Array.getElem_replicate,
      getElem!_pos _ c (by simpa using hc), Array.getElem_replicate]
  rw [psiBlockNFK_eq]
  rw [(h1 _ hinit).2 r hr c hc, hcell0, zero_add]
  refine congrArg List.sum (List.map_congr_left fun fe _ => ?_)
  simp only [list_sum_range'_zeroK]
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

end Risch.GK.M2

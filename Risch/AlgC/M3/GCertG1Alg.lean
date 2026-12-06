import Risch.AlgC.M3.GCertG1Sem
import Risch.GC.K.OrderGlue
import Risch.Linear.SolveF

/-!
# ADR 0060 stage S5b2: the algebra of `gcertOf3`'s loop (§11ak steps 3–4)

* **K4 is invariant:** `colUpd` is `N ↦ N·E` and `rowUpd` is `S ↦ E⁻¹·S` (`c_k ≠ 0`), so `N·S = I` is kept
  (`k4_step`).
* `kerVec` returns a nonzero kernel vector, and returns one whenever `leftInvOf Ψ` is not a left inverse of a square
  `Ψ` (`kerVec_spec`, `kerVec_some`).
* `pivot` lies on `c`'s support and has the least `d` there (`pivot_spec`).
* `readD` is the largest `i ∈ [lo, hi]` passing the test, or `lo` (`readD_spec`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

/-! ### K4 -/

lemma tp_pC (a : ℚ) : tp (pC a) = Polynomial.C a := CPolynomial.C_toPoly a

lemma mget_tab (n : ℕ) (f : ℕ → ℕ → PQ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    mget ((List.range n).map fun i => (List.range n).map fun j => f i j) i j = f i j := by
  simp [mget, List.getD_eq_getElem?_getD, hi, hj]

section K4

variable (n : ℕ) (c : Fin n → ℚ) (d : List ℤ) (k : ℕ)

/-- `c` extended by `0`. -/
def cc (t : ℕ) : ℚ := if h : t < n then c ⟨t, h⟩ else 0

/-- The column operation as a matrix: column `k` is `(cₜ x^{(dₜ−dₖ)₊})ₜ`. -/
noncomputable def emat : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j =>
  if (j : ℕ) = k then Polynomial.C (cc n c i) * X ^ (d.getD i 0 - d.getD k 0).toNat
  else if i = j then 1 else 0

/-- Its inverse (for `c_k ≠ 0`). -/
noncomputable def einv : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j =>
  if (j : ℕ) = k then
    (if (i : ℕ) = k then Polynomial.C (1 / cc n c k)
     else -(Polynomial.C (cc n c i / cc n c k) * X ^ (d.getD i 0 - d.getD k 0).toNat))
  else if i = j then 1 else 0

lemma emat_mul_einv (hk : k < n) (hck : cc n c k ≠ 0) : emat n c d k * einv n c d k = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, emat, einv, Matrix.of_apply, Matrix.one_apply]
  set K : Fin n := ⟨k, hk⟩
  have hK : ∀ x : Fin n, (x : ℕ) = k ↔ x = K := fun x => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  simp only [hK]
  rw [Fintype.sum_eq_add_sum_compl K]
  have hcomp : ∀ x ∈ ({K}ᶜ : Finset (Fin n)), x ≠ K := fun x hx => by simpa using hx
  by_cases hj : j = K
  · subst hj
    simp only [if_pos rfl]
    by_cases hi : i = K
    · subst hi
      rw [Finset.sum_eq_zero fun x hx => by
        rw [if_neg (hcomp x hx), if_neg (Ne.symm (hcomp x hx)), zero_mul]]
      simp only [ite_true, add_zero, show (K : ℕ) = k from rfl, sub_self, Int.toNat_zero, pow_zero, mul_one,
        ← Polynomial.C_mul]
      rw [mul_one_div_cancel hck, Polynomial.C_1]
    · have hiK : i ∈ ({K}ᶜ : Finset (Fin n)) := by simpa using hi
      rw [Finset.sum_eq_single_of_mem i hiK fun x hx hxi => by
        rw [if_neg (hcomp x hx), if_neg (Ne.symm hxi), zero_mul]]
      simp only [hi, if_false, ite_true, one_mul]
      rw [div_eq_mul_one_div (cc n c i), Polynomial.C_mul]
      ring
  · simp only [if_neg hj, Ne.symm hj, if_false, mul_zero, zero_add]
    have hjK : j ∈ ({K}ᶜ : Finset (Fin n)) := by simpa using hj
    rw [Finset.sum_eq_single_of_mem j hjK fun x hx hxj => by
      rw [if_neg (hcomp x hx), if_neg hxj, mul_zero]]
    rw [if_neg hj, if_pos rfl, mul_one]

lemma toMat_colUpd (N : Mat) : Risch.GC.K.toMat (colUpd n N c d k) n = Risch.GC.K.toMat N n * emat n c d k := by
  refine Matrix.ext fun i j => ?_
  simp only [Risch.GC.K.toMat, Matrix.of_apply, Matrix.mul_apply, emat]
  have e : mget (colUpd n N c d k) i j = if (j : ℕ) = k then ((List.range n).map fun t =>
      pC (cc n c t) * pX ^ (d.getD t 0 - d.getD k 0).toNat * mget N i t).sum else mget N i j := by
    simp [colUpd, mget, List.getD_eq_getElem?_getD, i.2, j.2, cc]
  rw [e]
  by_cases hj : (j : ℕ) = k
  · rw [if_pos hj, toPoly_list_sum, List.map_map, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Function.comp_apply, CPolynomial.toPoly_mul, tp_pC, toPoly_pX_pow, if_pos hj]
    ring
  · rw [if_neg hj, Finset.sum_eq_single j]
    · simp [hj]
    · intro t _ htj
      simp [hj, htj]
    · intro h; exact absurd (Finset.mem_univ j) h

lemma toMat_rowUpd (S : Mat) : Risch.GC.K.toMat (rowUpd n S c d k) n = einv n c d k * Risch.GC.K.toMat S n := by
  refine Matrix.ext fun j l => ?_
  simp only [Risch.GC.K.toMat, Matrix.of_apply, Matrix.mul_apply, einv]
  have e : mget (rowUpd n S c d k) j l = if (j : ℕ) = k then pC (1 / cc n c k) * mget S k l
      else mget S j l - pC (cc n c j / cc n c k) * pX ^ (d.getD j 0 - d.getD k 0).toNat * mget S k l :=
    mget_tab n _ j l j.2 l.2
  rw [e]
  by_cases hkn : k < n
  · set K : Fin n := ⟨k, hkn⟩
    have hK : ∀ x : Fin n, (x : ℕ) = k ↔ x = K := fun x => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    simp only [hK]
    have hSk : mget S k l = mget S K l := rfl
    rw [Fintype.sum_eq_add_sum_compl K]
    have hcomp : ∀ x ∈ ({K}ᶜ : Finset (Fin n)), x ≠ K := fun x hx => by simpa using hx
    by_cases hj : j = K
    · subst hj
      rw [Finset.sum_eq_zero fun x hx => by rw [if_neg (hcomp x hx), if_neg (Ne.symm (hcomp x hx)), zero_mul]]
      simp [CPolynomial.toPoly_mul, tp_pC, hSk]
    · have hjK : j ∈ ({K}ᶜ : Finset (Fin n)) := by simpa using hj
      rw [Finset.sum_eq_single_of_mem j hjK fun x hx hxj => by
        rw [if_neg (hcomp x hx), if_neg (Ne.symm hxj), zero_mul]]
      simp only [hj, if_false, ite_true, one_mul, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, tp_pC,
        toPoly_pX_pow, hSk]
      ring
  · have hc0 : cc n c k = 0 := by simp [cc, hkn]
    have hj : ¬ ((j : ℕ) = k) := fun h => hkn (h ▸ j.2)
    have hp0 : pC 0 = 0 := CPolynomial.toPoly_injective (by rw [tp_pC, map_zero, CPolynomial.toPoly_zero])
    rw [if_neg hj, hc0, Finset.sum_eq_single j]
    · simp [hj, hp0]
    · intro t _ htj
      have htk : ¬ ((t : ℕ) = k) := fun h => hkn (h ▸ t.2)
      simp [htk, Ne.symm htj]
    · intro h; exact absurd (Finset.mem_univ j) h

/-- `meq` from equal `toMat`s. -/
lemma meq_of_toMat {A B : Mat} (h : Risch.GC.K.toMat A n = Risch.GC.K.toMat B n) : meq A B n n = true := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro i hi j hj
  have := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
  simp only [Risch.GC.K.toMat, Matrix.of_apply] at this
  exact CPolynomial.toPoly_injective this

/-- **K4 is invariant** under the loop's step. -/
lemma k4_step (N S : Mat) (hk : k < n) (hck : cc n c k ≠ 0)
    (h : Risch.GC.K.toMat (mmul N S n n n) n = 1) :
    Risch.GC.K.toMat (mmul (colUpd n N c d k) (rowUpd n S c d k) n n n) n = 1 := by
  rw [Risch.GC.K.toMat_mmul, toMat_colUpd, toMat_rowUpd, Matrix.mul_assoc, ← Matrix.mul_assoc (emat n c d k),
    emat_mul_einv n c d k hk hck, Matrix.one_mul, ← Risch.GC.K.toMat_mmul, h]

end K4

/-! ### `kerVec` and `pivot` -/

section Ker

lemma kerVec_spec {n : ℕ} {Ψ : List (List ℚ)} {c : Fin n → ℚ} (h : kerVec n Ψ = some c) :
    c ≠ 0 ∧ ∀ q : Fin n, ∑ j : Fin n, c j * (Ψ.getD j []).getD q 0 = 0 := by
  unfold kerVec at h
  obtain ⟨hmem, hne⟩ := List.find?_some h |> fun h' => (⟨List.mem_of_find?_eq_some h, h'⟩ : _ ∧ _)
  refine ⟨of_decide_eq_true hne, fun q => ?_⟩
  have := congrFun ((Risch.Linear.kernel_spec n n _).1 c (by rw [← Risch.Linear.kernelF_eq]; exact hmem)) q
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this

/-- A singular square `Ψ` has a kernel vector, which `kerVec` finds. -/
lemma kerVec_some {n : ℕ} {Ψ : List (List ℚ)} (hlen : Ψ.length = n) (h : leftInv (leftInvOf Ψ) Ψ = false) :
    ∃ c, kerVec n Ψ = some c := by
  subst hlen
  have hnot : ¬ ∀ c : Fin Ψ.length → ℚ,
      (∀ q : Fin Ψ.length, ∑ i, c i * (Ψ.getD i []).getD q 0 = 0) → c = 0 := fun hind => by
    rw [leftInv_leftInvOf Ψ hind] at h; exact Bool.noConfusion h
  push Not at hnot
  obtain ⟨x, hx, hx0⟩ := hnot
  set M : Matrix (Fin Ψ.length) (Fin Ψ.length) ℚ := fun k j => (Ψ.getD j []).getD k 0
  have hMx : M.mulVec x = 0 := funext fun q => by
    simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (hx q)
  have hspan := (Risch.Linear.kernel_spec _ _ M).2 x hMx
  rw [← Risch.Linear.kernelF_eq] at hspan
  unfold kerVec
  cases hf : (Risch.Linear.kernelF Ψ.length Ψ.length M).find? (fun v => decide (v ≠ 0)) with
  | some c => exact ⟨c, rfl⟩
  | none =>
    exfalso
    have hall : ∀ v ∈ Risch.Linear.kernelF Ψ.length Ψ.length M, v = 0 := fun v hv => by
      have := List.find?_eq_none.1 hf v hv
      simpa using this
    have : Submodule.span ℚ {v | v ∈ Risch.Linear.kernelF Ψ.length Ψ.length M} = ⊥ :=
      Submodule.span_eq_bot.2 fun v hv => hall v hv
    rw [this, Submodule.mem_bot] at hspan
    exact hx0 hspan

lemma pivot_spec {n : ℕ} (c : Fin n → ℚ) (hc : c ≠ 0) (d : List ℤ) :
    pivot n c d < n ∧ cc n c (pivot n c d) ≠ 0 ∧
      ∀ t < n, cc n c t ≠ 0 → d.getD (pivot n c d) 0 ≤ d.getD t 0 := by
  classical
  set sup := (List.range n).filter fun t => if h : t < n then c ⟨t, h⟩ ≠ 0 else false with hsup
  have hmem : ∀ t, t ∈ sup ↔ t < n ∧ cc n c t ≠ 0 := fun t => by
    simp only [hsup, List.mem_filter, List.mem_range, cc]
    constructor
    · rintro ⟨ht, h⟩; rw [dif_pos ht] at h ⊢; exact ⟨ht, of_decide_eq_true h⟩
    · rintro ⟨ht, h⟩; rw [dif_pos ht] at h ⊢; exact ⟨ht, decide_eq_true h⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin n, c i ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  have hne : sup ≠ [] := fun h0 => by
    have := (hmem i).2 ⟨i.2, by simp [cc, hi]⟩; rw [h0] at this; simp at this
  -- the fold keeps a member of `sup` with the least `d` among those seen
  have key : ∀ (l : List ℕ) (a : ℕ), a ∈ sup → (∀ t ∈ l, t ∈ sup) →
      l.foldl (fun a t => if d.getD t 0 < d.getD a 0 then t else a) a ∈ sup ∧
      d.getD (l.foldl (fun a t => if d.getD t 0 < d.getD a 0 then t else a) a) 0 ≤ d.getD a 0 ∧
      ∀ t ∈ l, d.getD (l.foldl (fun a t => if d.getD t 0 < d.getD a 0 then t else a) a) 0 ≤ d.getD t 0 := by
    intro l
    induction l with
    | nil => intro a ha _; exact ⟨ha, le_rfl, by simp⟩
    | cons t l ih =>
      intro a ha hl
      rw [List.foldl_cons]
      set a' := if d.getD t 0 < d.getD a 0 then t else a
      have ha' : a' ∈ sup := by simp only [a']; split_ifs; exacts [hl t (by simp), ha]
      obtain ⟨h1, h2, h3⟩ := ih a' ha' fun x hx => hl x (by simp [hx])
      have hat : d.getD a' 0 ≤ d.getD a 0 ∧ d.getD a' 0 ≤ d.getD t 0 := by
        simp only [a']; split_ifs with h <;> constructor <;> omega
      refine ⟨h1, h2.trans hat.1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2.trans hat.2
      · exact h3 x hx
  have hhead : sup.headD 0 ∈ sup := by
    cases hs : sup with
    | nil => exact absurd hs hne
    | cons a l => simp
  obtain ⟨h1, -, h3⟩ := key sup (sup.headD 0) hhead fun t ht => ht
  have hp : pivot n c d = sup.foldl (fun a t => if d.getD t 0 < d.getD a 0 then t else a) (sup.headD 0) := rfl
  rw [hp]
  obtain ⟨h1a, h1b⟩ := (hmem _).1 h1
  exact ⟨h1a, h1b, fun t ht hct => h3 t ((hmem t).2 ⟨ht, hct⟩)⟩

end Ker

/-! ### `readD` -/

/-- The downward search's result: in `[lo, hi]` when `lo ≤ hi`; it passes the test, or it is `lo`; and nothing above it
in `[lo, hi]` passes. -/
lemma range_cast (N : ℕ) : List.flatMap (fun a : ℕ => (pure (a : ℤ) : List ℤ)) (List.range N) = (List.range N).map (fun a : ℕ => (a : ℤ)) := by
  induction (List.range N) with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, ih, List.map_cons]; rfl

/-- `readD` with its search list in the plain form. -/
lemma readD_eq (C : Curve) (W : FibreW) (ms : List ℤ) (N : Mat) (d : List ℤ) (j : ℕ) (lo hi : ℤ) :
    readD C W ms N d j lo hi =
      (((List.range (hi - lo + 1).toNat).map fun k : ℕ => hi - (k : ℤ)).find? (memCol C W ms N d j)).getD lo := by
  unfold readD
  show (List.find? _ (List.map _ (List.flatMap _ _))).getD lo = _
  rw [range_cast, List.map_map]; rfl

lemma readD_spec (P : ℤ → Bool) (lo hi : ℤ) (hlh : lo ≤ hi) :
    let r := (((List.range (hi - lo + 1).toNat).map fun k : ℕ => hi - (k : ℤ)).find? P).getD lo
    lo ≤ r ∧ r ≤ hi ∧ (P r = true ∨ r = lo) ∧ ∀ i, r < i → i ≤ hi → P i = false := by
  intro r
  cases hf : ((List.range (hi - lo + 1).toNat).map fun k : ℕ => hi - (k : ℤ)).find? P with
  | none =>
    have hr : r = lo := by simp only [r, hf, Option.getD_none]
    have hall := List.find?_eq_none.1 hf
    refine ⟨hr.ge, hr ▸ hlh, Or.inr hr, fun i hi1 hi2 => ?_⟩
    have := hall i (List.mem_map.2 ⟨(hi - i).toNat, List.mem_range.2 (by omega), by omega⟩)
    simpa using this
  | some x =>
    have hr : r = x := by simp only [r, hf, Option.getD_some]
    obtain ⟨hPx, ix, hix, hxe, hpre⟩ := List.find?_eq_some_iff_getElem.1 hf
    simp only [List.length_map, List.length_range] at hix
    simp only [List.getElem_map, List.getElem_range] at hxe
    refine ⟨by omega, by omega, Or.inl (hr ▸ hPx), fun i hi1 hi2 => ?_⟩
    have hj : (hi - i).toNat < ix := by omega
    have := hpre (hi - i).toNat hj
    simp only [List.getElem_map, List.getElem_range] at this
    rw [show hi - (((hi - i).toNat : ℕ) : ℤ) = i by omega] at this
    simpa using this

end Risch.AlgC.M3

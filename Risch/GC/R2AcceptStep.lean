import Risch.GC.R2InfRel
import Risch.GC.R2T6
import Risch.GC.R2Complete

/-!
# C1 T9 (part): `acceptStep` emits a certificate that passes `checkAccept` (ADR 0065 §11.4, §11.5)

`acceptStep_spec`: given the `δ = 0` index `i0` found by the producer, the other `δᵢ ≥ 1`, and the two facts the
re-runs need — the normalized finite basis `W1` (with `1` in place of the `δ = 0` element) satisfies `R2Inv` and
contains every integral element, and the basis at infinity `Winf` (`z^{δ}·W1`) satisfies `R2InvLoc` at `t` and
contains every element integral over `K[t]` — `acceptStep` returns `.accept` with a certificate passing
`checkAccept`. The two facts are what T8 (normal at infinity) and the maximality of the finite basis give; they are
hypotheses here.
-/

namespace Risch.GC.R2

open CompPoly Polynomial

variable {K : Type} [Field K] [DecidableEq K]

/-- The order of indices `acceptStep` uses: `i0` first. -/
def orderOf (n i0 : ℕ) : List ℕ := i0 :: (List.range n).filter (· ≠ i0)

/-- `acceptStep`'s normalized finite basis: `1` in place of the element `i0`. -/
def W1Of (n i0 : ℕ) (W : List (Elt K)) : List (Elt K) :=
  (orderOf n i0).map fun i =>
    if i = i0 then ((List.range n).map fun r => if r = 0 then (1 : Poly K) else 0, 1) else W.getD i ([], 1)

def δ1Of (n i0 : ℕ) (δ : List ℤ) : List ℤ := (orderOf n i0).map fun i => δ.getD i 0

/-- `acceptStep`'s basis at infinity. -/
def WinfOf (C : Curve K) (i0 : ℕ) (W : List (Elt K)) (δ : List ℤ) : List (Elt K) :=
  (List.range C.n).map fun j => infElt C.infExp C.n ((W1Of C.n i0 W).getD j ([], 1)) ((δ1Of C.n i0 δ).getD j 0)

lemma orderOf_length {n i0 : ℕ} (h : i0 < n) : (orderOf n i0).length = n := by
  have hc : ((List.range n).filter (· = i0)).length = 1 := by
    rw [List.filter_eq, List.length_replicate, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 h)]
  have := List.length_eq_length_filter_add (l := List.range n) (f := fun x => decide (x = i0))
  simp only [List.length_range, decide_not] at this
  simp only [orderOf, List.length_cons]
  have hc' : ((List.range n).filter fun x => decide (x = i0)).length = 1 := hc
  have : ((List.range n).filter fun x => !decide (x = i0)).length = n - 1 := by omega
  simp only [ne_eq, decide_not]; omega

lemma orderOf_getD {n i0 j : ℕ} (h : i0 < n) (hj : j < n) :
    (orderOf n i0).getD j 0 < n ∧ (j = 0 → (orderOf n i0).getD j 0 = i0) ∧
      (j ≠ 0 → (orderOf n i0).getD j 0 ≠ i0) := by
  have hl := orderOf_length h
  have hmem : (orderOf n i0).getD j 0 ∈ orderOf n i0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  refine ⟨?_, fun h0 => by subst h0; rfl, fun h0 => ?_⟩
  · rcases List.mem_cons.1 hmem with h1 | h1
    · rw [h1]; exact h
    · exact List.mem_range.1 (List.mem_filter.1 h1).1
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [orderOf, List.getD_cons_succ]
    intro he
    have hfl : (List.filter (fun x => decide (x ≠ i0)) (List.range n)).length = n - 1 := by
      have := hl; simp only [orderOf, List.length_cons] at this; omega
    have hm : (List.filter (fun x => decide (x ≠ i0)) (List.range n)).getD j' 0 ∈
        List.filter (fun x => decide (x ≠ i0)) (List.range n) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    rw [he] at hm
    simp at hm

lemma acceptStep_eq (C : Curve K) (p : Poly K) (fuel fueli : ℕ) (W : List (Elt K)) (δ : List ℤ) {i0 : ℕ}
    (hfind : (List.range C.n).find? (fun i => δ.getD i 0 == 0) = some i0) :
    acceptStep C p fuel fueli W δ =
      match round2 C p fuel (obOf (W1Of C.n i0 W)) with
      | none => .stuck
      | some (B1, mc) =>
        match round2 C.atInf pXK fueli (obOf (WinfOf C i0 W δ)) with
        | none => .stuck
        | some (Bi1, mci) => .accept B1 mc Bi1 mci (δ1Of C.n i0 δ) := by
  unfold acceptStep; simp only [hfind]; rfl

lemma obOf_num (es : List (Elt K)) (j : ℕ) (hj : j < es.length) :
    (obOf es).num.getD j [] = (es.getD j ([], 1)).1 := by
  simp [obOf, List.getD_eq_getElem?_getD, hj]

lemma obOf_den (es : List (Elt K)) (j : ℕ) (hj : j < es.length) : lget (obOf es).den j = (es.getD j ([], 1)).2 := by
  simp [obOf, lget, List.getD_eq_getElem?_getD, hj]

lemma round_stop_p {C : Curve K} {B : OrderBasis K} {p : Poly K} {c : MaxCert K} (hr : round C B p = .stop c) :
    c.p = p := by
  obtain ⟨Psi, R, -, rfl⟩ := round_stop C B p hr
  obtain ⟨k, ch, chW, hc⟩ := withChain_fields (preCert C B p Psi R) C.n
  rw [hc]; rfl

/-- **`acceptStep` emits a certificate passing `checkAccept`**, given the re-runs' facts. -/
theorem acceptStep_spec [CharZero K] {C : Curve K} {p : Poly K} {fuel fueli : ℕ} {W : List (Elt K)} {δ : List ℤ}
    {i0 : ℕ} (hfind : (List.range C.n).find? (fun i => δ.getD i 0 == 0) = some i0)
    (hfuel : 1 ≤ fuel) (hfueli : 1 ≤ fueli)
    (hpos : ∀ i < C.n, i ≠ i0 → 1 ≤ δ.getD i 0)
    (h1 : R2Inv C (obOf (W1Of C.n i0 W)) p)
    (hmax1 : ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ (obOf (W1Of C.n i0 W)).spanR C)
    (h2 : R2InvLoc C.atInf (obOf (WinfOf C i0 W δ)) pXK)
    (hmax2 : ∀ x : FF C.atInf, IsIntegral (Polynomial K) x → x ∈ (obOf (WinfOf C i0 W δ)).spanR C.atInf) :
    ∃ B mc Bi mci δ', acceptStep C p fuel fueli W δ = .accept B mc Bi mci δ' ∧
      AC.checkAccept C B mc Bi mci δ' = true := by
  have hi0 : i0 < C.n := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
  have hδ0 : δ.getD i0 0 = 0 := by
    have := List.find?_some hfind; simpa using this
  obtain ⟨mc, hr1, hs1⟩ := round2_of_max h1 hmax1 (fuel - 1)
  obtain ⟨mci, hr2, hs2⟩ := round2_of_max_loc h2 hmax2 (fueli - 1)
  rw [Nat.sub_add_cancel hfuel] at hr1
  rw [Nat.sub_add_cancel hfueli] at hr2
  refine ⟨obOf (W1Of C.n i0 W), mc, obOf (WinfOf C i0 W δ), mci, δ1Of C.n i0 δ,
    by rw [acceptStep_eq C p fuel fueli W δ hfind, hr1]; simp only [hr2], ?_⟩
  have hol := orderOf_length hi0
  have hW1l : (W1Of C.n i0 W).length = C.n := by simp [W1Of, hol]
  have hWil : (WinfOf C i0 W δ).length = C.n := by simp [WinfOf]
  have hδl : (δ1Of C.n i0 δ).length = C.n := by simp [δ1Of, hol]
  have hck := stop_sound' h1.toLoc hs1
  obtain ⟨hw0, hw⟩ := stop_w_const h1 hs1
  have hcki := stop_sound' h2 hs2
  have hp := round_stop_p hs2
  -- the entries of W1 and δ1
  have hW1get : ∀ j < C.n, (W1Of C.n i0 W).getD j ([], 1) =
      if (orderOf C.n i0).getD j 0 = i0 then ((List.range C.n).map fun r => if r = 0 then (1 : Poly K) else 0, 1)
      else W.getD ((orderOf C.n i0).getD j 0) ([], 1) := by
    intro j hj
    simp only [W1Of, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : j < (orderOf C.n i0).length),
      Option.map_some, Option.getD_some]
  have hδget : ∀ j < C.n, (δ1Of C.n i0 δ).getD j 0 = δ.getD ((orderOf C.n i0).getD j 0) 0 := by
    intro j hj
    simp only [δ1Of, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : j < (orderOf C.n i0).length),
      Option.map_some, Option.getD_some]
  have hn1 : 0 < C.n := by omega
  unfold AC.checkAccept
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, hcki⟩, hp⟩, hδl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold checkMax; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]; exact ⟨⟨hck, hw0⟩, hw⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    have := hδget 0 hn1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.getD_some] at this
    rw [this, (orderOf_getD hi0 hn1).2.1 rfl, hδ0]; rfl
  · intro i hi
    by_cases h0 : i = 0
    · left; simp [h0]
    · right
      rw [hδget i hi]
      exact hpos _ (orderOf_getD hi0 hi).1 ((orderOf_getD hi0 hi).2.2 h0)
  · rw [obOf_num _ 0 (by omega), obOf_den _ 0 (by omega), hW1get 0 hn1, if_pos ((orderOf_getD hi0 hn1).2.1 rfl)]
    simp [lget, List.getD_eq_getElem?_getD, hn1]
  · intro r hr
    by_cases h0 : r = 0
    · left; simp [h0]
    · right
      rw [obOf_num _ 0 (by omega), hW1get 0 hn1, if_pos ((orderOf_getD hi0 hn1).2.1 rfl)]
      by_cases hrn : r < C.n
      · simp [lget, List.getD_eq_getElem?_getD, hrn, h0]
      · simp only [lget, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none_iff.2 (by simp; omega)]; rfl
  · intro j hj
    rw [obOf_num _ j (by omega), obOf_den _ j (by omega), obOf_num _ j (by omega), obOf_den _ j (by omega)]
    have hWinf : (WinfOf C i0 W δ).getD j ([], 1) =
        infElt C.infExp C.n ((W1Of C.n i0 W).getD j ([], 1)) ((δ1Of C.n i0 δ).getD j 0) := by
      simp [WinfOf, List.getD_eq_getElem?_getD, hj]
    rw [hWinf]
    apply infElt_rel
    have := (h1.den j hj).1
    rwa [obOf_den _ j (by omega)] at this

/-! ## `h = 1`: exactly one `δᵢ ≤ 0`, and it is `0` -/

/-- The summand of `hOfK`. -/
def hTerm (d : ℤ) : ℕ := if d ≤ 0 then (1 - d).toNat else 0

lemma foldl_add_eq_sum (l : List ℕ) (a : ℕ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.sum_cons]; ring

lemma hOfK_eq (kk : List ℤ) : hOfK kk = ((kk.map fun k => -k).map hTerm).sum := by
  unfold hOfK hTerm; rw [foldl_add_eq_sum, zero_add]

lemma sum_hTerm_one (l : List ℤ) (h : (l.map hTerm).sum = 1) :
    ∃ i0 < l.length, l.getD i0 0 = 0 ∧ ∀ i < l.length, i ≠ i0 → 0 < l.getD i 0 := by
  induction l with
  | nil => simp at h
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hd : d ≤ 0
    · have h1 : hTerm d = (1 - d).toNat := if_pos hd
      have hge : 1 ≤ hTerm d := by rw [h1]; omega
      have hrest : (l.map hTerm).sum = 0 := by omega
      have hd0 : d = 0 := by rw [h1] at h; omega
      refine ⟨0, by simp, by simp [hd0], fun i hi hi0 => ?_⟩
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      simp only [List.getD_cons_succ]
      have hi' : i' < l.length := by simpa using hi
      have hz : hTerm (l.getD i' 0) = 0 := by
        have hle := List.le_sum_of_mem (xs := l.map hTerm) (List.mem_map.2 ⟨l.getD i' 0, by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem _, rfl⟩)
        omega
      unfold hTerm at hz; split_ifs at hz with hle <;> omega
    · have h0 : hTerm d = 0 := if_neg hd
      rw [h0, zero_add] at h
      obtain ⟨i0, hi0, hz, hpos⟩ := ih h
      refine ⟨i0 + 1, by simpa using hi0, by simpa using hz, fun i hi hne => ?_⟩
      rcases i with _ | i
      · simp; omega
      · simp only [List.getD_cons_succ]
        exact hpos i (by simpa using hi) (by omega)

/-- **From `h = 1`:** the producer's `find?` succeeds and every other `δᵢ ≥ 1`. -/
theorem find_of_hOfK {kk : List ℤ} {n : ℕ} (hl : kk.length = n) (h : hOfK kk = 1) :
    ∃ i0, (List.range n).find? (fun i => (kk.map fun k => -k).getD i 0 == 0) = some i0 ∧
      ∀ i < n, i ≠ i0 → 1 ≤ (kk.map fun k => -k).getD i 0 := by
  rw [hOfK_eq] at h
  obtain ⟨i0, hi0, hz, hpos⟩ := sum_hTerm_one _ h
  simp only [List.length_map] at hi0 hpos
  refine ⟨i0, ?_, fun i hi hne => hpos i (by omega) hne⟩
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using hz, i0, by simpa using (by omega : i0 < n), by simp, fun j hj => ?_⟩
  simp only [List.getElem_range]
  have := hpos j (by omega) (by omega)
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; omega

/-! ## Steps 3–4 and the conditional completeness -/

/-- What Trager's normalization (T8) and the maximality of the re-run bases must supply, for the finite basis `B`
and the local basis `Bi` at infinity that the two Round-2 runs return: `trager` returns `(W, kk)` with `h = 1`
(`kk` of length `n`), and for the producer's `δ = 0` index the normalized finite basis and the basis at infinity
satisfy the re-runs' invariants and contain every integral element. -/
def TragerFacts (C : Curve K) (p : Poly K) (tfuel : ℕ) (B Bi : OrderBasis K) : Prop :=
  ∃ W kk, trager (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n
      (max tfuel (tragerFuel (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n (eltsOf B C.n))) (eltsOf B C.n) =
        some (W, kk) ∧ hOfK kk = 1 ∧ kk.length = C.n ∧
    ∀ i0, (List.range C.n).find? (fun i => (kk.map fun k => -k).getD i 0 == 0) = some i0 →
      R2Inv C (obOf (W1Of C.n i0 W)) p ∧
      (∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ (obOf (W1Of C.n i0 W)).spanR C) ∧
      R2InvLoc C.atInf (obOf (WinfOf C i0 W (kk.map fun k => -k))) pXK ∧
      (∀ x : FF C.atInf, IsIntegral (Polynomial K) x →
        x ∈ (obOf (WinfOf C i0 W (kk.map fun k => -k))).spanR C.atInf)

/-- **Steps 3–4 accept**, given `TragerFacts`. -/
theorem decideFrom_spec [CharZero K] {C : Curve K} {p : Poly K} {fuel fueli tfuel : ℕ} {B Bi : OrderBasis K}
    (hfuel : 1 ≤ fuel) (hfueli : 1 ≤ fueli) (hT : TragerFacts C p tfuel B Bi) :
    ∃ B' mc Bi' mci δ', decideFrom C p fuel fueli tfuel B Bi = .accept B' mc Bi' mci δ' ∧
      AC.checkAccept C B' mc Bi' mci δ' = true := by
  obtain ⟨W, kk, htr, hh, hkl, hre⟩ := hT
  obtain ⟨i0, hfind, hpos⟩ := find_of_hOfK hkl hh
  obtain ⟨h1, hm1, h2, hm2⟩ := hre i0 hfind
  obtain ⟨B', mc, Bi', mci, δ', hacc, hck⟩ := acceptStep_spec hfind hfuel hfueli hpos h1 hm1 h2 hm2
  refine ⟨B', mc, Bi', mci, δ', ?_, hck⟩
  unfold decideFrom
  simp only [htr, hh, if_true]
  exact hacc

/-- **T9, conditional on T8:** on an absolutely irreducible input, if Trager's facts hold for the bases the two
Round-2 runs return, `absIrrDecide` accepts with a certificate passing `checkAccept`. -/
theorem absIrrDecide_complete_of [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hA : AbsIrr C)
    (hT : ∀ B mc Bi mci,
      round2 C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2) (powBasis C.n) = some (B, mc) →
      round2 C.atInf pXK ((discPow C.atInf).natDegree / 2 + 2) (powBasis C.n) = some (Bi, mci) →
      TragerFacts C (sqfree (discPow C)) (4 * C.n * ((discPow C).natDegree + (discPow C.atInf).natDegree + 4)) B Bi) :
    ∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by
  have hd := discOf_powBasis_ne_zero hA hn hl
  have hdi := discOf_atInf_powBasis_ne_zero hA hn hl
  obtain ⟨B, mc, Bi, mci, h1, -, h2, -⟩ := absIrrDecide_rounds hn hl hd hdi
  rw [absIrrDecide_eq_decideFrom hd h1 h2]
  exact decideFrom_spec (by omega) (by omega) (hT B mc Bi mci h1 h2)

/-- `trager` keeps the number of basis elements, and its `kk` has one entry per element. -/
theorem trager_length (Si : Solver K) (Bi : OrderBasis K) (E n : ℕ) :
    ∀ (f : ℕ) (W W' : List (Elt K)) (kk : List ℤ), trager Si Bi E n f W = some (W', kk) →
      W'.length = W.length ∧ kk.length = W.length := by
  intro f
  induction f with
  | zero => intro W W' kk h; simp [trager] at h
  | succ f ih =>
    intro W W' kk h
    simp only [trager] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · obtain ⟨h1, h2⟩ := ih _ _ _ h
      simp only [List.length_set] at h1 h2
      exact ⟨h1, h2⟩

lemma eltsOf_length (B : OrderBasis K) (n : ℕ) : (eltsOf B n).length = n := by simp [eltsOf]

end Risch.GC.R2

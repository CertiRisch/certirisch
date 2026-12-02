import Risch.AlgC.M2.RB.RBFactor

/-!
# ADR 0058 part B, B5 (for M2-S1): what `rbFactor`'s answers carry

* `ordRedK_pos`: an order found by `ordRedK` is `≥ 1` (the search starts at `1`);
* `rbFactor_ok`: an `ok m N gs us` answer has `m` from `resDivNFC`, `N ≥ 1`, `gs` the §11i scales,
  and per coordinate `k` a `prinOfK` certificate on the rebuilt support (at a precision `≥ 2`) whose
  log argument is `us[k]`;
* `rbFactor_notPrin`: a `notPrin` answer has the orders and some coordinate with no certificate.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Risch.NumField

set_option linter.unusedSectionVars false

lemma ordRedK_pos {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (fuel N : ℕ) (h : ordRedK R C s m fuel = some N) : 1 ≤ N := by
  unfold ordRedK at h
  split_ifs at h with hp
  haveI : Fact R.p.Prime := ⟨hp⟩
  split at h
  · cases h
  · exact (ordSearch_some R.p _ _ _ _ fuel 1 N h).1

lemma foldl_lcm_pos (l : List ℕ) : ∀ a, 0 < a → (∀ x ∈ l, 0 < x) → 0 < l.foldl Nat.lcm a := by
  induction l with
  | nil => intro a ha _; simpa using ha
  | cons b l ih =>
    intro a ha hl
    exact ih _ (Nat.lcm_pos ha (hl b (List.mem_cons_self))) fun x hx => hl x (List.mem_cons_of_mem _ hx)

lemma two_le_foldl_max (l : List ℕ) (a : ℕ) (hl : ∀ x ∈ l, 2 ≤ x) (hne : l ≠ []) : 2 ≤ l.foldl max a := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
  exact (hl x hx).trans (le_foldl_max_of_mem l a x hx)

/-- **An `ok` answer.** -/
theorem rbFactor_ok (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
    (h : superM1 inp.C = true) (f : PQ) (hf : superF inp.C = some f) {m N : ℕ} {gs : List ℕ}
    {us : List AElt} (hok : rbFactor inp i h f hf = .ok m N gs us) :
    m = (resDivNFC F2 inp i).1 ∧ 1 ≤ N ∧ gs = (resDivNFC F2 inp i).2.2.map scaleOf ∧
    us.length = (resDivNFC F2 inp i).2.2.length ∧
    ∃ prec, ((resDivNFC F2 inp i).2.2 ≠ [] → 2 ≤ prec) ∧
      ∀ k < (resDivNFC F2 inp i).2.2.length, ∃ pc,
        prinOfK (inp.C.baseChange (NF (resField inp i)))
          (supportNK F2 (resField inp i) (inp.C.baseChange (NF (resField inp i)))
            (resDivNFC F2 inp i).2.1 prec)
          (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNFC F2 inp i).2.2.getD k default))
            ((resDivNFC F2 inp i).2.2.getD k default))) = some pc ∧
        us.getD k default = aeltOfK pc.u (piPow ((supportNK F2 (resField inp i)
          (inp.C.baseChange (NF (resField inp i))) (resDivNFC F2 inp i).2.1 prec).fins.map (·.π))
          pc.aexp) := by
  unfold rbFactor at hok
  extract_lets P r fK p Rp CK ds Nks N prec s' us0 at hok
  split_ifs at hok with hall hus
  · simp only [RBOut.ok.injEq] at hok
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
    refine ⟨rfl, ?_, by simp only [ds, List.map_map]; rfl, by simp only [us0, ds, List.length_map]; rfl, prec, ?_,
      fun k hk => ?_⟩
    · refine foldl_lcm_pos _ 1 one_pos fun x hx => ?_
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      rw [List.all_eq_true] at hall
      cases hN : o with
      | none => have := hall _ ho; simp [hN] at this
      | some n =>
        obtain ⟨d, -, hd⟩ := List.mem_map.1 ho
        rw [hN] at hd
        simpa using Nat.succ_le_iff.1 (ordRedK_pos _ _ _ _ _ n hd)
    · intro hne
      refine two_le_foldl_max _ 0 (fun x hx => ?_) (by simpa [ds] using hne)
      obtain ⟨gd, -, rfl⟩ := List.mem_map.1 hx
      show 2 ≤ precN _ _
      unfold precN; nlinarith
    · rw [List.all_eq_true] at hus
      have hkd : k < ds.length := by simpa [ds] using hk
      have hsome := hus _ (List.getElem_mem (l := us0) (by simpa [us0] using hkd))
      simp only [us0, List.getElem_map, ds] at hsome
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨pc, hpc, rfl⟩ := Option.map_eq_some_iff.1 hu
      refine ⟨pc, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ hk]; exact hpc
      · rw [List.getD_eq_getElem _ _ (by simpa [us0, ds] using hk)]
        simp only [us0, ds, List.getElem_map, hu, Option.getD_some]
        rfl

lemma dvd_foldl_lcm (l : List ℕ) : ∀ a, a ∣ l.foldl Nat.lcm a ∧ ∀ x ∈ l, x ∣ l.foldl Nat.lcm a := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (Nat.lcm a b)
    refine ⟨(Nat.dvd_lcm_left a b).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (Nat.dvd_lcm_right a x).trans h1
    · exact h2 x hx

/-- **A `notPrin` answer**: every coordinate has an order `Nₖ ∣ N`, the rebuilt support's precision
covers every coordinate, and some coordinate has no certificate at `N`. -/
theorem rbFactor_notPrin (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
    (h : superM1 inp.C = true) (f : PQ) (hf : superF inp.C = some f)
    (hnp : rbFactor inp i h f hf = .notPrin) :
    ∃ N prec : ℕ, 1 ≤ N ∧
      (∀ k < (resDivNFC F2 inp i).2.2.length, ∃ Nk,
        ordRedK (Risch.GC.K.nfAt (resField inp i) (primeRBS (resField inp i) (resDivNFC F2 inp i).2.1
            (mapP f) inp.C h f hf)) (inp.C.baseChange (NF (resField inp i))) (resDivNFC F2 inp i).2.1
          (divMults (scaleOf ((resDivNFC F2 inp i).2.2.getD k default)) ((resDivNFC F2 inp i).2.2.getD k default))
          (ordFuel (primeRBS (resField inp i) (resDivNFC F2 inp i).2.1 (mapP f) inp.C h f hf)
            (inp.C.baseChange (NF (resField inp i))).n (mapP (K := NF (resField inp i)) f).natDegree) = some Nk ∧ Nk ∣ N ∧
        precNK (inp.C.baseChange (NF (resField inp i))).n
          (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNFC F2 inp i).2.2.getD k default))
            ((resDivNFC F2 inp i).2.2.getD k default))) ≤ prec) ∧
      ∃ k < (resDivNFC F2 inp i).2.2.length,
        prinOfK (inp.C.baseChange (NF (resField inp i)))
          (supportNK F2 (resField inp i) (inp.C.baseChange (NF (resField inp i)))
            (resDivNFC F2 inp i).2.1 prec)
          (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNFC F2 inp i).2.2.getD k default))
            ((resDivNFC F2 inp i).2.2.getD k default))) = none := by
  unfold rbFactor at hnp
  extract_lets P r fK p Rp CK ds Nks N prec s' us0 at hnp
  split_ifs at hnp with hall hus
  refine ⟨N, prec, ?_, fun k hk => ?_, ?_⟩
  · refine foldl_lcm_pos _ 1 one_pos fun x hx => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    rw [List.all_eq_true] at hall
    cases hN : o with
    | none => have := hall _ ho; simp [hN] at this
    | some n =>
      obtain ⟨d, -, hd⟩ := List.mem_map.1 ho
      rw [hN] at hd
      simpa using Nat.succ_le_iff.1 (ordRedK_pos _ _ _ _ _ n hd)
  · rw [List.all_eq_true] at hall
    have hkd : k < Nks.length := by simpa [Nks, ds] using hk
    have hsome := hall _ (List.getElem_mem hkd)
    obtain ⟨Nk, hNk⟩ := Option.isSome_iff_exists.1 hsome
    refine ⟨Nk, ?_, ?_, ?_⟩
    · simp only [Nks, ds, List.getElem_map] at hNk
      rw [List.getD_eq_getElem _ _ hk]; exact hNk
    · refine (dvd_foldl_lcm _ 1).2 _ (List.mem_map.2 ⟨_, List.getElem_mem hkd, ?_⟩)
      rw [hNk]; rfl
    · have hmem : precNK CK.n (Mults.smul (N : ℤ) (ds[k]'(by simpa [ds] using hk)).2) ∈
          ds.map fun gd => precNK CK.n (Mults.smul (N : ℤ) gd.2) := List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩
      have := le_foldl_max_of_mem _ 0 _ hmem
      have e : (ds[k]'(by simpa [ds] using hk)).2 =
          divMults (scaleOf ((resDivNFC F2 inp i).2.2[k])) ((resDivNFC F2 inp i).2.2[k]) := by
        simp only [ds, List.getElem_map]; rfl
      rw [e] at this
      rw [List.getD_eq_getElem _ _ hk]
      exact this
  · rw [List.all_eq_true] at hus
    push Not at hus
    obtain ⟨o, ho, hno⟩ := hus
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
    have hk' : k < (resDivNFC F2 inp i).2.2.length := by simpa [us0, ds] using hk
    refine ⟨k, hk', ?_⟩
    simp only [us0, ds, List.getElem_map, Option.isSome_map, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hno
    rw [List.getD_eq_getElem _ _ hk']
    exact hno

end Risch.AlgC.M2

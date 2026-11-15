import Risch.NonVac.CanonWalk

/-!
# ADR 0030 F7, R2: the checker's steps on explicit states

`stv T m rels roots f q`: the state after visiting positions `0, …, q−1` with values `f i`. The
lemmas below compute one `mvisit` on such a state, for each kind of node, in the two phases the
routes' class needs: no root (`cv`) and one square root (`pv`). This is the simulation lemma's
`Val` half (ADR 0030 F7.6, plan step 3).
-/

namespace Risch.NonVac

open Risch Risch.Build

/-- The state after positions `0, …, q−1`, with values `f i`. -/
abbrev stv {n : ℕ} (T : Tower n) (m : ℕ) (rels : List (RootRel n)) (roots : List (ℕ × List ℤ))
    (f : ℕ → Val n) (q : ℕ) : MSt :=
  ⟨n, T, m, rels, roots, (List.range q).map fun i => (i, f i)⟩

section Stv

variable {n : ℕ} (T : Tower n) (m : ℕ) (rels : List (RootRel n)) (roots : List (ℕ × List ℤ))
  (f : ℕ → Val n)

theorem find_range_map {α : Type} (g : ℕ → α) :
    ∀ (q j : ℕ), ((List.range q).map fun i => (i, g i)).find? (·.1 = j) =
      if j < q then some (j, g j) else none
  | 0, j => by simp
  | q + 1, j => by
    rw [List.range_succ, List.map_append, List.find?_append, find_range_map g q j]
    by_cases h : j < q
    · simp [h, Nat.lt_succ_of_lt h]
    · by_cases h' : j = q
      · subst h'; simp
      · have : ¬ j < q + 1 := by omega
        simp [h, this, Ne.symm h']

theorem stv_get {q j : ℕ} (hj : j < q) : (stv T m rels roots f q).get j = some (f j) := by
  simp only [stv, MSt.get]; rw [find_range_map]; simp [hj]

theorem stv_get_self (q : ℕ) : (stv T m rels roots f q).get q = none := by
  simp only [stv, MSt.get]; rw [find_range_map]; simp

theorem stv_set (q : ℕ) (v : Val n) (hv : v = f q) :
    (stv T m rels roots f q).set q v = stv T m rels roots f (q + 1) := by
  subst hv
  simp only [stv, MSt.set, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem stv_len (q : ℕ) : (stv T m rels roots f q).val.length = q := by simp [stv]

end Stv

/-! ## One step, no root -/

section Phase0

variable {n : ℕ} (T : Tower n) (ν : ℕ → Lvl n) {sub : List Expr} {q : ℕ}

/-- The no-root state. -/
abbrev st0 (q : ℕ) : MSt := stv T 0 [] [] (fun i => cv (ν i)) q

theorem p0_x (hq : sub[q]? = some .x) (hν : ν q = Lvl.x n) :
    mvisit sub (st0 T ν q) q .plain = .ok (st0 T ν (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q (Val.const 0 (Lvl.x n))
    (by rw [const_zero_cv, hν]))

theorem p0_rat {r : ℚ} (hq : sub[q]? = some (.rat r)) (hν : ν q = (r : Lvl n)) :
    mvisit sub (st0 T ν q) q .plain = .ok (st0 T ν (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q _ ((const_zero_cv _).trans (congrArg cv hν.symm)))

theorem p0_add {b c : Expr} (hq : sub[q]? = some (.add b c)) (hb : posOf sub b < q)
    (hc : posOf sub c < q) (hν : ν q = ν (posOf sub b) + ν (posOf sub c)) :
    mvisit sub (st0 T ν q) q .plain = .ok (st0 T ν (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, stv_get T 0 [] [] _ hc, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q _ ((add_cv _ _).trans (congrArg cv hν.symm)))

theorem p0_mul {b c : Expr} (hq : sub[q]? = some (.mul b c)) (hb : posOf sub b < q)
    (hc : posOf sub c < q) (hν : ν q = ν (posOf sub b) * ν (posOf sub c)) :
    mvisit sub (st0 T ν q) q .plain = .ok (st0 T ν (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, stv_get T 0 [] [] _ hc, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q _ ((mul_cv _ _).trans (congrArg cv hν.symm)))

theorem p0_neg {b : Expr} (hq : sub[q]? = some (.neg b)) (hb : posOf sub b < q)
    (hν : ν q = -ν (posOf sub b)) :
    mvisit sub (st0 T ν q) q .plain = .ok (st0 T ν (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q _ ((neg_cv _).trans (congrArg cv hν.symm)))

theorem p0_inv {b : Expr} (hq : sub[q]? = some (.inv b)) (hb : posOf sub b < q)
    (h0 : ν (posOf sub b) ≠ 0) (hν : ν q = (ν (posOf sub b))⁻¹) :
    mvisit sub (st0 T ν q) q .plain = .ok (st0 T ν (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, bind, Except.bind, pure, Except.pure, invCand_cv _ h0, len_cv,
    Bool.not_true, mul_inv_cv _ h0, if_true]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q _ (congrArg cv hν.symm))

theorem p0_zpowNN {b : Expr} {k : ℤ} (hq : sub[q]? = some (.zpow b k)) (hb : posOf sub b < q)
    (hk : 0 ≤ k) (hν : ν q = ν (posOf sub b) ^ k.toNat) :
    mvisit sub (st0 T ν q) q .plain = .ok (st0 T ν (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, bind, Except.bind, pure, Except.pure, if_pos hk]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q _ ((pow_cv _ _).trans (congrArg cv hν.symm)))

theorem p0_zpowNeg {b : Expr} {k : ℤ} (hq : sub[q]? = some (.zpow b k)) (hb : posOf sub b < q)
    (hk : ¬ 0 ≤ k) (h0 : ν (posOf sub b) ≠ 0) (hν : ν q = (ν (posOf sub b))⁻¹ ^ k.natAbs) :
    mvisit sub (st0 T ν q) q .plain = .ok (st0 T ν (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, bind, Except.bind, pure, Except.pure, if_neg hk, invCand_cv _ h0,
    len_cv, Bool.not_true, mul_inv_cv _ h0, if_true]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q _ ((pow_cv _ _).trans (congrArg cv hν.symm)))

end Phase0


/-! ## One step, one square root -/

section Phase1

variable {n : ℕ} (T : Tower n) (g : Lvl n) (roots : List (ℕ × List ℤ)) (μ : ℕ → Lvl n × Lvl n)
  {sub : List Expr} {q : ℕ}

/-- The one-root state (`r² = g`). -/
abbrev st1 (q : ℕ) : MSt := stv T 1 [⟨2, g⟩] roots (fun i => pv (μ i).1 (μ i).2) q

theorem pv_eq {u v : Lvl n × Lvl n} (h : u = v) : pv u.1 u.2 = pv v.1 v.2 := by rw [h]

theorem p1_x (hq : sub[q]? = some .x) (hμ : μ q = (Lvl.x n, 0)) :
    mvisit sub (st1 T g roots μ q) q .plain = .ok (st1 T g roots μ (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ ((const_one_pv _).trans (pv_eq hμ.symm)))

theorem p1_rat {r : ℚ} (hq : sub[q]? = some (.rat r)) (hμ : μ q = ((r : Lvl n), 0)) :
    mvisit sub (st1 T g roots μ q) q .plain = .ok (st1 T g roots μ (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ ((const_one_pv _).trans (pv_eq hμ.symm)))

theorem p1_add {b c : Expr} (hq : sub[q]? = some (.add b c)) (hb : posOf sub b < q)
    (hc : posOf sub c < q)
    (hμ : μ q = ((μ (posOf sub b)).1 + (μ (posOf sub c)).1, (μ (posOf sub b)).2 + (μ (posOf sub c)).2)) :
    mvisit sub (st1 T g roots μ q) q .plain = .ok (st1 T g roots μ (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 1 _ _ _ hb, stv_get T 1 _ _ _ hc, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ ((add_pv _ _ _ _).trans (pv_eq hμ.symm)))

theorem p1_mul {b c : Expr} (hq : sub[q]? = some (.mul b c)) (hb : posOf sub b < q)
    (hc : posOf sub c < q) (hμ : μ q = pmul g (μ (posOf sub b)) (μ (posOf sub c))) :
    mvisit sub (st1 T g roots μ q) q .plain = .ok (st1 T g roots μ (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 1 _ _ _ hb, stv_get T 1 _ _ _ hc, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ ((mul_pv _ _ _ _ _).trans (pv_eq hμ.symm)))

theorem p1_neg {b : Expr} (hq : sub[q]? = some (.neg b)) (hb : posOf sub b < q)
    (hμ : μ q = (-(μ (posOf sub b)).1, -(μ (posOf sub b)).2)) :
    mvisit sub (st1 T g roots μ q) q .plain = .ok (st1 T g roots μ (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 1 _ _ _ hb, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ ((neg_pv _ _).trans (pv_eq hμ.symm)))

theorem invCand_pnrm (u : Lvl n × Lvl n) (h : pnrm g u ≠ 0) :
    Val.invCand [⟨2, g⟩] 1 (pv u.1 u.2) = some (pv (pinv g u).1 (pinv g u).2) :=
  invCand_conj g u.1 u.2 h

theorem mul_inv_pnrm (u : Lvl n × Lvl n) (h : pnrm g u ≠ 0) :
    Val.mul [⟨2, g⟩] (pv u.1 u.2) (pv (pinv g u).1 (pinv g u).2) = Val.one 1 :=
  mul_inv_pv g u.1 u.2 h

theorem p1_inv {b : Expr} (hq : sub[q]? = some (.inv b)) (hb : posOf sub b < q)
    (h0 : pnrm g (μ (posOf sub b)) ≠ 0) (hμ : μ q = pinv g (μ (posOf sub b))) :
    mvisit sub (st1 T g roots μ q) q .plain = .ok (st1 T g roots μ (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 1 _ _ _ hb, bind, Except.bind, pure, Except.pure, invCand_pnrm g _ h0, len_pv,
    Bool.not_true, mul_inv_pnrm g _ h0, if_true]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ (pv_eq hμ.symm))

theorem p1_zpowNN {b : Expr} {k : ℤ} (hq : sub[q]? = some (.zpow b k)) (hb : posOf sub b < q)
    (hk : 0 ≤ k) (hμ : μ q = ppow g (μ (posOf sub b)) k.toNat) :
    mvisit sub (st1 T g roots μ q) q .plain = .ok (st1 T g roots μ (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 1 _ _ _ hb, bind, Except.bind, pure, Except.pure, if_pos hk]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ ((pow_pv _ _ _ _).trans (pv_eq hμ.symm)))

theorem p1_zpowNeg {b : Expr} {k : ℤ} (hq : sub[q]? = some (.zpow b k)) (hb : posOf sub b < q)
    (hk : ¬ 0 ≤ k) (h0 : pnrm g (μ (posOf sub b)) ≠ 0)
    (hμ : μ q = ppow g (pinv g (μ (posOf sub b))) k.natAbs) :
    mvisit sub (st1 T g roots μ q) q .plain = .ok (st1 T g roots μ (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 1 _ _ _ hb, bind, Except.bind, pure, Except.pure, if_neg hk, invCand_pnrm g _ h0,
    len_pv, Bool.not_true, mul_inv_pnrm g _ h0, if_true]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ ((pow_pv _ _ _ _).trans (pv_eq hμ.symm)))

end Phase1


/-! ## The special steps: a generator, a rewrite, a root, a reused root -/

section Special

variable {n : ℕ} (T : Tower n) {sub : List Expr} {q : ℕ}

/-- **`log a` as a generator** (no root yet): the tower grows by `log u`, every value lifts. -/
theorem p0_gen (ν : ℕ → Lvl n) (ν' : ℕ → Lvl (n + 1)) {b : Expr} {u : Lvl n} (hu : u ≠ 0)
    (hq : sub[q]? = some (.log b)) (hb : posOf sub b < q) (hbu : ν (posOf sub b) = u)
    (hlift : ∀ i < q, ν' i = Lvl.up (ν i)) (hlast : ν' q = Lvl.t n) :
    mvisit sub (stv T 0 [] [] (fun i => cv (ν i)) q) q .gen =
      .ok (stv (T.snoc (.log u hu)) 0 [] [] (fun i => cv (ν' i)) (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, bind, Except.bind, pure, Except.pure, pure_cv, hbu, dif_neg hu]
  congr 1
  simp only [MSt.push, stv, List.map_nil, List.range_succ, List.map_append, List.map_map,
    List.map_cons]
  congr 2
  · apply List.map_congr_left
    intro i hi
    simp only [Function.comp, liftVal_cv, hlift i (List.mem_range.mp hi)]
  · rw [hlast, const_zero_cv]

/-- **An `exp` rewrite, no root:** `exp(Σkθ) = ∏ρᵏ`. -/
theorem p0_rw (ν : ℕ → Lvl n) {b : Expr} {k : List ℤ} (hq : sub[q]? = some (.exp b))
    (hb : posOf sub b < q) (hk : k.length = n)
    (hc : ν (posOf sub b) = combZ (vecOf k n) T.theta) (hν : ν q = radProd (vecOf k n) T.rad) :
    mvisit sub (stv T 0 [] [] (fun i => cv (ν i)) q) q (.rw k) =
      .ok (stv T 0 [] [] (fun i => cv (ν i)) (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, bind, Except.bind, pure, Except.pure, pure_cv, hk, ne_eq,
    not_true_eq_false, hc]
  exact congrArg Except.ok (stv_set T 0 [] [] _ q _ ((const_zero_cv _).trans (congrArg cv hν.symm)))

/-- **An `exp` rewrite, one root.** -/
theorem p1_rw (g : Lvl n) (roots : List (ℕ × List ℤ)) (μ : ℕ → Lvl n × Lvl n) {b : Expr}
    {k : List ℤ} {c : Lvl n} (hq : sub[q]? = some (.exp b)) (hb : posOf sub b < q)
    (hk : k.length = n) (hbc : μ (posOf sub b) = (c, 0))
    (hc : c = combZ (vecOf k n) T.theta) (hμ : μ q = (radProd (vecOf k n) T.rad, 0)) :
    mvisit sub (stv T 1 [⟨2, g⟩] roots (fun i => pv (μ i).1 (μ i).2) q) q (.rw k) =
      .ok (stv T 1 [⟨2, g⟩] roots (fun i => pv (μ i).1 (μ i).2) (q + 1)) := by
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 1 _ _ _ hb, hbc, bind, Except.bind, pure, Except.pure, pure_pv, hk, ne_eq,
    not_true_eq_false, hc]
  exact congrArg Except.ok (stv_set T 1 _ _ _ q _ ((const_one_pv _).trans (pv_eq hμ.symm)))

/-- **A new square root** (no root yet): `root 2 k` with `2c = Σkθ`; every value gets exponent
`0`, the position's value is `r`. -/
theorem p0_root (ν : ℕ → Lvl n) (μ : ℕ → Lvl n × Lvl n) {b : Expr} {k : List ℤ}
    (hq : sub[q]? = some (.exp b)) (hb : posOf sub b < q) (hk : k.length = n)
    (hc : (2 : Lvl n) * ν (posOf sub b) = combZ (vecOf k n) T.theta)
    (hlift : ∀ i < q, μ i = (ν i, 0)) (hlast : μ q = (0, 1)) :
    mvisit sub (stv T 0 [] [] (fun i => cv (ν i)) q) q (.root 2 k) =
      .ok (stv T 1 [⟨2, radProd (vecOf k n) T.rad⟩] [(2, k)]
        (fun i => pv (μ i).1 (μ i).2) (q + 1)) := by
  have hc' : ((2 : ℕ) : Lvl n) * ν (posOf sub b) = combZ (vecOf k n) T.theta := by
    rw [← hc]; norm_num
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 0 [] [] _ hb, bind, Except.bind, pure, Except.pure, pure_cv, hk, ne_eq,
    not_true_eq_false, hc', Nat.lt_irrefl, show ¬ (2 < 2) from by omega, Nat.not_lt.mpr le_rfl]
  congr 1
  simp only [MSt.addRoot, stv, List.nil_append, List.range_succ, List.map_append, List.map_map,
    List.map_cons, List.map_nil]
  congr 2
  · apply List.map_congr_left
    intro i hi
    simp only [Function.comp, pad_cv, hlift i (List.mem_range.mp hi)]
  · rw [hlast]; simp [pv]

/-- **A reused root** `rootOf 0 1 k` (one root `r² = g`, `2·(c − Σkθ) = Σk₀θ`): the value is
`∏ρᵏ·r`. -/
theorem p1_rootOf (g : Lvl n) (k₀ : List ℤ) (μ : ℕ → Lvl n × Lvl n) {b : Expr} {k : List ℤ}
    {c : Lvl n} (hq : sub[q]? = some (.exp b)) (hb : posOf sub b < q) (hk : k.length = n)
    (hbc : μ (posOf sub b) = (c, 0))
    (hc : (2 : Lvl n) * (c - combZ (vecOf k n) T.theta) = combZ (vecOf k₀ n) T.theta)
    (hμ : μ q = (0, radProd (vecOf k n) T.rad)) :
    mvisit sub (stv T 1 [⟨2, g⟩] [(2, k₀)] (fun i => pv (μ i).1 (μ i).2) q) q (.rootOf 0 1 k) =
      .ok (stv T 1 [⟨2, g⟩] [(2, k₀)] (fun i => pv (μ i).1 (μ i).2) (q + 1)) := by
  have hc' : ((2 : ℕ) : Lvl n) * (c - combZ (vecOf k n) T.theta) =
      ((1 : ℤ) : Lvl n) * combZ (vecOf k₀ n) T.theta := by
    rw [← hc]; norm_num
  simp only [mvisit, stv_get_self, hq, Option.isSome_none, Bool.false_eq_true, if_false,
    stv_get T 1 _ _ _ hb, hbc, bind, Except.bind, pure, Except.pure, pure_pv, hk, ne_eq,
    not_true_eq_false, List.getElem?_cons_zero, hc']
  refine congrArg Except.ok (stv_set T 1 _ _ _ q _ ?_)
  rw [pv_eq hμ]
  have h1 : ((List.replicate 1 0).set 0 ((1 : ℤ) % ((2 : ℕ) : ℤ)).toNat) = [1] := by decide
  have h2 : (1 : ℤ) / ((2 : ℕ) : ℤ) = 0 := by decide
  rw [h1, h2, zpow_zero, mul_one]
  rw [norm_pairs _ (by intro t ht; simp at ht; simp [ht])]
  simp [c0, c1, ne10, ne10.symm]

end Special

end Risch.NonVac

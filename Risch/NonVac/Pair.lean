import Risch.NonVac.Defs

/-!
# ADR 0030 F7, R2: the checker's values with at most one square root, as pairs

S7's proof (`canon_accepts`) follows the checker on the routes' class, where the value ring is
`Lvl n` (no root yet) or `Lvl n[r]/(r² − g)` (one square root). Its canonical values are then
explicit:
* `cv c` (no root): `[]` or `[([], c)]`, which is `Val.const 0 c`;
* `pv A B` (one root): `A·1 + B·r`, the monomials `([0], A)` and `([1], B)` without the zero ones.

This file computes the checker's operations on them exactly (as lists, since the checker compares
values with `=`): `Val.add`, `Val.neg`, `Val.mul`, `Val.pow`, `Val.invCand` (the conjugate path:
`invCand_conj`), `pure?`, and the moves `liftVal` (a tower step) and `addRoot`'s padding.
-/

namespace Risch.NonVac

open Risch

variable {n : ℕ}

/-! ## One root: `pv A B = A + B·r` -/

/-- `A + B·r` in canonical form (one root symbol). -/
def pv (A B : Lvl n) : Val n :=
  (if A = 0 then [] else [([0], A)]) ++ (if B = 0 then [] else [([1], B)])

/-- The coefficients at `[0]` and at `[1]`. -/
def c0 (l : Val n) : Lvl n := (l.map fun t => if t.1 = [0] then t.2 else 0).sum
def c1 (l : Val n) : Lvl n := (l.map fun t => if t.1 = [1] then t.2 else 0).sum

/-- Every exponent list is `[0]` or `[1]`. -/
def Pairs (l : Val n) : Prop := ∀ t ∈ l, t.1 = [0] ∨ t.1 = [1]

theorem lt01 : ([0] : List ℕ) < [1] := by decide
theorem nlt10 : ¬ ([1] : List ℕ) < [0] := by decide
theorem ne10 : ([1] : List ℕ) ≠ [0] := by decide

theorem ins_pv0 (A B c : Lvl n) : Val.ins (pv A B) ([0], c) = pv (A + c) B := by
  by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> by_cases hc : A + c = 0 <;>
    simp_all [pv, Val.ins, lt01, ne10.symm]

theorem ins_pv1 (A B c : Lvl n) : Val.ins (pv A B) ([1], c) = pv A (B + c) := by
  by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> by_cases hc : B + c = 0 <;>
    simp_all [pv, Val.ins, nlt10, ne10, add_comm]

theorem foldl_ins_pv (l : Val n) (hl : Pairs l) (A B : Lvl n) :
    l.foldl Val.ins (pv A B) = pv (A + c0 l) (B + c1 l) := by
  induction l generalizing A B with
  | nil => simp [c0, c1]
  | cons t l ih =>
    have hl' : Pairs l := fun u hu => hl u (by simp [hu])
    rcases hl t (by simp) with h | h <;> obtain ⟨e, c⟩ := t <;> simp only at h <;> subst h
    · rw [List.foldl_cons, ins_pv0, ih hl']
      simp only [c0, c1, List.map_cons, List.sum_cons, if_neg ne10.symm, if_true]
      congr 1 <;> ring
    · rw [List.foldl_cons, ins_pv1, ih hl']
      simp only [c0, c1, List.map_cons, List.sum_cons, if_neg ne10, if_true]
      congr 1 <;> ring

theorem pv_zero : pv (0 : Lvl n) 0 = [] := by simp [pv]

/-- **The canonical form of a list of pairs.** -/
theorem norm_pairs (l : Val n) (hl : Pairs l) : Val.norm l = pv (c0 l) (c1 l) := by
  rw [Val.norm, ← pv_zero, foldl_ins_pv l hl, zero_add, zero_add]

theorem pairs_pv (A B : Lvl n) : Pairs (pv A B) := by
  intro t ht; simp only [pv, List.mem_append] at ht
  split_ifs at ht <;> simp at ht <;> rcases ht with rfl | rfl <;> simp

theorem c0_pv (A B : Lvl n) : c0 (pv A B) = A := by
  by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp [pv, c0, hA, hB, ne10]

theorem c1_pv (A B : Lvl n) : c1 (pv A B) = B := by
  by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp [pv, c1, hA, hB, ne10.symm]

theorem c0_append (a b : Val n) : c0 (a ++ b) = c0 a + c0 b := by simp [c0]
theorem c1_append (a b : Val n) : c1 (a ++ b) = c1 a + c1 b := by simp [c1]

theorem pv_two (A B : Lvl n) : Val.norm [([0], A), ([1], B)] = pv A B := by
  rw [norm_pairs _ (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp)]
  simp [c0, c1, ne10, ne10.symm]

theorem add_pv (A B A' B' : Lvl n) : Val.add (pv A B) (pv A' B') = pv (A + A') (B + B') := by
  rw [Val.add, norm_pairs _ (fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact pairs_pv A B t h
    · exact pairs_pv A' B' t h), c0_append, c1_append, c0_pv, c0_pv, c1_pv, c1_pv]

theorem neg_pv (A B : Lvl n) : Val.neg (pv A B) = pv (-A) (-B) := by
  by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp [pv, Val.neg, hA, hB]

theorem const_one_pv (c : Lvl n) : Val.const 1 c = pv c 0 := by
  rw [Val.const, show List.replicate 1 0 = [0] from rfl,
    norm_pairs _ (by intro t ht; simp at ht; simp [ht])]
  simp [c0, c1, ne10.symm]

theorem one_pv : (Val.one 1 : Val n) = pv 1 0 := by simp [Val.one, pv]

theorem pure_pv (c : Lvl n) : (pv c 0).pure? = some c := by
  by_cases hc : c = 0 <;> simp [pv, Val.pure?, hc]


/-! ## The product with `r² = g` -/

theorem reduceMono_two (g : Lvl n) (e : ℕ) (c : Lvl n) :
    Val.reduceMono [⟨2, g⟩] [e] c = ([e % 2], if e / 2 = 0 then c else c * g ^ (e / 2)) := by
  simp [Val.reduceMono]

/-- The product of two pairs, as a pair: `(A + Br)(A' + B'r) = (AA' + BB'g) + (AB' + BA')r`. -/
def pmul {F : Type*} [Field F] (g : F) (u v : F × F) : F × F :=
  (u.1 * v.1 + u.2 * v.2 * g, u.1 * v.2 + u.2 * v.1)

/-- The terms of `Val.mul` for one left monomial. -/
theorem mul_terms_pairs (g : Lvl n) (l b : Val n) (hl : Pairs l) (hb : Pairs b) :
    Pairs (l.flatMap fun s => b.map fun t =>
      Val.reduceMono [⟨2, g⟩] (List.zipWith (· + ·) s.1 t.1) (s.2 * t.2)) := by
  intro u hu
  simp only [List.mem_flatMap, List.mem_map] at hu
  obtain ⟨s, hs, t, ht, rfl⟩ := hu
  rcases hl s hs with h1 | h1 <;> rcases hb t ht with h2 | h2 <;>
    simp [h1, h2, reduceMono_two]

theorem c01_flatMap (f : List ℕ × Lvl n → Val n) (l : Val n) :
    c0 (l.flatMap f) = (l.map fun s => c0 (f s)).sum ∧
      c1 (l.flatMap f) = (l.map fun s => c1 (f s)).sum := by
  induction l with
  | nil => simp [c0, c1]
  | cons s l ih => simp [List.flatMap_cons, c0_append, c1_append, ih.1, ih.2]

theorem mul_pv (g A B A' B' : Lvl n) :
    Val.mul [⟨2, g⟩] (pv A B) (pv A' B') =
      pv (pmul g (A, B) (A', B')).1 (pmul g (A, B) (A', B')).2 := by
  rw [Val.mul, norm_pairs _ (mul_terms_pairs g _ _ (pairs_pv A B) (pairs_pv A' B'))]
  obtain ⟨h0, h1⟩ := c01_flatMap (fun s => (pv A' B').map fun t =>
    Val.reduceMono [⟨2, g⟩] (List.zipWith (· + ·) s.1 t.1) (s.2 * t.2)) (pv A B)
  rw [h0, h1]
  simp only [pmul]
  by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> by_cases hA' : A' = 0 <;>
    by_cases hB' : B' = 0 <;>
    simp [pv, hA, hB, hA', hB', c0, c1, reduceMono_two, ne10, ne10.symm]

/-- The power of a pair, as `Val.pow` folds it. -/
def ppow {F : Type*} [Field F] (g : F) (u : F × F) : ℕ → F × F
  | 0 => (1, 0)
  | k + 1 => pmul g (ppow g u k) u

/-! ## The pair algebra `F[r]/(r² − g)` -/

section PairAlg

variable {F : Type*} [Field F] (g : F)

/-- The norm `A² − B²g`. -/
def pnrm (u : F × F) : F := u.1 ^ 2 - u.2 ^ 2 * g

/-- The conjugate inverse. -/
def pinv (u : F × F) : F × F := (u.1 / pnrm g u, -u.2 / pnrm g u)

theorem pmul_comm (u v : F × F) : pmul g u v = pmul g v u := by
  simp only [pmul]; ext <;> simp <;> ring

theorem pmul_assoc (u v w : F × F) : pmul g (pmul g u v) w = pmul g u (pmul g v w) := by
  simp only [pmul]; ext <;> simp <;> ring

theorem pmul_one (u : F × F) : pmul g u (1, 0) = u := by
  simp only [pmul]; ext <;> simp

theorem pnrm_mul (u v : F × F) : pnrm g (pmul g u v) = pnrm g u * pnrm g v := by
  simp only [pnrm, pmul]; ring

theorem pnrm_pow (u : F × F) (k : ℕ) : pnrm g (ppow g u k) = pnrm g u ^ k := by
  induction k with
  | zero => simp [ppow, pnrm]
  | succ k ih => rw [ppow, pnrm_mul, ih, pow_succ]

theorem pmul_pinv (u : F × F) (h : pnrm g u ≠ 0) : pmul g u (pinv g u) = (1, 0) := by
  simp only [pmul, pinv]; unfold pnrm at h ⊢
  ext <;> simp <;> field_simp <;> ring

theorem ppow_mul (u v : F × F) (k : ℕ) :
    ppow g (pmul g u v) k = pmul g (ppow g u k) (ppow g v k) := by
  induction k with
  | zero => simp [ppow, pmul]
  | succ k ih =>
    simp only [ppow, ih]
    simp only [pmul]; ext <;> simp <;> ring

theorem ppow_one (k : ℕ) : ppow g ((1, 0) : F × F) k = (1, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ppow, ih, pmul_one]

/-- `(u⁻¹)ᵏ = (uᵏ)⁻¹`. -/
theorem ppow_pinv (u : F × F) (h : pnrm g u ≠ 0) (k : ℕ) :
    ppow g (pinv g u) k = pinv g (ppow g u k) := by
  have hk : pnrm g (ppow g u k) ≠ 0 := by rw [pnrm_pow]; exact pow_ne_zero _ h
  -- both are inverses of `uᵏ`
  have h1 : pmul g (ppow g u k) (ppow g (pinv g u) k) = (1, 0) := by
    rw [← ppow_mul, pmul_pinv g u h, ppow_one]
  have h2 := pmul_pinv g _ hk
  calc ppow g (pinv g u) k
      = pmul g (pmul g (ppow g u k) (pinv g (ppow g u k))) (ppow g (pinv g u) k) := by
        rw [h2, pmul_comm, pmul_one]
    _ = pmul g (pinv g (ppow g u k)) (pmul g (ppow g u k) (ppow g (pinv g u) k)) := by
        simp only [pmul]; ext <;> simp <;> ring
    _ = pinv g (ppow g u k) := by rw [h1, pmul_one]

/-- A ring hom carries the pair algebra over `g` to the one over `φ g`, scaling `r` by `σ`
(`σ² · φ g' = φ g`, here written `σ ^ 2 * g' = φ g`). -/
theorem pmul_map {F' : Type*} [Field F'] (φ : F →+* F') (σ g' : F') (hσ : σ ^ 2 * g' = φ g)
    (u v : F × F) :
    (φ (pmul g u v).1, φ (pmul g u v).2 * σ) =
      pmul g' (φ u.1, φ u.2 * σ) (φ v.1, φ v.2 * σ) := by
  simp only [pmul, map_add, map_mul]
  ext
  · simp only; rw [← hσ]; ring
  · simp only; ring

theorem pnrm_map {F' : Type*} [Field F'] (φ : F →+* F') (σ g' : F') (hσ : σ ^ 2 * g' = φ g)
    (u : F × F) : pnrm g' (φ u.1, φ u.2 * σ) = φ (pnrm g u) := by
  simp only [pnrm, map_sub, map_mul, map_pow, ← hσ]; ring

theorem pinv_map {F' : Type*} [Field F'] (φ : F →+* F') (σ g' : F') (hσ : σ ^ 2 * g' = φ g)
    (u : F × F) :
    (φ (pinv g u).1, φ (pinv g u).2 * σ) = pinv g' (φ u.1, φ u.2 * σ) := by
  have hn := pnrm_map g φ σ g' hσ u
  simp only [pinv] at *
  rw [hn]
  ext
  · simp [map_div₀]
  · simp only [map_div₀, map_neg]; ring

theorem ppow_map {F' : Type*} [Field F'] (φ : F →+* F') (σ g' : F') (hσ : σ ^ 2 * g' = φ g)
    (u : F × F) (k : ℕ) :
    (φ (ppow g u k).1, φ (ppow g u k).2 * σ) = ppow g' (φ u.1, φ u.2 * σ) k := by
  induction k with
  | zero => simp [ppow]
  | succ k ih => rw [ppow, ppow, pmul_map g φ σ g' hσ, ih]

end PairAlg

theorem pow_pv (g A B : Lvl n) (k : ℕ) :
    Val.pow [⟨2, g⟩] 1 (pv A B) k = pv (ppow g (A, B) k).1 (ppow g (A, B) k).2 := by
  induction k with
  | zero => simp [Val.pow, ppow, one_pv]
  | succ k ih =>
    rw [Val.pow, List.range_succ, List.foldl_append, ← Val.pow, ih]
    simp only [List.foldl_cons, List.foldl_nil, ppow]
    rw [mul_pv]

/-- **The conjugate inverse (`invCand_conj`).** For `v = A + B·r` with `r² = g` and
`A² − B²g ≠ 0`, the untrusted helper's candidate is `(A − B·r)/(A² − B²g)`. A lemma about the
helper's code, read by S7's proof; no statement assumes the helper succeeds. -/
theorem invCand_conj (g A B : Lvl n) (hN : A ^ 2 - B ^ 2 * g ≠ 0) :
    Val.invCand [⟨2, g⟩] 1 (pv A B) =
      some (pv (A / (A ^ 2 - B ^ 2 * g)) (-B / (A ^ 2 - B ^ 2 * g))) := by
  have hA : (((pv A B).find? (·.1 = [0])).map (·.2)).getD 0 = A := by
    by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp [pv, hA, hB, ne10]
  have hB : (((pv A B).find? (·.1 = [1])).map (·.2)).getD 0 = B := by
    by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp [pv, hA, hB, ne10, ne10.symm]
  simp only [Val.invCand, hA, hB, ne_eq, hN, not_false_eq_true, if_true, pv_two]
  rfl

/-- The checker's inverse check passes on the conjugate candidate. -/
theorem mul_inv_pv (g A B : Lvl n) (hN : A ^ 2 - B ^ 2 * g ≠ 0) :
    Val.mul [⟨2, g⟩] (pv A B) (pv (A / (A ^ 2 - B ^ 2 * g)) (-B / (A ^ 2 - B ^ 2 * g))) =
      Val.one 1 := by
  rw [mul_pv, one_pv]
  simp only [pmul]
  congr 1
  · field_simp; ring
  · field_simp; ring

theorem len_pv (A B : Lvl n) : ((pv A B).all fun t => t.1.length = 1) = true := by
  by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp [pv, hA, hB]

/-! ## No root: `cv c = c` -/

/-- `c` in canonical form, no root symbol (`Val.const 0 c`). -/
def cv (c : Lvl n) : Val n := if c = 0 then [] else [([], c)]

/-- Every exponent list is empty. -/
def Nil (l : Val n) : Prop := ∀ t ∈ l, t.1 = []

/-- The coefficient sum. -/
def cs (l : Val n) : Lvl n := (l.map (·.2)).sum

theorem ins_cv (a c : Lvl n) : Val.ins (cv a) ([], c) = cv (a + c) := by
  by_cases ha : a = 0 <;> by_cases hc : a + c = 0 <;> simp_all [cv, Val.ins]

theorem foldl_ins_cv (l : Val n) (hl : Nil l) (a : Lvl n) :
    l.foldl Val.ins (cv a) = cv (a + cs l) := by
  induction l generalizing a with
  | nil => simp [cs]
  | cons t l ih =>
    obtain ⟨e, c⟩ := t
    have he : e = [] := hl (e, c) (by simp)
    subst he
    rw [List.foldl_cons, ins_cv, ih (fun u hu => hl u (by simp [hu]))]
    simp only [cs, List.map_cons, List.sum_cons]; congr 1; ring

theorem norm_nil (l : Val n) (hl : Nil l) : Val.norm l = cv (cs l) := by
  rw [Val.norm, show ([] : Val n) = cv 0 by simp [cv], foldl_ins_cv l hl, zero_add]

theorem nil_cv (c : Lvl n) : Nil (cv c) := by
  intro t ht; by_cases hc : c = 0 <;> simp_all [cv]

theorem cs_cv (c : Lvl n) : cs (cv c) = c := by by_cases hc : c = 0 <;> simp [cv, cs, hc]

theorem const_zero_cv (c : Lvl n) : Val.const 0 c = cv c := by
  rw [Val.const, List.replicate_zero, norm_nil _ (by intro t ht; simp at ht; simp [ht])]
  simp [cs]

theorem one_cv : (Val.one 0 : Val n) = cv 1 := by simp [Val.one, cv]

theorem add_cv (a b : Lvl n) : Val.add (cv a) (cv b) = cv (a + b) := by
  rw [Val.add, norm_nil _ (fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact nil_cv a t h
    · exact nil_cv b t h)]
  rw [show cs (cv a ++ cv b) = cs (cv a) + cs (cv b) by simp [cs], cs_cv, cs_cv]

theorem neg_cv (a : Lvl n) : Val.neg (cv a) = cv (-a) := by
  by_cases ha : a = 0 <;> simp [cv, Val.neg, ha]

theorem mul_cv (a b : Lvl n) : Val.mul [] (cv a) (cv b) = cv (a * b) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Val.mul, cv, ha, hb, Val.reduceMono, Val.norm, Val.ins]

theorem pow_cv (a : Lvl n) (k : ℕ) : Val.pow [] 0 (cv a) k = cv (a ^ k) := by
  induction k with
  | zero => simp [Val.pow, one_cv]
  | succ k ih =>
    rw [Val.pow, List.range_succ, List.foldl_append, ← Val.pow, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mul_cv, pow_succ]

theorem invCand_cv (c : Lvl n) (hc : c ≠ 0) : Val.invCand [] 0 (cv c) = some (cv c⁻¹) := by
  simp [Val.invCand, cv, hc]

theorem mul_inv_cv (c : Lvl n) (hc : c ≠ 0) : Val.mul [] (cv c) (cv c⁻¹) = Val.one 0 := by
  rw [mul_cv, mul_inv_cancel₀ hc, one_cv]

theorem len_cv (c : Lvl n) : ((cv c).all fun t => t.1.length = 0) = true := by
  by_cases hc : c = 0 <;> simp [cv, hc]

theorem pure_cv (c : Lvl n) : (cv c).pure? = some c := by
  by_cases hc : c = 0 <;> simp [cv, Val.pure?, hc]

/-! ## The moves: a tower step, a new root -/

theorem liftVal_cv (c : Lvl n) : MSt.liftVal (cv c) = cv (Lvl.up c) := by
  by_cases hc : c = 0
  · simp [cv, hc, MSt.liftVal]
  · have : Lvl.up c ≠ 0 := fun h => hc (by simpa using (Lvl.up (n := n)).injective (h.trans (map_zero _).symm))
    simp [cv, hc, this, MSt.liftVal]

theorem pad_cv (c : Lvl n) : ((cv c).map fun t => (t.1 ++ [0], t.2)) = pv c 0 := by
  by_cases hc : c = 0 <;> simp [cv, pv, hc]

end Risch.NonVac

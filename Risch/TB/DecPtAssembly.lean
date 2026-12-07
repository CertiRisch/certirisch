import Risch.TB.PtEnum
import Risch.TB.DecEntryGood
import Risch.TB.GoodPoint3

/-!
# ADR 0051 S2b-P1: from a good integer point to `GoodPt` (the assembly of C-S9c)

The representatives' numerators and denominators, as elements of `ℤ[c₀, …, c_k]`, are units times
products of powers of one factor base `S` (P4); at a good integer point for `S` (P6) every value is
defined and nonzero, the values determine the exponents (`hvc_of_primes`), and so every relation
among the values holds in `FQ k` (`sq_eq_one_of_vals`): `GoodPt` (P3).
-/

namespace Risch.TB.FQOps

open Risch Risch.FF MvPolynomial

variable {k : ℕ}

/-- The rational point of an integer point of `ℤ^{k+1}` (zero past `k`). -/
def ptOf (t : Fin (k + 1) → ℤ) : ℕ → ℚ := fun i => if h : i < k + 1 then (t ⟨i, h⟩ : ℚ) else 0

theorem evPt_ptOf (t : Fin (k + 1) → ℤ) (P : MvPolynomial (Fin (k + 1)) ℤ) :
    evPt (ptOf t) P = (eval t P : ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evPt]
  | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
  | mul_X p n hp =>
    have hn : (n : ℕ) ≤ k := Nat.lt_succ_iff.1 n.2
    simp [evPt, ptOf, hn] at hp ⊢
    rw [hp]
    exact .inl rfl

/-- `FQ k` into its fraction field, as a ring hom. -/
noncomputable def toFracRH : FQ k →+* FQpair.Fk k where
  toFun := FQ.toFrac
  map_one' := FQ.toFrac_one
  map_mul' := FQ.toFrac_mul
  map_zero' := FQ.toFrac_zero
  map_add' := FQ.toFrac_add

theorem toFrac_of_rep? {rep : FQRep} {x : FQ k} {r : FQpair k} (h : rep? rep x = some r) :
    toFracRH x = algebraMap _ (FQpair.Fk k) (denK k r.n.val) /
      algebraMap _ (FQpair.Fk k) (denK k r.d.val) := by
  unfold rep? at h
  simp only at h
  split_ifs at h with hmk
  cases h
  show FQ.toFrac x = _
  conv_lhs => rw [← hmk]
  rw [FQ.toFrac_mk]
  rfl

theorem evalAt_of_rep? {rep : FQRep} {pt : ℕ → ℚ} {x : FQ k} {r : FQpair k}
    (h : rep? rep x = some r) (hd : evalSP pt r.d.val ≠ 0) :
    evalAt rep pt x = some (evalSP pt r.n.val / evalSP pt r.d.val) := by
  unfold evalAt
  rw [h]
  simp [hd]

theorem mapM_eq_some_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_eq_some_map f g l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-- A unit of `ℤ[c₀, …, c_k]` is `±1`. -/
theorem units_eq (u : (MvPolynomial (Fin (k + 1)) ℤ)ˣ) :
    (u : MvPolynomial (Fin (k + 1)) ℤ) = 1 ∨ (u : MvPolynomial (Fin (k + 1)) ℤ) = -1 := by
  obtain ⟨r, hr, hru⟩ := (isUnit_iff_eq_C_of_isReduced).1 u.isUnit
  rcases Int.isUnit_iff.1 hr with rfl | rfl
  · exact .inl (by rw [hru, map_one])
  · exact .inr (by rw [hru, map_neg, map_one])


/-- **(The assembly) A good point exists**, for nonzero entries with checked representatives. -/
theorem exists_goodPt (rep : FQRep) (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome) :
    ∃ t : Fin (k + 1) → ℤ, ∃ qs, GoodPt rep (ptOf t) bs κ qs := by
  classical
  set xs := bs ++ [κ] with hxs
  set n := bs.length
  have hxl : xs.length = n + 1 := by simp [xs, n]
  -- the representatives
  have hrep : ∀ x ∈ xs, rep? rep x = some (rep x) := by
    intro x hx
    have := (h x hx).2
    unfold rep? at this ⊢
    simp only at this ⊢
    split_ifs at this ⊢ with hmk
    · rfl
    · simp at this
  set Nf : FQ k → MvPolynomial (Fin (k + 1)) ℤ := fun x => denK k (rep x).n.val
  set Df : FQ k → MvPolynomial (Fin (k + 1)) ℤ := fun x => denK k (rep x).d.val
  have hD0 : ∀ x, Df x ≠ 0 := fun x => PolyK.denK_ne_zero _ (rep x).hd
  have hfrac : ∀ x ∈ xs, toFracRH x = algebraMap _ (FQpair.Fk k) (Nf x) /
      algebraMap _ (FQpair.Fk k) (Df x) := fun x hx => toFrac_of_rep? (hrep x hx)
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (k + 1)) ℤ) (FQpair.Fk k)) :=
    IsFractionRing.injective _ _
  have hN0 : ∀ x ∈ xs, Nf x ≠ 0 := by
    intro x hx h0
    apply (h x hx).1
    apply FQ.toFrac_injective
    rw [FQ.toFrac_zero]
    show toFracRH x = 0
    rw [hfrac x hx, h0, map_zero, zero_div]
  -- the factor base
  set ys := xs.flatMap fun x => [Nf x, Df x]
  have hys : ∀ y ∈ ys, y ≠ 0 := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hN0 x hx
    · exact hD0 x
  obtain ⟨S, hirr, hpw, hrepr⟩ := exists_factorBase ys hys
  choose! U E hUE using hrepr
  have hNy : ∀ x ∈ xs, Nf x ∈ ys := fun x hx => List.mem_flatMap.2 ⟨x, hx, by simp⟩
  have hDy : ∀ x ∈ xs, Df x ∈ ys := fun x hx => List.mem_flatMap.2 ⟨x, hx, by simp⟩
  -- the point
  obtain ⟨t, hne, hprim⟩ := exists_goodPoint S hirr hpw
  have hU : ∀ y, eval t (U y : MvPolynomial (Fin (k + 1)) ℤ) = 1 ∨
      eval t (U y : MvPolynomial (Fin (k + 1)) ℤ) = -1 := fun y => by
    rcases units_eq (U y) with h1 | h1 <;> rw [h1] <;> simp
  have hev : ∀ y ∈ ys, eval t y ≠ 0 := by
    intro y hy
    rw [hUE y hy, map_mul, map_prod]
    refine mul_ne_zero (by rcases hU y with h1 | h1 <;> rw [h1] <;> norm_num)
      (Finset.prod_ne_zero_iff.2 fun P hP => by rw [map_pow]; exact pow_ne_zero _ (hne P hP))
  set V : FQ k → ℚ := fun x => (eval t (Nf x) : ℚ) / (eval t (Df x) : ℚ)
  have hevalAt : ∀ x ∈ xs, evalAt rep (ptOf t) x = some (V x) := by
    intro x hx
    have hd : evalSP (ptOf t) (rep x).d.val = (eval t (Df x) : ℚ) := by
      rw [← evPt_denK, evPt_ptOf]
    have hn : evalSP (ptOf t) (rep x).n.val = (eval t (Nf x) : ℚ) := by
      rw [← evPt_denK, evPt_ptOf]
    rw [evalAt_of_rep? (hrep x hx) (by rw [hd]; exact_mod_cast hev _ (hDy x hx)), hd, hn]
  refine ⟨t, xs.map V, ⟨mapM_eq_some_map _ V xs hevalAt, ?_, ?_⟩⟩
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    exact div_ne_zero (by exact_mod_cast hev _ (hNy x hx)) (by exact_mod_cast hev _ (hDy x hx))
  · intro N m hN hm hrel
    set F := FQpair.Fk k
    set alg := algebraMap (MvPolynomial (Fin (k + 1)) ℤ) F
    set x : Fin (n + 1) → FQ k := fun i => xs.getD i 0
    have hxmem : ∀ i : Fin (n + 1), x i ∈ xs := fun i => by
      show xs.getD i 0 ∈ xs
      rw [List.getD_eq_getElem _ _ (by rw [hxl]; exact i.2)]; exact List.getElem_mem _
    have hxcs : ∀ j : Fin n, x j.castSucc = bs.get j := fun j => by
      show (bs ++ [κ]).getD j 0 = _
      rw [List.getD_append _ _ _ _ j.2, List.getD_eq_getElem _ _ j.2]; rfl
    have hxlast : x (Fin.last n) = κ := by
      show (bs ++ [κ]).getD n 0 = _
      rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp [n]
    have hqget : ∀ i : Fin (n + 1), (xs.map V).getD i 0 = V (x i) := fun i => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hxl]; exact i.2), List.getElem_map]
      show V xs[(i : ℕ)] = V (xs.getD i 0)
      rw [List.getD_eq_getElem _ _ (by rw [hxl]; exact i.2)]
    have hVne : ∀ i, V (x i) ≠ 0 := fun i =>
      div_ne_zero (by exact_mod_cast hev _ (hNy _ (hxmem i)))
        (by exact_mod_cast hev _ (hDy _ (hxmem i)))
    -- the exponents and signs
    set f : Fin (n + 1) → MvPolynomial (Fin (k + 1)) ℤ → ℤ := fun i P =>
      (E (Nf (x i)) P : ℤ) - E (Df (x i)) P
    set sg : Fin (n + 1) → F := fun i =>
      alg (U (Nf (x i)) : MvPolynomial (Fin (k + 1)) ℤ) / alg (U (Df (x i)))
    have hsg : ∀ i, sg i = 1 ∨ sg i = -1 := fun i => by
      rcases units_eq (U (Nf (x i))) with h1 | h1 <;> rcases units_eq (U (Df (x i))) with h2 | h2 <;>
        simp [sg, h1, h2]
    have hP : ∀ P ∈ S, alg P ≠ 0 := fun P hPS h0 =>
      (hirr P hPS).ne_zero (hinj (by rw [h0, map_zero]))
    have hquot : ∀ {G : Type} [Field G] (a b : G) (e₁ e₂ : MvPolynomial (Fin (k + 1)) ℤ → ℕ)
        (g : MvPolynomial (Fin (k + 1)) ℤ → G), (∀ P ∈ S, g P ≠ 0) →
        (a * ∏ P ∈ S, g P ^ e₁ P) / (b * ∏ P ∈ S, g P ^ e₂ P) =
          a / b * ∏ P ∈ S, g P ^ ((e₁ P : ℤ) - e₂ P) := by
      intro G _ a b e₁ e₂ g hg
      rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
      congr 1
      refine Finset.prod_congr rfl fun P hPS => ?_
      rw [zpow_sub₀ (hg P hPS), zpow_natCast, zpow_natCast]
    have hX : ∀ i, toFracRH (x i) = sg i * ∏ P ∈ S, alg P ^ f i P := fun i => by
      rw [hfrac _ (hxmem i), hUE _ (hNy _ (hxmem i)), hUE _ (hDy _ (hxmem i))]
      simp only [map_mul, map_prod, map_pow]
      exact hquot _ _ _ _ _ hP
    have hQ : ∀ i, |V (x i)| = ∏ P ∈ S, |(eval t P : ℚ)| ^ f i P := fun i => by
      show |(eval t (Nf (x i)) : ℚ) / (eval t (Df (x i)) : ℚ)| = _
      rw [hUE _ (hNy _ (hxmem i)), hUE _ (hDy _ (hxmem i))]
      simp only [map_mul, map_prod, map_pow, Int.cast_mul, Int.cast_prod, Int.cast_pow]
      rw [abs_div, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have h1 : ∀ y, |((eval t (U y : MvPolynomial (Fin (k + 1)) ℤ) : ℤ) : ℚ)| = 1 := fun y => by
        rcases hU y with h | h <;> rw [h] <;> simp
      rw [h1, h1, one_mul, one_mul]
      simp only [abs_pow]
      have := hquot (G := ℚ) 1 1 (E (Nf (x i))) (E (Df (x i))) (fun P => |(eval t P : ℚ)|)
        (fun P hPS => abs_ne_zero.2 (by exact_mod_cast hne P hPS))
      simpa using this
    -- the relation among the values, with `κ`'s exponent `-N`
    set a : Fin (n + 1) → ℤ := Fin.lastCases (-(N : ℤ)) fun j => m.getD j 0
    have ha : ∏ i, |V (x i)| ^ a i = 1 := by
      rw [Fin.prod_univ_castSucc]
      simp only [a, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hl : (xs.map V).getD n 0 = V (x (Fin.last n)) := by
        have := hqget (Fin.last n); simpa using this
      have hj : ∀ j : Fin n, (xs.map V).getD j 0 = V (x j.castSucc) := fun j => by
        have := hqget j.castSucc; simpa using this
      have hr' : ∏ j : Fin n, |V (x j.castSucc)| ^ m.getD j 0 = |V (x (Fin.last n))| ^ N := by
        rw [← hl, hrel]
        exact Finset.prod_congr rfl fun j _ => by rw [hj j]
      rw [hr', zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.2 (hVne _)))]
    have hsq := sq_eq_one_of_vals S alg (fun P => (eval t P : ℚ)) (fun i => toFracRH (x i))
      (fun i => V (x i)) sg hsg f hP hX hQ (fun P hPS => by exact_mod_cast hne P hPS)
      (hvc_of_primes S (fun P => eval t P) hne rankP hprim) a ha
    -- back in `FQ k`
    have hFQ : (∏ i, x i ^ a i) ^ 2 = 1 := by
      apply FQ.toFrac_injective
      show toFracRH ((∏ i, x i ^ a i) ^ 2) = toFracRH 1
      rw [map_pow, map_prod, map_one]
      simpa only [map_zpow₀] using hsq
    rw [Fin.prod_univ_castSucc] at hFQ
    simp only [a, Fin.lastCases_last, Fin.lastCases_castSucc, hxcs, hxlast] at hFQ
    have hκ : κ ≠ 0 := (h κ (hxlast ▸ hxmem (Fin.last n))).1
    set A := ∏ j : Fin n, bs.get j ^ m.getD j 0
    rw [mul_pow, ← zpow_natCast (κ ^ (-(N : ℤ))) 2, ← zpow_mul] at hFQ
    have hA : A ^ 2 = (κ ^ (-(N : ℤ) * ((2 : ℕ) : ℤ)))⁻¹ := eq_inv_of_mul_eq_one_left hFQ
    rw [hA, ← zpow_neg, ← zpow_natCast]
    congr 1
    push_cast; ring

end Risch.TB.FQOps

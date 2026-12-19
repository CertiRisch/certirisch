import Risch.Analytic.Coverage2P
import Risch.Sturm.Isolate
import Risch.GC.C6c.SemSound5
import Risch.AlgC.M3.CompleteM3

/-!
# ADR 0068, stage AC-4 part 1: interval readings for class C's runs

Part 1 of AC-4 (the lead, 2026-12-19): P1 (the runs' interval readings), P2 (existence of the branch), P4 (real
branches, and the positive root of `wⁿ = T` where `T > 0`) and P6 (the intervals computed: Sturm cells of `D·den`,
`D` from a checked separability witness). P5 (the real form) is part 2; P3 (reading back through C7a's forms) waits
for C7a.

Definitions signed off (the lead, 2026-12-19; ADR 0068 §17.3, frozen draft sha256 62c9d043…): D-B (bivariate
arithmetic, executable), D-SW `SepWit`, `sepRes`, `checkSep`, D-GAP `Gap`, `gapsOf`, `Gap.sample`, `Gap.set`,
`cellRoot`, D-IV `ac4Gaps`.
Statements signed off with them: AC4-W, AC4-G, AC4-S, AC4-E, AC4-N, AC4-M, AC4-R, AC4-RX, AC4-P (texts unchanged
from the frozen draft).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC4

open Risch Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Risch.AlgC Risch.GC Risch.AlgC.M2 Risch.Sturm
open CompPoly

/-! ## D-B. Polynomials in `y` with coefficients in `ℚ[x]` (executable; lists, lowest degree first) -/

/-- Sum, coefficientwise. -/
def bAdd : List PQ → List PQ → List PQ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: bAdd p q

/-- Product by one coefficient. -/
def bScale (c : PQ) (p : List PQ) : List PQ := p.map (c * ·)

/-- Product (schoolbook). -/
def bMul : List PQ → List PQ → List PQ
  | [], _ => []
  | a :: p, q => bAdd (bScale a q) (0 :: bMul p q)

/-- Derivative in `y`. -/
def bDer (p : List PQ) : List PQ :=
  (p.drop 1).zipIdx.map fun (c, i) => CPolynomial.C ((i + 1 : ℕ) : ℚ) * c

/-- The curve's polynomial `yⁿ + Σ lowᵢ yⁱ` as a list. -/
def curveList (C : Curve) : List PQ := (List.range C.n).map (fun i => C.low.getD i 0) ++ [1]

/-! ## D-SW. Separability witnesses -/

/-- **D-SW.** A separability witness: `A`, `B ∈ ℚ[x][y]`. Only these are supplied (rule 9c); `D` is computed. -/
structure SepWit where
  A : List PQ
  B : List PQ

/-- `A·f + B·f_y`, computed from the curve and the witness. -/
def sepRes (C : Curve) (w : SepWit) : List PQ :=
  bAdd (bMul w.A (curveList C)) (bMul w.B (bDer (curveList C)))

/-- **checkSep.** Accepts when `A·f + B·f_y` is a nonzero polynomial `D` in `x` alone (every coefficient of `y¹`,
`y²`, … is zero); returns `D`. -/
def checkSep (C : Curve) (w : SepWit) : Option PQ :=
  match sepRes C w with
  | [] => none
  | d :: rest => if d != 0 && rest.all (· == 0) then some d else none

/-! ## D-GAP. The open intervals between consecutive real roots, from Sturm cells -/

/-- The real root of `E` in a cell (the point itself, or the unique root of an open cell; `0` if none). -/
def cellRoot (E : PQ) (c : Cell) : ℝ :=
  open Classical in
  if h : ∃ x ∈ c.set, (toR E).eval x = 0 then h.choose else 0

/-- **D-GAP.** A gap: between the roots of two consecutive cells (`none`: unbounded on that side). -/
structure Gap where
  lo : Option Cell
  hi : Option Cell
  deriving DecidableEq, Repr

/-- The gaps of a cell list: before the first, between consecutive cells, after the last (`[⟨none, none⟩]` if no
cell). -/
def gapsOf : List Cell → List Gap
  | [] => [⟨none, none⟩]
  | c :: cs => ⟨none, some c⟩ :: (List.zip (c :: cs) cs).map (fun (a, b) => ⟨some a, some b⟩) ++
      [⟨some ((c :: cs).getLast (List.cons_ne_nil _ _)), none⟩]

/-- The cell's bound facing a gap above it (its upper end) and below it (its lower end). -/
def cellUpper : Cell → ℚ | .pt r => r | .ivl _ u => u
def cellLower : Cell → ℚ | .pt r => r | .ivl l _ => l

/-- **Gap.sample.** A rational point of the gap (computable; printed and used as the base point `t₀`). -/
def Gap.sample (g : Gap) : ℚ :=
  match g.lo, g.hi with
  | none, none => 0
  | none, some b => cellLower b - 1
  | some a, none => cellUpper a + 1
  | some a, some b => (cellUpper a + cellLower b) / 2

/-- **Gap.set.** The gap's real points: strictly between the two cells' roots. -/
def Gap.set (E : PQ) (g : Gap) : Set ℝ :=
  {x | (∀ a, g.lo = some a → cellRoot E a < x) ∧ (∀ b, g.hi = some b → x < cellRoot E b)}

/-- **D-IV.** AC-4's intervals for an input and a separability witness: the gaps of `D·den`'s Sturm cells. `none`
when the witness is refused or `D·den = 0`. -/
def ac4Gaps (inp : AlgInput) (w : SepWit) : Option (PQ × List Gap) := do
  let D ← checkSep inp.C w
  let E := D * inp.den
  if E == 0 then none else some (E, gapsOf (isolate E))

/-! ## Proof helpers: evaluating `ℚ[x][y]` lists at a point -/

/-- `polyFn` at `z` as a ring hom. -/
def polyHom (z : ℂ) : PQ →+* ℂ :=
  (Polynomial.evalRingHom z).comp ((Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
    (CPolynomial.ringEquiv (R := ℚ)).toRingHom)

theorem polyHom_apply (z : ℂ) (S : PQ) : polyHom z S = polyFn S z := by
  simp [polyHom, polyFn, CPolynomial.ringEquiv_apply]

/-- A list `p₀, p₁, …` of polynomials in `x`, at `x = z`, as a polynomial in `y`. -/
def bEval (z : ℂ) : List PQ → ℂ[X]
  | [] => 0
  | a :: p => Polynomial.C (polyFn a z) + Polynomial.X * bEval z p

theorem bEval_add (z : ℂ) : ∀ p q : List PQ, bEval z (bAdd p q) = bEval z p + bEval z q
  | [], q => by simp [bAdd, bEval]
  | a :: p, [] => by simp [bAdd, bEval]
  | a :: p, b :: q => by
    simp only [bAdd, bEval, bEval_add z p q, ← polyHom_apply, map_add]; ring

theorem bEval_scale (z : ℂ) (c : PQ) : ∀ p : List PQ, bEval z (bScale c p) = Polynomial.C (polyFn c z) * bEval z p
  | [] => by simp [bScale, bEval]
  | a :: p => by
    have ih := bEval_scale z c p
    simp only [bScale, List.map_cons] at ih ⊢
    simp only [bEval, ih, ← polyHom_apply, map_mul]; ring

theorem bEval_mul (z : ℂ) : ∀ p q : List PQ, bEval z (bMul p q) = bEval z p * bEval z q
  | [], q => by simp [bMul, bEval]
  | a :: p, q => by
    simp only [bMul, bEval_add, bEval_scale, bEval, bEval_mul z p q, ← polyHom_apply, map_zero,
      zero_add]; ring

theorem bEval_eq_sum (z : ℂ) : ∀ p : List PQ,
    bEval z p = ∑ i ∈ Finset.range p.length, Polynomial.C (polyFn (p.getD i 0) z) * Polynomial.X ^ i
  | [] => by simp [bEval]
  | a :: p => by
    rw [bEval, bEval_eq_sum z p, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun i _ => by ring

theorem polyFn_C (q : ℚ) (z : ℂ) : polyFn (CPolynomial.C q) z = (q : ℂ) := by
  simp [polyFn, CPolynomial.C_toPoly]

theorem bDer_cons (a : PQ) (p : List PQ) :
    bDer (a :: p) = p.zipIdx.map fun (c, i) => CPolynomial.C ((i + 1 : ℕ) : ℚ) * c := by
  simp [bDer]

theorem length_zipIdx_map (p : List PQ) :
    (p.zipIdx.map fun (c, i) => CPolynomial.C ((i + 1 : ℕ) : ℚ) * c).length = p.length := by
  simp

theorem getD_zipIdx_map (p : List PQ) {i : ℕ} (hi : i < p.length) :
    (p.zipIdx.map fun (c, i) => CPolynomial.C ((i + 1 : ℕ) : ℚ) * c).getD i 0 =
      CPolynomial.C ((i + 1 : ℕ) : ℚ) * p.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp

theorem bEval_der (z : ℂ) (p : List PQ) : bEval z (bDer p) = Polynomial.derivative (bEval z p) := by
  cases p with
  | nil => simp [bDer, bEval]
  | cons a p =>
    rw [bDer_cons, bEval_eq_sum, bEval_eq_sum, Polynomial.derivative_sum, length_zipIdx_map, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, Polynomial.derivative_C, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [getD_zipIdx_map p (Finset.mem_range.1 hi), Polynomial.derivative_C_mul_X_pow, ← polyHom_apply, map_mul,
      polyHom_apply, polyFn_C]
    simp only [Nat.add_sub_cancel, Polynomial.C_mul, polyHom_apply]
    push_cast; ring

theorem bEval_curveList (C : Curve) (z : ℂ) : bEval z (curveList C) = fibreC C z := by
  refine Polynomial.funext fun y => ?_
  rw [bEval_eq_sum, eval_fibreC, Polynomial.eval_finsetSum]
  have hlen : (curveList C).length = C.n + 1 := by simp [curveList]
  rw [hlen, Finset.sum_range_succ, add_comm]
  have hn : (curveList C).getD C.n 0 = 1 := by
    rw [curveList, List.getD_append_right _ _ _ _ (by simp)]; simp
  rw [hn, polyFn, CPolynomial.toPoly_one]
  simp only [Polynomial.map_one, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [curveList, List.getD_append _ _ _ _ (by simpa using hi')]
  simp [List.getD_eq_getElem?_getD, hi']

theorem bEval_of_allZero (z : ℂ) : ∀ rest : List PQ, rest.all (· == 0) = true → bEval z rest = 0
  | [] => fun _ => by simp [bEval]
  | a :: r => fun h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [bEval, h.1, bEval_of_allZero z r h.2, ← polyHom_apply, map_zero]; simp

/-! ## Proof helpers: cells, roots and gaps -/

section GapProofs

variable {E : PQ}

theorem cellRoot_spec {c : Cell} (h : ∃ x ∈ c.set, (toR E).eval x = 0) :
    cellRoot E c ∈ c.set ∧ (toR E).eval (cellRoot E c) = 0 := by
  unfold cellRoot
  split_ifs
  exact h.choose_spec

/-- The facts of a cell of `isolate E`: its root is a zero; a point cell is its root, an open cell has its root
strictly inside and no zero at its ends. -/
theorem cell_facts (hE : E ≠ 0) {c : Cell} (hc : c ∈ isolate E) :
    cellRoot E c ∈ c.set ∧ (toR E).eval (cellRoot E c) = 0 ∧
    ((∃ r : ℚ, c = .pt r ∧ cellRoot E c = r ∧ cellLower c = r ∧ cellUpper c = r) ∨
     (((cellLower c : ℚ) : ℝ) < cellRoot E c ∧ cellRoot E c < ((cellUpper c : ℚ) : ℝ) ∧
       (toR E).eval ((cellLower c : ℚ) : ℝ) ≠ 0 ∧ (toR E).eval ((cellUpper c : ℚ) : ℝ) ≠ 0)) := by
  obtain ⟨h1, -, -, h4⟩ := isolate_spec hE
  obtain ⟨hm, h0⟩ := cellRoot_spec (E := E) ((h1 c hc).exists)
  refine ⟨hm, h0, ?_⟩
  cases c with
  | pt r =>
    left; refine ⟨r, rfl, ?_, rfl, rfl⟩
    simpa [Cell.set] using hm
  | ivl l u =>
    right
    obtain ⟨-, hl, hu⟩ := h4 l u hc
    simp only [Cell.set, Set.mem_Ioo] at hm
    exact ⟨hm.1, hm.2, hl, hu⟩

theorem cellRoot_unique (hE : E ≠ 0) {c : Cell} (hc : c ∈ isolate E) {x : ℝ} (hx : x ∈ c.set)
    (h0 : (toR E).eval x = 0) : x = cellRoot E c := by
  obtain ⟨h1, -, -, -⟩ := isolate_spec hE
  obtain ⟨hm, hr, -⟩ := cell_facts hE hc
  exact (h1 c hc).unique ⟨hx, h0⟩ ⟨hm, hr⟩

/-- The roots of the cells increase along the list. -/
theorem roots_pairwise (hE : E ≠ 0) : (isolate E).Pairwise (fun c d => cellRoot E c < cellRoot E d) := by
  obtain ⟨-, -, h3, -⟩ := isolate_spec hE
  exact h3.imp_of_mem fun ha hb h => h _ (cell_facts hE ha).1 _ (cell_facts hE hb).1

theorem le_of_Ioo_lt {l u r : ℝ} (hlu : l < u) (h : ∀ y ∈ Set.Ioo l u, r < y) : r ≤ l := by
  by_contra hc; push Not at hc
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hc hlu)
  exact absurd (h y ⟨hy1, hy2.trans_le (min_le_right _ _)⟩) (not_lt.2 (hy2.le.trans (min_le_left _ _)))

theorem ge_of_Ioo_lt {l u r : ℝ} (hlu : l < u) (h : ∀ x ∈ Set.Ioo l u, x < r) : u ≤ r := by
  by_contra hc; push Not at hc
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hc hlu)
  exact absurd (h x ⟨(le_max_right _ _).trans_lt hx1, hx2⟩) (not_lt.2 ((le_max_left _ _).trans hx1.le))

/-- Of two cells in order, the first's upper end is at most the second's lower end. -/
theorem upper_le_lower (hE : E ≠ 0) {a b : Cell} (ha : a ∈ isolate E) (hb : b ∈ isolate E)
    (hab : ∀ x ∈ a.set, ∀ y ∈ b.set, x < y) : ((cellUpper a : ℚ) : ℝ) ≤ ((cellLower b : ℚ) : ℝ) := by
  obtain ⟨-, -, -, h4⟩ := isolate_spec hE
  cases a with
  | pt r =>
    cases b with
    | pt s => simp only [cellUpper, cellLower]; exact (hab r (by simp [Cell.set]) s (by simp [Cell.set])).le
    | ivl l u =>
      simp only [cellUpper, cellLower]
      exact le_of_Ioo_lt (by exact_mod_cast (h4 l u hb).1) fun y hy => hab r (by simp [Cell.set]) y hy
  | ivl l u =>
    cases b with
    | pt s =>
      simp only [cellUpper, cellLower]
      exact ge_of_Ioo_lt (by exact_mod_cast (h4 l u ha).1) fun x hx => hab x hx s (by simp [Cell.set])
    | ivl l' u' =>
      have h1 : (l : ℝ) < u := by exact_mod_cast (h4 l u ha).1
      have h2 : (l' : ℝ) < u' := by exact_mod_cast (h4 l' u' hb).1
      simp only [cellUpper, cellLower]
      by_contra hc; push Not at hc
      obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hc h2)
      obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt h1 (hy2.trans_le (min_le_left _ _)))
      exact absurd (hab x ⟨(le_max_left _ _).trans_lt hx1, hx2⟩ y ⟨hy1, hy2.trans_le (min_le_right _ _)⟩)
        (not_lt.2 ((le_max_right _ _).trans hx1.le))

/-! Lists with increasing roots -/

theorem pairwise_zip {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ p ∈ List.zip l l.tail, R p.1 p.2
  | [], _, p, hp => by simp at hp
  | [_], _, p, hp => by simp at hp
  | c :: d :: l, h, p, hp => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact List.rel_of_pairwise_cons h (List.mem_cons_self ..)
    · exact pairwise_zip h.of_cons p hp

theorem head_le {α : Type*} (f : α → ℝ) {c : α} {l : List α} (h : (c :: l).Pairwise (fun a b => f a < f b))
    {x : α} (hx : x ∈ c :: l) : f c ≤ f x := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact le_rfl
  · exact (List.rel_of_pairwise_cons h hx).le

theorem le_last {α : Type*} (f : α → ℝ) :
    ∀ {l : List α} (_ : l.Pairwise (fun a b => f a < f b)) (hne : l ≠ []) {x : α}, x ∈ l → f x ≤ f (l.getLast hne)
  | [], _, hne, _, _ => (hne rfl).elim
  | [c], _, _, x, hx => by simp at hx; simp [hx]
  | c :: d :: l, h, _, x, hx => by
    rw [List.getLast_cons_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (List.rel_of_pairwise_cons h (List.getLast_mem (List.cons_ne_nil d l))).le
    · exact le_last f h.of_cons (List.cons_ne_nil d l) hx

theorem consec_split {α : Type*} (f : α → ℝ) :
    ∀ {l : List α}, l.Pairwise (fun a b => f a < f b) → ∀ x ∈ l, ∀ p ∈ List.zip l l.tail,
      f x ≤ f p.1 ∨ f p.2 ≤ f x
  | [], _, x, hx, _, _ => by simp at hx
  | [_], _, _, _, p, hp => by simp at hp
  | c :: d :: l, h, x, hx, p, hp => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl le_rfl
      · exact Or.inr (head_le f h.of_cons hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · have hp1 : p.1 ∈ d :: l := List.of_mem_zip hp |>.1
        exact Or.inl (List.rel_of_pairwise_cons h hp1).le
      · exact consec_split f h.of_cons x hx p hp

theorem cover_split {α : Type*} (f : α → ℝ) :
    ∀ (c : α) (l : List α), (c :: l).Pairwise (fun a b => f a < f b) → ∀ x : ℝ, (∀ y ∈ c :: l, x ≠ f y) →
      x < f c ∨ f ((c :: l).getLast (List.cons_ne_nil _ _)) < x ∨
        ∃ p ∈ List.zip (c :: l) l, f p.1 < x ∧ x < f p.2
  | c, [], _, x, hx => by
    rcases lt_or_gt_of_ne (hx c (List.mem_cons_self ..)) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa using h))
  | c, d :: l, h, x, hx => by
    rcases lt_or_gt_of_ne (hx c (List.mem_cons_self ..)) with h1 | h1
    · exact Or.inl h1
    · rcases cover_split f d l h.of_cons x (fun y hy => hx y (List.mem_cons_of_mem _ hy)) with h2 | h2 | ⟨p, hp, h2⟩
      · exact Or.inr (Or.inr ⟨(c, d), by simp, h1, h2⟩)
      · exact Or.inr (Or.inl (by rwa [List.getLast_cons_cons]))
      · exact Or.inr (Or.inr ⟨p, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp, h2⟩)

/-! Gaps -/

theorem mem_gapsOf {c : Cell} {cs : List Cell} {g : Gap} :
    g ∈ gapsOf (c :: cs) ↔ g = ⟨none, some c⟩ ∨ (∃ p ∈ List.zip (c :: cs) cs, g = ⟨some p.1, some p.2⟩) ∨
      g = ⟨some ((c :: cs).getLast (List.cons_ne_nil _ _)), none⟩ := by
  have e : gapsOf (c :: cs) = ⟨none, some c⟩ :: ((List.zip (c :: cs) cs).map (fun p => (⟨some p.1, some p.2⟩ : Gap)) ++
      [⟨some ((c :: cs).getLast (List.cons_ne_nil _ _)), none⟩]) := by
    simp only [gapsOf, List.cons_append]
  rw [e, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro (h | ⟨p, hp, h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p, hp, h.symm⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨p, hp, h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p, hp, h.symm⟩)
    · exact Or.inr (Or.inr h)

theorem set_nn : (⟨none, none⟩ : Gap).set E = Set.univ := by ext; simp [Gap.set]
theorem set_ns (b : Cell) : (⟨none, some b⟩ : Gap).set E = Set.Iio (cellRoot E b) := by ext; simp [Gap.set]
theorem set_sn (a : Cell) : (⟨some a, none⟩ : Gap).set E = Set.Ioi (cellRoot E a) := by ext; simp [Gap.set]
theorem set_ss (a b : Cell) : (⟨some a, some b⟩ : Gap).set E = Set.Ioo (cellRoot E a) (cellRoot E b) := by
  ext; simp [Gap.set]

end GapProofs

/-! ## Statements -/

/-- **AC4-W.** A checked witness gives separable fibres wherever `D ≠ 0`. -/
theorem checkSep_sound {C : Curve} {w : SepWit} {D : PQ} (h : checkSep C w = some D) {z : ℂ}
    (hz : polyFn D z ≠ 0) : (fibreC C z).Separable := by
  have hres : bEval z (sepRes C w) = Polynomial.C (polyFn D z) := by
    unfold checkSep at h
    split at h
    · cases h
    · rename_i d rest hdr
      split_ifs at h with hc
      · cases h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        rw [hdr, bEval, bEval_of_allZero z rest hc.2]; simp
  have hid : bEval z w.A * fibreC C z + bEval z w.B * Polynomial.derivative (fibreC C z) =
      Polynomial.C (polyFn D z) := by
    rw [← hres, sepRes, bEval_add, bEval_mul, bEval_mul, bEval_der, bEval_curveList]
  refine ⟨Polynomial.C (polyFn D z)⁻¹ * bEval z w.A, Polynomial.C (polyFn D z)⁻¹ * bEval z w.B, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hid, ← Polynomial.C_mul, inv_mul_cancel₀ hz, Polynomial.C_1]

/-- **AC4-G.** The gaps of a nonzero `E`: each is an open, preconnected set containing its sample, with no real zero
of `E`; and every real non-zero of `E` lies in a gap. -/
theorem gaps_spec {E : PQ} (hE : E ≠ 0) :
    (∀ g ∈ gapsOf (isolate E), IsOpen (g.set E) ∧ IsPreconnected (g.set E) ∧ ((g.sample : ℚ) : ℝ) ∈ g.set E ∧
      ∀ t ∈ g.set E, (toR E).eval t ≠ 0) ∧
    ∀ t : ℝ, (toR E).eval t ≠ 0 → ∃ g ∈ gapsOf (isolate E), t ∈ g.set E := by
  obtain ⟨-, hcov, hord, -⟩ := isolate_spec hE
  have hpw := roots_pairwise hE
  -- a zero of `E` is the root of some cell
  have hz : ∀ t : ℝ, (toR E).eval t = 0 → ∃ d ∈ isolate E, t = cellRoot E d := fun t ht => by
    obtain ⟨d, hd, htd⟩ := hcov t ht
    exact ⟨d, hd, cellRoot_unique hE hd htd ht⟩
  generalize hcs : isolate E = cs at hcov hord hpw hz
  have hmem : ∀ c ∈ cs, c ∈ isolate E := fun c hc => hcs ▸ hc
  cases cs with
  | nil =>
    refine ⟨fun g hg => ?_, fun t _ => ⟨⟨none, none⟩, by simp [gapsOf], by simp [set_nn]⟩⟩
    simp only [gapsOf, List.mem_singleton] at hg
    subst hg
    refine ⟨by simp [set_nn], by simpa [set_nn] using isPreconnected_univ, by simp [set_nn], fun t _ ht => ?_⟩
    obtain ⟨d, hd, -⟩ := hz t ht
    simp at hd
  | cons c cs =>
    refine ⟨fun g hg => ?_, fun t ht => ?_⟩
    · rcases mem_gapsOf.1 hg with rfl | ⟨p, hp, rfl⟩ | rfl
      · -- before the first cell
        rw [set_ns]
        refine ⟨isOpen_Iio, isPreconnected_Iio, ?_, fun t ht h0 => ?_⟩
        · have hc := cell_facts hE (hmem c (List.mem_cons_self ..))
          simp only [Gap.sample, Set.mem_Iio]; push_cast
          rcases hc.2.2 with ⟨r, -, h1, h2, -⟩ | ⟨h1, -⟩
          · rw [h1, h2]; linarith
          · linarith
        · obtain ⟨d, hd, rfl⟩ := hz t h0
          exact absurd (head_le (cellRoot E) hpw hd) (not_le.2 ht)
      · -- between two consecutive cells
        rw [set_ss]
        have hp1 : p.1 ∈ c :: cs := (List.of_mem_zip hp).1
        have hp2 : p.2 ∈ c :: cs := List.mem_cons_of_mem _ (List.of_mem_zip hp).2
        have ha := cell_facts hE (hmem _ hp1)
        have hb := cell_facts hE (hmem _ hp2)
        have hab : ∀ x ∈ p.1.set, ∀ y ∈ p.2.set, x < y := pairwise_zip hord p (by simpa using hp)
        have hrr : cellRoot E p.1 < cellRoot E p.2 := hab _ ha.1 _ hb.1
        have hul := upper_le_lower hE (hmem _ hp1) (hmem _ hp2) hab
        refine ⟨isOpen_Ioo, isPreconnected_Ioo, ?_, fun t ht h0 => ?_⟩
        · have ha' : (cellRoot E p.1 = ((cellUpper p.1 : ℚ) : ℝ) ∧ (toR E).eval ((cellUpper p.1 : ℚ) : ℝ) = 0) ∨
              (cellRoot E p.1 < ((cellUpper p.1 : ℚ) : ℝ) ∧ (toR E).eval ((cellUpper p.1 : ℚ) : ℝ) ≠ 0) := by
            rcases ha.2.2 with ⟨r, -, h1, -, h3⟩ | ⟨-, h2, -, h4⟩
            · left; refine ⟨by rw [h1, h3], ?_⟩; rw [h3, ← h1]; exact ha.2.1
            · exact Or.inr ⟨h2, h4⟩
          have hb' : (cellRoot E p.2 = ((cellLower p.2 : ℚ) : ℝ) ∧ (toR E).eval ((cellLower p.2 : ℚ) : ℝ) = 0) ∨
              (((cellLower p.2 : ℚ) : ℝ) < cellRoot E p.2 ∧ (toR E).eval ((cellLower p.2 : ℚ) : ℝ) ≠ 0) := by
            rcases hb.2.2 with ⟨r, -, h1, h2, -⟩ | ⟨h1, -, h3, -⟩
            · left; refine ⟨by rw [h1, h2], ?_⟩; rw [h2, ← h1]; exact hb.2.1
            · exact Or.inr ⟨h1, h3⟩
          simp only [Gap.sample, Set.mem_Ioo]; push_cast
          rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb' with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · constructor <;> linarith
          · rcases eq_or_lt_of_le hul with h | h
            · exact absurd (h ▸ h2) h4
            · constructor <;> linarith
          · rcases eq_or_lt_of_le hul with h | h
            · exact absurd (h ▸ h4) h2
            · constructor <;> linarith
          · constructor <;> linarith
        · obtain ⟨d, hd, rfl⟩ := hz t h0
          rcases consec_split (cellRoot E) hpw d hd p (by simpa using hp) with h | h
          · exact absurd ht.1 (not_lt.2 h)
          · exact absurd ht.2 (not_lt.2 h)
      · -- after the last cell
        rw [set_sn]
        set l := (c :: cs).getLast (List.cons_ne_nil _ _)
        refine ⟨isOpen_Ioi, isPreconnected_Ioi, ?_, fun t ht h0 => ?_⟩
        · have hl := cell_facts hE (hmem l (List.getLast_mem _))
          simp only [Gap.sample, Set.mem_Ioi]; push_cast
          rcases hl.2.2 with ⟨r, -, h1, -, h3⟩ | ⟨-, h2, -⟩
          · rw [h1, h3]; linarith
          · linarith
        · obtain ⟨d, hd, rfl⟩ := hz t h0
          exact absurd (le_last (cellRoot E) hpw (List.cons_ne_nil _ _) hd) (not_le.2 ht)
    · have hne : ∀ y ∈ c :: cs, t ≠ cellRoot E y := fun y hy h => ht (h ▸ (cell_facts hE (hmem y hy)).2.1)
      rcases cover_split (cellRoot E) c cs hpw t hne with h | h | ⟨p, hp, h1, h2⟩
      · exact ⟨⟨none, some c⟩, mem_gapsOf.2 (Or.inl rfl), by rw [set_ns]; exact h⟩
      · exact ⟨_, mem_gapsOf.2 (Or.inr (Or.inr rfl)), by rw [set_sn]; exact h⟩
      · exact ⟨⟨some p.1, some p.2⟩, mem_gapsOf.2 (Or.inr (Or.inl ⟨p, hp, rfl⟩)), by rw [set_ss]; exact ⟨h1, h2⟩⟩

/-- What `ac4Gaps` returning gaps gives on each of them: an open preconnected set containing the sample, of
separable fibres and free of zeros of `den`. -/
theorem ac4Gaps_gap {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) :
    IsOpen (g.set E) ∧ IsPreconnected (g.set E) ∧ ((g.sample : ℚ) : ℝ) ∈ g.set E ∧
      (∀ t ∈ g.set E, (fibreC inp.C t).Separable) ∧ ∀ t ∈ g.set E, polyFn inp.den t ≠ 0 := by
  unfold ac4Gaps at hw
  cases hD : checkSep inp.C w with
  | none => simp [hD] at hw
  | some D =>
    rw [hD] at hw
    change (if (D * inp.den == 0) = true then none else some (D * inp.den, gapsOf (isolate (D * inp.den)))) =
      some (E, gs) at hw
    split_ifs at hw with hE0
    cases hw
    have hE : D * inp.den ≠ 0 := fun h => by simp [h] at hE0
    obtain ⟨ho, hc, hs, hnz⟩ := (gaps_spec hE).1 g hg
    have hev : ∀ t ∈ g.set (D * inp.den), polyFn D t ≠ 0 ∧ polyFn inp.den t ≠ 0 := fun t ht => by
      have h := hnz t ht
      rw [toR, ← CPolynomial.ringEquiv_apply, map_mul, Polynomial.map_mul, Polynomial.eval_mul,
        CPolynomial.ringEquiv_apply, CPolynomial.ringEquiv_apply] at h
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩ <;> rw [polyFn_real] at h0 <;>
        exact h (by simp only [Complex.ofReal_eq_zero] at h0; simp [h0])
    exact ⟨ho, hc, hs, fun t ht => checkSep_sound hD (hev t ht).1, fun t ht => (hev t ht).2⟩

/-- **AC4-S (P1, P2, P6).** On each computed gap, through each root `c` of the fibre at the gap's sample point: a
branch continued along the gap, and for an `integral` answer holding in every realization, one antiderivative of
`gFn inp Y` on the whole gap, differing from the answer's formula by constants across `exclAlg` (AC-2a-P-S's
conclusion). -/
theorem interval_gap {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      let Z := exclAlg a Y (g.set E)
      (∀ x ∈ g.set E, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) Z ℓ →
          (∀ t ∈ g.set E \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
          ∀ t₁ ∈ g.set E \ Z, ∀ t₂ ∈ g.set E \ Z,
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨ho, hcn, hs, hsep, hden⟩ := ac4Gaps_gap hw hg
  obtain ⟨Y, hY, hYs⟩ := branch_along inp hv (g.set E) ho hcn hsep hs hc
  exact ⟨Y, hY, hYs, algAnti_along (g.set E) ho hcn hden a h hY⟩

/-- **AC4-E.** Continuous logarithms exist along every branch continued along a computed gap (non-vacuity of
AC4-S's `ℓ`). -/
theorem logs_exist_gap {inp : AlgInput} (a : AlgAntider2) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ∃ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ := by
  exact algLogs_exist_along (g.set E) (ac4Gaps_gap hw hg).1 a hY

/-- **AC4-N.** For a `notElementary` answer holding in every realization: on each computed gap, along any branch
continued along it, no function elementary on the gap is an antiderivative of `gFn inp Y`. -/
theorem notElementary_gap {inp : AlgInput}
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.notElementary : AlgResult2 inp).Holds R)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by
  obtain ⟨-, -, hs, -, hden⟩ := ac4Gaps_gap hw hg
  set s : ℝ := ((g.sample : ℚ) : ℝ)
  have hYB := curveBranch_of_along hY hs
  have hG := germ_holds hYB (.notElementary : AlgResult2 inp) h
  have hf : AnalyticAt ℂ (gFn inp Y) (s : ℂ) := gFn_analytic inp (hY s hs).1 (hden s hs)
  exact algC_notElementary_on hs hYB hG (gFn inp Y) hf (germ_gVal (hY s hs).1 hYB)

/-- **AC4-M.** The instances: milestone 3, milestone 4 and `integrateMC0` (C7a's three runs), `integral` and
`notElementary`. -/
theorem interval_gap_M3 {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h3 : Risch.AlgC.M3.integrateM3 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨Y, hY, hYs, -, F, hF, hℓ⟩ := interval_gap hv a (fun Ck L _ _ _ _ _ _ _ R => h3 ▸ Risch.AlgC.M3.completeOn_M3.sound inp Ck L R) hw hg hc
  exact ⟨Y, hY, hYs, F, hF, fun ℓ hl => (hℓ ℓ hl).2⟩

theorem interval_gap_M4 {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨Y, hY, hYs, -, F, hF, hℓ⟩ := interval_gap hv a (fun Ck L _ _ _ _ _ _ _ R => h4 ▸ Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R) hw hg hc
  exact ⟨Y, hY, hYs, F, hF, fun ℓ hl => (hℓ ℓ hl).2⟩

theorem interval_gap_MC0 {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h0 : Risch.GC.C6c.integrateMC0 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨Y, hY, hYs, -, F, hF, hℓ⟩ := interval_gap hv a (fun Ck L _ _ _ _ _ _ _ R => h0 ▸ Risch.GC.C6c.integrateMC0_sound inp Ck L R) hw hg hc
  exact ⟨Y, hY, hYs, F, hF, fun ℓ hl => (hℓ ℓ hl).2⟩

theorem notElementary_gap_runs {inp : AlgInput}
    (hr : Risch.AlgC.M3.integrateM3 inp = .notElementary ∨ Risch.AlgC.M4.P8.integrateM4 inp = .notElementary ∨
      Risch.GC.C6c.integrateMC0 inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by
  refine notElementary_gap (fun Ck L _ _ _ _ _ _ _ R => ?_) hw hg hY
  rcases hr with h | h | h
  · exact h ▸ Risch.AlgC.M3.completeOn_M3.sound inp Ck L R
  · exact h ▸ Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R
  · exact h ▸ Risch.GC.C6c.integrateMC0_sound inp Ck L R

/-- At a real point the fibre has real coefficients. -/
theorem fibreC_eval_conj (C : Curve) (t : ℝ) (y : ℂ) :
    (fibreC C t).eval (starRingEnd ℂ y) = starRingEnd ℂ ((fibreC C t).eval y) := by
  rw [eval_fibreC, eval_fibreC, map_add, map_sum, map_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, polyFn_real, Complex.conj_ofReal]

/-- On `yⁿ = T` the fibre is `yⁿ − T(z)`. -/
theorem fibreC_eval_superF {C : Curve} {T : PQ} (hT : Risch.G5.superF C = some T) (z y : ℂ) :
    (fibreC C z).eval y = y ^ C.n - polyFn T z := by
  rw [fibreC, Risch.G5.toPoly_of_superF C hT]
  simp [polyFn, Polynomial.eval_map]

/-- **AC4-R (P4).** A branch continued along a preconnected set of separable fibres that is real at one point is real
on the whole set (the curve has rational coefficients). -/
theorem branchAlong_real {C : Curve} {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hsep : ∀ t ∈ J, (fibreC C t).Separable) {Y : ℂ → ℂ} (hY : BranchAlong C J Y) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hre : (Y t₀).im = 0) : ∀ t ∈ J, (Y t).im = 0 := by
  have _hJo := hJo
  have hroot : ∀ s ∈ J, (fibreC C s).eval (Y s) = 0 := fun s hs => (hY s hs).2.self_of_nhds
  have hcont : ContinuousOn (fun s : ℝ => Y s) J := fun s hs =>
    ((hY s hs).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hu := rootOn_unique C hJc hsep hcont (Complex.continuous_conj.comp_continuousOn hcont) hroot
    (fun s hs => by simp only [Function.comp_apply]; rw [fibreC_eval_conj, hroot s hs, map_zero]) ht₀
    (by simp only [Function.comp_apply]; exact (Complex.conj_eq_iff_im.2 hre).symm)
  intro t ht
  exact Complex.conj_eq_iff_im.1 (hu t ht).symm

/-- **AC4-RX.** Through every real root at a point of the set, a real branch along it. -/
theorem real_branch_exists (inp : AlgInput) (hv : inp.C.Valid = true) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℝ}
    (hc : (fibreC inp.C t₀).IsRoot (c : ℂ)) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c ∧ ∀ t ∈ J, (Y t).im = 0 := by
  obtain ⟨Y, hY, hYt⟩ := branch_along inp hv J hJo hJc hsep ht₀ hc
  exact ⟨Y, hY, hYt, branchAlong_real hJo hJc hsep hY ht₀ (by rw [hYt]; simp)⟩

/-- **AC4-P (P4, form 3 at the input's level).** On `wⁿ = T`, along a preconnected open set where `T > 0`, the
positive real root `t ↦ T(t)^(1/n)` is a continued branch. (C7a's form 3 reads `y = w/Q`; that read-back is P3.) -/
theorem positive_root_along {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hpos : ∀ t ∈ J, 0 < (toR T).eval t) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ ∀ t ∈ J, Y t = (((toR T).eval t) ^ ((1 : ℝ) / inp.C.n) : ℝ) := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => ht.elim, fun t ht => ht.elim⟩
  have hn : 2 ≤ inp.C.n := Risch.G5.two_le_n_of_superF hT
  have hn0 : (inp.C.n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnr : (0 : ℝ) < inp.C.n := by exact_mod_cast (show 0 < inp.C.n by omega)
  have hreal : ∀ t : ℝ, polyFn T t = (((toR T).eval t : ℝ) : ℂ) := fun t => by rw [polyFn_real]; rfl
  have hTJ : ∀ t ∈ J, polyFn T t ≠ 0 := fun t ht => by rw [hreal]; exact_mod_cast (hpos t ht).ne'
  set c : ℂ := ((((toR T).eval t₀) ^ ((1 : ℝ) / inp.C.n) : ℝ) : ℂ) with hcdef
  have hc : c ^ inp.C.n = polyFn T t₀ := by
    rw [hreal, hcdef, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hpos t₀ ht₀).le,
      one_div_mul_cancel hnr.ne', Real.rpow_one]
  refine ⟨branchFn T inp.C.n t₀ c, fun t ht => ⟨branchFn_analytic hJc hTJ inp.C.n ht₀ c ht, ?_⟩, fun t ht => ?_⟩
  · filter_upwards [(polyFn_analytic T (t : ℂ)).continuousAt.eventually_ne (hTJ t ht)] with z hz
    rw [fibreC_eval_superF hT, sub_eq_zero]
    simp only [branchFn, mul_pow, ← Complex.exp_nat_mul]
    rw [mul_div_cancel₀ _ hn0, Complex.exp_log (div_ne_zero hz (hTJ t₀ ht₀)), hc]
    field_simp [hTJ t₀ ht₀]
  · have h0 := hpos t₀ ht₀
    have h1 := hpos t ht
    simp only [branchFn]
    rw [hreal, hreal, ← Complex.ofReal_div, ← Complex.ofReal_log (div_pos h1 h0).le, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_exp, hcdef, ← Complex.ofReal_mul]
    congr 1
    rw [div_eq_mul_one_div (Real.log _), ← Real.rpow_def_of_pos (div_pos h1 h0), ← Real.mul_rpow h0.le
      (div_pos h1 h0).le, mul_div_cancel₀ _ h0.ne']

end Risch.Analytic.AC4

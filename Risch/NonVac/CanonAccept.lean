import Risch.NonVac.CanonSteps

/-!
# ADR 0030 F7, R2: the canonical certificate is accepted (`canon_accepts`)

`canonCert e` (computed from `e` alone, rule 9c; a construction inside S7's proof, not a checker):
post-order; `log a` a generator; the first half-integer radical node `root 2 [k₁]`; every later
one `rootOf 0 1 [(2c − k₁)/2]`; integer `c`: `rw [c]`; every other node plain.

On an input routed `g0` with `n = 2` whose curve and source checks pass, the checker walks it in
three phases (no tower step yet; the step `log a`, no root; one square root), and every value is
the image of `hv`'s pair under `(A, B) ↦ (A, B·σ)`, `y = σ·r`, `σ = P^{(1−k₁)/2}` (review L-1).
-/

namespace Risch.NonVac

open Risch Risch.Build Risch.Route Risch.Hyp Risch.G0 Polynomial

/-! ## The canonical certificate -/

/-- A half-integer radical node over `a`: its exponent `c`. -/
def halfOf (a s : Expr) : Option ℚ :=
  match radNode? s with
  | some (c, a') => if a' = a ∧ c.den ≠ 1 then some c else none
  | none => none

/-- The canonical witness at position `p` (`fp`: the first half-integer node; `k₁ = 2c₁`). -/
def canonAnn (a : Expr) (sub : List Expr) (fp : Option ℕ) (k₁ : ℤ) (p : ℕ) : MAnn :=
  match sub.getD p .x with
  | .log b => if b = a then .gen else .plain
  | s@(.exp _) =>
    match radNode? s with
    | some (c, a') =>
      if a' ≠ a then .plain
      else if c.den = 1 then .rw [c.num]
      else if some p = fp then .root 2 [k₁]
      else .rootOf 0 1 [((2 * c).num - k₁) / 2]
    | none => .plain
  | _ => .plain

/-- **The canonical certificate** of an input in routes `hyp`/`hypB`/`hypK`'s class. Computed from
`e` (rule 9c). Not a checker: a construction inside S7's proof (`canon_accepts`). -/
def canonCert (e : Expr) : MCert :=
  match radicand e with
  | some (some (a, _)) =>
    let sub := e.subterms
    let fp := sub.findIdx? fun s => (halfOf a s).isSome
    let k₁ : ℤ := match sub.findSome? (halfOf a) with
      | some c => (2 * c).num
      | none => 0
    ⟨(List.range sub.length).map fun p => (p, canonAnn a sub fp k₁ p)⟩
  | _ => ⟨[]⟩

/-! ## The first half-integer node -/

theorem findIdx_findSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∃ x ∈ l, (f x).isSome) → ∃ (i : ℕ) (hi : i < l.length),
      l.findIdx? (fun s => (f s).isSome) = some i ∧ l.findSome? f = f l[i] ∧ (f l[i]).isSome ∧
      ∀ j (hj : j < i), f (l[j]'(by omega)) = none
  | [], h => by simp at h
  | x :: l, h => by
    by_cases hx : (f x).isSome
    · refine ⟨0, by simp, by simp [List.findIdx?_cons, hx], ?_, hx, fun j hj => absurd hj (by omega)⟩
      rw [List.findSome?_cons]
      rcases hfx : f x with _ | y
      · simp [hfx] at hx
      · simp [hfx]
    · have hx' : f x = none := by simpa using hx
      obtain ⟨y, hy, hfy⟩ := h
      have hyl : y ∈ l := by
        rcases List.mem_cons.mp hy with rfl | h'
        · exact absurd hfy hx
        · exact h'
      obtain ⟨i, hi, h1, h2, h3, h4⟩ := findIdx_findSome f l ⟨y, hyl, hfy⟩
      refine ⟨i + 1, by simp; omega, ?_, ?_, by simpa using h3, ?_⟩
      · rw [List.findIdx?_cons]; simp [hx, h1]
      · rw [List.findSome?_cons, hx']; simpa using h2
      · intro j hj
        rcases j with _ | j
        · simpa using hx'
        · simpa using h4 j (by omega)


/-! ## A node with a value: one step -/

section Normal

variable (a : Expr) (P : Lvl 0) {sub : List Expr}

/-- The value of a node, or `(0, 0)`. -/
def hvD (s : Expr) : Lvl 0 × Lvl 0 := (hv a P s).getD (0, 0)

theorem hvD_eq {s : Expr} {u : Lvl 0 × Lvl 0} (h : hv a P s = some u) : hvD a P s = u := by
  simp [hvD, h]

/-- **A node with a value, no root** (any level `n`, read through `φ`): one step. The children's
`y`-coordinates vanish (no half-integer atom below). -/
theorem p0_normal {n : ℕ} (T : Tower n) (φ : Lvl 0 →+* Lvl n) (hφx : φ (Lvl.x 0) = Lvl.x n)
    (ν : ℕ → Lvl n) {q : ℕ} {s : Expr} (hq : sub[q]? = some s) {u : Lvl 0 × Lvl 0}
    (hs : hv a P s = some u)
    (hzero : ∀ t ∈ s.allSub, ∀ c, radNode? t = some (c, a) → c.den = 1)
    (hne : ∀ b, s ≠ .exp b)
    (hchild : ∀ c ∈ s.children, posOf sub c < q ∧ ν (posOf sub c) = φ (hvD a P c).1)
    (hν : ν q = φ u.1) :
    mvisit sub (stv T 0 [] [] (fun i => cv (ν i)) q) q .plain =
      .ok (stv T 0 [] [] (fun i => cv (ν i)) (q + 1)) := by
  -- the children's values, with `y`-coordinate `0`
  have hz : ∀ c ∈ s.children, ∀ w, hv a P c = some w → w.2 = 0 := fun c hc w hw =>
    hv_snd_zero a P c (fun t ht => hzero t (Expr.allSub_trans ht (Expr.child_mem_allSub hc))) w hw
  cases s with
  | x => simp [hv] at hs; subst hs; exact p0_x T ν hq (by rw [hν, hφx])
  | rat r => simp [hv] at hs; subst hs; exact p0_rat T ν hq (by rw [hν, map_ratCast])
  | add b c =>
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨ub, hb, uc, hc, rfl⟩ := hs
    obtain ⟨hpb, hνb⟩ := hchild b (by simp [Expr.children])
    obtain ⟨hpc, hνc⟩ := hchild c (by simp [Expr.children])
    refine p0_add T ν hq hpb hpc ?_
    rw [hν, hνb, hνc, hvD_eq a P hb, hvD_eq a P hc, map_add]
  | mul b c =>
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨ub, hb, uc, hc, rfl⟩ := hs
    obtain ⟨hpb, hνb⟩ := hchild b (by simp [Expr.children])
    obtain ⟨hpc, hνc⟩ := hchild c (by simp [Expr.children])
    have hb0 := hz b (by simp [Expr.children]) ub hb
    refine p0_mul T ν hq hpb hpc ?_
    rw [hν, hνb, hνc, hvD_eq a P hb, hvD_eq a P hc, ← map_mul]
    simp [pmul, hb0]
  | neg b =>
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨ub, hb, rfl⟩ := hs
    obtain ⟨hpb, hνb⟩ := hchild b (by simp [Expr.children])
    refine p0_neg T ν hq hpb ?_
    rw [hν, hνb, hvD_eq a P hb, map_neg]
  | inv b =>
    simp only [hv, bind, Option.bind_eq_some_iff] at hs
    obtain ⟨ub, hb, hs⟩ := hs
    split_ifs at hs with hn
    simp only [pure, Option.some.injEq] at hs; subst hs
    obtain ⟨hpb, hνb⟩ := hchild b (by simp [Expr.children])
    have hb0 := hz b (by simp [Expr.children]) ub hb
    have h1 : ub.1 ≠ 0 := fun h => hn (by simp [pnrm, h, hb0])
    have hφ1 : φ ub.1 ≠ 0 := fun h => h1 (φ.injective (h.trans (map_zero φ).symm))
    refine p0_inv T ν hq hpb (by rw [hνb, hvD_eq a P hb]; exact hφ1) ?_
    rw [hν, hνb, hvD_eq a P hb, ← map_inv₀]
    congr 1
    simp only [pinv, pnrm, hb0]; field_simp; ring
  | zpow b k =>
    simp only [hv, bind, Option.bind_eq_some_iff] at hs
    obtain ⟨ub, hb, hs⟩ := hs
    obtain ⟨hpb, hνb⟩ := hchild b (by simp [Expr.children])
    have hb0 := hz b (by simp [Expr.children]) ub hb
    have hub : ub = (ub.1, 0) := by ext <;> simp [hb0]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk] at hs; simp only [pure, Option.some.injEq] at hs; subst hs
      refine p0_zpowNN T ν hq hpb hk ?_
      rw [hν, hνb, hvD_eq a P hb, hub, ppow_snd0, map_pow]
    · rw [if_neg hk] at hs
      split_ifs at hs with hn
      simp only [pure, Option.some.injEq] at hs; subst hs
      have h1 : ub.1 ≠ 0 := fun h => hn (by simp [pnrm, h, hb0])
      have hφ1 : φ ub.1 ≠ 0 := fun h => h1 (φ.injective (h.trans (map_zero φ).symm))
      refine p0_zpowNeg T ν hq hpb hk (by rw [hνb, hvD_eq a P hb]; exact hφ1) ?_
      rw [hν, hνb, hvD_eq a P hb, hub, pinv_snd0 P h1, ppow_snd0, map_pow, map_inv₀]
  | exp b => exact absurd rfl (hne b)
  | log b => simp [hv] at hs

/-- The encoding `A + B·y ↦ φA + φB·σ·r` (`y = σ·r`, review L-1). -/
def encP {n : ℕ} (φ : Lvl 0 →+* Lvl n) (σ : Lvl n) (u : Lvl 0 × Lvl 0) : Lvl n × Lvl n :=
  (φ u.1, φ u.2 * σ)

/-- **A node with a value, one root** (`r² = g`, `σ²g = φP`): one step. -/
theorem p1_normal {n : ℕ} (T : Tower n) (φ : Lvl 0 →+* Lvl n) (hφx : φ (Lvl.x 0) = Lvl.x n)
    (σ g : Lvl n) (hσ : σ ^ 2 * g = φ P) (roots : List (ℕ × List ℤ)) (μ : ℕ → Lvl n × Lvl n)
    {q : ℕ} {s : Expr} (hq : sub[q]? = some s) {u : Lvl 0 × Lvl 0} (hs : hv a P s = some u)
    (hne : ∀ b, s ≠ .exp b)
    (hchild : ∀ c ∈ s.children, posOf sub c < q ∧ μ (posOf sub c) = encP φ σ (hvD a P c))
    (hμ : μ q = encP φ σ u) :
    mvisit sub (stv T 1 [⟨2, g⟩] roots (fun i => pv (μ i).1 (μ i).2) q) q .plain =
      .ok (stv T 1 [⟨2, g⟩] roots (fun i => pv (μ i).1 (μ i).2) (q + 1)) := by
  cases s with
  | x => simp [hv] at hs; subst hs; exact p1_x T g roots μ hq (by rw [hμ]; simp [encP, hφx])
  | rat r => simp [hv] at hs; subst hs; exact p1_rat T g roots μ hq (by rw [hμ]; simp [encP])
  | add b c =>
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨ub, hb, uc, hc, rfl⟩ := hs
    obtain ⟨hpb, hμb⟩ := hchild b (by simp [Expr.children])
    obtain ⟨hpc, hμc⟩ := hchild c (by simp [Expr.children])
    refine p1_add T g roots μ hq hpb hpc ?_
    rw [hμ, hμb, hμc, hvD_eq a P hb, hvD_eq a P hc]
    simp only [encP, map_add]; ext <;> simp <;> ring
  | mul b c =>
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨ub, hb, uc, hc, rfl⟩ := hs
    obtain ⟨hpb, hμb⟩ := hchild b (by simp [Expr.children])
    obtain ⟨hpc, hμc⟩ := hchild c (by simp [Expr.children])
    refine p1_mul T g roots μ hq hpb hpc ?_
    rw [hμ, hμb, hμc, hvD_eq a P hb, hvD_eq a P hc]
    exact pmul_map P φ σ g hσ ub uc
  | neg b =>
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨ub, hb, rfl⟩ := hs
    obtain ⟨hpb, hμb⟩ := hchild b (by simp [Expr.children])
    refine p1_neg T g roots μ hq hpb ?_
    rw [hμ, hμb, hvD_eq a P hb]
    simp only [encP, map_neg]; ext <;> simp
  | inv b =>
    simp only [hv, bind, Option.bind_eq_some_iff] at hs
    obtain ⟨ub, hb, hs⟩ := hs
    split_ifs at hs with hn
    simp only [pure, Option.some.injEq] at hs; subst hs
    obtain ⟨hpb, hμb⟩ := hchild b (by simp [Expr.children])
    have hn' : pnrm g (μ (posOf sub b)) ≠ 0 := by
      rw [hμb, hvD_eq a P hb, encP, pnrm_map P φ σ g hσ ub]
      exact fun h => hn (φ.injective (h.trans (map_zero φ).symm))
    refine p1_inv T g roots μ hq hpb hn' ?_
    rw [hμ, hμb, hvD_eq a P hb]
    exact pinv_map P φ σ g hσ ub
  | zpow b k =>
    simp only [hv, bind, Option.bind_eq_some_iff] at hs
    obtain ⟨ub, hb, hs⟩ := hs
    obtain ⟨hpb, hμb⟩ := hchild b (by simp [Expr.children])
    by_cases hk : 0 ≤ k
    · rw [if_pos hk] at hs; simp only [pure, Option.some.injEq] at hs; subst hs
      refine p1_zpowNN T g roots μ hq hpb hk ?_
      rw [hμ, hμb, hvD_eq a P hb]
      exact ppow_map P φ σ g hσ ub _
    · rw [if_neg hk] at hs
      split_ifs at hs with hn
      simp only [pure, Option.some.injEq] at hs; subst hs
      have hn' : pnrm g (μ (posOf sub b)) ≠ 0 := by
        rw [hμb, hvD_eq a P hb, encP, pnrm_map P φ σ g hσ ub]
        exact fun h => hn (φ.injective (h.trans (map_zero φ).symm))
      refine p1_zpowNeg T g roots μ hq hpb hk hn' ?_
      rw [hμ, hμb, hvD_eq a P hb, encP, ppow_map P φ σ g hσ _ _, pinv_map P φ σ g hσ]
      rfl
  | exp b => exact absurd rfl (hne b)
  | log b => simp [hv] at hs

end Normal


/-! ## The setting: an input routed `g0` with `n = 2` whose source evaluates -/

/-- The routes' hypotheses, as `canon_accepts` uses them. -/
structure Setup (e a : Expr) (P : Lvl 0) : Prop where
  rad : radicand e = some (some (a, 2))
  free : ElFree a
  hPa : toLvl0 (some (Lvl.x 0)) (fun _ => none) a = some P
  hP : P ≠ 0
  hdeg : Tower.base.D P ≠ 0
  hvE : (hv a P e).isSome

namespace Setup

variable {e a : Expr} {P : Lvl 0} (S : Setup e a P)
include S

theorem ha : ∀ s ∈ a.allSub, (hv a P s).isSome := by
  intro s hs
  obtain ⟨w, hw⟩ := toLvl0_allSub a P S.hPa s hs
  have hf : ElFree s := fun t ht => S.free t (Expr.allSub_trans ht hs)
  rw [hv_of_toLvl0 a P s hf w hw]; rfl

theorem hv_a : hv a P a = some (P, 0) := hv_of_toLvl0 a P a S.free P S.hPa

theorem cls {s : Expr} (hs : s ∈ e.subterms) :
    (hv a P s).isSome ∨ s = .log a ∨ ∃ c, s = .mul (.rat c) (.log a) :=
  classify a P S.ha e S.hvE s (Expr.mem_subterms.mp hs)

theorem atom_of_hv {b : Expr} (h : (hv a P (.exp b)).isSome) :
    ∃ c, radNode? (.exp b) = some (c, a) := by
  revert h; simp only [hv]
  rcases hrn : radNode? (.exp b) with _ | ⟨c, a'⟩
  · simp
  · simp only; split_ifs with ha'
    · intro _; exact ⟨c, by rw [ha']⟩
    · simp

theorem exp_atom {b : Expr} (hs : Expr.exp b ∈ e.subterms) :
    ∃ c, radNode? (.exp b) = some (c, a) := by
  rcases S.cls hs with h | h | ⟨c, h⟩
  · exact S.atom_of_hv h
  · cases h
  · cases h

theorem log_eq {b : Expr} (hs : Expr.log b ∈ e.subterms) : b = a := by
  rcases S.cls hs with h | h | ⟨c, h⟩
  · simp [hv] at h
  · cases h; rfl
  · cases h

theorem half_den {s : Expr} {c : ℚ} {a' : Expr} (hs : s ∈ e.subterms)
    (hr : radNode? s = some (c, a')) (hc : c.den ≠ 1) : a' = a ∧ c.den = 2 := by
  obtain ⟨-, h2, -, -⟩ := radicand_spec S.rad
  obtain ⟨ha', hd⟩ := h2 s hs c a' hr hc
  refine ⟨ha', ?_⟩
  have h1 : c.den ≤ 2 := Nat.le_of_dvd (by norm_num) hd
  have h0 : 0 < c.den := c.den_pos
  omega

theorem half_ex : ∃ s ∈ e.subterms, (halfOf a s).isSome := by
  obtain ⟨-, -, -, s0, hs0, c0, hr0, hc0⟩ := radicand_spec S.rad
  exact ⟨s0, hs0, by simp [halfOf, hr0, hc0]⟩

theorem log_mem : Expr.log a ∈ e.subterms := log_mem_of_radicand S.rad

end Setup

/-! ## Positions -/

section Pos

variable {e : Expr}

theorem posOf_getElem {q : ℕ} (hq : q < e.subterms.length) :
    posOf e.subterms e.subterms[q] = q :=
  (Expr.nodup_subterms e).idxOf_getElem q hq

theorem mem_of_allSub {s t : Expr} (hs : s ∈ e.subterms) (ht : t ∈ s.allSub) : t ∈ e.subterms :=
  Expr.mem_subterms.mpr (Expr.allSub_trans ht (Expr.mem_subterms.mp hs))

theorem posOf_inj {s t : Expr} (hs : s ∈ e.subterms) (ht : t ∈ e.subterms)
    (h : posOf e.subterms s = posOf e.subterms t) : s = t := by
  have h1 := getElem?_posOf hs
  have h2 := getElem?_posOf ht
  rw [h] at h1; rw [h1] at h2; cases h2; rfl

/-- **A proper descendant comes earlier.** -/
theorem posOf_lt_of_allSub {s t : Expr} (hs : s ∈ e.subterms) (ht : t ∈ s.allSub) (hne : t ≠ s) :
    posOf e.subterms t < posOf e.subterms s :=
  lt_of_le_of_ne (posOf_le_of_allSub hs t ht) (fun h => hne (posOf_inj (mem_of_allSub hs ht) hs h))

theorem log_mem_atom (c : ℚ) (a : Expr) : Expr.log a ∈ (Expr.exp (.mul (.rat c) (.log a))).allSub := by
  simp [Expr.allSub, Expr.mem_allSub_self]

theorem log_mem_special (c : ℚ) (a : Expr) : Expr.log a ∈ (Expr.mul (.rat c) (.log a)).allSub := by
  simp [Expr.allSub, Expr.mem_allSub_self]

end Pos

/-! ## The one-step tower `ℚ(x)(log P)` -/

section Tower1

variable (P : Lvl 0) (hP : P ≠ 0)

/-- The tower `ℚ(x)(log P)`. -/
abbrev T1 : Tower 1 := Tower.base.snoc (.log P hP)

theorem vecOf_one (j : ℤ) (i : Fin 1) : vecOf [j] 1 i = j := by
  have : i = 0 := Subsingleton.elim _ _
  subst this; rfl

theorem combZ_T1 (j : ℤ) : combZ (vecOf [j] 1) (T1 P hP).theta = (j : Lvl 1) * Lvl.t 0 := by
  simp only [combZ, combQ, Fin.sum_univ_one, vecOf_one, Rat.cast_intCast]
  congr 1

theorem radProd_T1 (j : ℤ) : radProd (vecOf [j] 1) (T1 P hP).rad = Lvl.up P ^ j := by
  simp only [radProd, Fin.prod_univ_one, vecOf_one]
  congr 1

/-- `ℚ(x)(log P)` is regular when `P′ ≠ 0` (structure theorem at the base: `Fin 0`'s span is `0`). -/
theorem regular_T1 (hD : Tower.base.D P ≠ 0) : IsRegularTower (T1 P hP) := by
  refine (IsRegularTower.snoc_log_iff IsRegularTower.base hP).mpr fun v hv => ?_
  obtain ⟨r, hr⟩ := (logDeriv_isDeriv_iff Tower.base IsRegularTower.base P).mp ⟨v, hv⟩
  simp only [combQ, Finset.univ_eq_empty, Finset.sum_empty] at hr
  exact hD (by rwa [div_eq_zero_iff, or_iff_left hP] at hr)

theorem up_P_ne (h0 : P ≠ 0) : Lvl.up P ≠ 0 :=
  fun h => h0 ((Lvl.up (n := 0)).injective (h.trans (map_zero _).symm))

/-- `σ²·g = P` for `σ = P^{(1−k₁)/2}`, `g = P^{k₁}`, `k₁` odd. -/
theorem sigma_sq {k₁ : ℤ} (hk : k₁ % 2 = 1) :
    (Lvl.up P ^ ((1 - k₁) / 2)) ^ 2 * radProd (vecOf [k₁] 1) (T1 P hP).rad = Lvl.up P := by
  rw [radProd_T1, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (up_P_ne P hP)]
  have : (1 - k₁) / 2 * ((2 : ℕ) : ℤ) + k₁ = 1 := by omega
  rw [this, zpow_one]

end Tower1

theorem D_P_ne_zero {inp : HypInput} {c : HypCert} (h : checkCurve inp c = true) :
    Tower.base.D inp.P ≠ 0 := by
  intro h0
  have hc := h
  simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hPp, hdeg⟩, -⟩, -⟩, -⟩ := hc
  have h1 := toR0_D0_of_isPoly hPp
  rw [show D0 inp.P = Tower.base.D inp.P from rfl, h0, map_zero] at h1
  have h2 : derivative (numQ inp.P) = 0 :=
    RatFunc.algebraMap_injective ℚ (by rw [← h1, map_zero])
  have h3 := Polynomial.derivative_eq_zero.mp h2
  rw [pdeg_eq] at hdeg; omega


/-! ## Half-integers -/

/-- For `c.den = 2`: `2c` is the integer `c.num`, odd. -/
theorem two_mul_den_two {c : ℚ} (hc : c.den = 2) :
    (2 * c).num = c.num ∧ ((2 * c).num : ℚ) = 2 * c ∧ c.num % 2 = 1 := by
  have h1 : 2 * c = (c.num : ℚ) := by
    have := Rat.mul_den_eq_num c; rw [hc] at this; push_cast at this; linarith
  have hodd : Odd c.num := by
    have h := c.reduced; rw [hc] at h; exact Int.natAbs_odd.mp h.odd_of_right
  refine ⟨by rw [h1, Rat.num_intCast], by rw [h1, Rat.num_intCast], Int.odd_iff.mp hodd⟩

/-- For `c.den = 1`: `2c` is the integer `2·c.num`. -/
theorem two_mul_den_one {c : ℚ} (hc : c.den = 1) : (c * 2).num = 2 * c.num ∧ (c : ℚ) = c.num := by
  have hc' : (c.num : ℚ) = c := Rat.coe_int_num_of_den_eq_one hc
  refine ⟨?_, hc'.symm⟩
  have : c * 2 = ((2 * c.num : ℤ) : ℚ) := by push_cast; rw [hc']; ring
  rw [this, Rat.num_intCast]

theorem ypow_even (P : Lvl 0) {j : ℤ} (h : j % 2 = 0) : ypow P j = (P ^ (j / 2), 0) := by
  simp [ypow, h]

theorem ypow_odd (P : Lvl 0) {j : ℤ} (h : j % 2 = 1) : ypow P j = (0, P ^ (j / 2)) := by
  simp [ypow, show ¬ (j % 2 = 0) by omega]

/-! ## The values the walk keeps -/

/-- The nodes inside an atom: `log a` (the generator `t`) and `c·log a`. -/
def specV (a : Expr) : Expr → Option (Lvl 1)
  | .log b => if b = a then some (Lvl.t 0) else none
  | .mul (.rat c) (.log b) => if b = a then some ((c : Lvl 1) * Lvl.t 0) else none
  | _ => none

/-- **The value at a node**, at level 1 with one root: `(v, 0)` inside an atom, else `hv`'s pair
encoded with `y = σ·r`, `σ = P^{(1−k₁)/2}`. -/
def Mv (a : Expr) (P : Lvl 0) (k₁ : ℤ) (s : Expr) : Lvl 1 × Lvl 1 :=
  match specV a s with
  | some v => (v, 0)
  | none => encP (Lvl.up (n := 0)) (Lvl.up P ^ ((1 - k₁) / 2)) (hvD a P s)

theorem specV_none {a : Expr} {P : Lvl 0} {s : Expr} (h : (hv a P s).isSome) : specV a s = none := by
  unfold specV; split
  · simp [hv] at h
  · next c b => simp [hv] at h
  · rfl

theorem Mv_normal {a : Expr} {P : Lvl 0} (k₁ : ℤ) {s : Expr} (h : (hv a P s).isSome) :
    Mv a P k₁ s = encP (Lvl.up (n := 0)) (Lvl.up P ^ ((1 - k₁) / 2)) (hvD a P s) := by
  simp [Mv, specV_none h]

theorem Mv_log (a : Expr) (P : Lvl 0) (k₁ : ℤ) : Mv a P k₁ (.log a) = (Lvl.t 0, 0) := by
  simp [Mv, specV]

theorem Mv_special (a : Expr) (P : Lvl 0) (k₁ : ℤ) (c : ℚ) :
    Mv a P k₁ (.mul (.rat c) (.log a)) = ((c : Lvl 1) * Lvl.t 0, 0) := by
  simp [Mv, specV]

/-! ## The witnesses `canonAnn` gives -/

section Ann

variable {a : Expr} {sub : List Expr} {fp : Option ℕ} {k₁ : ℤ} {q : ℕ} {s : Expr}

theorem getD_of_getElem? (h : sub[q]? = some s) : sub.getD q .x = s := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ann_plain (h : sub[q]? = some s) (h1 : ∀ b, s ≠ .exp b) (h2 : ∀ b, s ≠ .log b) :
    canonAnn a sub fp k₁ q = .plain := by
  unfold canonAnn; rw [getD_of_getElem? h]
  cases s <;> simp_all

theorem ann_gen (h : sub[q]? = some (.log a)) : canonAnn a sub fp k₁ q = .gen := by
  unfold canonAnn; rw [getD_of_getElem? h]; simp

theorem ann_rw {c : ℚ} (h : sub[q]? = some (.exp (.mul (.rat c) (.log a)))) (hc : c.den = 1) :
    canonAnn a sub fp k₁ q = .rw [c.num] := by
  unfold canonAnn; rw [getD_of_getElem? h]; simp [radNode?, hc]

theorem ann_root {c : ℚ} (h : sub[q]? = some (.exp (.mul (.rat c) (.log a)))) (hc : c.den ≠ 1) :
    canonAnn a sub (some q) k₁ q = .root 2 [k₁] := by
  unfold canonAnn; rw [getD_of_getElem? h]; simp [radNode?, hc]

theorem ann_rootOf {c : ℚ} {f₁ : ℕ} (h : sub[q]? = some (.exp (.mul (.rat c) (.log a))))
    (hc : c.den ≠ 1) (hq : q ≠ f₁) :
    canonAnn a sub (some f₁) k₁ q = .rootOf 0 1 [((2 * c).num - k₁) / 2] := by
  unfold canonAnn; rw [getD_of_getElem? h]; simp [radNode?, hc, hq]

end Ann


/-! ## The walk -/

/-- **The fold over a segment** of positions, one step at a time. -/
theorem walk_range' (sub : List Expr) (st : ℕ → MSt) (ann : ℕ → MAnn) :
    ∀ (k start : ℕ), (∀ i, start ≤ i → i < start + k → mvisit sub (st i) i (ann i) = .ok (st (i + 1))) →
      ((List.range' start k).map fun p => (p, ann p)).foldlM (fun s pa => mvisit sub s pa.1 pa.2)
        (st start) = .ok (st (start + k))
  | 0, start, _ => by simp; rfl
  | k + 1, start, h => by
    rw [List.range'_succ, List.map_cons, List.foldlM_cons, h start le_rfl (by omega)]
    simp only [bind, Except.bind]
    rw [walk_range' sub st ann k (start + 1) (fun i h1 h2 => h i (by omega) (by omega))]
    congr 2; omega

/-- The first half-integer node: its position `f₁` and exponent `c₁`. -/
structure First (e a : Expr) (f₁ : ℕ) (c₁ : ℚ) : Prop where
  lt : f₁ < e.subterms.length
  get : e.subterms[f₁]? = some (.exp (.mul (.rat c₁) (.log a)))
  den : c₁.den = 2
  before : ∀ j (hj : j < e.subterms.length), j < f₁ → halfOf a e.subterms[j] = none

section Walk

variable {e a : Expr} {P : Lvl 0} (S : Setup e a P) {f₁ : ℕ} {c₁ : ℚ} (F : First e a f₁ c₁)

/-- Below a node at position `q`: `log a` only if `posOf (log a) ≤ q`. -/
theorem log_le {q : ℕ} (hqL : q < e.subterms.length)
    (h : Expr.log a ∈ e.subterms[q].allSub) : posOf e.subterms (.log a) ≤ q := by
  have := posOf_le_of_allSub (List.getElem_mem hqL) _ h
  rwa [posOf_getElem hqL] at this

include S in
/-- **Segment A**: the positions before `log a` (no tower step, no root). -/
theorem stepA {q : ℕ} (hqℓ : q < posOf e.subterms (.log a)) :
    mvisit e.subterms
      (stv Tower.base 0 [] [] (fun i => cv (hvD a P (e.subterms.getD i .x)).1) q) q
      (canonAnn a e.subterms (some f₁) (2 * c₁).num q) =
    .ok (stv Tower.base 0 [] [] (fun i => cv (hvD a P (e.subterms.getD i .x)).1) (q + 1)) := by
  have hℓL := posOf_lt_length S.log_mem
  have hqL : q < e.subterms.length := by omega
  set s := e.subterms[q] with hs_def
  have hq' : e.subterms[q]? = some s := List.getElem?_eq_getElem hqL
  have hs_mem : s ∈ e.subterms := List.getElem_mem hqL
  have hnolog : Expr.log a ∉ s.allSub := fun h => by have := log_le hqL h; omega
  have hvs : (hv a P s).isSome := by
    rcases S.cls hs_mem with h | h | ⟨c, h⟩
    · exact h
    · exact absurd (h ▸ Expr.mem_allSub_self _) hnolog
    · exact absurd (by rw [h]; exact log_mem_special c a) hnolog
  have hne : ∀ b, s ≠ .exp b := by
    intro b h
    obtain ⟨c, hc⟩ := S.exp_atom (h ▸ hs_mem)
    apply hnolog; rw [h, radNode?_eq hc]; exact log_mem_atom c a
  have hnl : ∀ b, s ≠ .log b := fun b h => by rw [h] at hvs; simp [hv] at hvs
  have hzero : ∀ t ∈ s.allSub, ∀ c, radNode? t = some (c, a) → c.den = 1 := by
    intro t ht c hr
    exact absurd (Expr.allSub_trans (by rw [radNode?_eq hr]; exact log_mem_atom c a) ht) hnolog
  rw [ann_plain hq' hne hnl]
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hvs
  refine p0_normal a P Tower.base (RingHom.id _) rfl _ hq' hu hzero hne ?_ ?_
  · intro c hc
    have hcm : c ∈ e.subterms := Expr.child_mem_subterms hs_mem hc
    refine ⟨posOf_child_lt hqL hc, ?_⟩
    simp only [getD_of_getElem? (getElem?_posOf hcm), RingHom.id_apply]
  · simp only [getD_of_getElem? hq', hvD_eq a P hu, RingHom.id_apply]

theorem hv_child {a : Expr} {P : Lvl 0} {s c : Expr} (h : (hv a P s).isSome) (hne : ∀ b, s ≠ .exp b)
    (hc : c ∈ s.children) : (hv a P c).isSome := by
  cases s with
  | x | rat _ => simp [Expr.children] at hc
  | add b d | mul b d =>
    simp only [Expr.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hb : hv a P b with _ | u
    · simp [hv, hb] at h
    · rcases hd : hv a P d with _ | w
      · simp [hv, hb, hd] at h
      · rcases hc with rfl | rfl <;> simp [hb, hd]
  | neg b | inv b | zpow b _ =>
    simp only [Expr.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    rcases hb : hv a P c with _ | u
    · simp [hv, hb] at h
    · rfl
  | exp b => exact absurd rfl (hne b)
  | log b => simp [hv] at h

include S in
/-- Before `log a`, every node has a value. -/
theorem normal_before {i : ℕ} (hi : i < posOf e.subterms (.log a)) :
    (hv a P (e.subterms.getD i .x)).isSome := by
  have hℓL := posOf_lt_length S.log_mem
  have hiL : i < e.subterms.length := by omega
  rw [getD_of_getElem? (List.getElem?_eq_getElem hiL)]
  have hs_mem := List.getElem_mem hiL
  have hnolog : Expr.log a ∉ e.subterms[i].allSub := fun h => by have := log_le hiL h; omega
  rcases S.cls hs_mem with h | h | ⟨c, h⟩
  · exact h
  · exact absurd (h ▸ Expr.mem_allSub_self _) hnolog
  · exact absurd (by rw [h]; exact log_mem_special c a) hnolog

include S in
/-- **The step `log a`** (a generator: the tower becomes `ℚ(x)(log P)`). -/
theorem stepGen :
    mvisit e.subterms
      (stv Tower.base 0 [] [] (fun i => cv (hvD a P (e.subterms.getD i .x)).1)
        (posOf e.subterms (.log a))) (posOf e.subterms (.log a))
      (canonAnn a e.subterms (some f₁) (2 * c₁).num (posOf e.subterms (.log a))) =
    .ok (stv (T1 P S.hP) 0 [] [] (fun i => cv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1)
      (posOf e.subterms (.log a) + 1)) := by
  have hq' := getElem?_posOf S.log_mem
  have hℓL := posOf_lt_length S.log_mem
  have hga : e.subterms[posOf e.subterms (.log a)] = .log a := (List.getElem?_eq_some_iff.mp hq').2
  rw [ann_gen hq']
  have ham : a ∈ e.subterms := Expr.child_mem_subterms S.log_mem (by simp [Expr.children])
  refine p0_gen Tower.base _ _ S.hP hq' (posOf_child_lt hℓL (by rw [hga]; simp [Expr.children]))
    ?_ ?_ ?_
  · simp only [getD_of_getElem? (getElem?_posOf ham), hvD_eq a P S.hv_a]
  · intro i hi
    rw [Mv_normal _ (normal_before S hi)]; rfl
  · rw [getD_of_getElem? hq', Mv_log]

include F in
/-- Before `f₁`, no half-integer atom over `a` is below. -/
theorem nohalf_below {q : ℕ} (hqL : q < e.subterms.length) (hq : q < f₁) :
    ∀ t ∈ e.subterms[q].allSub, ∀ c, radNode? t = some (c, a) → c.den = 1 := by
  intro t ht c hr
  by_contra hc
  have htm : t ∈ e.subterms := mem_of_allSub (List.getElem_mem hqL) ht
  have hle := posOf_le_of_allSub (List.getElem_mem hqL) t ht
  rw [posOf_getElem hqL] at hle
  have hpt := posOf_lt_length htm
  have h := F.before (posOf e.subterms t) hpt (by omega)
  have hg : e.subterms[posOf e.subterms t] = t := (List.getElem?_eq_some_iff.mp (getElem?_posOf htm)).2
  rw [hg] at h
  simp [halfOf, hr, hc] at h

theorem child_facts {q : ℕ} (hqL : q < e.subterms.length) {c : Expr}
    (hc : c ∈ e.subterms[q].children) :
    c ∈ e.subterms ∧ posOf e.subterms c < q ∧ e.subterms.getD (posOf e.subterms c) .x = c :=
  have hcm := Expr.child_mem_subterms (List.getElem_mem hqL) hc
  ⟨hcm, posOf_child_lt hqL hc, getD_of_getElem? (getElem?_posOf hcm)⟩

include S F in
/-- **Segment B**: between `log a` and `f₁` (level 1, no root). -/
theorem stepB {q : ℕ} (h1 : posOf e.subterms (.log a) < q) (h2 : q < f₁) :
    mvisit e.subterms
      (stv (T1 P S.hP) 0 [] [] (fun i => cv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1) q) q
      (canonAnn a e.subterms (some f₁) (2 * c₁).num q) =
    .ok (stv (T1 P S.hP) 0 [] [] (fun i => cv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1)
      (q + 1)) := by
  have hqL : q < e.subterms.length := by have := F.lt; omega
  set s := e.subterms[q] with hs_def
  have hq' : e.subterms[q]? = some s := List.getElem?_eq_getElem hqL
  have hs_mem : s ∈ e.subterms := List.getElem_mem hqL
  have hgq : e.subterms.getD q .x = s := getD_of_getElem? hq'
  have hzero := nohalf_below F hqL h2
  rcases S.cls hs_mem with hvs | hlog | ⟨c, hsp⟩
  · by_cases hex : ∃ b, s = .exp b
    · -- an integer atom: `rw [c]`
      obtain ⟨b, hb⟩ := hex
      obtain ⟨c, hc⟩ := S.exp_atom (hb ▸ hs_mem)
      have hse : s = .exp (.mul (.rat c) (.log a)) := by rw [hb, radNode?_eq hc]
      have hd : c.den = 1 := hzero s (Expr.mem_allSub_self _) c (by rw [hse]; rfl)
      have hq2 : e.subterms[q]? = some (.exp (.mul (.rat c) (.log a))) := hse ▸ hq'
      rw [ann_rw hq2 hd]
      have hcf := child_facts hqL (c := .mul (.rat c) (.log a)) (by rw [← hs_def, hse]; simp [Expr.children])
      obtain ⟨hdc, hd'⟩ := two_mul_den_one hd
      refine p0_rw (T1 P S.hP) _ hq2 hcf.2.1 rfl ?_ ?_
      · rw [hcf.2.2, Mv_special, combZ_T1, hd']; simp
      · rw [hgq, Mv_normal _ hvs, radProd_T1, hse]
        simp [encP, hvD, hv, radNode?, ypow, hdc, map_zpow₀]
    · push_neg at hex
      have hnl : ∀ b, s ≠ .log b := fun b h => by rw [h] at hvs; simp [hv] at hvs
      rw [ann_plain hq' hex hnl]
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hvs
      refine p0_normal a P (T1 P S.hP) (Lvl.up (n := 0)) rfl _ hq' hu hzero hex ?_ ?_
      · intro c hc
        obtain ⟨-, hlt, hg⟩ := child_facts hqL hc
        refine ⟨hlt, ?_⟩
        rw [hg, Mv_normal _ (hv_child hvs hex hc)]; rfl
      · rw [hgq, Mv_normal _ hvs, hvD_eq a P hu]; rfl
  · -- `log a` sits at its own position
    exfalso
    have : posOf e.subterms s = q := posOf_getElem hqL
    rw [hlog] at this; omega
  · -- `c·log a`: a product
    have hq2 : e.subterms[q]? = some (.mul (.rat c) (.log a)) := hsp ▸ hq'
    rw [ann_plain hq' (by intro b h; rw [hsp] at h; cases h) (by intro b h; rw [hsp] at h; cases h)]
    have hc1 := child_facts hqL (c := .rat c) (by rw [← hs_def, hsp]; simp [Expr.children])
    have hc2 := child_facts hqL (c := .log a) (by rw [← hs_def, hsp]; simp [Expr.children])
    refine p0_mul (T1 P S.hP) _ hq2 hc1.2.1 hc2.2.1 ?_
    rw [hgq, hsp, hc1.2.2, hc2.2.2, Mv_special, Mv_log, Mv_normal _ (by simp [hv])]
    simp [encP, hvD, hv]

include S F in
/-- Before `f₁`, every value has `r`-coordinate `0`. -/
theorem M_snd_before {i : ℕ} (hi : i < f₁) : (Mv a P (2 * c₁).num (e.subterms.getD i .x)).2 = 0 := by
  have hiL : i < e.subterms.length := by have := F.lt; omega
  rw [getD_of_getElem? (List.getElem?_eq_getElem hiL)]
  rcases S.cls (List.getElem_mem hiL) with hvs | hlog | ⟨c, hsp⟩
  · rw [Mv_normal _ hvs]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hvs
    have := hv_snd_zero a P _ (nohalf_below F hiL hi) u hu
    simp [encP, hvD_eq a P hu, this]
  · rw [hlog, Mv_log]
  · rw [hsp, Mv_special]

include S F in
/-- **The root** at `f₁`: `root 2 [k₁]`, `r² = P^{k₁}`. -/
theorem stepRoot :
    mvisit e.subterms
      (stv (T1 P S.hP) 0 [] [] (fun i => cv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1) f₁) f₁
      (canonAnn a e.subterms (some f₁) (2 * c₁).num f₁) =
    .ok (stv (T1 P S.hP) 1 [⟨2, radProd (vecOf [(2 * c₁).num] 1) (T1 P S.hP).rad⟩]
      [(2, [(2 * c₁).num])] (fun i => pv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1
        (Mv a P (2 * c₁).num (e.subterms.getD i .x)).2) (f₁ + 1)) := by
  have hden : c₁.den ≠ 1 := by rw [F.den]; decide
  rw [ann_root F.get hden]
  obtain ⟨hnum, hcast, hodd⟩ := two_mul_den_two F.den
  have hcf := child_facts F.lt (c := .mul (.rat c₁) (.log a))
    (by rw [(List.getElem?_eq_some_iff.mp F.get).2]; simp [Expr.children])
  refine p0_root (T1 P S.hP) _ _ F.get hcf.2.1 rfl ?_ ?_ ?_
  · rw [hcf.2.2, Mv_special, combZ_T1, hnum]
    have : ((c₁.num : ℤ) : Lvl 1) = 2 * (c₁ : Lvl 1) := by
      rw [← hnum, show (((2 * c₁).num : ℤ) : Lvl 1) = (((2 * c₁).num : ℚ) : Lvl 1) by simp, hcast]
      push_cast; ring
    rw [this]; ring
  · intro i hi
    ext
    · rfl
    · exact M_snd_before S F hi
  · rw [getD_of_getElem? F.get, Mv_normal _ (by simp [hv, radNode?])]
    have hk : (c₁ * 2).num % 2 = 1 := by rw [mul_comm, hnum]; exact hodd
    simp only [encP, hvD, hv, radNode?, if_true, Option.getD_some, ypow_odd P hk, map_zero,
      map_zpow₀]
    ext
    · rfl
    · simp only
      rw [← zpow_add₀ (up_P_ne P S.hP), mul_comm c₁ 2, hnum]
      have : c₁.num / 2 + (1 - c₁.num) / 2 = 0 := by omega
      rw [this, zpow_zero]

include S F in
theorem log_lt_first : posOf e.subterms (.log a) < f₁ := by
  have hm := List.getElem_mem F.lt
  have hg := (List.getElem?_eq_some_iff.mp F.get).2
  have := posOf_lt_of_allSub hm (by rw [hg]; exact log_mem_atom c₁ a) (by rw [hg]; simp)
  rwa [posOf_getElem F.lt] at this

include S F in
/-- **Segment C**: after `f₁` (one square root `r² = P^{k₁}`). -/
theorem stepC {q : ℕ} (h1 : f₁ < q) (h2 : q < e.subterms.length) :
    mvisit e.subterms
      (stv (T1 P S.hP) 1 [⟨2, radProd (vecOf [(2 * c₁).num] 1) (T1 P S.hP).rad⟩]
        [(2, [(2 * c₁).num])] (fun i => pv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1
          (Mv a P (2 * c₁).num (e.subterms.getD i .x)).2) q) q
      (canonAnn a e.subterms (some f₁) (2 * c₁).num q) =
    .ok (stv (T1 P S.hP) 1 [⟨2, radProd (vecOf [(2 * c₁).num] 1) (T1 P S.hP).rad⟩]
        [(2, [(2 * c₁).num])] (fun i => pv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1
          (Mv a P (2 * c₁).num (e.subterms.getD i .x)).2) (q + 1)) := by
  obtain ⟨hnum, hcast, hodd⟩ := two_mul_den_two F.den
  have hk1 : (2 * c₁).num % 2 = 1 := by rw [hnum]; exact hodd
  set s := e.subterms[q] with hs_def
  have hq' : e.subterms[q]? = some s := List.getElem?_eq_getElem h2
  have hs_mem : s ∈ e.subterms := List.getElem_mem h2
  have hgq : e.subterms.getD q .x = s := getD_of_getElem? hq'
  have hℓf := log_lt_first S F
  rcases S.cls hs_mem with hvs | hlog | ⟨c, hsp⟩
  · by_cases hex : ∃ b, s = .exp b
    · obtain ⟨b, hb⟩ := hex
      obtain ⟨c, hc⟩ := S.exp_atom (hb ▸ hs_mem)
      have hse : s = .exp (.mul (.rat c) (.log a)) := by rw [hb, radNode?_eq hc]
      have hq2 : e.subterms[q]? = some (.exp (.mul (.rat c) (.log a))) := hse ▸ hq'
      have hcf := child_facts h2 (c := .mul (.rat c) (.log a)) (by rw [← hs_def, hse]; simp [Expr.children])
      by_cases hd : c.den = 1
      · -- an integer atom: `rw [c]`
        rw [ann_rw hq2 hd]
        obtain ⟨hdc, hd'⟩ := two_mul_den_one hd
        refine p1_rw (T1 P S.hP) _ _ _ (c := (c : Lvl 1) * Lvl.t 0) hq2 hcf.2.1 rfl ?_ ?_ ?_
        · rw [hcf.2.2, Mv_special]
        · rw [combZ_T1, hd']; simp
        · rw [hgq, Mv_normal _ hvs, radProd_T1, hse]
          simp [encP, hvD, hv, radNode?, ypow, hdc, map_zpow₀]
      · -- a later half-integer atom: `rootOf 0 1 [(2c − k₁)/2]`
        rw [ann_rootOf hq2 hd (by omega)]
        have hd2 : c.den = 2 := (S.half_den hs_mem (by rw [hse]; rfl) hd).2
        obtain ⟨hm, hmc, hmo⟩ := two_mul_den_two hd2
        refine p1_rootOf (T1 P S.hP) _ _ _ (c := (c : Lvl 1) * Lvl.t 0) hq2 hcf.2.1 rfl ?_ ?_ ?_
        · rw [hcf.2.2, Mv_special]
        · rw [combZ_T1, combZ_T1]
          have e1 : (2 : Lvl 1) * (c : Lvl 1) = (((2 * c).num : ℤ) : Lvl 1) := by
            rw [show (((2 * c).num : ℤ) : Lvl 1) = (((2 * c).num : ℚ) : Lvl 1) by simp, hmc]
            push_cast; ring
          have hj : 2 * (((2 * c).num - (2 * c₁).num) / 2) = (2 * c).num - (2 * c₁).num := by
            rw [hm, hnum]; omega
          have e2 : (2 : Lvl 1) * ((((2 * c).num - (2 * c₁).num) / 2 : ℤ) : Lvl 1) =
              (((2 * c).num : ℤ) : Lvl 1) - (((2 * c₁).num : ℤ) : Lvl 1) := by
            have := congrArg (fun z : ℤ => (z : Lvl 1)) hj
            simpa using this
          linear_combination (Lvl.t 0) * e1 - (Lvl.t 0) * e2
        · rw [hgq, Mv_normal _ hvs, radProd_T1, hse]
          have hk : (c * 2).num % 2 = 1 := by rw [mul_comm, hm]; exact hmo
          simp only [encP, hvD, hv, radNode?, if_true, Option.getD_some, ypow_odd P hk, map_zero,
            map_zpow₀]
          ext
          · rfl
          · simp only
            rw [← zpow_add₀ (up_P_ne P S.hP), mul_comm c 2, hm, hnum]
            congr 1; omega
    · push_neg at hex
      have hnl : ∀ b, s ≠ .log b := fun b h => by rw [h] at hvs; simp [hv] at hvs
      rw [ann_plain hq' hex hnl]
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hvs
      refine p1_normal a P (T1 P S.hP) (Lvl.up (n := 0)) rfl _ _ (sigma_sq P S.hP hk1) _ _ hq' hu
        hex ?_ ?_
      · intro c hc
        obtain ⟨-, hlt, hg⟩ := child_facts h2 hc
        refine ⟨hlt, ?_⟩
        rw [hg, Mv_normal _ (hv_child hvs hex hc)]
      · rw [hgq, Mv_normal _ hvs, hvD_eq a P hu]
  · exfalso
    have : posOf e.subterms s = q := posOf_getElem h2
    rw [hlog] at this; omega
  · have hq2 : e.subterms[q]? = some (.mul (.rat c) (.log a)) := hsp ▸ hq'
    rw [ann_plain hq' (by intro b h; rw [hsp] at h; cases h) (by intro b h; rw [hsp] at h; cases h)]
    have hc1 := child_facts h2 (c := .rat c) (by rw [← hs_def, hsp]; simp [Expr.children])
    have hc2 := child_facts h2 (c := .log a) (by rw [← hs_def, hsp]; simp [Expr.children])
    refine p1_mul (T1 P S.hP) _ _ _ hq2 hc1.2.1 hc2.2.1 ?_
    rw [hgq, hsp, hc1.2.2, hc2.2.2, Mv_special, Mv_log, Mv_normal _ (by simp [hv])]
    simp [encP, hvD, hv, pmul]

theorem range'_split (s m n : ℕ) : List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
  rw [← List.range'_append]; simp

include S F in
/-- **The walk**: the canonical certificate's visits succeed, ending in the explicit one-root state
over `ℚ(x)(log P)`. -/
theorem canon_walk :
    mwalk e.subterms ((List.range e.subterms.length).map fun p =>
      (p, canonAnn a e.subterms (some f₁) (2 * c₁).num p)) =
    .ok (stv (T1 P S.hP) 1 [⟨2, radProd (vecOf [(2 * c₁).num] 1) (T1 P S.hP).rad⟩]
        [(2, [(2 * c₁).num])] (fun i => pv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1
          (Mv a P (2 * c₁).num (e.subterms.getD i .x)).2) e.subterms.length) := by
  have hℓf := log_lt_first S F
  have hfL := F.lt
  set L := e.subterms.length with hL
  set ℓ := posOf e.subterms (.log a) with hℓ
  set ann := canonAnn a e.subterms (some f₁) (2 * c₁).num with hann
  set stA := fun q => stv Tower.base 0 [] [] (fun i => cv (hvD a P (e.subterms.getD i .x)).1) q
  set stB := fun q => stv (T1 P S.hP) 0 [] []
    (fun i => cv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1) q
  set stC := fun q => stv (T1 P S.hP) 1 [⟨2, radProd (vecOf [(2 * c₁).num] 1) (T1 P S.hP).rad⟩]
    [(2, [(2 * c₁).num])] (fun i => pv (Mv a P (2 * c₁).num (e.subterms.getD i .x)).1
      (Mv a P (2 * c₁).num (e.subterms.getD i .x)).2) q
  have hsplit : List.range L = List.range' 0 ℓ ++ List.range' ℓ 1 ++
      List.range' (ℓ + 1) (f₁ - (ℓ + 1)) ++ List.range' f₁ 1 ++ List.range' (f₁ + 1) (L - (f₁ + 1)) := by
    rw [List.range_eq_range']
    have h1 : L = ℓ + (1 + ((f₁ - (ℓ + 1)) + (1 + (L - (f₁ + 1))))) := by omega
    conv_lhs => rw [h1]
    rw [range'_split, range'_split, range'_split, range'_split]
    have e1 : 0 + ℓ = ℓ := by omega
    have e2 : ℓ + 1 + (f₁ - (ℓ + 1)) = f₁ := by omega
    simp only [e1, List.append_assoc, e2]
  have hA := walk_range' e.subterms stA ann ℓ 0 (fun i _ hi => stepA S (by omega))
  have hB := walk_range' e.subterms stB ann (f₁ - (ℓ + 1)) (ℓ + 1)
    (fun i h1 h2 => stepB S F (by omega) (by omega))
  have hC := walk_range' e.subterms stC ann (L - (f₁ + 1)) (f₁ + 1)
    (fun i h1 h2 => stepC S F (by omega) (by omega))
  have hG := stepGen (f₁ := f₁) (c₁ := c₁) S
  have hR := stepRoot S F
  have e3 : ℓ + 1 + (f₁ - (ℓ + 1)) = f₁ := by omega
  have e4 : f₁ + 1 + (L - (f₁ + 1)) = L := by omega
  rw [e3] at hB; rw [e4] at hC; rw [zero_add] at hA
  unfold mwalk
  rw [hsplit]
  simp only [List.map_append, List.foldlM_append]
  have h0 : MSt.init = stA 0 := rfl
  rw [h0, hA]
  simp only [bind, Except.bind, List.range'_one, List.map_cons, List.map_nil, List.foldlM_cons,
    List.foldlM_nil]
  rw [hG]
  simp only [pure, Except.pure]
  rw [hB]
  simp only
  rw [hR]
  simp only
  rw [hC]

end Walk


/-! ## `canon_accepts` -/

/-- **The core of `canon_accepts` (ADR 0030 amendment S7d, stage N1).** What the walk needs of the
curve: the radicand's value is nonzero and not a constant. On the routes' class whose source check
passes, the canonical certificate is accepted. -/
theorem canon_accepts_of {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (hP : p.a ≠ 0) (hD : Tower.base.D p.a ≠ 0) (s : HypStored)
    (hs : checkSrcH (p.toHyp s) = true) : modelCheck e (canonCert e) = true := by
  have hdeg := hD
  -- the routed problem, route `g0`
  unfold toXY at hp
  rcases hr : radicand e with _ | _ | ⟨a, n⟩
  · simp [hr] at hp
  · simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp
    have := (assemble_step0 hp).1; rw [this] at hk; cases hk
  simp only [hr, bind, Option.bind_some] at hp
  split_ifs at hp with h1 h2 h3
  rotate_left
  · simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, -, hp⟩ := hp
    have := (assemble_step0 hp).1; rw [this] at hk; cases hk
  · simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, -, hp⟩ := hp
    have := (assemble_step0 hp).1; rw [this] at hk; cases hk
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨av, hav, hp⟩ := hp
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, -, f, hf, rfl⟩ := hp
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hf
  simp only at hn; subst hn
  -- the source's value
  have hs' := hs
  simp only [checkSrcH, XYProblem.toHyp] at hs'
  obtain ⟨u, hu⟩ : ∃ u, toH av f = some u := by
    revert hs'; rcases toH av f with _ | u <;> simp
  have hP' : av ≠ 0 := hP
  have hvE : hv a av e = some (u.a, u.b) := by
    refine hv_of_toH hP' ?_ e f u hf hu
    intro s' v hl
    rcases List.mem_append.mp (lookup_mem hl) with h | h
    · obtain ⟨t, -, c, hrn, hq⟩ := mem_radAtoms h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      exact .inl ⟨c, hrn, rfl⟩
    · obtain ⟨⟨t, l⟩, -, hq⟩ := List.mem_map.mp h
      exact .inr ⟨l, (Prod.mk.inj hq).2.symm⟩
  -- the setting
  have hfree : ElFree a := by
    intro t ht
    by_contra hx
    have hmem : t ∈ a.subterms.filter isExpLog :=
      List.mem_filter.mpr ⟨Expr.mem_subterms.mpr ht, by simpa using hx⟩
    rw [List.isEmpty_iff.mp h1] at hmem; simp at hmem
  have S : Setup e a av := ⟨hr, hfree, hav, hP', hdeg, by rw [hvE]; rfl⟩
  -- the first half-integer node
  obtain ⟨f₁, hf₁, hfp, hfs, hsome, hbefore⟩ := findIdx_findSome (halfOf a) e.subterms S.half_ex
  obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hsome
  have hrad₁ : ∃ a', radNode? e.subterms[f₁] = some (c₁, a') ∧ a' = a ∧ c₁.den ≠ 1 := by
    revert hc₁; unfold halfOf
    rcases radNode? e.subterms[f₁] with _ | ⟨c', a'⟩
    · simp
    · simp only; split_ifs with hh
      · intro h; cases h; exact ⟨a', rfl, hh.1, hh.2⟩
      · simp
  obtain ⟨a', hrn₁, ha', hden₁⟩ := hrad₁
  rw [ha'] at hrn₁
  have F : First e a f₁ c₁ :=
    ⟨hf₁, by rw [List.getElem?_eq_getElem hf₁, radNode?_eq hrn₁],
      (S.half_den (List.getElem_mem hf₁) hrn₁ hden₁).2, fun j hj hjf => hbefore j hjf⟩
  -- the certificate, and the check
  have hcert : canonCert e = ⟨(List.range e.subterms.length).map fun q =>
      (q, canonAnn a e.subterms (some f₁) (2 * c₁).num q)⟩ := by
    unfold canonCert; rw [hr]; simp only [hfp, hfs, hc₁]
  have hreg : regularB (T1 av hP') = true := (regularB_iff _).mpr (regular_T1 av hP' hdeg)
  unfold modelCheck modelCheckE
  simp only [hcert, canon_walk S F, bind, Except.bind, ne_eq, ite_false, hreg, Bool.not_true,
    Bool.false_eq_true, pure, Except.pure]
  simp [List.length_map, List.length_range]

/-- **The canonical certificate is accepted (ADR 0030 F7, stage R2)** on every input in the routes'
class whose source checks pass: route `g0`, `n = 2`, the curve checked, the source split into
`A + B·y` (`checkSrcH`). A corollary of `canon_accepts_of` (S7d). -/
theorem canon_accepts {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) {c : HypCert} (hc : checkCurve (p.toHyp s) c = true)
    (hs : checkSrcH (p.toHyp s) = true) : modelCheck e (canonCert e) = true := by
  have hP : p.a ≠ 0 := P_ne_zero hc
  have hD := D_P_ne_zero hc
  rw [show (p.toHyp s).P = p.a from rfl] at hD
  exact canon_accepts_of hp hk hn hP hD s hs

end Risch.NonVac

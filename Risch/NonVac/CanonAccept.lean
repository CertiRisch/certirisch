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

open Risch Risch.Build Risch.Route Risch.Hyp Risch.G0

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

end Risch.NonVac

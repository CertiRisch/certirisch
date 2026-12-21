import Risch.C7b.Defs

open Polynomial CompPoly
open scoped Differential
/-! ## Proof helpers (added for the proofs of S1, S2, S2c; not part of the signed definitions) -/

namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.G0

section Helpers

/-! ### S2c -/

theorem cube_real_aux (u : ℝ) (hu : u ≠ 0) :
    u * Real.exp ((-1 / 3 : ℝ) * Real.log (u ^ 2)) = (SignType.sign u : ℝ) * |u| ^ ((1 : ℝ) / 3) ∧
      (u * Real.exp ((-1 / 3 : ℝ) * Real.log (u ^ 2))) ^ 3 = u := by
  have ha : 0 < |u| := abs_pos.mpr hu
  have hl : Real.log (u ^ 2) = 2 * Real.log |u| := by
    rw [Real.log_pow, Real.log_abs]; push_cast; ring
  constructor
  · rw [Real.rpow_def_of_pos ha, hl]
    have hu' : u = (SignType.sign u : ℝ) * Real.exp (Real.log |u|) := by
      rw [Real.exp_log ha, sign_mul_abs]
    calc u * Real.exp ((-1 / 3 : ℝ) * (2 * Real.log |u|))
        = (SignType.sign u : ℝ) * Real.exp (Real.log |u|) * Real.exp ((-1 / 3 : ℝ) * (2 * Real.log |u|)) := by
          rw [← hu']
      _ = (SignType.sign u : ℝ) * Real.exp (Real.log |u| * (1 / 3)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hpos : 0 < u ^ 2 := by positivity
    rw [mul_pow, ← Real.exp_nat_mul]
    have : ((3 : ℕ) : ℝ) * ((-1 / 3 : ℝ) * Real.log (u ^ 2)) = -Real.log (u ^ 2) := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log hpos]
    field_simp

/-! ### `radBases`'s fold -/

def rbStep (cs : List Expr) (acc : List (Expr × ℕ)) (s : Expr) : List (Expr × ℕ) :=
  match radNode? s with
  | some (c, b) =>
    if c.den = 1 ∨ (cubeNode? cs c b).isSome then acc else
    if acc.any (·.1 == b) then acc.map fun p => if p.1 == b then (p.1, Nat.lcm p.2 c.den) else p
    else acc ++ [(b, c.den)]
  | none => acc

theorem radBases_eq (e : Expr) : radBases e = e.subterms.foldl (rbStep (cubeBases e)) [] := rfl

def rbDen (cs : List Expr) (b0 : Expr) (s : Expr) : Option ℕ :=
  match radNode? s with
  | some (c, b) => if b = b0 ∧ c.den ≠ 1 ∧ (cubeNode? cs c b).isNone then some c.den else none
  | none => none


theorem rbDen_eq_some {cs : List Expr} {b0 s : Expr} {d : ℕ} (h : rbDen cs b0 s = some d) :
    ∃ c, radNode? s = some (c, b0) ∧ c.den ≠ 1 ∧ (cubeNode? cs c b0).isNone ∧ d = c.den := by
  unfold rbDen at h
  split at h
  · next c b hr =>
    split_ifs at h with hc
    obtain ⟨rfl, h1, h2⟩ := hc
    cases h
    exact ⟨c, hr, h1, h2, rfl⟩
  · cases h

theorem filterMap_snoc_none {f : Expr → Option ℕ} {done : List Expr} {s : Expr} (h : f s = none) :
    (done ++ [s]).filterMap f = done.filterMap f := by
  simp [List.filterMap_append, h]

theorem filterMap_snoc_some {f : Expr → Option ℕ} {done : List Expr} {s : Expr} {d : ℕ} (h : f s = some d) :
    (done ++ [s]).filterMap f = done.filterMap f ++ [d] := by
  simp [List.filterMap_append, h]

/-- The invariant of `radBases`'s fold over the processed subterms. -/
structure RBInv (cs : List Expr) (done : List Expr) (acc : List (Expr × ℕ)) : Prop where
  nodup : (acc.map Prod.fst).Nodup
  val : ∀ q ∈ acc, q.2 = (done.filterMap (rbDen cs q.1)).foldl Nat.lcm 1
  two : ∀ q ∈ acc, 2 ≤ q.2
  cover : ∀ s ∈ done, ∀ c b, radNode? s = some (c, b) → c.den ≠ 1 → (cubeNode? cs c b).isNone →
    ∃ N, (b, N) ∈ acc

theorem rbInv_step (cs : List Expr) (done : List Expr) (acc : List (Expr × ℕ)) (s : Expr)
    (h : RBInv cs done acc) : RBInv cs (done ++ [s]) (rbStep cs acc s) := by
  obtain ⟨hnd, hval, htwo, hcov⟩ := h
  rcases hr : radNode? s with _ | ⟨c, b⟩
  · have hd : ∀ b0, rbDen cs b0 s = none := by intro b0; simp [rbDen, hr]
    have hstep : rbStep cs acc s = acc := by simp [rbStep, hr]
    rw [hstep]
    refine ⟨hnd, fun q hq => by rw [filterMap_snoc_none (hd _)]; exact hval q hq, htwo, ?_⟩
    intro t ht c' b' hr' h1 h2
    rcases List.mem_append.mp ht with ht | ht
    · exact hcov t ht c' b' hr' h1 h2
    · simp at ht; subst ht; rw [hr] at hr'; cases hr'
  · by_cases hskip : c.den = 1 ∨ (cubeNode? cs c b).isSome
    · have hd : ∀ b0, rbDen cs b0 s = none := by
        intro b0; simp only [rbDen, hr]
        rw [ite_eq_right]
        rintro ⟨-, h1, h2⟩
        rcases hskip with h | h
        · exact h1 h
        · rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h; cases h
      have hstep : rbStep cs acc s = acc := by simp only [rbStep, hr]; rw [ite_eq_left hskip]
      rw [hstep]
      refine ⟨hnd, fun q hq => by rw [filterMap_snoc_none (hd _)]; exact hval q hq, htwo, ?_⟩
      intro t ht c' b' hr' h1 h2
      rcases List.mem_append.mp ht with ht | ht
      · exact hcov t ht c' b' hr' h1 h2
      · simp at ht; subst ht; rw [hr] at hr'; cases hr'
        exfalso
        rcases hskip with h | h
        · exact h1 h
        · rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h; cases h
    · have hc1 : c.den ≠ 1 := fun h => hskip (Or.inl h)
      have hcn : (cubeNode? cs c b).isNone := by
        rcases h : cubeNode? cs c b with _ | j
        · rfl
        · exact absurd (Or.inr (by rw [h]; rfl)) hskip
      have hdb : rbDen cs b s = some c.den := by
        simp [rbDen, hr, hc1, hcn]
      have hdo : ∀ b0, b0 ≠ b → rbDen cs b0 s = none := by
        intro b0 hb0; simp only [rbDen, hr]; rw [ite_eq_right]; rintro ⟨h, -, -⟩; exact hb0 h.symm
      by_cases hany : acc.any (·.1 == b) = true
      · have hstep : rbStep cs acc s =
            acc.map fun p => if p.1 == b then (p.1, Nat.lcm p.2 c.den) else p := by
          simp only [rbStep, hr]; rw [ite_eq_right hskip, ite_eq_left hany]
        rw [hstep]
        set g : Expr × ℕ → Expr × ℕ := fun p => if p.1 == b then (p.1, Nat.lcm p.2 c.den) else p with hg
        have hgfst : Prod.fst ∘ g = Prod.fst := by
          funext p; simp only [hg, Function.comp]; split_ifs <;> rfl
        refine ⟨by rw [List.map_map, hgfst]; exact hnd, ?_, ?_, ?_⟩
        · intro q' hq'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
          by_cases hqb : q.1 = b
          · have : g q = (q.1, Nat.lcm q.2 c.den) := by simp [hg, hqb]
            rw [this]; simp only
            rw [hqb, filterMap_snoc_some hdb, List.foldl_append, ← hqb, ← hval q hq]
            simp
          · have : g q = q := by simp [hg, hqb]
            rw [this, filterMap_snoc_none (hdo _ hqb)]; exact hval q hq
        · intro q' hq'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
          by_cases hqb : q.1 = b
          · have : g q = (q.1, Nat.lcm q.2 c.den) := by simp [hg, hqb]
            rw [this]
            have h2 := htwo q hq
            exact le_trans h2 (Nat.le_of_dvd (Nat.lcm_pos (by omega) c.den_pos) (Nat.dvd_lcm_left _ _))
          · have : g q = q := by simp [hg, hqb]
            rw [this]; exact htwo q hq
        · have hkeep : ∀ b' N, (b', N) ∈ acc → ∃ N', (b', N') ∈ acc.map g := by
            intro b' N hm
            refine ⟨(g (b', N)).2, ?_⟩
            have : g (b', N) = (b', (g (b', N)).2) := by
              simp only [hg]; split_ifs <;> rfl
            rw [← this]; exact List.mem_map_of_mem hm
          intro t ht c' b' hr' h1 h2
          rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨N, hN⟩ := hcov t ht c' b' hr' h1 h2
            exact hkeep b' N hN
          · simp at ht; subst ht; rw [hr] at hr'; cases hr'
            obtain ⟨q, hq, hqb⟩ := List.any_eq_true.mp hany
            have hqb' := beq_iff_eq.mp hqb
            obtain ⟨q1, q2⟩ := q
            simp only at hqb'; subst hqb'
            exact hkeep _ _ hq
      · have hstep : rbStep cs acc s = acc ++ [(b, c.den)] := by
          simp only [rbStep, hr]; rw [ite_eq_right hskip, ite_eq_right hany]
        rw [hstep]
        have hnot : ∀ q ∈ acc, q.1 ≠ b := by
          intro q hq hqb; apply hany; exact List.any_eq_true.mpr ⟨q, hq, by simp [hqb]⟩
        have hempty : done.filterMap (rbDen cs b) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro t ht
          rcases hd : rbDen cs b t with _ | d
          · rfl
          · exfalso
            obtain ⟨c', hr', h1, h2, -⟩ := rbDen_eq_some hd
            obtain ⟨N, hN⟩ := hcov t ht c' b hr' h1 h2
            exact hnot _ hN rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp, ?_⟩
          intro a ha b' hb'
          simp at hb'; subst hb'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          exact hnot q hq
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · rw [filterMap_snoc_none (hdo _ (hnot q hq))]; exact hval q hq
          · simp at hq; subst hq
            simp only
            rw [filterMap_snoc_some hdb, hempty]; simp
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact htwo q hq
          · simp at hq; subst hq; have := c.den_pos; simp only; omega
        · intro t ht c' b' hr' h1 h2
          rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨N, hN⟩ := hcov t ht c' b' hr' h1 h2
            exact ⟨N, List.mem_append_left _ hN⟩
          · simp at ht; subst ht; rw [hr] at hr'; cases hr'
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩

theorem rbInv_fold (cs : List Expr) : ∀ (l done : List Expr) (acc : List (Expr × ℕ)),
    RBInv cs done acc → RBInv cs (done ++ l) (l.foldl (rbStep cs) acc)
  | [], done, acc, h => by simpa using h
  | s :: l, done, acc, h => by
    have := rbInv_fold cs l (done ++ [s]) _ (rbInv_step cs done acc s h)
    simpa using this

theorem radBases_inv (e : Expr) : RBInv (cubeBases e) e.subterms (radBases e) := by
  have := rbInv_fold (cubeBases e) e.subterms [] [] ⟨by simp, by simp, by simp, by simp⟩
  rw [radBases_eq]; simpa using this

theorem nodup_eraseDups_aux {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_eraseDups_aux _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem mem_cubeBases {e u : Expr} : u ∈ cubeBases e ↔ cbrtE u ∈ e.subterms := by
  unfold cubeBases
  rw [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    split at h
    · next u0 c u' =>
      split_ifs at h with hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      exact hs
    · cases h
  · intro h
    exact ⟨_, h, by simp [cbrtE]⟩

/-! ### `toXYm`'s output -/

def avF (q : Expr × ℕ) : Option (Lvl 0) :=
  (toLvl0 (some (Lvl.x 0)) (fun _ => none) q.1).bind fun a => if isConstQ a = true then none else some a

def bsM (e : Expr) : List (Expr × ℕ) := radBases e ++ (cubeBases e).map (fun u => (u, 3))

def atM (e : Expr) : List (Expr × MExpr) := atomsM e (radBases e) (trM [])

def envM (e : Expr) : List (Expr × MExpr) :=
  atM e ++ (stepNodesM e (atM e)).zipIdx.map (fun p => (p.1, MExpr.gen p.2))

def cubeL (e : Expr) : List Bool := List.replicate (radBases e).length false ++ (cubeBases e).map (fun _ => true)

theorem toXYm_some {e : Expr} {p : XYMProblem} (hp : toXYm e = some p) :
    2 ≤ (bsM e).length ∧ ∃ avs steps f, (bsM e).mapM avF = some avs ∧
      (stepNodesM e (atM e)).mapM (srcStepM (envM e)) = some steps ∧ trM (envM e) e = some f ∧
      p = { bases := (bsM e).map (·.1), cube := cubeL e, n := (bsM e).map (·.2), a := avs,
            src := ⟨steps, f⟩ } := by
  unfold toXYm at hp
  dsimp only at hp
  split_ifs at hp with h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨avs, h1, steps, h2, f, h3, rfl⟩ := hp
  exact ⟨by simp only [bsM]; omega, avs, steps, f, h1, h2, h3, rfl⟩


theorem bsM_length (e : Expr) : (bsM e).length = (radBases e).length + (cubeBases e).length := by
  simp [bsM]

theorem bsM_plain {e : Expr} {i : ℕ} (hi : i < (radBases e).length) :
    (bsM e)[i]? = (radBases e)[i]? ∧ (cubeL e).getD i false = false := by
  constructor
  · simp [bsM, List.getElem?_append_left hi]
  · rw [cubeL, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
    simp [hi]

theorem bsM_cube {e : Expr} {j : ℕ} (hj : j < (cubeBases e).length) :
    (bsM e)[(radBases e).length + j]? = some ((cubeBases e)[j], 3) ∧
      (cubeL e).getD ((radBases e).length + j) false = true := by
  constructor
  · rw [bsM, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; simp [hj]
  · rw [cubeL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_replicate,
      Nat.add_sub_cancel_left]; simp [hj]

theorem foldl_lcm_dvd : ∀ (l : List ℕ) (N0 : ℕ), N0 ∣ l.foldl Nat.lcm N0 ∧ ∀ d ∈ l, d ∣ l.foldl Nat.lcm N0
  | [], N0 => by simp
  | d :: l, N0 => by
    obtain ⟨h1, h2⟩ := foldl_lcm_dvd l (Nat.lcm N0 d)
    simp only [List.foldl_cons]
    refine ⟨(Nat.dvd_lcm_left _ _).trans h1, ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact (Nat.dvd_lcm_right _ _).trans h1
    · exact h2 d' hd'

theorem foldl_lcm_inv_mem (B : AddSubgroup ℚ) : ∀ (l : List ℕ) (N0 : ℕ), (∀ d ∈ l, 0 < d ∧ ((d : ℚ))⁻¹ ∈ B) →
    0 < N0 → ((N0 : ℚ))⁻¹ ∈ B → 0 < l.foldl Nat.lcm N0 ∧ (((l.foldl Nat.lcm N0 : ℕ) : ℚ))⁻¹ ∈ B
  | [], N0, _, h0, h1 => ⟨h0, h1⟩
  | d :: l, N0, hl, h0, h1 => by
    obtain ⟨hd, hdB⟩ := hl d (by simp)
    exact foldl_lcm_inv_mem B l _ (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')) (Nat.lcm_pos h0 hd)
      (inv_lcm_mem B h0 hd h1 hdB)

theorem toLvl0_free (xv : Option (Lvl 0)) : ∀ (b : Expr) (v : Lvl 0),
    toLvl0 xv (fun _ => none) b = some v → ∀ s ∈ b.subterms, isExpLog s = false := by
  intro b
  induction b with
  | x => intro v _ s hs; rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs; rfl
  | rat q => intro v _ s hs; rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs; rfl
  | add a b iha ihb =>
    intro v h s hs
    simp only [toLvl0, Option.orElse, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨va, ha, vb, hb, -⟩ := h
    rcases Expr.mem_subterms_add.mp hs with rfl | hs | hs
    · rfl
    · exact iha va ha s hs
    · exact ihb vb hb s hs
  | mul a b iha ihb =>
    intro v h s hs
    simp only [toLvl0, Option.orElse, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨va, ha, vb, hb, -⟩ := h
    rcases Expr.mem_subterms_mul.mp hs with rfl | hs | hs
    · rfl
    · exact iha va ha s hs
    · exact ihb vb hb s hs
  | neg a iha =>
    intro v h s hs
    simp only [toLvl0, Option.orElse, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨va, ha, -⟩ := h
    rcases (Expr.mem_subterms_unary (f := fun z => .neg z) (by rfl)).mp hs with rfl | hs
    · rfl
    · exact iha va ha s hs
  | inv a iha =>
    intro v h s hs
    simp only [toLvl0, Option.orElse, bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, -⟩ := h
    rcases (Expr.mem_subterms_unary (f := fun z => .inv z) (by rfl)).mp hs with rfl | hs
    · rfl
    · exact iha va ha s hs
  | zpow a k iha =>
    intro v h s hs
    simp only [toLvl0, Option.orElse, bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, -⟩ := h
    rcases (Expr.mem_subterms_unary (f := fun z => .zpow z k) (by rfl)).mp hs with rfl | hs
    · rfl
    · exact iha va ha s hs
  | exp a _ => intro v h; simp [toLvl0] at h
  | log a _ => intro v h; simp [toLvl0] at h

theorem avF_some {q : Expr × ℕ} {v : Lvl 0} (h : avF q = some v) :
    toLvl0 (some (Lvl.x 0)) (fun _ => none) q.1 = some v ∧ isConstQ v = false := by
  unfold avF at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  split_ifs at h with hc
  cases h
  exact ⟨hw, by simpa using hc⟩

theorem nodup_zip_left {α β : Type} {l₁ : List α} {l₂ : List β} (h : l₁.Nodup) (hl : l₁.length ≤ l₂.length) :
    (l₁.zip l₂).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [List.map_fst_zip hl]; exact h

theorem toXYm_groups_aux {e : Expr} {p : XYMProblem} (hp : toXYm e = some p) :
    (List.zip p.bases p.cube).Nodup ∧ p.cube.length = p.bases.length ∧ p.n.length = p.bases.length ∧
    p.a.length = p.bases.length ∧ 2 ≤ p.bases.length ∧
    (∀ i (hi : i < p.bases.length),
      (p.cube.getD i false = true → p.n.getD i 0 = 3 ∧ cbrtE p.bases[i] ∈ e.subterms) ∧
      (p.cube.getD i false = false →
        p.n.getD i 0 = ((e.subterms.filterMap fun s => match radNode? s with
          | some (c, b) =>
            if b = p.bases[i] ∧ c.den ≠ 1 ∧ (cubeNode? (cubeBases e) c b).isNone then some c.den else none
          | none => none).foldl Nat.lcm 1)) ∧
      2 ≤ p.n.getD i 0 ∧
      (p.bases[i].subterms.any isExpLog) = false ∧
      toLvl0 (some (Lvl.x 0)) (fun _ => none) p.bases[i] = some (p.a.getD i 0) ∧
      isConstQ (p.a.getD i 0) = false) ∧
    (∀ s ∈ e.subterms, ∀ c b, radNode? s = some (c, b) → c.den ≠ 1 → (cubeNode? (cubeBases e) c b).isNone →
      ∃ i < p.bases.length, p.bases[i]? = some b ∧ p.cube.getD i false = false) ∧
    (∀ u, cbrtE u ∈ e.subterms → ∃ i < p.bases.length, p.bases[i]? = some u ∧ p.cube.getD i false = true) := by
  obtain ⟨h2, avs, steps, f, havs, -, -, rfl⟩ := toXYm_some hp
  have inv := radBases_inv e
  obtain ⟨hlen, hget⟩ := mapM_getElem? avF _ _ havs
  have hcl : (cubeL e).length = (bsM e).length := by simp [cubeL, bsM]
  refine ⟨?_, by simp [hcl], by simp, by simp [hlen], by simpa using h2, ?_, ?_, ?_⟩
  · -- distinct (base, kind) pairs
    have hb : (bsM e).map (·.1) = (radBases e).map Prod.fst ++ cubeBases e := by
      simp [bsM, Function.comp_def]
    simp only
    rw [hb, cubeL, List.zip_append (by simp)]
    rw [List.nodup_append]
    refine ⟨nodup_zip_left inv.nodup (by simp), nodup_zip_left (nodup_eraseDups_aux _) (by simp), ?_⟩
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h3 heq
    have := (List.of_mem_zip h1).2
    have := (List.of_mem_zip h3).2
    simp at *
    cases heq
    simp_all
  · intro i hi
    simp only [List.length_map] at hi
    have hq : (bsM e)[i]? = some (bsM e)[i] := List.getElem?_eq_getElem hi
    have hbi : ((bsM e).map (·.1))[i] = (bsM e)[i].1 := List.getElem_map _
    have hni : ((bsM e).map (·.2)).getD i 0 = (bsM e)[i].2 := by
      simp [List.getD_eq_getElem?_getD, hq]
    have hai := hget i
    rw [hq] at hai
    simp only [Option.bind_some] at hai
    rcases hv : avF (bsM e)[i] with _ | v
    · rw [hv] at hai; simp at hai; omega
    rw [hv] at hai
    have hav : avs.getD i 0 = v := by simp [List.getD_eq_getElem?_getD, hai]
    obtain ⟨htl, hnc⟩ := avF_some hv
    simp only
    rw [hbi, hni, hav]
    have hfree : ((bsM e)[i].1.subterms.any isExpLog) = false := by
      rw [List.any_eq_false]; intro s hs; simp [toLvl0_free _ _ _ htl s hs]
    rcases lt_or_ge i (radBases e).length with hk | hk
    · obtain ⟨hq1, hc⟩ := bsM_plain hk
      rw [hq, List.getElem?_eq_getElem hk] at hq1
      simp only [Option.some.injEq] at hq1
      have hmem : (bsM e)[i] ∈ radBases e := by rw [hq1]; exact List.getElem_mem hk
      refine ⟨fun h => (by rw [hc] at h; cases h), fun _ => inv.val _ hmem, inv.two _ hmem, hfree, htl, hnc⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hj : j < (cubeBases e).length := by rw [bsM_length] at hi; omega
      obtain ⟨hq1, hc⟩ := bsM_cube hj
      rw [hq] at hq1
      simp only [Option.some.injEq] at hq1
      refine ⟨?_, ?_, ?_, hfree, htl, hnc⟩
      · intro _
        rw [hq1]
        exact ⟨rfl, mem_cubeBases.mp (List.getElem_mem hj)⟩
      · intro h; rw [hc] at h; cases h
      · rw [hq1]; simp
  · intro s hs c b hr h1 h2
    obtain ⟨N, hN⟩ := inv.cover s hs c b hr h1 h2
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hN
    obtain ⟨hq1, hc⟩ := bsM_plain hi
    refine ⟨i, by simp [bsM_length]; omega, ?_, hc⟩
    rw [List.getElem?_map, hq1, List.getElem?_eq_getElem hi, hi']; rfl
  · intro u hu
    obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem (mem_cubeBases.mpr hu)
    obtain ⟨hq1, hc⟩ := bsM_cube hj
    refine ⟨(radBases e).length + j, by simp [bsM_length]; omega, ?_, hc⟩
    rw [List.getElem?_map, hq1, hj']; rfl


/-! ### S2: source expressions -/

theorem lookupM_mem {env : List (Expr × MExpr)} {s : Expr} {v : MExpr}
    (h : env.lookup s = some v) : (s, v) ∈ env := by
  induction env with
  | nil => simp [List.lookup] at h
  | cons p env ih =>
    obtain ⟨a, b⟩ := p
    by_cases hs : s = a
    · subst hs; simp [List.lookup] at h; subst h; simp
    · have : (s == a) = false := by simpa using hs
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

section SemM

variable {L : Type} [Field L] [Differential L]

omit [Differential L] in
theorem zpowM_eval (x : L) (r θ : ℕ → L) (v : MExpr) (k : ℤ) :
    (zpowM v k).eval x r θ = v.eval x r θ ^ k := by
  unfold zpowM
  split_ifs with hk
  · simp only [MExpr.eval]
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · simp only [MExpr.eval]
    rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

omit [Differential L] in
theorem zpowM_def {x : L} {r θ : ℕ → L} {v : MExpr} (hv : MDef x r θ v) (k : ℤ)
    (h0 : k < 0 → v.eval x r θ ≠ 0) : MDef x r θ (zpowM v k) := by
  unfold zpowM
  split_ifs with hk
  · exact hv
  · exact ⟨hv, by simp only [MExpr.eval]; exact pow_ne_zero _ (h0 (by omega))⟩

theorem trM_eval (S : ExpLog L) (X : L) (r θ : ℕ → L) (env : List (Expr × MExpr))
    (henv : ∀ p ∈ env, p.2.eval X r θ = p.1.eval S X) :
    ∀ (e : Expr) (v : MExpr), trM env e = some v → v.eval X r θ = e.eval S X := by
  intro e
  induction e with
  | x => intro v h; unfold trM at h; split at h
         · next w hw => cases h; exact henv _ (lookupM_mem hw)
         · cases h; rfl
  | rat q => intro v h; unfold trM at h; split at h
             · next w hw => cases h; exact henv _ (lookupM_mem hw)
             · cases h; rfl
  | add a b iha ihb =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      simp only [MExpr.eval, Expr.eval, iha va ha, ihb vb hb]
  | mul a b iha ihb =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      simp only [MExpr.eval, Expr.eval, iha va ha, ihb vb hb]
  | neg a iha =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      simp only [MExpr.eval, Expr.eval, iha va ha]
  | inv a iha =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      simp only [MExpr.eval, Expr.eval, iha va ha]
  | zpow a k iha =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      rw [zpowM_eval, iha va ha]; rfl
  | exp a _ =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · cases h
  | log a _ =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · cases h

theorem trM_def (S : ExpLog L) (X : L) (r θ : ℕ → L) (env : List (Expr × MExpr))
    (henv : ∀ p ∈ env, p.2.eval X r θ = p.1.eval S X) (hd : ∀ p ∈ env, MDef X r θ p.2) :
    ∀ (e : Expr), e.Defined S X → ∀ v : MExpr, trM env e = some v → MDef X r θ v := by
  intro e
  induction e with
  | x => intro _ v h; unfold trM at h; split at h
         · next w hw => cases h; exact hd _ (lookupM_mem hw)
         · cases h; trivial
  | rat q => intro _ v h; unfold trM at h; split at h
             · next w hw => cases h; exact hd _ (lookupM_mem hw)
             · cases h; trivial
  | add a b iha ihb =>
    intro hde v h; unfold trM at h; split at h
    · next w hw => cases h; exact hd _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      exact ⟨iha hde.1 va ha, ihb hde.2 vb hb⟩
  | mul a b iha ihb =>
    intro hde v h; unfold trM at h; split at h
    · next w hw => cases h; exact hd _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      exact ⟨iha hde.1 va ha, ihb hde.2 vb hb⟩
  | neg a iha =>
    intro hde v h; unfold trM at h; split at h
    · next w hw => cases h; exact hd _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      exact iha hde va ha
  | inv a iha =>
    intro hde v h; unfold trM at h; split at h
    · next w hw => cases h; exact hd _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      exact ⟨iha hde.1 va ha, by rw [trM_eval S X r θ env henv a va ha]; exact hde.2⟩
  | zpow a k iha =>
    intro hde v h; unfold trM at h; split at h
    · next w hw => cases h; exact hd _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      exact zpowM_def (iha hde.1 va ha) k fun hk => by
        rw [trM_eval S X r θ env henv a va ha]; exact hde.2 hk
  | exp a _ =>
    intro _ v h; unfold trM at h; split at h
    · next w hw => cases h; exact hd _ (lookupM_mem hw)
    · cases h
  | log a _ =>
    intro _ v h; unfold trM at h; split at h
    · next w hw => cases h; exact hd _ (lookupM_mem hw)
    · cases h

omit [Differential L] in
theorem trM_mem (X : L) (r θ : ℕ → L) (env : List (Expr × MExpr)) (K : Subfield L) (hX : X ∈ K)
    (henv : ∀ p ∈ env, p.2.eval X r θ ∈ K) :
    ∀ (e : Expr) (v : MExpr), trM env e = some v → v.eval X r θ ∈ K := by
  intro e
  induction e with
  | x => intro v h; unfold trM at h; split at h
         · next w hw => cases h; exact henv _ (lookupM_mem hw)
         · cases h; exact hX
  | rat q => intro v h; unfold trM at h; split at h
             · next w hw => cases h; exact henv _ (lookupM_mem hw)
             · cases h; exact SubfieldClass.ratCast_mem K q
  | add a b iha ihb =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      exact K.add_mem (iha va ha) (ihb vb hb)
  | mul a b iha ihb =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      exact K.mul_mem (iha va ha) (ihb vb hb)
  | neg a iha =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      exact K.neg_mem (iha va ha)
  | inv a iha =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      exact K.inv_mem (iha va ha)
  | zpow a k iha =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      rw [zpowM_eval]; exact K.zpow_mem (iha va ha) k
  | exp a _ =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · cases h
  | log a _ =>
    intro v h; unfold trM at h; split at h
    · next w hw => cases h; exact henv _ (lookupM_mem hw)
    · cases h

end SemM

theorem trM_nil_free : ∀ (b : Expr) (v : MExpr), trM [] b = some v → ∀ s ∈ b.subterms, isExpLog s = false := by
  intro b
  induction b with
  | x => intro v _ s hs; rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs; rfl
  | rat q => intro v _ s hs; rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs; rfl
  | add a b iha ihb =>
    intro v h s hs; unfold trM at h; split at h
    · next w hw => simp [List.lookup] at hw
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, -⟩ := h
      rcases Expr.mem_subterms_add.mp hs with rfl | hs | hs
      · rfl
      · exact iha va ha s hs
      · exact ihb vb hb s hs
  | mul a b iha ihb =>
    intro v h s hs; unfold trM at h; split at h
    · next w hw => simp [List.lookup] at hw
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, -⟩ := h
      rcases Expr.mem_subterms_mul.mp hs with rfl | hs | hs
      · rfl
      · exact iha va ha s hs
      · exact ihb vb hb s hs
  | neg a iha =>
    intro v h s hs; unfold trM at h; split at h
    · next w hw => simp [List.lookup] at hw
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, -⟩ := h
      rcases (Expr.mem_subterms_unary (f := fun z => .neg z) (by rfl)).mp hs with rfl | hs
      · rfl
      · exact iha va ha s hs
  | inv a iha =>
    intro v h s hs; unfold trM at h; split at h
    · next w hw => simp [List.lookup] at hw
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, -⟩ := h
      rcases (Expr.mem_subterms_unary (f := fun z => .inv z) (by rfl)).mp hs with rfl | hs
      · rfl
      · exact iha va ha s hs
  | zpow a k iha =>
    intro v h s hs; unfold trM at h; split at h
    · next w hw => simp [List.lookup] at hw
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, -⟩ := h
      rcases (Expr.mem_subterms_unary (f := fun z => .zpow z k) (by rfl)).mp hs with rfl | hs
      · rfl
      · exact iha va ha s hs
  | exp a _ =>
    intro v h; unfold trM at h; split at h
    · next w hw => simp [List.lookup] at hw
    · cases h
  | log a _ =>
    intro v h; unfold trM at h; split at h
    · next w hw => simp [List.lookup] at hw
    · cases h

/-! ### S2: the atoms and the steps (combinatorial) -/

theorem cubeNode_some {cs : List Expr} {c : ℚ} {b : Expr} {j : ℕ} (h : cubeNode? cs c b = some j) :
    ∃ u, b = .zpow u 2 ∧ (3 * c).den = 1 ∧ ∃ hj : j < cs.length, cs[j] = u := by
  unfold cubeNode? at h
  split at h
  · next u =>
    split_ifs at h with hc
    obtain ⟨hj, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    exact ⟨u, rfl, hc, hj, by simpa using h1⟩
  · cases h

theorem mem_atomsM {e : Expr} {bs : List (Expr × ℕ)} {tr₀ : Expr → Option MExpr} {q : Expr × MExpr}
    (hq : q ∈ atomsM e bs tr₀) : ∃ s ∈ e.subterms, ∃ c b, radNode? s = some (c, b) ∧ q.1 = s ∧
      ((∃ j u', cubeNode? (cubeBases e) c b = some j ∧ tr₀ ((cubeBases e).getD j .x) = some u' ∧
          q.2 = zpowM (.mul (.r (bs.length + j)) (.inv u')) (-(3 * c)).num) ∨
       (cubeNode? (cubeBases e) c b = none ∧ ∃ i, bs.findIdx? (·.1 == b) = some i ∧
          q.2 = zpowM (.r i) (c * (bs.getD i (b, 1)).2).num) ∨
       (cubeNode? (cubeBases e) c b = none ∧ c.den = 1 ∧
          ∃ v, tr₀ b = some v ∧ q.2 = zpowM v c.num)) := by
  unfold atomsM at hq
  obtain ⟨s, hs, hq⟩ := List.mem_filterMap.mp hq
  rcases hr : radNode? s with _ | ⟨c, b⟩
  · simp [hr] at hq
  · simp only [hr] at hq
    refine ⟨s, hs, c, b, hr, ?_⟩
    rcases hcn : cubeNode? (cubeBases e) c b with _ | j
    · simp only [hcn] at hq
      rcases hf : bs.findIdx? (·.1 == b) with _ | i
      · simp only [hf] at hq
        split_ifs at hq with hc
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hq
        exact ⟨rfl, Or.inr (Or.inr ⟨rfl, hc, v, hv, rfl⟩)⟩
      · simp only [hf, Option.some.injEq] at hq
        subst hq; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, i, hf, rfl⟩)⟩
    · simp only [hcn] at hq
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hq
      exact ⟨rfl, Or.inl ⟨j, u', rfl, hu', rfl⟩⟩

theorem findIdx_fst {bs : List (Expr × ℕ)} {b : Expr} {i : ℕ} (h : bs.findIdx? (·.1 == b) = some i) :
    ∃ hi : i < bs.length, bs[i].1 = b ∧ bs.getD i (b, 1) = bs[i] := by
  obtain ⟨hi, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨hi, by simpa using h1, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩

theorem atom_shape {e : Expr} (hfree : ∀ q ∈ radBases e, ∀ s ∈ q.1.subterms, isExpLog s = false)
    {q : Expr × MExpr} (hq : q ∈ atM e) :
    q.1 ∈ e.subterms ∧ ∃ c b, radNode? q.1 = some (c, b) ∧ ∀ s ∈ b.subterms, isExpLog s = false := by
  obtain ⟨s, hs, c, b, hr, hq1, hcase⟩ := mem_atomsM hq
  rw [hq1]
  refine ⟨hs, c, b, hr, ?_⟩
  rcases hcase with ⟨j, u', hcn, hu', -⟩ | ⟨-, i, hf, -⟩ | ⟨-, -, v, hv, -⟩
  · obtain ⟨u, rfl, -, hj, hju⟩ := cubeNode_some hcn
    have hgd : (cubeBases e).getD j .x = u := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hju]
    rw [hgd] at hu'
    intro s' hs'
    rcases (Expr.mem_subterms_unary (f := fun z => .zpow z 2) (by rfl)).mp hs' with rfl | hs'
    · rfl
    · exact trM_nil_free u u' hu' s' hs'
  · obtain ⟨hi, h1, -⟩ := findIdx_fst hf
    rw [← h1]; exact hfree _ (List.getElem_mem hi)
  · exact trM_nil_free b v hv

theorem nodeBases_mem {e b : Expr} (hb : b ∈ nodeBases e) :
    Expr.log b ∈ e.subterms := by
  unfold nodeBases at hb
  rw [List.mem_eraseDups, List.mem_filterMap] at hb
  obtain ⟨s, hs, h⟩ := hb
  obtain ⟨⟨c, b'⟩, hr, hb'⟩ := Option.map_eq_some_iff.mp h
  simp only at hb'; subst hb'
  refine ExprSub.mem_trans hs ?_
  rw [radNode?_eq hr, Expr.mem_subterms]; simp [Expr.allSub]

theorem mem_nodeBases {e s b : Expr} {c : ℚ} (hs : s ∈ e.subterms) (hr : radNode? s = some (c, b)) :
    b ∈ nodeBases e := by
  unfold nodeBases
  rw [List.mem_eraseDups, List.mem_filterMap]
  exact ⟨s, hs, by simp [hr]⟩

theorem stepNodesM_sub {e : Expr} {atoms : List (Expr × MExpr)} {s : Expr} (hs : s ∈ stepNodesM e atoms) :
    s ∈ e.subterms := by
  unfold stepNodesM at hs
  rcases List.mem_append.mp hs with h | h
  · exact List.mem_of_mem_filter h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter h)
    exact nodeBases_mem hl

theorem mem_append_filter_not {ss l : List Expr} {z : Expr} (hx : z ∈ l) :
    z ∈ ss ++ l.filter (fun y => !ss.contains y) := by
  by_cases h : z ∈ ss
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simp [h]⟩)

theorem log_mem_stepNodesM {e : Expr} {atoms : List (Expr × MExpr)} {b : Expr} (hb : b ∈ nodeBases e) :
    Expr.log b ∈ stepNodesM e atoms := by
  unfold stepNodesM
  exact mem_append_filter_not (List.mem_map_of_mem hb)

theorem explog_cover {e : Expr} (hfree : ∀ q ∈ radBases e, ∀ s ∈ q.1.subterms, isExpLog s = false) :
    ∀ s ∈ e.subterms, isExpLog s = true →
      ((atM e).lookup s).isSome = true ∨ s ∈ stepNodesM e (atM e) := by
  intro s hs hel
  by_cases hA : ((atM e).lookup s).isSome = true
  · exact Or.inl hA
  · right
    rcases visible_or_inside (fun s => ((atM e).lookup s).isSome) e s hs with hv | ⟨t, ht, htA, c, hc, hsc⟩
    · unfold stepNodesM
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨hs, by simp [hel, hA, hv]⟩)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp htA
      obtain ⟨-, c0, b, hr, hbfree⟩ := atom_shape hfree (lookupM_mem hv)
      simp only at hr
      have hbn := mem_nodeBases ht hr
      rw [radNode?_eq hr] at hc
      simp [Expr.children] at hc; subst hc
      rcases Expr.mem_subterms_mul.mp hsc with rfl | hs' | hs'
      · simp [isExpLog] at hel
      · rw [Expr.mem_subterms] at hs'; simp [Expr.allSub] at hs'; subst hs'; simp [isExpLog] at hel
      · rcases (Expr.mem_subterms_unary (f := fun z => .log z) (by rfl)).mp hs' with rfl | hs'
        · exact log_mem_stepNodesM hbn
        · rw [hbfree s hs'] at hel; cases hel


/-! ### S2: values -/

section Sem

variable {L : Type} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L)

omit [CharZero L] in
theorem defined_of_mem {e s : Expr} (hdef : e.Defined S X) (hs : s ∈ e.subterms) : s.Defined S X :=
  (Expr.defined_iff S X s).mpr fun _t ht => localOK_of_mem hdef (ExprSub.mem_trans hs ht)

theorem sub_of_cbrt {e u : Expr} (h : cbrtE u ∈ e.subterms) :
    u ∈ e.subterms ∧ Expr.log (.zpow u 2) ∈ e.subterms ∧
    Expr.exp (.mul (.rat (-1 / 3)) (.log (.zpow u 2))) ∈ e.subterms := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ExprSub.mem_trans h ?_ <;> rw [Expr.mem_subterms] <;>
    simp [cbrtE, Expr.allSub, ExprSub.self_mem]

theorem cube_facts {e u : Expr} (hdef : e.Defined S X) (h : cbrtE u ∈ e.subterms) :
    u ∈ e.subterms ∧ u.eval S X ≠ 0 ∧ ((-1 / 3 : ℚ) : L) * S.Lg (u.eval S X ^ 2) ∈ S.A ∧
    u.eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg (u.eval S X ^ 2)) ≠ 0 ∧
    (u.eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg (u.eval S X ^ 2))) ^ 3 = u.eval S X ∧
    u.eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg (u.eval S X ^ 2)) ∈ subField S X e := by
  obtain ⟨hu, hl, hx⟩ := sub_of_cbrt h
  have hP : u.eval S X ^ 2 ∈ S.P := by
    have := localOK_of_mem hdef hl
    simpa [Expr.LocalOK, Expr.eval] using this
  have hA : ((-1 / 3 : ℚ) : L) * S.Lg (u.eval S X ^ 2) ∈ S.A := by
    have := localOK_of_mem hdef hx
    simpa [Expr.LocalOK, Expr.eval] using this
  have hu0 : u.eval S X ≠ 0 := fun h0 => S.P_ne_zero _ hP (by rw [h0]; ring)
  have hE0 : S.E (((-1 / 3 : ℚ) : L) * S.Lg (u.eval S X ^ 2)) ≠ 0 := S.P_ne_zero _ (S.E_mem _ hA)
  refine ⟨hu, hu0, hA, mul_ne_zero hu0 hE0, ?_, ?_⟩
  · have hn := S.E_neg_mul (S.Lg_mem _ hP)
    rw [S.E_Lg _ hP] at hn
    have h3 := E_zsmul S hA 3
    have hc : ((3 : ℤ) : L) * (((-1 / 3 : ℚ) : L) * S.Lg (u.eval S X ^ 2)) = -S.Lg (u.eval S X ^ 2) := by
      push_cast; ring
    rw [hc, eq_inv_of_mul_eq_one_left hn, zpow_ofNat] at h3
    rw [mul_pow, ← h3]
    field_simp
  · have := subterm_mem_subField S X h
    simpa [cbrtE, Expr.eval] using this

theorem cube_node {u : L} {c : ℚ} (hA : ((-1 / 3 : ℚ) : L) * S.Lg (u ^ 2) ∈ S.A) (hc : (3 * c).den = 1) :
    S.E ((c : L) * S.Lg (u ^ 2)) = S.E (((-1 / 3 : ℚ) : L) * S.Lg (u ^ 2)) ^ (-(3 * c)).num := by
  rw [← E_zsmul S hA]
  congr 1
  have h1 : (((-(3 * c)).num : ℤ) : ℚ) = -(3 * c) :=
    Rat.coe_int_num_of_den_eq_one (by rw [Rat.neg_den]; exact hc)
  have h2 : (((-(3 * c)).num : ℤ) : L) = -(3 * (c : L)) := by
    have := congrArg (fun q : ℚ => (q : L)) h1
    push_cast at this; exact this
  rw [h2]; push_cast; ring

theorem plain_val {b : L} {N : ℕ} (hN : 0 < N) (hbP : b ∈ S.P)
    (hA : (((N : ℚ)⁻¹ : ℚ) : L) * S.Lg b ∈ S.A) :
    S.E ((((N : ℚ)⁻¹ : ℚ) : L) * S.Lg b) ≠ 0 ∧ S.E ((((N : ℚ)⁻¹ : ℚ) : L) * S.Lg b) ^ N = b ∧
    ∀ c : ℚ, c.den ∣ N → S.E ((c : L) * S.Lg b) = S.E ((((N : ℚ)⁻¹ : ℚ) : L) * S.Lg b) ^ (c * N).num := by
  have hnL : (N : L) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨S.P_ne_zero _ (S.E_mem _ hA), ?_, ?_⟩
  · rw [← zpow_natCast, ← E_zsmul S hA]
    have : (((N : ℤ)) : L) * ((((N : ℚ)⁻¹ : ℚ) : L) * S.Lg b) = S.Lg b := by
      push_cast; field_simp
    rw [this]; exact S.E_Lg _ hbP
  · intro c hdvd
    rw [← E_zsmul S hA]
    congr 1
    have hnum := num_mul_of_den_dvd hdvd
    have : (((c * N).num : ℤ) : L) = (c : L) * N := by
      have := congrArg (fun r : ℚ => (r : L)) hnum
      push_cast at this; exact this
    rw [this]; push_cast; field_simp

theorem plain_facts {e : Expr} {q : Expr × ℕ} (hdef : e.Defined S X) (hq : q ∈ radBases e) :
    2 ≤ q.2 ∧ q.1 ∈ e.subterms ∧ q.1.eval S X ∈ S.P ∧
    (((q.2 : ℚ)⁻¹ : ℚ) : L) * S.Lg (q.1.eval S X) ∈ S.A ∧
    S.E ((((q.2 : ℚ)⁻¹ : ℚ) : L) * S.Lg (q.1.eval S X)) ∈ subField S X e ∧
    ∀ t ∈ e.subterms, ∀ c, radNode? t = some (c, q.1) → (cubeNode? (cubeBases e) c q.1).isNone →
      c.den ∣ q.2 := by
  have inv := radBases_inv e
  have hval : q.2 = (e.subterms.filterMap (rbDen (cubeBases e) q.1)).foldl Nat.lcm 1 := inv.val _ hq
  have h2 : 2 ≤ q.2 := inv.two _ hq
  obtain ⟨b, N⟩ := q
  simp only at hval h2 ⊢
  set D := e.subterms.filterMap (rbDen (cubeBases e) b) with hD
  have hne : D ≠ [] := by intro h0; rw [h0] at hval; simp at hval; omega
  obtain ⟨d0, hd0⟩ := List.exists_mem_of_ne_nil D hne
  obtain ⟨s0, hs0, hsd⟩ := List.mem_filterMap.mp hd0
  obtain ⟨c0, hr0, -, -, -⟩ := rbDen_eq_some hsd
  have hlog : Expr.log b ∈ e.subterms := by
    refine ExprSub.mem_trans hs0 ?_; rw [radNode?_eq hr0, Expr.mem_subterms]; simp [Expr.allSub]
  have hb : b ∈ e.subterms :=
    ExprSub.mem_trans hlog (by rw [Expr.mem_subterms]; simp [Expr.allSub, ExprSub.self_mem])
  have hbP : b.eval S X ∈ S.P := localOK_of_mem hdef hlog
  set ℓ := S.Lg (b.eval S X) with hℓ
  have hℓA : ℓ ∈ S.A := S.Lg_mem _ hbP
  have hnodeA : ∀ t ∈ e.subterms, ∀ c, radNode? t = some (c, b) → (c : L) * ℓ ∈ S.A := by
    intro t ht c hr
    have hok := localOK_of_mem hdef ht
    rw [radNode?_eq hr] at hok
    simpa [Expr.LocalOK, Expr.eval] using hok
  have hBez : ∀ B : AddSubgroup ℚ, (1 : ℚ) ∈ B →
      (∀ t ∈ e.subterms, ∀ c, radNode? t = some (c, b) → c ∈ B) → ((N : ℚ))⁻¹ ∈ B := by
    intro B h1 hB
    rw [hval]
    refine (foldl_lcm_inv_mem B D 1 ?_ one_pos (by simpa using h1)).2
    intro d hd
    obtain ⟨t, ht, htd⟩ := List.mem_filterMap.mp hd
    obtain ⟨c, hr, -, -, rfl⟩ := rbDen_eq_some htd
    exact ⟨c.den_pos, inv_den_mem B (hB t ht c hr) h1⟩
  refine ⟨h2, hb, hbP, ?_, ?_, ?_⟩
  · have := hBez (ratSub S ℓ) ((mem_ratSub S).mpr (by simpa using hℓA))
      (fun t ht c hr => (mem_ratSub S).mpr (hnodeA t ht c hr))
    exact (mem_ratSub S).mp this
  · have hmem := hBez (expSub S ℓ (subField S X e)) ?_ ?_
    · exact ((mem_expSub S).mp hmem).2
    · refine (mem_expSub S).mpr ⟨by simpa using hℓA, ?_⟩
      simp only [Rat.cast_one, one_mul]
      rw [S.E_Lg _ hbP]; exact subterm_mem_subField S X hb
    · intro t ht c hr
      refine (mem_expSub S).mpr ⟨hnodeA t ht c hr, ?_⟩
      have := subterm_mem_subField S X ht
      rw [radNode?_eq hr] at this
      simpa [Expr.eval] using this
  · intro t ht c hr hcn
    by_cases h1 : c.den = 1
    · rw [h1]; exact one_dvd _
    · rw [hval]
      apply (foldl_lcm_dvd D 1).2
      exact List.mem_filterMap.mpr ⟨t, ht, by simp [rbDen, hr, h1, hcn]⟩

theorem atom_spec {e : Expr} (hdef : e.Defined S X) (r θ : ℕ → L)
    (hrp : ∀ i (hi : i < (radBases e).length),
      r i = S.E (((((radBases e)[i].2 : ℚ)⁻¹ : ℚ) : L) * S.Lg ((radBases e)[i].1.eval S X)))
    (hrc : ∀ j (hj : j < (cubeBases e).length), r ((radBases e).length + j) =
      (cubeBases e)[j].eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg ((cubeBases e)[j].eval S X ^ 2)))
    {q : Expr × MExpr} (hq : q ∈ atM e) :
    q.2.eval X r θ = q.1.eval S X ∧ MDef X r θ q.2 ∧
    (∀ K : Subfield L, X ∈ K → (∀ i < (bsM e).length, r i ∈ K) → q.2.eval X r θ ∈ K) := by
  obtain ⟨s, hs, c, b, hr, hq1, hcase⟩ := mem_atomsM hq
  have hlog : Expr.log b ∈ e.subterms := by
    refine ExprSub.mem_trans hs ?_; rw [radNode?_eq hr, Expr.mem_subterms]; simp [Expr.allSub]
  have hb : b ∈ e.subterms :=
    ExprSub.mem_trans hlog (by rw [Expr.mem_subterms]; simp [Expr.allSub, ExprSub.self_mem])
  have hbP : b.eval S X ∈ S.P := localOK_of_mem hdef hlog
  rw [hq1, radNode?_eq hr]
  have hsv : (Expr.exp (.mul (.rat c) (.log b))).eval S X = S.E ((c : L) * S.Lg (b.eval S X)) := rfl
  rw [hsv]
  have hnil : ∀ p ∈ ([] : List (Expr × MExpr)), p.2.eval X r θ = p.1.eval S X := by simp
  have hnilD : ∀ p ∈ ([] : List (Expr × MExpr)), MDef X r θ p.2 := by simp
  have hnilK : ∀ K : Subfield L, ∀ p ∈ ([] : List (Expr × MExpr)), p.2.eval X r θ ∈ K := by simp
  rcases hcase with ⟨j, u', hcn, hu', hq2⟩ | ⟨hcn, i, hf, hq2⟩ | ⟨hcn, hc1, v, hv, hq2⟩
  · obtain ⟨u, rfl, h3c, hj, hju⟩ := cubeNode_some hcn
    have hgd : (cubeBases e).getD j .x = u := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hju]
    rw [hgd] at hu'
    have hcb : cbrtE u ∈ e.subterms := mem_cubeBases.mp (by rw [← hju]; exact List.getElem_mem hj)
    obtain ⟨hu, hu0, hA, -, -, -⟩ := cube_facts S X hdef hcb
    have hu'v : u'.eval X r θ = u.eval S X := trM_eval S X r θ [] hnil u u' hu'
    have hrj := hrc j hj
    rw [hju] at hrj
    have hratio : r ((radBases e).length + j) * (u'.eval X r θ)⁻¹ =
        S.E (((-1 / 3 : ℚ) : L) * S.Lg (u.eval S X ^ 2)) := by
      rw [hrj, hu'v]; field_simp
    have hzp : (Expr.zpow u 2).eval S X = u.eval S X ^ 2 := by simp [Expr.eval]
    refine ⟨?_, ?_, ?_⟩
    · rw [hq2, zpowM_eval]; simp only [MExpr.eval]
      rw [hratio, hzp, cube_node S hA h3c]
    · rw [hq2]
      refine zpowM_def (x := X) (r := r) (θ := θ) (v := .mul (.r ((radBases e).length + j)) (.inv u'))
        ⟨trivial, trM_def S X r θ [] hnil hnilD u (defined_of_mem S X hdef hu) u' hu',
        by rw [hu'v]; exact hu0⟩ _ ?_
      intro _; simp only [MExpr.eval]; rw [hratio]; exact S.P_ne_zero _ (S.E_mem _ hA)
    · intro K hX hK; rw [hq2, zpowM_eval]; simp only [MExpr.eval]
      exact K.zpow_mem (K.mul_mem (hK _ (by rw [bsM_length]; omega))
        (K.inv_mem (trM_mem X r θ [] K hX (hnilK K) u u' hu'))) _
  · obtain ⟨hi, h1, hgd⟩ := findIdx_fst hf
    have hmem : (radBases e)[i] ∈ radBases e := List.getElem_mem hi
    obtain ⟨h2, -, -, hA, -, hdvd⟩ := plain_facts S X hdef hmem
    rw [h1] at hA hdvd
    have hd := hdvd s hs c hr (by rw [hcn]; rfl)
    obtain ⟨hy0, -, hnode⟩ := plain_val S (by omega) hbP hA
    have hri := hrp i hi
    rw [h1] at hri
    refine ⟨?_, ?_, ?_⟩
    · rw [hq2, zpowM_eval]; simp only [MExpr.eval]; rw [hgd, hri, hnode c hd]
    · rw [hq2]; exact zpowM_def (x := X) (r := r) (θ := θ) (v := .r i) trivial _ (fun _ => by simp only [MExpr.eval]; rw [hri]; exact hy0)
    · intro K hX hK; rw [hq2, zpowM_eval]; simp only [MExpr.eval]
      exact K.zpow_mem (hK i (by rw [bsM_length]; omega)) _
  · have hvv : v.eval X r θ = b.eval S X := trM_eval S X r θ [] hnil b v hv
    have hℓA := S.Lg_mem _ hbP
    have hcz : (c : L) = ((c.num : ℤ) : L) := by
      rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one hc1]
    refine ⟨?_, ?_, ?_⟩
    · rw [hq2, zpowM_eval, hvv, hcz, E_zsmul S hℓA, S.E_Lg _ hbP]
    · rw [hq2]
      exact zpowM_def (trM_def S X r θ [] hnil hnilD b (defined_of_mem S X hdef hb) v hv) _
        (fun _ => by rw [hvv]; exact S.P_ne_zero _ hbP)
    · intro K hX _; rw [hq2, zpowM_eval]; exact K.zpow_mem (trM_mem X r θ [] K hX (hnilK K) b v hv) _

end Sem


theorem toXYm_def_aux {L : Type} [Field L] [Differential L] [CharZero L] (e : Expr) (p : XYMProblem)
    (hp : toXYm e = some p) (S : ExpLog L) (X : L)
    (hdef : e.Defined S X) :
    ∃ (r θ : ℕ → L),
      (∀ i < p.n.length, p.cube.getD i false = false →
        r i = S.E ((((p.n.getD i 1 : ℚ)⁻¹ : ℚ) : L) * S.Lg ((p.bases.getD i .x).eval S X))) ∧
      (∀ i < p.n.length, p.cube.getD i false = true →
        r i = (p.bases.getD i .x).eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg (((p.bases.getD i .x).eval S X) ^ 2))) ∧
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → ∀ i < p.n.length, r i ^ p.n.getD i 1 = ev (p.a.getD i 0)) ∧
      (∀ i < p.n.length, r i ≠ 0) ∧
      (∀ (i : ℕ) (st : MStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X r θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X r θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X r θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X r θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (r '' Set.Iio p.n.length ∪ θ '' Set.Iio p.src.steps.length))) ∧
      (r '' Set.Iio p.n.length ∪ θ '' Set.Iio p.src.steps.length ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) ∧
      MDef X r θ p.src.f := by
  obtain ⟨-, avs, steps, f, havs, hsteps, hf, rfl⟩ := toXYm_some hp
  obtain ⟨hlen, hget⟩ := mapM_getElem? avF _ _ havs
  dsimp only
  have hav : ∀ i (hi : i < (bsM e).length),
      toLvl0 (some (Lvl.x 0)) (fun _ => none) (bsM e)[i].1 = some (avs.getD i 0) := by
    intro i hi
    have hai := hget i
    rw [List.getElem?_eq_getElem hi] at hai
    simp only [Option.bind_some] at hai
    rcases hv : avF (bsM e)[i] with _ | v
    · rw [hv] at hai; simp at hai; omega
    rw [hv] at hai
    have : avs.getD i 0 = v := by simp [List.getD_eq_getElem?_getD, hai]
    rw [this]; exact (avF_some hv).1
  have hgp : ∀ i (hi : i < (radBases e).length) (h' : i < (bsM e).length), (bsM e)[i] = (radBases e)[i] := by
    intro i hi h'
    have := (bsM_plain hi).1
    rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem hi] at this
    exact Option.some.inj this
  have hfree : ∀ q ∈ radBases e, ∀ s ∈ q.1.subterms, isExpLog s = false := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have h' : i < (bsM e).length := by rw [bsM_length]; omega
    have := hav i h'
    rw [hgp i hi h'] at this
    exact toLvl0_free _ _ _ this
  have hBp : ∀ i (hi : i < (radBases e).length), ((bsM e).map (fun x : Expr × ℕ => x.1)).getD i Expr.x = (radBases e)[i].1 := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, (bsM_plain hi).1, List.getElem?_eq_getElem hi]
  have hNp : ∀ i (hi : i < (radBases e).length), ((bsM e).map (fun x : Expr × ℕ => x.2)).getD i 1 = (radBases e)[i].2 := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, (bsM_plain hi).1, List.getElem?_eq_getElem hi]
  have hBc : ∀ j (hj : j < (cubeBases e).length),
      ((bsM e).map (fun x : Expr × ℕ => x.1)).getD ((radBases e).length + j) Expr.x = (cubeBases e)[j] := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, (bsM_cube hj).1]
  have hNc : ∀ j (hj : j < (cubeBases e).length),
      ((bsM e).map (fun x : Expr × ℕ => x.2)).getD ((radBases e).length + j) 1 = 3 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, (bsM_cube hj).1]
  obtain ⟨r, hr⟩ : ∃ r : ℕ → L, ∀ i, r i = if (cubeL e).getD i false = true then
      (((bsM e).map (fun x : Expr × ℕ => x.1)).getD i Expr.x).eval S X *
        S.E (((-1 / 3 : ℚ) : L) * S.Lg ((((bsM e).map (fun x : Expr × ℕ => x.1)).getD i Expr.x).eval S X ^ 2))
      else S.E ((((((bsM e).map (fun x : Expr × ℕ => x.2)).getD i 1 : ℚ)⁻¹ : ℚ) : L) *
        S.Lg ((((bsM e).map (fun x : Expr × ℕ => x.1)).getD i Expr.x).eval S X)) := ⟨_, fun _ => rfl⟩
  have hrp : ∀ i (hi : i < (radBases e).length),
      r i = S.E (((((radBases e)[i].2 : ℚ)⁻¹ : ℚ) : L) * S.Lg ((radBases e)[i].1.eval S X)) := by
    intro i hi
    rw [hr, (bsM_plain hi).2, hBp i hi, hNp i hi]; simp
  have hrc : ∀ j (hj : j < (cubeBases e).length), r ((radBases e).length + j) =
      (cubeBases e)[j].eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg ((cubeBases e)[j].eval S X ^ 2)) := by
    intro j hj
    rw [hr, (bsM_cube hj).2, hBc j hj]; simp
  have hR : ∀ i < (bsM e).length, r i ≠ 0 ∧
      r i ^ (((bsM e).map (fun x : Expr × ℕ => x.2)).getD i 1) = (((bsM e).map (fun x : Expr × ℕ => x.1)).getD i Expr.x).eval S X ∧
      r i ∈ subField S X e := by
    intro i hi
    rcases lt_or_ge i (radBases e).length with hk | hk
    · rw [hrp i hk, hNp i hk, hBp i hk]
      obtain ⟨h2', -, hbP, hA, hF, -⟩ := plain_facts S X hdef (List.getElem_mem hk)
      obtain ⟨hy0, hyn, -⟩ := plain_val S (by omega) hbP hA
      exact ⟨hy0, hyn, hF⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hj : j < (cubeBases e).length := by rw [bsM_length] at hi; omega
      rw [hrc j hj, hNc j hj, hBc j hj]
      obtain ⟨-, -, -, h0, h3, hF⟩ := cube_facts S X hdef (mem_cubeBases.mp (List.getElem_mem hj))
      exact ⟨h0, h3, hF⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → L, ∀ i,
      θ i = (((stepNodesM e (atM e))[i]?).map (·.eval S X)).getD 0 := ⟨_, fun _ => rfl⟩
  have hatom := fun q (hq : q ∈ atM e) => atom_spec S X hdef r θ hrp hrc hq
  have henv : ∀ q ∈ envM e, q.2.eval X r θ = q.1.eval S X := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (hatom q hq).1
    · obtain ⟨⟨s, i⟩, hi, rfl⟩ := List.mem_map.mp hq
      have := List.mem_zipIdx_iff_getElem?.mp hi
      simp only [MExpr.eval]; rw [hθ, this]; rfl
  have hdenv : ∀ q ∈ envM e, MDef X r θ q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (hatom q hq).2.1
    · obtain ⟨⟨s, i⟩, -, rfl⟩ := List.mem_map.mp hq; trivial
  obtain ⟨hslen, hsget⟩ := mapM_getElem? _ _ _ hsteps
  refine ⟨r, θ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ hc; simp only [hr, hc, Bool.false_eq_true, ↓reduceIte]
  · intro i _ hc; simp only [hr, hc, ↓reduceIte]
  · intro ev hev i hi
    simp only [List.length_map] at hi
    rw [(hR i hi).2.1]
    have hBi : ((bsM e).map (fun x : Expr × ℕ => x.1)).getD i Expr.x = (bsM e)[i].1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hBi]
    exact (toLvl0_eval S X ev (some (Lvl.x 0)) (fun _ => none) (by rintro w ⟨⟩; exact hev) _ _
      (by intro s _ w h; cases h) (hav i hi)).symm
  · intro i hi; simp only [List.length_map] at hi; exact (hR i hi).1
  · intro i st hst
    rw [hsget i] at hst
    rcases hn : (stepNodesM e (atM e))[i]? with _ | s
    · simp [hn] at hst
    simp only [hn, Option.bind_some] at hst
    have hs : s ∈ e.subterms := stepNodesM_sub (List.mem_of_getElem? hn)
    have hθi : θ i = s.eval S X := by rw [hθ, hn]; rfl
    have hok := localOK_of_mem hdef hs
    cases s with
    | exp b =>
      simp only [srcStepM, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst
      obtain ⟨arg, harg, rfl⟩ := hst
      have hv := trM_eval S X r θ (envM e) henv b arg harg
      have hb : b.eval S X ∈ S.A := hok
      simp only [hv, hθi, Expr.eval]
      exact ⟨S.P_ne_zero _ (S.E_mem _ hb), S.deriv_E _ hb⟩
    | log b =>
      simp only [srcStepM, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst
      obtain ⟨arg, harg, rfl⟩ := hst
      have hv := trM_eval S X r θ (envM e) henv b arg harg
      have hb : b.eval S X ∈ S.P := hok
      simp only [hv, hθi, Expr.eval]
      exact ⟨S.P_ne_zero _ hb, by rw [S.deriv_Lg hb]; rfl⟩
    | _ => simp [srcStepM] at hst
  · intro i hi
    rw [hθ, List.getElem?_eq_none (by omega)]; rfl
  · exact trM_eval S X r θ (envM e) henv e f hf
  · set K := Subfield.closure (insert X (r '' Set.Iio ((bsM e).map (fun x : Expr × ℕ => x.2)).length ∪ θ '' Set.Iio steps.length))
    have hXK : X ∈ K := Subfield.subset_closure (Set.mem_insert _ _)
    have hrK : ∀ i < (bsM e).length, r i ∈ K := fun i hi =>
      Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inl ⟨i, by simpa using hi, rfl⟩))
    have hθK : ∀ i < steps.length, θ i ∈ K := fun i hi =>
      Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨i, hi, rfl⟩))
    have hkey : ∀ s ∈ e.subterms, isExpLog s = true → s.eval S X ∈ K := by
      intro s hs hel
      rcases explog_cover hfree s hs hel with hA | hN
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hA
        have hm := lookupM_mem hv
        rw [← (hatom _ hm).1]
        exact (hatom _ hm).2.2 K hXK hrK
      · obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hN
        have hθi : θ i = s.eval S X := by rw [hθ, List.getElem?_eq_getElem hi, hie]; rfl
        rw [← hθi]; exact hθK i (by omega)
    have hch : ∀ {s c : Expr}, s ∈ e.subterms → c ∈ s.children → c ∈ e.subterms :=
      fun hs hc => ExprSub.mem_trans hs (ExprSub.child_mem hc)
    intro s
    induction s with
    | x => intro _; exact hXK
    | rat q => intro _; simp only [Expr.eval]; exact SubfieldClass.ratCast_mem K q
    | add a b iha ihb =>
      intro hs; simp only [Expr.eval]
      exact K.add_mem (iha (hch hs (by simp [Expr.children]))) (ihb (hch hs (by simp [Expr.children])))
    | mul a b iha ihb =>
      intro hs; simp only [Expr.eval]
      exact K.mul_mem (iha (hch hs (by simp [Expr.children]))) (ihb (hch hs (by simp [Expr.children])))
    | neg a iha =>
      intro hs; simp only [Expr.eval]; exact K.neg_mem (iha (hch hs (by simp [Expr.children])))
    | inv a iha =>
      intro hs; simp only [Expr.eval]; exact K.inv_mem (iha (hch hs (by simp [Expr.children])))
    | zpow a k iha =>
      intro hs; simp only [Expr.eval]; exact K.zpow_mem (iha (hch hs (by simp [Expr.children]))) k
    | exp a _ => intro hs; exact hkey _ hs rfl
    | log a _ => intro hs; exact hkey _ hs rfl
  · rintro z (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have hi' : i < (bsM e).length := by simpa using hi
      exact (hR i hi').2.2
    · have hi' : i < (stepNodesM e (atM e)).length := by rw [← hslen]; exact hi
      have hθi : θ i = (stepNodesM e (atM e))[i].eval S X := by
        rw [hθ, List.getElem?_eq_getElem hi']; rfl
      rw [hθi]
      exact subterm_mem_subField S X (stepNodesM_sub (List.getElem_mem hi'))
  · exact trM_def S X r θ (envM e) henv hdenv e hdef f hf

end Helpers

end Risch.C7b

/-!
# ADR 0065 C7b: the front end's statements (S1, S2, S2c)

Statements signed off as draft v1.1 (ADR 0065 §28.41, §28.42), copied verbatim from
`~/scratch/adr65/c7b/d1/stmt/Draft.v1.1.lean`.
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

section Statements

variable {L : Type} [Field L] [Differential L]

local notation "τ" => CPolynomial.toPoly

/-- **C7b-S1 (grouping and scope).** `toXYm`'s radicals are pairwise distinct (base, kind) pairs (so two radical
nodes with the same base are one radical; a real cube root `cbrtE u` is one radical of index 3, kind cube), at
least two; each index is the lcm of its nodes' denominators and `≥ 2`; every
radical node with `c ∉ ℤ` belongs to the radical of its base; each radicand is free of `exp`/`log`, computes to its
value `aᵢ ∈ ℚ(x)`, and is not constant. -/
theorem toXYm_groups {e : Expr} {p : XYMProblem} (hp : toXYm e = some p) :
    (List.zip p.bases p.cube).Nodup ∧ p.cube.length = p.bases.length ∧ p.n.length = p.bases.length ∧
    p.a.length = p.bases.length ∧ 2 ≤ p.bases.length ∧
    (∀ i (hi : i < p.bases.length),
      (p.cube.getD i false = true → p.n.getD i 0 = 3 ∧ cbrtE p.bases[i] ∈ e.subterms) ∧
      (p.cube.getD i false = false →
        p.n.getD i 0 = ((e.subterms.filterMap fun s => match radNode? s with
          | some (c, b) =>
            if b = p.bases[i] ∧ c.den ≠ 1 ∧ (cubeNode? (cubeBases e) c b).isNone then some c.den else none
          | none => none).foldl Nat.lcm 1)) ∧
      2 ≤ p.n.getD i 0 ∧
      (p.bases[i].subterms.any isExpLog) = false ∧
      toLvl0 (some (Lvl.x 0)) (fun _ => none) p.bases[i] = some (p.a.getD i 0) ∧
      isConstQ (p.a.getD i 0) = false) ∧
    (∀ s ∈ e.subterms, ∀ c b, radNode? s = some (c, b) → c.den ≠ 1 → (cubeNode? (cubeBases e) c b).isNone →
      ∃ i < p.bases.length, p.bases[i]? = some b ∧ p.cube.getD i false = false) ∧
    (∀ u, cbrtE u ∈ e.subterms → ∃ i < p.bases.length, p.bases[i]? = some u ∧ p.cube.getD i false = true) := by
  exact toXYm_groups_aux hp

/-- **C7b-S2 (`toXYm`'s semantics; the analogue of `toXY_g0_def`).** Under definedness: radicals
`rᵢ = E(Lg(bᵢ)/nᵢ)` (the user's roots), and for a cube radical `rᵢ = u·E(−⅓·Lg(u²))` (main's lowering of `∛u`; the
real cube root in the real reading, `cube_real`) with `rᵢ ≠ 0`, `rᵢ^nᵢ = aᵢ(X)`; the steps' laws; the source's value is `e`'s;
the generated fields agree; the source is defined. -/
theorem toXYm_def [CharZero L] (e : Expr) (p : XYMProblem) (hp : toXYm e = some p) (S : ExpLog L) (X : L)
    (hdef : e.Defined S X) :
    ∃ (r θ : ℕ → L),
      (∀ i < p.n.length, p.cube.getD i false = false →
        r i = S.E ((((p.n.getD i 1 : ℚ)⁻¹ : ℚ) : L) * S.Lg ((p.bases.getD i .x).eval S X))) ∧
      (∀ i < p.n.length, p.cube.getD i false = true →
        r i = (p.bases.getD i .x).eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg (((p.bases.getD i .x).eval S X) ^ 2))) ∧
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → ∀ i < p.n.length, r i ^ p.n.getD i 1 = ev (p.a.getD i 0)) ∧
      (∀ i < p.n.length, r i ≠ 0) ∧
      (∀ (i : ℕ) (st : MStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X r θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X r θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X r θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X r θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (r '' Set.Iio p.n.length ∪ θ '' Set.Iio p.src.steps.length))) ∧
      (r '' Set.Iio p.n.length ∪ θ '' Set.Iio p.src.steps.length ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) ∧
      MDef X r θ p.src.f := by
  exact toXYm_def_aux e p hp S X hdef

/-- **C7b-S2c (which realization `∛` nodes get).** In the reals, where `u ≠ 0`, the cube radical's value
`u·exp(−⅓·log(u²))` is the real cube root `sign u·|u|^(1/3)`, and its cube is `u`. -/
theorem cube_real (u : ℝ) (hu : u ≠ 0) :
    u * Real.exp ((-1 / 3 : ℝ) * Real.log (u ^ 2)) = (SignType.sign u : ℝ) * |u| ^ ((1 : ℝ) / 3) ∧
      (u * Real.exp ((-1 / 3 : ℝ) * Real.log (u ^ 2))) ^ 3 = u := by
  exact cube_real_aux u hu

end Statements

end Risch.C7b


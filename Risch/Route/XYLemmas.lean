import Risch.Route.XY

/-!
# ADR 0014, R1: lemmas for K1

The translation `tr` preserves values given a value-preserving atom table (`tr_eval`);
`E(k·b) = E(b)^k`; the Bézout facts behind `n` (`1/n` is a ℤ-combination of the radical
exponents and `1`: `radicand_spec`) and `q₀` (every linear exponential's `q` is an integer
multiple of `ratGcd`, which is a ℤ-combination of them: `eq_num_mul_ratGcd`, `ratGcd_mem`).
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub
open scoped Differential

section Tr
variable {L : Type u} [Field L] [Differential L]

theorem lookup_mem {env : List (Expr × XYExpr)} {s : Expr} {v : XYExpr}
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

omit [Differential L] in
theorem zpowXY_eval (x y : L) (θ : ℕ → L) (v : XYExpr) (k : ℤ) :
    (zpowXY v k).eval x y θ = v.eval x y θ ^ k := by
  unfold zpowXY
  split_ifs with hk
  · simp only [XYExpr.eval]
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · simp only [XYExpr.eval]
    rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

/-- The translation is value-preserving, given a value-preserving atom table. -/
theorem tr_eval (S : ExpLog L) (X y : L) (θ : ℕ → L) (env : List (Expr × XYExpr))
    (henv : ∀ p ∈ env, p.2.eval X y θ = p.1.eval S X) :
    ∀ (e : Expr) (v : XYExpr), tr env e = some v → v.eval X y θ = e.eval S X := by
  intro e
  induction e with
  | x => intro v h; unfold tr at h; split at h
         · next w hw => cases h; exact henv _ (lookup_mem hw)
         · cases h; rfl
  | rat q => intro v h; unfold tr at h; split at h
             · next w hw => cases h; exact henv _ (lookup_mem hw)
             · cases h; rfl
  | add a b iha ihb =>
    intro v h; unfold tr at h; split at h
    · next w hw => cases h; exact henv _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      simp only [XYExpr.eval, Expr.eval, iha va ha, ihb vb hb]
  | mul a b iha ihb =>
    intro v h; unfold tr at h; split at h
    · next w hw => cases h; exact henv _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      simp only [XYExpr.eval, Expr.eval, iha va ha, ihb vb hb]
  | neg a iha =>
    intro v h; unfold tr at h; split at h
    · next w hw => cases h; exact henv _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      simp only [XYExpr.eval, Expr.eval, iha va ha]
  | inv a iha =>
    intro v h; unfold tr at h; split at h
    · next w hw => cases h; exact henv _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      simp only [XYExpr.eval, Expr.eval, iha va ha]
  | zpow a k iha =>
    intro v h; unfold tr at h; split at h
    · next w hw => cases h; exact henv _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      rw [zpowXY_eval, iha va ha]; rfl
  | exp a _ =>
    intro v h; unfold tr at h; split at h
    · next w hw => cases h; exact henv _ (lookup_mem hw)
    · cases h
  | log a _ =>
    intro v h; unfold tr at h; split at h
    · next w hw => cases h; exact henv _ (lookup_mem hw)
    · cases h

end Tr


section E
variable {L : Type u} [Field L] [CharZero L] [Differential L] (S : ExpLog L)

theorem E_nsmul {b : L} (hb : b ∈ S.A) : ∀ k : ℕ, S.E ((k : L) * b) = S.E b ^ k
  | 0 => by simp [S.E_zero]
  | k + 1 => by
    have hk : ((k : L) * b) ∈ S.A := by
      have := S.A.nsmul_mem hb k; simpa [nsmul_eq_mul] using this
    rw [Nat.cast_succ, add_mul, one_mul, S.E_add _ hk _ hb, E_nsmul hb k, pow_succ]

theorem E_zsmul {b : L} (hb : b ∈ S.A) (k : ℤ) : S.E ((k : L) * b) = S.E b ^ k := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using E_nsmul S hb m
  · have hm : ((m : L) * b) ∈ S.A := by
      have := S.A.nsmul_mem hb m; simpa [nsmul_eq_mul] using this
    have h1 := ExpLog.E_neg_mul S hm
    rw [E_nsmul S hb m] at h1
    rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_mul]
    exact eq_inv_of_mul_eq_one_left h1

/-- The rationals `r` with `r·b ∈ A`. -/
def ratSub (b : L) : AddSubgroup ℚ :=
  S.A.comap ((AddMonoidHom.mulRight b).comp (Rat.castHom L).toAddMonoidHom)

theorem mem_ratSub {b : L} {r : ℚ} : r ∈ ratSub S b ↔ (r : L) * b ∈ S.A := by
  simp [ratSub]

/-- The rationals `r` with `r·b ∈ A` and `E(r·b) ∈ F`: a subgroup (`E` is a homomorphism). -/
def expSub (b : L) (F : Subfield L) : AddSubgroup ℚ where
  carrier := {r | ((r : ℚ) : L) * b ∈ S.A ∧ S.E (((r : ℚ) : L) * b) ∈ F}
  zero_mem' := by simp [S.E_zero, S.A.zero_mem]
  add_mem' := by
    rintro r t ⟨hr, hrF⟩ ⟨ht, htF⟩
    refine ⟨by push_cast; rw [add_mul]; exact S.A.add_mem hr ht, ?_⟩
    push_cast; rw [add_mul, S.E_add _ hr _ ht]; exact F.mul_mem hrF htF
  neg_mem' := by
    rintro r ⟨hr, hrF⟩
    refine ⟨by push_cast; rw [neg_mul]; exact S.A.neg_mem hr, ?_⟩
    push_cast; rw [neg_mul]
    have h := ExpLog.E_neg_mul S hr
    rw [eq_inv_of_mul_eq_one_left h]; exact F.inv_mem hrF

theorem mem_expSub {b : L} {F : Subfield L} {r : ℚ} :
    r ∈ expSub S b F ↔ ((r : ℚ) : L) * b ∈ S.A ∧ S.E (((r : ℚ) : L) * b) ∈ F := Iff.rfl

end E

/-! ## Rational Bézout facts -/

/-- `1/den c` lies in every subgroup of `ℚ` containing `c` and `1`. -/
theorem inv_den_mem (B : AddSubgroup ℚ) {c : ℚ} (hc : c ∈ B) (h1 : (1 : ℚ) ∈ B) :
    ((c.den : ℚ))⁻¹ ∈ B := by
  have hcop : Int.gcd c.num c.den = 1 := c.reduced
  have hb := Int.gcd_eq_gcd_ab c.num c.den
  rw [hcop] at hb
  have hden : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  have hq : (1 : ℚ) = (c.num : ℚ) * Int.gcdA c.num c.den + (c.den : ℚ) * Int.gcdB c.num c.den := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hb
    push_cast at this
    exact this
  have key : ((c.den : ℚ))⁻¹ = (Int.gcdA c.num c.den : ℚ) * c + (Int.gcdB c.num c.den : ℚ) * 1 := by
    set A' : ℚ := (Int.gcdA c.num c.den : ℚ)
    set B' : ℚ := (Int.gcdB c.num c.den : ℚ)
    calc ((c.den : ℚ))⁻¹ = A' * ((c.num : ℚ) / c.den) + B' * 1 := by
          field_simp; linear_combination hq
      _ = A' * c + B' * 1 := by rw [Rat.num_div_den]
  rw [key]
  exact B.add_mem (by simpa [zsmul_eq_mul] using B.zsmul_mem hc (Int.gcdA c.num c.den))
    (by simpa [zsmul_eq_mul] using B.zsmul_mem h1 (Int.gcdB c.num c.den))

/-- `1/lcm(m, k)` from `1/m` and `1/k`. -/
theorem inv_lcm_mem (B : AddSubgroup ℚ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h1 : ((m : ℚ))⁻¹ ∈ B) (h2 : ((k : ℚ))⁻¹ ∈ B) : ((Nat.lcm m k : ℚ))⁻¹ ∈ B := by
  have hb := Nat.gcd_eq_gcd_ab m k
  have hgl := Nat.gcd_mul_lcm m k
  have hq : ((Nat.gcd m k : ℕ) : ℚ) = (m : ℚ) * Nat.gcdA m k + (k : ℚ) * Nat.gcdB m k := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hb; push_cast at this; exact this
  have hglq : ((Nat.gcd m k : ℕ) : ℚ) * (Nat.lcm m k : ℚ) = (m : ℚ) * k := by exact_mod_cast hgl
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hl0 : (Nat.lcm m k : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hm hk).ne'
  have key : ((Nat.lcm m k : ℚ))⁻¹ = (Nat.gcdA m k : ℚ) * (k : ℚ)⁻¹ + (Nat.gcdB m k : ℚ) * (m : ℚ)⁻¹ := by
    have : ((Nat.lcm m k : ℚ))⁻¹ = ((Nat.gcd m k : ℕ) : ℚ) / ((m : ℚ) * k) := by
      rw [← hglq]; field_simp
    rw [this, hq]; field_simp
  rw [key]
  exact B.add_mem (by simpa [zsmul_eq_mul] using B.zsmul_mem h2 (Nat.gcdA m k))
    (by simpa [zsmul_eq_mul] using B.zsmul_mem h1 (Nat.gcdB m k))

/-! ## The radicand fold -/

/-- `radicand`'s step, as a named function. -/
def radStep (acc : Option (Option (Expr × ℕ))) (s : Expr) : Option (Option (Expr × ℕ)) := do
    let cur ← acc
    match radNode? s with
    | some (c, a) =>
      if c.den = 1 then pure cur else
      match cur with
      | none => pure (some (a, c.den))
      | some (a', N) => if a = a' then pure (some (a', Nat.lcm N c.den)) else none
    | none => pure cur

theorem radicand_eq (e : Expr) : radicand e = e.subterms.foldl radStep (some none) := rfl

/-- The fold's invariant over the processed subterms. -/
def RadInv (done : List Expr) : Option (Option (Expr × ℕ)) → Prop
  | none => True
  | some none => ∀ s ∈ done, ∀ c a', radNode? s = some (c, a') → c.den = 1
  | some (some (a, N)) => 0 < N ∧
      (∀ s ∈ done, ∀ c a', radNode? s = some (c, a') → c.den ≠ 1 → a' = a ∧ c.den ∣ N) ∧
      (∀ B : AddSubgroup ℚ, (1 : ℚ) ∈ B → (∀ s ∈ done, ∀ c, radNode? s = some (c, a) → c ∈ B) →
        ((N : ℚ))⁻¹ ∈ B) ∧
      (∃ s ∈ done, ∃ c, radNode? s = some (c, a) ∧ c.den ≠ 1)

theorem radInv_step (done : List Expr) (acc : Option (Option (Expr × ℕ))) (s : Expr)
    (h : RadInv done acc) : RadInv (done ++ [s]) (radStep acc s) := by
  rcases acc with _ | cur
  · trivial
  · simp only [radStep, bind, Option.bind_some, pure]
    rcases hs : radNode? s with _ | ⟨c, a''⟩
    · -- not a radical node
      rcases cur with _ | ⟨a, N⟩
      · intro t ht c a' hr
        rcases List.mem_append.mp ht with ht | ht
        · exact h t ht c a' hr
        · simp at ht; subst ht; simp [hs] at hr
      · obtain ⟨hN, hd, hB, hex⟩ := h
        refine ⟨hN, ?_, ?_, ?_⟩
        · intro t ht c a' hr
          rcases List.mem_append.mp ht with ht | ht
          · exact hd t ht c a' hr
          · simp at ht; subst ht; simp [hs] at hr
        · intro B h1 hB'
          exact hB B h1 fun t ht c hr => hB' t (List.mem_append_left _ ht) c hr
        · obtain ⟨t, ht, c, hr, hc⟩ := hex
          exact ⟨t, List.mem_append_left _ ht, c, hr, hc⟩
    · simp only
      split_ifs with hc1
      · -- an integer power: nothing changes
        rcases cur with _ | ⟨a, N⟩
        · intro t ht c' a' hr
          rcases List.mem_append.mp ht with ht | ht
          · exact h t ht c' a' hr
          · simp at ht; subst ht; rw [hs] at hr; cases hr; exact hc1
        · obtain ⟨hN, hd, hB, hex⟩ := h
          refine ⟨hN, ?_, ?_, ?_⟩
          · intro t ht c' a' hr hne
            rcases List.mem_append.mp ht with ht | ht
            · exact hd t ht c' a' hr hne
            · simp at ht; subst ht; rw [hs] at hr; cases hr; exact absurd hc1 hne
          · intro B h1 hB'
            exact hB B h1 fun t ht c hr => hB' t (List.mem_append_left _ ht) c hr
          · obtain ⟨t, ht, c', hr, hc⟩ := hex
            exact ⟨t, List.mem_append_left _ ht, c', hr, hc⟩
      · rcases cur with _ | ⟨a, N⟩
        · -- the first non-integer node
          refine ⟨c.den_pos, ?_, ?_, ?_⟩
          · intro t ht c' a' hr hne
            rcases List.mem_append.mp ht with ht | ht
            · exact absurd (h t ht c' a' hr) hne
            · simp at ht; subst ht; rw [hs] at hr; cases hr; exact ⟨rfl, dvd_rfl⟩
          · intro B h1 hB'
            exact inv_den_mem B (hB' s (by simp) c hs) h1
          · exact ⟨s, by simp, c, hs, hc1⟩
        · obtain ⟨hN, hd, hB, hex⟩ := h
          simp only
          split_ifs with haa
          · subst haa
            refine ⟨Nat.lcm_pos hN c.den_pos, ?_, ?_, ?_⟩
            · intro t ht c' a' hr hne
              rcases List.mem_append.mp ht with ht | ht
              · obtain ⟨h1, h2⟩ := hd t ht c' a' hr hne
                exact ⟨h1, h2.trans (Nat.dvd_lcm_left _ _)⟩
              · simp at ht; subst ht; rw [hs] at hr; cases hr
                exact ⟨rfl, Nat.dvd_lcm_right _ _⟩
            · intro B h1 hB'
              exact inv_lcm_mem B hN c.den_pos
                (hB B h1 fun t ht c hr => hB' t (List.mem_append_left _ ht) c hr)
                (inv_den_mem B (hB' s (by simp) c hs) h1)
            · obtain ⟨t, ht, c', hr, hc⟩ := hex
              exact ⟨t, List.mem_append_left _ ht, c', hr, hc⟩
          · trivial

theorem radInv_fold : ∀ (l done : List Expr) (acc : Option (Option (Expr × ℕ))),
    RadInv done acc → RadInv (done ++ l) (l.foldl radStep acc)
  | [], done, acc, h => by simpa using h
  | s :: l, done, acc, h => by
    have := radInv_fold l (done ++ [s]) _ (radInv_step done acc s h)
    simpa using this

/-- **The radicand's spec.** -/
theorem radicand_spec {e a : Expr} {n : ℕ} (h : radicand e = some (some (a, n))) :
    RadInv e.subterms (some (some (a, n))) := by
  have := radInv_fold e.subterms [] (some none) (by intro s hs; simp at hs)
  rw [← radicand_eq, h] at this
  simpa using this

/-! ## The rational gcd fold -/

/-- The joint invariant of `ratGcd`'s two folds. -/
structure GcdInv (done : List ℚ) (G Lc : ℕ) : Prop where
  pos : 0 < Lc
  cop : Nat.Coprime G Lc
  dvd : ∀ q ∈ done, ∃ k : ℤ, q * Lc = k * G
  mem : ∀ B : AddSubgroup ℚ, (∀ q ∈ done, q ∈ B) → ((G : ℚ) / Lc) ∈ B
  ne : ∀ q ∈ done, q ≠ 0 → G ≠ 0

theorem gcdInv_step {done : List ℚ} {G Lc : ℕ} (h : GcdInv done G Lc) (q : ℚ) :
    GcdInv (done ++ [q]) (Nat.gcd G q.num.natAbs) (Nat.lcm Lc q.den) := by
  obtain ⟨hpos, hcop, hdvd, hmem, hne⟩ := h
  set p := q.num.natAbs
  set d := q.den
  set G' := Nat.gcd G p
  set g := Nat.gcd Lc d
  have hd : 0 < d := q.den_pos
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
  have hpd : Nat.Coprime p d := q.reduced
  set u := d / g
  set w := Lc / g
  have hLu : Nat.lcm Lc d = Lc * u := by
    simp only [Nat.lcm, u]; exact Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)
  have hLw : Nat.lcm Lc d = d * w := by
    simp only [Nat.lcm, w]; rw [mul_comm Lc d]; exact Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)
  have hud : u ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hwL : w ∣ Lc := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hG'G : G' ∣ G := Nat.gcd_dvd_left _ _
  have hG'p : G' ∣ p := Nat.gcd_dvd_right _ _
  refine ⟨Nat.lcm_pos hpos hd, ?_, ?_, ?_, ?_⟩
  · -- coprime
    have h1 : Nat.Coprime G' Lc := Nat.Coprime.coprime_dvd_left hG'G hcop
    have h2 : Nat.Coprime G' d := Nat.Coprime.coprime_dvd_left hG'p hpd
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul Lc d) (Nat.Coprime.mul_right h1 h2)
  · intro r hr
    obtain ⟨v, hv⟩ := hG'G
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨k, hk⟩ := hdvd r hr
      refine ⟨k * v * u, ?_⟩
      rw [hLu, hv] at *
      push_cast
      calc r * ((Lc : ℚ) * u) = (r * Lc) * u := by ring
        _ = _ := by rw [hk]; push_cast [hv]; ring
    · simp at hr; subst hr
      obtain ⟨z, hz⟩ := hG'p
      refine ⟨(Int.sign r.num) * z * w, ?_⟩
      rw [hLw]; push_cast
      have hnum : (r.num : ℚ) = (Int.sign r.num : ℚ) * (p : ℚ) := by
        have h := Int.sign_mul_natAbs r.num
        have : ((r.num : ℤ) : ℚ) = ((Int.sign r.num * (r.num.natAbs : ℤ) : ℤ) : ℚ) := by rw [h]
        rw [this, Int.cast_mul, Int.cast_natCast]
      have hrd : r * (d : ℚ) = r.num := Rat.mul_den_eq_num r
      calc r * ((d : ℚ) * w) = (r * d) * w := by ring
        _ = _ := by rw [hrd, hnum, hz]; push_cast; ring
  · intro B hB
    -- `G' = gcd (G*u) (p*w)`, a ℤ-combination
    have hcu_p : Nat.Coprime u p := (Nat.Coprime.coprime_dvd_right hud hpd).symm
    have huw : Nat.Coprime u w := by
      have := Nat.coprime_div_gcd_div_gcd (m := d) (n := Lc) (by rw [Nat.gcd_comm]; exact hg)
      simpa [u, w, Nat.gcd_comm d Lc] using this
    have hGw : Nat.Coprime G w := Nat.Coprime.coprime_dvd_right hwL hcop
    have hgcd : Nat.gcd (G * u) (p * w) = G' := by
      have e1 : Nat.gcd (u * G) (p * w) = Nat.gcd G (p * w) :=
        Nat.Coprime.gcd_mul_left_cancel G (Nat.Coprime.mul_right hcu_p huw)
      have e2 : Nat.gcd G (w * p) = Nat.gcd G p :=
        Nat.Coprime.gcd_mul_left_cancel_right p hGw.symm
      rw [mul_comm G u, e1, mul_comm p w, e2]
    have hb := Nat.gcd_eq_gcd_ab (G * u) (p * w)
    rw [hgcd] at hb
    have hq' : ((G' : ℕ) : ℚ) = (G : ℚ) * u * Nat.gcdA (G * u) (p * w) +
        (p : ℚ) * w * Nat.gcdB (G * u) (p * w) := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hb; push_cast at this; linear_combination this
    have hold : (G : ℚ) / Lc ∈ B := hmem B fun r hr => hB r (List.mem_append_left _ hr)
    have hqB : q ∈ B := hB q (by simp)
    have habs : (p : ℚ) / d ∈ B := by
      have : (p : ℚ) / d = (Int.sign q.num : ℚ) * q := by
        have hqd : q * (d : ℚ) = q.num := Rat.mul_den_eq_num q
        have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
        have hnum : (q.num : ℚ) = (Int.sign q.num : ℚ) * (p : ℚ) := by
          have h := Int.sign_mul_natAbs q.num
          have : ((q.num : ℤ) : ℚ) = ((Int.sign q.num * (q.num.natAbs : ℤ) : ℤ) : ℚ) := by rw [h]
          rw [this, Int.cast_mul, Int.cast_natCast]
        rw [div_eq_iff hd0, mul_assoc, hqd, hnum, ← mul_assoc]
        by_cases hq0 : q.num = 0
        · have : p = 0 := by simp [p, hq0]
          simp [this]
        · have hss : Int.sign q.num * Int.sign q.num = 1 := by
            rw [← Int.sign_mul]; exact Int.sign_eq_one_of_pos (mul_self_pos.mpr hq0)
          have : (Int.sign q.num : ℚ) * Int.sign q.num = 1 := by exact_mod_cast hss
          rw [this, one_mul]
      rw [this]; simpa [zsmul_eq_mul] using B.zsmul_mem hqB (Int.sign q.num)
    have hL0 : (Lc : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hu0 : (u : ℚ) ≠ 0 := by
      have : 0 < u := Nat.div_pos (Nat.gcd_le_right _ hd) hg
      exact_mod_cast this.ne'
    have hw0 : (w : ℚ) ≠ 0 := by
      have : 0 < w := Nat.div_pos (Nat.gcd_le_left _ hpos) hg
      exact_mod_cast this.ne'
    have key : ((G' : ℕ) : ℚ) / (Nat.lcm Lc d : ℕ) =
        (Nat.gcdA (G * u) (p * w) : ℚ) * ((G : ℚ) / Lc) +
          (Nat.gcdB (G * u) (p * w) : ℚ) * ((p : ℚ) / d) := by
      have h1 : ((Nat.lcm Lc d : ℕ) : ℚ) = (Lc : ℚ) * u := by exact_mod_cast hLu
      have h2 : ((Nat.lcm Lc d : ℕ) : ℚ) = (d : ℚ) * w := by exact_mod_cast hLw
      have hLd : (Lc : ℚ) * u = d * w := by rw [← h1, h2]
      set A' : ℚ := (Nat.gcdA (G * u) (p * w) : ℚ)
      set B' : ℚ := (Nat.gcdB (G * u) (p * w) : ℚ)
      calc ((G' : ℕ) : ℚ) / (Nat.lcm Lc d : ℕ) = (G * u * A' + p * w * B') / (Lc * u) := by
            rw [hq', h1]
        _ = A' * (G / Lc) + B' * (p * w / (Lc * u)) := by field_simp
        _ = A' * (G / Lc) + B' * (p / d) := by rw [hLd]; field_simp
    rw [key]
    exact B.add_mem (by simpa [zsmul_eq_mul] using B.zsmul_mem hold _)
      (by simpa [zsmul_eq_mul] using B.zsmul_mem habs _)
  · intro r hr hr0
    rcases List.mem_append.mp hr with hr | hr
    · intro h0; exact hne r hr hr0 (Nat.eq_zero_of_gcd_eq_zero_left h0)
    · simp at hr; subst hr
      intro h0
      have := Nat.eq_zero_of_gcd_eq_zero_right h0
      exact hr0 (by simpa [p] using this)

theorem gcdInv_fold : ∀ (l done : List ℚ) (G Lc : ℕ), GcdInv done G Lc →
    GcdInv (done ++ l) (l.foldl (fun g q => Nat.gcd g q.num.natAbs) G)
      (l.foldl (fun l q => Nat.lcm l q.den) Lc)
  | [], done, G, Lc, h => by simpa using h
  | q :: l, done, G, Lc, h => by
    have := gcdInv_fold l (done ++ [q]) _ _ (gcdInv_step h q)
    simpa using this

theorem gcdInv_ratGcd (qs : List ℚ) :
    GcdInv qs (qs.foldl (fun g q => Nat.gcd g q.num.natAbs) 0)
      (qs.foldl (fun l q => Nat.lcm l q.den) 1) := by
  have h0 : GcdInv [] 0 1 :=
    ⟨Nat.one_pos, by simp, by simp, fun B _ => by simp, by simp⟩
  simpa using gcdInv_fold qs [] 0 1 h0

/-- Every `q` in the list is an integer multiple of `ratGcd`, namely `(q / ratGcd qs).num` of it. -/
theorem eq_num_mul_ratGcd {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) (hq0 : q ≠ 0) :
    q = ((q / ratGcd qs).num : ℚ) * ratGcd qs := by
  obtain ⟨hpos, -, hdvd, -, hne⟩ := gcdInv_ratGcd qs
  set G := qs.foldl (fun g q => Nat.gcd g q.num.natAbs) 0
  set Lc := qs.foldl (fun l q => Nat.lcm l q.den) 1
  have hG : (G : ℚ) ≠ 0 := by exact_mod_cast hne q hq hq0
  have hL : (Lc : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  obtain ⟨k, hk⟩ := hdvd q hq
  have hr : ratGcd qs = (G : ℚ) / Lc := rfl
  have hk' : q / ratGcd qs = k := by
    rw [hr]; field_simp; linear_combination hk
  rw [hk', Rat.num_intCast, ← hk', div_mul_cancel₀]
  rw [hr]; exact div_ne_zero hG hL

/-- `ratGcd qs` lies in every subgroup containing `qs`. -/
theorem ratGcd_mem {qs : List ℚ} (B : AddSubgroup ℚ) (hB : ∀ q ∈ qs, q ∈ B) : ratGcd qs ∈ B :=
  (gcdInv_ratGcd qs).mem B hB

/-- `ratGcd qs > 0` when `qs` has a nonzero element. -/
theorem ratGcd_pos {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) (hq0 : q ≠ 0) : 0 < ratGcd qs := by
  obtain ⟨hpos, -, -, -, hne⟩ := gcdInv_ratGcd qs
  have hG := Nat.pos_of_ne_zero (hne q hq hq0)
  exact div_pos (by exact_mod_cast hG) (by exact_mod_cast hpos)

/-! ## Subterms -/

namespace ExprSub

theorem self_mem (e : Expr) : e ∈ e.allSub := by
  cases e <;> simp [Expr.allSub]

theorem trans : ∀ {e s t : Expr}, s ∈ e.allSub → t ∈ s.allSub → t ∈ e.allSub := by
  intro e
  induction e with
  | x => intro s t hs ht; simp [Expr.allSub] at hs; subst hs; exact ht
  | rat q => intro s t hs ht; simp [Expr.allSub] at hs; subst hs; exact ht
  | add a b iha ihb =>
    intro s t hs ht; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs ⊢
    rcases hs with (hs | hs) | rfl
    · exact Or.inl (Or.inl (iha hs ht))
    · exact Or.inl (Or.inr (ihb hs ht))
    · simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht; tauto
  | mul a b iha ihb =>
    intro s t hs ht; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs ⊢
    rcases hs with (hs | hs) | rfl
    · exact Or.inl (Or.inl (iha hs ht))
    · exact Or.inl (Or.inr (ihb hs ht))
    · simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht; tauto
  | neg a ih => intro s t hs ht; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs ⊢
                rcases hs with hs | rfl
                · exact Or.inl (ih hs ht)
                · simpa [Expr.allSub] using ht
  | inv a ih => intro s t hs ht; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs ⊢
                rcases hs with hs | rfl
                · exact Or.inl (ih hs ht)
                · simpa [Expr.allSub] using ht
  | zpow a k ih => intro s t hs ht; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs ⊢
                   rcases hs with hs | rfl
                   · exact Or.inl (ih hs ht)
                   · simpa [Expr.allSub] using ht
  | exp a ih => intro s t hs ht; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs ⊢
                rcases hs with hs | rfl
                · exact Or.inl (ih hs ht)
                · simpa [Expr.allSub] using ht
  | log a ih => intro s t hs ht; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs ⊢
                rcases hs with hs | rfl
                · exact Or.inl (ih hs ht)
                · simpa [Expr.allSub] using ht

theorem mem_trans {e s t : Expr} (hs : s ∈ e.subterms) (ht : t ∈ s.subterms) : t ∈ e.subterms :=
  Expr.mem_subterms.mpr (trans (Expr.mem_subterms.mp hs) (Expr.mem_subterms.mp ht))

theorem mem_self (e : Expr) : e ∈ e.subterms := Expr.mem_subterms.mpr (self_mem e)

/-- A child is a subterm. -/
theorem child_mem {e c : Expr} (hc : c ∈ e.children) : c ∈ e.subterms := by
  rw [Expr.mem_subterms]
  cases e <;> simp [Expr.children] at hc <;>
    (try rcases hc with rfl | rfl) <;>
    simp [Expr.allSub, self_mem]

end ExprSub

/-- `Defined` passes to subterms, as the local conditions. -/
theorem localOK_of_mem {L : Type u} [Field L] [Differential L] {S : ExpLog L} {X : L} {e s : Expr}
    (hdef : e.Defined S X) (hs : s ∈ e.subterms) : s.LocalOK S X :=
  (Expr.defined_iff S X e).mp hdef s hs

/-! ## The radicand's value (F2) -/

/-- `toLvl0` preserves values, under any ring hom that reads `x` and the atoms (among the
radicand's subterms) correctly. -/
theorem toLvl0_eval {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)
    (ev : Lvl 0 →+* L) (xv : Option (Lvl 0)) (atom : Expr → Option (Lvl 0))
    (hx : ∀ w, xv = some w → ev w = X) :
    ∀ (a : Expr) (av : Lvl 0), (∀ s ∈ a.subterms, ∀ w, atom s = some w → ev w = s.eval S X) →
      toLvl0 xv atom a = some av → ev av = a.eval S X := by
  intro a
  induction a with
  | x =>
    intro av hatom h; unfold toLvl0 at h
    rcases hA : atom .x with _ | w <;> simp only [hA, Option.orElse] at h
    · exact (hx av h).trans rfl
    · cases h; exact hatom _ (ExprSub.mem_self _) _ hA
  | rat q =>
    intro av hatom h; unfold toLvl0 at h
    rcases hA : atom (.rat q) with _ | w <;> simp only [hA, Option.orElse] at h
    · cases h; simp [Expr.eval]
    · cases h; exact hatom _ (ExprSub.mem_self _) _ hA
  | add a b iha ihb =>
    intro av hatom h; unfold toLvl0 at h
    rcases hA : atom (.add a b) with _ | w <;> simp only [hA, Option.orElse] at h
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      have h1 := iha va (fun s hs => hatom s (Expr.mem_subterms_add.mpr (Or.inr (Or.inl hs)))) ha
      have h2 := ihb vb (fun s hs => hatom s (Expr.mem_subterms_add.mpr (Or.inr (Or.inr hs)))) hb
      simp [Expr.eval, h1, h2]
    · cases h; exact hatom _ (ExprSub.mem_self _) _ hA
  | mul a b iha ihb =>
    intro av hatom h; unfold toLvl0 at h
    rcases hA : atom (.mul a b) with _ | w <;> simp only [hA, Option.orElse] at h
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      have h1 := iha va (fun s hs => hatom s (Expr.mem_subterms_mul.mpr (Or.inr (Or.inl hs)))) ha
      have h2 := ihb vb (fun s hs => hatom s (Expr.mem_subterms_mul.mpr (Or.inr (Or.inr hs)))) hb
      simp [Expr.eval, h1, h2]
    · cases h; exact hatom _ (ExprSub.mem_self _) _ hA
  | neg a iha =>
    intro av hatom h; unfold toLvl0 at h
    rcases hA : atom (.neg a) with _ | w <;> simp only [hA, Option.orElse] at h
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      have h1 := iha va (fun s hs => hatom s (ExprSub.mem_trans
        (ExprSub.child_mem (by simp [Expr.children])) hs)) ha
      simp [Expr.eval, h1]
    · cases h; exact hatom _ (ExprSub.mem_self _) _ hA
  | inv a iha =>
    intro av hatom h; unfold toLvl0 at h
    rcases hA : atom (.inv a) with _ | w <;> simp only [hA, Option.orElse] at h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, h⟩ := h
      split_ifs at h
      simp only [pure, Option.some.injEq] at h; subst h
      have h1 := iha va (fun s hs => hatom s (ExprSub.mem_trans
        (ExprSub.child_mem (by simp [Expr.children])) hs)) ha
      simp [Expr.eval, h1, map_inv₀]
    · cases h; exact hatom _ (ExprSub.mem_self _) _ hA
  | zpow a k iha =>
    intro av hatom h; unfold toLvl0 at h
    rcases hA : atom (.zpow a k) with _ | w <;> simp only [hA, Option.orElse] at h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, h⟩ := h
      split_ifs at h
      simp only [pure, Option.some.injEq] at h; subst h
      have h1 := iha va (fun s hs => hatom s (ExprSub.mem_trans
        (ExprSub.child_mem (by simp [Expr.children])) hs)) ha
      simp [Expr.eval, h1, map_zpow₀]
    · cases h; exact hatom _ (ExprSub.mem_self _) _ hA
  | exp a _ =>
    intro av hatom h; unfold toLvl0 at h; exact hatom _ (ExprSub.mem_self _) _ h
  | log a _ =>
    intro av hatom h; unfold toLvl0 at h; exact hatom _ (ExprSub.mem_self _) _ h

/-! ## Visibility -/

theorem mem_visible_self (isAtom : Expr → Bool) (e : Expr) : e ∈ visible isAtom e := by
  cases e <;> simp only [visible] <;> (try split_ifs) <;> simp

theorem visible_sub (isAtom : Expr → Bool) : ∀ (e s : Expr), s ∈ visible isAtom e → s ∈ e.subterms := by
  intro e
  induction e with
  | x => intro s hs; simp [visible] at hs; subst hs; exact ExprSub.mem_self _
  | rat q => intro s hs; simp [visible] at hs; subst hs; exact ExprSub.mem_self _
  | add a b iha ihb =>
    intro s hs; simp only [visible] at hs; split_ifs at hs
    · simp at hs; subst hs; exact ExprSub.mem_self _
    · simp only [List.mem_cons, List.mem_append] at hs
      rcases hs with rfl | hs | hs
      · exact ExprSub.mem_self _
      · exact Expr.mem_subterms_add.mpr (Or.inr (Or.inl (iha s hs)))
      · exact Expr.mem_subterms_add.mpr (Or.inr (Or.inr (ihb s hs)))
  | mul a b iha ihb =>
    intro s hs; simp only [visible] at hs; split_ifs at hs
    · simp at hs; subst hs; exact ExprSub.mem_self _
    · simp only [List.mem_cons, List.mem_append] at hs
      rcases hs with rfl | hs | hs
      · exact ExprSub.mem_self _
      · exact Expr.mem_subterms_mul.mpr (Or.inr (Or.inl (iha s hs)))
      · exact Expr.mem_subterms_mul.mpr (Or.inr (Or.inr (ihb s hs)))
  | neg a iha =>
    intro s hs; simp only [visible] at hs; split_ifs at hs
    · simp at hs; subst hs; exact ExprSub.mem_self _
    · simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ExprSub.mem_self _
      · exact ExprSub.mem_trans (ExprSub.child_mem (by simp [Expr.children])) (iha s hs)
  | inv a iha =>
    intro s hs; simp only [visible] at hs; split_ifs at hs
    · simp at hs; subst hs; exact ExprSub.mem_self _
    · simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ExprSub.mem_self _
      · exact ExprSub.mem_trans (ExprSub.child_mem (by simp [Expr.children])) (iha s hs)
  | zpow a k iha =>
    intro s hs; simp only [visible] at hs; split_ifs at hs
    · simp at hs; subst hs; exact ExprSub.mem_self _
    · simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ExprSub.mem_self _
      · exact ExprSub.mem_trans (ExprSub.child_mem (by simp [Expr.children])) (iha s hs)
  | exp a iha =>
    intro s hs; simp only [visible] at hs; split_ifs at hs
    · simp at hs; subst hs; exact ExprSub.mem_self _
    · simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ExprSub.mem_self _
      · exact ExprSub.mem_trans (ExprSub.child_mem (by simp [Expr.children])) (iha s hs)
  | log a iha =>
    intro s hs; simp only [visible] at hs; split_ifs at hs
    · simp at hs; subst hs; exact ExprSub.mem_self _
    · simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ExprSub.mem_self _
      · exact ExprSub.mem_trans (ExprSub.child_mem (by simp [Expr.children])) (iha s hs)

/-- Every subterm is visible or inside an atom (in a child's subterms). -/
theorem visible_or_inside (isAtom : Expr → Bool) : ∀ (e s : Expr), s ∈ e.subterms →
    s ∈ visible isAtom e ∨
      ∃ t ∈ e.subterms, isAtom t = true ∧ ∃ c ∈ t.children, s ∈ c.subterms := by
  intro e
  induction e with
  | x => intro s hs; left; rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs
         exact mem_visible_self _ _
  | rat q => intro s hs; left; rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs
             exact mem_visible_self _ _
  | add a b iha ihb =>
    intro s hs
    rcases Expr.mem_subterms_add.mp hs with rfl | hs | hs
    · exact Or.inl (mem_visible_self _ _)
    all_goals
      by_cases hA : isAtom (.add a b) = true
      · exact Or.inr ⟨_, ExprSub.mem_self _, hA, by
          first | exact ⟨a, by simp [Expr.children], hs⟩ | exact ⟨b, by simp [Expr.children], hs⟩⟩
    · rcases iha s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, Expr.mem_subterms_add.mpr (Or.inr (Or.inl ht)), h1, h2⟩
    · rcases ihb s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, Expr.mem_subterms_add.mpr (Or.inr (Or.inr ht)), h1, h2⟩
  | mul a b iha ihb =>
    intro s hs
    rcases Expr.mem_subterms_mul.mp hs with rfl | hs | hs
    · exact Or.inl (mem_visible_self _ _)
    all_goals
      by_cases hA : isAtom (.mul a b) = true
      · exact Or.inr ⟨_, ExprSub.mem_self _, hA, by
          first | exact ⟨a, by simp [Expr.children], hs⟩ | exact ⟨b, by simp [Expr.children], hs⟩⟩
    · rcases iha s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, Expr.mem_subterms_mul.mpr (Or.inr (Or.inl ht)), h1, h2⟩
    · rcases ihb s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, Expr.mem_subterms_mul.mpr (Or.inr (Or.inr ht)), h1, h2⟩
  | neg a iha =>
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .neg z) (by rfl)).mp hs with rfl | hs
    · exact Or.inl (mem_visible_self _ _)
    by_cases hA : isAtom (.neg a) = true
    · exact Or.inr ⟨_, ExprSub.mem_self _, hA, a, by simp [Expr.children], hs⟩
    · rcases iha s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, ExprSub.mem_trans (ExprSub.mem_trans (ExprSub.mem_self _)
          (ExprSub.child_mem (e := .neg a) (by simp [Expr.children]))) ht, h1, h2⟩
  | inv a iha =>
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .inv z) (by rfl)).mp hs with rfl | hs
    · exact Or.inl (mem_visible_self _ _)
    by_cases hA : isAtom (.inv a) = true
    · exact Or.inr ⟨_, ExprSub.mem_self _, hA, a, by simp [Expr.children], hs⟩
    · rcases iha s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, ExprSub.mem_trans (ExprSub.mem_trans (ExprSub.mem_self _)
          (ExprSub.child_mem (e := .inv a) (by simp [Expr.children]))) ht, h1, h2⟩
  | zpow a k iha =>
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .zpow z k) (by rfl)).mp hs with rfl | hs
    · exact Or.inl (mem_visible_self _ _)
    by_cases hA : isAtom (.zpow a k) = true
    · exact Or.inr ⟨_, ExprSub.mem_self _, hA, a, by simp [Expr.children], hs⟩
    · rcases iha s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, ExprSub.mem_trans (ExprSub.mem_trans (ExprSub.mem_self _)
          (ExprSub.child_mem (e := .zpow a k) (by simp [Expr.children]))) ht, h1, h2⟩
  | exp a iha =>
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .exp z) (by rfl)).mp hs with rfl | hs
    · exact Or.inl (mem_visible_self _ _)
    by_cases hA : isAtom (.exp a) = true
    · exact Or.inr ⟨_, ExprSub.mem_self _, hA, a, by simp [Expr.children], hs⟩
    · rcases iha s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, ExprSub.mem_trans (ExprSub.mem_trans (ExprSub.mem_self _)
          (ExprSub.child_mem (e := .exp a) (by simp [Expr.children]))) ht, h1, h2⟩
  | log a iha =>
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .log z) (by rfl)).mp hs with rfl | hs
    · exact Or.inl (mem_visible_self _ _)
    by_cases hA : isAtom (.log a) = true
    · exact Or.inr ⟨_, ExprSub.mem_self _, hA, a, by simp [Expr.children], hs⟩
    · rcases iha s hs with h | ⟨t, ht, h1, h2⟩
      · left; simp only [visible, hA]; simp [h]
      · exact Or.inr ⟨t, ExprSub.mem_trans (ExprSub.mem_trans (ExprSub.mem_self _)
          (ExprSub.child_mem (e := .log a) (by simp [Expr.children]))) ht, h1, h2⟩

end Risch.Route

import Draft
namespace Risch.Display.Atoms
open Risch Risch.Printed Risch.Display CPoly

theorem same_eq : ∀ {a b : DExpr}, same a b = true → a = b := by
  intro a
  induction a with
  | add a b iha ihb | mul a b iha ihb =>
    intro c h; cases c <;> simp [same] at h; rw [iha h.1, ihb h.2]
  | zpow a k ih | rpow a k ih => intro c h; cases c <;> simp [same] at h; rw [ih h.1, h.2]
  | x | pi | y | algRoot _ _ => intro c h; cases c <;> simp [same] at h ⊢
  | param i | rat i => intro c h; cases c <;> simp [same] at h ⊢; exact h
  | _ a ih => intro c h; cases c <;> simp [same] at h; rw [ih h]

theorem sameC_eq {c c' : Cond} (h : sameC c c' = true) : c = c' := by
  cases c <;> cases c' <;> simp [sameC] at h <;> rw [same_eq h]

section
variable {n : ℕ} (ρ : Fin n → ℝ)
noncomputable def ev : Pol n →+* ℝ := CMvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ρ
theorem ev_eq (p : Pol n) : ev ρ p = CMvPolynomial.aeval ρ p := rfl
@[simp] theorem ev_X (i : Fin n) : ev ρ (CMvPolynomial.X i) = ρ i := by rw [ev_eq, CMvPolynomial.aeval_X]
@[simp] theorem ev_C (c : ℚ) : ev ρ (CMvPolynomial.C c) = c := by rw [ev_eq, CMvPolynomial.aeval_C]; rfl

variable {ρ} {B : List (Pol n)}
theorem pw_add : ∀ (B : List (Pol n)) (e f : List ℕ), ev ρ (pw B (addE e f)) = ev ρ (pw B e) * ev ρ (pw B f)
  | [], e, f => by simp [pw]
  | b :: B, [], f => by simp [pw, addE]
  | b :: B, e :: E, [] => by simp [pw, addE]
  | b :: B, e :: E, f :: F => by
    have ih := pw_add B E F
    simp only [addE, pw]
    split_ifs <;> simp_all [pow_add] <;> ring
theorem pw_cons (b : Pol n) (B : List (Pol n)) (e : ℕ) (E : List ℕ) :
    ev ρ (pw (b :: B) (e :: E)) = ev ρ b ^ e * ev ρ (pw B E) := by
  simp only [pw]; split_ifs with h <;> simp [h]
/-- `e + (f − e) = f + (e − f)`. -/
theorem pw_max : ∀ (B : List (Pol n)) (e f : List ℕ),
    ev ρ (pw B e) * ev ρ (pw B (subE f e)) = ev ρ (pw B f) * ev ρ (pw B (subE e f))
  | [], e, f => by simp [pw]
  | b :: B, [], [] => by simp [pw, subE]
  | b :: B, [], f :: F => by simp [pw, subE]
  | b :: B, e :: E, [] => by simp [pw, subE]
  | b :: B, e :: E, f :: F => by
    have ih := pw_max B E F
    simp only [subE, pw_cons]
    have h : ev ρ b ^ e * ev ρ b ^ (f - e) = ev ρ b ^ f * ev ρ b ^ (e - f) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination (ev ρ (pw B E) * ev ρ (pw B (subE F E))) * h + (ev ρ b ^ f * ev ρ b ^ (e - f)) * ih
/-- Factors used by `f − e` are used by `f`. -/
theorem pw_sub : ∀ (B : List (Pol n)) (e f : List ℕ), ev ρ (pw B f) ≠ 0 → ev ρ (pw B (subE f e)) ≠ 0
  | [], e, f => by simp [pw]
  | b :: B, e, [] => by cases e <;> simp [pw, subE]
  | b :: B, [], f :: F => by simp [subE]
  | b :: B, e :: E, f :: F => by
    intro h
    rw [pw_cons] at h
    simp only [subE, pw_cons]
    refine mul_ne_zero ?_ (pw_sub B E F (right_ne_zero_of_mul h))
    by_cases hf : f - e = 0
    · simp [hf]
    · exact pow_ne_zero _ fun hb => left_ne_zero_of_mul h (by rw [hb, zero_pow (by omega)])
theorem pw_scale : ∀ (B : List (Pol n)) (e : List ℕ) (k : ℕ), ev ρ (pw B (e.map (k * ·))) = ev ρ (pw B e) ^ k
  | [], e, k => by simp [pw]
  | b :: B, [], k => by simp [pw]
  | b :: B, e :: E, k => by
    rw [List.map_cons, pw_cons, pw_cons, pw_scale B E k, mul_pow, ← pow_mul, mul_comm k e]
theorem fac_spec {p : Pol n} {c : ℚ} {f : List ℕ} (h : fac B p = some (c, f)) :
    c ≠ 0 ∧ ev ρ p = c * ev ρ (pw B f) := by
  unfold fac at h; dsimp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  refine ⟨hc.1, ?_⟩
  conv_lhs => rw [hc.2]
  rw [_root_.map_mul, ev_C]

/-- `v` has a nonzero denominator at the point and the value `x`. -/
def Good (ρ : Fin n → ℝ) (B : List (Pol n)) (v : Fr n) (x : ℝ) : Prop :=
  ev ρ (pw B v.den) ≠ 0 ∧ ev ρ v.num = x * ev ρ (pw B v.den)
theorem Good.ofP (p : Pol n) : Good ρ B (.ofP p) (ev ρ p) := by cases B <;> simp [Good, Fr.ofP, pw]
theorem Good.X (i : Fin n) : Good ρ B (.ofP (CMvPolynomial.X i)) (ρ i) := by
  simpa using Good.ofP (ρ := ρ) (B := B) (CMvPolynomial.X i)
theorem Good.zero {v : Fr n} {x : ℝ} (h : Good ρ B v x) (h0 : ev ρ v.num = 0) : x = 0 := by
  rw [h.2] at h0; exact (mul_eq_zero.mp h0).resolve_right h.1

/-! ### Rules -/
/-- Every rule is true at the point. -/
def ROk (ρ : Fin n → ℝ) (B : List (Pol n)) (Rs : List (Rule n)) : Prop := ∀ r ∈ Rs, Good ρ B r.v (ρ r.i ^ r.L)
variable {Rs : List (Rule n)}
theorem Good.red1 {a v : Fr n} {x : ℝ} {r : Rule n} (h : Good ρ B a x) (hr : Good ρ B r.v (ρ r.i ^ r.L))
    (hv : Fr.red1 B a r = some v) : Good ρ B v x := by
  unfold Fr.red1 at hv
  split_ifs at hv with h1
  dsimp only at hv
  split_ifs at hv with h2
  simp only [Option.some.injEq] at hv; subst hv
  rw [beq_iff_eq] at h2
  generalize Fr.part a.num r.i r.L = q at h2 ⊢
  have e := congrArg (ev ρ) h2
  simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, ev_X] at e
  refine ⟨by rw [pw_add]; exact mul_ne_zero h.1 hr.1, ?_⟩
  simp only [_root_.map_add, _root_.map_mul, pw_add, hr.2]
  rw [h.2] at e; linear_combination -(ev ρ (pw B r.v.den)) * e
theorem Good.red {x : ℝ} : ∀ (k : ℕ) {Rs : List (Rule n)} {a : Fr n}, ROk ρ B Rs → Good ρ B a x →
    Good ρ B (Fr.red B Rs k a) x
  | 0, _, _, _, h => h
  | k + 1, Rs, a, hR, h => by
    unfold Fr.red
    split
    · rename_i a' ha
      obtain ⟨r, hr, hv⟩ := List.exists_of_findSome?_eq_some ha
      exact Good.red k hR (h.red1 (hR r hr) hv)
    · exact h
theorem Good.nf {a : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B a x) : Good ρ B (a.nf B Rs) x := h.red _ hR
theorem red_den : ∀ (k : ℕ) {Rs : List (Rule n)} {a : Fr n}, (∀ r ∈ Rs, r.v.den = []) → a.den = [] →
    (Fr.red B Rs k a).den = []
  | 0, _, _, _, h => h
  | k + 1, Rs, a, hR, h => by
    unfold Fr.red
    split
    · rename_i a' ha
      obtain ⟨r, hr, hv⟩ := List.exists_of_findSome?_eq_some ha
      refine red_den k hR ?_
      unfold Fr.red1 at hv
      split_ifs at hv; dsimp only at hv; split_ifs at hv
      simp only [Option.some.injEq] at hv; subst hv
      simp [h, hR r hr, addE]
    · exact h
theorem ev_nfP (hR : ROk ρ B Rs) (p : Pol n) : ev ρ (Fr.nfP B Rs p) = ev ρ p := by
  have h := (Good.ofP (ρ := ρ) (B := B) p).red 100000 (Rs := Rs.filter fun r => r.v.den.isEmpty)
    fun r hr => hR r (List.mem_of_mem_filter hr)
  have hd := red_den (B := B) 100000 (Rs := Rs.filter fun r => r.v.den.isEmpty) (a := Fr.ofP p)
    (fun r hr => by simpa using (List.mem_filter.mp hr).2) rfl
  have := h.2; rw [hd] at this
  unfold Fr.nfP; unfold Fr.ofP at this
  rw [this]; cases B <;> simp [pw]
theorem ev_powP (hR : ROk ρ B Rs) (p : Pol n) : ∀ k : ℕ, ev ρ (Fr.powP B Rs p k) = ev ρ p ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [Fr.powP]
    | succ k =>
      unfold Fr.powP; dsimp only
      split_ifs with h
      · rw [ev_nfP hR, _root_.map_mul, ih _ (by omega), ← pow_add]; congr 1; omega
      · rw [ev_nfP hR, _root_.map_mul, ev_nfP hR, _root_.map_mul, ih _ (by omega), ih _ (by omega), ← pow_add,
          ← pow_succ']; congr 1; omega
theorem ev_pwN (hR : ROk ρ B Rs) : ∀ (C : List (Pol n)) (e : List ℕ), ev ρ (Fr.pwN B Rs C e) = ev ρ (pw C e)
  | [], e => by simp [Fr.pwN, pw]
  | b :: C, [] => by simp [Fr.pwN, pw]
  | b :: C, e :: E => by
    simp only [Fr.pwN, pw]
    split_ifs
    · exact ev_pwN hR C E
    · rw [ev_nfP hR, _root_.map_mul, _root_.map_mul, _root_.map_pow, ev_powP hR, ev_pwN hR C E]

theorem Good.add {v w : Fr n} {x y : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (k : Good ρ B w y) :
    Good ρ B (Fr.add B Rs v w) (x + y) := by
  have hm := pw_max (ρ := ρ) B v.den w.den
  refine Good.nf hR ⟨?_, ?_⟩
  · simp only [pw_add]; exact mul_ne_zero h.1 (pw_sub B _ _ k.1)
  · simp only [pw_add, _root_.map_add, _root_.map_mul, ev_pwN hR, h.2, k.2]; linear_combination -y * hm
theorem Good.mul {v w : Fr n} {x y : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (k : Good ρ B w y) :
    Good ρ B (Fr.mul B Rs v w) (x * y) := by
  refine Good.nf hR ?_
  simp only [Good, pw_add, _root_.map_mul, h.2, k.2]
  exact ⟨mul_ne_zero h.1 k.1, by ring⟩
theorem Good.neg {v : Fr n} {x : ℝ} (h : Good ρ B v x) : Good ρ B v.neg (-x) :=
  ⟨h.1, by simp only [Fr.neg, _root_.map_neg, h.2]; ring⟩
theorem Good.inv {v w : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (hx : x ≠ 0)
    (hw : Fr.inv B Rs v = some w) : Good ρ B w x⁻¹ := by
  obtain ⟨⟨c, f⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨hc, e⟩ := fac_spec (ρ := ρ) hf
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h0 : ev ρ v.num ≠ 0 := by rw [h.2]; exact mul_ne_zero hx h.1
  rw [e] at h0
  refine ⟨right_ne_zero_of_mul h0, ?_⟩
  simp only [_root_.map_mul, ev_C, ev_pwN hR]; push_cast
  have := h.2; rw [e] at this
  field_simp; linear_combination -this
theorem Good.pow {v : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (k : ℕ) :
    Good ρ B (Fr.pow B Rs v k) (x ^ k) := by
  refine Good.nf hR ?_
  simp only [Good, pw_scale, ev_powP hR, h.2, mul_pow, and_true]; exact pow_ne_zero _ h.1
theorem Good.zpow {v w : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (k : ℤ) (hx : 0 ≤ k ∨ x ≠ 0)
    (hw : Fr.zpow B Rs v k = some w) : Good ρ B w (x ^ k) := by
  unfold Fr.zpow at hw
  split_ifs at hw with hk
  · simp only [Option.some.injEq] at hw; subst hw
    have := h.pow hR k.toNat
    rwa [← zpow_natCast, Int.toNat_of_nonneg hk] at this
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hw
    have := (h.inv hR (hx.resolve_left hk) hu).pow hR (-k).toNat
    rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow, zpow_neg, inv_inv] at this
theorem Good.hyp {v w : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v (Real.exp x))
    (b : Bool) (hw : Fr.hyp B Rs b v = some w) : Good ρ B w (if b then Real.cosh x else Real.sinh x) := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hi := h.inv hR (Real.exp_pos x).ne' hu
  have hc : Good ρ B (.ofP (CMvPolynomial.C (1 / 2 : ℚ))) (1 / 2 : ℝ) := by
    have := Good.ofP (ρ := ρ) (B := B) (CMvPolynomial.C (1 / 2 : ℚ)); rw [ev_C] at this; simpa using this
  cases b
  · have := hc.mul hR (h.add hR hi.neg)
    simp only [Bool.false_eq_true, ite_false]
    rw [Real.sinh_eq, Real.exp_neg]; convert this using 1; ring
  · have := hc.mul hR (h.add hR hi)
    simp only [ite_true]
    rw [Real.cosh_eq, Real.exp_neg]; convert this using 1; ring
end

section
variable {A S : List DExpr} {B : List (Pol A.length)} {Rs : List (Rule A.length)} {env : ℕ → ℝ} {t : ℝ}
/-- The atoms' values. -/
noncomputable def pt (A : List DExpr) (env : ℕ → ℝ) (t : ℝ) (i : Fin A.length) : ℝ := (A.get i).val env t

theorem look_eq {e : DExpr} {i : Fin A.length} (h : look A e = some i) : A.get i = e := by
  have := List.find?_some h; exact same_eq this

theorem good_at (hR : ROk (pt A env t) B Rs) (i : Fin A.length) :
    Good (pt A env t) B (Fr.nf B Rs (at' A i)) ((A.get i).val env t) :=
  Good.nf hR (Good.X (ρ := pt A env t) (B := B) i)
theorem good_look {e : DExpr} {i : Fin A.length} (h : look A e = some i) :
    Good (pt A env t) B (at' A i) (e.val env t) := by
  have := Good.X (ρ := pt A env t) (B := B) i; rwa [pt, look_eq h] at this

theorem lookPow_spec {a : DExpr} {q : ℚ} {i : Fin A.length} {k : ℤ} (h : lookPow A a q = some (i, k)) :
    ∃ r : ℚ, A.get i = .rpow a r ∧ q = k * r := by
  obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some h
  split at hj
  · rename_i b r e
    split_ifs at hj with hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    refine ⟨r, by rw [e, same_eq hc.1.1], ?_⟩
    have : ((q / r).num : ℚ) = q / r := Rat.coe_int_num_of_den_eq_one hc.2
    rw [this]; field_simp [hc.1.2]
  · exact absurd hj (by simp)

/-- The value encoded: `x` or `1/x`. -/
noncomputable def sg (s : Bool) (x : ℝ) : ℝ := if s then x⁻¹ else x

theorem enc_good (hR : ROk (pt A env t) B Rs) : ∀ (e : DExpr) (s : Bool) (v : Fr A.length), enc A B Rs s e = some v →
    CondsAt env t (defCond e) → (s = true → e.val env t ≠ 0) → Good (pt A env t) B v (sg s (e.val env t)) := by
  have fin : ∀ {s : Bool} {u v : Fr A.length} {x : ℝ}, (if s then Fr.inv B Rs u else some u) = some v →
      Good (pt A env t) B u x → (s = true → x ≠ 0) → Good (pt A env t) B v (sg s x) := by
    intro s u v x h hu hx
    cases s
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h; subst h; simpa [sg] using hu
    · simp only [ite_true] at h; simpa [sg] using hu.inv hR (hx rfl) h
  intro e
  induction e with
  | rat q =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · refine fin h ?_ h0
      have := Good.ofP (ρ := pt A env t) (B := B) (CMvPolynomial.C q); rwa [ev_C] at this
  | add a b iha ihb =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_append] at hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      have hx := iha false x hx hc.1 (by simp); have hy := ihb false y hy hc.2 (by simp)
      simp only [sg, Bool.false_eq_true, ite_false] at hx hy
      exact fin h (hx.add hR hy) h0
  | mul a b iha ihb =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_append] at hc
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      have hx := iha s x hx hc.1 fun hs => left_ne_zero_of_mul (h0 hs)
      have hy := ihb s y hy hc.2 fun hs => right_ne_zero_of_mul (h0 hs)
      have := hx.mul hR hy
      convert this using 1
      cases s <;> simp [sg, DExpr.val, mul_comm]
  | neg a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      have hx := (ih s x hx hc fun hs h1 => h0 hs (by simp [DExpr.val, h1])).neg
      convert hx using 1
      cases s <;> simp [sg, DExpr.val, inv_neg]
  | inv a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_cons] at hc
      have hx := ih (!s) v h hc.2 fun _ => hc.1
      convert hx using 1
      cases s <;> simp [sg, DExpr.val]
  | zpow a k ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_append] at hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      have hx := ih false x hx hc.2 (by simp)
      simp only [sg, Bool.false_eq_true, ite_false] at hx
      have hk : 0 ≤ k ∨ a.val env t ≠ 0 := by
        by_cases hk : 0 ≤ k
        · exact Or.inl hk
        · right
          have := hc.1; simp only [show k < 0 by omega, ite_true] at this
          exact this (.ne0 a) (by simp)
      cases s
      · simpa [sg, DExpr.val] using hx.zpow hR k hk (by simpa using h)
      · have h1 : 0 ≤ -k ∨ a.val env t ≠ 0 := by
          by_cases h2 : k = 0
          · left; omega
          · right; intro h3; exact h0 rfl (by simp [DExpr.val, h3, zero_zpow _ h2])
        have := hx.zpow hR (-k) h1 (by simpa using h)
        simpa [sg, DExpr.val] using this
  | rpow a q ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_cons] at hc
      have ha : 0 < a.val env t := hc.1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨i, k, hik, h⟩ := h
      obtain ⟨r, hr, hq⟩ := lookPow_spec hik
      have g := Good.X (ρ := pt A env t) (B := B) i
      rw [pt, hr] at g
      have e : (a.val env t) ^ (q : ℝ) = ((a.val env t) ^ (r : ℝ)) ^ k := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul ha.le, hq]; push_cast; ring_nf
      have := g.zpow hR _ (Or.inr (Real.rpow_pos_of_pos ha _).ne') h
      convert this using 1
      show sg s ((a.val env t) ^ (q : ℝ)) = ((a.val env t) ^ (r : ℝ)) ^ _
      cases s <;> simp [sg, e]
  | tan a ih | cot a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_cons] at hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, j, hj, u, hu, h⟩ := h
      exact fin h ((good_look hi).mul hR ((good_look hj).inv hR hc.1 hu)) h0
  | sec a ih | csc a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_cons] at hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, u, hu, h⟩ := h
      exact fin h ((good_look hi).inv hR hc.1 hu) h0
  | sinh a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, u, hs, h⟩ := h
      have s' := ((good_look (B := B) (env := env) (t := t) hi).hyp hR false hs)
      simp only [Bool.false_eq_true, ite_false] at s'
      exact fin h s' h0
  | cosh a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, u, hc', h⟩ := h
      have c' := ((good_look (B := B) (env := env) (t := t) hi).hyp hR true hc')
      simp only [ite_true] at c'
      exact fin h c' h0
  | tanh a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, u1, hs, u2, hc', u, hu, h⟩ := h
      have s' := ((good_look (B := B) (env := env) (t := t) hi).hyp hR false hs)
      simp only [Bool.false_eq_true, ite_false] at s'
      have c' := ((good_look (B := B) (env := env) (t := t) hi).hyp hR true hc')
      simp only [ite_true] at c'
      refine fin h ?_ h0
      show Good _ _ _ (Real.tanh _)
      rw [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]; exact s'.mul hR (c'.inv hR (Real.cosh_pos _).ne' hu)
  | sech a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, u2, hc', u, hu, h⟩ := h
      have c' := ((good_look (B := B) (env := env) (t := t) hi).hyp hR true hc')
      simp only [ite_true] at c'
      exact fin h (c'.inv hR (Real.cosh_pos _).ne' hu) h0
  | coth a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_cons] at hc
      have hs0 : Real.sinh (a.val env t) ≠ 0 := fun h => hc.1 (Real.sinh_eq_zero.mp h)
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, u2, hc', u1, hs, u, hu, h⟩ := h
      have s' := ((good_look (B := B) (env := env) (t := t) hi).hyp hR false hs)
      simp only [Bool.false_eq_true, ite_false] at s'
      have c' := ((good_look (B := B) (env := env) (t := t) hi).hyp hR true hc')
      simp only [ite_true] at c'
      refine fin h ?_ h0
      show Good _ _ _ (Real.tanh _)⁻¹
      rw [Real.tanh_eq_sinh_div_cosh, inv_div, div_eq_mul_inv]; exact c'.mul hR (s'.inv hR hs0 hu)
  | csch a ih =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · rw [defCond, condsAt_cons] at hc
      have hs0 : Real.sinh (a.val env t) ≠ 0 := fun h => hc.1 (Real.sinh_eq_zero.mp h)
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, u1, hs, u, hu, h⟩ := h
      have s' := ((good_look (B := B) (env := env) (t := t) hi).hyp hR false hs)
      simp only [Bool.false_eq_true, ite_false] at s'
      exact fin h (s'.inv hR hs0 hu) h0
  | _ =>
    intro s v h hc h0; unfold enc at h; dsimp only at h; split at h
    · rename_i i hi; have g := good_at hR i; rw [look_eq hi] at g; exact fin h g h0
    · exact absurd h (by simp)

theorem enc_good' (hR : ROk (pt A env t) B Rs) {e : DExpr} {v : Fr A.length} (h : enc A B Rs false e = some v)
    (hc : CondsAt env t (defCond e)) : Good (pt A env t) B v (e.val env t) := by
  simpa [sg] using enc_good hR e false v h hc (by simp)

/-! ## The steps -/

/-- The atoms' and the assumed-positive formulas' conditions at `t`. -/
def AOk (A : List DExpr) (env : ℕ → ℝ) (t : ℝ) : Prop := ∀ a ∈ A, CondsAt env t (defCond a)

theorem logOf_spec {e b : DExpr} (h : logOf e = some b) (hc : CondsAt env t (defCond e)) :
    0 < e.val env t ∧ Real.log (e.val env t) = b.val env t ∧ CondsAt env t (defCond b) := by
  cases e <;> simp only [logOf, Option.some.injEq, reduceCtorEq] at h
  · rename_i a q; subst h
    rw [defCond, condsAt_cons] at hc
    have ha : 0 < a.val env t := hc.1
    refine ⟨Real.rpow_pos_of_pos ha _, Real.log_rpow ha _, ?_⟩
    simp only [defCond, List.nil_append]; exact condsAt_cons.mpr hc
  · subst h; exact ⟨Real.exp_pos _, Real.log_exp _, hc⟩


theorem rot_spec {n : ℕ} {ρ : Fin n → ℝ} {c s : Pol n} {θ : ℝ} (hc : ev ρ c = Real.cos θ) (hs : ev ρ s = Real.sin θ) :
    ∀ k : ℕ, ev ρ (rot c s k).1 = Real.cos (k * θ) ∧ ev ρ (rot c s k).2 = Real.sin (k * θ) := by
  intro k
  induction k with
  | zero => simp [rot]
  | succ k ih =>
    simp only [rot, _root_.map_sub, _root_.map_add, _root_.map_mul, ih.1, ih.2, hc, hs]
    push_cast; rw [add_mul, one_mul, Real.cos_add, Real.sin_add]; exact ⟨rfl, rfl⟩

theorem atom_conds (hA : AOk A env t) (i : Fin A.length) : CondsAt env t (defCond (A.get i)) := hA _ (List.get_mem A i)

theorem eqE_sound (hR : ROk (pt A env t) B Rs) {a b : DExpr} (h : eqE A B Rs a b = true)
    (ha : CondsAt env t (defCond a)) (hb : CondsAt env t (defCond b)) : a.val env t = b.val env t := by
  simp only [eqE, zeroE, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨v, hv, hz⟩ := h
  have := (enc_good' hR hv (by simp only [defCond]; exact condsAt_append.mpr ⟨ha, hb⟩)).zero (by rw [hz]; simp)
  simp only [DExpr.val] at this; exact add_neg_eq_zero.mp this

theorem conds_zpow {a : DExpr} (k : ℤ) (h : CondsAt env t (defCond a)) (h0 : 0 ≤ k ∨ a.val env t ≠ 0) :
    CondsAt env t (defCond (.zpow a k)) := by
  simp only [defCond]
  refine condsAt_append.mpr ⟨?_, h⟩
  split_ifs with hk
  · exact condsAt_cons.mpr ⟨h0.resolve_left (by omega), condsAt_nil⟩
  · exact condsAt_nil

theorem monoE_spec (hA : AOk A env t) : ∀ (ks : List (Fin A.length × ℤ)) (e : DExpr), monoE A ks = some e →
    CondsAt env t (defCond e) ∧ 0 < e.val env t ∧
      ∀ e', logSum A ks = some e' → CondsAt env t (defCond e') ∧ e.val env t = Real.exp (e'.val env t) := by
  intro ks
  induction ks with
  | nil =>
    intro e h; simp only [monoE, Option.some.injEq] at h; subst h
    refine ⟨condsAt_nil, by simp [DExpr.val], fun e' h => ?_⟩
    simp only [logSum, Option.some.injEq] at h; subst h; exact ⟨condsAt_nil, by simp [DExpr.val]⟩
  | cons p ks ih =>
    obtain ⟨i, k⟩ := p
    intro e h
    unfold monoE at h
    split_ifs at h with hi
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨p0, p1, p2⟩ := logOf_spec hb (atom_conds hA i)
    obtain ⟨q0, q1, q2⟩ := ih m hm
    refine ⟨?_, mul_pos (zpow_pos p0 k) q1, fun e' he => ?_⟩
    · simp only [defCond]; exact condsAt_append.mpr ⟨conds_zpow k (atom_conds hA i) (Or.inr p0.ne'), q0⟩
    · simp only [logSum, hb, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff,
        Option.some.injEq] at he
      obtain ⟨e'', he, rfl⟩ := he
      obtain ⟨r0, r1⟩ := q2 e'' he
      refine ⟨by simp only [defCond, List.nil_append]; exact condsAt_append.mpr ⟨p2, r0⟩, ?_⟩
      simp only [DExpr.val, r1, Real.exp_add]
      rw [show ((k : ℚ) : ℝ) = (k : ℝ) by push_cast; rfl, mul_comm (k : ℝ), Real.exp_mul, Real.rpow_intCast, ← p1,
        Real.exp_log p0]

theorem angSum_spec (hA : AOk A env t) : ∀ (js : List (Fin A.length × Fin A.length × ℤ)) (e : DExpr),
    angSum A js = some e → CondsAt env t (defCond e) ∧ ev (pt A env t) (angPol A js).1 = Real.cos (e.val env t) ∧
      ev (pt A env t) (angPol A js).2 = Real.sin (e.val env t) := by
  intro js
  induction js with
  | nil => intro e h; simp only [angSum, Option.some.injEq] at h; subst h
           exact ⟨condsAt_nil, by simp [angPol, DExpr.val], by simp [angPol, DExpr.val]⟩
  | cons p js ih =>
    obtain ⟨s, c, k⟩ := p
    intro e h
    unfold angSum at h
    split at h
    · rename_i b b' hs hc
      split_ifs at h with hbb
      have hbb := same_eq hbb; subst hbb
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨e', he', rfl⟩ := h
      obtain ⟨q0, q1, q2⟩ := ih e' he'
      have cb : CondsAt env t (defCond b) := by have := atom_conds hA s; rwa [hs] at this
      have vs : pt A env t s = Real.sin (b.val env t) := by simp only [pt, hs, DExpr.val]
      have vc : pt A env t c = Real.cos (b.val env t) := by simp only [pt, hc, DExpr.val]
      refine ⟨by simp only [defCond, List.nil_append]; exact condsAt_append.mpr ⟨cb, q0⟩, ?_⟩
      set θ : ℝ := if 0 ≤ k then b.val env t else -b.val env t with hθ
      have hk : (k.natAbs : ℝ) * θ = k * b.val env t := by
        rw [hθ]; split_ifs with h0
        · rw [Nat.cast_natAbs, abs_of_nonneg h0]
        · rw [Nat.cast_natAbs, abs_of_neg (by omega)]; push_cast; ring
      have r := rot_spec (ρ := pt A env t) (c := CMvPolynomial.X c)
        (s := if 0 ≤ k then CMvPolynomial.X s else -CMvPolynomial.X s) (θ := θ)
        (by rw [ev_X, vc, hθ]; split_ifs <;> simp)
        (by rw [hθ]; split_ifs <;> simp [vs]) k.natAbs
      rw [hk] at r
      simp only [angPol, _root_.map_sub, _root_.map_add, _root_.map_mul, r.1, r.2, q1, q2, DExpr.val]
      rw [show ((k : ℚ) : ℝ) = (k : ℝ) by push_cast; rfl, Real.cos_add, Real.sin_add]
      exact ⟨rfl, rfl⟩
    · exact absurd h (by simp)

theorem logArg_spec {e u : DExpr} (h : logArg e = some u) (hc : CondsAt env t (defCond e)) :
    CondsAt env t (defCond u) ∧ u.val env t ≠ 0 ∧ e.val env t = Real.log |u.val env t| := by
  unfold logArg at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    simp only [defCond, condsAt_cons] at hc
    exact ⟨hc.2.2, hc.2.1, rfl⟩
  · simp only [Option.some.injEq] at h; subst h
    simp only [defCond, condsAt_cons] at hc
    refine ⟨hc.2, ?_, by rw [Real.log_abs]; rfl⟩
    exact ne_of_gt hc.1
  · exact absurd h (by simp)

theorem argProd_spec (hA : AOk A env t) : ∀ (ks : List (Fin A.length × ℤ)) (e : DExpr), argProd A ks = some e →
    CondsAt env t (defCond e) ∧ e.val env t ≠ 0 ∧ ev (pt A env t) (sumOf A ks) = Real.log |e.val env t| := by
  intro ks
  induction ks with
  | nil => intro e h; simp only [argProd, Option.some.injEq] at h; subst h
           exact ⟨condsAt_nil, by simp [DExpr.val], by simp [sumOf, DExpr.val]⟩
  | cons p ks ih =>
    obtain ⟨i, k⟩ := p
    intro e h
    simp only [argProd, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, e', he', rfl⟩ := h
    obtain ⟨p0, p1, p2⟩ := logArg_spec hu (atom_conds hA i)
    obtain ⟨q0, q1, q2⟩ := ih e' he'
    refine ⟨?_, mul_ne_zero (zpow_ne_zero _ p1) q1, ?_⟩
    · simp only [defCond]
      refine condsAt_append.mpr ⟨condsAt_append.mpr ⟨?_, p0⟩, q0⟩
      split_ifs
      · exact condsAt_cons.mpr ⟨p1, condsAt_nil⟩
      · exact condsAt_nil
    · simp only [sumOf, _root_.map_add, _root_.map_mul, ev_C, ev_X, q2, DExpr.val]
      rw [abs_mul, Real.log_mul (abs_ne_zero.mpr (zpow_ne_zero _ p1)) (abs_ne_zero.mpr q1), abs_zpow, Real.log_zpow]
      rw [show pt A env t i = _ from p2]; push_cast; rfl

/-! ## The certificate's soundness -/

theorem okE_sound {cs : List Cond} (h : CondsAt env t cs) {a : DExpr} (ha : okE cs a = true) :
    CondsAt env t (defCond a) := by
  intro c hc
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp ha c hc) with h1 | h1
  · unfold constC at h1
    split at h1
    · simpa [Cond.Holds, DExpr.val] using h1
    · simpa [Cond.Holds, DExpr.val] using h1
    · exact absurd h1 (by simp)
  · obtain ⟨c', hc', e⟩ := List.any_eq_true.mp h1
    rw [sameC_eq e]; exact h c' hc'

theorem nn_sound (hp : ∀ w ∈ S, 0 < w.val env t) : ∀ e : DExpr, nn S e = true → CondsAt env t (defCond e) →
    0 ≤ e.val env t := by
  have hS : ∀ e, S.any (same e) = true → 0 ≤ e.val env t := by
    intro e h; obtain ⟨w, hw, h⟩ := List.any_eq_true.mp h; rw [same_eq h]; exact (hp w hw).le
  intro e
  induction e with
  | rat q =>
    intro h _; unfold nn at h; rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact hS _ h
    · simp only [decide_eq_true_eq] at h; show (0 : ℝ) ≤ q; exact_mod_cast h
  | add a b iha ihb | mul a b iha ihb =>
    intro h hc; unfold nn at h; rw [defCond, condsAt_append] at hc
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact hS _ h
    · simp only [Bool.and_eq_true] at h
      first | exact add_nonneg (iha h.1 hc.1) (ihb h.2 hc.2) | exact mul_nonneg (iha h.1 hc.1) (ihb h.2 hc.2)
  | inv a ih =>
    intro h hc; unfold nn at h; rw [defCond, condsAt_cons] at hc
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact hS _ h
    · exact inv_nonneg.mpr (ih h hc.2)
  | zpow a k ih =>
    intro h hc; unfold nn at h; rw [defCond, condsAt_append] at hc
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact hS _ h
    · rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · exact Even.zpow_nonneg (Int.even_iff.mpr (by simpa using h)) _
      · exact zpow_nonneg (ih h hc.2) _
  | rpow a q ih => intro _ hc; rw [defCond, condsAt_cons] at hc; exact Real.rpow_nonneg (le_of_lt hc.1) _
  | exp a _ => intro _ _; exact (Real.exp_pos _).le
  | abs a _ => intro _ _; exact abs_nonneg _
  | cosh a _ => intro _ _; exact (Real.cosh_pos _).le
  | sech a _ => intro _ _; exact inv_nonneg.mpr (Real.cosh_pos _).le
  | _ => intro h _; unfold nn at h; exact hS _ (by simpa using h)

theorem stepR_sound (hA : AOk A env t) (hp : ∀ w ∈ S, 0 < w.val env t) {cs : List Cond} (hcs : CondsAt env t cs)
    (hR : ROk (pt A env t) B Rs) {c : Cert A.length} {r : Rule A.length} (h : stepR A S B cs Rs c = some r) :
    Good (pt A env t) B r.v (pt A env t r.i ^ r.L) := by
  cases c <;> simp only [stepR] at h
  case done => simp at h
  case split => simp at h
  case root i _ =>
    split at h
    · rename_i a r hi
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      have hc := atom_conds hA i
      rw [hi, defCond, condsAt_cons] at hc
      have ha : 0 < a.val env t := hc.1
      have g := (enc_good' hR hu hc.2).zpow hR r.num (Or.inr ha.ne') hw
      convert g using 1
      simp only [pt, hi, DExpr.val]
      show ((a.val env t) ^ (r : ℝ)) ^ r.den = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_intCast]
      congr 1
      have := Rat.mul_den_eq_num r
      exact_mod_cast this
    · simp at h
  case pyth s c _ =>
    split at h
    · rename_i a b hs hc
      split_ifs at h with hab
      have := same_eq hab; subst this
      simp only [Option.some.injEq] at h; subst h
      have := Good.ofP (ρ := pt A env t) (B := B) (1 - CMvPolynomial.X c ^ 2)
      convert this using 1
      simp only [_root_.map_sub, _root_.map_pow, _root_.map_one, ev_X, pt, hs, hc, DExpr.val]
      linarith [Real.sin_sq_add_cos_sq (a.val env t)]
    · simp at h
  case abs i _ =>
    split at h
    · rename_i a hi
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, rfl⟩ := h
      have hc := atom_conds hA i
      rw [hi, defCond, condsAt_cons] at hc
      convert (enc_good' hR hu hc.2).pow hR 2 using 1
      simp only [pt, hi, DExpr.val, sq_abs]
    · simp at h
  case exps i ks _ =>
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, e, he, m, hm, h⟩ := h
    split_ifs at h with hq
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨p0, p1, p2⟩ := logOf_spec hb (atom_conds hA i)
    obtain ⟨q0, q1, q2⟩ := monoE_spec hA ks m hm
    obtain ⟨r0, r1⟩ := q2 e he
    convert enc_good' hR hu q0 using 1
    rw [pow_one, r1, ← eqE_sound hR hq p2 r0, ← p1, Real.exp_log p0]; rfl
  case pow i w m _ =>
    split_ifs at h with hq
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
    obtain ⟨⟨⟨⟨n1, n2⟩, ho⟩, hm⟩, hq⟩ := hq
    have cw := okE_sound hcs ho
    have := eqE_sound hR hq (conds_zpow _ (atom_conds hA i) (Or.inl (by positivity)))
      (conds_zpow _ cw (Or.inl (by positivity)))
    simp only [DExpr.val, zpow_natCast] at this
    convert enc_good' hR hu cw using 1
    rw [pow_one]; exact (pow_left_inj₀ (nn_sound hp _ n1 (atom_conds hA i)) (nn_sound hp _ n2 cw) hm).mp this
  case angle i js _ =>
    split at h
    · rename_i a hi
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, h⟩ := h
      split_ifs at h with hq
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨p0, p1, p2⟩ := angSum_spec hA js b hb
      have hc := atom_conds hA i
      rw [hi] at hc
      have := Good.ofP (ρ := pt A env t) (B := B) (angPol A js).2
      convert this using 1
      rw [pow_one, p2, ← eqE_sound hR hq hc p0, pt, hi]; rfl
    · rename_i a hi
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, h⟩ := h
      split_ifs at h with hq
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨p0, p1, p2⟩ := angSum_spec hA js b hb
      have hc := atom_conds hA i
      rw [hi] at hc
      have := Good.ofP (ρ := pt A env t) (B := B) (angPol A js).1
      convert this using 1
      rw [pow_one, p1, ← eqE_sound hR hq hc p0, pt, hi]; rfl
    · simp at h
  case logs i ks _ =>
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, e, he, h⟩ := h
    split_ifs at h with hq
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨p0, p1, p2⟩ := logArg_spec hu (atom_conds hA i)
    obtain ⟨q0, q1, q2⟩ := argProd_spec hA ks e he
    have := eqE_sound hR hq (conds_zpow _ p0 (Or.inl (by norm_num))) (conds_zpow _ q0 (Or.inl (by norm_num)))
    simp only [DExpr.val] at this
    have g := Good.ofP (ρ := pt A env t) (B := B) (sumOf A ks)
    convert g using 1
    rw [pow_one, q2, pt, p2, (sq_eq_sq_iff_abs_eq_abs _ _).mp (by exact_mod_cast this)]
  case logExp i _ =>
    split at h
    · rename_i u hi
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b, hb, w, hw, rfl⟩ := h
      have hc := atom_conds hA i
      rw [hi, defCond, condsAt_cons] at hc
      obtain ⟨p0, p1, p2⟩ := logOf_spec hb hc.2
      convert enc_good' hR hw p2 using 1
      rw [pow_one, pt, hi]; exact p1
    · simp at h

theorem run_sound (hA : AOk A env t) (hp : ∀ w ∈ S, 0 < w.val env t) {cs : List Cond}
    (hcs : CondsAt env t cs) {g : DExpr} (hg : CondsAt env t (defCond g)) : ∀ (c : Cert A.length)
    (Rs : List (Rule A.length)), ROk (pt A env t) B Rs → run A S B cs g Rs c = true → g.val env t = 0 := by
  have hcons : ∀ {r : Rule A.length} {Rs : List (Rule A.length)}, Good (pt A env t) B r.v (pt A env t r.i ^ r.L) →
      ROk (pt A env t) B Rs → ROk (pt A env t) B (r :: Rs) := by
    intro r R h h' q hq; rcases List.mem_cons.mp hq with rfl | hq; exacts [h, h' q hq]
  intro c
  induction c with
  | done =>
    intro Rs hR h; unfold run at h
    simp only [zeroE, Option.any_eq_true, beq_iff_eq] at h
    obtain ⟨v, hv, hz⟩ := h
    exact (enc_good' hR hv hg).zero (by rw [hz]; simp)
  | split i w kp kq ihp ihq =>
    intro Rs hR h; unfold run at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hw, hq⟩, h⟩ := h
    split at h
    · rename_i v hv
      rw [Bool.and_eq_true] at h
      have cw := okE_sound hcs hw
      have := eqE_sound hR hq (conds_zpow _ (atom_conds hA i) (Or.inl (by norm_num)))
        (conds_zpow _ cw (Or.inl (by norm_num)))
      simp only [DExpr.val] at this
      have gw := enc_good' hR hv cw
      have this : (pt A env t i) ^ 2 = (w.val env t) ^ 2 := by exact_mod_cast this
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h1 | h1
      · exact ihp _ (hcons (by rw [pow_one, h1]; exact gw) hR) h.1
      · exact ihq _ (hcons (by rw [pow_one, h1]; exact gw.neg) hR) h.2
    · simp at h
  | _ =>
    rename_i ih
    intro Rs hR h; unfold run at h
    split at h
    · rename_i r hr
      exact ih _ (hcons (stepR_sound hA hp hcs hR hr) hR) h
    · simp at h

theorem checkA_eq {d f : DExpr} {c : Cert A.length} (h : checkA A S B d f c = true) (hd : CondsAt env t (defCond d))
    (hf : CondsAt env t (defCond f)) (hp : ∀ w ∈ S, 0 < w.val env t) : (derivD d).val env t = f.val env t := by
  have hdd := derivD_conds env t d hd
  have hall : CondsAt env t (condsA d f) := condsAt_append.mpr ⟨condsAt_append.mpr ⟨hd, hf⟩, hdd⟩
  simp only [checkA, Bool.and_eq_true, List.all_eq_true] at h
  have := run_sound (fun a ha => okE_sound hall (h.1 a ha))
    hp hall
    (by simp only [defCond]; exact condsAt_append.mpr ⟨hdd, hf⟩) c [] (by intro r hr; simp at hr) h.2
  simp only [DExpr.val] at this; exact add_neg_eq_zero.mp this

/-- **A-S1.** Where the display and the integrand are defined (and the formulas of `S` are positive), the display's
derivative is the integrand. -/
theorem checkA_sound {d f : DExpr} {c : Cert A.length} (h : checkA A S B d f c = true)
    (hd : CondsAt env t (defCond d)) (hf : CondsAt env t (defCond f)) (hp : ∀ w ∈ S, 0 < w.val env t) :
    HasDerivAt (fun s => d.val env s) (f.val env t) t :=
  checkA_eq h hd hf hp ▸ derivD_hasDerivAt' env t d hd

/-- **A-S2, the reading.** If the check passes, the display is an antiderivative of the integrand on every set where the
conditions of the display and of the integrand hold and the formulas of `S` are positive. -/
theorem checkA_antiderivOn (env : ℕ → ℝ) {d : DForm} {f : DExpr} {c : Cert A.length}
    (h : (d.sums.isEmpty && checkA A S B d.main f c) = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond f) ∧ ∀ w ∈ S, 0 < w.val env t) :
    d.AntiderivOn env (fun t => f.val env t) I := by
  obtain ⟨m, ss⟩ := d
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hs, h2⟩ := h
  subst hs
  refine ⟨by simp, fun t => m.val env t, ⟨fun _ _ => 0, fun j => j.elim0, fun t _ => by simp [DForm.sumsVal]⟩, ?_⟩
  intro t ht
  exact ⟨conds_defined env t m (hI t ht).1, checkA_sound h2 (hI t ht).1 (hI t ht).2.1 (hI t ht).2.2⟩
end

/-- **Non-vacuity, one instance:** the conditions of `log|x|` and of `1/x` hold at `t = 1` (for every parameter value). -/
theorem ex_point (env : ℕ → ℝ) : CondsAt env 1 (defCond (.log (.abs .x))) ∧ CondsAt env 1 (defCond (.inv .x)) := by
  constructor <;> intro c hc <;> simp only [defCond, List.mem_cons, List.not_mem_nil, or_false] at hc
  · rcases hc with rfl | rfl <;> simp [Cond.Holds, DExpr.val]
  · subst hc; simp [Cond.Holds, DExpr.val]
end Risch.Display.Atoms
#print axioms Risch.Display.Atoms.checkA_sound
#print axioms Risch.Display.Atoms.checkA_antiderivOn

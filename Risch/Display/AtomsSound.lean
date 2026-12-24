import Risch.Display.Atoms

/-!
# The display checker `checkA` is sound (ADR 0078)

`run_sound` (A-S0): an accepted certificate's steps prove that the encoded difference is 0 at every point where the
listed conditions hold. `checkA_sound` (A-S1): at every point where the formula and the integrand are defined, the
formula's derivative is the integrand; and both are defined on an interval around the checked point.
`checkA_antiderivOn` (A-S2): the same as ADR 0072's `AntiderivOn`.
-/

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

/-! ### Computations with a budget: what every successful run gives -/
/-- Every value `m` can return satisfies `P`. -/
def Yields {α : Type} (m : M α) (P : α → Prop) : Prop := ∀ s a s', m s = some (a, s') → P a
namespace Yields
variable {α β : Type} {P : α → Prop} {Q : β → Prop}
theorem pure' {a : α} (h : P a) : Yields (pure a : M α) P := by
  intro s b s' e; cases e; exact h
theorem bind {m : M α} {f : α → M β} (hm : Yields m P) (hf : ∀ a, P a → Yields (f a) Q) : Yields (m >>= f) Q := by
  intro s b s' e
  change (m s).bind (fun p => f p.1 p.2) = _ at e
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  exact hf a (hm _ _ _ h1) _ _ _ h2
theorem triv {m : M α} : Yields m fun _ => True := fun _ _ _ _ => trivial
/-- a step whose result does not matter -/
theorem skip {m : M α} {f : α → M β} (hf : ∀ a, Yields (f a) Q) : Yields (m >>= f) Q := triv.bind fun a _ => hf a
theorem fail : Yields (failure : M α) P := fun _ _ _ h => by cases h
theorem mono {R : α → Prop} {m : M α} (h : Yields m P) (hPR : ∀ a, P a → R a) : Yields m R :=
  fun s a s' e => hPR a (h s a s' e)
theorem demand {b : Bool} : Yields (Atoms.demand b) fun _ => b = true := by
  unfold Atoms.demand; split
  · exact pure' ‹_›
  · exact fail
theorem ofO {o : Option α} : Yields (Atoms.ofO o) fun a => o = some a := by
  intro s a s' h; obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp h; cases e; exact hb
theorem mulP {n : ℕ} {p q : Pol n} : Yields (Atoms.mulP p q) fun r => r = p * q := skip fun _ => pure' rfl
end Yields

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

/-- `v` has a nonzero denominator at the point and the value `x`. -/
def Good (ρ : Fin n → ℝ) (B : List (Pol n)) (v : Fr n) (x : ℝ) : Prop :=
  ev ρ (pw B v.den) ≠ 0 ∧ ev ρ v.num = x * ev ρ (pw B v.den)
theorem Good.ofP (p : Pol n) : Good ρ B (.ofP p) (ev ρ p) := by cases B <;> simp [Good, Fr.ofP, pw]
theorem Good.X (i : Fin n) : Good ρ B (.ofP (CMvPolynomial.X i)) (ρ i) := by
  simpa using Good.ofP (ρ := ρ) (B := B) (CMvPolynomial.X i)
theorem Good.zero {v : Fr n} {x : ℝ} (h : Good ρ B v x) (h0 : ev ρ v.num = 0) : x = 0 := by
  rw [h.2] at h0; exact (mul_eq_zero.mp h0).resolve_right h.1

theorem ev_powM (p : Pol n) : ∀ k : ℕ, Yields (Fr.powM p k) fun q => ev ρ q = ev ρ p ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => unfold Fr.powM; exact .pure' (by simp)
    | succ k =>
      unfold Fr.powM
      refine (ih _ (by omega)).bind fun h hh => Yields.mulP.bind fun q hq => ?_
      replace hq : ev ρ q = ev ρ p ^ ((k + 1) / 2 + (k + 1) / 2) := by rw [hq, _root_.map_mul, hh, ← pow_add]
      split_ifs with h2
      · refine .pure' ?_
        rw [hq]; congr 1; omega
      · refine Yields.mulP.mono fun w hw => ?_
        rw [hw, _root_.map_mul, hq, ← pow_succ']; congr 1; omega
theorem ev_pwM : ∀ (C : List (Pol n)) (e : List ℕ), Yields (Fr.pwM C e) fun q => ev ρ q = ev ρ (pw C e)
  | [], e => by unfold Fr.pwM pw; exact .pure' rfl
  | b :: C, [] => by unfold Fr.pwM pw; exact .pure' rfl
  | b :: C, e :: E => by
    unfold Fr.pwM pw
    refine (ev_pwM C E).bind fun r hr => ?_
    split_ifs
    · exact .pure' hr
    · refine (ev_powM (ρ := ρ) b e).bind fun u hu => Yields.mulP.mono fun w hw => ?_
      rw [hw, _root_.map_mul, hu, hr, _root_.map_mul, _root_.map_pow]

/-! ### Rules -/
/-- Every rule is true at the point. -/
def ROk (ρ : Fin n → ℝ) (B : List (Pol n)) (Rs : List (Rule n)) : Prop := ∀ r ∈ Rs, Good ρ B r.v (ρ r.i ^ r.L)
variable {Rs : List (Rule n)}
theorem Good.use1 {a : Fr n} {x : ℝ} {r : Rule n} (h : Good ρ B a x) (hr : Good ρ B r.v (ρ r.i ^ r.L)) :
    Yields (Fr.use1 B a r) fun v => Good ρ B v x ∧ v.den = addE a.den r.v.den := by
  unfold Fr.use1
  generalize Fr.part a.num r.i r.L = q
  obtain ⟨H, T⟩ := q
  dsimp only
  refine (ev_powM (ρ := ρ) _ _).bind fun X hX => Yields.mulP.bind fun XH hXH => Yields.demand.bind fun _ h2 =>
    Yields.mulP.bind fun u hu => (ev_pwM (ρ := ρ) _ _).bind fun D hD => Yields.mulP.bind fun w hw => .pure' ⟨?_, rfl⟩
  subst hu hw hXH
  rw [beq_iff_eq] at h2
  have e := congrArg (ev ρ) h2
  simp only [_root_.map_add, _root_.map_mul, hX, ev_X] at e
  refine ⟨by rw [pw_add]; exact mul_ne_zero h.1 hr.1, ?_⟩
  simp only [_root_.map_add, _root_.map_mul, pw_add, hr.2, hD]
  rw [h.2] at e; linear_combination -(ev ρ (pw B r.v.den)) * e
theorem Good.red {x : ℝ} (hR : ROk ρ B Rs) : ∀ (k : ℕ) {a : Fr n}, Good ρ B a x →
    Yields (Fr.red B Rs k a) fun v => Good ρ B v x ∧ ((∀ r ∈ Rs, r.v.den = []) → a.den = [] → v.den = [])
  | 0, _, _ => .fail
  | k + 1, a, h => by
    unfold Fr.red
    refine .skip fun _ => ?_
    split
    · rename_i r hr
      have hm := List.mem_of_find?_eq_some hr
      refine (h.use1 (hR r hm)).bind fun v hv => (Good.red hR k hv.1).mono fun w hw => ⟨hw.1, fun h1 h2 => hw.2 h1 ?_⟩
      rw [hv.2, h2, h1 r hm]; rfl
    · exact .pure' ⟨h, fun _ h => h⟩
theorem Good.nf {a : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B a x) : Yields (a.nf B Rs) fun v => Good ρ B v x :=
  (h.red hR _).mono fun _ h => h.1
theorem ev_nfP (hR : ROk ρ B Rs) (p : Pol n) : Yields (Fr.nfP B Rs p) fun q => ev ρ q = ev ρ p := by
  have hR' : ROk ρ B (Rs.filter fun r => r.v.den.isEmpty) := fun r hr => hR r (List.mem_of_mem_filter hr)
  refine ((Good.ofP (ρ := ρ) (B := B) p).red hR' 10000).bind fun v hv => .pure' ?_
  have hd := hv.2 (fun r hr => by simpa using (List.mem_filter.mp hr).2) rfl
  have := hv.1.2; rw [hd] at this
  rw [this]; cases B <;> simp [pw]
theorem ev_powP (hR : ROk ρ B Rs) (p : Pol n) : ∀ k : ℕ, Yields (Fr.powP B Rs p k) fun q => ev ρ q = ev ρ p ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => unfold Fr.powP; exact .pure' (by simp)
    | succ k =>
      unfold Fr.powP
      refine (ih _ (by omega)).bind fun h hh => Yields.mulP.bind fun _ e => (ev_nfP hR _).bind fun q hq => ?_
      rw [e, _root_.map_mul, hh, ← pow_add] at hq
      split_ifs with h2
      · refine .pure' ?_
        rw [hq]; congr 1; omega
      · refine Yields.mulP.bind fun _ e' => (ev_nfP hR _).mono fun w hw => ?_
        rw [hw, e', _root_.map_mul, hq, ← pow_succ']; congr 1; omega
theorem ev_pwN (hR : ROk ρ B Rs) : ∀ (C : List (Pol n)) (e : List ℕ),
    Yields (Fr.pwN B Rs C e) fun q => ev ρ q = ev ρ (pw C e)
  | [], e => by unfold Fr.pwN pw; exact .pure' rfl
  | b :: C, [] => by unfold Fr.pwN pw; exact .pure' rfl
  | b :: C, e :: E => by
    unfold Fr.pwN pw
    refine (ev_pwN hR C E).bind fun r hr => ?_
    split_ifs
    · exact .pure' hr
    · refine (ev_powP hR b e).bind fun u hu => Yields.mulP.bind fun _ e' => (ev_nfP hR _).mono fun w hw => ?_
      rw [hw, e', _root_.map_mul, hu, hr, _root_.map_mul, _root_.map_pow]
theorem fac_spec {p : Pol n} : Yields (Fr.fac B p) fun cf => cf.1 ≠ 0 ∧ ev ρ p = cf.1 * ev ρ (pw B cf.2) := by
  refine .skip fun fr => ?_
  dsimp only
  refine (ev_pwN (ρ := ρ) (Rs := []) (by intro r hr; simp at hr) B fr.1).bind fun w hw =>
    Yields.demand.bind fun _ hc => .pure' ?_
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  refine ⟨hc.1, ?_⟩
  conv_lhs => rw [hc.2]
  rw [_root_.map_mul, ev_C, hw]

theorem Good.add {v w : Fr n} {x y : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (k : Good ρ B w y) :
    Yields (Fr.add B Rs v w) fun u => Good ρ B u (x + y) := by
  have hm := pw_max (ρ := ρ) B v.den w.den
  refine (ev_pwN hR _ _).bind fun a ha => Yields.mulP.bind fun _ ea => (ev_pwN hR _ _).bind fun b hb =>
    Yields.mulP.bind fun _ eb => Good.nf hR ⟨?_, ?_⟩
  · simp only [pw_add]; exact mul_ne_zero h.1 (pw_sub B _ _ k.1)
  · simp only [ea, eb, pw_add, _root_.map_add, _root_.map_mul, ha, hb, h.2, k.2]; linear_combination -y * hm
theorem Good.mul {v w : Fr n} {x y : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (k : Good ρ B w y) :
    Yields (Fr.mul B Rs v w) fun u => Good ρ B u (x * y) := by
  refine Yields.mulP.bind fun _ e => Good.nf hR ?_
  simp only [Good, e, pw_add, _root_.map_mul, h.2, k.2]
  exact ⟨mul_ne_zero h.1 k.1, by ring⟩
theorem Good.neg {v : Fr n} {x : ℝ} (h : Good ρ B v x) : Good ρ B v.neg (-x) :=
  ⟨h.1, by simp only [Fr.neg, _root_.map_neg, h.2]; ring⟩
theorem Good.inv {v : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (hx : x ≠ 0) :
    Yields (Fr.inv B Rs v) fun u => Good ρ B u x⁻¹ := by
  refine (fac_spec (ρ := ρ)).bind fun cf hcf => ?_
  obtain ⟨c, f⟩ := cf
  obtain ⟨hc, e⟩ := hcf
  refine (ev_pwN hR _ _).bind fun w hw => .pure' ?_
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h0 : ev ρ v.num ≠ 0 := by rw [h.2]; exact mul_ne_zero hx h.1
  rw [e] at h0
  refine ⟨right_ne_zero_of_mul h0, ?_⟩
  simp only [_root_.map_mul, ev_C, hw]; push_cast
  have := h.2; rw [e] at this
  field_simp; linear_combination -this
theorem Good.pow {v : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (k : ℕ) :
    Yields (Fr.pow B Rs v k) fun u => Good ρ B u (x ^ k) := by
  refine (ev_powP hR _ _).bind fun w hw => Good.nf hR ?_
  simp only [Good, pw_scale, hw, h.2, mul_pow, and_true]; exact pow_ne_zero _ h.1
theorem Good.zpow {v : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v x) (k : ℤ) (hx : 0 ≤ k ∨ x ≠ 0) :
    Yields (Fr.zpow B Rs v k) fun u => Good ρ B u (x ^ k) := by
  unfold Fr.zpow
  split_ifs with hk
  · have := h.pow hR k.toNat
    rwa [← zpow_natCast, Int.toNat_of_nonneg hk] at this
  · refine (h.inv hR (hx.resolve_left hk)).bind fun u hu => ?_
    have := hu.pow hR (-k).toNat
    rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow, zpow_neg, inv_inv] at this
theorem Good.hyp {v : Fr n} {x : ℝ} (hR : ROk ρ B Rs) (h : Good ρ B v (Real.exp x)) (b : Bool) :
    Yields (Fr.hyp B Rs b v) fun w => Good ρ B w (if b then Real.cosh x else Real.sinh x) := by
  refine (h.inv hR (Real.exp_pos x).ne').bind fun u hi => ?_
  have hc : Good ρ B (.ofP (CMvPolynomial.C (1 / 2 : ℚ))) (1 / 2 : ℝ) := by
    have := Good.ofP (ρ := ρ) (B := B) (CMvPolynomial.C (1 / 2 : ℚ)); rw [ev_C] at this; simpa using this
  cases b
  · refine (h.add hR hi.neg).bind fun w hw => (hc.mul hR hw).mono fun z hz => ?_
    simp only [Bool.false_eq_true, ite_false]
    rw [Real.sinh_eq, Real.exp_neg]; convert hz using 1; ring
  · refine (h.add hR hi).bind fun w hw => (hc.mul hR hw).mono fun z hz => ?_
    simp only [ite_true]
    rw [Real.cosh_eq, Real.exp_neg]; convert hz using 1; ring
end

section
variable {A : List DExpr} {B : List (Pol A.length)} {Rs : List (Rule A.length)} {env : ℕ → ℝ} {t : ℝ}
/-- The atoms' values. -/
noncomputable def pt (A : List DExpr) (env : ℕ → ℝ) (t : ℝ) (i : Fin A.length) : ℝ := (A.get i).val env t

theorem look_eq {e : DExpr} {i : Fin A.length} (h : look A e = some i) : A.get i = e := by
  have := List.find?_some h; exact same_eq this

theorem good_at (hR : ROk (pt A env t) B Rs) (i : Fin A.length) :
    Yields (Fr.nf B Rs (at' A i)) fun v => Good (pt A env t) B v ((A.get i).val env t) :=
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

theorem enc_good (hR : ROk (pt A env t) B Rs) : ∀ (e : DExpr) (s : Bool), CondsAt env t (defCond e) →
    (s = true → e.val env t ≠ 0) →
    Yields (enc A B Rs s e) fun v => Good (pt A env t) B v (sg s (e.val env t)) := by
  have fin : ∀ {s : Bool} {u : Fr A.length} {x : ℝ}, Good (pt A env t) B u x → (s = true → x ≠ 0) →
      Yields (if s then Fr.inv B Rs u else pure u) fun v => Good (pt A env t) B v (sg s x) := by
    intro s u x hu hx
    cases s
    · exact .pure' (by simpa [sg] using hu)
    · simpa [sg] using hu.inv hR (hx rfl)
  have at0 : ∀ {e : DExpr} {s : Bool} {i : Fin A.length}, look A e = some i → (s = true → e.val env t ≠ 0) →
      Yields (Fr.nf B Rs (at' A i) >>= fun u => if s then Fr.inv B Rs u else pure u)
        fun v => Good (pt A env t) B v (sg s (e.val env t)) := by
    intro e s i hi h0
    refine (good_at hR i).bind fun u hu => ?_
    rw [look_eq hi] at hu; exact fin hu h0
  have gl : ∀ {e : DExpr}, Yields (ofO (look A e)) fun i => Good (pt A env t) B (at' A i) (e.val env t) :=
    Yields.ofO.mono fun _ h => good_look h
  intro e
  induction e with
  | rat q =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · refine fin ?_ h0
      have := Good.ofP (ρ := pt A env t) (B := B) (CMvPolynomial.C q); rwa [ev_C] at this
  | add a b iha ihb =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_append] at hc
      refine (iha false hc.1 (by simp)).bind fun x hx => (ihb false hc.2 (by simp)).bind fun y hy => ?_
      simp only [sg, Bool.false_eq_true, ite_false] at hx hy
      exact (hx.add hR hy).bind fun w hw => fin hw h0
  | mul a b iha ihb =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_append] at hc
      refine (iha s hc.1 fun hs => left_ne_zero_of_mul (h0 hs)).bind fun x hx =>
        (ihb s hc.2 fun hs => right_ne_zero_of_mul (h0 hs)).bind fun y hy => (hx.mul hR hy).mono fun w hw => ?_
      convert hw using 1
      cases s <;> simp [sg, DExpr.val, mul_comm]
  | neg a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · refine (ih s hc fun hs h1 => h0 hs (by simp [DExpr.val, h1])).bind fun x hx => .pure' ?_
      convert hx.neg using 1
      cases s <;> simp [sg, DExpr.val, inv_neg]
  | inv a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_cons] at hc
      refine (ih (!s) hc.2 fun _ => hc.1).mono fun x hx => ?_
      convert hx using 1
      cases s <;> simp [sg, DExpr.val]
  | zpow a k ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_append] at hc
      refine (ih false hc.2 (by simp)).bind fun x hx => ?_
      simp only [sg, Bool.false_eq_true, ite_false] at hx
      have hk : 0 ≤ k ∨ a.val env t ≠ 0 := by
        by_cases hk : 0 ≤ k
        · exact Or.inl hk
        · right
          have := hc.1; simp only [show k < 0 by omega, ite_true] at this
          exact this (.ne0 a) (by simp)
      cases s
      · simpa [sg, DExpr.val] using hx.zpow hR k hk
      · have h1 : 0 ≤ -k ∨ a.val env t ≠ 0 := by
          by_cases h2 : k = 0
          · left; omega
          · right; intro h3; exact h0 rfl (by simp [DExpr.val, h3, zero_zpow _ h2])
        simpa [sg, DExpr.val] using hx.zpow hR (-k) h1
  | rpow a q ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_cons] at hc
      have ha : 0 < a.val env t := hc.1
      refine Yields.ofO.bind fun ik hik => ?_
      obtain ⟨i, k⟩ := ik
      obtain ⟨r, hr, hq⟩ := lookPow_spec hik
      have g := Good.X (ρ := pt A env t) (B := B) i
      rw [pt, hr] at g
      have e : (a.val env t) ^ (q : ℝ) = ((a.val env t) ^ (r : ℝ)) ^ k := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul ha.le, hq]; push_cast; ring_nf
      refine (g.zpow hR (if s then -k else k) (Or.inr (Real.rpow_pos_of_pos ha _).ne')).mono fun w hw => ?_
      convert hw using 1
      show sg s ((a.val env t) ^ (q : ℝ)) = ((a.val env t) ^ (r : ℝ)) ^ _
      cases s <;> simp [sg, e]
  | tan a ih | cot a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_cons] at hc
      exact gl.bind fun i hi => gl.bind fun j hj => (hj.inv hR hc.1).bind fun u hu =>
        (hi.mul hR hu).bind fun w hw => fin hw h0
  | sec a ih | csc a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_cons] at hc
      exact gl.bind fun i hi => (hi.inv hR hc.1).bind fun u hu => fin hu h0
  | sinh a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · exact gl.bind fun i hi => (hi.hyp hR false).bind fun u hu => fin (x := Real.sinh _) (by simpa using hu) h0
  | cosh a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · exact gl.bind fun i hi => (hi.hyp hR true).bind fun u hu => fin (x := Real.cosh _) (by simpa using hu) h0
  | tanh a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · refine gl.bind fun i hi => (hi.hyp hR false).bind fun u hu => (hi.hyp hR true).bind fun v hv => ?_
      simp only [Bool.false_eq_true, ite_false, ite_true] at hu hv
      refine (hv.inv hR (Real.cosh_pos _).ne').bind fun w hw => (hu.mul hR hw).bind fun z hz => fin ?_ h0
      show Good _ _ _ (Real.tanh _)
      rwa [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  | sech a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · refine gl.bind fun i hi => (hi.hyp hR true).bind fun v hv => ?_
      simp only [ite_true] at hv
      exact (hv.inv hR (Real.cosh_pos _).ne').bind fun w hw => fin hw h0
  | coth a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_cons] at hc
      have hs0 : Real.sinh (a.val env t) ≠ 0 := fun h => hc.1 (Real.sinh_eq_zero.mp h)
      refine gl.bind fun i hi => (hi.hyp hR true).bind fun v hv => (hi.hyp hR false).bind fun u hu => ?_
      simp only [Bool.false_eq_true, ite_false, ite_true] at hu hv
      refine (hu.inv hR hs0).bind fun w hw => (hv.mul hR hw).bind fun z hz => fin ?_ h0
      show Good _ _ _ (Real.tanh _)⁻¹
      rwa [Real.tanh_eq_sinh_div_cosh, inv_div, div_eq_mul_inv]
  | csch a ih =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · rw [defCond, condsAt_cons] at hc
      have hs0 : Real.sinh (a.val env t) ≠ 0 := fun h => hc.1 (Real.sinh_eq_zero.mp h)
      refine gl.bind fun i hi => (hi.hyp hR false).bind fun u hu => ?_
      simp only [Bool.false_eq_true, ite_false] at hu
      exact (hu.inv hR hs0).bind fun w hw => fin hw h0
  | _ =>
    intro s hc h0; unfold enc; dsimp only; split
    · rename_i i hi; exact at0 hi h0
    · exact .fail

theorem enc_good' (hR : ROk (pt A env t) B Rs) {e : DExpr} (hc : CondsAt env t (defCond e)) :
    Yields (enc A B Rs false e) fun v => Good (pt A env t) B v (e.val env t) := by
  simpa [sg] using enc_good hR e false hc (by simp)

/-! ## The steps -/

/-- Every atom is defined at `t`, with the conditions of `defCond`. -/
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
    ∀ k : ℕ, Yields (rot c s k) fun p => ev ρ p.1 = Real.cos (k * θ) ∧ ev ρ p.2 = Real.sin (k * θ) := by
  intro k
  induction k with
  | zero => exact .pure' (by simp)
  | succ k ih =>
    refine ih.bind fun p hp => Yields.mulP.bind fun _ e1 => Yields.mulP.bind fun _ e2 => Yields.mulP.bind fun _ e3 =>
      Yields.mulP.bind fun _ e4 => .pure' ?_
    simp only [e1, e2, e3, e4, _root_.map_sub, _root_.map_add, _root_.map_mul, hp.1, hp.2, hc, hs]
    push_cast; rw [add_mul, one_mul, Real.cos_add, Real.sin_add]; exact ⟨rfl, rfl⟩

theorem atom_conds (hA : AOk A env t) (i : Fin A.length) : CondsAt env t (defCond (A.get i)) := hA _ (List.get_mem A i)

theorem zeroE_sound (hR : ROk (pt A env t) B Rs) {e : DExpr} (hc : CondsAt env t (defCond e)) :
    Yields (zeroE A B Rs e) fun _ => e.val env t = 0 :=
  (enc_good' hR hc).bind fun v hv => Yields.demand.mono fun _ h => hv.zero (by rw [beq_iff_eq.mp h]; simp)
theorem eqE_sound (hR : ROk (pt A env t) B Rs) {a b : DExpr} (ha : CondsAt env t (defCond a))
    (hb : CondsAt env t (defCond b)) : Yields (eqE A B Rs a b) fun _ => a.val env t = b.val env t :=
  (zeroE_sound hR (e := .add a (.neg b)) (by simp only [defCond]; exact condsAt_append.mpr ⟨ha, hb⟩)).mono
    fun _ h => add_neg_eq_zero.mp h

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
    angSum A js = some e → CondsAt env t (defCond e) ∧ Yields (angPol A js) fun p =>
      ev (pt A env t) p.1 = Real.cos (e.val env t) ∧ ev (pt A env t) p.2 = Real.sin (e.val env t) := by
  intro js
  induction js with
  | nil => intro e h; simp only [angSum, Option.some.injEq] at h; subst h
           exact ⟨condsAt_nil, .pure' (by simp [DExpr.val])⟩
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
      obtain ⟨q0, q1⟩ := ih e' he'
      have cb : CondsAt env t (defCond b) := by have := atom_conds hA s; rwa [hs] at this
      have vs : pt A env t s = Real.sin (b.val env t) := by simp only [pt, hs, DExpr.val]
      have vc : pt A env t c = Real.cos (b.val env t) := by simp only [pt, hc, DExpr.val]
      refine ⟨by simp only [defCond, List.nil_append]; exact condsAt_append.mpr ⟨cb, q0⟩, ?_⟩
      set θ : ℝ := if 0 ≤ k then b.val env t else -b.val env t with hθ
      have hk : (k.natAbs : ℝ) * θ = k * b.val env t := by
        rw [hθ]; split_ifs with h0
        · rw [Nat.cast_natAbs, abs_of_nonneg h0]
        · rw [Nat.cast_natAbs, abs_of_neg (by omega)]; push_cast; ring
      refine .skip fun _ => (rot_spec (ρ := pt A env t) (c := CMvPolynomial.X c)
        (s := if 0 ≤ k then CMvPolynomial.X s else -CMvPolynomial.X s) (θ := θ)
        (by rw [ev_X, vc, hθ]; split_ifs <;> simp)
        (by rw [hθ]; split_ifs <;> simp [vs]) k.natAbs).bind fun r hr => q1.bind fun q hq => ?_
      rw [hk] at hr
      refine Yields.mulP.bind fun _ e1 => Yields.mulP.bind fun _ e2 => Yields.mulP.bind fun _ e3 =>
        Yields.mulP.bind fun _ e4 => .pure' ?_
      simp only [e1, e2, e3, e4, _root_.map_sub, _root_.map_add, _root_.map_mul, hr.1, hr.2, hq.1, hq.2, DExpr.val]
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

theorem ratV_val : ∀ (e : DExpr) (q : ℚ), ratV e = some q → e.val env t = q := by
  intro e
  induction e with
  | rat r => intro q h; cases h; rfl
  | add a b iha ihb | mul a b iha ihb =>
    intro q h; simp only [ratV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, h⟩ := h; cases h
    simp only [DExpr.val, iha u hu, ihb v hv]; push_cast; rfl
  | neg a ih | inv a ih =>
    intro q h; simp only [ratV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h; cases h
    simp only [DExpr.val, ih u hu]; push_cast; rfl
  | _ => intro q h; simp [ratV] at h

/-- A condition on a rational number is decided rightly, both ways. -/
theorem constV_spec {c : Cond} {b : Bool} (h : constV c = some b) : c.Holds env t ↔ b = true := by
  unfold constV at h
  split at h
  all_goals first
    | (obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
       simp only [Cond.Holds, ratV_val _ q hq, decide_eq_true_eq]; norm_cast)
    | simp at h

theorem okE_sound {cs : List Cond} (h : CondsAt env t cs) {a : DExpr} (ha : okE cs a = true) :
    CondsAt env t (defCond a) := by
  intro c hc
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp ha c hc) with h1 | h1
  · exact (constV_spec (beq_iff_eq.mp h1)).mpr rfl
  · obtain ⟨c', hc', e⟩ := List.any_eq_true.mp h1
    rw [sameC_eq e]; exact h c' hc'

theorem nn_sound {cs : List Cond} (hcs : CondsAt env t cs) : ∀ e : DExpr, nn cs e = true → CondsAt env t (defCond e) →
    0 ≤ e.val env t := by
  have hS : ∀ e, cs.any (sameC (.pos e)) = true → 0 ≤ e.val env t := by
    intro e h; obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
    have := hcs c hc; rw [← sameC_eq h] at this; exact le_of_lt this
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

theorem stepR_sound (hA : AOk A env t) {cs : List Cond} (hcs : CondsAt env t cs)
    (hR : ROk (pt A env t) B Rs) (c : Cert A.length) :
    Yields (stepR A B cs Rs c) fun r => Good (pt A env t) B r.v (pt A env t r.i ^ r.L) := by
  cases c <;> simp only [stepR]
  case done => exact .fail
  case split => exact .fail
  case root i _ =>
    split
    · rename_i a r hi
      have hc := atom_conds hA i
      rw [hi, defCond, condsAt_cons] at hc
      have ha : 0 < a.val env t := hc.1
      refine (enc_good' hR hc.2).bind fun u hu => (hu.zpow hR r.num (Or.inr ha.ne')).bind fun w g => .pure' ?_
      convert g using 1
      simp only [pt, hi, DExpr.val]
      show ((a.val env t) ^ (r : ℝ)) ^ r.den = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_intCast]
      congr 1
      have := Rat.mul_den_eq_num r
      exact_mod_cast this
    · exact .fail
  case pyth s c _ =>
    split
    · rename_i a b hs hc
      refine Yields.demand.bind fun _ hab => .pure' ?_
      have := same_eq hab; subst this
      have := Good.ofP (ρ := pt A env t) (B := B) (1 - CMvPolynomial.X c ^ 2)
      convert this using 1
      simp only [_root_.map_sub, _root_.map_pow, _root_.map_one, ev_X, pt, hs, hc, DExpr.val]
      linarith [Real.sin_sq_add_cos_sq (a.val env t)]
    · exact .fail
  case abs i _ =>
    split
    · rename_i a hi
      have hc := atom_conds hA i
      rw [hi, defCond, condsAt_cons] at hc
      refine (enc_good' hR hc.2).bind fun u hu => (hu.pow hR 2).bind fun w g => .pure' ?_
      convert g using 1
      simp only [pt, hi, DExpr.val, sq_abs]
    · exact .fail
  case exps i ks _ =>
    refine Yields.ofO.bind fun b hb => Yields.ofO.bind fun e he => Yields.ofO.bind fun m hm => ?_
    obtain ⟨p0, p1, p2⟩ := logOf_spec hb (atom_conds hA i)
    obtain ⟨q0, q1, q2⟩ := monoE_spec hA ks m hm
    obtain ⟨r0, r1⟩ := q2 e he
    refine (eqE_sound hR p2 r0).bind fun _ hq => (enc_good' hR q0).bind fun u hu => .pure' ?_
    convert hu using 1
    rw [pow_one, r1, ← hq, ← p1, Real.exp_log p0]; rfl
  case pow i w m _ =>
    refine Yields.demand.bind fun _ hq => ?_
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
    obtain ⟨⟨⟨n1, n2⟩, ho⟩, hm⟩ := hq
    have cw := okE_sound hcs ho
    refine (eqE_sound hR (conds_zpow _ (atom_conds hA i) (Or.inl (by positivity)))
      (conds_zpow _ cw (Or.inl (by positivity)))).bind fun _ this => (enc_good' hR cw).bind fun u hu => .pure' ?_
    simp only [DExpr.val, zpow_natCast] at this
    convert hu using 1
    rw [pow_one]; exact (pow_left_inj₀ (nn_sound hcs _ n1 (atom_conds hA i)) (nn_sound hcs _ n2 cw) hm).mp this
  case angle i js _ =>
    split
    · rename_i a hi
      have hc : CondsAt env t (defCond a) := by have := atom_conds hA i; rwa [hi] at this
      refine Yields.ofO.bind fun b hb => ?_
      obtain ⟨p0, p1⟩ := angSum_spec hA js b hb
      refine (eqE_sound hR hc p0).bind fun _ hq => p1.bind fun p hp => .pure' ?_
      convert Good.ofP (ρ := pt A env t) (B := B) p.2 using 1
      rw [pow_one, hp.2, ← hq, pt, hi]; rfl
    · rename_i a hi
      have hc : CondsAt env t (defCond a) := by have := atom_conds hA i; rwa [hi] at this
      refine Yields.ofO.bind fun b hb => ?_
      obtain ⟨p0, p1⟩ := angSum_spec hA js b hb
      refine (eqE_sound hR hc p0).bind fun _ hq => p1.bind fun p hp => .pure' ?_
      convert Good.ofP (ρ := pt A env t) (B := B) p.1 using 1
      rw [pow_one, hp.1, ← hq, pt, hi]; rfl
    · exact .fail
  case logs i ks _ =>
    refine Yields.ofO.bind fun u hu => Yields.ofO.bind fun e he => ?_
    obtain ⟨p0, p1, p2⟩ := logArg_spec hu (atom_conds hA i)
    obtain ⟨q0, q1, q2⟩ := argProd_spec hA ks e he
    refine (eqE_sound hR (conds_zpow _ p0 (Or.inl (by norm_num))) (conds_zpow _ q0 (Or.inl (by norm_num)))).bind
      fun _ this => .pure' ?_
    simp only [DExpr.val] at this
    convert Good.ofP (ρ := pt A env t) (B := B) (sumOf A ks) using 1
    rw [pow_one, q2, pt, p2, (sq_eq_sq_iff_abs_eq_abs _ _).mp (by exact_mod_cast this)]
  case logExp i _ =>
    split
    · rename_i u hi
      have hc := atom_conds hA i
      rw [hi, defCond, condsAt_cons] at hc
      refine Yields.ofO.bind fun b hb => ?_
      obtain ⟨p0, p1, p2⟩ := logOf_spec hb hc.2
      refine (enc_good' hR p2).bind fun w hw => .pure' ?_
      convert hw using 1
      rw [pow_one, pt, hi]; exact p1
    · exact .fail

/-- **A-S0, the core.** At one point `t` where the conditions `cs` hold, the atoms are defined and the rules `Rs` are true:
if the certificate's steps succeed, `g` is `0` at `t`. (It says nothing about a derivative.) -/
theorem run_sound (hA : AOk A env t) {cs : List Cond} (hcs : CondsAt env t cs) {g : DExpr}
    (hg : CondsAt env t (defCond g)) : ∀ (c : Cert A.length) (Rs : List (Rule A.length)), ROk (pt A env t) B Rs →
    Yields (run A B cs g Rs c) fun _ => g.val env t = 0 := by
  have hcons : ∀ {r : Rule A.length} {Rs : List (Rule A.length)}, Good (pt A env t) B r.v (pt A env t r.i ^ r.L) →
      ROk (pt A env t) B Rs → ROk (pt A env t) B (r :: Rs) := by
    intro r R h h' q hq; rcases List.mem_cons.mp hq with rfl | hq; exacts [h, h' q hq]
  intro c
  induction c with
  | done => intro Rs hR; unfold run; exact zeroE_sound hR hg
  | split i w kp kq ihp ihq =>
    intro Rs hR; unfold run
    refine Yields.demand.bind fun _ hw => ?_
    have cw := okE_sound hcs hw
    refine (eqE_sound hR (conds_zpow _ (atom_conds hA i) (Or.inl (by norm_num)))
      (conds_zpow _ cw (Or.inl (by norm_num)))).bind fun _ this => (enc_good' hR cw).bind fun v gw => ?_
    simp only [DExpr.val] at this
    have this : (pt A env t i) ^ 2 = (w.val env t) ^ 2 := by exact_mod_cast this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h1 | h1
    · exact (ihp _ (hcons (by rw [pow_one, h1]; exact gw) hR)).bind fun _ h => Yields.triv.mono fun _ _ => h
    · exact .skip fun _ => ihq _ (hcons (by rw [pow_one, h1]; exact gw.neg) hR)
  | _ =>
    rename_i ih
    intro Rs hR; unfold run
    exact (stepR_sound hA hcs hR _).bind fun r hr => ih _ (hcons hr hR)
end

/-! ## The point -/
section
open Risch.Interval Inclusion Inclusion.IntervalDyadicReal
theorem mAdd {v w : ℝ} {I J : DI} (h : Mem v I) (k : Mem w J) : Mem (v + w) (I.add J) := add_mem h k
theorem mMul {v w : ℝ} {I J : DI} (h : Mem v I) (k : Mem w J) : Mem (v * w) (I.mul J) := mul_mem h k
theorem mNeg {v : ℝ} {I : DI} (h : Mem v I) : Mem (-v) I.neg := neg_mem h
theorem rnd_mem {v : ℝ} {I : DI} (h : Mem v I) : Mem v (rnd I) := by
  unfold rnd
  refine mem_Icc (fun c hc => ?_) (fun c hc => ?_)
  · split at hc
    · rename_i a ha; cases hc; exact dDown_le_real 64 (lo_le h ha)
    · cases hc
  · split at hc
    · rename_i b hb; cases hc; exact le_dUp_real 64 (le_hi h hb)
    · cases hc
theorem ratIcc_mem {v : ℝ} {a b : ℚ} (h1 : (a : ℝ) ≤ v) (h2 : v ≤ b) : Mem v (ratIcc a b) := by
  refine mem_Icc (fun c hc => ?_) (fun c hc => ?_) <;> cases hc
  · exact dDown_le_real 64 h1
  · exact le_dUp_real 64 h2
theorem trm_spec (y : ℚ) : ∀ m : ℕ, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
    (((trm y m).1 : ℝ) : ℂ) + (((trm y m).2 : ℝ) : ℂ) * Complex.I := by
  intro m
  induction m with
  | zero => simp [trm]
  | succ m ih =>
    have h : ((y : ℂ) * Complex.I) ^ (m + 1) / ((m + 1).factorial : ℂ) =
        ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) * ((y : ℂ) * Complex.I) / ((m : ℂ) + 1) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h2 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
      field_simp
    rw [h, ih]; simp only [trm]; push_cast
    linear_combination ((trm y m).2 : ℂ) * y / ((m : ℂ) + 1) * Complex.I_sq
theorem trmSum_spec (y : ℚ) : ∀ n : ℕ, ∑ m ∈ Finset.range n, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
    (((trmSum y n).1 : ℝ) : ℂ) + (((trmSum y n).2 : ℝ) : ℂ) * Complex.I := by
  intro n
  induction n with
  | zero => simp [trmSum]
  | succ n ih => rw [Finset.sum_range_succ, ih, trm_spec]; simp only [trmSum]; push_cast; ring
theorem csSmall_mem {y : ℚ} (hy : |y| ≤ 1) :
    Mem (Real.cos y) (csSmall y).1 ∧ Mem (Real.sin y) (csSmall y).2 := by
  have hy' : ‖(y : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, show (y : ℂ) = ((y : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast hy
  have h := Complex.exp_bound hy' (n := 24) (by norm_num)
  have h2 : ‖(y : ℂ) * Complex.I‖ ^ 24 * (((24 : ℕ).succ : ℝ) * (((24 : ℕ).factorial : ℝ) * (24 : ℕ))⁻¹) ≤ 1 / 10 ^ 22 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hy') (by positivity)).trans ?_
    norm_num [Nat.factorial]
  replace h := h.trans h2
  rw [trmSum_spec, show (y : ℂ) = ((y : ℝ) : ℂ) by push_cast; rfl] at h
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at hr hi
  rw [abs_le] at hr hi
  unfold csSmall; generalize trmSum y 24 = p at hr hi ⊢
  constructor <;> refine ratIcc_mem ?_ ?_ <;> push_cast <;> linarith [hr.1, hr.2, hi.1, hi.2]
theorem csDbl_mem {θ : ℝ} {I : DI × DI} (h : Mem (Real.cos θ) I.1 ∧ Mem (Real.sin θ) I.2) : ∀ k : ℕ,
    Mem (Real.cos (2 ^ k * θ)) (csDbl I k).1 ∧ Mem (Real.sin (2 ^ k * θ)) (csDbl I k).2 := by
  intro k
  induction k with
  | zero => simpa [csDbl] using h
  | succ k ih =>
    have e : (2 : ℝ) ^ (k + 1) * θ = 2 * (2 ^ k * θ) := by ring
    have h2 := ratI_mem 2 64
    have h1 := ratI_mem (-1) 64
    push_cast at h1 h2
    rw [e, Real.cos_two_mul, Real.sin_two_mul]
    refine ⟨rnd_mem ?_, rnd_mem ?_⟩
    · convert mAdd (mMul h2 (mMul ih.1 ih.1)) h1 using 1; ring
    · convert mMul h2 (mMul ih.2 ih.1) using 1; ring
theorem csI_mem {v : ℝ} {I : DI} (h : Mem v I) : Mem (Real.cos v) (csI I).1 ∧ Mem (Real.sin v) (csI I).2 := by
  unfold csI
  split
  · rename_i a b ha hb
    have h1 := lo_le h ha; have h2 := le_hi h hb
    dsimp only
    split_ifs
    · have hs : |a.toRat / 2 ^ halvings a.toRat| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ halvings a.toRat), div_le_one (by positivity)]
        exact abs_le_two_pow_halvings _
      have hd := csDbl_mem (csSmall_mem hs) (halvings a.toRat)
      have e : (2 : ℝ) ^ halvings a.toRat * ((a.toRat / 2 ^ halvings a.toRat : ℚ) : ℝ) = a.toRat := by
        push_cast; field_simp
      rw [e] at hd
      have hc : |Real.cos v - Real.cos a.toRat| ≤ v - a.toRat := by
        simpa [abs_of_nonneg (sub_nonneg.mpr h1)] using Real.abs_cos_sub_cos_le v a.toRat
      have hs : |Real.sin v - Real.sin a.toRat| ≤ v - a.toRat := by
        simpa [abs_of_nonneg (sub_nonneg.mpr h1)] using Real.abs_sin_sub_sin_le v a.toRat
      rw [abs_le] at hc hs
      constructor
      · convert mAdd hd.1 (ratIcc_mem (v := Real.cos v - Real.cos a.toRat) (a := -(b.toRat - a.toRat))
          (b := b.toRat - a.toRat) (by push_cast; linarith [hc.1]) (by push_cast; linarith [hc.2])) using 1; ring
      · convert mAdd hd.2 (ratIcc_mem (v := Real.sin v - Real.sin a.toRat) (a := -(b.toRat - a.toRat))
          (b := b.toRat - a.toRat) (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])) using 1; ring
    · exact ⟨mem_univ _, mem_univ _⟩
  · exact ⟨mem_univ _, mem_univ _⟩
theorem expG_mem {v : ℝ} {I : DI} (h : Mem v I) : Mem (Real.exp v) (expG I) := by
  unfold expG; split_ifs
  exacts [rnd_mem (expI_mem 64 h), mem_univ _]
theorem powG_mem {v : ℝ} {I : DI} (h : Mem v I) (k : ℕ) : Mem (v ^ k) (powG I k) := by
  unfold powG; split_ifs
  exacts [rnd_mem (pow_mem k h), mem_univ _]
theorem hypI_mem {v : ℝ} {I : DI} (h : Mem v I) : Mem (Real.sinh v) (hypI I).1 ∧ Mem (Real.cosh v) (hypI I).2 := by
  have h2 := ratI_mem (1 / 2) 64; push_cast at h2
  rw [Real.sinh_eq, Real.cosh_eq, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, mul_comm, mul_comm (_ + Real.exp (-v)),
    ← one_div]
  exact ⟨rnd_mem (mMul h2 (mAdd (expG_mem h) (mNeg (expG_mem (mNeg h))))),
    rnd_mem (mMul h2 (mAdd (expG_mem h) (expG_mem (mNeg h))))⟩
theorem tanh_mem {v : ℝ} {I : DI} (h : Mem v I) :
    Mem (Real.sinh v * (Real.cosh v)⁻¹) (rnd ((hypI I).1.mul (invI 64 (hypI I).2))) :=
  rnd_mem (mMul (hypI_mem h).1 (invI_mem 64 (hypI_mem h).2))

variable {x₀ : ℚ} {pv : List ℚ}
/-- The parameters' values. -/
def penv (pv : List ℚ) : ℕ → ℝ := fun i => ((pv.getD i 0 : ℚ) : ℝ)

theorem encl_mem : ∀ e : DExpr, Mem (e.val (penv pv) x₀) (encl x₀ pv e) := by
  intro e
  induction e with
  | x => exact ratI_mem x₀ 64
  | param i =>
    unfold encl; split
    · rename_i q hq
      show Mem ((pv.getD i 0 : ℚ) : ℝ) _
      rw [List.getD_eq_getElem?_getD, hq]; exact ratI_mem q 64
    · exact mem_univ _
  | rat q => exact ratI_mem q 64
  | pi => exact piI_mem 64
  | add a b iha ihb => exact rnd_mem (mAdd iha ihb)
  | mul a b iha ihb => exact rnd_mem (mMul iha ihb)
  | neg a ih => exact mNeg ih
  | inv a ih => exact invI_mem 64 ih
  | zpow a k ih =>
    simp only [DExpr.val, encl]; split_ifs with hk
    · have := powG_mem ih k.toNat
      rwa [← zpow_natCast, Int.toNat_of_nonneg hk] at this
    · have := invI_mem 64 (powG_mem ih k.natAbs)
      rwa [← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg (not_le.mp hk), neg_neg] at this
  | rpow a q ih =>
    simp only [DExpr.val, encl]; split_ifs with hp
    · rw [show Real.rpow _ (q : ℝ) = _ from Real.rpow_def_of_pos (posB_spec ih hp) _, mul_comm]
      exact expG_mem (rnd_mem (mMul (ratI_mem q 64) (logI_mem 64 ih)))
    · exact mem_univ _
  | exp a ih => exact expG_mem ih
  | log a ih => exact logI_mem 64 ih
  | abs a ih =>
    simp only [DExpr.val, encl]; split_ifs with h1 h2
    · rwa [abs_of_pos (posB_spec ih h1)]
    · rw [abs_of_neg (negB_spec ih h2)]; exact mNeg ih
    · exact mem_univ _
  | sin a ih => exact (csI_mem ih).2
  | cos a ih => exact (csI_mem ih).1
  | tan a ih => simp only [DExpr.val, div_eq_mul_inv]; exact rnd_mem (mMul (csI_mem ih).2 (invI_mem 64 (csI_mem ih).1))
  | cot a ih => simp only [DExpr.val, div_eq_mul_inv]; exact rnd_mem (mMul (csI_mem ih).1 (invI_mem 64 (csI_mem ih).2))
  | sec a ih => exact invI_mem 64 (csI_mem ih).1
  | csc a ih => exact invI_mem 64 (csI_mem ih).2
  | sinh a ih => exact (hypI_mem ih).1
  | cosh a ih => exact (hypI_mem ih).2
  | tanh a ih => simp only [DExpr.val, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]; exact tanh_mem ih
  | coth a ih => simp only [DExpr.val, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]; exact invI_mem 64 (tanh_mem ih)
  | sech a ih => exact invI_mem 64 (hypI_mem ih).2
  | csch a ih => exact invI_mem 64 (hypI_mem ih).1
  | _ => exact mem_univ _

theorem condAt_spec {c : Cond} (h : condAt x₀ pv c = true) : c.Holds (penv pv) x₀ := by
  have hp : ∀ e : DExpr, posB (encl x₀ pv e) = true → 0 < e.val (penv pv) x₀ := fun e h => posB_spec (encl_mem e) h
  have hn : ∀ e : DExpr, (posB (encl x₀ pv e) || negB (encl x₀ pv e)) = true → e.val (penv pv) x₀ ≠ 0 := by
    intro e h
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    exacts [(hp e h).ne', (negB_spec (encl_mem e) h).ne]
  cases c with
  | ne0 a => exact hn a h
  | pos a => exact hp a h
  | cosNe0 a => exact hn (.cos a) h
  | sinNe0 a => exact hn (.sin a) h
  | absLt1 a =>
    simp only [condAt, Bool.and_eq_true] at h
    have h1 := hp _ h.1; have h2 := hp _ h.2
    simp only [DExpr.val] at h1 h2; push_cast at h1 h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  | nonInt a =>
    simp only [condAt] at h
    split at h
    · rename_i l _
      rw [Bool.and_eq_true] at h
      have h1 := hp _ h.1; have h2 := hp _ h.2
      simp only [DExpr.val] at h1 h2; push_cast at h1 h2
      intro n hn; rw [hn] at h1 h2
      have h1 : (⌊l.toRat⌋ : ℝ) < n := by linarith
      have h2 : (n : ℝ) < ⌊l.toRat⌋ + 1 := by linarith
      have h1 : ⌊l.toRat⌋ < n := by exact_mod_cast h1
      have h2 : n < ⌊l.toRat⌋ + 1 := by exact_mod_cast h2
      omega
    · simp at h
  | _ => simp [condAt] at h

theorem pointAt_sound {d f : DExpr} (h : pointAt x₀ pv d f = true) :
    CondsAt (penv pv) x₀ (defCond d) ∧ CondsAt (penv pv) x₀ (defCond f) := by
  simp only [pointAt, Bool.and_eq_true] at h
  exact condsAt_append.mp fun c hc => condAt_spec (List.all_eq_true.mp h.2 c hc)
end

/-! ## The check -/
section
variable {A : List DExpr} {B : List (Pol A.length)} {x₀ : ℚ} {pv : List ℚ}
/-- `domC` lists what `DefinedAt` says. -/
theorem domC_iff (env : ℕ → ℝ) (t : ℝ) : ∀ a : DExpr, CondsAt env t (domC a) ↔ a.DefinedAt env t := by
  intro a
  induction a with
  | add a b iha ihb | mul a b iha ihb => simp only [domC, condsAt_append, DExpr.DefinedAt, iha, ihb]
  | zpow a k ih =>
    rw [domC, condsAt_append, DExpr.DefinedAt, ih, and_comm]
    refine and_congr_right fun _ => ?_
    split_ifs with hk
    · simp [CondsAt, Cond.Holds, hk]
    · simp [CondsAt, not_lt.mp hk]
  | x | param _ | rat _ | pi => simp [domC, condsAt_nil, DExpr.DefinedAt]
  | y => simp [domC, CondsAt, Cond.Holds, DExpr.DefinedAt, DExpr.val]
  | algRoot P k => simp [domC, CondsAt, Cond.Holds, DExpr.DefinedAt]
  | neg a ih | exp a ih | sin a ih | cos a ih | sinh a ih | cosh a ih | tanh a ih | sech a ih | arctan a ih | abs a ih
  | floor a ih => simp only [domC, DExpr.DefinedAt, ih]
  | _ => rename_i ih; simp only [domC, condsAt_cons, DExpr.DefinedAt, ih, Cond.Holds]; exact and_comm

theorem gives_sound {env : ℕ → ℝ} {t : ℝ} {a : DExpr} {c : Cond} (h : gives a c = true) (hc : c.Holds env t) :
    a.val env t ≠ 0 := by
  have key : ∀ b : DExpr, b.val env t ≠ 0 → (same b a || match b with
      | .abs e => same e a | .zpow e k => k != 0 && same e a | _ => false) = true → a.val env t ≠ 0 := by
    intro b hb h
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact same_eq h ▸ hb
    · split at h
      · exact same_eq h ▸ abs_ne_zero.mp hb
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        rw [← same_eq h.2]; intro h0; exact hb (by simp [DExpr.val, h0, zero_zpow _ h.1])
      · simp at h
  unfold gives at h
  split at h
  · exact key _ (ne_of_gt hc) h
  · exact key _ hc h
  · simp at h

theorem known_sound {env : ℕ → ℝ} {t : ℝ} {dom : List Cond} (hd : CondsAt env t dom) {c : Cond} (h : known dom c = true) :
    c.Holds env t := by
  unfold known at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact (constV_spec (beq_iff_eq.mp h)).mpr rfl
    · obtain ⟨c', hc', e⟩ := List.any_eq_true.mp h
      rw [sameC_eq e]; exact hd c' hc'
  · split at h
    · rename_i a
      obtain ⟨c', hc', e⟩ := List.any_eq_true.mp h
      exact gives_sound e (hd c' hc')
    · simp at h

/-- Being defined, with these conditions, lasts on an interval around the point. -/
theorem defined_near (env : ℕ → ℝ) (t : ℝ) : ∀ a : DExpr, CondsAt env t (defCond a) →
    ∀ᶠ s in nhds t, a.DefinedAt env s := by
  have hc : ∀ {a : DExpr}, CondsAt env t (defCond a) → ContinuousAt (fun s => a.val env s) t :=
    fun h => (derivD_hasDerivAt' env t _ h).continuousAt
  intro a
  induction a with
  | add a b iha ihb | mul a b iha ihb =>
    intro h; rw [defCond, condsAt_append] at h; exact (iha h.1).and (ihb h.2)
  | zpow a k ih =>
    intro h; rw [defCond, condsAt_append] at h
    refine (ih h.2).and ?_
    by_cases hk : k < 0
    · have h1 : a.val env t ≠ 0 := by have := h.1; simp only [hk, ite_true] at this; exact this (.ne0 a) (by simp)
      exact ((hc h.2).eventually_ne h1).mono fun _ => .inr
    · exact .of_forall fun _ => .inl (not_lt.mp hk)
  | x | param _ | rat _ | pi => intro _; exact .of_forall fun _ => trivial
  | y => intro h; exact absurd (h (.ne0 (.rat 0)) (by simp [defCond])) (by simp [Cond.Holds, DExpr.val])
  | algRoot P k => intro h; exact .of_forall fun _ => h (.rootOK P k) (by simp [defCond])
  | neg a ih | exp a ih | sin a ih | cos a ih | sinh a ih | cosh a ih | tanh a ih | sech a ih | arctan a ih =>
    intro h; exact ih h
  | abs a ih | floor a ih => intro h; rw [defCond, condsAt_cons] at h; exact ih h.2
  | inv a ih | coth a ih | csch a ih =>
    intro h; rw [defCond, condsAt_cons] at h; exact (ih h.2).and ((hc h.2).eventually_ne h.1)
  | rpow a q ih | log a ih =>
    intro h; rw [defCond, condsAt_cons] at h; exact (ih h.2).and ((hc h.2).eventually (lt_mem_nhds h.1))
  | tan a ih | sec a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    exact (ih h.2).and ((Real.continuous_cos.continuousAt.comp (hc h.2)).eventually_ne h.1)
  | cot a ih | csc a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    exact (ih h.2).and ((Real.continuous_sin.continuousAt.comp (hc h.2)).eventually_ne h.1)
  | arcsin a ih | arccos a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    exact (ih h.2).and ((continuous_abs.continuousAt.comp (hc h.2)).eventually (gt_mem_nhds h.1))

/-- **A-S1.** If the check passes:
* for all values `env` of the parameters and every `t` at which the display and the integrand are both defined
  (`DExpr.DefinedAt`), the display has the integrand as its derivative at `t`;
* for the values `pv`, both are defined on an open interval around `x₀`.

For other values of the parameters the first part holds too, but they may be such that the formulas are defined nowhere:
nothing is said about that. -/
theorem checkA_sound {d : DForm} {f : DExpr} {c : Cert A.length} (h : checkA A B d f c x₀ pv = true) :
    (∀ (env : ℕ → ℝ) (t : ℝ), d.main.DefinedAt env t → f.DefinedAt env t →
      HasDerivAt (fun s => d.main.val env s) (f.val env t) t) ∧
    ∀ᶠ t in nhds (x₀ : ℝ), d.main.DefinedAt (penv pv) t ∧ f.DefinedAt (penv pv) t := by
  simp only [checkA, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hk⟩, hp⟩, hA⟩, hr⟩ := h
  have hp := pointAt_sound hp
  refine ⟨fun env t dd df => ?_, (defined_near _ _ _ hp.1).and (defined_near _ _ _ hp.2)⟩
  have dom : CondsAt env t (domC d.main ++ domC f) :=
    condsAt_append.mpr ⟨(domC_iff env t _).mpr dd, (domC_iff env t _).mpr df⟩
  obtain ⟨hd, hf⟩ := condsAt_append.mp fun c hc => known_sound dom (List.all_eq_true.mp hk c hc)
  have hdd := derivD_conds env t _ hd
  have hall : CondsAt env t (condsA d.main f) := condsAt_append.mpr ⟨condsAt_append.mpr ⟨hd, hf⟩, hdd⟩
  obtain ⟨⟨u, s⟩, hr⟩ := Option.isSome_iff_exists.mp hr
  have := run_sound (fun a ha => okE_sound hall (List.all_eq_true.mp hA a ha)) hall
    (g := .add (derivD d.main) (.neg f)) (by simp only [defCond]; exact condsAt_append.mpr ⟨hdd, hf⟩) c []
    (by intro r hr; simp at hr) _ _ _ hr
  exact add_neg_eq_zero.mp this ▸ derivD_hasDerivAt' env t _ hd

/-- **A-S2, the reading.** If the check passes, the display (which has no sums over roots) is an antiderivative of the
integrand on every set where both are defined, for all values of the parameters. -/
theorem checkA_antiderivOn (env : ℕ → ℝ) {d : DForm} {f : DExpr} {c : Cert A.length}
    (h : checkA A B d f c x₀ pv = true) {I : Set ℝ} (hI : ∀ t ∈ I, d.main.DefinedAt env t ∧ f.DefinedAt env t) :
    d.AntiderivOn env (fun t => f.val env t) I := by
  have hs : d.sums = [] := by simp only [checkA, Bool.and_eq_true] at h; simpa using h.1.1.1.1.1.1.1.1
  obtain ⟨m, ss⟩ := d
  simp only at hs; subst hs
  exact ⟨by simp, fun t => m.val env t, ⟨fun _ _ => 0, fun j => j.elim0, fun t _ => by simp [DForm.sumsVal]⟩,
    fun t ht => ⟨(hI t ht).1, (checkA_sound h).1 env t (hI t ht).1 (hI t ht).2⟩⟩
end
end Risch.Display.Atoms

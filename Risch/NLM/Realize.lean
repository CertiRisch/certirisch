import Risch.NLM.Side

/-!
# ADR 0028 stage X3: X-S1, the realization (`toG0X_sound`)

For a problem `P` that `toG0X` computed from `e`, defined in an exp/log structure `S` with
`X′ = 1`: `ρ : ℚ(x)(t) → L`, `x ↦ X`, `t ↦ A^{−1/n}` (`A` the radicand's value) is an injective
differential embedding for `Dη`, `A = a(X)·e^{qX} + b(X)`, and `e`'s value is `ρ F`.

* **The normal form is sound** (`Core.nf_sound`, after ADR 0022's `Trig.nf_sound`): `e` is
  `Σ φ(c)·E(γ·Lg A)` with `φ : ℚ(x)(θ) → L`, `θ ↦ E(qX)`.
* **The branch** (`Core.GA_inv_den`, `Core.GA_inv_lcm`, `Core.GA_inv_foldl`): every radical node
  `exp(c·log A)` gives `c·Lg A ∈ S.A`, and with `Lg A ∈ S.A`, Bézout gives `(1/n)·Lg A ∈ S.A`
  for `n` the lcm of the denominators; `y := E((1/n)·Lg A)` has `yⁿ = A` and every node is
  `y^{cn}`. So the radical nodes' values are powers of one `n`-th root.
* **Transcendence** (`Core.theta_transcendental`, `Core.tau_transcendental`): `θ′ = qθ`,
  `q ≠ 0`, makes `θ` transcendental over `ℚ(X)` (ADR 0008's `s3_exp_core` and Lemma C on
  `ℚ(x)`, `Core.lvl0_eq_zero_of_D_eq`); then `τ = y⁻¹` is too, since `θ = (τ⁻ⁿ − b)/a`. Nothing
  about `L`'s constants is used (the statement's `C` only supplies characteristic 0).
* **The lifts** are ADR 0008's `exists_base` and `exists_fracLift` (`Core.exists_lift1`); `τ`
  satisfies `τ′ = ατ + βτⁿ⁺¹` by the derivative laws of `E` and `Lg`.
-/
namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

universe u
variable {L : Type u} [Field L]

namespace Core

/-! ## Sums of terms `Σ φ(c)·w(γ)` (G0X's `addTerm`/`mulSum`; cf. ADR 0022's `Trig.tval`) -/

section Sums

variable (φ : Lvl 1 →+* L) (w : ℚ → L) (G : ℚ → Prop)

/-- The value of a sum of terms: `Σ φ(c)·w(γ)`. -/
def tval (s : List Term) : L := (s.map fun p => φ p.2 * w p.1).sum

/-- Every key is good, and the keys are distinct. -/
def TOk (s : List Term) : Prop := (∀ p ∈ s, G p.1) ∧ (s.map Prod.fst).Nodup

variable {φ w G}

@[simp] lemma tval_nil : tval φ w [] = 0 := rfl

@[simp] lemma tval_cons (a : Term) (s : List Term) :
    tval φ w (a :: s) = φ a.2 * w a.1 + tval φ w s := by
  simp [tval]

@[simp] lemma tval_append (s t : List Term) : tval φ w (s ++ t) = tval φ w s + tval φ w t := by
  simp [tval]

lemma tval_neg (s : List Term) :
    tval φ w (s.map fun t => (t.1, -t.2)) = -tval φ w s := by
  induction s with
  | nil => simp
  | cons a s ih => rw [List.map_cons, tval_cons, tval_cons, ih, map_neg]; ring

lemma tval_split (s : List Term) (hs : (s.map Prod.fst).Nodup) (p : Term) (hp : p ∈ s) :
    tval φ w s = tval φ w (s.filter (·.1 ≠ p.1)) + φ p.2 * w p.1 := by
  induction s with
  | nil => simp at hp
  | cons a s ih =>
    rw [List.map_cons, List.nodup_cons] at hs
    by_cases ha : a.1 = p.1
    · have hpa : p = a := by
        rcases List.mem_cons.mp hp with h | h
        · exact h
        · exact absurd (ha ▸ List.mem_map_of_mem h : a.1 ∈ s.map Prod.fst) hs.1
      subst hpa
      have hf : s.filter (·.1 ≠ p.1) = s := by
        rw [List.filter_eq_self]
        intro b hb
        have : b.1 ≠ p.1 := fun h => hs.1 (h ▸ List.mem_map_of_mem hb)
        simpa using this
      rw [List.filter_cons_of_neg (by simp), hf, tval_cons, add_comm]
    · have hps : p ∈ s := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd (h ▸ rfl) ha
        · exact h
      rw [List.filter_cons_of_pos (by simpa using ha), tval_cons, tval_cons, ih hs.2 hps]
      ring

lemma map_fst_filter_nodup (s : List Term) (f : Term → Bool) (hs : (s.map Prod.fst).Nodup) :
    ((s.filter f).map Prod.fst).Nodup :=
  hs.sublist (List.filter_sublist.map Prod.fst)

lemma tOk_filter {s : List Term} (hs : TOk G s) (f : Term → Bool) : TOk G (s.filter f) :=
  ⟨fun x hx => hs.1 x (List.mem_filter.mp hx).1, map_fst_filter_nodup _ _ hs.2⟩

lemma tOk_append_single {s : List Term} (hs : TOk G s) (t : Term) (ht : G t.1)
    (hnot : ∀ x ∈ s, x.1 ≠ t.1) : TOk G (s ++ [t]) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact hs.1 x h
    · rw [List.mem_singleton.mp h]; exact ht
  · rw [List.map_append, List.nodup_append]
    refine ⟨hs.2, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    rw [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    exact hnot x hx

lemma addTerm_spec (s : List Term) (t : Term) (hs : TOk G s) (ht : G t.1) :
    TOk G (addTerm s t) ∧ tval φ w (addTerm s t) = tval φ w s + φ t.2 * w t.1 := by
  unfold addTerm
  split_ifs with h0
  · exact ⟨hs, by rw [h0, map_zero, zero_mul, add_zero]⟩
  split
  · rename_i p hp
    have hps : p ∈ s := List.mem_of_find?_eq_some hp
    have hpt : p.1 = t.1 := by simpa using List.find?_some hp
    have hnot : ∀ x ∈ s.filter (·.1 ≠ t.1), x.1 ≠ t.1 := fun x hx => by
      simpa using (List.mem_filter.mp hx).2
    have hval := tval_split (φ := φ) (w := w) s hs.2 p hps
    rw [hpt] at hval
    dsimp only
    split_ifs with hc
    · refine ⟨tOk_filter hs _, ?_⟩
      have h2 : φ p.2 * w t.1 + φ t.2 * w t.1 = 0 := by
        rw [← add_mul, ← map_add, hc, map_zero, zero_mul]
      rw [hval]
      linear_combination -h2
    · refine ⟨tOk_append_single (tOk_filter hs _) _ ht hnot, ?_⟩
      rw [tval_append, hval]
      simp only [tval_cons, tval_nil, map_add]
      ring
  · rename_i hp
    refine ⟨tOk_append_single hs t ht fun x hx => ?_, by simp⟩
    have := List.find?_eq_none.mp hp x hx
    simpa using this

lemma addSum_spec : ∀ (t s : List Term), TOk G s → (∀ p ∈ t, G p.1) →
    TOk G (addSum s t) ∧ tval φ w (addSum s t) = tval φ w s + tval φ w t := by
  intro t
  induction t with
  | nil => intro s hs _; exact ⟨hs, by simp [addSum]⟩
  | cons a t ih =>
    intro s hs ht
    obtain ⟨h1, h2⟩ := addTerm_spec (φ := φ) (w := w) s a hs (ht a (List.mem_cons_self ..))
    obtain ⟨h3, h4⟩ := ih (addTerm s a) h1 (fun p hp => ht p (List.mem_cons_of_mem _ hp))
    refine ⟨h3, ?_⟩
    change tval φ w (addSum (addTerm s a) t) = _
    rw [h4, h2, tval_cons]
    ring

variable (hw : ∀ a b, G a → G b → w (a + b) = w a * w b) (hG : ∀ a b, G a → G b → G (a + b))
include hw hG

lemma mulSum_inner (a : Term) (ha : G a.1) : ∀ (t acc : List Term), TOk G acc →
    (∀ b ∈ t, G b.1) →
    TOk G (t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc) ∧
    tval φ w (t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc) =
      tval φ w acc + φ a.2 * w a.1 * tval φ w t := by
  intro t
  induction t with
  | nil => intro acc hacc _; exact ⟨hacc, by simp⟩
  | cons b t ih =>
    intro acc hacc ht
    have hb := ht b (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := addTerm_spec (φ := φ) (w := w) acc (a.1 + b.1, a.2 * b.2) hacc
      (hG _ _ ha hb)
    obtain ⟨h3, h4⟩ := ih _ h1 (fun p hp => ht p (List.mem_cons_of_mem _ hp))
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2, tval_cons, hw _ _ ha hb, map_mul]
    ring

lemma mulSum_outer (t : List Term) (ht : ∀ b ∈ t, G b.1) : ∀ (s acc : List Term), TOk G acc →
    (∀ a ∈ s, G a.1) →
    TOk G (s.foldl (fun acc a => t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc)
      acc) ∧
    tval φ w (s.foldl (fun acc a => t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc)
      acc) = tval φ w acc + tval φ w s * tval φ w t := by
  intro s
  induction s with
  | nil => intro acc hacc _; exact ⟨hacc, by simp⟩
  | cons a s ih =>
    intro acc hacc hs
    have ha := hs a (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := mulSum_inner hw hG a ha t acc hacc ht
    obtain ⟨h3, h4⟩ := ih _ h1 (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2, tval_cons]
    ring

lemma mulSum_spec (s t : List Term) (hs : ∀ a ∈ s, G a.1) (ht : ∀ b ∈ t, G b.1) :
    TOk G (mulSum s t) ∧ tval φ w (mulSum s t) = tval φ w s * tval φ w t := by
  obtain ⟨h1, h2⟩ := mulSum_outer hw hG t ht s [] ⟨by simp, by simp⟩ hs
  exact ⟨h1, by rw [mulSum, h2, tval_nil, zero_add]⟩

lemma powSum_spec (s : List Term) (hs : ∀ a ∈ s, G a.1) (hG0 : G 0) (hw0 : w 0 = 1) :
    ∀ k : ℕ, TOk G (powSum s k) ∧ tval φ w (powSum s k) = tval φ w s ^ k := by
  intro k
  induction k with
  | zero => exact ⟨⟨by simp [powSum]; exact hG0, by simp [powSum]⟩, by simp [powSum, hw0]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := mulSum_spec (φ := φ) hw hG _ s ih.1.1 hs
    exact ⟨h1, by rw [powSum, h2, ih.2, pow_succ]⟩

end Sums


/-! ## The normal form evaluates to `e` -/

section NF

variable [Differential L] [CharZero L] (S : ExpLog L) (X : L) (Arad : Expr)

/-- A good exponent: `γ·Lg A ∈ S.A`. -/
def GA (γ : ℚ) : Prop := (γ : L) * S.Lg (Arad.eval S X) ∈ S.A

/-- `A^γ = E(γ·Lg A)`. -/
def wA (γ : ℚ) : L := S.E ((γ : L) * S.Lg (Arad.eval S X))

variable {S X Arad}

lemma GA_add {a b : ℚ} (ha : GA S X Arad a) (hb : GA S X Arad b) : GA S X Arad (a + b) := by
  unfold GA at *; rw [Rat.cast_add, add_mul]; exact S.A.add_mem ha hb

lemma wA_add {a b : ℚ} (ha : GA S X Arad a) (hb : GA S X Arad b) :
    wA S X Arad (a + b) = wA S X Arad a * wA S X Arad b := by
  unfold wA; rw [Rat.cast_add, add_mul]; exact S.E_add _ ha _ hb

lemma GA_zero : GA S X Arad 0 := by unfold GA; rw [Rat.cast_zero, zero_mul]; exact S.A.zero_mem

lemma wA_zero : wA S X Arad 0 = 1 := by unfold wA; rw [Rat.cast_zero, zero_mul, S.E_zero]

lemma GA_zmul {a : ℚ} (ha : GA S X Arad a) (k : ℤ) : GA S X Arad (a * k) := by
  unfold GA at *
  have : ((a * k : ℚ) : L) * S.Lg (Arad.eval S X) = k • ((a : L) * S.Lg (Arad.eval S X)) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [this]; exact S.A.zsmul_mem ha k

lemma wA_zmul {a : ℚ} (ha : GA S X Arad a) (k : ℤ) :
    wA S X Arad (a * k) = wA S X Arad a ^ k := by
  unfold wA
  have : ((a * k : ℚ) : L) * S.Lg (Arad.eval S X) = k • ((a : L) * S.Lg (Arad.eval S X)) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [this, S.E_zsmul ha]

lemma GA_neg {a : ℚ} (ha : GA S X Arad a) : GA S X Arad (-a) := by
  have := GA_zmul ha (-1); simpa using this

lemma wA_neg {a : ℚ} (ha : GA S X Arad a) : wA S X Arad (-a) = (wA S X Arad a)⁻¹ := by
  have := wA_zmul ha (-1); simpa using this

lemma tOk_single {γ : ℚ} (c : Lvl 1) (h : GA S X Arad γ) : TOk (GA S X Arad) [(γ, c)] :=
  ⟨by simpa using h, by simp⟩

lemma radNode?_spec {s a : Expr} {c : ℚ} (h : radNode? s = some (c, a)) :
    s = .exp (.mul (.rat c) (.log a)) := by
  unfold radNode? at h
  split at h
  · cases h; rfl
  · cases h

lemma linExp?_spec {s : Expr} {r : ℚ} (h : linExp? s = some r) :
    (s = .exp .x ∧ r = 1) ∨ s = .exp (.mul (.rat r) .x) := by
  unfold linExp? at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · split_ifs at h; cases h; exact .inr rfl
  · cases h

variable {q : ℚ} (hq : q ≠ 0) (hA : (q : L) * X ∈ S.A)
  (φ : Lvl 1 →+* L) (hφx : φ (Lvl.x 1) = X) (hφt : φ (Lvl.t 0) = S.E ((q : L) * X))
include hq hA hφx hφt

/-- **The normal form is sound:** for a defined `e` with `nf q A e = some s`, every exponent `γ`
of `s` has `γ·Lg A ∈ S.A`, the exponents are distinct, and `e = Σ φ(c)·E(γ·Lg A)`, with `φ` the
evaluation `x ↦ X`, `θ ↦ E(qX)`. -/
theorem nf_sound : ∀ (e : Expr) (s : List Term), nf q Arad e = some s → e.Defined S X →
    TOk (GA S X Arad) s ∧ e.eval S X = tval φ (wA S X Arad) s := by
  intro e
  induction e with
  | log a _ => intro s h _; simp [nf] at h
  | x =>
    intro s h _
    simp only [nf, Option.some.injEq] at h
    subst h
    exact ⟨tOk_single _ GA_zero, by rw [Expr.eval, tval_cons, tval_nil, hφx, wA_zero, mul_one, add_zero]⟩
  | rat r =>
    intro s h _
    simp only [nf, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := addTerm_spec (φ := φ) (w := wA S X Arad) (G := GA S X Arad) []
      ((0 : ℚ), (r : Lvl 1)) ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩ GA_zero
    exact ⟨h1, by rw [h2]; simp [Expr.eval, wA_zero]⟩
  | add a b iha ihb =>
    intro s h hd
    rcases ha : nf q Arad a with _ | sa <;> rcases hb : nf q Arad b with _ | sb <;>
      simp [nf, ha, hb] at h
    subst h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd.1
    obtain ⟨hb1, hb2⟩ := ihb sb hb hd.2
    obtain ⟨h1, h2⟩ := addSum_spec (φ := φ) (w := wA S X Arad) sb sa ha1 hb1.1
    exact ⟨h1, by rw [Expr.eval, ha2, hb2, h2]⟩
  | mul a b iha ihb =>
    intro s h hd
    rcases ha : nf q Arad a with _ | sa <;> rcases hb : nf q Arad b with _ | sb <;>
      simp [nf, ha, hb] at h
    subst h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd.1
    obtain ⟨hb1, hb2⟩ := ihb sb hb hd.2
    obtain ⟨h1, h2⟩ := mulSum_spec (φ := φ) (fun a b ha hb => wA_add ha hb)
      (fun a b ha hb => GA_add ha hb) sa sb ha1.1 hb1.1
    exact ⟨h1, by rw [Expr.eval, ha2, hb2, h2]⟩
  | neg a iha =>
    intro s h hd
    rcases ha : nf q Arad a with _ | sa <;> simp [nf, ha] at h
    subst h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd
    refine ⟨⟨fun p hp => ?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact ha1.1 x hx
    · rw [List.map_map]; exact ha1.2
    · rw [Expr.eval, ha2, tval_neg]
  | inv a iha =>
    intro s h hd
    rcases ha : nf q Arad a with _ | sa <;> simp [nf, ha] at h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd.1
    rcases sa with _ | ⟨⟨γ, c⟩, _ | ⟨b, t⟩⟩
    · simp at h
    swap
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      have hγ : GA S X Arad γ := ha1.1 _ (List.mem_singleton_self _)
      refine ⟨tOk_single _ (GA_neg hγ), ?_⟩
      rw [Expr.eval, ha2]
      simp [wA_neg hγ, map_inv₀]; ring
  | zpow a k iha =>
    intro s h hd
    rcases ha : nf q Arad a with _ | sa <;> simp [nf, ha] at h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd.1
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := powSum_spec (φ := φ) (fun a b ha hb => wA_add ha hb)
        (fun a b ha hb => GA_add ha hb) sa ha1.1 GA_zero wA_zero k.toNat
      refine ⟨h1, ?_⟩
      rw [Expr.eval, h2, ha2, ← zpow_natCast, Int.toNat_of_nonneg hk]
    · simp only [hk, ↓reduceIte] at h
      rcases sa with _ | ⟨⟨γ, c⟩, _ | ⟨b, t⟩⟩
      · simp at h
      swap
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        have hγ : GA S X Arad γ := ha1.1 _ (List.mem_singleton_self _)
        refine ⟨tOk_single _ (GA_zmul hγ k), ?_⟩
        rw [Expr.eval, ha2]
        simp [wA_zmul hγ, map_zpow₀, mul_zpow]
  | exp a _ =>
    intro s h hd
    rw [nf] at h
    rcases hl : linExp? (Expr.exp a) with _ | r
    · rcases hr : radNode? (Expr.exp a) with _ | ⟨c, a'⟩
      · simp [hl, hr] at h
      · simp only [hl, hr] at h
        split_ifs at h with haa
        simp only [Option.some.injEq] at h
        subst h
        subst a'
        have he := radNode?_spec hr
        simp only [Expr.exp.injEq] at he
        subst he
        have hG : GA S X Arad c := by
          have := hd.2; simpa [Expr.eval, GA] using this
        refine ⟨tOk_single _ hG, ?_⟩
        simp [Expr.eval, wA]
    · simp only [hl] at h
      split_ifs at h with hden
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨tOk_single _ GA_zero, ?_⟩
      have hk : r = ((r / q).num : ℚ) * q := by
        rw [(Rat.den_eq_one_iff _).mp hden, div_mul_cancel₀ _ hq]
      have harg : a.eval S X = ((r / q).num : ℤ) • ((q : L) * X) := by
        rcases linExp?_spec hl with ⟨he, hr1⟩ | he <;> simp only [Expr.exp.injEq] at he <;> subst he
        · subst hr1
          rw [zsmul_eq_mul, Expr.eval, ← mul_assoc]
          have : (((1 / q).num : ℤ) : L) * (q : L) = 1 := by
            have h1 : (((1 / q).num : ℤ) : ℚ) * q = 1 := hk.symm
            exact_mod_cast h1
          rw [this, one_mul]
        · simp only [Expr.eval, zsmul_eq_mul]
          conv_lhs => rw [hk]
          push_cast; ring
      rw [Expr.eval, harg, S.E_zsmul hA, tval_cons, tval_nil, wA_zero, map_zpow₀, hφt]
      ring

end NF


/-! ## Front-end bookkeeping -/

section Front

/-- `toG0X`'s loop: every exponent passes the integrality check and `F` is the sum. -/
lemma forIn_sum (N : ℕ) (g : Term → Lvl 1) : ∀ (s : List Term) (F₀ F : Lvl 1),
    (forIn s F₀ fun x acc =>
      if (x.1 * (N : ℚ)).den ≠ 1 then none else pure (ForInStep.yield (acc + g x))) = some F →
    (∀ x ∈ s, (x.1 * (N : ℚ)).den = 1) ∧ F = F₀ + (s.map g).sum := by
  intro s
  induction s with
  | nil => intro F₀ F h; simp only [List.forIn_nil, pure, Option.some.injEq] at h; subst h; simp
  | cons x s ih =>
    intro F₀ F h
    rw [List.forIn_cons] at h
    by_cases hx : (x.1 * (N : ℚ)).den ≠ 1
    · simp [hx] at h
    · simp only [hx, ↓reduceIte, pure, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := ih _ _ h
      refine ⟨fun y hy => ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact not_not.mp hx
        · exact h1 y hy
      · rw [h2, List.map_cons, List.sum_cons]; ring

/-- A subterm of a defined expression is defined. -/
lemma defined_of_mem_subterms {L : Type u} [Field L] [Differential L] {S : ExpLog L} {X : L}
    {e s : Expr} (hs : s ∈ e.subterms) (hd : e.Defined S X) : s.Defined S X := by
  rw [Expr.defined_iff] at hd ⊢
  intro s' hs'
  apply hd
  rw [Expr.mem_subterms] at hs hs' ⊢
  exact Expr.allSub_trans hs' hs

lemma mem_radNodes {e A : Expr} {c : ℚ} (h : (c, A) ∈ radNodes e) :
    Expr.exp (.mul (.rat c) (.log A)) ∈ e.subterms ∧ c.den ≠ 1 := by
  simp only [radNodes, List.mem_filterMap] at h
  obtain ⟨s, hs, hm⟩ := h
  split at hm
  · rename_i c' A' hr
    split_ifs at hm with hd
    cases hm
    exact ⟨radNode?_spec hr ▸ hs, hd⟩
  · cases hm

lemma mem_thetaRs {e : Expr} {r : ℚ} (h : r ∈ thetaRs e) :
    ∃ s ∈ e.subterms, linExp? s = some r := by
  simpa [thetaRs, List.mem_filterMap] using h

end Front

section Branch

variable [Differential L] [CharZero L] {S : ExpLog L} {X : L} {Arad : Expr}

lemma GA_congr {a b : ℚ} (h : a = b) (ha : GA S X Arad a) : GA S X Arad b := h ▸ ha

/-- From `c·ℓ` and `ℓ` to `ℓ / den c` (Bézout on `num c`, `den c`). -/
lemma GA_inv_den {c : ℚ} (h1 : GA S X Arad 1) (hc : GA S X Arad c) :
    GA S X Arad (1 / (c.den : ℚ)) := by
  have hcop : Int.gcd c.num (c.den : ℤ) = 1 := c.reduced
  have hb := Int.gcd_eq_gcd_ab c.num (c.den : ℤ)
  rw [hcop] at hb
  have hden : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  refine GA_congr ?_ (GA_add (GA_zmul hc (Int.gcdA c.num c.den))
    (GA_zmul h1 (Int.gcdB c.num c.den)))
  have hmul : c * c.den = c.num := Rat.mul_den_eq_num c
  have hbq : (1 : ℚ) = c.num * Int.gcdA c.num c.den + (c.den : ℚ) * Int.gcdB c.num c.den := by
    exact_mod_cast hb
  rw [eq_div_iff hden]
  linear_combination (Int.gcdA c.num c.den : ℚ) * hmul - hbq

/-- From `ℓ/a` and `ℓ/b` to `ℓ / lcm a b`. -/
lemma GA_inv_lcm {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : GA S X Arad (1 / (a : ℚ)))
    (hb : GA S X Arad (1 / (b : ℚ))) : GA S X Arad (1 / (Nat.lcm a b : ℚ)) := by
  have hg := Nat.gcd_eq_gcd_ab a b
  refine GA_congr ?_ (GA_add (GA_zmul hb (Nat.gcdA a b)) (GA_zmul ha (Nat.gcdB a b)))
  have hl : (Nat.lcm a b : ℚ) * Nat.gcd a b = a * b := by exact_mod_cast Nat.lcm_mul_gcd a b
  have hgq : (Nat.gcd a b : ℚ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by exact_mod_cast hg
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hgpos : (Nat.gcd a b : ℚ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)).ne'
  have hlq : (Nat.lcm a b : ℚ) = a * b / Nat.gcd a b := by
    rw [eq_div_iff hgpos, hl]
  rw [hlq, one_div_div]
  field_simp
  rw [hgq]
  ring

lemma GA_inv_foldl : ∀ (ds : List ℕ) (acc : ℕ), acc ≠ 0 →
    GA S X Arad (1 / (acc : ℚ)) → (∀ d ∈ ds, d ≠ 0 ∧ GA S X Arad (1 / (d : ℚ))) →
    GA S X Arad (1 / ((ds.foldl Nat.lcm acc : ℕ) : ℚ)) := by
  intro ds
  induction ds with
  | nil => intro acc _ h _; simpa using h
  | cons d ds ih =>
    intro acc hacc h hds
    obtain ⟨hd0, hd⟩ := hds d (List.mem_cons_self ..)
    rw [List.foldl_cons]
    exact ih _ (Nat.lcm_ne_zero hacc hd0) (GA_inv_lcm hacc hd0 h hd)
      (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))

end Branch


/-! ## Ring homs out of `Frac K` -/

section FracHom

open Polynomial

variable {K : Type} [Field K] [DecidableEq K]

lemma toRF_eval₂_CX (p : Poly K) :
    Frac.toRF (CPolynomial.eval₂ (Frac.C : K →+* Frac K) Frac.X p) =
      algebraMap K[X] (RatFunc K) (p : K[X]) := by
  change Frac.toRFHom _ = _
  rw [CPolynomial.eval₂_toPoly, Polynomial.hom_eval₂]
  have hC : (Frac.toRFHom (K := K)).comp (Frac.C : K →+* Frac K) = algebraMap K (RatFunc K) := by
    ext c
    rw [RingHom.comp_apply, RatFunc.algebraMap_eq_C]
    exact Frac.toRF_C c
  rw [hC, Frac.toRFHom_apply, Frac.toRF_X, ← RatFunc.algebraMap_X]
  exact Polynomial.eval₂_algebraMap_X (p : K[X]) (IsScalarTower.toAlgHom K K[X] (RatFunc K))

/-- Every `c ∈ Frac K` is `num(X)/den(X)`. -/
lemma frac_eq_div (c : Frac K) :
    c = CPolynomial.eval₂ (Frac.C : K →+* Frac K) Frac.X c.1.num /
      CPolynomial.eval₂ (Frac.C : K →+* Frac K) Frac.X c.1.den := by
  apply Frac.toRF_injective
  rw [Frac.toRF_div, toRF_eval₂_CX, toRF_eval₂_CX]
  rfl

/-- A ring hom out of `Frac K` on a polynomial expression. -/
lemma hom_cpoly_eval₂ (ψ : Frac K →+* L) (z : Frac K) (p : Poly K) :
    ψ (CPolynomial.eval₂ (Frac.C : K →+* Frac K) z p) = (p : K[X]).eval₂ (ψ.comp Frac.C) (ψ z) := by
  rw [CPolynomial.eval₂_toPoly, Polynomial.hom_eval₂]

/-- A ring hom out of `Frac K` is `num/den` evaluated. -/
lemma hom_frac (ψ : Frac K →+* L) (c : Frac K) :
    ψ c = (c.1.num : K[X]).eval₂ (ψ.comp Frac.C) (ψ Frac.X) /
      (c.1.den : K[X]).eval₂ (ψ.comp Frac.C) (ψ Frac.X) := by
  conv_lhs => rw [frac_eq_div c]
  rw [map_div₀, hom_cpoly_eval₂, hom_cpoly_eval₂]

end FracHom

section FracHom1

open Polynomial

/-- `hom_frac` at `Lvl 1 = Frac (Lvl 0)`. -/
lemma hom_frac1 (ψ : Lvl 1 →+* L) (c : Lvl 1) :
    ψ c = ((show Frac (Lvl 0) from c).1.num : (Lvl 0)[X]).eval₂ (ψ.comp Lvl.up) (ψ (Lvl.t 0)) /
      ((show Frac (Lvl 0) from c).1.den : (Lvl 0)[X]).eval₂ (ψ.comp Lvl.up) (ψ (Lvl.t 0)) :=
  hom_frac ψ c

/-- `hom_cpoly_eval₂` at `Lvl 1`. -/
lemma hom_cpoly_eval₂1 (ψ : Lvl 1 →+* L) (z : Lvl 1) (p : Poly (Lvl 0)) :
    ψ (CPolynomial.eval₂ Lvl.up z p) = (p : (Lvl 0)[X]).eval₂ (ψ.comp Lvl.up) (ψ z) :=
  hom_cpoly_eval₂ ψ z p

end FracHom1

/-! ## The realization -/

section Realize

open Polynomial

variable [Differential L] [CharZero L]

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance instDifferentialLvl0S1 : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- `θ` with `θ′ = qθ`, `q ≠ 0`, is transcendental over `ℚ(X)` (Lemma C on `ℚ(x)`). -/
lemma theta_transcendental (φ0 : Lvl 0 →+* L) (hφ0 : ∀ a, φ0 (Tower.base.D a) = (φ0 a)′)
    {q : ℚ} (hq : q ≠ 0) {θ : L} (hθ0 : θ ≠ 0) (hθ : θ′ = (q : L) * θ) :
    letI : Algebra (Lvl 0) L := φ0.toAlgebra
    Transcendental (Lvl 0) θ := by
  let _ : Algebra (Lvl 0) L := φ0.toAlgebra
  have _ : DifferentialAlgebra (Lvl 0) L := ⟨fun a => (hφ0 a).symm⟩
  intro halg
  obtain ⟨d, a, hd, ha, haD⟩ := s3_exp_core θ halg.isIntegral hθ0 (q : Lvl 0) (by
    rw [hθ, RingHom.algebraMap_toAlgebra, map_ratCast])
  have hdq : ((d : ℚ) * q) ≠ 0 := mul_ne_zero (by exact_mod_cast hd.ne') hq
  apply ha
  refine Core.lvl0_eq_zero_of_D_eq hdq ?_
  change a′ = _
  rw [haD]
  push_cast
  ring

/-- `y` algebraic over `ℚ(X)` forces `θ = (yⁿ − b)/a` algebraic. -/
lemma tau_transcendental (φ0 : Lvl 0 →+* L) {θ τ : L} (n : ℕ) (a b : Lvl 0)
    (htr : letI : Algebra (Lvl 0) L := φ0.toAlgebra; Transcendental (Lvl 0) θ)
    (hθ : θ = (τ⁻¹ ^ n - φ0 b) * (φ0 a)⁻¹) :
    letI : Algebra (Lvl 0) L := φ0.toAlgebra
    Transcendental (Lvl 0) τ := by
  let _ : Algebra (Lvl 0) L := φ0.toAlgebra
  intro halg
  apply htr
  rw [hθ]
  refine IsAlgebraic.mul (IsAlgebraic.sub (IsAlgebraic.pow (IsAlgebraic.inv halg) n) ?_) ?_
  · have := isAlgebraic_algebraMap (R := Lvl 0) (A := L) b
    rwa [RingHom.algebraMap_toAlgebra] at this
  · have := isAlgebraic_algebraMap (R := Lvl 0) (A := L) (a⁻¹)
    rwa [RingHom.algebraMap_toAlgebra, map_inv₀] at this


/-- ADR 0008's `exists_fracLift` at `Lvl 1 = Frac (Lvl 0)`, over a differential embedding `φ0`
of `ℚ(x)`. -/
lemma exists_lift1 (φ0 : Lvl 0 →+* L) (hφ0 : ∀ a, φ0 (Tower.base.D a) = (φ0 a)′) (y : L)
    (htr : letI : Algebra (Lvl 0) L := φ0.toAlgebra; Transcendental (Lvl 0) y)
    (tp : Poly (Lvl 0)) (hy : y′ = (tp : (Lvl 0)[X]).eval₂ φ0 y) :
    ∃ ψ : Lvl 1 →+* L, (∀ a, ψ (Frac.derivation tp a) = (ψ a)′) ∧
      (∀ c, ψ (Lvl.up c) = φ0 c) ∧ ψ (Lvl.t 0) = y := by
  let _ : Algebra (Lvl 0) L := φ0.toAlgebra
  have _ : DifferentialAlgebra (Lvl 0) L := ⟨fun a => (hφ0 a).symm⟩
  obtain ⟨ψ, h1, h2, h3⟩ := exists_fracLift y htr tp (by rw [hy, aeval_def]; rfl)
  exact ⟨ψ, h1, h2, h3⟩

omit [Differential L] [CharZero L] in
/-- `linTheta c = some (a, b)` means `c = a·θ + b`. -/
lemma linTheta_spec {c : Lvl 1} {a b : Lvl 0} (h : linTheta c = some (a, b)) (ψ : Lvl 1 →+* L) :
    ψ c = ψ (Lvl.up a) * ψ (Lvl.t 0) + ψ (Lvl.up b) := by
  unfold linTheta at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [hom_frac1 ψ c]
  erw [hc.1]
  rw [CPolynomial.toPoly_one, Polynomial.eval₂_one, div_one]
  have hdeg : (c.1.num : (Lvl 0)[X]).natDegree ≤ 1 := by
    rw [← CPolynomial.natDegree_toPoly, hc.2]
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    RingHom.comp_apply, CPolynomial.coeff_toPoly]

omit [Differential L] [CharZero L] in
/-- `substTheta` is `θ ↦ (t⁻ⁿ − b)/a` in any realization pair. -/
lemma substTheta_eval (a b : Lvl 0) (n : ℕ) (ρ φθ : Lvl 1 →+* L)
    (hC : ∀ g, ρ (Lvl.up g) = φθ (Lvl.up g))
    (hθt : ρ (((Lvl.t 0 : Lvl 1) ^ (-(n : ℤ)) - Lvl.up b) / Lvl.up a) = φθ (Lvl.t 0)) (c : Lvl 1) :
    ρ (substTheta a b n c) = φθ c := by
  have hC' : ρ.comp Lvl.up = φθ.comp Lvl.up := RingHom.ext hC
  unfold substTheta
  dsimp only
  rw [map_div₀, hom_cpoly_eval₂1, hom_cpoly_eval₂1, hom_frac1 φθ c, hC', hθt]

end Realize

end Core
end Risch.NLM

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp CompPoly Core
open scoped Differential

universe u

section Main

open Polynomial

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- Appendix A's statement verbatim: `[IsAlgClosed C]` and `hconst` are not used by this proof
-- (`C` only supplies characteristic 0; the transcendence argument needs no constants), as
-- reported with the stage.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- **X-S1. The transfer (realization).** In any exp/log structure with `X′ = 1` and constant
`C`: for a problem the front end computed from `e`, there is an injective `ρ : ℚ(x)(t) → L`
with `ρ x = X`, `ρ ∘ Dη = ′ ∘ ρ`, `ρ(t)⁻ⁿ` the radicand's value `a(X)·e^{qX} + b(X)`, and
`e`'s value `ρ F`. (`q·X ∈ S.A` because `q` is one of `e`'s own exponents; `t` is
transcendental over `ℚ(X)` by Lemma B and (F3) over `C(X)`; the radical nodes' values are
powers of one `n`-th root by the `E`-additivity on `S.A`.) -/
theorem toG0X_sound (e : Expr) (P : G0XProblem) (hP : toG0X e = some P)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined S X) :
    ∃ ρ : Lvl 1 →+* L, Function.Injective ρ ∧ ρ (Lvl.x 1) = X ∧
      (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
      (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
      P.rad.eval S X = ρ (Lvl.up P.a) * S.E ((P.q : L) * X) + ρ (Lvl.up P.b) ∧
      e.eval S X = ρ P.F := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap C L).injective
  simp only [toG0X, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Bool.not_eq_eq_eq_not, Bool.not_true] at hP
  obtain ⟨q, hq, A, hA, hall, hn, hrest⟩ := hP
  split at hrest
  swap
  · cases hrest
  rename_i cA hcA
  simp only [Option.bind_eq_some_iff, Option.ite_none_left_eq_some, not_or] at hrest
  obtain ⟨ab, hab, ⟨ha0, hb0⟩, -, s, hs, F, hF, -, hPeq⟩ := hrest
  simp only [pure, Option.some.injEq] at hPeq
  subst hPeq
  obtain ⟨c0, Arad⟩ := A
  obtain ⟨a, b⟩ := ab
  dsimp only at *
  set n := List.foldl Nat.lcm 1 (List.map (fun x => x.1.den) (radNodes e)) with hn_def
  -- the radical nodes: one radicand, defined, `c·ℓ ∈ A`
  have hAmem : (c0, Arad) ∈ radNodes e := by
    obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hA
    rw [hys]; exact List.mem_cons_self ..
  have hall' : ∀ x ∈ radNodes e, x.2 = Arad := by simpa using hall
  have hnode : ∀ x ∈ radNodes e, Arad.Defined S X ∧ Arad.eval S X ∈ S.P ∧ GA S X Arad x.1 := by
    intro x hx
    obtain ⟨hsub, -⟩ := mem_radNodes (show (x.1, x.2) ∈ radNodes e from hx)
    rw [hall' x hx] at hsub
    have hd := defined_of_mem_subterms hsub hdef
    simp only [Expr.Defined, Expr.eval, true_and] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  obtain ⟨hAdef, hAP, -⟩ := hnode _ hAmem
  have hG1 : GA S X Arad 1 := by
    unfold GA; rw [Rat.cast_one, one_mul]; exact S.Lg_mem _ hAP
  have hGn : GA S X Arad (1 / (n : ℚ)) := by
    refine GA_inv_foldl _ 1 one_ne_zero (by simpa using hG1) ?_
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    exact ⟨x.1.den_nz, GA_inv_den hG1 (hnode x hx).2.2⟩
  have hn0 : n ≠ 0 := by omega
  have hnL : (n : L) ≠ 0 := by exact_mod_cast hn0
  -- `θ = E(qX)`
  have hqmem := (Trig.chooseQ_spec hq).1
  have hq0 := Core.chooseQ_ne_zero hq
  have hqA : (q : L) * X ∈ S.A := by
    obtain ⟨s', hs', hl⟩ := mem_thetaRs hqmem
    have hd := defined_of_mem_subterms hs' hdef
    rcases linExp?_spec hl with ⟨rfl, rfl⟩ | rfl
    · simp only [Expr.Defined, Expr.eval] at hd; rw [Rat.cast_one, one_mul]; exact hd.2
    · simp only [Expr.Defined, Expr.eval] at hd; exact hd.2
  obtain ⟨φ0, hφ0D, hφ0x⟩ := exists_base X hX
  set θ := S.E ((q : L) * X) with hθdef
  have hθ0 : θ ≠ 0 := S.P_ne_zero _ (S.E_mem _ hqA)
  have hθ' : θ′ = (q : L) * θ := by
    rw [hθdef, S.deriv_E _ hqA, Derivation.leibniz, hX, derivation_ratCast]
    simp
  have htrθ := theta_transcendental φ0 hφ0D hq0 hθ0 hθ'
  obtain ⟨φθ, -, hφθup, hφθt⟩ := exists_lift1 φ0 hφ0D θ htrθ
    (CPolynomial.C (q : Lvl 0) * CPolynomial.X) (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.X_toPoly, eval₂_mul, eval₂_C,
        eval₂_X, hθ', map_ratCast])
  have hφθx : φθ (Lvl.x 1) = X := (hφθup (Lvl.x 0)).trans hφ0x
  -- the normal forms
  have hnfA := nf_sound hq0 hqA φθ hφθx hφθt Arad _ hcA hAdef
  have hnfe := nf_sound hq0 hqA φθ hφθx hφθt e s hs hdef
  have hAval : Arad.eval S X = φ0 a * θ + φ0 b := by
    rw [hnfA.2, tval_cons, tval_nil, add_zero, linTheta_spec hab φθ, hφθup, hφθup, hφθt]
    have : wA S X Arad (⟨Int.ofNat 0, 1, by decide, by decide⟩ : ℚ) = 1 := wA_zero
    rw [this, mul_one]
  have ha0L : φ0 a ≠ 0 := (map_ne_zero φ0).mpr ha0
  -- `y = A^{1/n}`, `τ = y⁻¹`
  set y := wA S X Arad (1 / (n : ℚ)) with hydef
  have hy0 : y ≠ 0 := S.P_ne_zero _ (S.E_mem _ hGn)
  have hyn : y ^ n = Arad.eval S X := by
    have h1 := wA_zmul hGn n
    rw [show (1 / (n : ℚ)) * ((n : ℤ) : ℚ) = 1 by rw [Int.cast_natCast]; field_simp, zpow_natCast] at h1
    rw [← h1]
    unfold wA
    rw [Rat.cast_one, one_mul, S.E_Lg _ hAP]
  have hA0 : Arad.eval S X ≠ 0 := S.P_ne_zero _ hAP
  set τ := y⁻¹ with hτdef
  have hθτ : θ = (τ⁻¹ ^ n - φ0 b) * (φ0 a)⁻¹ := by
    rw [hτdef, inv_inv, hyn, hAval]; field_simp; ring
  have htrτ := tau_transcendental φ0 n a b htrθ hθτ
  -- the law `τ′ = ατ + βτⁿ⁺¹`
  have hτ' : τ′ = Polynomial.eval₂ φ0 τ (etaP (alphaOf ⟨q, Arad, n, a, b, F⟩) (betaOf ⟨q, Arad, n, a, b, F⟩) n :
      (Lvl 0)[X]) := by
    have hy' : y′ = (((1 / (n : ℚ) : ℚ) : L) * ((Arad.eval S X)′ / Arad.eval S X)) * y := by
      rw [hydef]; unfold wA
      rw [S.deriv_E _ hGn, Derivation.leibniz, derivation_ratCast, S.deriv_Lg hAP]
      simp only [smul_eq_mul, mul_zero, add_zero]
    have hτy : τ * y = 1 := inv_mul_cancel₀ hy0
    have hτ1 : τ′ = -((((1 / (n : ℚ) : ℚ) : L) * ((Arad.eval S X)′ / Arad.eval S X)) * τ) := by
      have h := congrArg (fun z : L => z′) hτy
      simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, hy'] at h
      have h2 : (τ′ + (((1 / (n : ℚ) : ℚ) : L) * ((Arad.eval S X)′ / Arad.eval S X)) * τ) * y = 0 := by
        linear_combination h
      have h3 := (mul_eq_zero.mp h2).resolve_right hy0
      linear_combination h3
    have hA' : (Arad.eval S X)′ = φ0 (Tower.base.D a) * θ + φ0 a * ((q : L) * θ) +
        φ0 (Tower.base.D b) := by
      rw [hAval, map_add, Derivation.leibniz, hθ', ← hφ0D, ← hφ0D]
      simp only [smul_eq_mul]
      ring
    have hτn : τ ^ n = (φ0 a * θ + φ0 b)⁻¹ := by rw [hτdef, inv_pow, hyn, hAval]
    have hA0' : φ0 a * θ + φ0 b ≠ 0 := hAval ▸ hA0
    rw [hτ1, hA', hAval]
    simp only [etaP, alphaOf, betaOf, CPolynomial.toPoly_add, CPolynomial.toPoly_mul,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly, CPolynomial.toPoly_pow, eval₂_add, eval₂_mul,
      eval₂_C, eval₂_X, eval₂_pow, map_div₀, map_neg, map_add, map_sub, map_mul, map_ratCast,
      map_natCast]
    rw [pow_succ, hτn]
    push_cast
    have ha : (φ0 a)⁻¹ * φ0 a = 1 := inv_mul_cancel₀ ha0L
    have hAi : (φ0 a * θ + φ0 b)⁻¹ * (φ0 a * θ + φ0 b) = 1 := inv_mul_cancel₀ hA0'
    linear_combination (τ * (n : L)⁻¹ * (φ0 a * θ + φ0 b)⁻¹ * φ0 (Tower.base.D a) * θ) * ha -
      (τ * (n : L)⁻¹ * (φ0 (Tower.base.D a) * (φ0 a)⁻¹ + (q : L))) * hAi
  obtain ⟨ρ, hρD, hρup, hρt⟩ := exists_lift1 φ0 hφ0D τ htrτ _ hτ'
  refine ⟨ρ, ρ.injective, (hρup (Lvl.x 0)).trans hφ0x, hρD, ?_, ?_, ?_⟩
  · rw [hρt, hτdef, inv_inv, hyn]
  · rw [hρup, hρup, hAval]
  · obtain ⟨hden, hFsum⟩ := forIn_sum n _ s 0 F hF
    rw [hFsum, zero_add, hnfe.2, map_list_sum, List.map_map]
    unfold tval
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hθt : ρ (((Lvl.t 0 : Lvl 1) ^ (-(n : ℤ)) - Lvl.up b) / Lvl.up a) = φθ (Lvl.t 0) := by
      rw [map_div₀, map_sub, map_zpow₀, hρt, hρup, hρup, hφθt, hθτ, hτdef, zpow_neg, zpow_natCast,
        inv_pow, inv_inv, inv_inv, div_eq_mul_inv]
    simp only [Function.comp_apply, map_mul, map_zpow₀]
    rw [substTheta_eval a b n ρ φθ (fun g => (hρup g).trans (hφθup g).symm) hθt, hρt]
    congr 1
    have hm : x.1 = (1 / (n : ℚ)) * (((x.1 * n).num : ℤ) : ℚ) := by
      have := hden x hx
      rw [(Rat.den_eq_one_iff _).mp this]
      field_simp
    generalize hmz : (x.1 * (n : ℚ)).num = m at hm
    rw [hm, wA_zmul hGn, ← hydef, hτdef, zpow_neg, inv_zpow, inv_inv]

end Main

end Risch.NLM

import Risch.NLM.Model

/-!
# ADR 0028 stage X4b (part 6): `L` over the model (X-S7's tower)

Every subterm value of `e` lies in any subfield containing `X`, `θ = E(qX)`, `ℓ = Lg A` and the
radical nodes' values (`nf_subterm_mem`, along `nf`'s recursion), so by `hgen` `L` is generated over
the model's image by `ℓ` (a log of `A`) and `y₁ = E(ℓ/n)` (algebraic: `y₁ⁿ = A`). The front end's
facts (`toG0X_facts`) and the divisibility of the radical exponents (`dvd_foldl_lcm`,
`mul_den_of_dvd`) give the radical nodes as powers of `y₁`.
-/

namespace Risch.NLM.Core

open Risch Risch.Build Risch.Route

universe u

lemma self_mem_subterms (e : Expr) : e ∈ e.subterms := by
  rw [Expr.mem_subterms]
  cases e <;> simp [Expr.allSub]

lemma subterms_trans {s e' e : Expr} (hs : s ∈ e'.subterms) (he : e' ∈ e.subterms) :
    s ∈ e.subterms := by
  rw [Expr.mem_subterms] at *; exact Expr.allSub_trans hs he

variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- **Every subterm value lies in `F′`** when `F′` contains `X`, `θ = E(qX)`, `ℓ = Lg A` and the
radical nodes' values (along `nf`'s recursion; `A`'s own subterms by induction on size). -/
theorem nf_subterm_mem (S : ExpLog L) (X : L) (F' : Subfield L) {q : ℚ} (hq : q ≠ 0)
    (hqA : (q : L) * X ∈ S.A) (rad e : Expr) (hX : X ∈ F') (hθ : S.E ((q : L) * X) ∈ F')
    (hℓ : S.Lg (rad.eval S X) ∈ F')
    (hexp : ∀ c : ℚ, Expr.exp (.mul (.rat c) (.log rad)) ∈ e.subterms →
      S.E ((c : L) * S.Lg (rad.eval S X)) ∈ F')
    (hrad : ∃ s, nf q rad rad = some s) :
    ∀ (k : ℕ) (e' : Expr), sizeOf e' ≤ k → e' ∈ e.subterms → ∀ s, nf q rad e' = some s →
      ∀ sub ∈ e'.subterms, sub.eval S X ∈ F' := by
  intro k
  induction k with
  | zero => intro e' hk; cases e' <;> simp at hk
  | succ k ih =>
    intro e' hk he' s hs sub hsub
    have hval : ∀ a : Expr, sizeOf a ≤ k → a ∈ e.subterms → (∃ s', nf q rad a = some s') →
        a.eval S X ∈ F' := fun a ha hae ⟨s', hs'⟩ => ih a ha hae s' hs' a (self_mem_subterms a)
    cases e' with
    | x =>
      simp only [Expr.mem_subterms, Expr.allSub, List.mem_singleton] at hsub
      subst hsub; exact hX
    | rat r =>
      simp only [Expr.mem_subterms, Expr.allSub, List.mem_singleton] at hsub
      subst hsub; exact SubfieldClass.ratCast_mem F' r
    | log a => simp [nf] at hs
    | add a b =>
      rcases ha : nf q rad a with _ | sa <;> rcases hb : nf q rad b with _ | sb <;>
        simp [nf, ha, hb] at hs
      simp only [Expr.add.sizeOf_spec] at hk
      have hae : a ∈ e.subterms := subterms_trans (Expr.mem_subterms_add.mpr (.inr (.inl
        (self_mem_subterms a)))) he'
      have hbe : b ∈ e.subterms := subterms_trans (Expr.mem_subterms_add.mpr (.inr (.inr
        (self_mem_subterms b)))) he'
      rcases Expr.mem_subterms_add.mp hsub with rfl | h' | h'
      · exact F'.add_mem (hval a (by omega) hae ⟨_, ha⟩) (hval b (by omega) hbe ⟨_, hb⟩)
      · exact ih a (by omega) hae _ ha sub h'
      · exact ih b (by omega) hbe _ hb sub h'
    | mul a b =>
      rcases ha : nf q rad a with _ | sa <;> rcases hb : nf q rad b with _ | sb <;>
        simp [nf, ha, hb] at hs
      simp only [Expr.mul.sizeOf_spec] at hk
      have hae : a ∈ e.subterms := subterms_trans (Expr.mem_subterms_mul.mpr (.inr (.inl
        (self_mem_subterms a)))) he'
      have hbe : b ∈ e.subterms := subterms_trans (Expr.mem_subterms_mul.mpr (.inr (.inr
        (self_mem_subterms b)))) he'
      rcases Expr.mem_subterms_mul.mp hsub with rfl | h' | h'
      · exact F'.mul_mem (hval a (by omega) hae ⟨_, ha⟩) (hval b (by omega) hbe ⟨_, hb⟩)
      · exact ih a (by omega) hae _ ha sub h'
      · exact ih b (by omega) hbe _ hb sub h'
    | neg a =>
      rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at hs
      simp only [Expr.neg.sizeOf_spec] at hk
      have hu := Expr.mem_subterms_unary (s := sub) (a := a) (f := Expr.neg) rfl
      have hae : a ∈ e.subterms := subterms_trans ((Expr.mem_subterms_unary (f := Expr.neg) rfl).mpr
        (.inr (self_mem_subterms a))) he'
      rcases hu.mp hsub with rfl | h'
      · exact F'.neg_mem (hval a (by omega) hae ⟨_, ha⟩)
      · exact ih a (by omega) hae _ ha sub h'
    | inv a =>
      rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at hs
      simp only [Expr.inv.sizeOf_spec] at hk
      have hu := Expr.mem_subterms_unary (s := sub) (a := a) (f := Expr.inv) rfl
      have hae : a ∈ e.subterms := subterms_trans ((Expr.mem_subterms_unary (f := Expr.inv) rfl).mpr
        (.inr (self_mem_subterms a))) he'
      rcases hu.mp hsub with rfl | h'
      · exact F'.inv_mem (hval a (by omega) hae ⟨_, ha⟩)
      · exact ih a (by omega) hae _ ha sub h'
    | zpow a z =>
      rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at hs
      simp only [Expr.zpow.sizeOf_spec] at hk
      have hu := Expr.mem_subterms_unary (s := sub) (a := a) (f := fun a => Expr.zpow a z) rfl
      have hae : a ∈ e.subterms := subterms_trans ((Expr.mem_subterms_unary
        (f := fun a => Expr.zpow a z) rfl).mpr (.inr (self_mem_subterms a))) he'
      rcases hu.mp hsub with rfl | h'
      · exact zpow_mem (hval a (by omega) hae ⟨_, ha⟩) z
      · exact ih a (by omega) hae _ ha sub h'
    | exp a =>
      have hu := Expr.mem_subterms_unary (s := sub) (a := a) (f := Expr.exp) rfl
      rw [nf] at hs
      rcases hl : linExp? (Expr.exp a) with _ | r
      · rcases hr : radNode? (Expr.exp a) with _ | ⟨c, a'⟩
        · simp [hl, hr] at hs
        · simp only [hl, hr] at hs
          split_ifs at hs with haa
          subst haa
          have he := radNode?_spec hr
          simp only [Expr.exp.injEq] at he
          subst he
          have hℓ' : (c : L) * S.Lg (a'.eval S X) ∈ F' :=
            F'.mul_mem (SubfieldClass.ratCast_mem F' c) hℓ
          rcases hu.mp hsub with rfl | h'
          · exact hexp c he'
          · simp only [Expr.mem_subterms, Expr.allSub, List.mem_append, List.mem_singleton] at h'
            rcases h' with (h' | h' | h') | h'
            · subst h'; exact SubfieldClass.ratCast_mem F' c
            · -- a subterm of the radicand
              simp only [Expr.exp.sizeOf_spec, Expr.mul.sizeOf_spec, Expr.log.sizeOf_spec] at hk
              obtain ⟨s', hs'⟩ := hrad
              have hre : a' ∈ e.subterms := subterms_trans (by
                rw [Expr.mem_subterms]; simp [Expr.allSub, Expr.mem_subterms.mp
                  (self_mem_subterms a')]) he'
              exact ih a' (by omega) hre s' hs' sub (Expr.mem_subterms.mpr h')
            · subst h'; exact hℓ
            · subst h'; exact hℓ'
      · simp only [hl] at hs
        split_ifs at hs with hden
        have hk' : r = ((r / q).num : ℚ) * q := by
          rw [(Rat.den_eq_one_iff _).mp hden, div_mul_cancel₀ _ hq]
        have hE : S.E ((r : L) * X) ∈ F' := by
          have : (r : L) * X = ((r / q).num : ℤ) • ((q : L) * X) := by
            rw [zsmul_eq_mul]; conv_lhs => rw [hk']
            push_cast; ring
          rw [this, S.E_zsmul hqA]; exact zpow_mem hθ _
        rcases linExp?_spec hl with ⟨he, rfl⟩ | he <;> simp only [Expr.exp.injEq] at he <;> subst he
        · rcases hu.mp hsub with rfl | h'
          · simpa [Expr.eval] using hE
          · simp only [Expr.mem_subterms, Expr.allSub, List.mem_singleton] at h'
            subst h'; exact hX
        · rcases hu.mp hsub with rfl | h'
          · exact hE
          · simp only [Expr.mem_subterms, Expr.allSub, List.mem_append, List.mem_singleton] at h'
            rcases h' with (h' | h') | h'
            · subst h'; exact SubfieldClass.ratCast_mem F' r
            · subst h'; exact hX
            · subst h'; exact F'.mul_mem (SubfieldClass.ratCast_mem F' r) hX

/-- What `toG0X` computed, unfolded (for X-S7). -/
lemma toG0X_facts {e : Expr} {P : G0XProblem} (h : toG0X e = some P) :
    Trig.chooseQ (thetaRs e) = some P.q ∧ (∃ c0, (radNodes e).head? = some (c0, P.rad)) ∧
    (∀ x ∈ radNodes e, x.2 = P.rad) ∧
    P.n = ((radNodes e).map (·.1.den)).foldl Nat.lcm 1 ∧
    (∃ s, nf P.q P.rad P.rad = some s) ∧ (∃ s, nf P.q P.rad e = some s) ∧
    notPowerGuard P.b P.n = true := by
  simp only [toG0X, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨q, hq, A, hA, hall, hn, hrest⟩ := h
  split at hrest
  swap
  · cases hrest
  rename_i cA hcA
  simp only [Option.bind_eq_some_iff, Option.ite_none_left_eq_some, not_or] at hrest
  obtain ⟨ab, hab, ⟨ha0, hb0⟩, hguard, s, hs, F, hF, -, hPeq⟩ := hrest
  simp only [pure, Option.some.injEq] at hPeq
  subst hPeq
  obtain ⟨c0, Arad⟩ := A
  refine ⟨hq, ⟨c0, hA⟩, by simpa using hall, rfl, ⟨_, hcA⟩, ⟨s, hs⟩, by simpa using hguard⟩

lemma dvd_foldl_lcm : ∀ (l : List ℕ) (acc : ℕ), acc ∣ l.foldl Nat.lcm acc ∧
    ∀ d ∈ l, d ∣ l.foldl Nat.lcm acc := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons d l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (Nat.lcm acc d)
    refine ⟨(Nat.dvd_lcm_left acc d).trans h1, fun d' hd' => ?_⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact (Nat.dvd_lcm_right acc d').trans h1
    · exact h2 d' hd'

lemma mul_den_of_dvd {c : ℚ} {n : ℕ} (h : c.den ∣ n) : (c * n).den = 1 := by
  obtain ⟨k, hk⟩ := h
  have : c * n = ((c.num * k : ℤ) : ℚ) := by
    rw [hk]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [this]; rfl

end Risch.NLM.Core

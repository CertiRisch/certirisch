import Risch.TanP.Sound

/-!
# ADR 0053 T5: the class (TP-S9, TP-S5, TP-S8a) and completeness under it (TP-S6)

`inTanClass?` decides TD8's `InTanClass` (TP-S9); a computed problem is in the class (TP-S5);
`toTan` refuses `outOfClass` exactly outside the class (TP-S8a); in the class and defined in some
model, the problem is computed (TP-S6: `pull` fails only at an inverse of `0`, which a defined
`e` excludes, since `pull`'s values evaluate to the subterms' values, `pull_value`).
-/

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run
open scoped Differential

universe u

section ClassLemmas

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem mapM_some_mem_fwd {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ x ∈ l, ∃ y ∈ l', f x = some y
  | [], _, _ => by simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, List.mem_cons_self, ha⟩
        · obtain ⟨y, hy, hfy⟩ := mapM_some_mem_fwd hl x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem mapM_some_of_forall {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, f x = some y) → ∃ l', l.mapM f = some l'
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := mapM_some_of_forall (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

omit [DecidableEq K] [CharZero K] [ConstSpan K] in
/-- An affine form has no trig node. -/
theorem Affine.trigArgs_nil {a : ExprT K} {α β : K} (h : Affine a α β) : a.trigArgs = [] := by
  induction h <;> simp_all [ExprT.trigArgs]

/-- `front`'s output lets `mult` read every trig argument. -/
theorem front_mult {e : ExprT K} {q : ℚ} {a₀ b₀ : K} (h : front e = some (q, a₀, b₀)) :
    ∀ a ∈ e.trigArgs, ∃ n, mult q a₀ b₀ a = some n := by
  simp only [front, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨forms, hf, ⟨a₁, b₁⟩, hh, h⟩ := h
  dsimp only at h
  split_ifs at h with ha
  · simp at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨rs, hr, h⟩ := h
  split_ifs at h with hq
  · simp at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hne : forms ≠ [] := by intro h0; simp [h0] at hh
  have hrs : rs ≠ [] := mapM_some_ne_nil hr hne
  have h0 : ∀ r ∈ rs, r ≠ 0 := fun r hrs => by
    obtain ⟨ab, -, hab⟩ := mapM_some_mem hr r hrs
    exact (ratioTo_spec hab).1
  obtain ⟨-, hden, -⟩ := qgcd_spec rs hrs h0
  intro a ha'
  obtain ⟨ab, hab, hla⟩ := mapM_some_mem_fwd hf a ha'
  obtain ⟨r, hr', hrab⟩ := mapM_some_mem_fwd hr ab hab
  refine ⟨(r / qgcd rs).num, ?_⟩
  simp [mult, hla, hrab, hden r hr']

end ClassLemmas

section Class

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

omit [DecidableEq K] [CharZero K] [ConstSpan K] in
private theorem bareX_false_of_ratTrig {α β : K} {e : ExprT K} (h : RatTrig α β e) :
    bareX e = false := by
  induction h <;> simp_all [bareX]

omit [ConstSpan K] in
private theorem ratTrig_of_front {q : ℚ} {a₀ b₀ : K} (hq : q ≠ 0) :
    ∀ (e : ExprT K), bareX e = false →
      (∀ a ∈ e.trigArgs, ∃ r : ℚ, r ≠ 0 ∧ linT a = some ((r : K) * a₀, (r : K) * b₀)) →
      RatTrig ((q : K) * a₀) ((q : K) * b₀) e
  | .x, hb, _ => by simp [bareX] at hb
  | .cst c, _, _ => .cst c
  | .add a b, hb, ht => by
    simp only [bareX, Bool.or_eq_false_iff] at hb
    exact .add (ratTrig_of_front hq a hb.1 fun x hx => ht x (by simp [ExprT.trigArgs, hx]))
      (ratTrig_of_front hq b hb.2 fun x hx => ht x (by simp [ExprT.trigArgs, hx]))
  | .mul a b, hb, ht => by
    simp only [bareX, Bool.or_eq_false_iff] at hb
    exact .mul (ratTrig_of_front hq a hb.1 fun x hx => ht x (by simp [ExprT.trigArgs, hx]))
      (ratTrig_of_front hq b hb.2 fun x hx => ht x (by simp [ExprT.trigArgs, hx]))
  | .neg a, hb, ht => .neg (ratTrig_of_front hq a hb ht)
  | .inv a, hb, ht => .inv (ratTrig_of_front hq a hb ht)
  | .zpow a k, hb, ht => .zpow k (ratTrig_of_front hq a hb ht)
  | .sin a, _, ht => by
    obtain ⟨r, hr, hl⟩ := ht a (by simp [ExprT.trigArgs])
    refine .sin (r / q) (div_ne_zero hr hq) ?_
    have hq' : (q : K) ≠ 0 := by exact_mod_cast hq
    have h1 : ((r / q : ℚ) : K) * ((q : K) * a₀) = (r : K) * a₀ := by push_cast; field_simp
    have h2 : ((r / q : ℚ) : K) * ((q : K) * b₀) = (r : K) * b₀ := by push_cast; field_simp
    rw [h1, h2]; exact (linT_iff a _ _).mp hl
  | .cos a, _, ht => by
    obtain ⟨r, hr, hl⟩ := ht a (by simp [ExprT.trigArgs])
    refine .cos (r / q) (div_ne_zero hr hq) ?_
    have hq' : (q : K) ≠ 0 := by exact_mod_cast hq
    have h1 : ((r / q : ℚ) : K) * ((q : K) * a₀) = (r : K) * a₀ := by push_cast; field_simp
    have h2 : ((r / q : ℚ) : K) * ((q : K) * b₀) = (r : K) * b₀ := by push_cast; field_simp
    rw [h1, h2]; exact (linT_iff a _ _).mp hl

omit [DecidableEq K] [ConstSpan K] [CharZero K] in
private theorem trigArgs_affine_of_ratTrig {α β : K} :
    ∀ {e : ExprT K}, RatTrig α β e → ∀ a ∈ e.trigArgs, ∃ r : ℚ, r ≠ 0 ∧ Affine a ((r : K) * α) ((r : K) * β)
  | _, .cst _ => by simp [ExprT.trigArgs]
  | _, .add h1 h2 => by
    intro a ha; simp only [ExprT.trigArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact trigArgs_affine_of_ratTrig h1 a ha
    · exact trigArgs_affine_of_ratTrig h2 a ha
  | _, .mul h1 h2 => by
    intro a ha; simp only [ExprT.trigArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact trigArgs_affine_of_ratTrig h1 a ha
    · exact trigArgs_affine_of_ratTrig h2 a ha
  | _, .neg h1 => fun a ha => trigArgs_affine_of_ratTrig h1 a ha
  | _, .inv h1 => fun a ha => trigArgs_affine_of_ratTrig h1 a ha
  | _, .zpow _ h1 => fun a ha => trigArgs_affine_of_ratTrig h1 a ha
  | _, .sin r hr ha => by
    intro a' ha'
    simp only [ExprT.trigArgs, ha.trigArgs_nil, List.mem_singleton] at ha'
    subst ha'; exact ⟨r, hr, ha⟩
  | _, .cos r hr ha => by
    intro a' ha'
    simp only [ExprT.trigArgs, ha.trigArgs_nil, List.mem_singleton] at ha'
    subst ha'; exact ⟨r, hr, ha⟩

/-- **TP-S9. The class is decided on the input alone.** -/
theorem inTanClass?_iff (e : ExprT K) : inTanClass? e = true ↔ InTanClass e := by
  constructor
  · intro h
    simp only [inTanClass?, Bool.and_eq_true, Option.isSome_iff_exists, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨q, a₀, b₀⟩, hf⟩, hb⟩ := h
    obtain ⟨hq, ha, -⟩ := front_spec hf
    -- every trig argument is a nonzero rational multiple of `(a₀, b₀)`
    have hargs : ∀ a ∈ e.trigArgs, ∃ r : ℚ, r ≠ 0 ∧ linT a = some ((r : K) * a₀, (r : K) * b₀) := by
      simp only [front, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hf
      obtain ⟨forms, hfm, ⟨a₁, b₁⟩, hh, hf⟩ := hf
      dsimp only at hf
      split_ifs at hf with ha1
      · simp at hf
      rw [Option.bind_eq_some_iff] at hf
      obtain ⟨rs', hr', hf⟩ := hf
      split_ifs at hf with hq'
      · simp at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl, rfl⟩ := hf
      intro a ha'
      obtain ⟨ab, hab, hla⟩ := mapM_some_mem_fwd hfm a ha'
      obtain ⟨r, -, hrab⟩ := mapM_some_mem_fwd hr' ab hab
      obtain ⟨hr0, rfl⟩ := ratioTo_spec hrab
      exact ⟨r, hr0, hla⟩
    have hne : e.trigArgs ≠ [] := by
      intro h0
      simp only [front, h0, List.mapM_nil, Option.bind_eq_bind, Option.bind_none] at hf
      exact absurd hf (by simp)
    refine ⟨hne, (q : K) * a₀, (q : K) * b₀, mul_ne_zero (by exact_mod_cast hq) ha, ?_⟩
    exact ratTrig_of_front hq e hb hargs
  · rintro ⟨hne, α, β, hα, hR⟩
    have hb := bareX_false_of_ratTrig hR
    have hargs := trigArgs_affine_of_ratTrig hR
    -- the forms
    obtain ⟨forms, hf⟩ := mapM_some_of_forall (f := linT) (l := e.trigArgs) fun a ha => by
      obtain ⟨r, -, haff⟩ := hargs a ha
      exact ⟨_, (linT_iff a _ _).mpr haff⟩
    have hforms : ∀ y ∈ forms, ∃ r : ℚ, r ≠ 0 ∧ y = ((r : K) * α, (r : K) * β) := by
      intro y hy
      obtain ⟨a, ha, hla⟩ := mapM_some_mem hf y hy
      obtain ⟨r, hr, haff⟩ := hargs a ha
      exact ⟨r, hr, Option.some.inj (hla.symm.trans ((linT_iff a _ _).mpr haff))⟩
    have hfne : forms ≠ [] := mapM_some_ne_nil hf hne
    obtain ⟨y₀, ys, hys⟩ := List.exists_cons_of_ne_nil hfne
    obtain ⟨r₀, hr₀, hy₀⟩ := hforms y₀ (by simp [hys])
    have hr₀K : (r₀ : K) ≠ 0 := by exact_mod_cast hr₀
    have hratio : ∀ y ∈ forms, ∃ r, ratioTo ((r₀ : K) * α) ((r₀ : K) * β) y = some r := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := hforms y hy
      refine ⟨r / r₀, ?_⟩
      have hd : (r : K) * α / ((r₀ : K) * α) = ((r / r₀ : ℚ) : K) := by
        push_cast; field_simp
      have hro : ratOf? ((r : K) * α / ((r₀ : K) * α)) = some (r / r₀) := by
        rw [hd]; exact (ratOf?_spec _ _).mpr rfl
      have hc : r / r₀ ≠ 0 ∧ (r : K) * α = ((r / r₀ : ℚ) : K) * ((r₀ : K) * α) ∧
          (r : K) * β = ((r / r₀ : ℚ) : K) * ((r₀ : K) * β) := by
        refine ⟨div_ne_zero hr hr₀, ?_, ?_⟩ <;> push_cast <;> field_simp
      simp only [ratioTo, Option.bind_eq_bind, hro, Option.bind_some]
      exact ite_eq_left_iff.mpr fun h => absurd hc h
    obtain ⟨rs, hrs⟩ := mapM_some_of_forall hratio
    have hrsne : rs ≠ [] := mapM_some_ne_nil hrs hfne
    have hrs0 : ∀ r ∈ rs, r ≠ 0 := fun r hr => by
      obtain ⟨ab, -, hab⟩ := mapM_some_mem hrs r hr
      exact (ratioTo_spec hab).1
    obtain ⟨hqpos, -, -⟩ := qgcd_spec rs hrsne hrs0
    simp only [inTanClass?, hb, Bool.not_false, Bool.and_true, Option.isSome_iff_exists]
    refine ⟨(qgcd rs, (r₀ : K) * α, (r₀ : K) * β), ?_⟩
    have hhead : forms.head? = some ((r₀ : K) * α, (r₀ : K) * β) := by rw [hys, ← hy₀]; rfl
    have ha0 : (r₀ : K) * α ≠ 0 := mul_ne_zero hr₀K hα
    simp only [front, hf, Option.bind_eq_bind, Option.bind_some, hhead]
    simp only [ha0, ↓reduceIte, hrs, Option.bind_some, hqpos.ne', Option.pure_def]

end Class

section Complete

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- `toTan` refuses `outOfClass` exactly when the class check fails. -/
theorem toTan_outOfClass_iff_bool (e : ExprT K) :
    toTan e = .error .outOfClass ↔ inTanClass? e = false := by
  unfold toTan inTanClass?
  cases hf : front e with
  | none => simp
  | some qab =>
    obtain ⟨q, a₀, b₀⟩ := qab
    by_cases hb : bareX e = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.not_false,
        Bool.and_self, Bool.true_eq_false, iff_false]
      cases pull q a₀ b₀ e <;> simp

/-- **TP-S5. A computed problem means `e` is in the class.** -/
theorem inTanClass_of_toTan (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :
    InTanClass e := by
  rw [← inTanClass?_iff]
  cases h : inTanClass? e
  · rw [(toTan_outOfClass_iff_bool e).mpr h] at hp; cases hp
  · rfl

/-- **TP-S8a. `outOfClass`, exactly.** -/
theorem toTan_outOfClass_iff (e : ExprT K) :
    toTan e = .error .outOfClass ↔ ¬ InTanClass e := by
  rw [toTan_outOfClass_iff_bool, ← inTanClass?_iff]; simp

/-- `pull` succeeds on a defined expression whose trig arguments `mult` reads (`φ` sends `pull`'s
values to the subterms' values, `pull_value`, so an inverted value is not `0`). -/
theorem pull_some {q : ℚ} {a₀ b₀ : K} (hq : q ≠ 0) {L : Type u} [Field L] [Differential L]
    [CharZero L] (σ : K →+* L) (T : TrigFns L) (X : L)
    (hA : σ ((q : K) * a₀) * X + σ ((q : K) * b₀) ∈ T.A) (φ : LvlK K 0 →+* L)
    (hφ : ∀ c, φ (LvlK.const c) = σ c)
    (hs : φ s1 = T.S (σ ((q : K) * a₀) * X + σ ((q : K) * b₀)))
    (hc : φ c1 = T.C (σ ((q : K) * a₀) * X + σ ((q : K) * b₀))) :
    ∀ (e : ExprT K), bareX e = false → (∀ a ∈ e.trigArgs, ∃ n, mult q a₀ b₀ a = some n) →
      e.Defined σ T X → ∃ v, pull q a₀ b₀ e = some v
  | .x, hb, _, _ => by simp [bareX] at hb
  | .cst c, _, _, _ => ⟨_, rfl⟩
  | .add a b, hb, hm, hd => by
    simp only [bareX, Bool.or_eq_false_iff] at hb
    obtain ⟨u, hu⟩ := pull_some hq σ T X hA φ hφ hs hc a hb.1
      (fun x hx => hm x (by simp [ExprT.trigArgs, hx])) hd.1
    obtain ⟨v, hv⟩ := pull_some hq σ T X hA φ hφ hs hc b hb.2
      (fun x hx => hm x (by simp [ExprT.trigArgs, hx])) hd.2
    exact ⟨u + v, by simp [pull, hu, hv]⟩
  | .mul a b, hb, hm, hd => by
    simp only [bareX, Bool.or_eq_false_iff] at hb
    obtain ⟨u, hu⟩ := pull_some hq σ T X hA φ hφ hs hc a hb.1
      (fun x hx => hm x (by simp [ExprT.trigArgs, hx])) hd.1
    obtain ⟨v, hv⟩ := pull_some hq σ T X hA φ hφ hs hc b hb.2
      (fun x hx => hm x (by simp [ExprT.trigArgs, hx])) hd.2
    exact ⟨u * v, by simp [pull, hu, hv]⟩
  | .neg a, hb, hm, hd => by
    obtain ⟨u, hu⟩ := pull_some hq σ T X hA φ hφ hs hc a hb hm hd
    exact ⟨-u, by simp [pull, hu]⟩
  | .inv a, hb, hm, hd => by
    obtain ⟨u, hu⟩ := pull_some hq σ T X hA φ hφ hs hc a hb hm hd.1
    have hev := pull_value hq σ T X hA φ hφ hs hc a u hu
    have hu0 : u ≠ 0 := by
      rintro rfl; exact hd.2 (by rw [hev, map_zero])
    exact ⟨u⁻¹, by simp [pull, hu, hu0]⟩
  | .zpow a k, hb, hm, hd => by
    obtain ⟨u, hu⟩ := pull_some hq σ T X hA φ hφ hs hc a hb hm hd.1
    have hev := pull_value hq σ T X hA φ hφ hs hc a u hu
    have hk : ¬ (k < 0 ∧ u = 0) := by
      rintro ⟨hk, rfl⟩; exact hd.2 hk (by rw [hev, map_zero])
    exact ⟨u ^ k, by simp only [pull, hu, Option.bind_eq_bind, Option.bind_some, hk, ↓reduceIte,
      Option.pure_def]⟩
  | .sin a, _, hm, _ => by
    obtain ⟨n, hn⟩ := hm a (by simp [ExprT.trigArgs])
    exact ⟨(scn n).1, by simp [pull, hn]⟩
  | .cos a, _, hm, _ => by
    obtain ⟨n, hn⟩ := hm a (by simp [ExprT.trigArgs])
    exact ⟨(scn n).2, by simp [pull, hn]⟩

/-- **TP-S6. Completeness under the precondition (⇒).** -/
theorem toTan_complete (e : ExprT K) (he : InTanClass e) {L : Type u} [Field L] [Differential L]
    [CharZero L] (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined σ T X) : ∃ p, toTan e = .ok p := by
  have hc? := (inTanClass?_iff e).mpr he
  simp only [inTanClass?, Bool.and_eq_true, Option.isSome_iff_exists, Bool.not_eq_true'] at hc?
  obtain ⟨⟨⟨q, a₀, b₀⟩, hf⟩, hb⟩ := hc?
  obtain ⟨hq, ha, -⟩ := front_spec hf
  have hA := theta_mem_A hf σ T X hdef
  set θ₀ : L := σ ((q : K) * a₀) * X + σ ((q : K) * b₀) with hθdef
  have hθ' : θ₀′ = σ ((q : K) * a₀) := by
    simp only [θ₀, map_add, Derivation.leibniz, hσ, hX, smul_eq_mul]; ring
  have hc0 : σ ((q : K) * a₀) ≠ 0 :=
    (map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast hq) ha)
  obtain ⟨-, h1t, hSt, hCt, ht'⟩ := T.half_angle θ₀ hA (hθ' ▸ hc0)
  set t : L := T.S θ₀ / (1 + T.C θ₀) with htdef
  have htne : t′ ≠ 0 := by
    rw [ht']; exact div_ne_zero (mul_ne_zero (hθ' ▸ hc0) h1t) two_ne_zero
  set φ := phiT σ hσ t htne
  have hφx : φ tT = t := phiT_x σ hσ t htne
  have hs : φ s1 = T.S θ₀ := by
    rw [hSt]; simp only [s1, map_div₀, map_mul, map_add, map_pow, map_one, map_ofNat, hφx]
  have hcc : φ c1 = T.C θ₀ := by
    rw [hCt]; simp only [c1, map_div₀, map_sub, map_add, map_pow, map_one, hφx]
  obtain ⟨f, hpl⟩ := pull_some hq σ T X hA φ (phiT_const σ hσ t htne) hs hcc e hb
    (front_mult hf) hdef
  exact ⟨⟨q, a₀, b₀, f * (2 / (LvlK.const ((q : K) * a₀) * (1 + tT ^ 2)))⟩,
    by simp only [toTan, hf, hb, hpl]; rfl⟩

end Complete

end Risch.TanP

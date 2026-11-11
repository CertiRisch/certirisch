import Risch.Route.Sound

/-!
# ADR 0014, R2: non-vacuity (K7, K7-sub) and no-flip (K8)

On G5's (J5's) model of the routed input, an exp/log structure from two families
(`ofFamilies`, ADR 0008): each log step `(generator, argument)`, each exp step
`(argument, generator)`, and the radical `(gen_{log a}/n, y)` in place of `log a`'s pair. The
families are independent because the stored tower is regular (`w_indep`, with rational
coefficients for the root). Then `e` is defined, its subterms' values are the realization's, and
they generate.
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub
open scoped Differential

/-- The tower's families at the stored steps: `θ = t, ρ = u` for `log u`, `θ = b, ρ = t` for
`exp b`. -/
theorem theta_rad_argsTop : ∀ {m : ℕ} (T : Tower m) (i : Fin m) (q : StepKind × Lvl m),
    (argsTop T)[(i : ℕ)]? = some q →
      (q.1 = .log → T.theta i = Lvl.gens m i.succ ∧ T.rad i = q.2) ∧
      (q.1 = .exp → T.theta i = q.2 ∧ T.rad i = Lvl.gens m i.succ)
  | 0, .base, i, _, _ => i.elim0
  | k + 1, .snoc T s, i, q, hq => by
    refine Fin.lastCases ?_ (fun j => ?_) i hq
    · intro hq
      have hl := argsTop_snoc_last T s
      simp only [Fin.val_last] at hq
      rw [hq] at hl
      cases s with
      | log u hu =>
        cases hl
        simp [Tower.rad, Lvl.gens, LvlK.gens, Fin.lastCases_last, Lvl.t]
      | exp b =>
        cases hl
        simp [Tower.rad, Lvl.gens, LvlK.gens, Fin.lastCases_last, Lvl.t]
    · intro hq
      have hlen : (j : ℕ) < (argsTop T).length := by rw [argsTop_length]; exact j.2
      obtain ⟨q', hq'⟩ : ∃ q', (argsTop T)[(j : ℕ)]? = some q' :=
        ⟨_, List.getElem?_eq_getElem hlen⟩
      have hup := argsTop_snoc_lt T s hq'
      simp only [Fin.val_castSucc] at hq
      rw [hq] at hup
      cases hup
      obtain ⟨h1, h2⟩ := theta_rad_argsTop T j q' hq'
      have hg : Lvl.gens (k + 1) j.castSucc.succ = Lvl.up (Lvl.gens k j.succ) := by
        rw [show j.castSucc.succ = j.succ.castSucc from rfl, Lvl.gens_castSucc]
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · obtain ⟨a, b⟩ := h1 hk
        cases s <;> simp only [Tower.theta, Tower.rad, Fin.lastCases_castSucc, a, b, hg] <;> simp
      · obtain ⟨a, b⟩ := h2 hk
        cases s <;> simp only [Tower.theta, Tower.rad, Fin.lastCases_castSucc, a, b, hg] <;> simp

/-- A ring hom out of a level lands in every subfield containing the images of the generators. -/
theorem ringHom_mem_of_gens {L : Type u} [Field L] {m : ℕ} (ρ : Lvl m →+* L) (F : Subfield L)
    (h : ∀ i, ρ (Lvl.gens m i) ∈ F) (a : Lvl m) : ρ a ∈ F := by
  have htop : (IntermediateField.adjoin ℚ (Set.range (Lvl.gens m))).toSubfield ≤ F.comap ρ := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro w (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · show ρ (algebraMap ℚ (Lvl m) q) ∈ F
      rw [eq_ratCast, map_ratCast]; exact SubfieldClass.ratCast_mem F q
    · exact h i
  exact htop (by rw [Lvl.adjoin_gens m]; trivial)

/-- A translation that hits no key is the plain value: it agrees with `toLvl0`'s, read by any
`ev` with `ev x = X`. -/
theorem plain_eval {L : Type u} [Field L] (env : List (Expr × XYExpr)) (ev : Lvl 0 →+* L) {X y : L}
    (θ : ℕ → L) (hX : ev (Lvl.x 0) = X) : ∀ (a : Expr) (va : XYExpr) (av : Lvl 0),
      (∀ s ∈ a.subterms, env.lookup s = none) → tr env a = some va →
      toLvl0 (some (Lvl.x 0)) (fun _ => none) a = some av → va.eval X y θ = ev av := by
  intro a
  induction a with
  | x =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1; cases h1
    unfold toLvl0 at h2; simp only [Option.orElse] at h2; cases h2; exact hX.symm
  | rat q =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1; cases h1
    unfold toLvl0 at h2; simp only [Option.orElse] at h2; cases h2; simp [XYExpr.eval]
  | add a b iha ihb =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
    obtain ⟨v1, h1a, v2, h1b, rfl⟩ := h1
    unfold toLvl0 at h2; simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h2
    obtain ⟨w1, h2a, w2, h2b, rfl⟩ := h2
    simp only [XYExpr.eval, map_add]
    rw [iha v1 w1 (fun s hs => hk s (Expr.mem_subterms_add.mpr (Or.inr (Or.inl hs)))) h1a h2a,
      ihb v2 w2 (fun s hs => hk s (Expr.mem_subterms_add.mpr (Or.inr (Or.inr hs)))) h1b h2b]
  | mul a b iha ihb =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
    obtain ⟨v1, h1a, v2, h1b, rfl⟩ := h1
    unfold toLvl0 at h2; simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h2
    obtain ⟨w1, h2a, w2, h2b, rfl⟩ := h2
    simp only [XYExpr.eval, map_mul]
    rw [iha v1 w1 (fun s hs => hk s (Expr.mem_subterms_mul.mpr (Or.inr (Or.inl hs)))) h1a h2a,
      ihb v2 w2 (fun s hs => hk s (Expr.mem_subterms_mul.mpr (Or.inr (Or.inr hs)))) h1b h2b]
  | neg a iha =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
    obtain ⟨v1, h1a, rfl⟩ := h1
    unfold toLvl0 at h2; simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h2
    obtain ⟨w1, h2a, rfl⟩ := h2
    simp only [XYExpr.eval, map_neg]
    rw [iha v1 w1 (fun s hs => hk s (ExprSub.mem_trans (ExprSub.child_mem
      (by simp [Expr.children])) hs)) h1a h2a]
  | inv a iha =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
    obtain ⟨v1, h1a, rfl⟩ := h1
    unfold toLvl0 at h2; simp only [Option.orElse, bind, Option.bind_eq_some_iff] at h2
    obtain ⟨w1, h2a, h2⟩ := h2
    split_ifs at h2; simp only [pure, Option.some.injEq] at h2; subst h2
    simp only [XYExpr.eval, map_inv₀]
    rw [iha v1 w1 (fun s hs => hk s (ExprSub.mem_trans (ExprSub.child_mem
      (by simp [Expr.children])) hs)) h1a h2a]
  | zpow a k iha =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
    obtain ⟨v1, h1a, rfl⟩ := h1
    unfold toLvl0 at h2; simp only [Option.orElse, bind, Option.bind_eq_some_iff] at h2
    obtain ⟨w1, h2a, h2⟩ := h2
    split_ifs at h2; simp only [pure, Option.some.injEq] at h2; subst h2
    rw [zpowXY_eval, map_zpow₀]
    rw [iha v1 w1 (fun s hs => hk s (ExprSub.mem_trans (ExprSub.child_mem
      (by simp [Expr.children])) hs)) h1a h2a]
  | exp a _ =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1; cases h1
  | log a _ =>
    intro va av hk h1 h2
    unfold tr at h1; rw [hk _ (ExprSub.mem_self _)] at h1; cases h1

theorem zcomb_single {L : Type u} [Field L] {m : ℕ} (θ : Fin m → L) (j : Fin m) (k : ℤ) :
    zcomb (Pi.single j k) θ = (k : L) * θ j := by
  unfold zcomb
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem zprod_single {L : Type u} [Field L] {m : ℕ} (ρ : Fin m → L) (j : Fin m) (k : ℤ) :
    zprod (Pi.single j k) ρ = ρ j ^ k := by
  unfold zprod
  rw [Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The keys of `assemble`'s table on route `g0` are `exp`/`log` subterms. -/
theorem g0_keys {e a : Expr} {n : ℕ} {s : Expr} {v : XYExpr}
    (h : (s, v) ∈ radAtoms e a n ++ (stepNodes e (radAtoms e a n) (some (.log a))).zipIdx.map
      fun p => (p.1, XYExpr.gen p.2)) : isExpLog s = true := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨t, -, c, hr, hq⟩ := mem_radAtoms h
    have : s = t := (Prod.mk.inj hq).1
    subst this; rw [radNode?_eq hr]; rfl
  · obtain ⟨⟨t, l⟩, hl, hq⟩ := List.mem_map.mp h
    have : t = s := (Prod.mk.inj hq).1
    subst this
    have hm := List.mem_zipIdx_iff_getElem?.mp hl
    have ht := List.mem_of_getElem? hm
    unfold stepNodes at ht
    simp only at ht
    split_ifs at ht
    · exact (List.mem_filter.mp ht).2 |> fun h => by simp only [Bool.and_eq_true] at h; exact h.1.1
    · rcases List.mem_append.mp ht with ht | ht
      · exact (List.mem_filter.mp ht).2 |> fun h => by simp only [Bool.and_eq_true] at h; exact h.1.1
      · simp at ht; subst ht; rfl

/-! ## K7 -/

section K7

/-- **K7 (non-vacuity, route `g0`).** For a checked G0 certificate on the routed input and a
regular stored tower, E2E's hypotheses are satisfiable with `e` defined. -/
theorem routed_model_g0 {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  -- the routed problem, route `g0`
  have hp0 := hp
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
  have hlogS := log_mem_of_radicand hr
  obtain ⟨hnpos, hdvd, hBn, -⟩ := radicand_spec hr
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, hsteps, f, hf, rfl⟩ := hp
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsteps hf
  set nodes := stepNodes e (radAtoms e a n) (some (.log a)) with hnodes
  set env := radAtoms e a n ++ nodes.zipIdx.map (fun q => (q.1, XYExpr.gen q.2)) with henv
  have hsteps' : (XYProblem.toG0 ⟨.g0, n, av, ⟨Option.toList none ++ steps, f⟩⟩ s).src.steps =
      steps := by simp [XYProblem.toG0]
  have hlenm : steps.length = s.m := by
    have := hs; simp only [checkSrc, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [XYProblem.toG0] using this.1.1
  obtain ⟨hlen, hget⟩ := mapM_getElem? _ nodes steps hsteps
  -- G5's model
  let C := AlgebraicClosure ℚ
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_origRealization hc hs hreg C
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  let ρ : Lvl s.m →+* L := R.ρ
  set X := R.ev (Lvl.x 0)
  set y := R.y
  obtain ⟨hXρ, hyρ, -⟩ := checkParam_sound hc R
  -- `ρ ∘ D = w · D ∘ ρ`
  set w := R.w c
  have hw0 : w ≠ 0 := R.w_ne_zero hc
  have hρD : ∀ g, ρ (s.T.D g) = w * (ρ g)′ := by
    intro g
    have h := (R.toRealization hc hs).deriv g
    have h2 : (Scaled.of (R.ρ (s.T.D g)) : Scaled L (R.w c)) = Scaled.of (R.w c * (R.ρ g)′) := by
      rw [← Scaled.deriv_of]; exact h
    exact congrArg Scaled.val h2
  -- the step of `log a`
  have hmemA : Expr.log a ∈ nodes := extra_mem_stepNodes
  obtain ⟨ja, hja, hnja⟩ := List.getElem_of_mem hmemA
  have hjam : ja < s.m := by rw [← hlenm, hlen]; exact hja
  obtain ⟨sta, hsta, hsrca⟩ : ∃ st, steps[ja]? = some st ∧ srcStep env (.log a) = some st := by
    have := hget ja
    rw [List.getElem?_eq_getElem hja, hnja] at this
    simp only [Option.bind_some] at this
    rcases h : srcStep env (.log a) with _ | st
    · rw [h] at this; exact absurd this (by simp [List.getElem?_eq_getElem (hlen ▸ hja)])
    · exact ⟨st, by rw [this, h], rfl⟩
  obtain ⟨arga, harga, rfl⟩ : ∃ arga, tr env a = some arga ∧ sta = ⟨.log, arga⟩ := by
    simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsrca
    obtain ⟨arg, h, rfl⟩ := hsrca; exact ⟨arg, h, rfl⟩
  obtain ⟨qa, hqa, hka, hta⟩ := checkSrc_steps hs ja _ (by rw [hsteps']; exact hsta)
  set jaF : Fin s.m := ⟨ja, hjam⟩ with hjaF
  obtain ⟨hlogq, -⟩ := theta_rad_argsTop s.T jaF qa hqa
  obtain ⟨hθa, hra⟩ := hlogq hka
  -- `yⁿ = ρ(rad_{log a})`
  have hkeyA : ∀ t ∈ a.subterms, env.lookup t = none := by
    intro t ht
    rcases hl : env.lookup t with _ | v
    · rfl
    · exfalso
      have hel := g0_keys (lookup_mem hl)
      have : t ∈ a.subterms.filter isExpLog := List.mem_filter.mpr ⟨ht, hel⟩
      rw [List.isEmpty_iff] at h1; rw [h1] at this; cases this
  have hyn : y ^ n = ρ qa.2 := by
    rw [toT_eval ρ hXρ hyρ hta, plain_eval env R.ev (genVal ρ) rfl a arga av hkeyA harga hav]
    exact R.rad
  have hρinj : Function.Injective ρ := ρ.injective
  have hradne : ∀ j, ρ (s.T.rad j) ≠ 0 := fun j => (map_ne_zero ρ).mpr (Tower.rad_spec s.T j).1
  have hy0 : y ≠ 0 := by
    intro h0; apply hradne jaF; rw [hra, ← hyn, h0, zero_pow hnpos.ne']
  have hn0 : (n : L) ≠ 0 := by exact_mod_cast hnpos.ne'
  -- the families
  let θF : Fin s.m → L := fun j => if j = jaF then ρ (s.T.theta j) / n else ρ (s.T.theta j)
  let ρF : Fin s.m → L := fun j => if j = jaF then y else ρ (s.T.rad j)
  have hρF : ∀ j, ρF j ≠ 0 := fun j => by
    by_cases hj : j = jaF
    · simp [ρF, hj, hy0]
    · simp [ρF, hj, hradne j]
  have hDgen : ∀ j, (ρ (s.T.rad j))′ = (ρ (s.T.theta j))′ * ρ (s.T.rad j) := by
    intro j
    have h : ρ (s.T.D (s.T.rad j)) = ρ (s.T.D (s.T.theta j)) * ρ (s.T.rad j) := by
      rw [rad_hD, map_mul]
    rw [hρD, hρD] at h
    apply mul_left_cancel₀ hw0
    rw [h]; ring
  have hDF : ∀ j, (ρF j)′ = (θF j)′ * ρF j := by
    intro j
    by_cases hj : j = jaF
    · subst hj
      simp only [ρF, θF, ↓reduceIte]
      have h := hDgen jaF
      rw [hra, ← hyn] at h
      rw [show (y ^ n)′ = (n : L) * y ^ (n - 1) * y′ by
        rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; ring] at h
      have hyp : y ^ n = y ^ (n - 1) * y := by
        rw [← pow_succ, Nat.sub_add_cancel hnpos]
      rw [hyp] at h
      have hy1 : y ^ (n - 1) ≠ 0 := pow_ne_zero _ hy0
      have h' : (n : L) * y′ = (ρ (s.T.theta jaF))′ * y := by
        apply mul_left_cancel₀ hy1; linear_combination h
      have hdiv : (ρ (s.T.theta jaF) / n)′ = (ρ (s.T.theta jaF))′ / n := by
        rw [div_eq_mul_inv, Derivation.leibniz, show ((n : L)⁻¹)′ = 0 by
          rw [show ((n : L)⁻¹) = ((((n : ℚ))⁻¹ : ℚ) : L) by push_cast; rfl]
          exact derivation_ratCast _ _, smul_zero, zero_add, smul_eq_mul, div_eq_mul_inv]
        ring
      rw [hdiv]
      field_simp
      linear_combination h'
    · simp only [ρF, θF, hj, ↓reduceIte]
      exact hDgen j
  -- independence, from the stored tower's regularity
  have hw : ∀ k : Fin s.m → ℤ, (zcomb k θF)′ = 0 → k = 0 := by
    intro k hk0
    let r : Fin s.m → ℚ := fun j => if j = jaF then (k j : ℚ) / n else (k j : ℚ)
    have hz : zcomb k θF = ρ (combQ r s.T.theta) := by
      unfold zcomb combQ
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = jaF
      · simp only [θF, r, hj, ↓reduceIte, map_mul, map_ratCast]
        push_cast; ring
      · simp only [θF, r, hj, ↓reduceIte, map_mul, map_ratCast]
        push_cast; ring
    have hD0 : s.T.D (combQ r s.T.theta) = 0 := by
      apply hρinj
      rw [hρD, ← hz, hk0, mul_zero, map_zero]
    have hcomb : s.T.D (combQ r s.T.theta) = combQ r s.T.w := by
      let _ : Differential (Lvl s.m) := ⟨s.T.D⟩
      change (combQ r s.T.theta)′ = _
      unfold combQ
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, derivation_ratCast, smul_zero, add_zero, smul_eq_mul]
      exact congrArg _ (Tower.D_theta s.T j)
    have hr0 := w_indep s.T hreg r (hcomb ▸ hD0)
    funext j
    have := congrFun hr0 j
    by_cases hj : j = jaF
    · simp only [r, hj, ↓reduceIte, Pi.zero_apply, div_eq_zero_iff, Int.cast_eq_zero] at this
      rcases this with h | h
      · rw [hj]; exact h
      · exact absurd h (by exact_mod_cast hnpos.ne')
    · simp only [r, hj, ↓reduceIte, Pi.zero_apply, Int.cast_eq_zero] at this
      exact this
  let S : ExpLog L := ofFamilies θF ρF hρF hDF (zcomb_injective_of hw)
    (zprod_injective_of hρF hDF hw)
  have hA1 : ∀ j, θF j ∈ S.A := fun j => by
    have := ofFamilies_mem_A (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF)
      (hθi := zcomb_injective_of hw) (hρi := zprod_injective_of hρF hDF hw) (Pi.single j 1)
    rwa [zcomb_single, Int.cast_one, one_mul] at this
  have hθi := zcomb_injective_of hw
  have hρi := zprod_injective_of hρF hDF hw
  have hP1 : ∀ j, ρF j ∈ S.P := fun j => by
    have := ofFamilies_mem_P (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single j 1)
    rwa [zprod_single, zpow_one] at this
  have hE1 : ∀ j, S.E (θF j) = ρF j := fun j => by
    have := ofFamilies_E (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single j 1)
    rwa [zcomb_single, zprod_single, Int.cast_one, one_mul, zpow_one] at this
  have hLg1 : ∀ j, S.Lg (ρF j) = θF j := fun j => by
    have := ofFamilies_Lg (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single j 1)
    rwa [zcomb_single, zprod_single, Int.cast_one, one_mul, zpow_one] at this
  have hρFa : ρF jaF = y := by simp [ρF]
  have hθFa : (n : L) * θF jaF = ρ (s.T.theta jaF) := by simp only [θF, ↓reduceIte]; field_simp
  have hynP : y ^ n ∈ S.P := by
    have := ofFamilies_mem_P (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single jaF (n : ℤ))
    rwa [zprod_single, hρFa, zpow_natCast] at this
  have hynLg : S.Lg (y ^ n) = (n : L) * θF jaF := by
    have := ofFamilies_Lg (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single jaF (n : ℤ))
    rwa [zcomb_single, zprod_single, hρFa, zpow_natCast, Int.cast_natCast] at this
  have hKA : ∀ K : ℤ, (K : L) * θF jaF ∈ S.A ∧ S.E ((K : L) * θF jaF) = y ^ K := fun K => by
    have h1 := ofFamilies_mem_A (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single jaF K)
    have h2 := ofFamilies_E (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
      (hρi := hρi) (Pi.single jaF K)
    rw [zcomb_single] at h1 h2
    rw [zprod_single, hρFa] at h2
    exact ⟨h1, h2⟩
  have hgenVal : ∀ (l : ℕ) (hl : l < s.m), genVal ρ l = ρ (Lvl.gens s.m (⟨l, hl⟩ : Fin s.m).succ) := by
    intro l hl
    have hl' : l + 1 < s.m + 1 := by omega
    unfold genVal; simp only [hl', ↓reduceDIte]; rfl
  -- a step node's value
  have nodeCase : ∀ (l : ℕ) (hl : l < nodes.length),
      (∀ b ∈ nodes[l].children, ∀ v w, tr env b = some v → toT c s.m v = some w →
        b.Defined S X ∧ b.eval S X = ρ w) →
      nodes[l].Defined S X ∧ nodes[l].eval S X = genVal ρ l := by
    intro l hl ihb
    have hlm : l < s.m := by rw [← hlenm, hlen]; exact hl
    set lF : Fin s.m := ⟨l, hlm⟩
    obtain ⟨st, hst, hsrc⟩ : ∃ st, steps[l]? = some st ∧ srcStep env nodes[l] = some st := by
      have := hget l
      rw [List.getElem?_eq_getElem hl] at this
      simp only [Option.bind_some] at this
      rcases h : srcStep env nodes[l] with _ | st
      · rw [h] at this; exact absurd this (by simp [List.getElem?_eq_getElem (hlen ▸ hl)])
      · exact ⟨st, by rw [this, h], rfl⟩
    obtain ⟨ql, hql, hkl, htl⟩ := checkSrc_steps hs l st (by rw [hsteps']; exact hst)
    obtain ⟨hlog, hexp⟩ := theta_rad_argsTop s.T lF ql hql
    have hgv := hgenVal l hlm
    generalize hnl : nodes[l] = t at ihb hsrc ⊢
    cases t with
    | exp b =>
      simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsrc
      obtain ⟨argb, hargb, rfl⟩ := hsrc
      obtain ⟨hbD, hbv⟩ := ihb b (by simp [Expr.children]) argb ql.2 hargb htl
      obtain ⟨hth, hrd⟩ := hexp hkl
      have hne : lF ≠ jaF := by
        intro h; have : l = ja := congrArg Fin.val h
        subst this; rw [hnja] at hnl; cases hnl
      have hbθ : b.eval S X = θF lF := by simp only [θF, hne, ↓reduceIte]; rw [hbv, hth]
      refine ⟨⟨hbD, hbθ ▸ hA1 lF⟩, ?_⟩
      show S.E (b.eval S X) = _
      rw [hbθ, hE1]; simp only [ρF, hne, ↓reduceIte]; rw [hrd, hgv]
    | log b =>
      simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsrc
      obtain ⟨argb, hargb, rfl⟩ := hsrc
      obtain ⟨hbD, hbv⟩ := ihb b (by simp [Expr.children]) argb ql.2 hargb htl
      obtain ⟨hth, hrd⟩ := hlog hkl
      by_cases hja' : lF = jaF
      · have hlja : l = ja := congrArg Fin.val hja'
        subst hlja
        have hqq : ql = qa := by rw [hqa] at hql; exact (Option.some.inj hql).symm
        subst hqq
        have hby : b.eval S X = y ^ n := by rw [hbv, hyn]
        refine ⟨⟨hbD, hby ▸ hynP⟩, ?_⟩
        show S.Lg (b.eval S X) = _
        rw [hby, hynLg, hθFa, hgv]
        rw [show jaF = lF from hja'.symm, hth]
      · have hbρ : b.eval S X = ρF lF := by simp only [ρF, hja', ↓reduceIte]; rw [hbv, hrd]
        refine ⟨⟨hbD, hbρ ▸ hP1 lF⟩, ?_⟩
        show S.Lg (b.eval S X) = _
        rw [hbρ, hLg1]; simp only [θF, hja', ↓reduceIte]; rw [hth, hgv]
    | _ => simp [srcStep] at hsrc
  -- every subterm reached by the translation: defined, with the realization's value
  have hchild : ∀ (t t' : Expr), t' ∈ t.children → sizeOf t' < sizeOf t := by
    intro t t' h; cases t <;> simp [Expr.children] at h <;> (try rcases h with rfl | rfl) <;>
      simp <;> omega
  have claim : ∀ (N : ℕ) (t : Expr), sizeOf t < N → t ∈ e.subterms → ∀ v w,
      tr env t = some v → toT c s.m v = some w → t.Defined S X ∧ t.eval S X = ρ w := by
    intro N
    induction N with
    | zero => intro t h; omega
    | succ N ih =>
      intro t hsz ht v w htr htoT
      have ihc : ∀ t' ∈ t.children, ∀ v w, tr env t' = some v → toT c s.m v = some w →
          t'.Defined S X ∧ t'.eval S X = ρ w := fun t' h' =>
        ih t' (by have := hchild t t' h'; omega)
          (ExprSub.mem_trans ht (ExprSub.child_mem h'))
      unfold tr at htr
      split at htr
      · next v' hv' =>
        cases htr
        rcases List.mem_append.mp (lookup_mem hv') with hm | hm
        · -- a radical atom
          obtain ⟨t', -, cc, hrc, hq⟩ := mem_radAtoms hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
          have ht' := radNode?_eq hrc
          subst ht'
          have hsa : sizeOf a < N := by simp at hsz; omega
          obtain ⟨haD, hav'⟩ := ih a hsa (ExprSub.mem_trans hlogS
            (by rw [Expr.mem_subterms]; simp [Expr.allSub, ExprSub.self_mem])) arga qa.2 harga hta
          have hay : a.eval S X = y ^ n := by rw [hav', hyn]
          have hdv : cc.den ∣ n := by
            by_cases h1' : cc.den = 1
            · rw [h1']; exact one_dvd _
            · exact (hdvd _ ht cc a hrc h1').2
          have hK : (((cc * n).num : ℤ) : L) = (cc : L) * n := by
            have := congrArg (fun r : ℚ => (r : L)) (num_mul_of_den_dvd hdv); push_cast at this
            exact this
          have harg : (Expr.mul (.rat cc) (.log a)).eval S X = (((cc * n).num : ℤ) : L) * θF jaF := by
            simp only [Expr.eval]; rw [hay, hynLg, hK]; ring
          obtain ⟨hKA', hKE⟩ := hKA (cc * n).num
          refine ⟨⟨⟨trivial, haD, hay ▸ hynP⟩, harg ▸ hKA'⟩, ?_⟩
          show S.E ((Expr.mul (.rat cc) (.log a)).eval S X) = ρ w
          rw [harg, hKE, toT_eval ρ hXρ hyρ htoT, zpowXY_eval]; rfl
        · -- a step node
          obtain ⟨⟨t', l⟩, hl, hq⟩ := List.mem_map.mp hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
          obtain ⟨hll, hlt⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hl)
          have hw' : ρ w = genVal ρ l := genAt_eq_some htoT ρ
          have := nodeCase l hll (by rw [hlt]; exact ihc)
          rw [hlt] at this
          rw [hw']; exact this
      · next hnone =>
        cases t with
        | x => cases htr; cases htoT; exact ⟨trivial, hXρ⟩
        | rat q => cases htr; cases htoT; simp [Expr.eval, Expr.Defined]
        | add a1 a2 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', v2, h2', rfl⟩ := htr
          simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          obtain ⟨d2, e2⟩ := ihc a2 (by simp [Expr.children]) v2 w2 h2' hw2
          exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
        | mul a1 a2 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', v2, h2', rfl⟩ := htr
          simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          obtain ⟨d2, e2⟩ := ihc a2 (by simp [Expr.children]) v2 w2 h2' hw2
          exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
        | neg a1 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          exact ⟨d1, by simp [Expr.eval, e1]⟩
        | inv a1 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at htoT
          obtain ⟨w1, hw1, htoT⟩ := htoT
          split_ifs at htoT with h0
          cases htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          refine ⟨⟨d1, ?_⟩, by simp [Expr.eval, e1, map_inv₀]⟩
          rw [e1]; exact (map_ne_zero ρ).mpr h0
        | zpow a1 k =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          unfold zpowXY at htoT
          split_ifs at htoT with hk0
          · simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at htoT
            obtain ⟨w1, hw1, rfl⟩ := htoT
            obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
            refine ⟨⟨d1, fun h => absurd h (by omega)⟩, ?_⟩
            simp only [Expr.eval, e1, map_pow]
            rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
          · simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at htoT
            obtain ⟨wp, hwp, htoT⟩ := htoT
            simp only [Option.some.injEq] at hwp
            obtain ⟨w1, hw1, rfl⟩ := hwp
            split_ifs at htoT with h0
            cases htoT
            obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
            have hw10 : w1 ≠ 0 := fun h => h0 (by rw [h, zero_pow (by omega)])
            refine ⟨⟨d1, fun _ => by rw [e1]; exact (map_ne_zero ρ).mpr hw10⟩, ?_⟩
            simp only [Expr.eval, e1, map_inv₀, map_pow]
            rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
        | exp a1 => cases htr
        | log a1 => cases htr
  have hfT : toT c s.m f = some s.f := by
    have := hs; simp only [checkSrc, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [XYProblem.toG0] using this.2
  obtain ⟨hdef, -⟩ := claim (sizeOf e + 1) e (by omega) (ExprSub.mem_self e) f s.f hf hfT
  -- generation
  have hnodeV : ∀ (l : ℕ) (hl : l < nodes.length), nodes[l].eval S X = genVal ρ l := by
    intro l hl
    have hsub : nodes[l] ∈ e.subterms := by
      rcases stepNodes_mem (List.getElem_mem hl) with h | h
      · exact h
      · exact (Option.some.inj h) ▸ hlogS
    exact (nodeCase l hl (fun b hb v w h1 h2 =>
      claim (sizeOf b + 1) b (by omega) (ExprSub.mem_trans hsub (ExprSub.child_mem hb)) v w h1 h2)).2
  set F := IntermediateField.adjoin C (insert X {z | ∃ t ∈ e.subterms, z = t.eval S X})
  have hsubF : ∀ z ∈ subField S X e, z ∈ F := by
    intro z hz
    have hle : subField S X e ≤ F.toSubfield := by
      unfold subField
      rw [Subfield.closure_le]
      rintro w (rfl | hw')
      · exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ hw')
    exact hle hz
  have hXF : X ∈ F := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hyF : y ∈ F := by
    obtain ⟨-, -, hy, -⟩ := y_facts S X hdef hr
    have : S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) = y := by
      have hay : a.eval S X = y ^ n := by
        have := claim (sizeOf a + 1) a (by omega) (ExprSub.mem_trans hlogS
          (by rw [Expr.mem_subterms]; simp [Expr.allSub, ExprSub.self_mem])) arga qa.2 harga hta
        rw [this.2, hyn]
      rw [hay, hynLg, show ((((n : ℚ)⁻¹ : ℚ) : L)) * ((n : L) * θF jaF) = θF jaF by
        push_cast; field_simp, hE1, hρFa]
    exact hsubF _ (this ▸ hy)
  have hgenR : ∀ i, ρ (Lvl.gens s.m i) ∈ F := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Lvl.gens_zero, ← from0_x]
      have hco := R.coord
      change ρ (from0 s.m (Lvl.x 0)) = _ at hco
      rw [hco]
      refine F.toSubfield.list_sum_mem ?_
      intro z hz
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hz
      exact F.mul_mem (ev_mem R.ev F.toSubfield hXF q.1) (pow_mem (show R.y ∈ F from hyF) _)
    · have hj : (j : ℕ) < nodes.length := by rw [← hlen, hlenm]; exact j.2
      have := hgenVal j j.2
      rw [show (⟨(j : ℕ), j.2⟩ : Fin s.m) = j from rfl] at this
      rw [← this, ← hnodeV j hj]
      exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨_, by
        rcases stepNodes_mem (List.getElem_mem hj) with h | h
        · exact h
        · exact (Option.some.inj h) ▸ hlogS, rfl⟩)
  refine ⟨L, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S, X, R.const, R.constants, R.x_deriv, ?_, hdef⟩
  apply top_le_iff.mp
  rw [← R.gen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  exact ringHom_mem_of_gens ρ F.toSubfield hgenR g

end K7

end Risch.Route

import Risch.Route.Model
import Risch.G0.Sub.Exists

/-!
# ADR 0014, R2: non-vacuity on route `sub` (K7-sub)

As K7, on J5's model, with ADR 0010's inverted step 0 as the family's first pair (`(z, θ₀)` for
`exp(q₀x)`, `(θ₀, z)` for `log x`), the radical's root pair in place of `log a`'s, and the source
read through `toTS`.
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub
open scoped Differential

/-- `plain_eval` with atoms: a translation that hits only keys whose values agree with the atom
table's (read by `ev`) is `toLvl0`'s value. -/
theorem plain_eval_atoms {L : Type u} [Field L] (env : List (Expr × XYExpr))
    (atom : Expr → Option (Lvl 0)) (ev : Lvl 0 →+* L) {X y : L} (θ : ℕ → L) :
    ∀ (a : Expr) (va : XYExpr) (av : Lvl 0),
      (∀ s ∈ a.subterms, (env.lookup s = none ∧ atom s = none) ∨
        ∃ v w, env.lookup s = some v ∧ atom s = some w ∧ v.eval X y θ = ev w) →
      tr env a = some va → toLvl0 none atom a = some av → va.eval X y θ = ev av := by
  intro a
  induction a with
  | x =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold toLvl0 at h2; simp [ha, Option.orElse] at h2
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse] at h2; cases h2; exact hvw
  | rat q =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse] at h2; cases h2; simp [XYExpr.eval]
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse] at h2; cases h2; exact hvw
  | add a b iha ihb =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold tr at h1; rw [hl] at h1
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
      obtain ⟨v1, h1a, v2, h1b, rfl⟩ := h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at h2
      obtain ⟨w1, h2a, w2, h2b, rfl⟩ := h2
      simp only [XYExpr.eval, map_add]
      rw [iha v1 w1 (fun s hs => hk s (Expr.mem_subterms_add.mpr (Or.inr (Or.inl hs)))) h1a h2a,
        ihb v2 w2 (fun s hs => hk s (Expr.mem_subterms_add.mpr (Or.inr (Or.inr hs)))) h1b h2b]
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse] at h2; cases h2; exact hvw
  | mul a b iha ihb =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold tr at h1; rw [hl] at h1
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
      obtain ⟨v1, h1a, v2, h1b, rfl⟩ := h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at h2
      obtain ⟨w1, h2a, w2, h2b, rfl⟩ := h2
      simp only [XYExpr.eval, map_mul]
      rw [iha v1 w1 (fun s hs => hk s (Expr.mem_subterms_mul.mpr (Or.inr (Or.inl hs)))) h1a h2a,
        ihb v2 w2 (fun s hs => hk s (Expr.mem_subterms_mul.mpr (Or.inr (Or.inr hs)))) h1b h2b]
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse] at h2; cases h2; exact hvw
  | neg a iha =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold tr at h1; rw [hl] at h1
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
      obtain ⟨v1, h1a, rfl⟩ := h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at h2
      obtain ⟨w1, h2a, rfl⟩ := h2
      simp only [XYExpr.eval, map_neg]
      rw [iha v1 w1 (fun s hs => hk s (ExprSub.mem_trans (ExprSub.child_mem
        (by simp [Expr.children])) hs)) h1a h2a]
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse] at h2; cases h2; exact hvw
  | inv a iha =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold tr at h1; rw [hl] at h1
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
      obtain ⟨v1, h1a, rfl⟩ := h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse, bind, Option.bind_eq_some_iff] at h2
      obtain ⟨w1, h2a, h2⟩ := h2
      split_ifs at h2; simp only [pure, Option.some.injEq] at h2; subst h2
      simp only [XYExpr.eval, map_inv₀]
      rw [iha v1 w1 (fun s hs => hk s (ExprSub.mem_trans (ExprSub.child_mem
        (by simp [Expr.children])) hs)) h1a h2a]
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse] at h2; cases h2; exact hvw
  | zpow a k iha =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold tr at h1; rw [hl] at h1
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
      obtain ⟨v1, h1a, rfl⟩ := h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse, bind, Option.bind_eq_some_iff] at h2
      obtain ⟨w1, h2a, h2⟩ := h2
      split_ifs at h2; simp only [pure, Option.some.injEq] at h2; subst h2
      rw [zpowXY_eval, map_zpow₀]
      rw [iha v1 w1 (fun s hs => hk s (ExprSub.mem_trans (ExprSub.child_mem
        (by simp [Expr.children])) hs)) h1a h2a]
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; simp only [ha, Option.orElse] at h2; cases h2; exact hvw
  | exp a _ =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold tr at h1; rw [hl] at h1; cases h1
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; rw [ha] at h2; cases h2; exact hvw
  | log a _ =>
    intro va av hk h1 h2
    rcases hk _ (ExprSub.mem_self _) with ⟨hl, ha⟩ | ⟨v, w, hl, ha, hvw⟩
    · unfold tr at h1; rw [hl] at h1; cases h1
    · unfold tr at h1; rw [hl] at h1; cases h1
      unfold toLvl0 at h2; rw [ha] at h2; cases h2; exact hvw


/-! ## The model, route `sub`, with a radical -/

section Core

/-- The shape of a non-radical atom on route `sub k`: a linear exponential read as a power of
`θ₀` (`k = exp q`), or `log x` read as `θ₀` (`k = log`). -/
def ExShape (k : SubKind) (t : Expr) (v : XYExpr) : Prop :=
  (∃ q, k = .exp q ∧ ∃ r, linExp? t = some r ∧ v = zpowXY (.gen 0) (r / q).num ∧
    r = (((r / q).num : ℤ) : ℚ) * q) ∨
  (k = .log ∧ t = .log .x ∧ v = .gen 0)

theorem model_sub_core {e a : Expr} {n : ℕ} {k : SubKind} {av : Lvl 0}
    {exA : List (Expr × XYExpr)} {p : XYProblem} (hr : radicand e = some (some (a, n)))
    (hp : assemble e (.sub k) n av (radAtoms e a n ++ exA) (some (step0Of k)) (some (.log a)) =
      some p)
    (hexA : ∀ t v, (t, v) ∈ exA → t ∈ e.subterms ∧ ExShape k t v)
    (hexU : ∀ t v v', (t, v) ∈ exA → (t, v') ∈ exA → v = v')
    (hexNotNode : ∀ t ∈ stepNodes e (radAtoms e a n ++ exA) (some (.log a)), ∀ v, (t, v) ∉ exA)
    (atomF : Expr → Option (Lvl 0)) (hav : toLvl0 none atomF a = some av)
    (hatomF : ∀ t ∈ a.subterms, (isExpLog t = false → atomF t = none) ∧
      (isExpLog t = true → ∃ v w, (t, v) ∈ exA ∧ atomF t = some w ∧
        ((∃ K : ℤ, w = (Lvl.x 0) ^ K ∧ v = zpowXY (.gen 0) K) ∨ (w = Lvl.x 0 ∧ v = .gen 0))))
    (hq0 : ∀ q, k = .exp q → q = ratGcd (e.subterms.filterMap linExp?))
    (hlx : k = .log → Expr.log .x ∈ e.subterms)
    (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  have hlogS := log_mem_of_radicand hr
  obtain ⟨hnpos, hdvd, -, -⟩ := radicand_spec hr
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, hsteps, f, hf, rfl⟩ := hp
  simp only [Option.isSome_some, ↓reduceIte] at hsteps hf
  set atoms := radAtoms e a n ++ exA with hatoms
  set nodes := stepNodes e atoms (some (.log a)) with hnodes
  set env := atoms ++ nodes.zipIdx.map (fun q => (q.1, XYExpr.gen (q.2 + 1))) with henv
  obtain ⟨hok, hm, hlenm0, -, hfT⟩ := checkSrcS_iff.mp hs
  change k.ok = true at hok
  change 1 ≤ s.m at hm
  change (Option.toList (some (step0Of k)) ++ steps).length = s.m at hlenm0
  simp only [Option.toList_some, List.cons_append, List.nil_append, List.length_cons] at hlenm0
  change toTS k c s.m f = some s.f at hfT
  obtain ⟨hlen, hget⟩ := mapM_getElem? _ nodes steps hsteps
  have hsteps' : (XYProblem.toSub ⟨.sub k, n, av, ⟨Option.toList (some (step0Of k)) ++ steps, f⟩⟩
      k s).src.steps = step0Of k :: steps := by simp [XYProblem.toSub]
  -- J5's model
  let C := AlgebraicClosure ℚ
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_subRealization hc hs hreg C
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  let ρ : Lvl s.m →+* L := R.ρ
  set X := R.x
  set y := R.y
  set θ₀ := R.ev (Lvl.x 0) with hθ₀
  obtain ⟨hθρ, hyρ, -⟩ := checkParamS_sound hc R
  have hxI : ρ (xImg k s.m) = X := R.x_img
  set w := R.w c
  have hw0 : w ≠ 0 := R.w_ne_zero hc hs
  have hρD : ∀ g, ρ (s.T.D g) = w * (ρ g)′ := by
    intro g
    have h := (R.toRealization hc hs).deriv g
    have h2 : (Scaled.of (R.ρ (s.T.D g)) : Scaled L (R.w c)) = Scaled.of (R.w c * (R.ρ g)′) := by
      rw [← Scaled.deriv_of]; exact h
    exact congrArg Scaled.val h2
  have hsg0 : srcGen ρ R.ev 0 = θ₀ := rfl
  have hsgS : ∀ i, srcGen ρ R.ev (i + 1) = genVal ρ (i + 1) := fun _ => rfl
  -- the keys are `exp`/`log`
  have hkeys : ∀ t v, (t, v) ∈ env → isExpLog t = true := by
    intro t v h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨t', -, cc, hrc, hq⟩ := mem_radAtoms h
        have : t = t' := (Prod.mk.inj hq).1
        subst this; rw [radNode?_eq hrc]; rfl
      · rcases (hexA t v h).2 with ⟨q, -, r, hr', -⟩ | ⟨-, rfl, -⟩
        · unfold linExp? at hr'; split at hr' <;> first | rfl | (simp at hr')
        · rfl
    · obtain ⟨⟨t', l⟩, hl, hq⟩ := List.mem_map.mp h
      have : t' = t := (Prod.mk.inj hq).1
      subst this
      have ht := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hl)
      unfold nodes stepNodes at ht
      simp only at ht
      split_ifs at ht
      · exact (List.mem_filter.mp ht).2 |> fun h => by simp only [Bool.and_eq_true] at h; exact h.1.1
      · rcases List.mem_append.mp ht with ht | ht
        · exact (List.mem_filter.mp ht).2 |> fun h => by simp only [Bool.and_eq_true] at h; exact h.1.1
        · simp at ht; subst ht; rfl
  have hexNR : ∀ t v, (t, v) ∈ exA → radNode? t = none := by
    intro t v h
    rcases (hexA t v h).2 with ⟨q, -, r, hr', -⟩ | ⟨-, rfl, -⟩
    · unfold linExp? at hr'; unfold radNode?; split at hr' <;> simp_all
    · rfl
  -- the step of `log a`
  have hmemA : Expr.log a ∈ nodes := extra_mem_stepNodes
  obtain ⟨jn, hjn, hnjn⟩ := List.getElem_of_mem hmemA
  have hjam : jn + 1 < s.m := by rw [← hlenm0, hlen]; omega
  obtain ⟨sta, hsta, hsrca⟩ : ∃ st, steps[jn]? = some st ∧ srcStep env (.log a) = some st := by
    have := hget jn
    rw [List.getElem?_eq_getElem hjn, hnjn] at this
    simp only [Option.bind_some] at this
    rcases h : srcStep env (.log a) with _ | st
    · rw [h] at this; exact absurd this (by simp [List.getElem?_eq_getElem (hlen ▸ hjn)])
    · exact ⟨st, by rw [this, h], rfl⟩
  obtain ⟨arga, harga, rfl⟩ : ∃ arga, tr env a = some arga ∧ sta = ⟨.log, arga⟩ := by
    simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsrca
    obtain ⟨arg, h, rfl⟩ := hsrca; exact ⟨arg, h, rfl⟩
  have hlenA : jn + 1 < (argsTop s.T).length := by rw [argsTop_length]; exact hjam
  obtain ⟨qa, hqa⟩ : ∃ q, (argsTop s.T)[jn + 1]? = some q := ⟨_, List.getElem?_eq_getElem hlenA⟩
  obtain ⟨hka, hta⟩ := checkSrcS_stepSucc hs jn _ qa (by rw [hsteps']; exact hsta) hqa
  set jaF : Fin s.m := ⟨jn + 1, hjam⟩ with hjaF
  obtain ⟨hlogq, -⟩ := theta_rad_argsTop s.T jaF qa hqa
  obtain ⟨hθa, hra⟩ := hlogq hka
  -- `yⁿ = ρ(rad_{log a})`
  have hplain : ∀ t ∈ a.subterms, (env.lookup t = none ∧ atomF t = none) ∨
      ∃ v w, env.lookup t = some v ∧ atomF t = some w ∧
        v.eval X y (srcGen ρ R.ev) = R.ev w := by
    intro t ht
    obtain ⟨hF1, hF2⟩ := hatomF t ht
    cases hel : isExpLog t
    · left
      refine ⟨?_, hF1 hel⟩
      rcases hl : env.lookup t with _ | v
      · rfl
      · exact absurd (hkeys t v (lookup_mem hl)) (by simp [hel])
    · right
      obtain ⟨v0, w, hv0, hw, hsh⟩ := hF2 hel
      have hin : (t, v0) ∈ env := List.mem_append_left _ (List.mem_append_right _ hv0)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hin)
      have hvv : v = v0 := by
        rcases List.mem_append.mp (lookup_mem hv) with h | h
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨t', -, cc, hrc, hq⟩ := mem_radAtoms h
            have : t = t' := (Prod.mk.inj hq).1
            subst this; rw [hexNR t v0 hv0] at hrc; cases hrc
          · exact hexU t v v0 h hv0
        · exfalso
          obtain ⟨⟨t', l⟩, hl, hq⟩ := List.mem_map.mp h
          have : t' = t := (Prod.mk.inj hq).1
          subst this
          exact hexNotNode t' (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hl)) v0 hv0
      subst hvv
      refine ⟨v, w, hv, hw, ?_⟩
      rcases hsh with ⟨K, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [zpowXY_eval, map_zpow₀]; rfl
      · rfl
  have hyn : y ^ n = ρ qa.2 := by
    rw [toTS_eval ρ R.ev hxI hyρ hθρ hta,
      plain_eval_atoms env atomF R.ev (srcGen ρ R.ev) a arga av hplain harga hav]
    exact R.rad
  have hρinj : Function.Injective ρ := ρ.injective
  have hradne : ∀ j, ρ (s.T.rad j) ≠ 0 := fun j => (map_ne_zero ρ).mpr (Tower.rad_spec s.T j).1
  have hy0 : y ≠ 0 := by
    intro h0; apply hradne jaF; rw [hra, ← hyn, h0, zero_pow hnpos.ne']
  -- the families, the independence, `S`: as in K7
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
      have hn0 : (n : L) ≠ 0 := by exact_mod_cast hnpos.ne'
      rw [hdiv]
      field_simp
      linear_combination h'
    · simp only [ρF, θF, hj, ↓reduceIte]
      exact hDgen j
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
  have hθi := zcomb_injective_of hw
  have hρi := zprod_injective_of hρF hDF hw
  let S : ExpLog L := ofFamilies θF ρF hρF hDF hθi hρi
  have hKA : ∀ (j : Fin s.m) (K : ℤ), (K : L) * θF j ∈ S.A ∧ S.E ((K : L) * θF j) = ρF j ^ K :=
    fun j K => by
      have h1 := ofFamilies_mem_A (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
        (hρi := hρi) (Pi.single j K)
      have h2 := ofFamilies_E (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
        (hρi := hρi) (Pi.single j K)
      rw [zcomb_single] at h1 h2
      rw [zprod_single] at h2
      exact ⟨h1, h2⟩
  have hKP : ∀ (j : Fin s.m) (K : ℤ), ρF j ^ K ∈ S.P ∧ S.Lg (ρF j ^ K) = (K : L) * θF j :=
    fun j K => by
      have h1 := ofFamilies_mem_P (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
        (hρi := hρi) (Pi.single j K)
      have h2 := ofFamilies_Lg (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
        (hρi := hρi) (Pi.single j K)
      rw [zprod_single] at h1 h2
      rw [zcomb_single] at h2
      exact ⟨h1, h2⟩
  have hA1 : ∀ j, θF j ∈ S.A := fun j => by simpa using (hKA j 1).1
  have hE1 : ∀ j, S.E (θF j) = ρF j := fun j => by simpa using (hKA j 1).2
  have hP1 : ∀ j, ρF j ∈ S.P := fun j => by simpa using (hKP j 1).1
  have hLg1 : ∀ j, S.Lg (ρF j) = θF j := fun j => by simpa using (hKP j 1).2
  have hρFa : ρF jaF = y := by simp [ρF]
  have hθFa : (n : L) * θF jaF = ρ (s.T.theta jaF) := by
    have hn0 : (n : L) ≠ 0 := by exact_mod_cast hnpos.ne'
    simp only [θF, ↓reduceIte]; field_simp
  have hynP : y ^ n ∈ S.P := by simpa [hρFa] using (hKP jaF n).1
  have hynLg : S.Lg (y ^ n) = (n : L) * θF jaF := by simpa [hρFa] using (hKP jaF n).2
  -- the stored step 0
  set z0 : Fin s.m := ⟨0, hm⟩ with hz0
  have hz0a : z0 ≠ jaF := by intro h; have := congrArg Fin.val h; simp [z0, jaF] at this
  obtain ⟨s0, hs0, hk0, ha0, hp0⟩ := checkSrcS_step0 hs
  obtain ⟨h0log, h0exp⟩ := theta_rad_argsTop s.T z0 _ hp0
  have hzz : ρ (Lvl.gens s.m z0.succ) = ρ (zTop s.m) := by rw [zTop_eq hm]; rfl
  have hstep0 : (∀ q, k = .exp q → θF z0 = (q : L) * X ∧ ρF z0 = θ₀) ∧
      (k = .log → θF z0 = θ₀ ∧ ρF z0 = X) := by
    refine ⟨fun q hkq => ?_, fun hkl => ?_⟩
    · subst hkq
      obtain ⟨h1, h2⟩ := h0log rfl
      have hq : (q : L) ≠ 0 := Rat.cast_ne_zero.mpr (by simpa [SubKind.ok] using hok)
      have hzx : ρ (zTop s.m) = (q : L) * X := by
        have h' : ((q⁻¹ : ℚ) : L) * ρ (zTop s.m) = X := by
          have := hxI; rw [xImg, map_mul, map_ratCast] at this; exact this
        rw [Rat.cast_inv] at h'
        rw [← h', ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
      simp only [θF, ρF, hz0a, ↓reduceIte]
      exact ⟨by rw [h1, hzz, hzx], by rw [h2]; exact hθρ.symm⟩
    · subst hkl
      obtain ⟨h1, h2⟩ := h0exp rfl
      simp only [θF, ρF, hz0a, ↓reduceIte]
      exact ⟨by rw [h1]; exact hθρ.symm, by rw [h2, hzz]; exact hxI⟩
  have hgenVal : ∀ (l : ℕ) (hl : l < s.m), genVal ρ l = ρ (Lvl.gens s.m (⟨l, hl⟩ : Fin s.m).succ) := by
    intro l hl
    have hl' : l + 1 < s.m + 1 := by omega
    unfold genVal; simp only [hl', ↓reduceDIte]; rfl
  -- a step node's value (node `l` is stored step `l + 1`)
  have nodeCase : ∀ (l : ℕ) (hl : l < nodes.length),
      (∀ b ∈ nodes[l].children, ∀ v w, tr env b = some v → toTS k c s.m v = some w →
        b.Defined S X ∧ b.eval S X = ρ w) →
      nodes[l].Defined S X ∧ nodes[l].eval S X = genVal ρ (l + 1) := by
    intro l hl ihb
    have hlm : l + 1 < s.m := by rw [← hlenm0, hlen]; omega
    set lF : Fin s.m := ⟨l + 1, hlm⟩
    obtain ⟨st, hst, hsrc⟩ : ∃ st, steps[l]? = some st ∧ srcStep env nodes[l] = some st := by
      have := hget l
      rw [List.getElem?_eq_getElem hl] at this
      simp only [Option.bind_some] at this
      rcases h : srcStep env nodes[l] with _ | st
      · rw [h] at this; exact absurd this (by simp [List.getElem?_eq_getElem (hlen ▸ hl)])
      · exact ⟨st, by rw [this, h], rfl⟩
    have hlenl : l + 1 < (argsTop s.T).length := by rw [argsTop_length]; exact hlm
    obtain ⟨ql, hql⟩ : ∃ q, (argsTop s.T)[l + 1]? = some q := ⟨_, List.getElem?_eq_getElem hlenl⟩
    obtain ⟨hkl, htl⟩ := checkSrcS_stepSucc hs l st ql (by rw [hsteps']; exact hst) hql
    obtain ⟨hlog, hexp⟩ := theta_rad_argsTop s.T lF ql hql
    have hgv := hgenVal (l + 1) hlm
    generalize hnl : nodes[l] = t at ihb hsrc ⊢
    cases t with
    | exp b =>
      simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsrc
      obtain ⟨argb, hargb, rfl⟩ := hsrc
      obtain ⟨hbD, hbv⟩ := ihb b (by simp [Expr.children]) argb ql.2 hargb htl
      obtain ⟨hth, hrd⟩ := hexp hkl
      have hne : lF ≠ jaF := by
        intro h; have : l = jn := by have := congrArg Fin.val h; simp [lF, jaF] at this; exact this
        subst this; rw [hnjn] at hnl; cases hnl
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
      · have hlja : l = jn := by have := congrArg Fin.val hja'; simp [lF, jaF] at this; exact this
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
  have hchild : ∀ (t t' : Expr), t' ∈ t.children → sizeOf t' < sizeOf t := by
    intro t t' h; cases t <;> simp [Expr.children] at h <;> (try rcases h with rfl | rfl) <;>
      simp <;> omega
  have claim : ∀ (N : ℕ) (t : Expr), sizeOf t < N → t ∈ e.subterms → ∀ v w,
      tr env t = some v → toTS k c s.m v = some w → t.Defined S X ∧ t.eval S X = ρ w := by
    intro N
    induction N with
    | zero => intro t h; omega
    | succ N ih =>
      intro t hsz ht v w htr htoT
      have ihc : ∀ t' ∈ t.children, ∀ v w, tr env t' = some v → toTS k c s.m v = some w →
          t'.Defined S X ∧ t'.eval S X = ρ w := fun t' h' =>
        ih t' (by have := hchild t t' h'; omega)
          (ExprSub.mem_trans ht (ExprSub.child_mem h'))
      unfold tr at htr
      split at htr
      · next v' hv' =>
        cases htr
        rcases List.mem_append.mp (lookup_mem hv') with hm' | hm'
        · rcases List.mem_append.mp hm' with hm' | hm'
          · -- a radical atom
            obtain ⟨t', -, cc, hrc, hq⟩ := mem_radAtoms hm'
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
            have harg : (Expr.mul (.rat cc) (.log a)).eval S X =
                (((cc * n).num : ℤ) : L) * θF jaF := by
              simp only [Expr.eval]; rw [hay, hynLg, hK]; ring
            obtain ⟨hKA', hKE⟩ := hKA jaF (cc * n).num
            refine ⟨⟨⟨trivial, haD, hay ▸ hynP⟩, harg ▸ hKA'⟩, ?_⟩
            show S.E ((Expr.mul (.rat cc) (.log a)).eval S X) = ρ w
            rw [harg, hKE, hρFa, toTS_eval ρ R.ev hxI hyρ hθρ htoT, zpowXY_eval]; rfl
          · -- a linear exponential or `log x`
            rcases (hexA t v hm').2 with ⟨q, hkq, r, hr', rfl, hrq⟩ | ⟨hkl, rfl, rfl⟩
            · obtain ⟨hθz, hρz⟩ := hstep0.1 q hkq
              set K := (r / q).num
              have hrX : (r : L) * X = (K : L) * θF z0 := by
                rw [hθz, ← mul_assoc]; congr 1
                have := congrArg (fun t : ℚ => (t : L)) hrq; push_cast at this; exact this
              have hval : ρ w = θ₀ ^ K := by
                rw [toTS_eval ρ R.ev hxI hyρ hθρ htoT, zpowXY_eval]; rfl
              obtain ⟨hKA', hKE⟩ := hKA z0 K
              unfold linExp? at hr'
              split at hr'
              · cases hr'
                refine ⟨⟨trivial, ?_⟩, ?_⟩
                · show X ∈ S.A
                  have := hrX; simp only [Rat.cast_one, one_mul] at this; rw [this]; exact hKA'
                · show S.E X = ρ w
                  have := hrX; simp only [Rat.cast_one, one_mul] at this
                  rw [this, hKE, hρz, hval]
              · split_ifs at hr'
                cases hr'
                refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
                · show (r : L) * X ∈ S.A
                  rw [hrX]; exact hKA'
                · show S.E ((r : L) * X) = ρ w
                  rw [hrX, hKE, hρz, hval]
              · cases hr'
            · obtain ⟨hθz, hρz⟩ := hstep0.2 hkl
              have hval : ρ w = θ₀ := by
                cases htoT; exact hθρ.symm
              refine ⟨⟨trivial, ?_⟩, ?_⟩
              · show X ∈ S.P
                rw [← hρz]; exact hP1 z0
              · show S.Lg X = ρ w
                rw [← hρz, hLg1, hθz, hval]
        · -- a step node
          obtain ⟨⟨t', l⟩, hl, hq⟩ := List.mem_map.mp hm'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
          obtain ⟨hll, hlt⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hl)
          have hw' : ρ w = genVal ρ (l + 1) := genAt_eq_some htoT ρ
          have := nodeCase l hll (by rw [hlt]; exact ihc)
          rw [hlt] at this
          rw [hw']; exact this
      · next hnone =>
        cases t with
        | x => cases htr; cases htoT; exact ⟨trivial, hxI.symm⟩
        | rat q => cases htr; cases htoT; simp [Expr.eval, Expr.Defined]
        | add a1 a2 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', v2, h2', rfl⟩ := htr
          simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          obtain ⟨d2, e2⟩ := ihc a2 (by simp [Expr.children]) v2 w2 h2' hw2
          exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
        | mul a1 a2 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', v2, h2', rfl⟩ := htr
          simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          obtain ⟨d2, e2⟩ := ihc a2 (by simp [Expr.children]) v2 w2 h2' hw2
          exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
        | neg a1 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          exact ⟨d1, by simp [Expr.eval, e1]⟩
        | inv a1 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at htoT
          obtain ⟨w1, hw1, htoT⟩ := htoT
          split_ifs at htoT with h0
          cases htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          refine ⟨⟨d1, ?_⟩, by simp [Expr.eval, e1, map_inv₀]⟩
          rw [e1]; exact (map_ne_zero ρ).mpr h0
        | zpow a1 k' =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          unfold zpowXY at htoT
          split_ifs at htoT with hk0
          · simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at htoT
            obtain ⟨w1, hw1, rfl⟩ := htoT
            obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
            refine ⟨⟨d1, fun h => absurd h (by omega)⟩, ?_⟩
            simp only [Expr.eval, e1, map_pow]
            rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
          · simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at htoT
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
  obtain ⟨hdef, -⟩ := claim (sizeOf e + 1) e (by omega) (ExprSub.mem_self e) f s.f hf hfT
  -- generation
  have hnodeV : ∀ (l : ℕ) (hl : l < nodes.length), nodes[l].eval S X = genVal ρ (l + 1) := by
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
  have hay : a.eval S X = y ^ n := by
    have := claim (sizeOf a + 1) a (by omega) (ExprSub.mem_trans hlogS
      (by rw [Expr.mem_subterms]; simp [Expr.allSub, ExprSub.self_mem])) arga qa.2 harga hta
    rw [this.2, hyn]
  have hyF : y ∈ F := by
    obtain ⟨-, -, hy, -⟩ := y_facts S X hdef hr
    have hn0 : (n : L) ≠ 0 := by exact_mod_cast hnpos.ne'
    have : S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) = y := by
      rw [hay, hynLg, show ((((n : ℚ)⁻¹ : ℚ) : L)) * ((n : L) * θF jaF) = θF jaF by
        push_cast; field_simp, hE1, hρFa]
    exact hsubF _ (this ▸ hy)
  have hθ₀F : θ₀ ∈ F := by
    cases k with
    | exp q =>
      obtain ⟨hθz, hρz⟩ := hstep0.1 q rfl
      obtain ⟨-, -, h⟩ := t0_facts S X hdef
      rw [← hq0 q rfl, ← hθz, hE1, hρz] at h
      exact hsubF _ h
    | log =>
      obtain ⟨hθz, hρz⟩ := hstep0.2 rfl
      have hlx' := hlx rfl
      have : (Expr.log .x).eval S X = θ₀ := by
        show S.Lg X = θ₀; rw [← hρz, hLg1, hθz]
      exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨_, hlx', this.symm⟩)
  have hzF : ρ (zTop s.m) ∈ F := by
    cases k with
    | exp q =>
      obtain ⟨hθz, -⟩ := hstep0.1 q rfl
      obtain ⟨h1, -⟩ := h0log rfl
      have : ρ (zTop s.m) = (q : L) * X := by rw [← hzz, ← h1]; exact hθz
      rw [this]; exact F.mul_mem (SubfieldClass.ratCast_mem F q) hXF
    | log =>
      obtain ⟨-, hρz⟩ := hstep0.2 rfl
      obtain ⟨-, h2⟩ := h0exp rfl
      have : ρ (zTop s.m) = X := by rw [← hzz, ← h2]; exact hρz
      rw [this]; exact hXF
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
      exact F.mul_mem (ev_mem R.ev F.toSubfield hθ₀F q.1) (pow_mem (show R.y ∈ F from hyF) _)
    · rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj0
      · have : j = z0 := Fin.ext hj0
        subst this; rw [hzz]; exact hzF
      · have hjl : (j : ℕ) - 1 < nodes.length := by
          have := j.2; rw [← hlen]; omega
        have := hgenVal j j.2
        rw [show (⟨(j : ℕ), j.2⟩ : Fin s.m) = j from rfl] at this
        rw [← this, show (j : ℕ) = (j : ℕ) - 1 + 1 by omega, ← hnodeV _ hjl]
        exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨_, by
          rcases stepNodes_mem (List.getElem_mem hjl) with h | h
          · exact h
          · exact (Option.some.inj h) ▸ hlogS, rfl⟩)
  refine ⟨L, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S, X, R.const, R.constants, R.x_deriv, ?_, hdef⟩
  apply top_le_iff.mp
  rw [← R.gen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  exact ringHom_mem_of_gens ρ F.toSubfield hgenR g

end Core

section Pair

theorem model_sub_pair {e : Expr} {k : SubKind} {q₀ : ℚ} {p : XYProblem} (hkq : k = .exp q₀)
    (hq₀ : q₀ = ratGcd (e.subterms.filterMap linExp?))
    (hp : assemble e (.sub k) 1 (Lvl.x 0) (expAtoms e q₀) (some (step0Of k)) none = some p)
    (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  set exA := expAtoms e q₀ with hexAdef
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, hsteps, f, hf, rfl⟩ := hp
  simp only [Option.isSome_some, ↓reduceIte] at hsteps hf
  set atoms := exA with hatoms
  set nodes := stepNodes e atoms none with hnodes
  set env := atoms ++ nodes.zipIdx.map (fun q => (q.1, XYExpr.gen (q.2 + 1))) with henv
  obtain ⟨hok, hm, hlenm0, -, hfT⟩ := checkSrcS_iff.mp hs
  change k.ok = true at hok
  change 1 ≤ s.m at hm
  change (Option.toList (some (step0Of k)) ++ steps).length = s.m at hlenm0
  simp only [Option.toList_some, List.cons_append, List.nil_append, List.length_cons] at hlenm0
  change toTS k c s.m f = some s.f at hfT
  obtain ⟨hlen, hget⟩ := mapM_getElem? _ nodes steps hsteps
  have hsteps' : (XYProblem.toSub ⟨.sub k, 1, Lvl.x 0, ⟨Option.toList (some (step0Of k)) ++ steps, f⟩⟩
      k s).src.steps = step0Of k :: steps := by simp [XYProblem.toSub]
  -- the atoms: linear exponentials
  have hexA : ∀ t v, (t, v) ∈ exA → t ∈ e.subterms ∧ ExShape k t v := by
    intro t v h
    obtain ⟨t', ht', r, hr', hq⟩ := mem_expAtoms h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    refine ⟨ht', Or.inl ⟨q₀, hkq, r, hr', rfl, ?_⟩⟩
    have hr0 := (linExp?_spec (L := ℚ) hr').1
    have := eq_num_mul_ratGcd (List.mem_filterMap.mpr ⟨t, ht', hr'⟩) hr0
    rw [← hq₀] at this; exact this
  -- J5's model
  let C := AlgebraicClosure ℚ
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_subRealization hc hs hreg C
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  let ρ : Lvl s.m →+* L := R.ρ
  set X := R.x
  set y := R.y
  set θ₀ := R.ev (Lvl.x 0) with hθ₀
  obtain ⟨hθρ, hyρ, -⟩ := checkParamS_sound hc R
  have hxI : ρ (xImg k s.m) = X := R.x_img
  set w := R.w c
  have hw0 : w ≠ 0 := R.w_ne_zero hc hs
  have hρD : ∀ g, ρ (s.T.D g) = w * (ρ g)′ := by
    intro g
    have h := (R.toRealization hc hs).deriv g
    have h2 : (Scaled.of (R.ρ (s.T.D g)) : Scaled L (R.w c)) = Scaled.of (R.w c * (R.ρ g)′) := by
      rw [← Scaled.deriv_of]; exact h
    exact congrArg Scaled.val h2
  have hsg0 : srcGen ρ R.ev 0 = θ₀ := rfl
  have hsgS : ∀ i, srcGen ρ R.ev (i + 1) = genVal ρ (i + 1) := fun _ => rfl
  -- the keys are `exp`/`log`
  have hkeys : ∀ t v, (t, v) ∈ env → isExpLog t = true := by
    intro t v h
    rcases List.mem_append.mp h with h | h
    · rcases (hexA t v h).2 with ⟨q, -, r, hr', -⟩ | ⟨-, rfl, -⟩
      · unfold linExp? at hr'; split at hr' <;> first | rfl | (simp at hr')
      · rfl
    · obtain ⟨⟨t', l⟩, hl, hq⟩ := List.mem_map.mp h
      have : t' = t := (Prod.mk.inj hq).1
      subst this
      have ht := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hl)
      unfold nodes stepNodes at ht
      exact (List.mem_filter.mp ht).2 |> fun h => by simp only [Bool.and_eq_true] at h; exact h.1.1
  have hρinj : Function.Injective ρ := ρ.injective
  have hradne : ∀ j, ρ (s.T.rad j) ≠ 0 := fun j => (map_ne_zero ρ).mpr (Tower.rad_spec s.T j).1
  -- the families, the independence, `S`: as in K7
  let θF : Fin s.m → L := fun j => ρ (s.T.theta j)
  let ρF : Fin s.m → L := fun j => ρ (s.T.rad j)
  have hρF : ∀ j, ρF j ≠ 0 := hradne
  have hDF : ∀ j, (ρF j)′ = (θF j)′ * ρF j := by
    intro j
    have h : ρ (s.T.D (s.T.rad j)) = ρ (s.T.D (s.T.theta j)) * ρ (s.T.rad j) := by
      rw [rad_hD, map_mul]
    rw [hρD, hρD] at h
    apply mul_left_cancel₀ hw0
    show w * (ρ (s.T.rad j))′ = w * ((ρ (s.T.theta j))′ * ρ (s.T.rad j))
    rw [h]; ring
  have hw : ∀ k : Fin s.m → ℤ, (zcomb k θF)′ = 0 → k = 0 := by
    intro k hk0
    let r : Fin s.m → ℚ := fun j => (k j : ℚ)
    have hz : zcomb k θF = ρ (combQ r s.T.theta) := by
      unfold zcomb combQ
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [θF, r, map_mul, map_ratCast]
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
    simp only [r, Pi.zero_apply, Int.cast_eq_zero] at this
    exact this
  have hθi := zcomb_injective_of hw
  have hρi := zprod_injective_of hρF hDF hw
  let S : ExpLog L := ofFamilies θF ρF hρF hDF hθi hρi
  have hKA : ∀ (j : Fin s.m) (K : ℤ), (K : L) * θF j ∈ S.A ∧ S.E ((K : L) * θF j) = ρF j ^ K :=
    fun j K => by
      have h1 := ofFamilies_mem_A (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
        (hρi := hρi) (Pi.single j K)
      have h2 := ofFamilies_E (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
        (hρi := hρi) (Pi.single j K)
      rw [zcomb_single] at h1 h2
      rw [zprod_single] at h2
      exact ⟨h1, h2⟩
  have hKP : ∀ (j : Fin s.m) (K : ℤ), ρF j ^ K ∈ S.P ∧ S.Lg (ρF j ^ K) = (K : L) * θF j :=
    fun j K => by
      have h1 := ofFamilies_mem_P (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
        (hρi := hρi) (Pi.single j K)
      have h2 := ofFamilies_Lg (θ := θF) (ρ := ρF) (hρ := hρF) (hD := hDF) (hθi := hθi)
        (hρi := hρi) (Pi.single j K)
      rw [zprod_single] at h1 h2
      rw [zcomb_single] at h2
      exact ⟨h1, h2⟩
  have hA1 : ∀ j, θF j ∈ S.A := fun j => by simpa using (hKA j 1).1
  have hE1 : ∀ j, S.E (θF j) = ρF j := fun j => by simpa using (hKA j 1).2
  have hP1 : ∀ j, ρF j ∈ S.P := fun j => by simpa using (hKP j 1).1
  have hLg1 : ∀ j, S.Lg (ρF j) = θF j := fun j => by simpa using (hKP j 1).2
  -- the stored step 0
  set z0 : Fin s.m := ⟨0, hm⟩ with hz0
  obtain ⟨s0, hs0, hk0, ha0, hp0⟩ := checkSrcS_step0 hs
  obtain ⟨h0log, h0exp⟩ := theta_rad_argsTop s.T z0 _ hp0
  have hzz : ρ (Lvl.gens s.m z0.succ) = ρ (zTop s.m) := by rw [zTop_eq hm]; rfl
  have hstep0 : (∀ q, k = .exp q → θF z0 = (q : L) * X ∧ ρF z0 = θ₀) ∧
      (k = .log → θF z0 = θ₀ ∧ ρF z0 = X) := by
    refine ⟨fun q hkq => ?_, fun hkl => ?_⟩
    · subst hkq
      obtain ⟨h1, h2⟩ := h0log rfl
      have hq : (q : L) ≠ 0 := Rat.cast_ne_zero.mpr (by simpa [SubKind.ok] using hok)
      have hzx : ρ (zTop s.m) = (q : L) * X := by
        have h' : ((q⁻¹ : ℚ) : L) * ρ (zTop s.m) = X := by
          have := hxI; rw [xImg, map_mul, map_ratCast] at this; exact this
        rw [Rat.cast_inv] at h'
        rw [← h', ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
      simp only [θF, ρF]
      exact ⟨by rw [h1, hzz, hzx], by rw [h2]; exact hθρ.symm⟩
    · subst hkl
      obtain ⟨h1, h2⟩ := h0exp rfl
      simp only [θF, ρF]
      exact ⟨by rw [h1]; exact hθρ.symm, by rw [h2, hzz]; exact hxI⟩
  have hgenVal : ∀ (l : ℕ) (hl : l < s.m), genVal ρ l = ρ (Lvl.gens s.m (⟨l, hl⟩ : Fin s.m).succ) := by
    intro l hl
    have hl' : l + 1 < s.m + 1 := by omega
    unfold genVal; simp only [hl', ↓reduceDIte]; rfl
  -- a step node's value (node `l` is stored step `l + 1`)
  have nodeCase : ∀ (l : ℕ) (hl : l < nodes.length),
      (∀ b ∈ nodes[l].children, ∀ v w, tr env b = some v → toTS k c s.m v = some w →
        b.Defined S X ∧ b.eval S X = ρ w) →
      nodes[l].Defined S X ∧ nodes[l].eval S X = genVal ρ (l + 1) := by
    intro l hl ihb
    have hlm : l + 1 < s.m := by rw [← hlenm0, hlen]; omega
    set lF : Fin s.m := ⟨l + 1, hlm⟩
    obtain ⟨st, hst, hsrc⟩ : ∃ st, steps[l]? = some st ∧ srcStep env nodes[l] = some st := by
      have := hget l
      rw [List.getElem?_eq_getElem hl] at this
      simp only [Option.bind_some] at this
      rcases h : srcStep env nodes[l] with _ | st
      · rw [h] at this; exact absurd this (by simp [List.getElem?_eq_getElem (hlen ▸ hl)])
      · exact ⟨st, by rw [this, h], rfl⟩
    have hlenl : l + 1 < (argsTop s.T).length := by rw [argsTop_length]; exact hlm
    obtain ⟨ql, hql⟩ : ∃ q, (argsTop s.T)[l + 1]? = some q := ⟨_, List.getElem?_eq_getElem hlenl⟩
    obtain ⟨hkl, htl⟩ := checkSrcS_stepSucc hs l st ql (by rw [hsteps']; exact hst) hql
    obtain ⟨hlog, hexp⟩ := theta_rad_argsTop s.T lF ql hql
    have hgv := hgenVal (l + 1) hlm
    generalize hnl : nodes[l] = t at ihb hsrc ⊢
    cases t with
    | exp b =>
      simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsrc
      obtain ⟨argb, hargb, rfl⟩ := hsrc
      obtain ⟨hbD, hbv⟩ := ihb b (by simp [Expr.children]) argb ql.2 hargb htl
      obtain ⟨hth, hrd⟩ := hexp hkl
      have hbθ : b.eval S X = θF lF := by simp only [θF]; rw [hbv, hth]
      refine ⟨⟨hbD, hbθ ▸ hA1 lF⟩, ?_⟩
      show S.E (b.eval S X) = _
      rw [hbθ, hE1]; simp only [ρF]; rw [hrd, hgv]
    | log b =>
      simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsrc
      obtain ⟨argb, hargb, rfl⟩ := hsrc
      obtain ⟨hbD, hbv⟩ := ihb b (by simp [Expr.children]) argb ql.2 hargb htl
      obtain ⟨hth, hrd⟩ := hlog hkl
      have hbρ : b.eval S X = ρF lF := by simp only [ρF]; rw [hbv, hrd]
      refine ⟨⟨hbD, hbρ ▸ hP1 lF⟩, ?_⟩
      show S.Lg (b.eval S X) = _
      rw [hbρ, hLg1]; simp only [θF]; rw [hth, hgv]
    | _ => simp [srcStep] at hsrc
  have hchild : ∀ (t t' : Expr), t' ∈ t.children → sizeOf t' < sizeOf t := by
    intro t t' h; cases t <;> simp [Expr.children] at h <;> (try rcases h with rfl | rfl) <;>
      simp <;> omega
  have claim : ∀ (N : ℕ) (t : Expr), sizeOf t < N → t ∈ e.subterms → ∀ v w,
      tr env t = some v → toTS k c s.m v = some w → t.Defined S X ∧ t.eval S X = ρ w := by
    intro N
    induction N with
    | zero => intro t h; omega
    | succ N ih =>
      intro t hsz ht v w htr htoT
      have ihc : ∀ t' ∈ t.children, ∀ v w, tr env t' = some v → toTS k c s.m v = some w →
          t'.Defined S X ∧ t'.eval S X = ρ w := fun t' h' =>
        ih t' (by have := hchild t t' h'; omega)
          (ExprSub.mem_trans ht (ExprSub.child_mem h'))
      unfold tr at htr
      split at htr
      · next v' hv' =>
        cases htr
        rcases List.mem_append.mp (lookup_mem hv') with hm' | hm'
        · -- a linear exponential
            rcases (hexA t v hm').2 with ⟨q, hkq, r, hr', rfl, hrq⟩ | ⟨hkl, rfl, rfl⟩
            · obtain ⟨hθz, hρz⟩ := hstep0.1 q hkq
              set K := (r / q).num
              have hrX : (r : L) * X = (K : L) * θF z0 := by
                rw [hθz, ← mul_assoc]; congr 1
                have := congrArg (fun t : ℚ => (t : L)) hrq; push_cast at this; exact this
              have hval : ρ w = θ₀ ^ K := by
                rw [toTS_eval ρ R.ev hxI hyρ hθρ htoT, zpowXY_eval]; rfl
              obtain ⟨hKA', hKE⟩ := hKA z0 K
              unfold linExp? at hr'
              split at hr'
              · cases hr'
                refine ⟨⟨trivial, ?_⟩, ?_⟩
                · show X ∈ S.A
                  have := hrX; simp only [Rat.cast_one, one_mul] at this; rw [this]; exact hKA'
                · show S.E X = ρ w
                  have := hrX; simp only [Rat.cast_one, one_mul] at this
                  rw [this, hKE, hρz, hval]
              · split_ifs at hr'
                cases hr'
                refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
                · show (r : L) * X ∈ S.A
                  rw [hrX]; exact hKA'
                · show S.E ((r : L) * X) = ρ w
                  rw [hrX, hKE, hρz, hval]
              · cases hr'
            · obtain ⟨hθz, hρz⟩ := hstep0.2 hkl
              have hval : ρ w = θ₀ := by
                cases htoT; exact hθρ.symm
              refine ⟨⟨trivial, ?_⟩, ?_⟩
              · show X ∈ S.P
                rw [← hρz]; exact hP1 z0
              · show S.Lg X = ρ w
                rw [← hρz, hLg1, hθz, hval]
        · -- a step node
          obtain ⟨⟨t', l⟩, hl, hq⟩ := List.mem_map.mp hm'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
          obtain ⟨hll, hlt⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hl)
          have hw' : ρ w = genVal ρ (l + 1) := genAt_eq_some htoT ρ
          have := nodeCase l hll (by rw [hlt]; exact ihc)
          rw [hlt] at this
          rw [hw']; exact this
      · next hnone =>
        cases t with
        | x => cases htr; cases htoT; exact ⟨trivial, hxI.symm⟩
        | rat q => cases htr; cases htoT; simp [Expr.eval, Expr.Defined]
        | add a1 a2 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', v2, h2', rfl⟩ := htr
          simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          obtain ⟨d2, e2⟩ := ihc a2 (by simp [Expr.children]) v2 w2 h2' hw2
          exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
        | mul a1 a2 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', v2, h2', rfl⟩ := htr
          simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          obtain ⟨d2, e2⟩ := ihc a2 (by simp [Expr.children]) v2 w2 h2' hw2
          exact ⟨⟨d1, d2⟩, by simp [Expr.eval, e1, e2]⟩
        | neg a1 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at htoT
          obtain ⟨w1, hw1, rfl⟩ := htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          exact ⟨d1, by simp [Expr.eval, e1]⟩
        | inv a1 =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at htoT
          obtain ⟨w1, hw1, htoT⟩ := htoT
          split_ifs at htoT with h0
          cases htoT
          obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
          refine ⟨⟨d1, ?_⟩, by simp [Expr.eval, e1, map_inv₀]⟩
          rw [e1]; exact (map_ne_zero ρ).mpr h0
        | zpow a1 k' =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htr
          obtain ⟨v1, h1', rfl⟩ := htr
          unfold zpowXY at htoT
          split_ifs at htoT with hk0
          · simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at htoT
            obtain ⟨w1, hw1, rfl⟩ := htoT
            obtain ⟨d1, e1⟩ := ihc a1 (by simp [Expr.children]) v1 w1 h1' hw1
            refine ⟨⟨d1, fun h => absurd h (by omega)⟩, ?_⟩
            simp only [Expr.eval, e1, map_pow]
            rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
          · simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at htoT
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
  obtain ⟨hdef, -⟩ := claim (sizeOf e + 1) e (by omega) (ExprSub.mem_self e) f s.f hf hfT
  -- generation
  have hnodeV : ∀ (l : ℕ) (hl : l < nodes.length), nodes[l].eval S X = genVal ρ (l + 1) := by
    intro l hl
    have hsub : nodes[l] ∈ e.subterms := by
      rcases stepNodes_mem (List.getElem_mem hl) with h | h
      · exact h
      · cases h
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
  have hθ₀F : θ₀ ∈ F := by
    cases k with
    | exp q =>
      obtain ⟨hθz, hρz⟩ := hstep0.1 q rfl
      obtain ⟨-, -, h⟩ := t0_facts S X hdef
      cases hkq; rw [← hq₀, ← hθz, hE1, hρz] at h
      exact hsubF _ h
    | log => cases hkq
  have hyF : y ∈ F := by
    have hy1 : y = θ₀ := by have h : y ^ 1 = θ₀ := R.rad; rwa [pow_one] at h
    rw [hy1]; exact hθ₀F
  have hzF : ρ (zTop s.m) ∈ F := by
    cases k with
    | exp q =>
      obtain ⟨hθz, -⟩ := hstep0.1 q rfl
      obtain ⟨h1, -⟩ := h0log rfl
      have : ρ (zTop s.m) = (q : L) * X := by rw [← hzz, ← h1]; exact hθz
      rw [this]; exact F.mul_mem (SubfieldClass.ratCast_mem F q) hXF
    | log => cases hkq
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
      exact F.mul_mem (ev_mem R.ev F.toSubfield hθ₀F q.1) (pow_mem (show R.y ∈ F from hyF) _)
    · rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj0
      · have : j = z0 := Fin.ext hj0
        subst this; rw [hzz]; exact hzF
      · have hjl : (j : ℕ) - 1 < nodes.length := by
          have := j.2; rw [← hlen]; omega
        have := hgenVal j j.2
        rw [show (⟨(j : ℕ), j.2⟩ : Fin s.m) = j from rfl] at this
        rw [← this, show (j : ℕ) = (j : ℕ) - 1 + 1 by omega, ← hnodeV _ hjl]
        have hmj : nodes[(j : ℕ) - 1] ∈ e.subterms := by
          rcases stepNodes_mem (List.getElem_mem hjl) with h | h
          · exact h
          · cases h
        exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨_, hmj, rfl⟩)
  refine ⟨L, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S, X, R.const, R.constants, R.x_deriv, ?_, hdef⟩
  apply top_le_iff.mp
  rw [← R.gen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  exact ringHom_mem_of_gens ρ F.toSubfield hgenR g

end Pair



/-! ## K7-sub -/

theorem notAtom_of_mem_stepNodes {e : Expr} {atoms : List (Expr × XYExpr)} {extra : Option Expr}
    {t : Expr} (h : t ∈ stepNodes e atoms extra) :
    (atoms.lookup t).isSome = false ∨ extra = some t := by
  unfold stepNodes at h
  have hf : ∀ t ∈ e.subterms.filter (fun s => isExpLog s && !(atoms.lookup s).isSome &&
      (visible (fun s => (atoms.lookup s).isSome) e).contains s), (atoms.lookup t).isSome = false :=
    fun t ht => by
      have := (List.mem_filter.mp ht).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.2
  rcases extra with _ | l
  · exact Or.inl (hf t h)
  · simp only at h
    split_ifs at h
    · exact Or.inl (hf t h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (hf t h)
      · simp at h; exact Or.inr (by rw [h])

theorem isExpLog_of_linExp {t : Expr} {r : ℚ} (h : linExp? t = some r) : isExpLog t = true := by
  unfold linExp? at h; split at h <;> first | rfl | (simp at h)

/-- **K7-sub (v2, M-1: non-vacuity, route `sub`).** As K7, for ADR 0010's checks. -/
theorem routed_model_sub {e : Expr} {p : XYProblem} {k : SubKind} (hp : toXY e = some p)
    (hk : p.kind = .sub k) (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  unfold toXY at hp
  rcases hr : radicand e with _ | _ | ⟨a, n⟩
  · simp [hr] at hp
  · -- no radical: the exp-pair route
    simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp
    have hk' := (assemble_step0 hp).1; rw [hk'] at hk; cases hk
    exact model_sub_pair rfl rfl hp s hc hs hreg
  simp only [hr, bind, Option.bind_some] at hp
  have hlogS := log_mem_of_radicand hr
  have hsubA : ∀ t ∈ a.subterms, t ∈ e.subterms := fun t ht =>
    ExprSub.mem_trans hlogS (ExprSub.mem_trans (by rw [Expr.mem_subterms]; simp [Expr.allSub,
      ExprSub.self_mem]) ht)
  split_ifs at hp with h1 h2 h3
  · simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, -, hp⟩ := hp
    unfold assemble at hp
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
    obtain ⟨steps, -, f, -, rfl⟩ := hp
    cases hk
  · -- route `sub (exp q₀)`
    simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, hav, hp⟩ := hp
    have hk' := (assemble_step0 hp).1; rw [hk'] at hk; cases hk
    set q₀ := ratGcd (e.subterms.filterMap linExp?) with hq₀
    refine model_sub_core hr hp ?_ ?_ ?_ _ hav ?_ (fun q hq => by cases hq; rfl)
      (fun h => by cases h) s hc hs hreg
    · intro t v h
      obtain ⟨t', ht', r, hr', hq⟩ := mem_expAtoms h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      refine ⟨ht', Or.inl ⟨q₀, rfl, r, hr', rfl, ?_⟩⟩
      have hr0 := (linExp?_spec (L := ℚ) hr').1
      exact eq_num_mul_ratGcd (List.mem_filterMap.mpr ⟨t, ht', hr'⟩) hr0
    · intro t v v' h h'
      obtain ⟨t1, -, r, hr1, hq⟩ := mem_expAtoms h
      obtain ⟨t2, -, r', hr2, hq'⟩ := mem_expAtoms h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨h12, rfl⟩ := Prod.mk.inj hq'
      subst h12
      rw [hr1] at hr2; cases hr2; rfl
    · intro t ht v hv
      rcases notAtom_of_mem_stepNodes ht with h | h
      · have := lookup_isSome_of_mem (List.mem_append_right (radAtoms e a n) hv)
        rw [h] at this; cases this
      · cases h
        obtain ⟨t', -, r, hr', hq⟩ := mem_expAtoms hv
        obtain ⟨rfl, -⟩ := Prod.mk.inj hq
        simp [linExp?] at hr'
    · intro t ht
      refine ⟨fun hel => ?_, fun hel => ?_⟩
      · cases hl : linExp? t with
        | none => simp
        | some r => rw [isExpLog_of_linExp hl] at hel; cases hel
      · have hl := List.all_eq_true.mp h2 t (List.mem_filter.mpr ⟨ht, hel⟩)
        obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp hl
        refine ⟨zpowXY (.gen 0) (r / q₀).num, Lvl.x 0 ^ (r / q₀).num, ?_, by simp [hr'], ?_⟩
        · unfold expAtoms
          exact List.mem_filterMap.mpr ⟨t, hsubA t ht, by simp [hr']⟩
        · exact Or.inl ⟨_, rfl, rfl⟩
  · -- route `sub log`
    simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, hav, hp⟩ := hp
    have hk' := (assemble_step0 hp).1; rw [hk'] at hk; cases hk
    have hlx : Expr.log .x ∈ a.subterms := by
      have : Expr.log .x ∈ a.subterms.filter isExpLog := by rw [h3]; simp
      exact List.mem_of_mem_filter this
    have hax : a ≠ .x := by
      rintro rfl; simp [Expr.subterms, Expr.post, Expr.ins, isExpLog] at h3
    refine model_sub_core hr hp ?_ ?_ ?_ _ hav ?_ (fun q hq => by cases hq)
      (fun _ => hsubA _ hlx) s hc hs hreg
    · intro t v h
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hsubA _ hlx, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · intro t v v' h h'
      simp at h h'; rw [h.2, h'.2]
    · intro t ht v hv
      simp at hv; obtain ⟨rfl, rfl⟩ := hv
      rcases notAtom_of_mem_stepNodes ht with h | h
      · have := lookup_isSome_of_mem (List.mem_append_right (radAtoms e a n)
          (show (Expr.log .x, XYExpr.gen 0) ∈ [(Expr.log .x, XYExpr.gen 0)] by simp))
        rw [h] at this; cases this
      · simp at h; exact hax h
    · intro t ht
      refine ⟨fun hel => ?_, fun hel => ?_⟩
      · have : t ≠ .log .x := by rintro rfl; simp [isExpLog] at hel
        simp [this]
      · have : t ∈ a.subterms.filter isExpLog := List.mem_filter.mpr ⟨ht, hel⟩
        rw [h3] at this; simp at this; subst this
        exact ⟨.gen 0, Lvl.x 0, by simp, by simp, Or.inr ⟨rfl, rfl⟩⟩

end Risch.Route

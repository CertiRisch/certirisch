import Risch.TB.CoordUnique

/-!
# Known debt 27 (ADR 0051, the restart alternative): the cross-pass lemma's building blocks

The pass after a re-basing restart is, up to the restart's position, the re-based image
(`BSt.mapRebase`) of the pass before it (TB-S8's strictly increasing claim rests on it). This file
proves that each ingredient of a builder step commutes with the re-basing ψ:
- `constOfK_mapF`: a constant is read off the image as the image of the constant;
- `spanQS_rel`: a `spanQS` over a family with unique coordinates, mapped by ψ and divided by
  positive integers, gives the solution times those integers (the ledger after the re-basing).
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Polynomial

/-! ## A constant read off an image -/

section ConstImage

theorem CP.C_mem_range_ratFuncMap {A B : Type} [Field A] [Field B] (ψ : A →+* B) (r : RatFunc A)
    (b : B) (h : RatFunc.C b = ratFuncMap ψ r) : b ∈ ψ.fieldRange := by
  rw [← RatFunc.num_div_denom r, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap] at h
  have hd : (algebraMap B[X] (RatFunc B)) (r.denom.map ψ) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective B)]
    exact (Polynomial.map_ne_zero_iff ψ.injective).mpr r.denom_ne_zero
  rw [eq_div_iff hd, ← RatFunc.algebraMap_C, ← map_mul] at h
  have hp := RatFunc.algebraMap_injective B h
  have hl := congrArg Polynomial.leadingCoeff hp
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective ψ.injective,
    leadingCoeff_map_of_injective ψ.injective] at hl
  have hd0 : ψ r.denom.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero ψ).mpr (leadingCoeff_ne_zero.mpr r.denom_ne_zero)
  refine RingHom.mem_fieldRange.mpr ⟨r.num.leadingCoeff / r.denom.leadingCoeff, ?_⟩
  rw [map_div₀, ← hl, mul_div_cancel_right₀ _ hd0]

theorem CP.C_mem_range_frac {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (ψ : A →+* B) (f : Frac A) (b : B) (h : Frac.C b = Frac.mapF ψ f) : b ∈ ψ.fieldRange := by
  have := congrArg Frac.toRF h
  rw [Frac.toRF_C, Frac.toRF_mapF] at this
  exact CP.C_mem_range_ratFuncMap ψ _ b this

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] [Field K'] [DecidableEq K']
  [CharZero K'] [ConstSpan K']

theorem CP.cst_mem_range (φ : K →+* K') : ∀ (n : ℕ) (c : K') (w : LvlK K n),
    LvlK.cst n c = LvlK.mapRH φ n w → c ∈ φ.fieldRange
  | 0, c, w, h => CP.C_mem_range_frac φ w c h
  | n + 1, c, w, h => by
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (CP.C_mem_range_frac (LvlK.mapRH φ n) w (LvlK.cst n c) h)
    exact CP.cst_mem_range φ n c y hy.symm

theorem mapF_cst_gen (φ : K →+* K') (n : ℕ) (c : K) :
    LvlK.mapF φ n (LvlK.cst n c) = LvlK.cst n (φ c) := by
  obtain ⟨ψ, hψ, -, hc⟩ := LvlK.mapF_hom φ n; rw [← hψ, hc]

/-- **A constant read off an image is the image of the constant.** -/
theorem constOfK_mapF (φ : K →+* K') {n : ℕ} (v : LvlK K n) :
    constOfK (LvlK.mapF φ n v) = (constOfK v).map φ := by
  cases h : constOfK v with
  | some c =>
    rw [← constOfK_spec h, mapF_cst_gen, constOfK_cst]; rfl
  | none =>
    cases h' : constOfK (LvlK.mapF φ n v) with
    | none => rfl
    | some c' =>
      have hc' := constOfK_spec h'
      rw [← LvlK.mapRH_coe] at hc'
      obtain ⟨c0, rfl⟩ := RingHom.mem_fieldRange.mp (CP.cst_mem_range φ n c' v hc')
      have hv : v = LvlK.cst n c0 := by
        apply LvlK.mapF_injective φ n
        rw [mapF_cst_gen, ← LvlK.mapRH_coe, ← hc']
      rw [hv, constOfK_cst] at h
      cases h

end ConstImage

/-! ## `spanQS` over a mapped, divided family -/

section SpanRel

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **The ledger after the re-basing, as a `spanQS`:** a family with unique coordinates, mapped by
`φ` and divided by nonzero rationals `Dⱼ`, gives the solution times `D` (as lists, so that families
of equal length but different index types compare). -/
theorem spanQS_rel (φ : K →+* K) {m m' : ℕ} (hmm : m' = m) {g : Fin m → LvlK K 0}
    {g' : Fin m' → LvlK K 0} (hg : QIndep g) (D : Fin m → ℚ) (hD : ∀ j, D j ≠ 0)
    (hrel : ∀ j', g' j' = LvlK.mapF φ 0 (g (Fin.cast hmm j')) / ((D (Fin.cast hmm j') : ℚ) : LvlK K 0))
    (f : LvlK K 0) :
    (spanQS g' (LvlK.mapF φ 0 f)).map List.ofFn =
      (spanQS g f).map (fun r => List.ofFn fun j => r j * D j) := by
  subst hmm
  have hg' : g' = fun j => LvlK.mapF φ 0 (g j) / ((D j : ℚ) : LvlK K 0) := funext hrel
  subst hg'
  have hcomb : ∀ r : Fin m' → ℚ, combQK r (fun j => LvlK.mapF φ 0 (g j) / ((D j : ℚ) : LvlK K 0)) =
      LvlK.mapF φ 0 (combQK (fun j => r j / D j) g) := by
    intro r
    rw [← combQK_mapF]
    unfold combQK
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : ((D j : ℚ) : LvlK K 0) ≠ 0 := by rw [Rat.cast_ne_zero]; exact hD j
    rw [Rat.cast_div]; field_simp
  have hinj := LvlK.mapF_injective φ 0
  cases h : spanQS g f with
  | some r =>
    have hr := (spanQS_spec g f).1 r h
    cases h' : spanQS (fun j => LvlK.mapF φ 0 (g j) / ((D j : ℚ) : LvlK K 0)) (LvlK.mapF φ 0 f) with
    | some r' =>
      have h2 := (spanQS_spec _ _).1 r' h'
      rw [hcomb] at h2
      have h3 := hinj h2
      rw [← hr] at h3
      have h4 := hg _ _ h3
      simp only [Option.map_some, Option.some.injEq]
      congr 1
      funext j
      have := congrFun h4 j
      rw [← this]; field_simp [hD j]
    | none =>
      exfalso
      apply (spanQS_spec _ _).2 h' (fun j => r j * D j)
      rw [hcomb, ← hr]
      congr 2; funext j; field_simp [hD j]
  | none =>
    cases h' : spanQS (fun j => LvlK.mapF φ 0 (g j) / ((D j : ℚ) : LvlK K 0)) (LvlK.mapF φ 0 f) with
    | some r' =>
      have h2 := (spanQS_spec _ _).1 r' h'
      rw [hcomb] at h2
      exact absurd (hinj h2) ((spanQS_spec g f).2 h _)
    | none => rfl

end SpanRel

/-! ## A mapped visit succeeds only if the original does -/

section Back

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {φ : K →+* K}

theorem get_mapK_some {s : StC K} {q : ℕ} {v' : LvlK K s.n} (h : (s.mapK φ).get q = some v') :
    ∃ v, s.get q = some v ∧ v' = LvlK.mapF φ s.n v := by
  rw [StC.get_mapK] at h
  cases hq : s.get q with
  | none => rw [hq] at h; cases h
  | some v => rw [hq] at h; exact ⟨v, rfl, (Option.some.inj h).symm⟩

theorem mapF_ne_zero_iff (hφ : Function.Injective φ) {n : ℕ} {v : LvlK K n} :
    LvlK.mapF φ n v ≠ 0 ↔ v ≠ 0 := by
  refine ⟨fun h h0 => h (by rw [h0, mapF_eq_RH, map_zero]), mapF_ne_zero φ hφ⟩

/-- **The converse of `visitC_mapK`**: if the re-based visit succeeds, so does the original one. -/
theorem visitC_mapK_back (hφ : Function.Injective φ) {fd : List (ℕ × ℕ)} {σ : List K}
    {L : List (LedgerE K)} {sub : List (ExprK K)} {s : StC K} {p : ℕ} {a : AnnC K} {s'' : StC K}
    (hL : RebaseOK φ σ fd L)
    (h : visitC σ (LedgerE.mapRebase φ fd L) sub (s.mapK φ) p (AnnC.mapRebase φ fd (LW.mapK φ) a) =
      .ok s'') :
    ∃ s', visitC σ L sub s p a = .ok s' := by
  have hA := fun m => (combAB_mapRebase (φ := φ) (σ := σ) (fd := fd) hL m).1
  have hB := fun m => (combAB_mapRebase (φ := φ) (σ := σ) (fd := fd) hL m).2.1
  have hE := fun m => (combAB_mapRebase (φ := φ) (σ := σ) (fd := fd) hL m).2.2
  have hinj := LvlK.mapF_injective φ
  cases a with
  | genW u hh =>
    simp only [AnnC.mapRebase, visitC] at h
    have h0 : LW.eval s.n u ≠ 0 := by
      intro h0
      have : LW.eval (s.mapK φ).n (u.mapK φ) = 0 := by
        show LW.eval s.n (u.mapK φ) = 0
        rw [LW.eval_mapK, h0, mapF_eq_RH, map_zero]
      rw [dif_pos this] at h
      simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    exact ⟨s.pushW (.log (LW.eval s.n u) h0) hh, by simp [visitC, h0, pure, Except.pure]⟩
  | plain => ?_
  | genL hh => ?_
  | genE d c q m => ?_
  | rwE k m => ?_
  | rwL N k m => ?_
  all_goals
    simp only [AnnC.mapRebase] at h
    obtain ⟨hg'', hv''⟩ := visitC_ok (fun u hh he => by cases he) h
    have hg : s.get p = none := by
      rw [StC.get_mapK] at hg''
      cases hq : s.get p with
      | none => rfl
      | some v => rw [hq] at hg''; cases hg''
  · cases hv'' with
    | x hn => exact ⟨_, visitC_of_visited hg (.x hn)⟩
    | cst c hn => exact ⟨_, visitC_of_visited hg (.cst c hn)⟩
    | add b c vb vc hn hb hc =>
      obtain ⟨vb0, hb0, -⟩ := get_mapK_some hb; obtain ⟨vc0, hc0, -⟩ := get_mapK_some hc
      exact ⟨_, visitC_of_visited hg (.add b c vb0 vc0 hn hb0 hc0)⟩
    | mul b c vb vc hn hb hc =>
      obtain ⟨vb0, hb0, -⟩ := get_mapK_some hb; obtain ⟨vc0, hc0, -⟩ := get_mapK_some hc
      exact ⟨_, visitC_of_visited hg (.mul b c vb0 vc0 hn hb0 hc0)⟩
    | neg b vb hn hb =>
      obtain ⟨vb0, hb0, -⟩ := get_mapK_some hb
      exact ⟨_, visitC_of_visited hg (.neg b vb0 hn hb0)⟩
    | inv b vb hn hb h0 =>
      obtain ⟨vb0, hb0, rfl⟩ := get_mapK_some hb
      exact ⟨_, visitC_of_visited hg (.inv b vb0 hn hb0 ((mapF_ne_zero_iff hφ).mp h0))⟩
    | zpow b z vb hn hb h0 =>
      obtain ⟨vb0, hb0, rfl⟩ := get_mapK_some hb
      exact ⟨_, visitC_of_visited hg (.zpow b z vb0 hn hb0 (fun hz => (mapF_ne_zero_iff hφ).mp (h0 hz)))⟩
  · cases hv'' with
    | genL b vb hv0 hh' hn hb =>
      obtain ⟨vb0, hb0, rfl⟩ := get_mapK_some hb
      exact ⟨_, visitC_of_visited hg (.genL b vb0 ((mapF_ne_zero_iff hφ).mp hv0) hh hn hb0)⟩
  · cases hv'' with
    | genE b vb d' c' q' m' hn hb hd hl hq =>
      obtain ⟨vb0, hb0, rfl⟩ := get_mapK_some hb
      obtain ⟨h1, h2, h3⟩ := hl
      exact ⟨_, visitC_of_visited hg (.genE b vb0 d c q m hn hb0 hd
        ⟨h1, by rw [scaleV_length, mapRebase_length] at h2; exact h2, by rw [hE] at h3; exact h3⟩
        (by apply φ.injective; rw [map_sub, ← StC.shK_mapK, ← hA]; exact hq))⟩
  · cases hv'' with
    | rwE b vb k' m' q' hn hb hl hvq hq =>
      obtain ⟨vb0, hb0, rfl⟩ := get_mapK_some hb
      obtain ⟨h1, h2, h3⟩ := hl
      have hth : (s.mapK φ).T.theta = fun j => LvlK.mapF φ s.n (s.T.theta j) :=
        funext fun j => theta_mapK φ s.T j
      have hc : constOfK (LvlK.mapF φ s.n (vb0 - combZ (vecOf k s.n) s.T.theta)) = some q' := by
        have e : LvlK.mapF φ s.n (vb0 - combZ (vecOf k s.n) s.T.theta) =
            LvlK.mapF φ s.n vb0 - combZ (vecOf k s.n) (s.mapK φ).T.theta := by
          rw [hth, ← combZ_mapK]; simp only [mapF_eq_RH, map_sub]
        rw [e, hvq]
        show constOfK (combZ (vecOf k s.n) (TowerK.mapF φ s.T).theta + LvlK.cst s.n q' -
          combZ (vecOf k s.n) (TowerK.mapF φ s.T).theta) = some q'
        rw [add_sub_cancel_left]; exact constOfK_cst _ _
      rw [constOfK_mapF] at hc
      cases hq0 : constOfK (vb0 - combZ (vecOf k s.n) s.T.theta) with
      | none => rw [hq0] at hc; cases hc
      | some q0 =>
        rw [hq0] at hc
        have hqq : φ q0 = q' := Option.some.inj hc
        subst hqq
        refine ⟨_, visitC_of_visited hg (.rwE b vb0 k m q0 hn hb0
          ⟨h1, by rw [scaleV_length, mapRebase_length] at h2; exact h2, by rw [hE] at h3; exact h3⟩
          (by rw [constOfK_spec hq0]; ring) ?_)⟩
        apply φ.injective; rw [map_add, ← StC.shK_mapK, ← hA]; exact hq
  · cases hv'' with
    | rwL b vb N' k' m' hn hb hv0 hN hl hpow =>
      obtain ⟨vb0, hb0, rfl⟩ := get_mapK_some hb
      obtain ⟨h1, h2, h3⟩ := hl
      refine ⟨_, visitC_of_visited hg (.rwL b vb0 N k m hn hb0 ((mapF_ne_zero_iff hφ).mp hv0) hN
        ⟨h1, by rw [scaleV_length, mapRebase_length] at h2; exact h2, by rw [hE] at h3; exact h3⟩ ?_)⟩
      apply hinj s.n
      have e : LvlK.mapF φ s.n (LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad) =
          LvlK.cst s.n (combB σ (LedgerE.mapRebase φ fd L) (scaleV fd m)) *
            radProdK (vecOf k s.n) (TowerK.mapF φ s.T).rad := by
        have hr : (TowerK.mapF φ s.T).rad = fun j => LvlK.mapF φ s.n (s.T.rad j) :=
          funext fun j => rad_mapK φ s.T j
        rw [hr, hB, ← radProdK_mapK, ← mapF_cst']; simp only [mapF_eq_RH, map_mul]
      rw [e]
      have e2 : LvlK.mapF φ s.n (vb0 ^ N) = LvlK.mapF φ s.n vb0 ^ N := by
        simp only [mapF_eq_RH, map_pow]
      rw [e2]
      exact hpow

end Back

end Risch.TB

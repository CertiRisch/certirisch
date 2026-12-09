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

/-! ## The identity map (the mirror over `K₀` is re-based by the identity) -/

section Id

theorem ratFuncMap_id' {A : Type} [Field A] (x : RatFunc A) : ratFuncMap (RingHom.id A) x = x := by
  rw [← RatFunc.num_div_denom x, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap,
    Polynomial.map_id, Polynomial.map_id]

theorem Frac.mapF_id' {A : Type} [Field A] [DecidableEq A] (f : Frac A) :
    Frac.mapF (RingHom.id A) f = f :=
  Frac.toRF_injective (by rw [Frac.toRF_mapF, ratFuncMap_id'])

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem LvlK.mapF_id' : ∀ (n : ℕ) (v : LvlK K n), LvlK.mapF (RingHom.id K) n v = v
  | 0, v => Frac.mapF_id' (A := K) v
  | n + 1, v => by
    have h : LvlK.mapRH (RingHom.id K) n = RingHom.id (LvlK K n) :=
      RingHom.ext fun x => by rw [LvlK.mapRH_coe]; exact LvlK.mapF_id' n x
    show Frac.mapF (LvlK.mapF (RingHom.id K) n) v = v
    rw [← LvlK.mapRH_coe, h]
    exact Frac.mapF_id' v

theorem TowerK.mapF_id' : ∀ {n : ℕ} (T : TowerK K n), TowerK.mapF (RingHom.id K) T = T
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    rw [TowerK.mapF_log, TowerK.mapF_id' T]
    congr 2
    exact LvlK.mapF_id' _ u
  | _, .snoc T (.exp b) => by
    show (TowerK.mapF (RingHom.id K) T).snoc (.exp (LvlK.mapF (RingHom.id K) _ b)) = _
    rw [TowerK.mapF_id' T, LvlK.mapF_id']

theorem StC.mapK_id' (s : StC K) : s.mapK (RingHom.id K) = s := by
  obtain ⟨n, T, val, sh⟩ := s
  simp only [StC.mapK, TowerK.mapF_id', LvlK.mapF_id', List.map_id']
  simp

theorem LW.mapK_id' : ∀ u : LW K, u.mapK (RingHom.id K) = u
  | .x => rfl
  | .t _ => rfl
  | .cst _ => rfl
  | .add a b => by simp only [LW.mapK, LW.mapK_id' a, LW.mapK_id' b]
  | .mul a b => by simp only [LW.mapK, LW.mapK_id' a, LW.mapK_id' b]
  | .inv a => by simp only [LW.mapK, LW.mapK_id' a]

end Id

/-! ## A builder `apply` commutes with the re-basing -/

section Apply

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The mirror ledger is re-based by the identity: its symbols are read as `0`. -/
theorem rebaseOK_mirror (J : ℕ) (fd : List (ℕ × ℕ)) (L0 : List (LedgerE K₀))
    (hd : ∀ i, 0 < lookD fd i 1) (hlog : ∀ i, isLogAt L0 i = true → lookD fd i 1 = 1) :
    RebaseOK (RingHom.id K₀) (List.replicate J 0) fd L0 := by
  intro i e he
  refine ⟨hd i, ?_, fun i' c bb ab hab => hlog i (by simp [isLogAt, he, hab])⟩
  have h0 : (List.replicate J (0 : K₀)).getD e.idx 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]; simp [List.getElem?_replicate]; split_ifs <;> rfl
  rw [h0, RingHom.id_apply, zero_pow (Nat.pos_iff_ne_zero.mp (hd i))]

theorem AnnC.mapRebase_id_eq (fd : List (ℕ × ℕ)) (a : AnnC K₀) :
    AnnC.mapRebase id fd id a = AnnC.mapRebase (RingHom.id K₀) fd (LW.mapK (RingHom.id K₀)) a := by
  cases a <;> simp [AnnC.mapRebase]
  exact (LW.mapK_id' _).symm

/-- **One `apply` commutes with the re-basing**: the re-based state, annotation, ledger, mirror
annotation and base give the re-based result. -/
theorem apply_mapRebase {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    (hR : RebaseCtx cf sub) {fd : List (ℕ × ℕ)} {b b1 : BSt K₀ K} {p : ℕ} {a : AnnC K}
    {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd L)
    (hok0 : ∀ x ∈ a0, RebaseOK (RingHom.id K₀) (List.replicate cf.J 0) fd x.2)
    (hfd : ∀ jd ∈ fd, jd.1 < cf.σ.length)
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b1) :
    (b.mapRebase cf fd).apply cf sub sub0 p
        (AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) a)
        (LedgerE.mapRebase (rebaseMap cf fd) fd L)
        (a0.map fun x => (AnnC.mapRebase id fd id x.1, LedgerE.mapRebase id fd x.2)) gen ev epos
        (base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf fd) pc.1.1 pc.1.2⟩, pc.2)) =
      .go (b1.mapRebase cf fd) := by
  obtain ⟨hl, -, hsub⟩ := hR
  have hψ := rebaseRH_coe cf hl fd
  have hinj : Function.Injective (rebaseRH cf hl fd) := by
    rw [hψ]; exact rebaseMap_injective cf hl fd
  unfold BSt.apply at h ⊢
  cases hv : visitC cf.σ L sub b.s p a with
  | error m => rw [hv] at h; cases h
  | ok s' =>
    rw [hv] at h
    have hv' := visitC_mapK (φ := rebaseRH cf hl fd) hinj
      (fun c hc => by obtain ⟨c₀, rfl⟩ := hsub p c hc; rw [hψ]; exact rebaseMap_ι cf hl c₀ fd hfd)
      (by rw [hψ]; exact hok) hv
    rw [hψ] at hv'
    rw [mapRebase_s, hv']
    simp only [BR.go.injEq] at h
    subst h
    simp only [BSt.mapRebase, BR.go.injEq, BSt.mk.injEq, List.map_append, List.map_cons,
      List.map_nil, true_and, and_true]
    -- the mirror
    cases hm : b.m0 with
    | none => simp
    | some m =>
      obtain ⟨s0, an0, L0'⟩ := m
      cases ha0 : a0 with
      | none => simp
      | some x =>
        obtain ⟨a0', L0⟩ := x
        have hok0' := hok0 (a0', L0) (by rw [ha0]; rfl)
        cases hv0 : visitC (List.replicate cf.J 0) L0 sub0 s0 p a0' with
        | ok s0' =>
          have h1 := visitC_mapK (φ := RingHom.id K₀) Function.injective_id (fun c _ => rfl) hok0' hv0
          rw [StC.mapK_id', StC.mapK_id', ← AnnC.mapRebase_id_eq] at h1
          simp only [show LedgerE.mapRebase (⇑(RingHom.id K₀)) fd L0 = LedgerE.mapRebase id fd L0 from rfl] at h1
          simp [h1, hv0]
        | error e =>
          cases h1 : visitC (List.replicate cf.J 0) (LedgerE.mapRebase id fd L0) sub0 s0 p
              (AnnC.mapRebase id fd id a0') with
          | ok s0'' =>
            exfalso
            rw [AnnC.mapRebase_id_eq] at h1
            have h2 := visitC_mapK_back (φ := RingHom.id K₀) Function.injective_id (s := s0) hok0'
              (by rw [StC.mapK_id']; exact h1)
            obtain ⟨_, h3⟩ := h2
            rw [hv0] at h3; cases h3
          | error e' => simp [h1, hv0]

end Apply

end Risch.TB

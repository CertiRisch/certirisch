import Risch.TB.CoordUnique
import Risch.TB.BaseChange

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

/-! ## Utilities for the step lemma -/

section Util

theorem CP.ratFuncMap_comp {A B D : Type*} [Field A] [Field B] [Field D] (f : A →+* B)
    (g : B →+* D) (r : RatFunc A) : ratFuncMap g (ratFuncMap f r) = ratFuncMap (g.comp f) r := by
  rw [← RatFunc.num_div_denom r]
  simp only [map_div₀, ratFuncMap_algebraMap, Polynomial.map_map]

theorem CP.Frac.mapF_comp {A B D : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    [Field D] [DecidableEq D] (f : A →+* B) (g : B →+* D) (x : Frac A) :
    Frac.mapF g (Frac.mapF f x) = Frac.mapF (g.comp f) x :=
  Frac.toRF_injective (by rw [Frac.toRF_mapF, Frac.toRF_mapF, Frac.toRF_mapF, CP.ratFuncMap_comp])

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem CP.LvlK.mapRH_comp {K' K'' : Type} [Field K'] [DecidableEq K'] [CharZero K'] [Field K'']
    [DecidableEq K''] [CharZero K''] (f : K →+* K') (g : K' →+* K'') :
    ∀ (n : ℕ) (x : LvlK K n), LvlK.mapRH g n (LvlK.mapRH f n x) = LvlK.mapRH (g.comp f) n x
  | 0, x => CP.Frac.mapF_comp f g x
  | n + 1, x => by
    have h := CP.Frac.mapF_comp (LvlK.mapRH f n) (LvlK.mapRH g n) (x : Frac (LvlK K n))
    have he : (LvlK.mapRH g n).comp (LvlK.mapRH f n) = LvlK.mapRH (g.comp f) n :=
      RingHom.ext fun y => CP.LvlK.mapRH_comp f g n y
    rw [he] at h
    exact h

/-- **ψ fixes the image of `ι` on the levels.** -/
theorem psi_iota_lvl {cf : BCfg K₀ K} (h : RebaseLawful cf) {fd : List (ℕ × ℕ)}
    (hfd : ∀ jd ∈ fd, jd.1 < cf.σ.length) (ιh : K₀ →+* K) (hιh : ⇑ιh = cf.ι) (n : ℕ) (v0 : LvlK K₀ n) :
    LvlK.mapF (rebaseMap cf fd) n (LvlK.mapF cf.ι n v0) = LvlK.mapF cf.ι n v0 := by
  have he : (rebaseRH cf h fd).comp ιh = ιh :=
    RingHom.ext fun x => by
      rw [RingHom.comp_apply, rebaseRH_coe, hιh]; exact rebaseMap_ι cf h x fd hfd
  rw [← rebaseRH_coe cf h fd, ← hιh, ← LvlK.mapRH_coe, ← LvlK.mapRH_coe, CP.LvlK.mapRH_comp, he]

theorem mapRebase_get0 {cf : BCfg K₀ K} {fd : List (ℕ × ℕ)} {b : BSt K₀ K} (q : ℕ) :
    (b.mapRebase cf fd).get0 q = b.get0 q := by
  unfold BSt.get0 BSt.mapRebase
  cases b.m0 <;> rfl

theorem mapRebase_append_single {X : Type} [Field X] (φ : X → X) (fd : List (ℕ × ℕ))
    (L : List (LedgerE X)) (e : LedgerE X) :
    LedgerE.mapRebase φ fd (L ++ [e]) = LedgerE.mapRebase φ fd L ++ [LedgerE.reb φ fd (e, L.length)] := by
  rw [mapRebase_eq, mapRebase_eq, List.zipIdx_append, List.map_append]
  simp

theorem scaleV_unitV (fd : List (ℕ × ℕ)) (n i : ℕ) (z : ℤ) :
    scaleV fd (unitV n i z) = unitV n i (z * ((lookD fd i 1 : ℕ) : ℤ)) := by
  unfold scaleV unitV
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add]
  split_ifs with hj
  · subst hj; rfl
  · simp

theorem PolyLv.mapF_X (φ : K →+* K) (n : ℕ) :
    PolyLv.mapF φ (n + 1) (CompPoly.CPolynomial.X : Poly (LvlK K n)) = CompPoly.CPolynomial.X := by
  show polyMapF (LvlK.mapF φ n) CompPoly.CPolynomial.X = CompPoly.CPolynomial.X
  apply CompPoly.CPolynomial.toPoly_injective
  rw [← LvlK.mapRH_coe, polyMapF_toPoly, CompPoly.CPolynomial.X_toPoly, Polynomial.map_X]

/-- **The ledger's `spanQS` after the re-basing**: the coordinates times the divisors. -/
theorem spanQS_ledger_mapRebase {cf : BCfg K₀ K} (h : RebaseLawful cf) {fd : List (ℕ × ℕ)}
    {L : List (LedgerE K)} (hok : RebaseOK (rebaseMap cf fd) cf.σ fd L)
    (hind : QIndep (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j)))
    (Q : K) :
    (spanQS (k := 0) (fun j : Fin ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length =>
        LvlK.cst 0 (((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).get j))
        (LvlK.cst 0 (rebaseMap cf fd Q))).map List.ofFn =
      (spanQS (k := 0) (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j))
        (LvlK.cst 0 Q)).map (fun r => List.ofFn fun j => r j * ((lookD fd j 1 : ℕ) : ℚ)) := by
  have hψ := rebaseRH_coe cf h fd
  have hlen : ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length =
      (L.map (·.a cf.σ)).length := by simp [mapRebase_length]
  have e : LvlK.cst 0 (rebaseMap cf fd Q) = LvlK.mapF (rebaseRH cf h fd) 0 (LvlK.cst 0 Q) := by
    rw [mapF_cst', hψ]
  rw [e]
  refine spanQS_rel (rebaseRH cf h fd) hlen hind (fun j => ((lookD fd j 1 : ℕ) : ℚ))
    (fun j => Nat.cast_ne_zero.mpr (hok j L[j] (List.getElem?_eq_getElem (by simpa using j.2))).1.ne') ?_ _
  intro j'
  have hj : (j' : ℕ) < L.length := by have := j'.2; simp [mapRebase_length] at this; exact this
  have hok' := hok j' L[j'] (List.getElem?_eq_getElem hj)
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  rw [mapF_cst']
  have hD : ((lookD fd j' 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hok'.1.ne'
  rw [show ((((lookD fd j' 1 : ℕ) : ℚ)) : LvlK K 0) = LvlK.cst 0 ((lookD fd j' 1 : ℕ) : K) by
    rw [map_natCast]; push_cast; rfl, ← map_div₀]
  congr 1
  simp only [mapRebase_eq, List.getElem_map, List.getElem_zipIdx, zero_add]
  generalize hx : L[(j' : ℕ)] = x at hok' ⊢
  cases x with
  | expK i a =>
    simp only [LedgerE.reb, LedgerE.a, hψ]
  | logK i c bb ab =>
    have h1 := hok'.2.2 i c bb ab rfl
    obtain ⟨-, hσ, -⟩ := hok'
    rw [h1, pow_one] at hσ
    simp only [LedgerE.reb, LedgerE.a, LedgerE.idx, h1, Nat.cast_one, div_one] at hσ ⊢
    rw [← hψ, map_mul, hψ, hσ]

end Util

/-! ## Ledger coordinates after the re-basing, pointwise -/

section Pointwise

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem ofFn_eq_cast {m m' : ℕ} (h : m' = m) (r' : Fin m' → ℚ) (g : Fin m → ℚ)
    (he : List.ofFn r' = List.ofFn g) (j : Fin m) : r' (Fin.cast h.symm j) = g j := by
  subst h
  have := congrArg (fun l => l[(j : ℕ)]?) he
  simp only [List.getElem?_ofFn] at this
  simpa [List.ofFnNthVal, j.2] using this

/-- **The ledger's coordinates after the re-basing, pointwise.** -/
theorem ledger_coords_mapRebase {cf : BCfg K₀ K} (h : RebaseLawful cf) {fd : List (ℕ × ℕ)}
    {L : List (LedgerE K)} (hok : RebaseOK (rebaseMap cf fd) cf.σ fd L)
    (hind : QIndep (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j)))
    (Q : K) :
    (spanQS (k := 0) (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j))
        (LvlK.cst 0 Q) = none ∧
      spanQS (k := 0) (fun j : Fin ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length =>
        LvlK.cst 0 (((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).get j))
        (LvlK.cst 0 (rebaseMap cf fd Q)) = none) ∨
    ∃ r r', spanQS (k := 0) (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j))
        (LvlK.cst 0 Q) = some r ∧
      spanQS (k := 0) (fun j : Fin ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length =>
        LvlK.cst 0 (((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).get j))
        (LvlK.cst 0 (rebaseMap cf fd Q)) = some r' ∧
      ∀ j : Fin (L.map (·.a cf.σ)).length,
        r' (Fin.cast (by simp [mapRebase_length]) j) = r j * ((lookD fd j 1 : ℕ) : ℚ) := by
  have he := spanQS_ledger_mapRebase h hok hind Q
  cases h1 : spanQS (k := 0) (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j))
      (LvlK.cst 0 Q) with
  | none =>
    rw [h1] at he
    left
    refine ⟨rfl, ?_⟩
    cases h2 : spanQS (k := 0) (fun j : Fin ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length =>
        LvlK.cst 0 (((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).get j))
        (LvlK.cst 0 (rebaseMap cf fd Q)) with
    | none => rfl
    | some r' => rw [h2] at he; cases he
  | some r =>
    rw [h1] at he
    right
    cases h2 : spanQS (k := 0) (fun j : Fin ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length =>
        LvlK.cst 0 (((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).get j))
        (LvlK.cst 0 (rebaseMap cf fd Q)) with
    | none => rw [h2] at he; cases he
    | some r' =>
      rw [h2] at he
      simp only [Option.map_some, Option.some.injEq] at he
      exact ⟨r, r', rfl, rfl, fun j => ofFn_eq_cast (by simp [mapRebase_length]) r' _ he j⟩

end Pointwise

/-! ## The generator rule and `solveZ` after the re-basing -/

section Rule

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem lookD_log_one {φ : K → K} {σ : List K} {fd : List (ℕ × ℕ)} {L : List (LedgerE K)}
    (hok : RebaseOK φ σ fd L) {j : ℕ} (hj : isLogAt L j = true) : lookD fd j 1 = 1 := by
  unfold isLogAt at hj
  cases he : L[j]? with
  | none => rw [he] at hj; cases hj
  | some e =>
    rw [he] at hj
    cases e with
    | logK i c bb ab => exact (hok j _ he).2.2 i c bb ab rfl
    | expK _ _ => cases hj

theorem den_mul_nat (r : ℚ) (d : ℕ) (hr : r.den = 1) : (r * d).den = 1 := by
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, r = z := ⟨r.num, ((Rat.den_eq_one_iff r).mp hr).symm⟩
  rw [show ((z : ℚ) * (d : ℚ)) = ((z * d : ℤ) : ℚ) by push_cast; ring]
  exact Rat.den_intCast _

theorem num_mul_nat (r : ℚ) (d : ℕ) (hr : r.den = 1) : (r * d).num = r.num * d := by
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, r = z := ⟨r.num, ((Rat.den_eq_one_iff r).mp hr).symm⟩
  rw [show ((z : ℚ) * (d : ℚ)) = ((z * d : ℤ) : ℚ) by push_cast; ring, Rat.num_intCast,
    Rat.num_intCast]

/-- **The generator rule keeps not re-basing after a re-basing.** -/
theorem genERebase_mapRebase {cf : BCfg K₀ K} (h : RebaseLawful cf) {fd : List (ℕ × ℕ)}
    {L : List (LedgerE K)} (hok : RebaseOK (rebaseMap cf fd) cf.σ fd L)
    (hind : QIndep (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j)))
    (epos : List ℕ) {Q : K} (hn : genERebase cf.σ L epos Q = none) :
    genERebase cf.σ (LedgerE.mapRebase (rebaseMap cf fd) fd L) epos (rebaseMap cf fd Q) = none := by
  unfold genERebase at hn ⊢
  dsimp only at hn ⊢
  rcases ledger_coords_mapRebase h hok hind Q with ⟨h1, h2⟩ | ⟨r, r', h1, h2, hrr⟩
  · rw [h2]
  · rw [h1] at hn
    rw [h2]
    try simp only at hn ⊢
    split_ifs at hn with hc
    split_ifs with hc'
    · exfalso
      obtain ⟨hne', hnl'⟩ := hc'
      by_cases hall : ∀ j, (r j).den = 1
      · apply hne'
        rw [List.filter_eq_nil_iff]
        intro j' _
        have := hrr (Fin.cast (by simp [mapRebase_length]) j')
        simp only [Fin.cast_cast, Fin.cast_eq_self] at this
        simp only [decide_eq_true_eq, not_not]
        rw [this]; exact den_mul_nat _ _ (hall _)
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        apply hc
        refine ⟨List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩), ?_⟩
        simp only [Bool.not_eq_true', List.any_eq_false] at hnl' ⊢
        intro i hi
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
        have hiL : (i : ℕ) < L.length := by simpa using i.2
        by_contra hlog
        have hlog' : isLogAt L i = true := by simpa using hlog
        have hD := lookD_log_one hok hlog'
        apply hnl' (Fin.cast (by simp [mapRebase_length]) i)
        · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          rw [hrr i, hD, Nat.cast_one, mul_one]; exact hi
        · simp only [Fin.val_cast]; rw [isLogAt_mapRebase]; exact hlog'
    · rfl

/-- **`solveZ` after a re-basing** (where the generator rule does not re-base): the old solution,
scaled. -/
theorem solveZ_mapRebase {cf : BCfg K₀ K} (h : RebaseLawful cf) {fd : List (ℕ × ℕ)}
    {L : List (LedgerE K)} (hok : RebaseOK (rebaseMap cf fd) cf.σ fd L)
    (hind : QIndep (fun j : Fin (L.map (·.a cf.σ)).length => LvlK.cst 0 ((L.map (·.a cf.σ)).get j)))
    (epos : List ℕ) {Q : K} (hn : genERebase cf.σ L epos Q = none) :
    solveZ cf.σ (LedgerE.mapRebase (rebaseMap cf fd) fd L) (rebaseMap cf fd Q) =
      (solveZ cf.σ L Q).map (scaleV fd) := by
  unfold genERebase at hn
  unfold solveZ
  dsimp only at hn ⊢
  rcases ledger_coords_mapRebase h hok hind Q with ⟨h1, h2⟩ | ⟨r, r', h1, h2, hrr⟩
  · rw [h1, h2]; rfl
  · rw [h1] at hn ⊢
    rw [h2]
    try simp only at hn ⊢
    have hlen : ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length =
        (L.map (·.a cf.σ)).length := by simp [mapRebase_length]
    have hrr' : ∀ j' : Fin ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length,
        r' j' = r (Fin.cast hlen j') * ((lookD fd j' 1 : ℕ) : ℚ) := by
      intro j'
      have := hrr (Fin.cast hlen j')
      simpa using this
    by_cases hall : (List.finRange (L.map (·.a cf.σ)).length).all (fun j => (r j).den == 1) = true
    · have hall' : ∀ j, (r j).den = 1 := by
        intro j; have := List.all_eq_true.mp hall j (List.mem_finRange j); simpa using this
      have hall2 : (List.finRange ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length).all
          (fun j => (r' j).den == 1) = true := by
        rw [List.all_eq_true]; intro j' _
        rw [hrr']; simpa using den_mul_nat _ _ (hall' _)
      rw [if_pos hall, if_pos hall2]
      simp only [Option.map_some, Option.some.injEq]
      apply List.ext_getElem (by simp [scaleV_length, hlen])
      intro i h1' h2'
      simp only [List.getElem_map, List.getElem_finRange, scaleV, List.getElem_zipIdx, zero_add]
      rw [hrr', num_mul_nat _ _ (hall' _)]
      rfl
    · rw [if_neg hall]
      have hnot : ∃ j, (r j).den ≠ 1 := by
        by_contra hc; push Not at hc
        exact hall (List.all_eq_true.mpr fun j _ => by simpa using hc j)
      -- the generator rule did not re-base: a fractional coordinate is on a log entry
      split_ifs at hn with hc
      have hlogj : ∃ j, (r j).den ≠ 1 ∧ isLogAt L j = true := by
        by_contra hno
        push Not at hno
        apply hc
        obtain ⟨j0, hj0⟩ := hnot
        refine ⟨List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j0, by simpa using hj0⟩), ?_⟩
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro i hi
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
        simpa using hno i hi
      obtain ⟨j, hj, hjl⟩ := hlogj
      have hD := lookD_log_one hok hjl
      have hn2 : ¬ (List.finRange ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length).all
          (fun j => (r' j).den == 1) = true := by
        intro ha
        have := List.all_eq_true.mp ha (Fin.cast hlen.symm j) (List.mem_finRange _)
        rw [hrr'] at this
        simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast, hD, Nat.cast_one, mul_one,
          beq_iff_eq] at this
        exact hj this
      rw [if_neg hn2]; rfl

end Rule

end Risch.TB

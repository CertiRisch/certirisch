import Risch.Spec.Tower.P11bLevel

/-!
# The integrator's transcendental core (S1), M3: `p11bLevel`'s fields at a step

The per-class fields of `p11bLevel` at a tower step, composed from the trees' refinement lemmas and
P11b's model-generic body specs (`stepLogW_sound`, `stepExpR_sound`, `liFromParam_spec`,
`rdeFromParam_spec`, `paramPrimX_spec'`, `paramExpX_spec`, `paramExpLI_spec`).

**The method (`fillG`):** a correct strategy σ admissible on a tree's path is replaced by one that
agrees with σ on that path and whose callbacks meet the bodies' specs at EVERY argument: σ's answers
where a predicate `G` holds, a true answer (`levelClass_okComplete`) where σ passes a question that
is not pessimistic, and nothing where `G` fails. With `G := CoeffGood` (ℚ-log `prde`/`ld`
coefficients) the `prde`/`ld` answers mean what the bodies' specs ask (`LOk`'s conditional
meanings); the trees ask only such questions (amendment B's obligation 3, path form), so the two
strategies agree on the path.

ADR 0036 (signed off by the lead 2026-11-16), M3; amendments B (§13) and C (§14).
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde Risch.QLog
open CompPoly (CPolynomial)
open scoped Differential

universe u

/-! ## The filled strategy -/

section Fill

variable {n : ℕ} (T : Tower n) (G : LQ n → Prop)

open Classical in
/-- A true answer to a `G`-question that is not pessimistic, on a regular tower; nothing otherwise. -/
noncomputable def fillOk (q : LQ n) : Option ((levelClass.{u} T).A q) :=
  if h : IsRegularTower T ∧ ¬ LPess.{u} T q ∧ G q then
    some (Classical.choose (levelClass_okComplete.{u} T h.1 q))
  else none

open Classical in
/-- σ's answers on `G`-questions, `fillOk` where σ passes, nothing off `G`. -/
noncomputable def fillG (σ : Strategy (levelClass.{u} T)) : Strategy (levelClass.{u} T) :=
  fun q => if G q then (match σ q with
    | some a => some a
    | none => fillOk.{u} T G q) else none

variable {T G} {σ : Strategy (levelClass.{u} T)}

/-- The filled strategy's answers are true and on `G`-questions. -/
theorem fillG_some (hσ : Correct σ) {q : LQ n} {a : (levelClass.{u} T).A q}
    (h : fillG.{u} T G σ q = some a) : LOk.{u} T q a ∧ G q := by
  unfold fillG at h
  split_ifs at h with hG
  refine ⟨?_, hG⟩
  cases hs : σ q with
  | some b => rw [hs] at h; cases h; exact hσ _ _ hs
  | none =>
    rw [hs] at h
    unfold fillOk at h
    split_ifs at h with hh
    cases h
    exact Classical.choose_spec (levelClass_okComplete.{u} T hh.1 q)

/-- Where the filled strategy passes a `G`-question on a regular tower, it is pessimistic. -/
theorem fillG_none (hreg : IsRegularTower T) {q : LQ n} (hG : G q)
    (h : fillG.{u} T G σ q = none) : LPess.{u} T q := by
  unfold fillG at h
  rw [ite_eq_left hG] at h
  cases hs : σ q with
  | some b => rw [hs] at h; cases h
  | none =>
    rw [hs] at h
    unfold fillOk at h
    by_contra hp
    rw [dite_eq_left ⟨hreg, hp, hG⟩] at h
    cases h

/-- **On a path of `G`-questions where σ is admissible, filling changes nothing.** -/
theorem eval_fillG {R : Type} (p : Prog (levelClass.{u} T) R) (hadm : AdmissibleOn σ (p.path σ))
    (hG : ∀ q ∈ p.path σ, G q) : p.eval σ = p.eval (fillG.{u} T G σ) :=
  (Prog.eval_path_congr σ _ p fun q hq => by
    unfold fillG
    rw [ite_eq_left (hG q hq)]
    cases h : σ q with
    | some a => rfl
    | none =>
      simp only
      unfold fillOk
      rw [dite_eq_right (fun hh => hh.2.1 (hadm q hq h))]).1

end Fill

/-! ## The callbacks built from the filled strategy meet the bodies' specs -/

section Specs

variable {n : ℕ} {T : Tower n} {G : LQ n → Prop} {σ : Strategy (levelClass.{u} T)}
variable (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

theorem liSpec_fillG (hσ : Correct σ) (hreg : IsRegularTower T) (hG : ∀ α η, G (.li α η)) :
    LiSpec T C (liOf (Q := PLDQ T) T (fillG.{u} T G σ)) := by
  intro α η
  unfold liOf
  cases h : fillG.{u} T G σ (LQ.li α η) with
  | none => intro _; exact fillG_none hreg (hG α η) h C
  | some a =>
    obtain ⟨ha, -⟩ := fillG_some hσ h
    rcases a with _ | ⟨b, c⟩
    · intro _; exact ha C
    · exact ha

theorem ldSpec_fillG (hσ : Correct σ) (hreg : IsRegularTower T)
    (hG : ∀ α, G (.ld α) → letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm α) :
    LdSpec T (ldOf (Q := PLDQ T) T (fillG.{u} T G σ)) := by
  intro α
  unfold ldOf
  cases h : fillG.{u} T G σ (LQ.ld α) with
  | none => trivial
  | some a =>
    obtain ⟨ha, hg⟩ := fillG_some hσ h
    rcases a with _ | (z | _)
    · trivial
    · exact ha
    · intro _; exact ha hreg (hG α hg)

theorem belowSpec_fillG (hσ : Correct σ) (hreg : IsRegularTower T)
    (hG : ∀ g M rhs, G (.prde g M rhs) → letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm g) :
    BelowSpec T C (belowOf (Q := PLDQ T) T (fillG.{u} T G σ)) := by
  intro g M rhs a qs h
  unfold belowOf at h
  cases hf : fillG.{u} T G σ (LQ.prde g M rhs) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    rcases x with _ | a'
    · cases h
    · simp only [prdeRet, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hok, hg⟩ := fillG_some hσ hf
      obtain ⟨a'', he, hm⟩ := hok hreg (hG g M rhs hg)
      cases he
      exact ⟨(hm C).1, fun _ => (hm C).2⟩

theorem downOf_fillG (hσ : Correct σ) (hreg : IsRegularTower T) (hG : ∀ a, G (.int a)) :
    (∀ a, downOf T (fillG.{u} T G σ) a = .no → letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)) ∧
    ∀ a qs, downOf T (fillG.{u} T G σ) a ≠ .undecided qs := by
  refine ⟨fun a h => ?_, fun a qs h => ?_⟩
  · unfold downOf at h
    cases hf : fillG.{u} T G σ (LQ.int a) with
    | none => exact fillG_none hreg (hG a) hf C
    | some x =>
      obtain ⟨hx, -⟩ := fillG_some hσ hf
      rw [hf] at h
      rcases x with _ | c
      · exact hx C
      · simp [intRet] at h
  · unfold downOf at h
    cases hf : fillG.{u} T G σ (LQ.int a) <;> rw [hf] at h
    · simp [intRet] at h
    · rename_i x; rcases x with _ | c <;> simp [intRet] at h

/-- The leaf oracle built from the filled strategy is correct at `T` (an answer is true; a passed
leaf is `undecided`), and `combFam` is correct elsewhere. -/
theorem oracleCorrectAll_fillG (hσ : Correct σ) :
    OracleCorrectAll (orcAt T (pldOf T (fillG.{u} T G σ))) := by
  intro j T₀ hreg₀ η α hη
  beta_reduce
  by_cases hj : j = n
  · subst hj
    by_cases hT : T₀ = T
    · subst hT
      rw [orcAt_self]
      unfold pldOf
      cases hf : fillG.{u} T₀ G σ (LQ.pld η α) with
      | none => trivial
      | some a =>
        obtain ⟨ha, -⟩ := fillG_some hσ hf
        cases a with
        | yes m z => exact ha
        | no => exact ha hreg₀ hη
        | undecided => trivial
    · have e : orcAt T (pldOf T (fillG.{u} T G σ)) T₀ η α = combFam T₀ η α := by
        simp [orcAt, hT]
      rw [e]; exact combFam_correct T₀ hreg₀ η α hη
  · have e : orcAt T (pldOf T (fillG.{u} T G σ)) T₀ η α = combFam T₀ η α := by
      simp [orcAt, hj]
    rw [e]; exact combFam_correct T₀ hreg₀ η α hη

end Specs

/-! ## Small facts about the trees -/

section Paths

variable {P : Problems} {σ : Strategy P}

theorem adm_bind {R S : Type} {p : Prog P R} {f : R → Prog P S}
    (h : AdmissibleOn σ ((p.bind f).path σ)) : AdmissibleOn σ (p.path σ) :=
  fun q hq => h q (by rw [Prog.path_bind]; exact List.mem_append_left _ hq)

theorem eval_bind_eq {R S : Type} {p : Prog P R} {f : R → Prog P S} {s : S}
    (h : (p.bind f).eval σ = s) : (f (p.eval σ)).eval σ = s :=
  (Prog.eval_bind σ p f).symm.trans h

theorem mem_path_bind {R S : Type} {p : Prog P R} {f : R → Prog P S} {q : P.Q}
    (h : q ∈ (p.bind f).path σ) : q ∈ p.path σ ∨ q ∈ (f (p.eval σ)).path σ := by
  rw [Prog.path_bind] at h; exact List.mem_append.mp h

end Paths

theorem intOut_no {n : ℕ} {T : Tower n} {a : Lvl n} {r : RunResU T}
    (h : intOut (a := a) r = .no) : r = .no := by
  cases r <;> simp_all [intOut]

theorem rdeOut_no {n : ℕ} {T : Tower n} {r : RdeOutX T} (h : rdeOut r = .no) : r = .no := by
  cases r <;> simp_all [rdeOut]

theorem liOut_no {n : ℕ} {Q : Type} {r : Option (LIAnswer (Lvl n) × List Q)}
    (h : liOut r = .no) : r = some (.no, []) := by
  rcases r with _ | ⟨_ | _ | _, _ | _⟩ <;> simp_all [liOut]

/-- A regular exp step has `Db₀ ≠ 0` (else `t` would be a new constant: `1·Db₀ = 0 = 1′/1`). -/
theorem D_b0_ne_zero {n : ℕ} (T : Tower n) {b0 : Lvl n} (hreg : IsRegularTower (T.snoc (.exp b0))) :
    T.D b0 ≠ 0 := by
  intro h
  let _ : Differential (Lvl n) := ⟨T.D⟩
  exact not_isRegularTower_snoc_exp (b := b0) ⟨1, 1, one_ne_zero, one_ne_zero, by
    show ((1 : ℤ) : Lvl n) * T.D b0 = Differential.logDeriv (1 : Lvl n)
    simp [h, Differential.logDeriv]⟩ hreg

theorem qlog_zero {n : ℕ} (T : Tower n) :
    letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm (0 : Lvl n) := by
  have := rdeCoeff_qlog T 0 []
  simpa [rdeCoeff] using this

/-! ## `step_exact` (hence `step_sound`): a `.no` is the every-model negative -/

section Exact

variable {n : ℕ} (T : Tower n) {σ : Strategy (levelClass.{u} T)}

theorem stepImpl_int_exact (s : Step n) (hreg : IsRegularTower (T.snoc s)) (hσ : Correct σ)
    (a : Lvl (n + 1)) (hadm : AdmissibleOn σ ((stepImpl.{u} T s (.int a)).path σ))
    (hno : (stepImpl.{u} T s (.int a)).eval σ = .no) : LPess.{u} (T.snoc s) (.int a) := by
  classical
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  let G : LQ n → Prop := fun _ => True
  cases s with
  | log u hu =>
    by_cases hL : T.isLogB = true
    · have e : stepImpl.{u} T (.log u hu) (.int a) = .ret (libOut (T.snoc (.log u hu)) (.int a)) := by
        simp [stepImpl, hL]
      rw [e] at hno
      exact libOut_no _ hreg _ hno
    · have e : stepImpl.{u} T (.log u hu) (.int a) =
          (stepLogWProg T u hu (fun {_} => askLiT T) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by
        simp [stepImpl, hL]; rfl
      rw [e] at hadm hno
      rw [eval_fillG (G := G) _ hadm (fun _ _ => trivial)] at hno
      replace hno := eval_bind_eq hno
      rw [stepLogWProg_eval (σ := fillG.{u} T G σ) T u hu (fun {_} => askLiT T) (fun {_} => askIntT T)
          (li := liOf T (fillG.{u} T G σ)) (down := downOf T (fillG.{u} T G σ))
          (fun _ _ _ => rfl) (fun _ _ => rfl)] at hno
      intro C _ _ _
      have hd := downOf_fillG C hσ hreg' (G := G) (fun _ => trivial)
      refine (stepLogW_sound T u hu C hreg _ (fun α qs h hqs => ?_) _ hd.1
        (fun b qs h => absurd h (hd.2 b qs)) a).1 (intOut_no hno)
      have := liSpec_fillG C hσ hreg' (G := G) (fun _ _ => trivial) α (T.D u / u)
      rw [h] at this
      exact this hqs
  | exp b0 =>
    by_cases hb : (T.snoc (.exp b0)).isLogBelowExpB = true
    · have e : stepImpl.{u} T (.exp b0) (.int a) =
          (stepExpRProg T b0 (fun {_} => askRdeET.{u} T b0) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by
        simp [stepImpl, hb]; rfl
      rw [e] at hadm hno
      replace hadm := adm_bind hadm
      replace hno := eval_bind_eq hno
      have hT : T.IsLogBelowExp := (isLogBelowExpB_iff _).mp hb
      intro C _ _ _
      exact (stepExpUProg_sound b0 hT hreg hσ a hadm C).1 (intOut_no hno)
    · have e : stepImpl.{u} T (.exp b0) (.int a) =
          (stepExpRProg T b0 (fun {_} => askRdeT T b0) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by
        simp [stepImpl, hb]; rfl
      have hD := D_b0_ne_zero T hreg
      rw [e] at hadm hno
      rw [eval_fillG (G := G) _ hadm (fun _ _ => trivial)] at hno
      replace hno := eval_bind_eq hno
      rw [stepExpRProg_eval (σ := fillG.{u} T G σ) T b0 (fun {_} => askRdeT T b0)
          (fun {_} => askIntT T) (rde := rdeOfExp T (fillG.{u} T G σ) b0)
          (down := downOf T (fillG.{u} T G σ))
          (fun i g' k => by
            simp only [askRdeT, rdeOfExp, Prog.eval]
            rw [mul_div_assoc, div_self hD, mul_one]) (fun _ _ => rfl)] at hno
      let rde'' : Lvl n → Lvl n → RdeOutX T := fun g g' =>
        if ∃ i : ℤ, g = (i : Lvl n) * T.D b0 then rdeOfExp T (fillG.{u} T G σ) b0 g g' else .err
      rw [stepExpR_congr b0 _ rde'' (fun i g' => by simp only [rde'']; rw [ite_eq_left ⟨i, rfl⟩])] at hno
      intro C _ _ _
      have hd := downOf_fillG C hσ hreg' (G := G) (fun _ => trivial)
      refine (P11b.stepExpR_sound T b0 C hreg rde'' (fun g g' h => ?_) (fun g g' qs h => ?_) _ hd.1
        (fun b qs h => absurd h (hd.2 b qs)) a).1 (intOut_no hno)
      · simp only [rde''] at h
        split_ifs at h with hg
        obtain ⟨i, rfl⟩ := hg
        have hc : rdeCoeff T ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] = (i : Lvl n) * T.D b0 := by
          rw [mul_div_assoc, div_self hD, mul_one]
          simp only [rdeCoeff, List.map_nil, List.sum_nil, add_zero]
          rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
        unfold rdeOfExp at h
        have hp : LPess.{u} T (.rde ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] g') := by
          cases hf : fillG.{u} T G σ (LQ.rde ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] g') with
          | none => exact fillG_none hreg' trivial hf
          | some x =>
            rw [hf] at h
            obtain ⟨hx, -⟩ := fillG_some hσ hf
            rcases x with _ | y
            · exact hx
            · simp [rdeRet] at h
        have := hp C
        rwa [hc] at this
      · simp only [rde''] at h
        split_ifs at h
        · have hne : ∀ o : Option (Option (Lvl n)), rdeRet T o ≠ .undecided qs := by
            intro o; rcases o with _ | _ | y <;> simp [rdeRet]
          exact (hne _ h).elim

end Exact

section Exact2

variable {n : ℕ} (T : Tower n) {σ : Strategy (levelClass.{u} T)}

theorem coeffGood_ld {α : Lvl n} (h : CoeffGood T (.ld α)) :
    letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm α := h

theorem coeffGood_prde {g : Lvl n} {M : ℕ} {rhs : Fin M → Lvl n} (h : CoeffGood T (.prde g M rhs)) :
    letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm g := h

/-- The parametric RDE driver at a step, with the filled strategy's callbacks, meets `BelowSpec`. -/
noncomputable def paramB (σ' : Strategy (levelClass.{u} T)) : (s : Step n) → BelowP (T.snoc s)
  | .log u hu => fun f _ g =>
    letI : Differential (Lvl n) := ⟨T.D⟩
    liftAns T (.log u hu) (paramPrimX (T.D u / u) (liOf T σ') (ldOf T σ') (belowOf T σ') (ofL f)
      (fun i => ofL (g i)))
  | .exp b0 => fun f _ g => paramExpX (orcAt T (pldOf T σ')) T b0 (belowOf T σ') f g

theorem paramT_eval (σ' : Strategy (levelClass.{u} T)) (s : Step n) (f : Lvl (n + 1)) (M : ℕ)
    (g : Fin M → Lvl (n + 1)) : (paramT.{u} T s f M g).eval σ' = paramB T σ' s f M g := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases s with
  | log u hu =>
    simp only [paramT, paramB]
    rw [Prog.eval_bind, paramPrimXProg_eval (fun {_} => askPrde T) (fun {_} => askLiT T)
      (fun {_} => askLdT T) (li := liOf T σ') (ld := ldOf T σ') (askPrde_asksBelow T σ')
      (fun _ _ _ => rfl) (fun _ _ => rfl)]
    rfl
  | exp b0 =>
    simp only [paramT, paramB]
    refine (paramExpXProg_eval T b0 (fun {_} => askPldT T) (fun {_} => askPrde T)
      (askPldT_asksPld T σ') (askPrde_asksBelow T σ') f g).trans ?_
    rw [paramExpX_eq, orcAt_self]

theorem paramB_spec (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (s : Step n)
    (hreg : IsRegularTower (T.snoc s)) (hσ : Correct σ) :
    BelowSpec (T.snoc s) C (paramB T (fillG.{u} T (CoeffGood T) σ) s) := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  have hb := belowSpec_fillG C hσ hreg' (G := CoeffGood T) (fun _ _ _ h => coeffGood_prde T h)
  cases s with
  | log u hu =>
    exact paramPrimX_spec' T u hu C hreg _ (liSpec_fillG C hσ hreg' (fun _ _ => trivial)) _
      (ldSpec_fillG hσ hreg' (fun _ h => coeffGood_ld T h)) _ hb
  | exp b0 => exact paramExpX_spec T b0 C _ (oracleCorrectAll_fillG hσ) hreg _ hb

/-- The paths of the `prde`-asking trees at a step stay among `CoeffGood` questions. -/
theorem paramT_good (s : Step n) (hreg : IsRegularTower (T.snoc s)) (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc s).D⟩; IsQLogForm f) {M : ℕ}
    (g : Fin M → Lvl (n + 1)) : ∀ q ∈ (paramT.{u} T s f M g).path σ, CoeffGood T q := by
  cases s with
  | log u hu =>
    intro q hq
    simp only [paramT] at hq
    rcases mem_path_bind hq with hq | hq
    · exact paramPrimXProg_qlog_coeff T u hu hreg f hf g σ q hq
    · cases hq
  | exp b0 => exact paramExpXProg_qlog_coeff T b0 hreg f hf g σ

theorem stepImpl_rde_exact (s : Step n) (hreg : IsRegularTower (T.snoc s)) (hσ : Correct σ)
    (c : Lvl (n + 1)) (hs : List (ℚ × Lvl (n + 1))) (g' : Lvl (n + 1))
    (hadm : AdmissibleOn σ ((stepImpl.{u} T s (.rde c hs g')).path σ))
    (hno : (stepImpl.{u} T s (.rde c hs g')).eval σ = .no) :
    LPess.{u} (T.snoc s) (.rde c hs g') := by
  have e : stepImpl.{u} T s (.rde c hs g') =
      (rdeFromParamProg (paramT.{u} T s) (rdeCoeff (T.snoc s) c hs) g').bind
        fun r => .ret (rdeOut r) := by
    cases s <;> rfl
  rw [e] at hadm hno
  have hG : ∀ q ∈ ((rdeFromParamProg (paramT.{u} T s) (rdeCoeff (T.snoc s) c hs) g').bind
      fun r => Prog.ret (rdeOut (T := T.snoc s) r)).path σ, CoeffGood T q := by
    intro q hq
    rcases mem_path_bind hq with hq | hq
    · rcases mem_path_bind hq with hq | hq
      · exact paramT_good T s hreg _ (rdeCoeff_qlog _ c hs) _ q hq
      · cases hq
    · cases hq
  rw [eval_fillG (G := CoeffGood T) _ hadm hG] at hno
  replace hno := rdeOut_no (eval_bind_eq hno)
  rw [rdeFromParamProg_eval (paramT.{u} T s) (paramB T (fillG.{u} T (CoeffGood T) σ) s)
    (paramT_eval T _ s)] at hno
  intro C _ _ _
  have hsp := rdeFromParam_spec (T.snoc s) hreg C _ (paramB_spec T C s hreg hσ)
    (rdeCoeff (T.snoc s) c hs) g'
  rw [hno] at hsp
  exact hsp

theorem stepImpl_li_exact (s : Step n) (hreg : IsRegularTower (T.snoc s)) (hσ : Correct σ)
    (α η : Lvl (n + 1)) (hadm : AdmissibleOn σ ((stepImpl.{u} T s (.li α η)).path σ))
    (hno : (stepImpl.{u} T s (.li α η)).eval σ = .no) : LPess.{u} (T.snoc s) (.li α η) := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases s with
  | log u hu =>
    by_cases hL : T.isLogB = true
    · have e : stepImpl.{u} T (.log u hu) (.li α η) = .ret (libOut (T.snoc (.log u hu)) (.li α η)) := by
        simp [stepImpl, hL]
      rw [e] at hno
      exact libOut_no _ hreg _ hno
    · have e : stepImpl.{u} T (.log u hu) (.li α η) =
          (liFromParamProg (paramT.{u} T (.log u hu) 0 2 ![α, -η])).bind fun r => .ret (liOut r) := by
        simp [stepImpl, hL]; rfl
      rw [e] at hadm hno
      have hG : ∀ q ∈ ((liFromParamProg (paramT.{u} T (.log u hu) 0 2 ![α, -η])).bind
          fun r => Prog.ret (liOut r)).path σ, CoeffGood T q := by
        intro q hq
        rcases mem_path_bind hq with hq | hq
        · rcases mem_path_bind hq with hq | hq
          · exact paramT_good T (.log u hu) hreg 0 (qlog_zero _) _ q hq
          · cases hq
        · cases hq
      rw [eval_fillG (G := CoeffGood T) _ hadm hG] at hno
      replace hno := liOut_no (eval_bind_eq hno)
      rw [liFromParamProg_eval, paramT_eval] at hno
      intro C _ _ _
      have hsp := liFromParam_spec (T.snoc (.log u hu)) C _
        (paramB_spec T C (.log u hu) hreg hσ) α η
      rw [show paramB T (fillG.{u} T (CoeffGood T) σ) (.log u hu) 0 2 ![α, -η] =
        paramB T (fillG.{u} T (CoeffGood T) σ) (.log u hu) 0 2 ![α, -η] from rfl, hno] at hsp
      exact hsp (fun q hq => by cases hq)
  | exp b0 =>
    let g2 : Fin 2 → Frac (Lvl n) := ![ofL α, -ofL η]
    have e : stepImpl.{u} T (.exp b0) (.li α η) =
        (liFromParamProg ((coreGProg (Q := PLDQ T) (fun {_} => askPrde T) .exp (T.D b0) 0 g2
          (liReduceExp (T.D b0) g2)).bind fun r =>
          .ret (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) r))).bind
        fun r => .ret (liOut r) := rfl
    rw [e] at hadm hno
    have hcg := coreGProg_good (Good := CoeffGood T) (σ := σ) (fun {_} => askPrde T)
      (askPrde_good (Q := PLDQ T) T σ) .exp (T.D b0) 0 g2 (liReduceExp (T.D b0) g2)
      (liReduceExp_ratio T b0 g2) (fun c hc j => qlog_const_exp T b0 hreg c hc j)
    have hG : ∀ q ∈ ((liFromParamProg ((coreGProg (Q := PLDQ T) (fun {_} => askPrde T) .exp
        (T.D b0) 0 g2 (liReduceExp (T.D b0) g2)).bind fun r =>
          Prog.ret (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) r))).bind
        fun r => Prog.ret (liOut r)).path σ, CoeffGood T q := by
      intro q hq
      rcases mem_path_bind hq with hq | hq
      · rcases mem_path_bind hq with hq | hq
        · rcases mem_path_bind hq with hq | hq
          · exact hcg q hq
          · cases hq
        · cases hq
      · cases hq
    rw [eval_fillG (G := CoeffGood T) _ hadm hG] at hno
    replace hno := liOut_no (eval_bind_eq hno)
    rw [liFromParamProg_eval, Prog.eval_bind,
      coreGProg_eval _ (askPrde_asksBelow T (fillG.{u} T (CoeffGood T) σ))] at hno
    intro C _ _ _
    have hb := belowSpec_fillG C hσ hreg' (G := CoeffGood T) (fun _ _ _ h => coeffGood_prde T h)
    have hsp := liFromParam_spec (T.snoc (.exp b0)) C _ (paramExpLI_spec T b0 C hreg _ hb) α η
    have hg : (fun i => ofL (![α, -η] i)) = g2 := by funext i; fin_cases i <;> rfl
    simp only [↓reduceIte, hg] at hsp
    have hno' : liFromParam (n := n + 1)
        ((paramExpLI (T.D b0) (belowOf T (fillG.{u} T (CoeffGood T) σ)) g2).map
        (fun r => ((r.1 : ParamRdeAns (Lvl (n + 1)) 2), r.2.map (PLDQ.lift (.exp b0))))) =
        some (.no, []) := hno
    rw [hno'] at hsp
    exact hsp (fun q hq => by cases hq)

theorem prdeOut_ne_no {Q : Type} {M : ℕ} (r : Option (ParamRdeAns (Lvl n) M × List Q)) :
    prdeOut r ≠ .no := by
  rcases r with _ | ⟨a, _ | _⟩ <;> simp [prdeOut]

theorem ldOut_ne_no {Q : Type} (r : Option (LogDerivAns (Lvl n) × List Q)) : ldOut r ≠ .no := by
  rcases r with _ | ⟨a, _ | _⟩ <;> simp [ldOut]

/-- **`step_exact`** (and so `step_sound`): at a regular step, under every correct strategy
admissible on its path, an implementation's `.no` is the every-model negative. -/
theorem stepImpl_exact (s : Step n) (hreg : IsRegularTower (T.snoc s)) :
    ImplExact (stepImpl.{u} T s) := by
  intro q σ hσ hadm hno
  cases q with
  | int a => exact stepImpl_int_exact T s hreg hσ a hadm hno
  | li α η => exact stepImpl_li_exact T s hreg hσ α η hadm hno
  | rde c hs g' => exact stepImpl_rde_exact T s hreg hσ c hs g' hadm hno
  | pld η α => rw [stepImpl_pld_open] at hno; cases hno
  | prde g M rhs =>
    have e : stepImpl.{u} T s (.prde g M rhs) = (paramT.{u} T s g M rhs).bind
        fun r => .ret (prdeOut r) := by cases s <;> rfl
    rw [e] at hno
    exact absurd (eval_bind_eq hno) (prdeOut_ne_no _)
  | ld α =>
    cases s with
    | log u hu =>
      have e : stepImpl.{u} T (.log u hu) (.ld α) = (ldLogProg T u hu (fun {_} => askLdT T) α).bind
          fun r => .ret (ldOut r) := rfl
      rw [e] at hno
      exact absurd (eval_bind_eq hno) (ldOut_ne_no _)
    | exp b0 =>
      have e : stepImpl.{u} T (.exp b0) (.ld α) = (ldExpProg T b0 (fun {_} => askPldT T) α).bind
          fun r => .ret (ldOut r) := rfl
      rw [e] at hno
      exact absurd (eval_bind_eq hno) (ldOut_ne_no _)
  | rdeE β γ => exact absurd hno (stepImpl_rdeE_dv_ne_no T s σ β γ).1
  | dv γ => exact absurd hno (stepImpl_rdeE_dv_ne_no T s σ γ γ).2

theorem stepImpl_sound (s : Step n) (hreg : IsRegularTower (T.snoc s)) :
    ImplSound (stepImpl.{u} T s) := (stepImpl_exact T s hreg).toSound

end Exact2

end Risch.S1

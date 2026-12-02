import Risch.Spec.Tower.P11bLevel
import Mathlib.Algebra.Field.ULift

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

theorem decisive_bind {R S : Type} {p : Prog P R} {f : R → Prog P S}
    (h : DecisiveOn σ (p.bind f)) : DecisiveOn σ p :=
  fun q hq => h q (by rw [Prog.path_bind]; exact List.mem_append_left _ hq)

theorem admissible_of_decisive {R : Type} {p : Prog P R} (h : DecisiveOn σ p) :
    AdmissibleOn σ (p.path σ) := fun q hq hn => absurd hn (h q hq)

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

/-! ## `step_decides`: under a checked strategy decisive on the tree, a checked answer or `.no` -/

section Decides

variable {n : ℕ} (T : Tower n) {σ : Strategy (levelClass.{u} T)}

theorem uncited_eq_some {X Q : Type} {x : Option (X × List Q)} {a : X} (h : uncited x = some a) :
    x = some (a, []) := by
  rcases x with _ | ⟨b, _ | ⟨q, l⟩⟩ <;> simp_all [uncited]

theorem rdeTail_nil {T' : Tower n} (a : ParamRdeAns (Lvl n) 1) :
    (∃ y, rdeTail (T := T') (some (a, [])) = .sol y) ∨ rdeTail (T := T') (some (a, [])) = .no := by
  unfold rdeTail; dsimp only; split <;> simp

theorem prdeLib_param {g : Lvl n} {M : ℕ} {rhs : Fin M → Lvl n} {a : ParamRdeAns (Lvl n) M}
    (h : prdeLib T g M rhs = some a) : (drvs combFam T).param g M rhs = some (a, []) := by
  unfold prdeLib at h
  split at h
  · rename_i a' ha; cases h; exact ha
  · cases h

/-- The library's parametric answers pass `ansCheckX` at every argument (on a regular tower). -/
theorem drvs_param_checked (hreg : IsRegularTower T) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∀ f M g a qs, (drvs combFam T).param f M g = some (a, qs) → ansCheckX f g a = true := by
  intro f M g a qs h
  obtain ⟨a', qs', h1, h2⟩ := param_checked combFam combFam_correct T hreg
    (fun f M g => drvs_param_ne_none combFam combFam_correct T hreg f g) f M g
  rw [h1] at h; cases h; exact h2

/-- **A step's `prde` tree under a checked σ decisive on it, at a ℚ-log coefficient**: it cites
nothing and its answer is `prdeLib`'s (obligation 1, `Invariance`). -/
theorem paramT_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (hσ : Checked σ)
    (f : Lvl (n + 1)) (hf : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc s).D⟩; IsQLogForm f)
    {M : ℕ} (g : Fin M → Lvl (n + 1)) (hd : DecisiveOn σ (paramT.{u} T s f M g)) :
    ∃ a, (paramT.{u} T s f M g).eval σ = some (a, []) ∧ prdeLib (T.snoc s) f M g = some a := by
  obtain ⟨a, ha, -⟩ := prdeLib_spec.{u} (T.snoc s) hreg f M g hf
  refine ⟨a, ?_, ha⟩
  cases s with
  | log u hu =>
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have h1 := paramPrimXProg_decides T u hu hreg σ hσ f g (decisive_bind hd)
    rw [ha] at h1
    exact (Prog.eval_bind σ _ _).trans (by rw [uncited_eq_some h1]; rfl)
  | exp b0 =>
    have h1 := paramExpXProg_decides T b0 hreg σ hσ f g hd
    rw [ha] at h1
    exact uncited_eq_some h1

theorem stepImpl_prde_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (g : Lvl (n + 1))
    (M : ℕ) (rhs : Fin M → Lvl (n + 1)) :
    StepDecidesQ.{u} T s (.prde g M rhs) (stepImpl.{u} T s (.prde g M rhs)) := by
  intro hq _ σ hσ hd
  have e : stepImpl.{u} T s (.prde g M rhs) = (paramT.{u} T s g M rhs).bind
      fun r => .ret (prdeOut r) := by cases s <;> rfl
  rw [e] at hd ⊢
  obtain ⟨a, he, ha⟩ := paramT_decides T s hreg hσ g hq rhs (decisive_bind hd)
  exact .inl ⟨some a, (Prog.eval_bind σ _ _).trans (by rw [he]; rfl),
    by simp [levelClass, LChk, ha]⟩

theorem stepImpl_rde_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (c : Lvl (n + 1))
    (hs : List (ℚ × Lvl (n + 1))) (g' : Lvl (n + 1)) :
    StepDecidesQ.{u} T s (.rde c hs g') (stepImpl.{u} T s (.rde c hs g')) := by
  intro _ _ σ hσ hd
  have e : stepImpl.{u} T s (.rde c hs g') =
      (rdeFromParamProg (paramT.{u} T s) (rdeCoeff (T.snoc s) c hs) g').bind
        fun r => .ret (rdeOut r) := by cases s <;> rfl
  rw [e] at hd ⊢
  obtain ⟨a, he, ha⟩ := paramT_decides T s hreg hσ _ (rdeCoeff_qlog _ c hs) ![g']
    (decisive_bind (p := paramT.{u} T s (rdeCoeff (T.snoc s) c hs) 1 ![g']) (decisive_bind hd))
  have hP := prdeLib_param (T.snoc s) ha
  have hval : (rdeFromParamProg (paramT.{u} T s) (rdeCoeff (T.snoc s) c hs) g').eval σ =
      rdeFromParam (drvs combFam (T.snoc s)).param (rdeCoeff (T.snoc s) c hs) g' := by
    rw [rdeFromParamProg, Prog.eval_bind, he, rdeFromParam_eq_tail, hP]; rfl
  cases hr : rdeFromParam (drvs combFam (T.snoc s)).param (rdeCoeff (T.snoc s) c hs) g' with
  | sol y =>
    refine .inl ⟨some y, (Prog.eval_bind σ _ _).trans (by rw [hval, hr]; rfl), ?_⟩
    have := rdeFromParam_sol _ (drvs_param_checked _ hreg) _ _ y hr
    simpa [levelClass, LChk] using this
  | no => exact .inr ((Prog.eval_bind σ _ _).trans (by rw [hval, hr]; rfl))
  | undecided qs =>
    rw [rdeFromParam_eq_tail, hP] at hr
    rcases rdeTail_nil a with ⟨y, h⟩ | h <;> rw [h] at hr <;> cases hr
  | err =>
    rw [rdeFromParam_eq_tail, hP] at hr
    rcases rdeTail_nil a with ⟨y, h⟩ | h <;> rw [h] at hr <;> cases hr

end Decides

section Decides2

variable {n : ℕ} (T : Tower n) {σ : Strategy (levelClass.{u} T)}

open Classical in
/-- σ's answers, and where σ passes: the library's `prde`/`ld` answers with their citations dropped
(total callbacks, for the drivers' totality lemmas). -/
noncomputable def fillD (σ : Strategy (levelClass.{u} T)) : Strategy (levelClass.{u} T) := fun q =>
  match σ q with
  | some a => some a
  | none => match q with
    | .prde g M rhs => ((drvs combFam T).param g M rhs).map fun r => some r.1
    | .ld α => (logDeriv3 combFam T α).map fun r => some r.1
    | _ => none

theorem eval_fillD {R : Type} (p : Prog (levelClass.{u} T) R) (hd : DecisiveOn σ p) :
    p.eval σ = p.eval (fillD.{u} T σ) :=
  (Prog.eval_path_congr σ _ p fun q hq => by
    unfold fillD
    cases h : σ q with
    | none => exact absurd h (hd q hq)
    | some a => rfl).1

theorem belowOf_fillD (hσ : Checked σ) (hreg : IsRegularTower T) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∀ b' M rhs, ∃ a qs, belowOf (Q := PLDQ T) T (fillD.{u} T σ) b' M rhs = some (a, qs) ∧
      ansCheckX b' rhs a = true := by
  intro b' M rhs
  unfold belowOf fillD
  cases h : σ (LQ.prde b' M rhs) with
  | some x =>
    have hc := hσ _ _ h
    rcases x with _ | a
    · simp [levelClass, LChk] at hc
    · have ha : prdeLib T b' M rhs = some a :=
        (by simpa [levelClass, LChk] using hc : some a = prdeLib T b' M rhs).symm
      exact ⟨a, [], rfl, drvs_param_checked T hreg _ _ _ _ _ (prdeLib_param T ha)⟩
  | none =>
    obtain ⟨⟨a, qs⟩, hp⟩ := Option.ne_none_iff_exists'.mp
      (drvs_param_ne_none combFam combFam_correct T hreg b' rhs)
    refine ⟨a, [], ?_, drvs_param_checked T hreg _ _ _ _ _ hp⟩
    show prdeRet (((drvs combFam T).param b' M rhs).map fun r => some r.1) = _
    rw [hp]; rfl

theorem ldOf_fillD (hσ : Checked σ) (hreg : IsRegularTower T) (a : Lvl n) :
    ldOf (Q := PLDQ T) T (fillD.{u} T σ) a ≠ none ∧
      ∀ z qs, ldOf (Q := PLDQ T) T (fillD.{u} T σ) a = some (.yes z, qs) → z ≠ 0 ∧ a = T.D z / z := by
  unfold ldOf fillD
  cases h : σ (LQ.ld a) with
  | some x =>
    have hc := hσ _ _ h
    rcases x with _ | (z | _)
    · simp [levelClass, LChk] at hc
    · refine ⟨by simp [ldRet], fun z' qs h' => ?_⟩
      simp only [ldRet, Option.some.injEq, Prod.mk.injEq, LogDerivAns.yes.injEq] at h'
      obtain ⟨rfl, -⟩ := h'
      simpa [levelClass, LChk] using hc
    · exact ⟨by simp [ldRet], fun z' qs h' => by simp [ldRet] at h'⟩
  | none =>
    have hne := logDeriv3_ne_none combFam combFam_correct T hreg a
    have hsp := logDeriv3_spec combFam combFam_correct T hreg a
    obtain ⟨⟨r, qs⟩, hl⟩ := Option.ne_none_iff_exists'.mp hne
    show ldRet ((logDeriv3 combFam T a).map fun r => some r.1) ≠ none ∧
      ∀ z qs', ldRet ((logDeriv3 combFam T a).map fun r => some r.1) = some (.yes z, qs') →
        z ≠ 0 ∧ a = T.D z / z
    rw [hl]
    refine ⟨by simp [ldRet], fun z qs' h' => ?_⟩
    simp only [Option.map_some, ldRet, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    rw [hl] at hsp
    exact hsp

/-- `ldLogStep` answers whenever its callback answers and its `yes` is correct. -/
theorem ldLogStep_ne_none (u : Lvl n) (hu : u ≠ 0) (ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T)))
    (hld : ∀ a, ld a ≠ none) (hy : ∀ a z qs, ld a = some (.yes z, qs) → z ≠ 0 ∧ a = T.D z / z)
    (α : Lvl (n + 1)) : ldLogStep T u hu ld α ≠ none := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have e : stripL T (CompPoly.CPolynomial.C (T.D u / u)) α =
      stripG (CompPoly.CPolynomial.C (T.D u / u)) (ofL α) := rfl
  have hs := stripG_ne_none (OracleSpec.lvlToRat_lawful _) (CompPoly.CPolynomial.C (T.D u / u)) (ofL α)
  unfold ldLogStep
  rw [e]
  rcases h : stripG (CompPoly.CPolynomial.C (T.D u / u)) (ofL α) with _ | _ | ⟨z₁, r⟩
  · exact absurd h hs
  · simp
  · dsimp only
    by_cases hd : r.natDegree ≠ 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      rcases hb : ld (r.coeff 0) with _ | ⟨ans, qs⟩
      · exact absurd hb (hld _)
      cases ans with
      | yes z₀ =>
        obtain ⟨hz₀, hrz⟩ := hy _ _ _ hb
        obtain ⟨hz₁, hr'⟩ := OracleSpec.stripG_some _ h
        have hck := ld_log_check (CompPoly.CPolynomial.C (T.D u / u)) (ofL α) z₁ r hz₁ hr'
          (by omega) z₀ hz₀ hrz
        dsimp only
        split_ifs with hcond
        · simp
        · exact absurd hck hcond
      | no => simp

theorem ldExpStep_ne_none (b0 : Lvl n)
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n))
    (hy : ∀ a s w, elem (T.D b0) a = .yes s w → w ≠ 0 ∧ a = (s : Lvl n) * T.D b0 + T.D w / w)
    (α : Lvl (n + 1)) : ldExpStep T b0 elem α ≠ none := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have e : stripL T (CompPoly.CPolynomial.C (T.D b0) * CompPoly.CPolynomial.X) α =
      stripG (CompPoly.CPolynomial.C (T.D b0) * CompPoly.CPolynomial.X) (ofL α) := rfl
  have hs := stripG_ne_none (OracleSpec.lvlToRat_lawful _)
    (CompPoly.CPolynomial.C (T.D b0) * CompPoly.CPolynomial.X) (ofL α)
  unfold ldExpStep
  rw [e]
  rcases h : stripG (CompPoly.CPolynomial.C (T.D b0) * CompPoly.CPolynomial.X) (ofL α) with
    _ | _ | ⟨z₁, r⟩
  · exact absurd h hs
  · simp
  · dsimp only
    by_cases hd : r.natDegree ≠ 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      rcases hans : elem (T.D b0) (r.coeff 0) with ⟨s, w⟩ | _ | _
      · obtain ⟨hw, hrw⟩ := hy _ _ _ hans
        obtain ⟨hz₁, hr'⟩ := OracleSpec.stripG_some _ h
        have hck := ld_exp_check (T.D b0) (ofL α) z₁ r hz₁ hr' (by omega) s w hw hrw
        dsimp only
        split_ifs with hcond
        · simp
        · exact absurd hck hcond
      · simp
      · simp

theorem ldLogStep_yes (u : Lvl n) (hu : u ≠ 0) (ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T)))
    (α : Lvl (n + 1)) (z : Lvl (n + 1)) (qs : List (PLDQ (T.snoc (.log u hu))))
    (h : ldLogStep T u hu ld α = some (.yes z, qs)) :
    qs = [] ∧ z ≠ 0 ∧ α = (T.snoc (.log u hu)).D z / z := by
  unfold ldLogStep at h
  split at h
  · split_ifs at h with h1
    · simp at h
    · dsimp only at h
      split at h
      · split_ifs at h with hc
        simp only [Option.some.injEq, Prod.mk.injEq, LogDerivAns.yes.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, hc⟩
      · simp at h
      · simp at h
  · simp at h
  · simp at h

theorem ldExpStep_yes (b0 : Lvl n) (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n))
    (α : Lvl (n + 1)) (z : Lvl (n + 1)) (qs : List (PLDQ (T.snoc (.exp b0))))
    (h : ldExpStep T b0 elem α = some (.yes z, qs)) :
    qs = [] ∧ z ≠ 0 ∧ α = (T.snoc (.exp b0)).D z / z := by
  unfold ldExpStep at h
  split at h
  · split_ifs at h with h1
    · simp at h
    · dsimp only at h
      split at h
      · split_ifs at h with hc
        simp only [Option.some.injEq, Prod.mk.injEq, LogDerivAns.yes.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, hc⟩
      · simp at h
      · simp at h
  · simp at h
  · simp at h

theorem stepImpl_ld_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (α : Lvl (n + 1)) :
    StepDecidesQ.{u} T s (.ld α) (stepImpl.{u} T s (.ld α)) := by
  intro _ _ σ hσ hd
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  cases s with
  | log u hu =>
    have e : stepImpl.{u} T (.log u hu) (.ld α) = (ldLogProg T u hu (fun {_} => askLdT T) α).bind
        fun r => .ret (ldOut r) := rfl
    rw [e] at hd ⊢
    have hd' := decisive_bind hd
    have hv := ldLogProg_eval T u hu (fun {_} => askLdT T) (σ := σ) (ld := ldOf T σ) (fun _ _ => rfl) α
    have hv' := ldLogProg_eval T u hu (fun {_} => askLdT T) (σ := fillD.{u} T σ)
      (ld := ldOf T (fillD.{u} T σ)) (fun _ _ => rfl) α
    have hne : (ldLogProg T u hu (fun {_} => askLdT T) α).eval σ ≠ none := by
      rw [eval_fillD T _ hd', hv']
      exact ldLogStep_ne_none T u hu _ (fun a => (ldOf_fillD T hσ hreg' a).1)
        (fun a => (ldOf_fillD T hσ hreg' a).2) α
    rcases hx : (ldLogProg T u hu (fun {_} => askLdT T) α).eval σ with _ | ⟨a, qs⟩
    · exact absurd hx hne
    · cases a with
      | yes z =>
        rw [hv] at hx
        obtain ⟨rfl, hz⟩ := ldLogStep_yes T u hu _ α z qs hx
        rw [← hv] at hx
        exact .inl ⟨some (.yes z), (Prog.eval_bind σ _ _).trans (by rw [hx]; rfl),
          by simpa [levelClass, LChk] using hz⟩
      | no =>
        obtain ⟨rfl, hl⟩ := ldLogProg_no T u hu σ hσ α qs hx
        exact .inl ⟨some .no, (Prog.eval_bind σ _ _).trans (by rw [hx]; rfl),
          by simp [levelClass, LChk, hl]⟩
  | exp b0 =>
    have e : stepImpl.{u} T (.exp b0) (.ld α) = (ldExpProg T b0 (fun {_} => askPldT T) α).bind
        fun r => .ret (ldOut r) := rfl
    rw [e] at hd ⊢
    have hd' := decisive_bind hd
    have hv := ldExpProg_eval T b0 (fun {_} => askPldT T) (askPldT_asksPld T σ) α
    have hne : (ldExpProg T b0 (fun {_} => askPldT T) α).eval σ ≠ none := by
      rw [hv]
      refine ldExpStep_ne_none T b0 _ (fun a s w h => ?_) α
      unfold pldOf at h
      cases hq : σ (LQ.pld (T.D b0) a) with
      | none => rw [hq] at h; cases h
      | some x =>
        rw [hq] at h
        cases h
        have := hσ _ _ hq
        simpa [levelClass, LChk] using this
    rcases hx : (ldExpProg T b0 (fun {_} => askPldT T) α).eval σ with _ | ⟨a, qs⟩
    · exact absurd hx hne
    · cases a with
      | yes z =>
        rw [hv] at hx
        obtain ⟨rfl, hz⟩ := ldExpStep_yes T b0 _ α z qs hx
        rw [← hv] at hx
        exact .inl ⟨some (.yes z), (Prog.eval_bind σ _ _).trans (by rw [hx]; rfl),
          by simpa [levelClass, LChk] using hz⟩
      | no =>
        obtain ⟨rfl, hl⟩ := ldExpProg_no T b0 σ hσ α qs hd' hx
        exact .inl ⟨some .no, (Prog.eval_bind σ _ _).trans (by rw [hx]; rfl),
          by simp [levelClass, LChk, hl]⟩

end Decides2

section Decides3

variable {n : ℕ} (T : Tower n) {σ : Strategy (levelClass.{u} T)}

theorem belowOf_nil {T' : Tower n} (τ : Strategy (levelClass.{u} T')) {g : Lvl n} {M : ℕ}
    {rhs : Fin M → Lvl n} {a : ParamRdeAns (Lvl n) M} {qs : List (PLDQ T')}
    (h : belowOf (Q := PLDQ T') T' τ g M rhs = some (a, qs)) : qs = [] := by
  have key : ∀ o : Option (Option (ParamRdeAns (Lvl n) M)),
      prdeRet (Q := PLDQ T') o = some (a, qs) → qs = [] := by
    intro o ho
    rcases o with _ | _ | a' <;> simp [prdeRet] at ho
    exact ho.2
  exact key _ h

/-- An `li` result that cites nothing and never fails is `.ans` or `.no` under `liOut`. -/
theorem liOut_decides {m : ℕ} {T' : Tower m} (α η : Lvl m) (r : LIAnswer (Lvl m))
    (hr : r ≠ .fail)
    (hsol : ∀ b c, r = .sol b c → LChk T' (.li α η) (some (b, c)) = true) {Q : Type} :
    (∃ a, liOut (Q := Q) (some (r, [])) = .ans a ∧ LChk T' (.li α η) a = true) ∨
      liOut (Q := Q) (some (r, [])) = .no := by
  cases r with
  | sol b c => exact .inl ⟨some (b, c), rfl, hsol b c rfl⟩
  | no => exact .inr rfl
  | fail => exact absurd rfl hr

theorem stepImpl_li_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (α η : Lvl (n + 1)) :
    StepDecidesQ.{u} T s (.li α η) (stepImpl.{u} T s (.li α η)) := by
  intro _ _ σ hσ hd
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  cases s with
  | log u hu =>
    by_cases hL : T.isLogB = true
    · have e : stepImpl.{u} T (.log u hu) (.li α η) = .ret (libOut (T.snoc (.log u hu)) (.li α η)) := by
        simp [stepImpl, hL]
      rw [e]
      have hT : (T.snoc (.log u hu)).IsLogTower := (Tower.isLogB_iff T).mp hL
      have hli : (drvs combFam (T.snoc (.log u hu))).li α η =
          some (limitedIntegrateX (T.snoc (.log u hu)) α η, []) := by
        show (if T.isLogB then _ else _) = _
        rw [ite_eq_left hL]
      have hv : libOut (T.snoc (.log u hu)) (.li α η) =
          liOut (Q := PLDQ (T.snoc (.log u hu))) (some (limitedIntegrateX (T.snoc (.log u hu)) α η, [])) := by
        simp only [libOut, hli]
      have hs : ∀ b c, limitedIntegrateX (T.snoc (.log u hu)) α η = .sol b c →
          LChk (T.snoc (.log u hu)) (.li α η) (some (b, c)) = true :=
        fun b c h => libOut_checked _ hreg _ _ (by rw [hv, h]; rfl)
      rcases liOut_decides (T' := T.snoc (.log u hu)) α η _
          (limitedIntegrateX_ne_fail _ hT hreg α η) hs (Q := PLDQ (T.snoc (.log u hu)))
        with ⟨a, ha, hc⟩ | ha
      · exact .inl ⟨a, by rw [← hv] at ha; exact ha, hc⟩
      · exact .inr (by rw [← hv] at ha; exact ha)
    · have e : stepImpl.{u} T (.log u hu) (.li α η) =
          (liFromParamProg (paramT.{u} T (.log u hu) 0 2 ![α, -η])).bind fun r => .ret (liOut r) := by
        simp [stepImpl, hL]; rfl
      rw [e] at hd ⊢
      obtain ⟨a, he, ha⟩ := paramT_decides T _ hreg hσ 0 (qlog_zero _) ![α, -η]
        (decisive_bind (p := paramT.{u} T (.log u hu) 0 2 ![α, -η]) (decisive_bind hd))
      have hP := prdeLib_param _ ha
      have hli : (drvs combFam (T.snoc (.log u hu))).li α η = liFromParam (some (a, [])) := by
        show (if T.isLogB then _ else _) = _
        rw [ite_eq_right hL]
        exact congrArg liFromParam hP
      obtain ⟨r, qs, hr, hrf⟩ := drvs_li_total combFam combFam_correct (T.snoc (.log u hu)) hreg α η
      have hspec := drvs_li_spec (AlgebraicClosure ℚ) combFam combFam_correct _ hreg α η
      rw [hr] at hspec
      rw [hli] at hr
      have hqs : qs = [] := by
        rcases liFromParam_qs _ r qs hr with h | ⟨a', h⟩
        · exact h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
      subst hqs
      have hval : (liFromParamProg (paramT.{u} T (.log u hu) 0 2 ![α, -η])).eval σ = some (r, []) := by
        rw [liFromParamProg_eval, he, hr]
      rcases liOut_decides (T' := T.snoc (.log u hu)) α η r hrf (fun b c h => by
          subst h; simpa [LChk] using hspec) (Q := PLDQ (T.snoc (.log u hu))) with ⟨x, hx, hc⟩ | hx
      · exact .inl ⟨x, (Prog.eval_bind σ _ _).trans (by rw [hval]; exact hx), hc⟩
      · exact .inr ((Prog.eval_bind σ _ _).trans (by rw [hval]; exact hx))
  | exp b0 =>
    let _ : Differential (Lvl n) := ⟨T.D⟩
    let g2 : Fin 2 → Frac (Lvl n) := ![ofL α, -ofL η]
    let cp := coreGProg (Q := PLDQ T) (fun {_} => askPrde T) .exp (T.D b0) 0 g2 (liReduceExp (T.D b0) g2)
    have e : stepImpl.{u} T (.exp b0) (.li α η) =
        (liFromParamProg (cp.bind fun r =>
          .ret (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) r))).bind
        fun r => .ret (liOut r) := rfl
    rw [e] at hd ⊢
    have hdc : DecisiveOn σ cp := decisive_bind (p := cp) (decisive_bind (p := cp.bind fun r =>
      Prog.ret (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) r)) (decisive_bind hd))
    -- totality and no citation, through the total callbacks `fillD`
    have hX : ∃ x, cp.eval σ = some (x, []) := by
      rw [eval_fillD T cp hdc, coreGProg_eval _ (askPrde_asksBelow T (fillD.{u} T σ))]
      obtain ⟨⟨x, qs⟩, hx⟩ := paramExpLI_isSome T b0 hreg _ (belowOf_fillD T hσ hreg') g2
      have hqs : qs = [] := eq_nil_of_false (coreG_qs (P := fun _ => False) .exp (T.D b0) _
        (fun b' M rhs a qs h => by
          rw [belowOf_nil _ h]; simp) 0 g2 _ x qs hx)
      subst hqs
      exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hX
    obtain ⟨r, qs, hr, hrf⟩ := liFromParam_total (n := n + 1)
      (some ((x : ParamRdeAns (Lvl (n + 1)) 2), ([] : List (PLDQ (T.snoc (.exp b0)))))) (by simp)
    have hqs : qs = [] := by
      rcases liFromParam_qs _ r qs hr with h | ⟨a', h⟩
      · exact h
      · simp only [Option.some.injEq] at h; exact (Prod.mk.inj h).2.symm
    subst hqs
    have hval : (liFromParamProg (cp.bind fun r =>
        Prog.ret (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) r))).eval σ = some (r, []) := by
      rw [liFromParamProg_eval]
      refine Eq.trans ?_ hr
      congr 1
      exact (Prog.eval_bind σ _ _).trans (by rw [hx]; rfl)
    -- the solution is correct, through the filled strategy `fillG` and P11b's specs
    have hsol : ∀ b c, r = .sol b c → LChk (T.snoc (.exp b0)) (.li α η) (some (b, c)) = true := by
      intro b c hbc
      subst hbc
      have hcg := coreGProg_good (Good := CoeffGood T) (σ := σ) (fun {_} => askPrde T)
        (askPrde_good (Q := PLDQ T) T σ) .exp (T.D b0) 0 g2 (liReduceExp (T.D b0) g2)
        (liReduceExp_ratio T b0 g2) (fun c hc j => qlog_const_exp T b0 hreg c hc j)
      have hσc : Correct σ := checked_correct hσ
      have hxG : coreG .exp (T.D b0) (belowOf (Q := PLDQ T) T (fillG.{u} T (CoeffGood T) σ)) 0 g2
          (liReduceExp (T.D b0) g2) = some (x, []) := by
        rw [← coreGProg_eval _ (askPrde_asksBelow T (fillG.{u} T (CoeffGood T) σ)),
          ← eval_fillG (G := CoeffGood T) cp (admissible_of_decisive hdc) hcg]
        exact hx
      have : CharZero (ULift.{u} ℚ) := ⟨fun a b h => by
        have := congrArg ULift.down h; simpa using this⟩
      have : CharZero (AlgebraicClosure (ULift.{u} ℚ)) :=
        charZero_of_injective_algebraMap (algebraMap (ULift.{u} ℚ) _).injective
      have hb := belowSpec_fillG (AlgebraicClosure (ULift.{u} ℚ)) hσc hreg' (G := CoeffGood T)
        (fun _ _ _ h => coeffGood_prde T h)
      have hsp := liFromParam_spec (T.snoc (.exp b0)) (AlgebraicClosure (ULift.{u} ℚ)) _
        (paramExpLI_spec T b0 (AlgebraicClosure (ULift.{u} ℚ)) hreg _ hb) α η
      have hg : (fun i => ofL (![α, -η] i)) = g2 := by funext i; fin_cases i <;> rfl
      simp only [↓reduceIte, hg] at hsp
      have hr' : liFromParam (n := n + 1)
          ((paramExpLI (T.D b0) (belowOf (Q := PLDQ T) T (fillG.{u} T (CoeffGood T) σ)) g2).map
          (fun r => ((r.1 : ParamRdeAns (Lvl (n + 1)) 2), r.2.map (PLDQ.lift (.exp b0))))) =
          some (.sol b c, []) := by
        rw [show paramExpLI (T.D b0) (belowOf (Q := PLDQ T) T (fillG.{u} T (CoeffGood T) σ)) g2 =
          some (x, []) from hxG]
        exact hr
      rw [hr'] at hsp
      simpa [LChk] using hsp
    rcases liOut_decides (T' := T.snoc (.exp b0)) α η r hrf hsol (Q := PLDQ (T.snoc (.exp b0)))
      with ⟨a, ha, hc⟩ | ha
    · exact .inl ⟨a, (Prog.eval_bind σ _ _).trans (by rw [hval]; exact ha), hc⟩
    · exact .inr ((Prog.eval_bind σ _ _).trans (by rw [hval]; exact ha))

end Decides3

section Decides4

variable {n : ℕ} (T : Tower n) {σ : Strategy (levelClass.{u} T)}

theorem intOut_decides {m : ℕ} {T' : Tower m} (a : Lvl m) (r : RunResU T')
    (hu : ∀ qs, r ≠ .undecided qs) (he : r ≠ .internalError) (hn : r ≠ .notYetImplemented)
    (hc : ∀ V L R, r = .int V L R → checkTowerIntegral T' a (certOf V L R) = true) :
    (∃ x, intOut (a := a) r = .ans x ∧ LChk T' (.int a) x = true) ∨ intOut (a := a) r = .no := by
  cases r with
  | int V L R => exact .inl ⟨some ⟨V, L, R⟩, rfl, hc V L R rfl⟩
  | no => exact .inr rfl
  | undecided qs => exact absurd rfl (hu qs)
  | internalError => exact absurd rfl he
  | notYetImplemented => exact absurd rfl hn

theorem downOf_check {T' : Tower n} (τ : Strategy (levelClass.{u} T'))
    (hτ : ∀ g c, τ (LQ.int g) = some (some c) → checkTowerIntegral T' g c = true)
    (g : Lvl n) (V : Lvl n) (L : List (ℚ × Lvl n)) (R : List (RootSumX n))
    (h : downOf T' τ g = .int V L R) : checkTowerIntegral T' g (certOf V L R) = true := by
  unfold downOf at h
  have key : ∀ o : Option (Option (TowerIntegralCert T' g)), τ (LQ.int g) = o →
      intRet T' o = .int V L R → checkTowerIntegral T' g (certOf V L R) = true := by
    intro o ho hr
    rcases o with _ | _ | c
    · simp [intRet] at hr
    · simp [intRet] at hr
    · simp only [intRet, RunResU.int.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact hτ _ _ ho
  exact key _ rfl h

theorem downOf_total {T' : Tower n} (τ : Strategy (levelClass.{u} T')) (g : Lvl n) :
    downOf T' τ g ≠ .internalError ∧ downOf T' τ g ≠ .notYetImplemented ∧
      ∀ qs, downOf T' τ g ≠ .undecided qs := by
  unfold downOf
  generalize τ (LQ.int g) = o
  rcases o with _ | _ | c <;> simp [intRet]

theorem stepImpl_int_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (a : Lvl (n + 1)) :
    StepDecidesQ.{u} T s (.int a) (stepImpl.{u} T s (.int a)) := by
  intro _ _ σ hσ hd
  classical
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  have hσc : Correct σ := checked_correct hσ
  let G : LQ n → Prop := fun _ => True
  cases s with
  | log u hu =>
    by_cases hL : T.isLogB = true
    · have e : stepImpl.{u} T (.log u hu) (.int a) = .ret (libOut (T.snoc (.log u hu)) (.int a)) := by
        simp [stepImpl, hL]
      rw [e]
      have hT : (T.snoc (.log u hu)).IsLogTower := (Tower.isLogB_iff T).mp hL
      have hrun : runUW combFam (T.snoc (.log u hu)) a = ofRunResG (runX (T.snoc (.log u hu)) a) := by
        show (if T.isLogB then _ else _) = _
        rw [ite_eq_left hL]
      have hv : libOut (T.snoc (.log u hu)) (.int a) =
          intOut (a := a) (ofRunResG (runX (T.snoc (.log u hu)) a)) := by
        simp only [libOut, hrun]
      have htot := ofRunResG_total (T := T.snoc (.log u hu)) _ (runX_total _ hT hreg a)
      rcases intOut_decides (T' := T.snoc (.log u hu)) a (ofRunResG (runX (T.snoc (.log u hu)) a))
          (fun qs h => by cases hr : runX (T.snoc (.log u hu)) a <;> rw [hr] at h <;> cases h)
          htot.1 htot.2 (fun V L R h => by
            have := libOut_checked _ hreg (.int a) (some (certOf V L R)) (by rw [hv, h]; rfl)
            simpa [LChk] using this) with ⟨x, hx, hc⟩ | hx
      · exact .inl ⟨x, by rw [hv]; exact hx, hc⟩
      · exact .inr (by rw [hv]; exact hx)
    · have e : stepImpl.{u} T (.log u hu) (.int a) =
          (stepLogWProg T u hu (fun {_} => askLiT T) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by
        simp [stepImpl, hL]; rfl
      rw [e] at hd ⊢
      have hd' := decisive_bind hd
      let τ := fillG.{u} T G σ
      have hv : (stepLogWProg T u hu (fun {_} => askLiT T) (fun {_} => askIntT T) a).eval σ =
          stepLogW T u hu (liOf T τ) (downOf T τ) a := by
        rw [eval_fillG (G := G) _ (admissible_of_decisive hd') (fun _ _ => trivial),
          stepLogWProg_eval (σ := τ) T u hu (fun {_} => askLiT T) (fun {_} => askIntT T)
            (li := liOf T τ) (down := downOf T τ) (fun _ _ _ => rfl) (fun _ _ => rfl)]
      let _ : Differential (Lvl n) := ⟨T.D⟩
      have hLI : ∀ x, ∃ r qs, liOf (Q := PLDQ T) T τ x (T.D u / u) = some (r, qs) ∧ r ≠ .fail := by
        intro x; unfold liOf
        generalize τ (LQ.li x (T.D u / u)) = o
        rcases o with _ | _ | ⟨b, c⟩ <;> simp [liRet]
      have hLInil : ∀ x r qs, liOf (Q := PLDQ T) T τ x (T.D u / u) = some (r, qs) → qs = [] := by
        intro x r qs h; unfold liOf at h
        revert h; generalize τ (LQ.li x (T.D u / u)) = o
        rcases o with _ | _ | ⟨b, c⟩ <;> simp [liRet]
      have hsol : ∀ x b c qs, liOf (Q := PLDQ T) T τ x (T.D u / u) = some (.sol b c, qs) →
          c′ = 0 ∧ x = b′ + c * (T.D u / u) := by
        intro x b c qs h
        unfold liOf at h
        cases hf : τ (LQ.li x (T.D u / u)) with
        | none => rw [hf] at h; simp [liRet] at h
        | some y =>
          rw [hf] at h
          obtain ⟨hy, -⟩ := fillG_some hσc hf
          rcases y with _ | ⟨b', c'⟩
          · simp [liRet] at h
          · simp only [liRet, Option.some.injEq, Prod.mk.injEq, LIAnswer.sol.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, -⟩ := h
            exact hy
      have hdn := fun g => downOf_total τ (T' := T) g
      have htot := stepLogW_total T u hu (liOf T τ) (downOf T τ) a
        (logStage_ne_err_any T hreg' u hu hreg a (fun R => [R]))
        (fun p => ippLoop3_ne_err _ _ hLI (fun x b c qs h => hsol x b c qs h) _ p 0
          (Nat.lt_succ_self _))
        (fun g => ⟨(hdn g).1, (hdn g).2.1⟩)
      have hund : ∀ qs, stepLogW T u hu (liOf T τ) (downOf T τ) a ≠ .undecided qs := by
        intro qs h
        obtain ⟨v₀, logs, roots, p, -, qs₀, -, hc⟩ := stepLogW_undec_cases T u hu _ _ a qs h
        rcases hc with hc | ⟨a₀, acc, -, hda⟩
        · obtain ⟨lc, hlc⟩ := ippLoop3_qs _ _ _ _ _ _ hc
          exact ippLoop3_NE _ _ _ _ _ _ hc (hLInil lc _ _ hlc)
        · exact (hdn a₀).2.2 qs₀ hda
      have hchk : ∀ V L R, stepLogW T u hu (liOf T τ) (downOf T τ) a = .int V L R →
          checkTowerIntegral (T.snoc (.log u hu)) a (certOf V L R) = true := by
        intro V L R h
        exact stepLogW_int_check T u hu _ _ (fun g v' l' r' h' => downOf_check τ
          (fun g c hx => (fillG_some hσc hx).1) g v' l' r' h') a V L R h
      rcases intOut_decides (T' := T.snoc (.log u hu)) a _ hund htot.1 htot.2 hchk with
        ⟨x, hx, hc⟩ | hx
      · exact .inl ⟨x, (Prog.eval_bind σ _ _).trans (by rw [hv]; exact hx), hc⟩
      · exact .inr ((Prog.eval_bind σ _ _).trans (by rw [hv]; exact hx))
  | exp b0 =>
    have hD := D_b0_ne_zero T hreg
    by_cases hb : (T.snoc (.exp b0)).isLogBelowExpB = true
    · have e : stepImpl.{u} T (.exp b0) (.int a) =
          (stepExpRProg T b0 (fun {_} => askRdeET.{u} T b0) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by
        simp [stepImpl, hb]; rfl
      rw [e] at hd ⊢
      have hd' := decisive_bind hd
      let τ := fillS.{u} T σ
      have hv : (stepExpRProg T b0 (fun {_} => askRdeET.{u} T b0) (fun {_} => askIntT T) a).eval σ =
          stepExpR T b0 (rdeEOf T τ) (downOf T τ) a := by
        rw [eval_fillS T σ _ hd', stepExpRProg_eval (σ := τ) T b0 (fun {_} => askRdeET.{u} T b0)
          (fun {_} => askIntT T) (rde := rdeEOf T τ) (down := downOf T τ) (fun _ _ _ => rfl)
          (fun _ _ => rfl)]
      have hdn := fun g => downOf_total τ (T' := T) g
      have hr := fun g g' => rdeEOf_fillS hσ hreg' (σ := σ) g g'
      have htot := stepExpR_total T b0 (rdeEOf T τ) (fun g g' h => by
          rcases hr g g' with ⟨y, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h)
        (downOf T τ) a (expLogStage_ne_err_any T hreg' b0 hreg a)
        (fun g => ⟨(hdn g).1, (hdn g).2.1⟩)
      have hund : ∀ qs, stepExpR T b0 (rdeEOf T τ) (downOf T τ) a ≠ .undecided qs := by
        intro qs h
        obtain ⟨v₀, logs, roots, s', a', -, hc⟩ := stepExpR_undec_cases T b0 _ _ a qs h
        rcases hc with ⟨qd, hqd, -⟩ | ⟨i, -, qsi, hqi, -⟩
        · exact (hdn _).2.2 qd hqd
        · rcases hr ((i : Lvl n) * T.D b0) _ with ⟨y, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at hqi <;>
            cases hqi
      have hchk : ∀ V L R, stepExpR T b0 (rdeEOf T τ) (downOf T τ) a = .int V L R →
          checkTowerIntegral (T.snoc (.exp b0)) a (certOf V L R) = true := by
        intro V L R h
        refine stepExpR_int_check T b0 _ (fun g g' qs h' => ?_) (fun g g' y h' => ?_) _
          (fun g v' l' r' h' => downOf_check τ (fun g c hx => ?_) g v' l' r' h') a V L R h
        · rcases hr g g' with ⟨y, h'', -⟩ | ⟨h'', -⟩ <;> rw [h''] at h' <;> cases h'
        · rcases hr g g' with ⟨y', h'', hy⟩ | ⟨h'', -⟩ <;> rw [h''] at h' <;> cases h'
          exact hy
        · unfold τ fillS at hx
          cases hs : σ (LQ.int g) with
          | some y => rw [hs] at hx; cases hx; simpa [levelClass, LChk] using hσ _ _ hs
          | none => rw [hs] at hx; simp [fillAns] at hx
      rcases intOut_decides (T' := T.snoc (.exp b0)) a _ hund htot.1 htot.2 hchk with
        ⟨x, hx, hc⟩ | hx
      · exact .inl ⟨x, (Prog.eval_bind σ _ _).trans (by rw [hv]; exact hx), hc⟩
      · exact .inr ((Prog.eval_bind σ _ _).trans (by rw [hv]; exact hx))
    · have e : stepImpl.{u} T (.exp b0) (.int a) =
          (stepExpRProg T b0 (fun {_} => askRdeT T b0) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by
        simp [stepImpl, hb]; rfl
      rw [e] at hd ⊢
      have hd' := decisive_bind hd
      let τ := fillG.{u} T G σ
      have hv : (stepExpRProg T b0 (fun {_} => askRdeT T b0) (fun {_} => askIntT T) a).eval σ =
          stepExpR T b0 (rdeOfExp T τ b0) (downOf T τ) a := by
        rw [eval_fillG (G := G) _ (admissible_of_decisive hd') (fun _ _ => trivial),
          stepExpRProg_eval (σ := τ) T b0 (fun {_} => askRdeT T b0)
            (fun {_} => askIntT T) (rde := rdeOfExp T τ b0) (down := downOf T τ)
            (fun i g' k => by
              simp only [askRdeT, rdeOfExp, Prog.eval]
              rw [mul_div_assoc, div_self hD, mul_one]) (fun _ _ => rfl)]
      have hdn := fun g => downOf_total τ (T' := T) g
      have hrne : ∀ g g', rdeOfExp T τ b0 g g' ≠ .err ∧ ∀ qs, rdeOfExp T τ b0 g g' ≠ .undecided qs := by
        intro g g'
        have key : ∀ o : Option (Option (Lvl n)), rdeRet T o ≠ .err ∧ ∀ qs, rdeRet T o ≠ .undecided qs := by
          intro o; rcases o with _ | _ | y <;> simp [rdeRet]
        exact key _
      have htot := stepExpR_total T b0 (rdeOfExp T τ b0) (fun g g' => (hrne g g').1)
        (downOf T τ) a (expLogStage_ne_err_any T hreg' b0 hreg a)
        (fun g => ⟨(hdn g).1, (hdn g).2.1⟩)
      have hund : ∀ qs, stepExpR T b0 (rdeOfExp T τ b0) (downOf T τ) a ≠ .undecided qs := by
        intro qs h
        obtain ⟨v₀, logs, roots, s', a', -, hc⟩ := stepExpR_undec_cases T b0 _ _ a qs h
        rcases hc with ⟨qd, hqd, -⟩ | ⟨i, -, qsi, hqi, -⟩
        · exact (hdn _).2.2 qd hqd
        · exact (hrne _ _).2 qsi hqi
      let rde'' : Lvl n → Lvl n → RdeOutX T := fun g g' =>
        if ∃ i : ℤ, g = (i : Lvl n) * T.D b0 then rdeOfExp T τ b0 g g' else .err
      have hcg : stepExpR T b0 (rdeOfExp T τ b0) (downOf T τ) a = stepExpR T b0 rde'' (downOf T τ) a :=
        stepExpR_congr b0 _ rde'' (fun i g' => by simp only [rde'']; rw [ite_eq_left ⟨i, rfl⟩]) _ a
      have hchk : ∀ V L R, stepExpR T b0 (rdeOfExp T τ b0) (downOf T τ) a = .int V L R →
          checkTowerIntegral (T.snoc (.exp b0)) a (certOf V L R) = true := by
        intro V L R h
        rw [hcg] at h
        refine stepExpR_int_check T b0 _ (fun g g' qs h' => ?_) (fun g g' y h' => ?_) _
          (fun g v' l' r' h' => downOf_check τ (fun g c hx => (fillG_some hσc hx).1) g v' l' r' h')
          a V L R h
        · simp only [rde''] at h'
          split_ifs at h'
          · exact absurd h' ((hrne _ _).2 qs)
        · simp only [rde''] at h'
          split_ifs at h' with hg
          obtain ⟨i, rfl⟩ := hg
          have hc : rdeCoeff T ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] = (i : Lvl n) * T.D b0 := by
            rw [mul_div_assoc, div_self hD, mul_one]
            simp only [rdeCoeff, List.map_nil, List.sum_nil, add_zero]
            rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
          unfold rdeOfExp at h'
          cases hf : τ (LQ.rde ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] g') with
          | none => rw [hf] at h'; simp [rdeRet] at h'
          | some x =>
            rw [hf] at h'
            obtain ⟨hx, -⟩ := fillG_some hσc hf
            rcases x with _ | y'
            · simp [rdeRet] at h'
            · simp only [rdeRet, RdeOutG.sol.injEq] at h'
              subst h'
              have hx' : T.D y' + rdeCoeff T ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] * y' = g' := hx
              rwa [hc] at hx'
      rcases intOut_decides (T' := T.snoc (.exp b0)) a _ hund htot.1 htot.2 hchk with
        ⟨x, hx, hc⟩ | hx
      · exact .inl ⟨x, (Prog.eval_bind σ _ _).trans (by rw [hv]; exact hx), hc⟩
      · exact .inr ((Prog.eval_bind σ _ _).trans (by rw [hv]; exact hx))

/-- **`step_decides`** (`StepDecidesQ`, every class) at a regular step. -/
theorem stepImpl_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (q : LQ (n + 1)) :
    StepDecidesQ.{u} T s q (stepImpl.{u} T s q) := by
  cases q with
  | int a => exact stepImpl_int_decides T s hreg a
  | li α η => exact stepImpl_li_decides T s hreg α η
  | rde c hs g' => exact stepImpl_rde_decides T s hreg c hs g'
  | pld η α => exact fun _ hp => absurd rfl (hp η α)
  | prde g M rhs => exact stepImpl_prde_decides T s hreg g M rhs
  | ld α => exact stepImpl_ld_decides T s hreg α
  | rdeE β γ => exact stepImpl_rdeE_decides T s hreg β γ
  | dv γ => exact stepImpl_dv_decides T s hreg γ

end Decides4

/-! ## `step_qlog` and `step_qlog_coeff`: every question asked one level down is `QLogQ`

Under EVERY strategy (so in both fields' forms): the trees' questions are answer-independent in
the relevant sense (amendment B's obligation 3; the leaves' `α` are the `sdStage`/`bdStage`/
`logDeriv3` values `alphaSD_qlog`, `alphaDB_qlog`, `ldAlpha0_qlog`, for every answer). -/

section QLog

variable {n : ℕ} (T : Tower n) (σ : Strategy (levelClass.{u} T))

theorem askPrde_qlogq {Q : Type} :
    letI : Differential (Lvl n) := ⟨T.D⟩
    AsksBGood (QLogQ T) (Q := Q) (fun {_} => askPrde T) σ (belowOf T σ) IsQLogForm := by
  intro R g M rhs k hg hk q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hg
  · exact hk q hq

theorem askLiT_qlogq {Q : Type} :
    AsksLiGood (QLogQ T) (Q := Q) (fun {_} => askLiT T) σ (liOf T σ) := by
  intro R α η k hk q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · trivial
  · exact hk q hq

theorem askLdT_qlogq {Q : Type} :
    letI : Differential (Lvl n) := ⟨T.D⟩
    AsksLdGood (QLogQ T) (Q := Q) (fun {_} => askLdT T) σ (ldOf T σ) IsQLogForm := by
  intro R α k hα hk q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hα
  · exact hk q hq

/-- The leaf `pld (Db₀) α` asked with a ℚ-log `α` is `QLogQ`. -/
theorem askPldT_qlogq {R : Type} (b0 α : Lvl n)
    (hα : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm α)
    (k : ExpLogDerivAns (Lvl n) → Prog (levelClass.{u} T) R)
    (hk : PathGood (QLogQ T) σ (k (pldOf T σ (T.D b0) α))) :
    PathGood (QLogQ T) σ (askPldT T (T.D b0) α k) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨b0, rfl, hα⟩
  · exact hk q hq

theorem paramExpX0Prog_qlogq (b0 : Lvl n) (hreg : IsRegularTower (T.snoc (.exp b0)))
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc (.exp b0)).D⟩; IsQLogForm f)
    {m : ℕ} (g : Fin m → Lvl (n + 1)) :
    PathGood (QLogQ T) σ (paramExpX0Prog T b0 (fun {_} => askPldT T) (fun {_} => askPrde T) f g) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  unfold paramExpX0Prog
  split
  · exact pathGood_ret _
  rename_i F hF
  refine pathGood_bind ?_ ?_
  · unfold sdStageProg
    split
    · rename_i α hα
      exact askPldT_qlogq T σ b0 α (alphaSD_qlog T b0 hreg f g F hF hf α hα) _ (pathGood_ret _)
    · exact pathGood_ret _
  split
  · exact pathGood_ret _
  rename_i nS qs₁ _
  refine pathGood_bind ?_ ?_
  · unfold bdStageProg
    split
    · rename_i α hα
      exact askPldT_qlogq T σ b0 α (alphaDB_qlog T b0 hreg f g F hF hf nS α hα) _ (pathGood_ret _)
    · exact pathGood_ret _
  split
  · exact pathGood_ret _
  refine pathGood_bind (coreGProg_good _ (askPrde_qlogq T σ) .exp (T.D b0) _ _ _ ?_
    (fun c hc j => qlog_const_exp T b0 hreg c hc j)) (pathGood_ret _)
  obtain ⟨-, hQ⟩ := expBD_ratio_qlog T b0 f g F hF hf nS
  apply qlog_of_toRF_X
  let _ : Differential (RatFunc (Lvl n)) :=
    ⟨monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
      (Polynomial.C (T.D b0) * Polynomial.X))⟩
  show IsQLogForm (Frac.toRFHom (ofP (expBD T b0 F nS).B / ofP (expBD T b0 F nS).A))
  rw [map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply, toRF_ofP, toRF_ofP, ← pm_id_eq,
    ← pm_id_eq]
  exact hQ

theorem paramExpXProg_qlogq (b0 : Lvl n) (hreg : IsRegularTower (T.snoc (.exp b0)))
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc (.exp b0)).D⟩; IsQLogForm f)
    {m : ℕ} (g : Fin m → Lvl (n + 1)) :
    PathGood (QLogQ T) σ (paramExpXProg T b0 (fun {_} => askPldT T) (fun {_} => askPrde T) f g) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  exact viaWeakProg_good _ _ _ (fun f' _ g' hf' =>
    paramExpX0Prog_qlogq T σ b0 hreg (toL f') hf' (fun i => toL (g' i))) _ hf _

theorem ldExpProg_qlogq (b0 : Lvl n) (hreg : IsRegularTower (T.snoc (.exp b0))) (α : Lvl (n + 1))
    (hα : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc (.exp b0)).D⟩; IsQLogForm α) :
    PathGood (QLogQ T) σ (ldExpProg T b0 (fun {_} => askPldT T) α) := by
  unfold ldExpProg
  split
  · rename_i z₁ r hs
    split
    · exact pathGood_ret _
    rename_i hd0
    refine askPldT_qlogq T σ b0 _ (ldAlpha0_qlog T b0 hreg α hα _ ?_) _ (pathGood_ret _)
    unfold ldAlpha0
    rw [hs]
    simp [hd0]
  · exact pathGood_ret _
  · exact pathGood_ret _

/-- `ippLoop3`'s tree asks only `li`. -/
theorem ippLoop3Prog_qlogq (η₀ : Lvl n) : ∀ (fuel : ℕ) (p : Poly (Lvl n)) (acc : Frac (Lvl n)),
    letI : Differential (Lvl n) := ⟨T.D⟩
    PathGood (QLogQ T) σ (ippLoop3Prog (Q := PLDQ T) (fun {_} => askLiT T) η₀ fuel p acc)
  | 0, _, _ => pathGood_ret _
  | fuel + 1, p, acc => by
    let _ : Differential (Lvl n) := ⟨T.D⟩
    unfold ippLoop3Prog
    refine pathGood_ite (fun _ => pathGood_ret _) (fun _ => askLiT_qlogq T σ _ _ _ ?_)
    generalize liOf (Q := PLDQ T) T σ p.leadingCoeff η₀ = o
    rcases o with _ | ⟨_ | _ | _, _ | _⟩ <;> simp only
    all_goals first
      | exact pathGood_ret _
      | exact pathGood_ite (fun _ => ippLoop3Prog_qlogq η₀ fuel _ _) (fun _ => pathGood_ret _)

theorem askIntT_qlogq {R : Type} (a : Lvl n) (k : RunResU T → Prog (levelClass.{u} T) R)
    (hk : PathGood (QLogQ T) σ (k (downOf T σ a))) :
    PathGood (QLogQ T) σ (askIntT T a k) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · trivial
  · exact hk q hq

theorem stepLogWProg_qlogq (u : Lvl n) (hu : u ≠ 0) (f : Lvl (n + 1)) :
    PathGood (QLogQ T) σ (stepLogWProg T u hu (fun {_} => askLiT T) (fun {_} => askIntT T) f) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  unfold stepLogWProg
  dsimp only
  split
  · exact pathGood_ret _
  · exact pathGood_ret _
  · refine pathGood_bind (ippLoop3Prog_qlogq T σ _ _ _ _) ?_
    split
    · exact pathGood_ret _
    · exact pathGood_ret _
    · exact pathGood_ret _
    · exact askIntT_qlogq T σ _ _ (pathGood_ret _)

theorem stepExpRProg_qlogq (b0 : Lvl n) (askRde : AskRdeI T (levelClass.{u} T))
    (hr : ∀ {R : Type} (i : ℤ) (g' : Lvl n) (k : RdeOutX T → Prog (levelClass.{u} T) R),
      (∀ o, PathGood (QLogQ T) σ (k o)) → PathGood (QLogQ T) σ (askRde i g' k))
    (f : Lvl (n + 1)) :
    PathGood (QLogQ T) σ (stepExpRProg T b0 askRde (fun {_} => askIntT T) f) := by
  have hall : ∀ (a : ℤ → Lvl n) (is : List ℤ), PathGood (QLogQ T) σ (rdeAllProg T askRde a is) := by
    intro a is
    induction is with
    | nil => exact pathGood_ret _
    | cons i is ih => exact hr i _ _ (fun _ => pathGood_bind ih (pathGood_ret _))
  unfold stepExpRProg
  dsimp only
  split
  · exact pathGood_ret _
  · exact pathGood_ret _
  · refine pathGood_bind (hall _ _) ?_
    exact pathGood_ite (fun _ => pathGood_ret _) (fun _ => askIntT_qlogq T σ _ _ (pathGood_ret _))

theorem paramT_qlogq (s : Step n) (hreg : IsRegularTower (T.snoc s)) (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc s).D⟩; IsQLogForm f) {M : ℕ}
    (g : Fin M → Lvl (n + 1)) : PathGood (QLogQ T) σ (paramT.{u} T s f M g) := by
  cases s with
  | log u hu =>
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have hη : IsQLogForm (T.D u / u) := by
      have h1 := IsQLogForm.logDeriv (k := Lvl n) (1 : ℚ) hu
      rw [Rat.cast_one, one_mul] at h1
      exact h1
    exact pathGood_bind (paramPrimXProg_good _ _ _ (askPrde_qlogq T σ) (askLiT_qlogq T σ)
      (askLdT_qlogq T σ) (T.D u / u) hη (fun a ha => hreg a ha)
      (fun c hc => qlog_log_descent T u hu hreg c hc) (ofL f) hf _) (pathGood_ret _)
  | exp b0 => exact paramExpXProg_qlogq T σ b0 hreg f hf g

/-- **`step_qlog` and `step_qlog_coeff`**: at a regular step, for a `QLogQ` question, under EVERY
strategy, every question the implementation asks one level down is `QLogQ`. -/
theorem stepImpl_qlogq (s : Step n) (hreg : IsRegularTower (T.snoc s)) (q : LQ (n + 1))
    (hq : QLogQ (T.snoc s) q) : ∀ q' ∈ (stepImpl.{u} T s q).path σ, QLogQ T q' := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  cases q with
  | int a =>
    cases s with
    | log u hu =>
      by_cases hL : T.isLogB = true
      · have e : stepImpl.{u} T (.log u hu) (.int a) =
            .ret (libOut (T.snoc (.log u hu)) (.int a)) := by simp [stepImpl, hL]
        rw [e]; intro q' hq'; cases hq'
      · have e : stepImpl.{u} T (.log u hu) (.int a) =
            (stepLogWProg T u hu (fun {_} => askLiT T) (fun {_} => askIntT T) a).bind
              fun r => .ret (intOut r) := by simp [stepImpl, hL]; rfl
        rw [e]
        exact pathGood_bind (stepLogWProg_qlogq T σ u hu a) (pathGood_ret _)
    | exp b0 =>
      by_cases hb : (T.snoc (.exp b0)).isLogBelowExpB = true
      · have e : stepImpl.{u} T (.exp b0) (.int a) =
            (stepExpRProg T b0 (fun {_} => askRdeET.{u} T b0) (fun {_} => askIntT T) a).bind
              fun r => .ret (intOut r) := by simp [stepImpl, hb]; rfl
        rw [e]
        have hT : T.IsLogBelowExp := (isLogBelowExpB_iff _).mp hb
        refine pathGood_bind (stepExpRProg_qlogq T σ b0 _ (fun i g' k hk q hq => ?_) a)
          (pathGood_ret _)
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hT, @qlog_int_mul_deriv (Lvl n) _ _ ⟨T.D⟩ i b0⟩
        · exact hk _ q hq
      · have e : stepImpl.{u} T (.exp b0) (.int a) =
            (stepExpRProg T b0 (fun {_} => askRdeT T b0) (fun {_} => askIntT T) a).bind
              fun r => .ret (intOut r) := by simp [stepImpl, hb]; rfl
        rw [e]
        refine pathGood_bind (stepExpRProg_qlogq T σ b0 _ (fun i g' k hk q hq => ?_) a)
          (pathGood_ret _)
        rcases List.mem_cons.mp hq with rfl | hq
        · trivial
        · exact hk _ q hq
  | li α η =>
    cases s with
    | log u hu =>
      by_cases hL : T.isLogB = true
      · have e : stepImpl.{u} T (.log u hu) (.li α η) =
            .ret (libOut (T.snoc (.log u hu)) (.li α η)) := by simp [stepImpl, hL]
        rw [e]; intro q' hq'; cases hq'
      · have e : stepImpl.{u} T (.log u hu) (.li α η) =
            (liFromParamProg (paramT.{u} T (.log u hu) 0 2 ![α, -η])).bind
              fun r => .ret (liOut r) := by simp [stepImpl, hL]; rfl
        rw [e]
        exact pathGood_bind (pathGood_bind (paramT_qlogq T σ _ hreg 0 (qlog_zero _) _)
          (pathGood_ret _)) (pathGood_ret _)
    | exp b0 =>
      let _ : Differential (Lvl n) := ⟨T.D⟩
      let g2 : Fin 2 → Frac (Lvl n) := ![ofL α, -ofL η]
      exact pathGood_bind (pathGood_bind (pathGood_bind
        (coreGProg_good _ (askPrde_qlogq (Q := PLDQ T) T σ) .exp (T.D b0) 0 g2
          (liReduceExp (T.D b0) g2) (liReduceExp_ratio T b0 g2)
          (fun c hc j => qlog_const_exp T b0 hreg c hc j)) (pathGood_ret _)) (pathGood_ret _))
        (pathGood_ret _)
  | rde c hs g' =>
    have e : stepImpl.{u} T s (.rde c hs g') =
        (rdeFromParamProg (paramT.{u} T s) (rdeCoeff (T.snoc s) c hs) g').bind
          fun r => .ret (rdeOut r) := by cases s <;> rfl
    rw [e]
    exact pathGood_bind (pathGood_bind (paramT_qlogq T σ s hreg _ (rdeCoeff_qlog _ c hs) _)
      (pathGood_ret _)) (pathGood_ret _)
  | pld η α => rw [show (stepImpl.{u} T s (.pld η α)).path σ = [] by cases s <;> rfl]; simp
  | prde g M rhs =>
    have e : stepImpl.{u} T s (.prde g M rhs) = (paramT.{u} T s g M rhs).bind
        fun r => .ret (prdeOut r) := by cases s <;> rfl
    rw [e]
    exact pathGood_bind (paramT_qlogq T σ s hreg g hq rhs) (pathGood_ret _)
  | ld α =>
    cases s with
    | log u hu =>
      exact pathGood_bind (ldLogProg_good T u hu hreg _ (askLdT_qlogq T σ) α hq) (pathGood_ret _)
    | exp b0 => exact pathGood_bind (ldExpProg_qlogq T σ b0 hreg α hq) (pathGood_ret _)
  | rdeE β γ => exact (stepImpl_rdeE_dv_qlogq T s hreg σ β γ).1 hq
  | dv γ => exact (stepImpl_rdeE_dv_qlogq T s hreg σ γ γ).2 hq

end QLog

/-! ## The level implementation (E4), assembled -/

/-- **`p11bImpl`: the concrete `LevelImpl`**, from the fields above. -/
def p11bImpl : LevelImpl.{u} where
  base := baseImpl.{u}
  step := fun T s => stepImpl.{u} T s
  base_sound := baseImpl_sound
  step_sound := fun T s hreg => stepImpl_sound T s hreg
  base_exact := baseImpl_exact
  step_exact := fun T s hreg => stepImpl_exact T s hreg
  base_decides := baseImpl_decides
  step_decides := fun T s hreg q => stepImpl_decides T s hreg q
  pld_open := fun T s η α σ => stepImpl_pld_open T s η α σ
  base_pld_open := baseImpl_pld_open

/-! ## `refines`: under the library oracle, the composed trees compute the library's outcomes

By induction on the tower, VALUE-level: `(implComp p11bImpl T q).eval (stratOf (oracleBelow T)) =
libOut T q` for every question. The library strategy one level down is `libS T` (`lift`, with
the library's outcomes below); its callbacks are the library's own (`runUW`, `drvs`, `logDeriv3`
with citations cut, `combFam`), which cite nothing on a regular tower at the questions asked. -/

section Refines

variable {n : ℕ} (T : Tower n)

/-- `runUW combFam` never cites on a regular tower (S26's argument: every cited question is ℚ-log,
and `combFam` decides those). -/
theorem runUW_ne_undecided (hreg : IsRegularTower T) (a : Lvl n) (qs : List (PLDQ T)) :
    runUW combFam T a ≠ .undecided qs := by
  intro h
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs
    (runUW_undecided (AlgebraicClosure ℚ) combFam combFam_correct T hreg a qs h).1
  exact not_cited_of_qlog T hreg q (runUW_qlog_all combFam T hreg a qs h q hq)
    (runUW_cited combFam T a qs h q hq)

/-- The drivers' LimitedIntegrate cites nothing on a regular tower. -/
theorem drvs_li_nil (hreg : IsRegularTower T) (f w : Lvl n) (r : LIAnswer (Lvl n)) (qs : List (PLDQ T))
    (h : (drvs combFam T).li f w = some (r, qs)) : qs = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
    not_cited_of_qlog T hreg q ((drvs_qlog combFam T hreg).2.1 f w r qs h q hq)
      ((drvs_allCited combFam T).2.1 f w r qs h q hq)

/-- **The library strategy one level down**: the library's checked outcome, else the leaf oracle. -/
def libS : Strategy (levelClass.{u} T) := fun q =>
  match libOut T q with
  | .ans a => if LChk T q a then some a else stratOf (levelOracle.{u} T) q
  | .no => none
  | .open_ => stratOf (levelOracle.{u} T) q

theorem libS_ans (hreg : IsRegularTower T) {q : LQ n} {a : LA T q} (h : libOut T q = .ans a) :
    libS.{u} T q = some a := by
  unfold libS; rw [h]; exact ite_eq_left (libOut_checked T hreg q a h)

theorem libS_no {q : LQ n} (h : libOut T q = .no) : libS.{u} T q = none := by
  unfold libS; rw [h]

theorem libS_open {q : LQ n} (h : libOut T q = .open_) :
    libS.{u} T q = stratOf (levelOracle.{u} T) q := by
  unfold libS; rw [h]

/-- The `int` callback is the library's run. -/
theorem downOf_libS (hreg : IsRegularTower T) : downOf T (libS.{u} T) = runUW combFam T := by
  funext a
  unfold downOf
  have hu := runUW_ne_undecided T hreg a
  have ht := runUW_total combFam combFam_correct T hreg a
  cases hr : runUW combFam T a with
  | int v logs roots =>
    rw [libS_ans T hreg (show libOut T (.int a) = .ans (some ⟨v, logs, roots⟩) by
      simp [libOut, hr, intOut])]; rfl
  | no => rw [libS_no T (show libOut T (.int a) = .no by simp [libOut, hr, intOut])]; rfl
  | undecided qs => exact absurd hr (hu qs)
  | internalError => exact absurd hr ht.1
  | notYetImplemented => exact absurd hr ht.2

/-- The `li` callback is the drivers' LimitedIntegrate. -/
theorem liOf_libS (hreg : IsRegularTower T) :
    liOf (Q := PLDQ T) T (libS.{u} T) = (drvs combFam T).li := by
  funext α η
  unfold liOf
  obtain ⟨r, qs, hr, hrf⟩ := drvs_li_total combFam combFam_correct T hreg α η
  have hqs := drvs_li_nil T hreg α η r qs hr
  subst hqs
  rw [hr]
  cases r with
  | sol b c =>
    rw [libS_ans T hreg (show libOut T (.li α η) = .ans (some (b, c)) by simp [libOut, hr, liOut])]
    rfl
  | no => rw [libS_no T (show libOut T (.li α η) = .no by simp [libOut, hr, liOut])]; rfl
  | fail => exact absurd rfl hrf

/-- The `prde` callback is the library's, citations cut. -/
theorem belowOf_libS (hreg : IsRegularTower T) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n) :
    belowOf (Q := PLDQ T) T (libS.{u} T) g M rhs = cutO ((drvs combFam T).param g M rhs) := by
  unfold belowOf
  cases h : prdeLib T g M rhs with
  | some a =>
    rw [libS_ans T hreg (show libOut T (.prde g M rhs) = .ans (some a) by simp [libOut, h])]
    rw [prdeLib_param T h]; rfl
  | none =>
    rw [libS_open T (show libOut T (.prde g M rhs) = .open_ by simp [libOut, h])]
    unfold prdeLib at h
    simp only [stratOf, levelOracle]
    unfold cutO uncited
    revert h
    rcases (drvs combFam T).param g M rhs with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> simp [prdeRet]

/-- The `ld` callback is the library's, citations cut. -/
theorem ldOf_libS (hreg : IsRegularTower T) (α : Lvl n) :
    ldOf (Q := PLDQ T) T (libS.{u} T) α = cutO (logDeriv3 combFam T α) := by
  unfold ldOf
  cases h : ldLib T α with
  | some a =>
    rw [libS_ans T hreg (show libOut T (.ld α) = .ans (some a) by simp [libOut, h])]
    unfold ldLib at h
    revert h
    rcases logDeriv3 combFam T α with _ | ⟨a', _ | ⟨q, l⟩⟩ <;> simp [cutO, uncited, ldRet, eq_comm]
  | none =>
    rw [libS_open T (show libOut T (.ld α) = .open_ by simp [libOut, h])]
    unfold ldLib at h
    simp only [stratOf, levelOracle]
    unfold cutO uncited
    revert h
    rcases logDeriv3 combFam T α with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> simp [ldRet]

/-- The leaf callback is `combFam` at the leaves the trees ask (`η = Db₀` of a regular exp step,
where `combFam`'s answers are correct, so checked). -/
theorem pldOf_libS (b0 : Lvl n) (hreg : IsRegularTower (T.snoc (.exp b0))) (α : Lvl n) :
    pldOf T (libS.{u} T) (T.D b0) α = combFam T (T.D b0) α := by
  unfold pldOf
  rw [libS_open T (show libOut T (.pld (T.D b0) α) = .open_ from rfl)]
  simp only [stratOf, levelOracle]
  have hc := combFam_correct T hreg.of_snoc (T.D b0) α (OracleSpec.not_radical_of_regular_exp T b0 hreg)
  beta_reduce at hc
  cases h : combFam T (T.D b0) α with
  | yes m z =>
    rw [h] at hc
    have : LChk T (.pld (T.D b0) α) (.yes m z) = true := by simpa [LChk] using hc
    simp [levelClass, this, pldRet]
  | no => simp [levelClass, LChk, h, pldRet]
  | undecided => simp [levelClass, LChk, pldRet]

end Refines

section Refines2

variable {n : ℕ} (T : Tower n)

theorem stratOf_plus_inr {P₀ P₁ : Problems} (O₀ : Oracle P₀) (O₁ : Oracle P₁) (q : P₁.Q) :
    stratOf (P := P₀.plus P₁) (fun x => match x with | .inl x => O₀ x | .inr x => O₁ x) (.inr q) =
      stratOf O₁ q := by
  dsimp only [stratOf]
  generalize O₁ q = o
  rcases o with _ | a
  · rfl
  · rfl

/-- **One level of the composition**: under the library oracle, a level's composed tree is its
step tree under `libS`, given the induction hypothesis one level down. -/
theorem implComp_snoc_eval (s : Step n)
    (ih : ∀ q', (implComp p11bImpl.{u} T q').eval (stratOf (oracleBelow.{u} T)) = libOut T q')
    (q : LQ (n + 1)) :
    (implComp p11bImpl.{u} (T.snoc s) q).eval (stratOf (oracleBelow.{u} (T.snoc s))) =
      (stepImpl.{u} T s q).eval (libS.{u} T) := by
  show (flatten (implComp p11bImpl.{u} T) (stepImpl.{u} T s q)).eval _ = _
  refine (eval_flatten _ _ _).trans ?_
  congr 1
  funext q'
  refine (lift_eq (implComp p11bImpl.{u} T) (stratOf (oracleBelow.{u} (T.snoc s))) q').trans ?_
  have hl : Strategy.left (P₀ := CompBelow.{u} T) (P₁ := levelClass.{u} T)
      (stratOf (oracleBelow.{u} (T.snoc s))) = stratOf (oracleBelow.{u} T) := by
    funext x
    simp only [Strategy.left, stratOf, oracleBelow]
    split <;> simp only []
  have hr : stratOf (P := CompBelow.{u} (T.snoc s)) (oracleBelow.{u} (T.snoc s)) (Sum.inr q') =
      stratOf (levelOracle.{u} T) q' := stratOf_plus_inr (oracleBelow.{u} T) (levelOracle.{u} T) q'
  have h1 : (implComp p11bImpl.{u} T q').eval
      (Strategy.left (P₀ := CompBelow.{u} T) (P₁ := levelClass.{u} T)
        (stratOf (oracleBelow.{u} (T.snoc s)))) = libOut T q' := by rw [hl]; exact ih q'
  rw [h1]
  unfold libS
  rcases libOut T q' with a | _ | _
  · show (if (levelClass.{u} T).chk q' a = true then some a else _) =
      (if LChk T q' a = true then some a else stratOf (levelOracle.{u} T) q')
    by_cases hc : LChk T q' a = true
    · exact (ite_eq_left hc).trans (ite_eq_left hc).symm
    · exact (ite_eq_right hc).trans (hr.trans (ite_eq_right hc).symm)
  · rfl
  · exact hr

/-- At a ℚ-log coefficient the library's RDE answers `sol` or `no`. -/
theorem rdeFromParam_qlog (hreg : IsRegularTower T) (f g : Lvl n)
    (hf : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm f) :
    (∃ y, rdeFromParam (drvs combFam T).param f g = .sol y) ∨
      rdeFromParam (drvs combFam T).param f g = .no := by
  obtain ⟨a, ha, -⟩ := prdeLib_spec.{0} T hreg f 1 ![g] hf
  rw [rdeFromParam_eq_tail, prdeLib_param T ha]
  exact rdeTail_nil a

/-- The exp step's RDE callback is the library's at the coefficients `i·Db₀`. -/
theorem rdeOfExp_libS (b0 : Lvl n) (hreg : IsRegularTower T) (hD : T.D b0 ≠ 0) (i : ℤ) (g' : Lvl n) :
    rdeOfExp T (libS.{u} T) b0 ((i : Lvl n) * T.D b0) g' =
      rdeFromParam (drvs combFam T).param ((i : Lvl n) * T.D b0) g' := by
  have hc : rdeCoeff T ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] = (i : Lvl n) * T.D b0 := by
    rw [mul_div_assoc, div_self hD, mul_one]
    simp only [rdeCoeff, List.map_nil, List.sum_nil, add_zero]
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  unfold rdeOfExp
  rcases rdeFromParam_qlog T hreg ((i : Lvl n) * T.D b0) g'
    (@qlog_int_mul_deriv (Lvl n) _ _ ⟨T.D⟩ i b0) with ⟨y, hy⟩ | hy
  · rw [libS_ans T hreg (show libOut T (.rde ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] g') =
      .ans (some y) by simp [libOut, hc, hy, rdeOut]), hy]; rfl
  · rw [libS_no T (show libOut T (.rde ((i : Lvl n) * T.D b0 / T.D b0 * b0) [] g') = .no by
      simp [libOut, hc, hy, rdeOut]), hy]; rfl

/-- On a P11a tower `runUW` is P11a's run. -/
theorem runUW_eq_core : ∀ {n : ℕ} (T : Tower n), T.IsLogBelowExp →
    runUW combFam T = runUcoreWith combFam T
  | 0, .base, _ => rfl
  | _, .snoc T' (.log u hu), hT => by
    have hT' : T'.IsLogTower := hT
    have hL : T'.isLogB = true := (Tower.isLogB_iff T').mpr hT'
    funext f
    show (if T'.isLogB then _ else _) = (if T'.isLogB then _ else _)
    rw [ite_eq_left hL, ite_eq_left hL]
  | _, .snoc T' (.exp b0), hT => by
    have hb : (T'.snoc (.exp b0)).isLogBelowExpB = true := (isLogBelowExpB_iff _).mpr hT
    funext f
    show (if (T'.snoc (.exp b0)).isLogBelowExpB then _ else _) = _
    rw [ite_eq_left hb]

/-- **`int`'s step under `libS` is the library's run.** -/
theorem stepImpl_int_lib (s : Step n) (hreg : IsRegularTower (T.snoc s)) (a : Lvl (n + 1)) :
    (stepImpl.{u} T s (.int a)).eval (libS.{u} T) = libOut (T.snoc s) (.int a) := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  cases s with
  | log u hu =>
    by_cases hL : T.isLogB = true
    · have e : stepImpl.{u} T (.log u hu) (.int a) = .ret (libOut (T.snoc (.log u hu)) (.int a)) := by
        simp [stepImpl, hL]
      rw [e]; rfl
    · have e : stepImpl.{u} T (.log u hu) (.int a) =
          (stepLogWProg T u hu (fun {_} => askLiT T) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by simp [stepImpl, hL]; rfl
      rw [e]
      refine (Prog.eval_bind _ _ _).trans ?_
      show intOut _ = intOut (runUW combFam (T.snoc (.log u hu)) a)
      rw [stepLogWProg_eval (σ := libS.{u} T) T u hu (fun {_} => askLiT T) (fun {_} => askIntT T)
        (li := liOf T (libS.{u} T)) (down := downOf T (libS.{u} T)) (fun _ _ _ => rfl)
        (fun _ _ => rfl), liOf_libS T hreg', downOf_libS T hreg']
      congr 1
      show _ = (if T.isLogB then _ else _)
      rw [ite_eq_right hL]
  | exp b0 =>
    have hD := D_b0_ne_zero T hreg
    by_cases hb : (T.snoc (.exp b0)).isLogBelowExpB = true
    · have hT : T.IsLogBelowExp := (isLogBelowExpB_iff _).mp hb
      have e : stepImpl.{u} T (.exp b0) (.int a) =
          (stepExpRProg T b0 (fun {_} => askRdeET.{u} T b0) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by simp [stepImpl, hb]; rfl
      rw [e]
      refine (Prog.eval_bind _ _ _).trans ?_
      show intOut _ = intOut (runUW combFam (T.snoc (.exp b0)) a)
      rw [stepExpRProg_eval (σ := libS.{u} T) T b0 (fun {_} => askRdeET.{u} T b0)
        (fun {_} => askIntT T) (rde := rdeEOf T (libS.{u} T)) (down := downOf T (libS.{u} T))
        (fun _ _ _ => rfl) (fun _ _ => rfl), downOf_libS T hreg', runUW_eq_core T hT,
        runUW_eq_core _ (show (T.snoc (.exp b0)).IsLogBelowExp from hT)]
      show _ = intOut (stepExpUWith combFam T b0 (runUcoreWith combFam T) a)
      rw [stepExpUWith_eq]
      congr 1
      refine stepExpR_congr b0 _ _ (fun i g' => ?_) _ a
      have hq : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm ((i : Lvl n) * T.D b0) :=
        @qlog_int_mul_deriv (Lvl n) _ _ ⟨T.D⟩ i b0
      have hne := rdeELib_ne_none T hT hreg' _ g' hq
      unfold rdeEOf
      cases hl : rdeELib T ((i : Lvl n) * T.D b0) g' with
      | none => exact absurd hl hne
      | some x =>
        rw [libS_ans T hreg' (show libOut T (.rdeE ((i : Lvl n) * T.D b0) g') = .ans (some x) by
          simp [libOut, rdeELeaf, hl])]
        unfold rdeELib at hl
        simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte] at hl
        revert hl
        rcases rdeXWith combFam T ((i : Lvl n) * T.D b0) g' with y | _ | qs | _ <;> simp [rdeERet] <;>
          intro h <;> subst h <;> rfl
    · have e : stepImpl.{u} T (.exp b0) (.int a) =
          (stepExpRProg T b0 (fun {_} => askRdeT T b0) (fun {_} => askIntT T) a).bind
            fun r => .ret (intOut r) := by simp [stepImpl, hb]; rfl
      rw [e]
      refine (Prog.eval_bind _ _ _).trans ?_
      show intOut _ = intOut (runUW combFam (T.snoc (.exp b0)) a)
      rw [stepExpRProg_eval (σ := libS.{u} T) T b0 (fun {_} => askRdeT T b0)
        (fun {_} => askIntT T) (rde := rdeOfExp T (libS.{u} T) b0) (down := downOf T (libS.{u} T))
        (fun i g' k => by
          simp only [askRdeT, rdeOfExp, Prog.eval]
          rw [mul_div_assoc, div_self hD, mul_one]) (fun _ _ => rfl), downOf_libS T hreg']
      congr 1
      show _ = (if (T.snoc (.exp b0)).isLogBelowExpB then _ else _)
      rw [ite_eq_right hb]
      exact stepExpR_congr b0 _ _ (fun i g' => rdeOfExp_libS T b0 hreg' hD i g') _ a

end Refines2

section Refines3

variable {n : ℕ} (T : Tower n)

theorem prdeOut_uncited {Q : Type} {M : ℕ} (x : Option (ParamRdeAns (Lvl n) M × List Q)) :
    prdeOut x = match uncited x with | some a => .ans (some a) | none => .open_ := by
  rcases x with _ | ⟨a, _ | _⟩ <;> rfl

theorem ldOut_uncited {Q : Type} (x : Option (LogDerivAns (Lvl n) × List Q)) :
    ldOut x = match uncited x with | some a => .ans (some a) | none => .open_ := by
  rcases x with _ | ⟨a, _ | _⟩ <;> rfl

theorem uncited_liftAns {X : Type} (s : Step n) (x : Option (X × List (PLDQ T))) :
    uncited (liftAns T s x) = uncited x := by
  rcases x with _ | ⟨a, _ | _⟩ <;> rfl

/-- **The step's `prde` tree under `libS` cites exactly where the library does, and agrees with it
otherwise** (obligation 5, through the cut lemmas). -/
theorem paramT_lib (s : Step n) (hreg : IsRegularTower (T.snoc s)) (f : Lvl (n + 1)) {M : ℕ}
    (g : Fin M → Lvl (n + 1)) :
    uncited ((paramT.{u} T s f M g).eval (libS.{u} T)) = prdeLib (T.snoc s) f M g := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  let _ : Differential (Lvl n) := ⟨T.D⟩
  rw [paramT_eval]
  cases s with
  | log u hu =>
    simp only [paramB]
    have hX : paramPrimX (T.D u / u) (liOf (Q := PLDQ T) T (libS.{u} T)) (ldOf (Q := PLDQ T) T (libS.{u} T))
        (belowOf (Q := PLDQ T) T (libS.{u} T)) (ofL f) (fun i => ofL (g i)) =
        cutO (paramPrimX (T.D u / u) (drvs combFam T).li (logDeriv3 combFam T) (drvs combFam T).param
          (ofL f) (fun i => ofL (g i))) := by
      rw [liOf_libS T hreg',
        show ldOf (Q := PLDQ T) T (libS.{u} T) = fun α => cutO (logDeriv3 combFam T α) from
          funext (ldOf_libS T hreg'),
        show belowOf (Q := PLDQ T) T (libS.{u} T) =
          fun g M rhs => cutO ((drvs combFam T).param g M rhs)
          from funext fun g => funext fun M => funext fun rhs => belowOf_libS T hreg' g M rhs]
      refine paramPrimX_cut _ _ _ _ (fun α η => ?_) _ _
      obtain ⟨r, qs, hr, -⟩ := drvs_li_total combFam combFam_correct T hreg' α η
      have hqs := drvs_li_nil T hreg' α η r qs hr
      subst hqs
      rw [hr]; rfl
    exact ((uncited_liftAns T _ _).trans ((congrArg uncited hX).trans (uncited_cutO _))).trans
      (prdeLib_log T u hu f g).symm
  | exp b0 =>
    simp only [paramB]
    have hY : paramExpX (orcAt T (pldOf T (libS.{u} T))) T b0 (belowOf (Q := PLDQ T) T (libS.{u} T)) f g =
        paramExpXE T b0 (combFam T) (fun g M rhs => cutO ((drvs combFam T).param g M rhs)) f g := by
      rw [paramExpX_eq, orcAt_self,
        paramExpXE_congr T b0 _ (combFam T) _ (fun α => .inl (pldOf_libS T b0 hreg α))]
      congr 1
      funext g M rhs
      exact belowOf_libS T hreg' g M rhs
    have hlib : prdeLib (T.snoc (.exp b0)) f M g =
        uncited (paramExpXE T b0 (combFam T) (drvs combFam T).param f g) := by
      unfold prdeLib
      rw [show (drvs combFam (T.snoc (.exp b0))).param f M g =
        paramExpXE T b0 (combFam T) (drvs combFam T).param f g from rfl]
      rcases paramExpXE T b0 (combFam T) (drvs combFam T).param f g with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> rfl
    exact ((congrArg uncited hY).trans (paramExpXE_cut T b0 (combFam T) _ f g)).trans hlib.symm

theorem stepImpl_prde_lib (s : Step n) (hreg : IsRegularTower (T.snoc s)) (g : Lvl (n + 1)) (M : ℕ)
    (rhs : Fin M → Lvl (n + 1)) :
    (stepImpl.{u} T s (.prde g M rhs)).eval (libS.{u} T) = libOut (T.snoc s) (.prde g M rhs) := by
  have e : stepImpl.{u} T s (.prde g M rhs) = (paramT.{u} T s g M rhs).bind
      fun r => .ret (prdeOut r) := by cases s <;> rfl
  rw [e]
  refine (Prog.eval_bind _ _ _).trans ?_
  show prdeOut _ = _
  rw [prdeOut_uncited, paramT_lib T s hreg]
  simp only [libOut]
  cases prdeLib (T.snoc s) g M rhs <;> rfl

theorem stepImpl_rde_lib (s : Step n) (hreg : IsRegularTower (T.snoc s)) (c : Lvl (n + 1))
    (hs : List (ℚ × Lvl (n + 1))) (g' : Lvl (n + 1)) :
    (stepImpl.{u} T s (.rde c hs g')).eval (libS.{u} T) = libOut (T.snoc s) (.rde c hs g') := by
  have e : stepImpl.{u} T s (.rde c hs g') =
      (rdeFromParamProg (paramT.{u} T s) (rdeCoeff (T.snoc s) c hs) g').bind
        fun r => .ret (rdeOut r) := by cases s <;> rfl
  rw [e]
  refine (Prog.eval_bind _ _ _).trans ?_
  obtain ⟨a, ha, -⟩ := prdeLib_spec.{0} (T.snoc s) hreg (rdeCoeff (T.snoc s) c hs) 1 ![g']
    (rdeCoeff_qlog _ c hs)
  have h1 := paramT_lib T s hreg (rdeCoeff (T.snoc s) c hs) ![g']
  rw [ha] at h1
  show rdeOut _ = rdeOut (rdeFromParam (drvs combFam (T.snoc s)).param (rdeCoeff (T.snoc s) c hs) g')
  rw [rdeFromParamProg, Prog.eval_bind, uncited_eq_some h1, rdeFromParam_eq_tail,
    prdeLib_param _ ha]
  rfl

theorem stepImpl_ld_lib (s : Step n) (hreg : IsRegularTower (T.snoc s)) (α : Lvl (n + 1)) :
    (stepImpl.{u} T s (.ld α)).eval (libS.{u} T) = libOut (T.snoc s) (.ld α) := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  cases s with
  | log u hu =>
    have e : stepImpl.{u} T (.log u hu) (.ld α) = (ldLogProg T u hu (fun {_} => askLdT T) α).bind
        fun r => .ret (ldOut r) := rfl
    rw [e]
    refine (Prog.eval_bind _ _ _).trans ?_
    show ldOut _ = _
    rw [ldOut_uncited, ldLogProg_eval T u hu (fun {_} => askLdT T) (σ := libS.{u} T)
      (ld := ldOf T (libS.{u} T)) (fun _ _ => rfl),
      show ldOf (Q := PLDQ T) T (libS.{u} T) = ldOf (Q := PLDQ T) T (libStrat.{u} T) from
        funext fun a => (ldOf_libS T hreg' a).trans (ldOf_libStrat T a).symm,
      ← ldLogProg_eval T u hu (fun {_} => askLdT T) (σ := libStrat.{u} T)
        (ld := ldOf T (libStrat.{u} T)) (fun _ _ => rfl), ldLogProg_lib]
    simp only [libOut]
    cases ldLib (T.snoc (.log u hu)) α <;> rfl
  | exp b0 =>
    have e : stepImpl.{u} T (.exp b0) (.ld α) = (ldExpProg T b0 (fun {_} => askPldT T) α).bind
        fun r => .ret (ldOut r) := rfl
    rw [e]
    refine (Prog.eval_bind _ _ _).trans ?_
    show ldOut _ = _
    have hc : ldExpStep T b0 (pldOf T (libS.{u} T)) α = ldExpStep T b0 (combFam T) α := by
      unfold ldExpStep
      simp only [pldOf_libS T b0 hreg]
    rw [ldOut_uncited, ldExpProg_eval T b0 (fun {_} => askPldT T) (askPldT_asksPld T _), hc,
      show combFam T = pldOf T (libStrat.{u} T) from rfl,
      ← ldExpProg_eval T b0 (fun {_} => askPldT T) (askPldT_asksPld T (libStrat.{u} T)),
      ldExpProg_lib]
    simp only [libOut]
    cases ldLib (T.snoc (.exp b0)) α <;> rfl

end Refines3

section Refines4

variable {n : ℕ} (T : Tower n)

theorem libS_checked : Checked (libS.{u} T) := by
  intro q a h
  unfold libS at h
  split at h
  · rename_i a' ha
    split_ifs at h with hc
    · cases h; exact hc
    · exact stratOf_checked _ q a h
  · cases h
  · exact stratOf_checked _ q a h

theorem stepImpl_li_lib (s : Step n) (hreg : IsRegularTower (T.snoc s)) (α η : Lvl (n + 1)) :
    (stepImpl.{u} T s (.li α η)).eval (libS.{u} T) = libOut (T.snoc s) (.li α η) := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  cases s with
  | log u hu =>
    by_cases hL : T.isLogB = true
    · have e : stepImpl.{u} T (.log u hu) (.li α η) = .ret (libOut (T.snoc (.log u hu)) (.li α η)) := by
        simp [stepImpl, hL]
      rw [e]; rfl
    · have e : stepImpl.{u} T (.log u hu) (.li α η) =
          (liFromParamProg (paramT.{u} T (.log u hu) 0 2 ![α, -η])).bind fun r => .ret (liOut r) := by
        simp [stepImpl, hL]; rfl
      rw [e]
      refine (Prog.eval_bind _ _ _).trans ?_
      obtain ⟨a, ha, -⟩ := prdeLib_spec.{0} (T.snoc (.log u hu)) hreg 0 2 ![α, -η] (qlog_zero _)
      have h1 := paramT_lib T (.log u hu) hreg 0 ![α, -η]
      rw [ha] at h1
      have hli : (drvs combFam (T.snoc (.log u hu))).li α η = liFromParam (some (a, [])) := by
        show (if T.isLogB then _ else _) = _
        rw [ite_eq_right hL]
        exact congrArg liFromParam (prdeLib_param _ ha)
      show liOut _ = liOut ((drvs combFam (T.snoc (.log u hu))).li α η)
      rw [liFromParamProg_eval, uncited_eq_some h1, hli]
  | exp b0 =>
    let _ : Differential (Lvl n) := ⟨T.D⟩
    let g2 : Fin 2 → Frac (Lvl n) := ![ofL α, -ofL η]
    let cp := coreGProg (Q := PLDQ T) (fun {_} => askPrde T) .exp (T.D b0) 0 g2 (liReduceExp (T.D b0) g2)
    have e : stepImpl.{u} T (.exp b0) (.li α η) =
        (liFromParamProg (cp.bind fun r =>
          .ret (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) r))).bind
        fun r => .ret (liOut r) := rfl
    -- the tree's coreG run is the library's, citations cut
    have hX : cp.eval (libS.{u} T) = cutO (paramExpLI (T.D b0) (drvs combFam T).param g2) := by
      rw [coreGProg_eval _ (askPrde_asksBelow T (libS.{u} T)),
        show belowOf (Q := PLDQ T) T (libS.{u} T) =
          fun g M rhs => cutO ((drvs combFam T).param g M rhs)
          from funext fun g => funext fun M => funext fun rhs => belowOf_libS T hreg' g M rhs,
        coreG_cut]
      rfl
    -- `libS` decides the tree (it is checked, and answers every `prde` the tree asks), so the cut
    -- removes nothing
    have hcg := coreGProg_good (Good := CoeffGood T) (σ := libS.{u} T) (fun {_} => askPrde T)
      (askPrde_good (Q := PLDQ T) T (libS.{u} T)) .exp (T.D b0) 0 g2 (liReduceExp (T.D b0) g2)
      (liReduceExp_ratio T b0 g2) (fun c hc j => qlog_const_exp T b0 hreg c hc j)
    have hdec : DecisiveOn (libS.{u} T) (stepImpl.{u} T (.exp b0) (.li α η)) := by
      rw [e]
      intro q hq
      rcases mem_path_bind hq with hq | hq
      · rcases mem_path_bind hq with hq | hq
        · rcases mem_path_bind hq with hq | hq
          · have hgood := hcg q hq
            have hprde : ∃ g M rhs, q = LQ.prde g M rhs := by
              have := coreGProg_good (Good := fun q => ∃ g M rhs, q = LQ.prde g M rhs)
                (σ := libS.{u} T) (Cb := fun _ => True) (fun {_} => askPrde T)
                (fun {R} g M rhs k _ hk q hq => by
                  rcases List.mem_cons.mp hq with rfl | hq
                  · exact ⟨g, M, rhs, rfl⟩
                  · exact hk q hq) .exp (T.D b0) 0 g2 (liReduceExp (T.D b0) g2)
                (liReduceExp_ratio T b0 g2) (fun c hc j => trivial) q hq
              exact this
            obtain ⟨g, M, rhs, rfl⟩ := hprde
            obtain ⟨a, ha, -⟩ := prdeLib_spec.{0} T hreg' g M rhs hgood
            rw [libS_ans T hreg' (show libOut T (.prde g M rhs) = .ans (some a) by simp [libOut, ha])]
            exact Option.some_ne_none _
          · cases hq
        · cases hq
      · cases hq
    have hdd := stepImpl_li_decides T (.exp b0) hreg α η trivial (fun _ _ h => by cases h)
      (libS.{u} T) (libS_checked T) hdec
    rw [e] at hdd ⊢
    have hval : ((liFromParamProg (cp.bind fun r =>
        Prog.ret (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) r))).bind
          fun r => Prog.ret (liOut r)).eval (libS.{u} T) =
        liOut (liFromParam (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0)
          (cutO (paramExpLI (T.D b0) (drvs combFam T).param g2)))) :=
      (Prog.eval_bind _ _ _).trans (congrArg liOut ((liFromParamProg_eval _).trans
        (congrArg liFromParam ((Prog.eval_bind _ _ _).trans (congrArg (liftAns T (.exp b0)) hX)))))
    have hdd' : liOut (liFromParam (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0)
        (cutO (paramExpLI (T.D b0) (drvs combFam T).param g2)))) ≠ .open_ := by
      intro ho
      rcases hdd with ⟨a, ha, -⟩ | ha
      · exact absurd (hval.symm.trans ha) (by rw [ho]; exact nofun)
      · exact absurd (hval.symm.trans ha) (by rw [ho]; exact nofun)
    refine hval.trans ?_
    have hun : cutO (paramExpLI (T.D b0) (drvs combFam T).param g2) =
        paramExpLI (T.D b0) (drvs combFam T).param g2 := by
      revert hdd'
      unfold cutO uncited
      rcases paramExpLI (T.D b0) (drvs combFam T).param g2 with _ | ⟨x, _ | ⟨q, l⟩⟩
      · intro h; exact absurd rfl h
      · intro _; rfl
      · intro h; exact absurd rfl h
    refine (congrArg (fun x : Option (ParamRdeAns (Frac (Lvl n)) 2 × List (PLDQ T)) =>
      liOut (Q := PLDQ (T.snoc (.exp b0))) (liFromParam (n := n + 1)
        (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) x))) hun).trans ?_
    show _ = liOut ((drvs combFam (T.snoc (.exp b0))).li α η)
    rw [drvs_li_exp_eq]
    have hg : (fun i => ofL (![α, -η] i)) = g2 := by funext i; fin_cases i <;> rfl
    simp only [↓reduceIte, hg]
    rfl

end Refines4

/-! ## P11a's RDE stages are insensitive to WHICH questions a lower `undecided` cites

Under the library strategy, a lower `rdeE` question the library cites is passed through and read
as `undecided []`, where the library's run sees `undecided qs`. Every stage treats the two alike:
its answer is the same, or `undecided` in both. -/

section Congr

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {A Q : Type}

/-- Equal, or `undecided` on both sides (with any questions). -/
def R3 (x y : Ans3 A Q) : Prop := x = y ∨ ∃ q q', x = .undecided q ∧ y = .undecided q'
def RS (x y : SolOutU A Q) : Prop := x = y ∨ ∃ q q', x = .undecided q ∧ y = .undecided q'

theorem R3.refl (x : Ans3 A Q) : R3 x x := .inl rfl
theorem RS.refl (x : SolOutU A Q) : RS x x := .inl rfl

theorem all_map_R3 {ι : Type} (c1 c2 : ι → Ans3 A Q) (h : ∀ i, R3 (c1 i) (c2 i)) :
    ∀ xs : List ι, R3 (Ans3.all (xs.map c1)) (Ans3.all (xs.map c2))
  | [] => .inl rfl
  | i :: xs => by
    have ih := all_map_R3 c1 c2 h xs
    simp only [List.map_cons, Ans3.all]
    rcases h i with he | ⟨q, q', h1, h2⟩
    · rw [he]
      rcases ih with he' | ⟨r, r', h1', h2'⟩
      · rw [he']; exact .inl rfl
      · rw [h1', h2']
        rcases c2 i with _ | _ | _ <;> simp only [] <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
    · rw [h1, h2]
      rcases ih with he' | ⟨r, r', h1', h2'⟩
      · rw [he']
        rcases Ans3.all (xs.map c2) with _ | _ | _ <;> simp only [] <;>
          first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
      · rw [h1', h2']; exact .inr ⟨_, _, rfl, rfl⟩

theorem cancelExpLoopX_congr (η₀ b : K) (r1 r2 : K → K → Ans3 K Q) (h : ∀ x y, R3 (r1 x y) (r2 x y)) :
    ∀ (fuel : ℕ) (c : Poly K) (m : ℤ) (acc : Poly K),
      RS (cancelExpLoopX η₀ b r1 fuel c m acc) (cancelExpLoopX η₀ b r2 fuel c m acc)
  | 0, _, _, _ => .inl rfl
  | fuel + 1, c, m, acc => by
    simp only [cancelExpLoopX]
    split_ifs
    · exact .inl rfl
    · exact .inl rfl
    · rcases h (b + (c.natDegree : K) * η₀) c.leadingCoeff with he | ⟨q, q', h1, h2⟩
      · rw [he]
        rcases r2 (b + (c.natDegree : K) * η₀) c.leadingCoeff with s | _ | _ <;> simp only []
        · split_ifs
          · exact cancelExpLoopX_congr η₀ b r1 r2 h fuel _ _ _
          · exact .inl rfl
        · exact .inl rfl
        · exact .inl rfl
      · rw [h1, h2]; exact .inr ⟨_, _, rfl, rfl⟩

theorem cancelExpStageX_congr (ask : K → Q) (η₀ b : K) (ansb : ExpLogDerivAns K)
    (i1 i2 : Ans3 (Poly K) Q) (hi : R3 i1 i2) (r1 r2 : K → K → Ans3 K Q)
    (h : ∀ x y, R3 (r1 x y) (r2 x y)) (c : Poly K) (m : ℤ) :
    RS (cancelExpStageX ask η₀ b ansb i1 r1 c m) (cancelExpStageX ask η₀ b ansb i2 r2 c m) := by
  unfold cancelExpStageX
  rcases ansb with ⟨s, z⟩ | _ | _ <;> simp only []
  · split_ifs
    · exact .inl rfl
    · rcases hi with he | ⟨q, q', h1, h2⟩
      · rw [he]; exact .inl rfl
      · rw [h1, h2]; exact .inr ⟨_, _, rfl, rfl⟩
  · exact cancelExpLoopX_congr η₀ b r1 r2 h _ c m 0
  · rcases cancelExpLoopX_congr η₀ b r1 r2 h (c.natDegree + 2) c m 0 with he | ⟨q, q', h1, h2⟩
    · rw [he]; exact .inl rfl
    · rw [h1, h2]; exact .inr ⟨_, _, rfl, rfl⟩

omit [Differential K] in
theorem intExpX_congr (η₀ b : K) (m : ℤ) (z : K) (r1 r2 : K → K → Ans3 K Q)
    (h : ∀ x y, R3 (r1 x y) (r2 x y)) (d1 d2 : K → Ans3 K Q) (hd : ∀ x, R3 (d1 x) (d2 x))
    (c : Poly K) (k : ℤ) : R3 (intExpX η₀ b m z r1 d1 c k) (intExpX η₀ b m z r2 d2 c k) := by
  unfold intExpX
  simp only []
  rcases all_map_R3
      (fun i : ℕ => if c.coeff i = 0 then (Ans3.some 0 : Ans3 K Q) else
        if ((i : ℤ) + m = 0) then d1 (z * c.coeff i) else r1 ((((i : ℤ) + m : ℤ) : K) * η₀) (z * c.coeff i))
      (fun i : ℕ => if c.coeff i = 0 then (Ans3.some 0 : Ans3 K Q) else
        if ((i : ℤ) + m = 0) then d2 (z * c.coeff i) else r2 ((((i : ℤ) + m : ℤ) : K) * η₀) (z * c.coeff i))
      (fun i => by
        split_ifs
        · exact R3.refl _
        · exact hd _
        · exact h _ _) (List.range (c.natDegree + 1)) with he | ⟨q, q', h1, h2⟩
  · rw [he]; exact .inl rfl
  · rw [h1, h2]; exact .inr ⟨_, _, rfl, rfl⟩

theorem cancelExpZeroX_congr (η₀ : K) (r1 r2 : K → K → Ans3 K Q) (h : ∀ x y, R3 (r1 x y) (r2 x y))
    (d1 d2 : K → Ans3 K Q) (hd : ∀ x, R3 (d1 x) (d2 x)) (c : Poly K) (k : ℤ) :
    RS (cancelExpZeroX η₀ r1 d1 c k) (cancelExpZeroX η₀ r2 d2 c k) := by
  unfold cancelExpZeroX
  split_ifs
  · exact .inl rfl
  · exact .inl rfl
  · simp only []
    rcases all_map_R3
        (fun i : ℕ => if c.coeff i = 0 then (Ans3.some 0 : Ans3 K Q) else
          if i = 0 then d1 (c.coeff 0) else r1 ((i : K) * η₀) (c.coeff i))
        (fun i : ℕ => if c.coeff i = 0 then (Ans3.some 0 : Ans3 K Q) else
          if i = 0 then d2 (c.coeff 0) else r2 ((i : K) * η₀) (c.coeff i))
        (fun i => by
          split_ifs
          · exact R3.refl _
          · exact hd _
          · exact h _ _) (List.range (c.natDegree + 1)) with he | ⟨q, q', h1, h2⟩
    · rw [he]; exact .inl rfl
    · rw [h1, h2]; exact .inr ⟨_, _, rfl, rfl⟩

theorem spdeLoop_congr (tp : Poly K) (t1 t2 : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (h : ∀ b c m, RS (t1 b c m) (t2 b c m)) :
    ∀ (fuel : ℕ) (a b c : Poly K) (m : ℤ),
      RS (spdeLoop tp t1 fuel a b c m) (spdeLoop tp t2 fuel a b c m)
  | 0, _, _, _, _ => .inl rfl
  | fuel + 1, a, b, c, m => by
    simp only [spdeLoop]
    split_ifs
    all_goals first
      | exact .inl rfl
      | exact h _ _ _
      | (rcases spdeLoop_congr tp t1 t2 h fuel _ _ _ _ with he | ⟨q, q', h1, h2⟩
         · rw [he]; exact .inl rfl
         · rw [h1, h2]; exact .inr ⟨_, _, rfl, rfl⟩)

omit [DecidableEq K] [Differential K] in
theorem finishWith_congr (p : List Q) (x y : SolOutU (Poly K) Q) (h : RS x y) :
    RS (finishWith p x) (finishWith p y) := by
  rcases h with rfl | ⟨q, q', rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl, rfl⟩

end Congr

end Risch.S1

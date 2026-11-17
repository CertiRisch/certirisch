import Risch.Spec.Tower.Drivers
import Risch.QLog.Drv
import Risch.QLog.Param

/-!
# The integrator's transcendental core (S1), M3: amendment B's obligations

ADR 0036 §13.7. **Obligation 4** (`base`): at level 0 the library cites nothing, so `prdeLib` and
`ldLib` answer every question (`drvs_qlog`'s base case reduces the cited list to `[]` without the
ℚ-log hypothesis; `drvs_param_ne_none` / `logDeriv3_ne_none` give `some`). So `base` can answer
`prde` with exactly `prdeLib Tower.base …` and `ld` with `ldLib Tower.base α`, for EVERY question.

**Obligation 3** (`step_qlog_coeff`, per tree): the drivers' trees ask `prde`/`ld` one level down
only at ℚ-log coefficients, under EVERY strategy, given the parent question's ℚ-log coefficient.
These are the path forms of the site lemmas behind `drvs_qlog` (`coreG_qsQ`/`coreG_b0`,
`paramPrimX0_qsQ`/`ppR1_qlog`, `viaWeak_qsQ`, `paramExpX0_qlog`/`expBD_ratio_qlog`/
`qlog_const_exp`, `drvs_qlog`'s `logDeriv3` case/`qlog_log_descent`): the library's lemmas bound the
CITED questions of a run; these bound every question on the tree's path, whatever the answers.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde

/-- **Obligation 4, `prde`**: at level 0 the library's parametric answer cites nothing, for every
question, so `prdeLib` answers. -/
theorem prdeLib_base (g : Lvl 0) (M : ℕ) (rhs : Fin M → Lvl 0) :
    ∃ a, (drvs combFam Tower.base).param g M rhs = some (a, []) ∧
      prdeLib Tower.base g M rhs = some a := by
  have h := drvs_param_ne_none combFam combFam_correct Tower.base IsRegularTower.base g rhs
  obtain ⟨⟨a, qs⟩, hp⟩ := Option.ne_none_iff_exists'.mp h
  have hqs : qs = [] := by
    change (baseParamW g rhs).map (fun a => (a, [])) = some (a, qs) at hp
    obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp hp
    exact (congrArg Prod.snd he).symm
  subst hqs
  exact ⟨a, hp, by unfold prdeLib; rw [hp]⟩

/-- **Obligation 4, `ld`**: at level 0 `logDeriv3` cites nothing, so `ldLib` answers every
question. -/
theorem ldLib_base (α : Lvl 0) :
    ∃ a, logDeriv3 combFam Tower.base α = some (a, []) ∧ ldLib Tower.base α = some a := by
  have h := logDeriv3_ne_none combFam combFam_correct Tower.base IsRegularTower.base α
  obtain ⟨⟨a, qs⟩, hp⟩ := Option.ne_none_iff_exists'.mp h
  have hqs : qs = [] := by
    simp only [logDeriv3] at hp
    obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp hp
    exact (congrArg Prod.snd he).symm
  subst hqs
  exact ⟨a, hp, by unfold ldLib; rw [hp]⟩

/-- At level 0 the library's answers are checked answers (`base`'s answers pass `LChk`). -/
theorem prdeLib_base_checked (g : Lvl 0) (M : ℕ) (rhs : Fin M → Lvl 0) :
    ∃ a, prdeLib Tower.base g M rhs = some a ∧ LChk Tower.base (.prde g M rhs) (some a) = true := by
  obtain ⟨a, -, h⟩ := prdeLib_base g M rhs
  exact ⟨a, h, by simp [LChk, h]⟩

theorem ldLib_base_checked (α : Lvl 0) :
    ∃ a, ldLib Tower.base α = some a ∧ LChk Tower.base (.ld α) (some a) = true := by
  obtain ⟨a, hp, h⟩ := ldLib_base α
  refine ⟨a, h, ?_⟩
  cases a with
  | no => simp [LChk, h]
  | yes z =>
    have hs := logDeriv3_spec combFam combFam_correct Tower.base IsRegularTower.base α
    rw [hp] at hs
    simpa [LChk] using hs

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde Risch.QLog
open CompPoly (CPolynomial)
open scoped Differential

universe u

section PathGood

variable {P : Problems} {R S : Type} (Good : P.Q → Prop) (σ : Strategy P)

/-- Every question on the tree's path under σ is `Good`. -/
def PathGood (p : Prog P R) : Prop := ∀ q ∈ p.path σ, Good q

variable {Good σ}

theorem pathGood_ret (r : R) : PathGood Good σ (Prog.ret r : Prog P R) := fun _ h => by
  cases h

theorem pathGood_bind {p : Prog P R} {f : R → Prog P S} (hp : PathGood Good σ p)
    (hf : PathGood Good σ (f (p.eval σ))) : PathGood Good σ (p.bind f) := by
  intro q hq
  rw [Prog.path_bind] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hp q hq
  · exact hf q hq

theorem pathGood_ite {c : Prop} [Decidable c] {p p' : Prog P R} (hp : c → PathGood Good σ p)
    (hp' : ¬ c → PathGood Good σ p') : PathGood Good σ (if c then p else p') := by
  split
  · exact hp ‹_›
  · exact hp' ‹_›

end PathGood

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  {P : Problems} {Q : Type} {σ : Strategy P} {Good : P.Q → Prop}

/-- `askB` asks a `Good` question when the coefficient satisfies `Cb`, then continues with `below`'s
answer. -/
def AsksBGood (Good : P.Q → Prop) (askB : AskB K P Q) (σ : Strategy P)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (Cb : K → Prop) :
    Prop :=
  ∀ {R : Type} (g : K) (M : ℕ) (rhs : Fin M → K) (k : Option (ParamRdeAns K M × List Q) → Prog P R),
    Cb g → PathGood Good σ (k (below g M rhs)) → PathGood Good σ (askB g M rhs k)

variable (askB : AskB K P Q) {below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)}
  {Cb : K → Prop}

omit [CharZero K] [ToRat K] in
theorem expRoundsProg_good (hb : AsksBGood Good askB σ below Cb) (η₀ b₀ : K)
    (hC : ∀ j : ℕ, Cb (b₀ + (j : K) * η₀)) {m : ℕ} :
    ∀ (j : ℕ) (S : LStateX K m), PathGood Good σ (expRoundsProg askB η₀ b₀ j S)
  | 0, S => pathGood_ret _
  | j + 1, S => by
    refine hb _ _ _ _ (hC j) ?_
    split
    · exact pathGood_ret _
    · refine pathGood_ite (fun _ => pathGood_bind (expRoundsProg_good hb η₀ b₀ hC j _)
        (pathGood_ret _)) (fun _ => pathGood_ret _)

omit [CharZero K] [ToRat K] in
theorem primRoundsProg_good (hb : AsksBGood Good askB σ below Cb) (η₀ b₀ : K) (hC : Cb b₀)
    {m : ℕ} : ∀ (j : ℕ) (S : LStateX K m), PathGood Good σ (primRoundsProg askB η₀ b₀ j S)
  | 0, S => pathGood_ret _
  | j + 1, S => by
    refine hb _ _ _ _ hC ?_
    split
    · exact pathGood_ret _
    · refine pathGood_ite (fun _ => pathGood_bind (primRoundsProg_good hb η₀ b₀ hC j _)
        (pathGood_ret _)) (fun _ => pathGood_ret _)

/-- The rounds' increment: `η₀` for exp, `0` for prim. -/
def kindInc (κ : Kind) (η₀ : K) : K := match κ with
  | .exp => η₀
  | .prim => 0

omit [CharZero K] [ToRat K] in
theorem coreRoundsProg_good (hb : AsksBGood Good askB σ below Cb) (κ : Kind) (η₀ : K) {m : ℕ}
    (nBz : ℤ) (nB : ℕ) (fin : Poly K × Poly K × (Fin m → Poly K))
    (hC : ¬ nBz < 0 → ¬ 0 < fin.2.1.natDegree → ∀ j : ℕ, Cb (fin.2.1.coeff 0 + (j : K) * kindInc κ η₀)) :
    PathGood Good σ (coreRoundsProg askB κ η₀ nBz nB fin) := by
  unfold coreRoundsProg
  split_ifs with h1 h2
  · exact pathGood_ret _
  · exact pathGood_ret _
  · cases κ with
    | exp => exact expRoundsProg_good askB hb _ _ (hC h1 h2) _ _
    | prim => exact primRoundsProg_good askB hb _ _ (by simpa [kindInc] using hC h1 h2 0) _ _

theorem coreGProg_good (hb : AsksBGood Good askB σ below Cb) (κ : Kind) (η₀ : K) {m : ℕ}
    (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (hrat : letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsQLogForm (ofP ci.b / ofP ci.a))
    (hC : ∀ c : K, (letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsQLogForm (Frac.C c)) → ∀ j : ℕ, Cb (c + (j : K) * kindInc κ η₀)) :
    PathGood Good σ (coreGProg askB κ η₀ f g ci) := by
  unfold coreGProg
  dsimp only
  split
  · exact pathGood_ret _
  rename_i ha0
  split
  · exact pathGood_ret _
  rename_i hchk
  split
  · exact pathGood_ret _
  rename_i hfin
  refine pathGood_bind (coreRoundsProg_good askB hb κ η₀ _ _ _ fun hn hd => ?_) (pathGood_ret _)
  have hok : stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) = true := by
    cases hs : stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci)
    · exfalso; apply hchk
      rw [Bool.not_eq_true', Bool.and_eq_false_iff]
      exact Or.inr hs
    · rfl
  have h1 : (cFin κ η₀ ci).1 = 1 := by
    by_contra hne; exact hfin ⟨hne, not_lt.mp hn⟩
  exact hC _ (coreG_b0 κ η₀ ci ha0 hok h1 (Nat.eq_zero_of_not_pos hd) hrat)

end Generic


section Generic2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  {P : Problems} {Q : Type} {σ : Strategy P} {Good : P.Q → Prop}

/-- `askLi` asks a `Good` question (any arguments), then continues with `li`'s answer. -/
def AsksLiGood (Good : P.Q → Prop) (askLi : AskLi K P Q) (σ : Strategy P)
    (li : K → K → Option (LIAnswer K × List Q)) : Prop :=
  ∀ {R : Type} (α η : K) (k : Option (LIAnswer K × List Q) → Prog P R),
    PathGood Good σ (k (li α η)) → PathGood Good σ (askLi α η k)

/-- `askLd` asks a `Good` question when `α` satisfies `Cl`, then continues with `ld`'s answer. -/
def AsksLdGood (Good : P.Q → Prop) (askLd : AskLd K P Q) (σ : Strategy P)
    (ld : K → Option (LogDerivAns K × List Q)) (Cl : K → Prop) : Prop :=
  ∀ {R : Type} (α : K) (k : Option (LogDerivAns K × List Q) → Prog P R),
    Cl α → PathGood Good σ (k (ld α)) → PathGood Good σ (askLd α k)

variable (askB : AskB K P Q) (askLi : AskLi K P Q) (askLd : AskLd K P Q)
  {below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)}
  {li : K → K → Option (LIAnswer K × List Q)} {ld : K → Option (LogDerivAns K × List Q)}

omit [ToRat K] in
theorem viaWeakProg_good (tp q : Poly K)
    (solveP : Frac K → {m : ℕ} → (Fin m → Frac K) → Prog P (Option (ParamRdeAns (Frac K) m × List Q)))
    (hs : ∀ (f' : Frac K) {m : ℕ} (g' : Fin m → Frac K),
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsQLogForm f') →
      PathGood Good σ (solveP f' g'))
    (f : Frac K) (hf : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsQLogForm f)
    {m : ℕ} (g : Fin m → Frac K) : PathGood Good σ (viaWeakProg tp q solveP f g) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  unfold viaWeakProg
  dsimp only
  split
  · exact pathGood_ret _
  rename_i hq
  split
  · exact hs f g hf
  · exact pathGood_bind (hs _ _ (hf.sub_logDeriv hq)) (pathGood_ret _)

omit [Field K] [DecidableEq K] [CharZero K] [Differential K] in
theorem intLimProg_good (hl : AsksLiGood Good askLi σ li) (α η₀ : K) :
    PathGood Good σ (intLimProg askLi α η₀) := hl _ _ _ (pathGood_ret _)

/-- **`paramPrimX0`'s tree asks `ld` and `prde` only at ℚ-log coefficients** (path form of
`paramPrimX0_qsQ`; whatever the answers): `ld r₁` (K1-L7, `ppR1_qlog`), the rounds' `b₀`
(`coreG_b0`, descended by `hdesc`). -/
theorem paramPrimX0Prog_good (hb : AsksBGood Good askB σ below IsQLogForm)
    (hl : AsksLiGood Good askLi σ li) (hd : AsksLdGood Good askLd σ ld IsQLogForm)
    (η₀ : K) (hη : IsQLogForm η₀)
    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      ∀ a : Frac K, a′ = 0 → ∃ q : ℚ, a = (q : Frac K))
    (hdesc : ∀ c : K, (letI : Differential (Frac K) :=
      ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm (Frac.C c)) → IsQLogForm c)
    (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm f)
    {m : ℕ} (g : Fin m → Frac K) : PathGood Good σ (paramPrimX0Prog askB askLi askLd η₀ f g) := by
  unfold paramPrimX0Prog
  dsimp only
  split
  · exact pathGood_ret _
  rename_i hh
  refine pathGood_bind (pathGood_ite (fun _ => intLimProg_good askLi hl _ _)
    (fun _ => pathGood_ret _)) ?_
  refine pathGood_bind (pathGood_ite (fun hbd => hd _ _ (ppR1_qlog η₀ hη f g hreg hf hbd)
    (pathGood_ret _)) (fun _ => pathGood_ret _)) ?_
  have hcore : ∀ nB : ℤ, PathGood Good σ (coreGProg askB .prim η₀ f g
      ⟨ppA f g, ppB η₀ f g, ppG f g, ppH f g, nB.toNat⟩) := fun nB =>
    coreGProg_good askB hb .prim η₀ f g _ (by
      let _ : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      show IsQLogForm (ofP (ppB η₀ f g) / ofP (ppA f g))
      rw [pp_ratio η₀ f g hh]
      exact hf.sub_logDeriv (ofP_ne_zero_of hh))
      (fun c hc j => by simpa [kindInc] using hdesc c hc)
  split
  · split
    · split
      · exact pathGood_ret _
      · refine pathGood_bind (intLimProg_good askLi hl _ _) ?_
        split
        · exact pathGood_bind (hcore _) (pathGood_ret _)
        · exact pathGood_ret _
    · exact pathGood_bind (hcore _) (pathGood_ret _)
  · exact pathGood_ret _

/-- **`paramPrimX`'s tree asks `ld` and `prde` only at ℚ-log coefficients** (weak normalization
keeps `f` ℚ-log: `f − Dq/q`). -/
theorem paramPrimXProg_good [FastResultant K] (hb : AsksBGood Good askB σ below IsQLogForm)
    (hl : AsksLiGood Good askLi σ li) (hd : AsksLdGood Good askLd σ ld IsQLogForm)
    (η₀ : K) (hη : IsQLogForm η₀)
    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      ∀ a : Frac K, a′ = 0 → ∃ q : ℚ, a = (q : Frac K))
    (hdesc : ∀ c : K, (letI : Differential (Frac K) :=
      ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm (Frac.C c)) → IsQLogForm c)
    (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm f)
    {m : ℕ} (g : Fin m → Frac K) : PathGood Good σ (paramPrimXProg askB askLi askLd η₀ f g) :=
  viaWeakProg_good _ _ _ (fun f' _ g' hf' =>
    paramPrimX0Prog_good askB askLi askLd hb hl hd η₀ hη hreg hdesc f' hf' g') f hf g

end Generic2

section ExpGood

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n) {P : Problems} {σ : Strategy P} {Good : P.Q → Prop}

/-- `askPld` asks a `Good` question, then continues with the oracle's answer (the `pld` leaves are
not constrained by `step_qlog_coeff`). -/
def AsksPldGood (Good : P.Q → Prop) (askPld : AskPld n P) (σ : Strategy P)
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) : Prop :=
  ∀ {R : Type} (η α : Lvl n) (k : ExpLogDerivAns (Lvl n) → Prog P R),
    PathGood Good σ (k (elem η α)) → PathGood Good σ (askPld η α k)

variable (askPld : AskPld n P) {elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)}

theorem sdStageProg_good (hp : AsksPldGood Good askPld σ elem) {m : ℕ} (F : ExpND n m) :
    PathGood Good σ (sdStageProg T' b0 askPld F) := by
  unfold sdStageProg
  split
  · exact hp _ _ _ (pathGood_ret _)
  · exact pathGood_ret _

theorem bdStageProg_good (hp : AsksPldGood Good askPld σ elem) {m : ℕ} (E : ExpBD n m) :
    PathGood Good σ (bdStageProg T' b0 askPld E) := by
  unfold bdStageProg
  split
  · exact hp _ _ _ (pathGood_ret _)
  · exact pathGood_ret _

variable (askB : AskB (Lvl n) P (PLDQ T')) {below : BelowP T'}

/-- **`paramExpX0`'s tree asks `prde` only at ℚ-log coefficients** (path form of
`paramExpX0_qlog`): the rounds' `b₀ + j·η₀` (`expBD_ratio_qlog`, `coreG_b0`, `qlog_const_exp`). -/
theorem paramExpX0Prog_good (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (hp : AsksPldGood Good askPld σ elem)
    (hb : letI : Differential (Lvl n) := ⟨T'.D⟩; AsksBGood Good askB σ below IsQLogForm)
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    {m : ℕ} (g : Fin m → Lvl (n + 1)) :
    PathGood Good σ (paramExpX0Prog T' b0 askPld askB f g) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold paramExpX0Prog
  split
  · exact pathGood_ret _
  rename_i F hF
  refine pathGood_bind (sdStageProg_good T' b0 askPld hp F) ?_
  split
  · exact pathGood_ret _
  rename_i nS qs₁ _
  refine pathGood_bind (bdStageProg_good T' b0 askPld hp _) ?_
  split
  · exact pathGood_ret _
  refine pathGood_bind (coreGProg_good askB hb .exp (T'.D b0) _ _ _ ?_
    (fun c hc j => qlog_const_exp T' b0 hreg c hc j)) (pathGood_ret _)
  obtain ⟨-, hQ⟩ := expBD_ratio_qlog T' b0 f g F hF hf nS
  apply qlog_of_toRF_X
  let _ : Differential (RatFunc (Lvl n)) :=
    ⟨monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
      (Polynomial.C (T'.D b0) * Polynomial.X))⟩
  show IsQLogForm (Frac.toRFHom (ofP (expBD T' b0 F nS).B / ofP (expBD T' b0 F nS).A))
  rw [map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply, toRF_ofP, toRF_ofP, ← pm_id_eq,
    ← pm_id_eq]
  exact hQ

/-- **`paramExpX`'s tree asks `prde` only at ℚ-log coefficients.** -/
theorem paramExpXProg_good (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (hp : AsksPldGood Good askPld σ elem)
    (hb : letI : Differential (Lvl n) := ⟨T'.D⟩; AsksBGood Good askB σ below IsQLogForm)
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    {m : ℕ} (g : Fin m → Lvl (n + 1)) :
    PathGood Good σ (paramExpXProg T' b0 askPld askB f g) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  exact viaWeakProg_good _ _ _ (fun f' _ g' hf' =>
    paramExpX0Prog_good T' b0 askPld askB hreg hp hb (toL f') hf' (fun i => toL (g' i))) _ hf _

/-- **`logDeriv3`'s exp step asks only the `pld` leaf.** -/
theorem ldExpProg_good (hp : AsksPldGood Good askPld σ elem) (α : Lvl (n + 1)) :
    PathGood Good σ (ldExpProg T' b0 askPld α) := by
  unfold ldExpProg
  split
  · split
    · exact pathGood_ret _
    · exact hp _ _ _ (pathGood_ret _)
  · exact pathGood_ret _
  · exact pathGood_ret _

end ExpGood

section LogGood

variable {n : ℕ} (T' : Tower n) {P : Problems} {σ : Strategy P} {Good : P.Q → Prop}

/-- **`logDeriv3`'s log step asks `ld` only at a ℚ-log `r₀`** (path form of `drvs_qlog`'s third
clause): `α − Dz₁/z₁ = r₀` is a constant of ℚ-log form, so `r₀` descends (`qlog_log_descent`). -/
theorem ldLogProg_good (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (askLd : AskLd (Lvl n) P (PLDQ T'))
    {ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T'))}
    (hd : letI : Differential (Lvl n) := ⟨T'.D⟩; AsksLdGood Good askLd σ ld IsQLogForm)
    (α : Lvl (n + 1))
    (hα : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.log u hu)).D⟩; IsQLogForm α) :
    PathGood Good σ (ldLogProg T' u hu askLd α) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold ldLogProg
  split
  · rename_i z₁ rp hs
    split
    · exact pathGood_ret _
    rename_i hd0
    refine hd _ _ ?_ (pathGood_ret _)
    obtain ⟨hz, hrz⟩ := OracleSpec.stripG_some (CompPoly.CPolynomial.C (T'.D u / u))
      (α := ofL α) hs
    have hα' : @IsQLogForm (Frac (Lvl _)) _
        ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩ (ofL α) := hα
    have hq : @IsQLogForm (Frac (Lvl _)) _
        ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩ (ofP rp) := by
      rw [← hrz]
      exact @IsQLogForm.sub_logDeriv (Frac (Lvl _)) _ ⟨Frac.derivation _⟩ _ _ _ hα' hz
    have hrC : rp = CompPoly.CPolynomial.C (rp.coeff 0) := by
      apply CompPoly.CPolynomial.toPoly_injective
      have h0 : (CompPoly.CPolynomial.toPoly rp).natDegree = 0 := by
        rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact not_not.mp hd0
      rw [CompPoly.CPolynomial.C_toPoly, Polynomial.eq_C_of_natDegree_eq_zero h0,
        CompPoly.CPolynomial.coeff_toPoly]
    rw [hrC, OracleSpec.ofP_C'] at hq
    exact qlog_log_descent T' u hu hreg _ hq
  · exact pathGood_ret _
  · exact pathGood_ret _

end LogGood

/-! ## Obligation 3 at a tower level: `step_qlog_coeff` for the drivers' trees -/

section TowerGood

variable {n : ℕ} (T' : Tower n) {Q : Type}

/-- **`step_qlog_coeff`'s condition on a question asked one level down**: E5g's `QLogQ` on the
non-`pld` questions (amendment B, C.1: `prde g` needs ℚ-log `g`, `ld α` ℚ-log `α`, the others
nothing). `QLogQ` enters the library with E5g at M3; this is its non-`pld` part, case by case. -/
def CoeffGood (q : LQ n) : Prop := match q with
  | .prde g _ _ => letI : Differential (Lvl n) := ⟨T'.D⟩; IsQLogForm g
  | .ld α => letI : Differential (Lvl n) := ⟨T'.D⟩; IsQLogForm α
  | _ => True

theorem askPrde_good (σ : Strategy (levelClass.{u} T')) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    AsksBGood (CoeffGood T') (Q := Q) (fun {_} => askPrde T') σ (belowOf T' σ) IsQLogForm := by
  intro R g M rhs k hg hk q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hg
  · exact hk q hq

theorem askLiT_good (σ : Strategy (levelClass.{u} T')) :
    AsksLiGood (CoeffGood T') (Q := Q) (fun {_} => askLiT T') σ (liOf T' σ) := by
  intro R α η k hk q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · trivial
  · exact hk q hq

theorem askLdT_good (σ : Strategy (levelClass.{u} T')) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    AsksLdGood (CoeffGood T') (Q := Q) (fun {_} => askLdT T') σ (ldOf T' σ) IsQLogForm := by
  intro R α k hα hk q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hα
  · exact hk q hq

theorem askPldT_good (σ : Strategy (levelClass.{u} T')) :
    AsksPldGood (CoeffGood T') (fun {_} => askPldT T') σ (pldOf T' σ) := by
  intro R η α k hk q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · trivial
  · exact hk q hq

/-- **Obligation 3, a log level's `prde` tree** (`paramPrimX`): for a question `prde f M g` at
`T'.snoc (.log u hu)` with `QLogQ` (ℚ-log `f`), under EVERY strategy σ, every question the tree asks one
level down satisfies `CoeffGood` (`QLogQ` on non-`pld` questions). -/
theorem paramPrimXProg_qlog_coeff (u : Lvl n) (hu : u ≠ 0)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.log u hu)).D⟩; IsQLogForm f)
    {M : ℕ} (g : Fin M → Lvl (n + 1)) (σ : Strategy (levelClass.{u} T')) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ∀ q ∈ (paramPrimXProg (Q := Q) (fun {_} => askPrde T') (fun {_} => askLiT T')
      (fun {_} => askLdT T') (T'.D u / u) (ofL f) (fun i => ofL (g i))).path σ, CoeffGood T' q := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hη : IsQLogForm (T'.D u / u) := by
    have h1 := IsQLogForm.logDeriv (k := Lvl n) (1 : ℚ) hu
    rw [Rat.cast_one, one_mul] at h1
    exact h1
  exact paramPrimXProg_good _ _ _ (askPrde_good T' σ) (askLiT_good T' σ) (askLdT_good T' σ)
    (T'.D u / u) hη (fun a ha => hreg a ha) (fun c hc => qlog_log_descent T' u hu hreg c hc)
    (ofL f) hf _

/-- **Obligation 3, an exp level's `prde` tree** (`paramExpX`). -/
theorem paramExpXProg_qlog_coeff (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    {M : ℕ} (g : Fin M → Lvl (n + 1)) (σ : Strategy (levelClass.{u} T')) :
    ∀ q ∈ (paramExpXProg T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g).path σ,
      CoeffGood T' q :=
  paramExpXProg_good T' b0 _ _ hreg (askPldT_good T' σ) (askPrde_good T' σ) f hf g

/-- **Obligation 3, a log level's `ld` tree** (`logDeriv3`'s log step). -/
theorem ldLogProg_qlog_coeff (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (α : Lvl (n + 1))
    (hα : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.log u hu)).D⟩; IsQLogForm α)
    (σ : Strategy (levelClass.{u} T')) :
    ∀ q ∈ (ldLogProg T' u hu (fun {_} => askLdT T') α).path σ, CoeffGood T' q :=
  ldLogProg_good T' u hu hreg _ (askLdT_good T' σ) α hα

/-- **Obligation 3, an exp level's `ld` tree** (`logDeriv3`'s exp step): it asks only the leaf. -/
theorem ldExpProg_qlog_coeff (b0 : Lvl n) (α : Lvl (n + 1)) (σ : Strategy (levelClass.{u} T')) :
    ∀ q ∈ (ldExpProg T' b0 (fun {_} => askPldT T') α).path σ, CoeffGood T' q :=
  ldExpProg_good T' b0 _ (askPldT_good T' σ) α

end TowerGood

end Risch.S1

import Risch.P11b.Exec
import Risch.S2b.WeakNormK

/-!
# ADR 0051 (S2b), stage S2b-E: the generic exp-path drivers at `ℚ` are today's (the pins)

The generic bodies (`drvsK` and the rest, written beside today's; known debt 34) agree with today's at
`K₀ = ℚ`: by `rfl`, by case analysis on a `match`'s discriminant, or by induction on the tower (the lead's
option (c), signed off 2026-12-01).
-/

namespace Risch.P11b

open Risch Risch.Exp Risch.Run Risch.Rde

theorem ofLK_ofQ {n : ℕ} (a : Lvl (n + 1)) : ofLK a = ofL a := rfl
theorem stripLK_ofQ {n : ℕ} (T' : Tower n) (tp : Poly (Lvl n)) (α : Lvl (n + 1)) :
    stripLK T' tp α = stripL T' tp α := rfl
theorem strip0K_ofQ (α : Lvl 0) : strip0K α = strip0 α := rfl
theorem askAtK_ofQ {n : ℕ} (T : Tower n) (b α : Lvl n) (site : Site) (bound : ℤ)
    (inst : Option (Poly (Lvl n) × Poly (Lvl n) × Poly (Lvl n))) :
    askAtK T b α site bound inst = askAt T b α site bound inst := rfl
theorem PLDQ_liftK_ofQ {n : ℕ} {T : Tower n} (s : Step n) (q : PLDQ T) : PLDQ.liftK s q = PLDQ.lift s q := rfl
theorem boundBaseParamK_ofQ (a b : Poly ℚ) (dc : ℕ) : boundBaseParamK a b dc = boundBaseParam a b dc := rfl
theorem baseParamXK_ofQ {m : ℕ} (f : Frac ℚ) (g : Fin m → Frac ℚ) : baseParamXK f g = baseParamX f g := rfl
theorem baseParamWK_ofQ {m : ℕ} (f : Frac ℚ) (g : Fin m → Frac ℚ) :
    baseParamWK (Risch.S2b.ExpOps.ofQ ℚ) f g = baseParamW f g := by
  let _ : Differential ℚ := ⟨0⟩
  unfold baseParamWK baseParamW
  rw [Risch.S2b.weakNormWitGK_fst_ofQ]
  rfl
theorem belowBaseK_ofQ :
    (belowBaseK (Risch.S2b.ExpOps.ofQ ℚ) : BelowP (TowerK.base : TowerK ℚ 0)) = belowBase := by
  unfold belowBaseK belowBase
  funext f m g
  exact congrArg (Option.map fun a => (a, [])) (baseParamWK_ofQ (m := m) f g)
theorem expNDK_ofQ {n : ℕ} (T' : Tower n) (b0 : Lvl n) {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    expNDK T' b0 f g = expND T' b0 f g := rfl
theorem sdStageK_ofQ (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n) {m : ℕ} (F : ExpND n m) :
    sdStageK orc T' b0 F = sdStage orc T' b0 F := by
  unfold sdStageK sdStage
  rw [show ExpNDK.alphaSD F = ExpND.alphaSD F from rfl, show ExpNDK.n0 F = ExpND.n0 F from rfl]
  rcases ExpND.alphaSD F with _ | α
  · rfl
  · simp only
    rcases orc T' (T'.D b0) α <;> rfl
theorem expBDK_ofQ {n : ℕ} (T' : Tower n) (b0 : Lvl n) {m : ℕ} (F : ExpND n m) (nS : ℤ) :
    expBDK T' b0 F nS = expBD T' b0 F nS := rfl
theorem bdStageK_ofQ (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n) {m : ℕ} (E : ExpBD n m) :
    bdStageK orc T' b0 E = bdStage orc T' b0 E := by
  unfold bdStageK bdStage
  rw [show ExpBDK.alphaDB E = ExpBD.alphaDB E from rfl]
  rcases ExpBD.alphaDB E with _ | α
  · rfl
  · simp only
    rcases orc T' (T'.D b0) α <;> rfl
theorem paramExpX0K_ofQ (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    paramExpX0K orc T' b0 below f g = paramExpX0 orc T' b0 below f g := by
  unfold paramExpX0K paramExpX0
  rw [expNDK_ofQ]
  rcases expND T' b0 f g with _ | F
  · rfl
  · simp only
    rw [sdStageK_ofQ]
    rcases sdStage orc T' b0 F with _ | ⟨nS, qs₁⟩
    · rfl
    · simp only
      rw [expBDK_ofQ, bdStageK_ofQ]
      rcases bdStage orc T' b0 (expBD T' b0 F nS) with _ | ⟨nD, qs₂⟩
      · rfl
      · rfl
theorem paramExpXK_ofQ (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    paramExpXK orc (Risch.S2b.ExpOps.ofQ (Lvl n)) T' b0 below f g = paramExpX orc T' b0 below f g := by
  unfold paramExpXK paramExpX
  simp only [Risch.S2b.weakNormWitK_fst_ofQ, paramExpX0K_ofQ]
  rfl
theorem ldAlpha0K_ofQ {n : ℕ} (T' : Tower n) (b0 : Lvl n) (α : Lvl (n + 1)) :
    ldAlpha0K T' b0 α = ldAlpha0 T' b0 α := by
  unfold ldAlpha0K ldAlpha0
  rw [stripLK_ofQ]
  rcases stripL T' (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) α with _ | _ | ⟨_, _⟩ <;> rfl
theorem limIntExpXK_ofQ {n : ℕ} (T' : Tower n) (b0 : Lvl n) (below : BelowP T') (f w : Lvl (n + 1)) :
    limIntExpXK T' b0 below f w = limIntExpX T' b0 below f w := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold limIntExpXK limIntExpX
  rw [show paramExpLI (T'.D b0) below (m := 2) ![ofLK f, -ofLK w] =
    paramExpLI (T'.D b0) below (m := 2) ![ofL f, -ofL w] from rfl]
  rcases paramExpLI (T'.D b0) below (m := 2) ![ofL f, -ofL w] with _ | ⟨ans, qs⟩
  · rfl
  · simp only
    split_ifs
    · rfl
    · rcases Risch.Linear.solveSel (Rat.castHom (Frac (Lvl n))) ToRat.toRat? ans.s (1 + ans.r)
        (Risch.Linear.Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with x | x <;> rfl

/-- The recursive pins, by induction on the tower (case analysis on each `match`'s discriminant). -/
theorem logDerivOK_ofQ : ∀ {n : ℕ} (T : Tower n) (α : Lvl n), logDerivOK T α = logDerivO T α
  | 0, .base, α => by
    simp only [logDerivOK, logDerivO]
    rw [strip0K_ofQ]
    rcases strip0 α with _ | _ | ⟨z₁, r⟩ <;> rfl
  | _, .snoc T' (.log u hu), α => by
    simp only [logDerivOK, logDerivO]
    rw [stripLK_ofQ]
    rcases stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α with _ | _ | ⟨z₁, r⟩
    · rfl
    · rfl
    · simp only
      split_ifs
      · rfl
      · rw [logDerivOK_ofQ T']
        rcases logDerivO T' (r.coeff 0) with _ | ⟨z₀ | _⟩ <;> rfl
  | _, .snoc _ (.exp _), _ => rfl

theorem logDeriv3K_ofQ (orc : ElemOracleFam) :
    ∀ {n : ℕ} (T : Tower n) (α : Lvl n), logDeriv3K orc T α = logDeriv3 orc T α
  | 0, .base, α => by
    simp only [logDeriv3K, logDeriv3]
    rw [logDerivOK_ofQ]
  | _, .snoc T' (.log u hu), α => by
    simp only [logDeriv3K, logDeriv3]
    rw [stripLK_ofQ]
    rcases stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α with _ | _ | ⟨z₁, r⟩
    · rfl
    · rfl
    · simp only
      split_ifs
      · rfl
      · rw [logDeriv3K_ofQ orc T']
        rcases logDeriv3 orc T' (r.coeff 0) with _ | ⟨(_ | _), qs⟩ <;> rfl
  | _, .snoc T' (.exp b0), α => by
    simp only [logDeriv3K, logDeriv3]
    rw [stripLK_ofQ]
    rcases stripL T' (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) α with _ | _ | ⟨z₁, r⟩
    · rfl
    · rfl
    · simp only
      split_ifs
      · rfl
      · rcases orc T' (T'.D b0) (r.coeff 0) <;> rfl

theorem paramPrimXK_ofQ {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    [ToRat K] [FastResultant K] {Q : Type} (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    paramPrimXK (Risch.S2b.ExpOps.ofQ K) η₀ li ld below f g = paramPrimX η₀ li ld below f g := by
  unfold paramPrimXK paramPrimX
  simp only [Risch.S2b.weakNormWitGK_fst_ofQ]

theorem drvsK_ofQ (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n),
    drvsK (Risch.S2b.ExpOps.ofQ ℚ) (fun n => Risch.S2b.ExpOps.ofQ (Lvl n))
      (fun T => Tower.isLogB T) (fun T => limitedIntegrateX T) orc T = drvs orc T
  | 0, .base => by
    simp only [drvsK, drvs, belowBaseK_ofQ]
  | _, .snoc T' (.log u hu) => by
    simp only [drvsK, drvs]
    rw [drvsK_ofQ orc T', show logDeriv3K orc T' = logDeriv3 orc T' from funext (logDeriv3K_ofQ orc T')]
    simp only [paramPrimXK_ofQ]
    rfl
  | _, .snoc T' (.exp b0) => by
    simp only [drvsK, drvs]
    rw [drvsK_ofQ orc T']
    simp only [paramExpXK_ofQ]
    rfl

end Risch.P11b

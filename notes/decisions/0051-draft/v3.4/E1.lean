/-!
# ADR 0051, stage S2b-E1: the statements for sign-off at E1's gate

The lead's decision (R3), 2026-12-01: S2b-E1 is `liNonLogOrcK` with `paramPrimXK`, and the B1
system's proofs. These are the theorems' statements as built, to be signed off at E1's gate and read
by the statement-check generator for `Test/S2bStatements.lean`. Proofs: `Risch/S2b/B1System.lean`,
`Risch/S2b/LiNonLog.lean`, `Risch/S2b/ExecPins.lean`. Not compiled.
-/


theorem sumLogsK_split {n s : ℕ} (T : TowerK K n) (γ : Fin s → K) (co : K → Fin s → ℚ)
    (hco : ∀ c, c = ∑ l, (co c l : K) * γ l) (ls : List (K × LvlK K n)) :
    sumLogsK T ls = ∑ l, LvlK.cst n (γ l) * compLogs T co l ls :=
  proved_in_the_repository

theorem w_linIndep : ∀ {n : ℕ} (T : TowerK K n), IsRegularTowerK T → ∀ q : Fin n → ℚ,
    combQK q T.w = 0 → q = 0 :=
  proved_in_the_repository

theorem b1_systemK_suff {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (hco : ∀ c, c = ∑ l, (co c l : K) * γ l)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℤ) (r : Fin (s + 1) → Fin n → ℚ) (z : LvlK K n)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hC : compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z) :
    α = (m : LvlK K n) * η + T.D z / z :=
  proved_in_the_repository

theorem b1_systemK_r_unique {n s : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (γ : Fin (s + 1) → K) (hγ : LinearIndependent ℚ γ)
    (co : K → Fin (s + 1) → ℚ) (vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (m : ℚ) (r r' : Fin (s + 1) → Fin n → ℚ)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hA' : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hB' : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r' l) T.w = 0) :
    r = r' :=
  proved_in_the_repository

theorem b1_systemK_m_unique {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (hco : ∀ c, c = ∑ l, (co c l : K) * γ l)
    (η vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n)) (hLη : ∀ p ∈ Lη, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη)
    (hηr : letI : Differential (LvlK K n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (m m' : ℚ) (r r' : Fin (s + 1) → Fin n → ℚ)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hA' : T.D vα - (m' : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hB' : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m' : LvlK K n) * compLogs T co l Lη + combQK (r' l) T.w = 0) :
    m = m' :=
  proved_in_the_repository

theorem b1_systemK {n s : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (γ : Fin (s + 1) → K) (hγ : LinearIndependent ℚ γ) (hγ0 : γ 0 = 1)
    (co : K → Fin (s + 1) → ℚ)
    (hco : ∀ c, c = ∑ l, (co c l : K) * γ l)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℤ) (z : LvlK K n) (hz : z ≠ 0) (hsol : α = (m : LvlK K n) * η + T.D z / z) :
    ∃ r : Fin (s + 1) → Fin n → ℚ,
      T.D vα - (m : LvlK K n) * T.D vη =
          ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w ∧
      (∀ l : Fin (s + 1), l ≠ 0 →
          compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0) ∧
      compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z :=
  proved_in_the_repository

theorem liNonLogOrcK_ofQ (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (lc w : Lvl n) :
    liNonLogOrcK (ExpOps.ofQ ℚ) (fun n => ExpOps.ofQ (Lvl n)) (fun T => limitedIntegrateX T) orc T
        lc w =
      match (drvs orc T).li lc w with
      | some (a, []) => a
      | _ => .fail :=
  proved_in_the_repository

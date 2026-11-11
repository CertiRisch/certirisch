import Risch.Structure.Statements
import Risch.Const.Quadratic

/-!
# Towers and the tower check over `K` (ADR 0018, Tc1–Tc3; signed off 2026-11-11)

ADR 0018's Appendix A part `T`, verbatim (only this header changed): `K`-generic definitions beside
the `ℚ` ones (nothing signed off is edited). `Tc1`–`Tc3` are signed off; the support lemmas (from
the M2 spike's trial branch `m2-trial`) are not.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## Tc1: the constants of a level, regularity over `K` -/

/-- **Tc1.** The constants `K` inside level `n`. -/
def LvlK.cst : (n : ℕ) → K →+* LvlK K n
  | 0 => LvlK.const
  | n + 1 => LvlK.up.comp (LvlK.cst n)

/-- **Tc1.** No new constants over `K`: every constant of the top level is in `K`. -/
def IsRegularTowerK {n : ℕ} (T : TowerK K n) : Prop :=
  ∀ a : LvlK K n, T.D a = 0 → ∃ c : K, a = LvlK.cst n c

/-- **Tc1.** A witness that the tower is not regular over `K`: a new constant. -/
structure TowerRelationK {n : ℕ} (T : TowerK K n) where
  a : LvlK K n
  deriv_eq : T.D a = 0
  not_const : ∀ c : K, a ≠ LvlK.cst n c

/-! ### Support (trial branch; not for sign-off) -/

theorem LvlK.up_injective {n : ℕ} : Function.Injective (LvlK.up (K := K) (n := n)) :=
  (LvlK.up (K := K) (n := n)).injective

@[simp] theorem LvlK.up_cst (n : ℕ) (c : K) : LvlK.up (LvlK.cst n c) = LvlK.cst (n + 1) c := rfl

theorem LvlK.t_ne_up {n : ℕ} (a : LvlK K n) : LvlK.t n ≠ LvlK.up a := Frac.X_ne_C (K := LvlK K n) a

theorem LvlK.t_ne_zero (n : ℕ) : LvlK.t (K := K) n ≠ 0 := Frac.X_ne_zero

theorem LvlK.x_ne_zero : (n : ℕ) → LvlK.x (K := K) n ≠ 0
  | 0 => Frac.X_ne_zero
  | n + 1 => by
    change LvlK.up (LvlK.x n) ≠ 0
    rw [← map_zero (LvlK.up (K := K) (n := n))]
    exact LvlK.up_injective.ne (LvlK.x_ne_zero n)

@[simp] theorem TowerK.D_log_t {n : ℕ} (T : TowerK K n) (u : LvlK K n) (hu : u ≠ 0) :
    (T.snoc (.log u hu)).D (LvlK.t n) = LvlK.up (T.D u / u) := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  exact Frac.derivation_X_of_C _

@[simp] theorem TowerK.D_exp_t {n : ℕ} (T : TowerK K n) (b : LvlK K n) :
    (T.snoc (.exp b)).D (LvlK.t n) = LvlK.up (T.D b) * LvlK.t n := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  exact Frac.derivation_X_of_C_mul_X _

@[simp] theorem TowerK.D_up {n : ℕ} (T : TowerK K n) (s : StepK K n) (a : LvlK K n) :
    (T.snoc s).D (LvlK.up a) = LvlK.up (T.D a) := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  cases s with
  | log u hu => exact Frac.derivation_C _ a
  | exp b => exact Frac.derivation_C _ a

theorem LvlK.transcendental_t (n : ℕ) :
    letI : Algebra (LvlK K n) (LvlK K (n + 1)) := (LvlK.up (K := K) (n := n)).toAlgebra
    Transcendental (LvlK K n) (LvlK.t (K := K) n) := by
  let _ : Algebra (LvlK K n) (LvlK K (n + 1)) := (LvlK.up (K := K) (n := n)).toAlgebra
  let φ : LvlK K (n + 1) →ₐ[LvlK K n] RatFunc (LvlK K n) :=
    { (Frac.toRFHom (K := LvlK K n)) with
      commutes' := fun c => by
        change Frac.toRF (Frac.C c) = _
        rw [Frac.toRF_C, RatFunc.algebraMap_eq_C] }
  intro h
  have h' : IsAlgebraic (LvlK K n) (φ (LvlK.t (K := K) n)) :=
    (isAlgebraic_algHom_iff φ Frac.toRFHom_injective).mpr h
  have hX : φ (LvlK.t (K := K) n) = RatFunc.X := Frac.toRF_X
  rw [hX] at h'
  exact RatFunc.transcendental_X h'

theorem t_zpow_ne_upK {n : ℕ} {m : ℤ} (hm : m ≠ 0) (c : LvlK K n) :
    LvlK.t n ^ m ≠ LvlK.up c := by
  let _ : Algebra (LvlK K n) (LvlK K (n + 1)) := (LvlK.up (n := n)).toAlgebra
  have ht := LvlK.transcendental_t (K := K) n
  have hpow : ∀ (k : ℕ) (c : LvlK K n), 0 < k → LvlK.t n ^ k ≠ LvlK.up c := fun k c hk h => by
    apply ht
    refine ⟨Polynomial.X ^ k - Polynomial.C c, ?_, ?_⟩
    · intro h0
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this
      omega
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h]; exact sub_self _
  intro h
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact hpow k c (by omega) (by rwa [zpow_natCast] at h)
  · have hk : 0 < k := by omega
    rw [zpow_neg, zpow_natCast] at h
    have hc : c ≠ 0 := fun hc0 => by
      rw [hc0, map_zero, inv_eq_zero] at h
      exact pow_ne_zero k (LvlK.t_ne_zero (K := K) n) h
    exact hpow k c⁻¹ hk (by rw [map_inv₀, ← h, inv_inv])

/-! ## Tc2: the step data and the span over `ℚ`, flattened through `K`'s coordinates -/

/-- **Tc2.** `ℚ`-coordinates of the constant field: `dim` rationals per element, `ℚ`-linear and
injective. Instances: `ℚ` (one coordinate) and `QF d` (`re`, `im`). -/
class ConstCoords (K : Type) [Field K] where
  dim : ℕ
  coords : K → Fin dim → ℚ
  coords_add : ∀ a b, coords (a + b) = coords a + coords b
  coords_ratMul : ∀ (q : ℚ) (a : K), coords ((q : K) * a) = q • coords a
  coords_eq_zero : ∀ a, coords a = 0 → a = 0

instance : ConstCoords ℚ where
  dim := 1
  coords q := fun _ => q
  coords_add _ _ := rfl
  coords_ratMul q a := by funext; simp
  coords_eq_zero a h := congrFun h 0

instance (d : ℚ) [Fact (¬ IsSquare d)] : ConstCoords (QF d) where
  dim := 2
  coords z := ![z.re, z.im]
  coords_add a b := by funext i; fin_cases i <;> simp
  coords_ratMul q a := by funext i; fin_cases i <;> simp
  coords_eq_zero a h := by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact QuadraticAlgebra.ext h0 h1

variable [ConstCoords K]

/-- **Tc2.** `θᵢ`, `ρᵢ`, `wᵢ` over `K` (ADR 0006 D1, the signed-off text with `Lvl ↦ LvlK K`). -/
def TowerK.theta : {n : ℕ} → TowerK K n → Fin n → LvlK K n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases (LvlK.t _) fun i => LvlK.up (T.theta i)
  | _, .snoc T (.exp b) => Fin.lastCases (LvlK.up b) fun i => LvlK.up (T.theta i)

/-- **Tc2.** -/
def TowerK.rad : {n : ℕ} → TowerK K n → Fin n → LvlK K n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (LvlK.up u) fun i => LvlK.up (T.rad i)
  | _, .snoc T (.exp _) => Fin.lastCases (LvlK.t _) fun i => LvlK.up (T.rad i)

/-- **Tc2.** -/
def TowerK.w : {n : ℕ} → TowerK K n → Fin n → LvlK K n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (LvlK.up (T.D u / u)) fun i => LvlK.up (T.w i)
  | _, .snoc T (.exp b) => Fin.lastCases (LvlK.up (T.D b)) fun i => LvlK.up (T.w i)

/-- **Tc2. The flattening (the ADR's decision 3).** `ℚ`-rows of a family over `K`: at level 0 the
`K`-coefficient rows (`coeffRows`, as ADR 0006's `flatQ`), each split into **all** `dim`
coordinate rows (for rational `r`, `Σ rⱼ·vⱼ = 0` in `K` iff every coordinate vanishes; the
projection on `1` alone is not enough: `r·i = 0` projects to `0 = 0`); level `k+1` recurses as
`flatQ`. -/
def flatQK : (k : ℕ) → {m : ℕ} → (Fin m → LvlK K k) → List (Fin m → ℚ)
  | 0, _, v => ((coeffRows fun j => ((v j : LvlK K 0) : Frac K).1).2).flatMap fun row =>
      List.ofFn fun c : Fin (ConstCoords.dim K) => fun j => ConstCoords.coords (row j) c
  | k + 1, _, v =>
      ((coeffRows fun j => ((v j : LvlK K (k + 1)) : Frac (LvlK K k)).1).2).flatMap (flatQK k)

/-- **Tc2.** `f` in the `ℚ`-span of `g` (ADR 0006's `spanQ` over `flatQK`). -/
def spanQK {k m : ℕ} (g : Fin m → LvlK K k) (f : LvlK K k) : Option (Fin m → ℚ) :=
  let rows := flatQK k (Fin.snoc g f)
  let A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray
  let b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray
  match Linear.solveArr rows.length m A b with
  | .inl x => some (Linear.Arr.toVec m x)
  | .inr _ => none

/-- **Tc2.** `Σ rⱼ gⱼ` with rational coefficients. -/
def combQK {k m : ℕ} (r : Fin m → ℚ) (g : Fin m → LvlK K k) : LvlK K k :=
  ∑ j, (r j : LvlK K k) * g j

/-- **Tc2.** `∏ ρⱼ^{eⱼ}`. -/
def radProdK {k m : ℕ} (e : Fin m → ℤ) (ρ : Fin m → LvlK K k) : LvlK K k := ∏ j, ρ j ^ e j

/-! ## Tc3: the tower check over `K` (ADR 0006 D3, with `TowerRelationK`) -/

/-- **Tc3.** -/
inductive TowerCheckK {n : ℕ} (T : TowerK K n) where
  | regular
  | relation (w : TowerRelationK T)
  | failed

/-- **Tc3.** A new constant stays one a level up. -/
def TowerRelationK.up {n : ℕ} {T : TowerK K n} (s : StepK K n) (w : TowerRelationK T) :
    TowerRelationK (T.snoc s) where
  a := LvlK.up w.a
  deriv_eq := by rw [TowerK.D_up, w.deriv_eq, map_zero]
  not_const c h := w.not_const c (LvlK.up_injective (by rw [h]; rfl))

/-- **Tc3.** The exp witness `tᴺ/z`, as `toL (z⁻¹·Xᴺ)` (ADR 0006's `expWitness`). -/
def expWitnessK {k : ℕ} (N : ℕ) (z : LvlK K k) : LvlK K (k + 1) :=
  ((⟨RatFn.ofPoly (CompPoly.CPolynomial.monomial N z⁻¹), RatFn.ofPoly_isReduced _⟩ :
    Frac (LvlK K k)) : LvlK K (k + 1))

theorem expWitnessK_eq {k : ℕ} (N : ℕ) (z : LvlK K k) :
    expWitnessK N z = LvlK.t k ^ N / LvlK.up z := by
  apply Frac.toRF_injective
  show (RatFn.ofPoly (CompPoly.CPolynomial.monomial N z⁻¹)).toRatFunc =
    Frac.toRF ((Frac.X : Frac (LvlK K k)) ^ N / Frac.C z)
  rw [Frac.toRF_div, Frac.toRF_npow, Frac.toRF_X, Frac.toRF_C, RatFn.toRatFunc_def]
  show algebraMap _ (RatFunc (LvlK K k)) (CompPoly.CPolynomial.monomial N z⁻¹).toPoly /
      algebraMap _ (RatFunc (LvlK K k)) (1 : Poly (LvlK K k)).toPoly = _
  rw [CompPoly.CPolynomial.monomial_toPoly, CompPoly.CPolynomial.toPoly_one, map_one, div_one,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X, map_inv₀, div_eq_mul_inv, mul_comm]

theorem D_expWitnessK_eq_zero {k : ℕ} (T : TowerK K k) (b : LvlK K k) (N : ℕ) (z : LvlK K k)
    (h : ((N : ℤ) : LvlK K k) * T.D b = T.D z / z) :
    (T.snoc (.exp b)).D (expWitnessK N z) = 0 := by
  rw [expWitnessK_eq]
  by_cases hz : z = 0
  · rw [hz, map_zero, div_zero, map_zero]
  · have hz' : LvlK.up z ≠ 0 := (map_ne_zero _).mpr hz
    have hpow : (T.snoc (.exp b)).D (LvlK.t k ^ N) =
        LvlK.up ((N : LvlK K k) * T.D b) * LvlK.t k ^ N := by
      rw [Derivation.leibniz_pow, TowerK.D_exp_t, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
      rcases N with _ | N
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have h' : (N : LvlK K k) * T.D b * z = T.D z := by
      rw [Int.cast_natCast] at h
      rw [h, div_mul_cancel₀ _ hz]
    rw [Derivation.leibniz_div, hpow, TowerK.D_up, smul_eq_mul, smul_eq_mul, ← h', map_mul,
      map_mul]
    field_simp
    simp only [map_mul]
    ring

theorem expWitnessK_not_const {k : ℕ} (N : ℕ) (hN : N ≠ 0) (z : LvlK K k) (hz : z ≠ 0) (c : K) :
    expWitnessK N z ≠ LvlK.cst (k + 1) c := by
  rw [expWitnessK_eq]
  intro h
  have hz' : LvlK.up z ≠ 0 := (map_ne_zero _).mpr hz
  apply t_zpow_ne_upK (m := (N : ℤ)) (by exact_mod_cast hN) (LvlK.cst k c * z)
  rw [zpow_natCast, map_mul, LvlK.up_cst, ← h, div_mul_cancel₀ _ hz']

/-- **Tc3.** What a step asks the span. -/
def stepTargetK {k : ℕ} (T : TowerK K k) : StepK K k → LvlK K k
  | .log u _ => T.D u / u
  | .exp b => T.D b

/-- **Tc3. The step logic** (ADR 0006's `stepFrom`, with `LvlK.cst` for the rational casts). -/
def stepFromK {k : ℕ} (T : TowerK K k) :
    (s : StepK K k) → Option (Fin k → ℚ) → TowerCheckK (T.snoc s)
  | _, none => .regular
  | .log u _, some r =>
      let v := combQK r T.theta
      if h : T.D v = T.D u / u then
        .relation
          { a := LvlK.t k - LvlK.up v
            deriv_eq := by rw [map_sub, TowerK.D_log_t, TowerK.D_up, h, sub_self]
            not_const := fun c hc => LvlK.t_ne_up (v + LvlK.cst k c)
              (by rw [map_add, LvlK.up_cst, ← hc]; ring) }
      else .failed
  | .exp b, some r =>
      let N : ℕ := denL r
      let z := radProdK (fun j => ((N : ℚ) * r j).num) T.rad
      if hz : z ≠ 0 then
        if h : ((N : ℤ) : LvlK K k) * T.D b = T.D z / z then
          .relation
            { a := expWitnessK N z
              deriv_eq := D_expWitnessK_eq_zero T b N z h
              not_const := expWitnessK_not_const N (denL_pos r).ne' z hz }
        else .failed
      else .failed

/-- **Tc3.** One step. -/
def stepCheckK {k : ℕ} (T : TowerK K k) (s : StepK K k) : TowerCheckK (T.snoc s) :=
  stepFromK T s (spanQK T.w (stepTargetK T s))

/-- **Tc3. The tower check over `K`**, bottom-up. -/
def checkTowerK : {n : ℕ} → (T : TowerK K n) → TowerCheckK T
  | 0, .base => .regular
  | _, .snoc T s =>
    match checkTowerK T with
    | .relation w => .relation (w.up s)
    | .failed => .failed
    | .regular => stepCheckK T s

end Risch

import Risch.ParamFront.SoundFQ
import Risch.FF.Span
import Risch.Analytic.Germ
import Risch.Analytic.Complex

/-!
# ADR 0055 (signed off 2026-11-25): lifts, powers by squaring, the ledger, witness expressions, the certificate and its checker (TB-D1–TB-D4)

Moved verbatim from the signed-off draft `notes/decisions/0055-draft/signed/Draft.lean` (lines 54–467).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## TB-D1: lifts -/

namespace FQL

variable {k : ℕ}

/-- The same sparse polynomial, read with more variables. -/
def liftP (j : ℕ) (a : PolyK k) : PolyK (k + j) := ⟨a.val, a.wf, SP.varsBelow_mono (by omega) a.bd⟩

def liftPair (j : ℕ) (x : FQpair k) : FQpair (k + j) := ⟨liftP j x.n, liftP j x.d, x.hd⟩

/-- Cross-multiplication is decided on the sparse polynomials alone (`relB`), so it is the same
before and after the lift. -/
theorem liftPair_resp (j : ℕ) (x y : FQpair k) (h : (FQpair.setoid k).r x y) :
    (FQpair.setoid (k + j)).r (liftPair j x) (liftPair j y) :=
  (FQpair.relB_iff _ _).mp ((FQpair.relB_iff x y).mpr h)

/-- **TB-D1.** The inclusion `FQ k → FQ (k + j)` (the parameters keep their indices). -/
def liftFn (j : ℕ) : FQ k → FQ (k + j) := Quotient.map (liftPair j) (liftPair_resp j)

open MvPolynomial in
/-- The meaning of a lifted polynomial: `denK (k + j)` is `denK k` renamed along `Fin.castLE`. -/
theorem denK_liftP (j : ℕ) (a : PolyK k) :
    denK (k + j) (liftP j a).val = rename (Fin.castLE (by omega)) (denK k a.val) := by
  apply rename_injective (fun i : Fin (k + j + 1) => (i : ℕ)) Fin.val_injective
  rw [rename_rename, show (liftP j a).val = a.val from rfl,
    rename_denK a.wf (SP.varsBelow_mono (by omega) a.bd)]
  have : ((fun i : Fin (k + j + 1) => (i : ℕ)) ∘ Fin.castLE (by omega : k + 1 ≤ k + j + 1)) =
      fun i : Fin (k + 1) => (i : ℕ) := funext fun i => by simp
  rw [this, rename_denK a.wf a.bd]

open MvPolynomial in
theorem liftFrac_inj (j : ℕ) :
    Function.Injective ((algebraMap (MvPolynomial (Fin (k + j + 1)) ℤ)
      (FractionRing (MvPolynomial (Fin (k + j + 1)) ℤ))).comp
        (rename (R := ℤ) (Fin.castLE (by omega : k + 1 ≤ k + j + 1))).toRingHom) :=
  (IsFractionRing.injective (MvPolynomial (Fin (k + j + 1)) ℤ)
    (FractionRing (MvPolynomial (Fin (k + j + 1)) ℤ))).comp
      (rename_injective (R := ℤ) _ (Fin.castLE_injective _))

/-- The lift on the fraction fields (proofs only). -/
noncomputable def liftFrac (j : ℕ) :
    FractionRing (MvPolynomial (Fin (k + 1)) ℤ) →+* FractionRing (MvPolynomial (Fin (k + j + 1)) ℤ) :=
  IsFractionRing.lift (liftFrac_inj (k := k) j)

theorem toFrac_liftFn (j : ℕ) (x : FQ k) : FQ.toFrac (liftFn j x) = liftFrac j (FQ.toFrac x) := by
  induction x using Quotient.ind with
  | _ p =>
  show FQ.toFracR (liftPair j p) = liftFrac j (FQ.toFracR p)
  rw [FQ.toFracR, FQ.toFracR, map_div₀, liftFrac, IsFractionRing.lift_algebraMap,
    IsFractionRing.lift_algebraMap]
  show _ = _ / _
  rw [show (liftPair j p).n = liftP j p.n from rfl, show (liftPair j p).d = liftP j p.d from rfl,
    denK_liftP, denK_liftP]
  rfl

/-- **TB-S0a (statement).** The lift is a ring hom. Plan: `toFrac (liftFn j x)` is `x`'s
fraction renamed along `Fin.castLE` (`rename_denK`), a ring hom on `FractionRing`; `toFrac` is
injective (`toFrac_injective`). -/
theorem liftFn_hom (j : ℕ) :
    liftFn (k := k) j 1 = 1 ∧ (∀ x y, liftFn (k := k) j (x * y) = liftFn j x * liftFn j y) ∧
      liftFn (k := k) j 0 = 0 ∧ (∀ x y, liftFn (k := k) j (x + y) = liftFn j x + liftFn j y) := by
  have hT : ∀ x, FQ.toFrac (liftFn (k := k) j x) = liftFrac j (FQ.toFrac x) := toFrac_liftFn j
  refine ⟨FQ.toFrac_injective ?_, fun x y => FQ.toFrac_injective ?_, FQ.toFrac_injective ?_,
    fun x y => FQ.toFrac_injective ?_⟩
  · rw [hT, FQ.toFrac_one, FQ.toFrac_one, map_one]
  · rw [hT, FQ.toFrac_mul, FQ.toFrac_mul, hT, hT, map_mul]
  · rw [hT, FQ.toFrac_zero, FQ.toFrac_zero, map_zero]
  · rw [hT, FQ.toFrac_add, FQ.toFrac_add, hT, hT, map_add]

end FQL

section Map

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

open CompPoly CPolynomial in
/-- Coefficient map of a computable polynomial along a function (`Σ φ(cᵢ)·Xⁱ`). -/
def polyMapF {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (φ : A → B)
    (p : CPolynomial A) : CPolynomial B :=
  (List.range (p.natDegree + 1)).foldr (fun i acc => CPolynomial.C (φ (p.coeff i)) * CPolynomial.X ^ i + acc) 0

/-- **TB-D1.** Coefficient map of reduced fractions (numerator over denominator, in `Frac K'`). -/
def Frac.mapF (φ : K → K') (f : Frac K) : Frac K' :=
  Frac.ofP (polyMapF φ f.1.num) / Frac.ofP (polyMapF φ f.1.den)

/-- **TB-D1.** The coefficient map through the levels. -/
def LvlK.mapF (φ : K → K') : (n : ℕ) → LvlK K n → LvlK K' n
  | 0 => Frac.mapF φ
  | n + 1 => Frac.mapF (LvlK.mapF φ n)

open CompPoly CPolynomial in
/-- `polyMapF` is `Polynomial.map` on the meanings. -/
theorem polyMapF_toPoly {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (φ : A →+* B) (p : CPolynomial A) : (polyMapF φ p).toPoly = p.toPoly.map φ := by
  have hl : ∀ l : List ℕ,
      (l.foldr (fun i acc => CPolynomial.C (φ (p.coeff i)) * CPolynomial.X ^ i + acc) 0).toPoly =
        (l.map fun i => Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i).sum := by
    intro l
    induction l with
    | nil => simp [CPolynomial.toPoly_zero]
    | cons a l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, CPolynomial.toPoly_add,
        CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.C_toPoly,
        CPolynomial.X_toPoly, ih]
  have hr : ∀ (n : ℕ) (f : ℕ → Polynomial B),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  rw [polyMapF, hl, hr]
  conv_rhs => rw [Polynomial.as_sum_range' (p.toPoly.map φ) (p.natDegree + 1)
    (by rw [natDegree_toPoly]; exact Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, ← coeff_toPoly, Polynomial.C_mul_X_pow_eq_monomial]

/-- `Frac.mapF` is the coefficient map of rational functions on the meanings. -/
theorem Frac.toRF_mapF {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (φ : A →+* B) (f : Frac A) : Frac.toRF (Frac.mapF φ f) = ratFuncMap φ (Frac.toRF f) := by
  have e : ∀ P : Poly B, Frac.toRF (Frac.ofP P) = algebraMap _ (RatFunc B) P.toPoly := fun P => by
    rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly]
  rw [Frac.mapF, ← Frac.toRFHom_apply, map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply, e, e,
    polyMapF_toPoly, polyMapF_toPoly, ← ratFuncMap_algebraMap, ← ratFuncMap_algebraMap, ← map_div₀]
  rfl

/-- `Frac.mapF` along a ring hom, as a ring hom (proofs only). -/
noncomputable def Frac.mapRingHom {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (φ : A →+* B) : Frac A →+* Frac B where
  toFun := Frac.mapF φ
  map_one' := Frac.toRF_injective (by rw [Frac.toRF_mapF, Frac.toRF_one, map_one, Frac.toRF_one])
  map_mul' x y := Frac.toRF_injective (by
    rw [Frac.toRF_mapF, Frac.toRF_mul, map_mul, Frac.toRF_mul, Frac.toRF_mapF, Frac.toRF_mapF])
  map_zero' := Frac.toRF_injective (by rw [Frac.toRF_mapF, Frac.toRF_zero, map_zero, Frac.toRF_zero])
  map_add' x y := Frac.toRF_injective (by
    rw [Frac.toRF_mapF, Frac.toRF_add, map_add, Frac.toRF_add, Frac.toRF_mapF, Frac.toRF_mapF])

theorem Frac.mapF_C {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (φ : A →+* B) (c : A) : Frac.mapF φ (Frac.C c) = Frac.C (φ c) :=
  Frac.toRF_injective (by rw [Frac.toRF_mapF, Frac.toRF_C, ratFuncMap_C, Frac.toRF_C])

theorem Frac.mapF_X {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (φ : A →+* B) : Frac.mapF φ (Frac.X : Frac A) = Frac.X :=
  Frac.toRF_injective (by
    rw [Frac.toRF_mapF, Frac.toRF_X, ← RatFunc.algebraMap_X, ratFuncMap_algebraMap,
      Polynomial.map_X, RatFunc.algebraMap_X, Frac.toRF_X])

/-- **TB-S0b (statement).** Along a ring hom, `LvlK.mapF` is a ring hom commuting with `up`, `x`,
`t` and the constants (plan: `toRF (Frac.mapF φ f) = RatFunc.map φ (toRF f)` via
`toPoly_mapRingHom` and `polyMapF = mapRingHom`; `toRF` is injective; induction on `n`). -/
theorem LvlK.mapF_hom (φ : K →+* K') (n : ℕ) :
    ∃ ψ : LvlK K n →+* LvlK K' n, ⇑ψ = LvlK.mapF φ n ∧ ψ (LvlK.x n) = LvlK.x n ∧
      ∀ c, ψ (LvlK.cst n c) = LvlK.cst n (φ c) := by
  induction n with
  | zero => exact ⟨Frac.mapRingHom φ, rfl, Frac.mapF_X φ, fun c => Frac.mapF_C φ c⟩
  | succ n ih =>
    obtain ⟨ψ, hψ, hx, hc⟩ := ih
    refine ⟨Frac.mapRingHom ψ, ?_, ?_, fun c => ?_⟩
    · show Frac.mapF ψ = Frac.mapF (LvlK.mapF φ n)
      rw [hψ]
    · show Frac.mapF ψ (Frac.C (LvlK.x n)) = Frac.C (LvlK.x n)
      rw [Frac.mapF_C, hx]
    · show Frac.mapF ψ (Frac.C (LvlK.cst n c)) = Frac.C (LvlK.cst n (φ c))
      rw [Frac.mapF_C, hc]

/-- **TB-D1.** The coefficient map of a tower (a step `log u` whose image is `0` cannot occur
along a ring hom, TB-S0b; it is mapped to `exp 0`, which `towEq` then rejects). -/
def TowerK.mapF (φ : K → K') : {n : ℕ} → TowerK K n → TowerK K' n
  | 0, .base => .base
  | _, .snoc T (.log u _) =>
    let u' := LvlK.mapF φ _ u
    if h : u' = 0 then .snoc (TowerK.mapF φ T) (.exp 0)
    else .snoc (TowerK.mapF φ T) (.log u' h)
  | _, .snoc T (.exp b) => .snoc (TowerK.mapF φ T) (.exp (LvlK.mapF φ _ b))

/-- The steps' kinds (`true` for exp). -/
def stepKinds : {n : ℕ} → TowerK K' n → List Bool
  | 0, .base => []
  | _, .snoc T (.log _ _) => stepKinds T ++ [false]
  | _, .snoc T (.exp _) => stepKinds T ++ [true]

/-- **TB-D4. The descent's tower test:** the same kinds of steps and the same `wⱼ` (`u′/u` for a
log step, `b′` for an exp step), i.e. the same derivation on the levels. The steps' data
themselves may differ by constants (an exp step `exp(r·t − r·σ/n)` descends to `exp(r·t)`): a
generator is realized up to a constant anyway (TB-S2). -/
def towEq {n : ℕ} (T₀ T : TowerK K' n) : Bool :=
  stepKinds T₀ == stepKinds T && List.ofFn T₀.w == List.ofFn T.w

end Map

/-! ## TB-D1b (v4, re-review H-A): powers by repeated squaring -/

section PowB

/-- **(v4, H-A)** The loop of `npowB`: `acc · baseⁿ`, squaring `base` and halving `n` (tail
recursive; the fuel is the number of binary digits). -/
def npowBGo {M : Type*} [Monoid M] : ℕ → M → M → ℕ → M
  | 0, acc, _, _ => acc
  | f + 1, acc, base, n =>
    if n = 0 then acc else npowBGo f (if n % 2 = 1 then acc * base else acc) (base * base) (n / 2)

/-- **(v4, H-A) `bⁿ` by repeated squaring**: `log₂ n + 1` steps, no deep recursion (v3's cap on the
exp constants' exponent is removed: the review's `e^{1/2} + … + e^{1/37}` needs `t^{2·3·…·37}`). -/
def npowB {M : Type*} [Monoid M] (b : M) (n : ℕ) : M := npowBGo (Nat.log 2 n + 1) 1 b n

/-- **(v4, H-A)** `bᶻ` by repeated squaring. -/
def zpowB {G : Type*} [DivisionRing G] (b : G) : ℤ → G
  | .ofNat n => npowB b n
  | .negSucc n => (npowB b (n + 1))⁻¹

theorem npowBGo_eq {M : Type*} [Monoid M] :
    ∀ (f : ℕ) (acc base : M) (n : ℕ), n < 2 ^ f → npowBGo f acc base n = acc * base ^ n
  | 0, acc, base, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [npowBGo]
  | f + 1, acc, base, n, h => by
    unfold npowBGo
    by_cases hn : n = 0
    · subst hn; simp
    simp only [hn, ↓reduceIte]
    rw [npowBGo_eq f _ _ (n / 2) (by rw [pow_succ] at h; omega)]
    have hsq : (base * base) ^ (n / 2) = base ^ (2 * (n / 2)) := by rw [pow_mul, sq]
    rw [hsq]
    conv_rhs => rw [← Nat.mod_add_div n 2, pow_add]
    split_ifs with h1
    · rw [h1, pow_one, mul_assoc]
    · have h0 : n % 2 = 0 := by omega
      rw [h0, pow_zero, one_mul]

/-- **TB-S0c (v4, proved).** `npowB` is `^`. -/
theorem npowB_eq {M : Type*} [Monoid M] (b : M) (n : ℕ) : npowB b n = b ^ n := by
  rw [npowB, npowBGo_eq _ _ _ _ (Nat.lt_pow_succ_log_self (by norm_num) n), one_mul]

/-- **TB-S0c (v4, proved).** `zpowB` is `^`. -/
theorem zpowB_eq {G : Type*} [DivisionRing G] (b : G) (z : ℤ) : zpowB b z = b ^ z := by
  cases z with
  | ofNat n => simp [zpowB, npowB_eq]
  | negSucc n => simp [zpowB, npowB_eq, zpow_negSucc]

end PowB

/-! ## TB-D2: the ledger of constant symbols -/

/-- **TB-D2.** One fact about a symbol `σᵢ` (`i < J`, the symbols supplied with the run). -/
inductive LedgerE (K : Type) where
  /-- `E(c·σᵢ) = b`, `c ≠ 0`, `b ≠ 0`: `σᵢ` stands for `Lg b / c`. -/
  | logK (i : ℕ) (c b : K) (ab : Bool)
  /-- `σᵢ = E(a)`: `σᵢ` stands for the new constant `e^a`. -/
  | expK (i : ℕ) (a : K)
  deriving DecidableEq

section Ledger

variable {K : Type} [Field K] [DecidableEq K]

/-- The exponent side `a` of an entry (`c·σᵢ` or `a`). -/
def LedgerE.a (σ : List K) : LedgerE K → K
  | .logK i c _ _ => c * σ.getD i 0
  | .expK _ a => a

/-- The value side `b` of an entry (`b` or `σᵢ`). -/
def LedgerE.b (σ : List K) : LedgerE K → K
  | .logK _ _ b _ => b
  | .expK i _ => σ.getD i 0

/-- An entry's data along a map (`ι : K₀ → K'`). -/
def LedgerE.map {K₀ : Type} (φ : K₀ → K) : LedgerE K₀ → LedgerE K
  | .logK i c b ab => .logK i (φ c) (φ b) ab
  | .expK i a => .expK i (φ a)

/-- An entry's index (moved from `MapRebase.lean` for ADR 0063 S4-D1h's `usedSyms`). -/
def LedgerE.idx {X : Type} : LedgerE X → ℕ
  | .logK i .. | .expK i _ => i

/-- (amendment, the lead 2026-11-26) A coefficient on an **absolute** log entry must be even (the
entry fixes only `b²`). -/
def absOK (e : LedgerE K) (z : ℤ) : Bool :=
  match e with
  | .logK _ _ _ true => z % 2 == 0
  | _ => true

/-- (amendment, the lead 2026-11-26) `absOK` on every coefficient. -/
def absEven (L : List (LedgerE K)) (m : List ℤ) : Bool :=
  (L.zip m).all fun em => absOK em.1 em.2

/-- Whether entry `i` is a log entry. -/
def isLogAt (L : List (LedgerE K)) (i : ℕ) : Bool :=
  match L[i]? with | some (.logK ..) => true | _ => false


/-- `Σ mᵢ aᵢ` and `Π bᵢ^{mᵢ}`: an integer combination of the ledger and its exponential. -/
def combA (σ : List K) (L : List (LedgerE K)) (m : List ℤ) : K :=
  (L.zip m).foldr (fun em acc => (em.2 : K) * em.1.a σ + acc) 0

def combB (σ : List K) (L : List (LedgerE K)) (m : List ℤ) : K :=
  (L.zip m).foldr (fun em acc => zpowB (em.1.b σ) em.2 * acc) 1

/-- Well-formed ledger: each symbol has exactly one entry, in order (entry `i` is about `σᵢ`),
`c ≠ 0`, `b ≠ 0`, and at most `J` entries. So every reading of the symbols that the meaning uses is
determined by the entries (TB-S7). -/
def ledgerOK (J : ℕ) (L : List (LedgerE K)) : Bool :=
  L.length ≤ J &&
    (L.zipIdx).all fun ⟨e, i⟩ => match e with
      | .logK j c b _ => j == i && c != 0 && b != 0
      | .expK j _ => j == i

end Ledger

/-! ## TB-D2b (v2): witness expressions -/

/-- **TB-D2b (v2).** A witness element of a level, written over `x`, the generators `tᵢ` (tower
step `i`, 0-based) and constants: level-independent data (rule 9c: a witness, evaluated by the
checker, never a problem instance). -/
inductive LW (K : Type) where
  | x
  | t (i : ℕ)
  | cst (c : K)
  | add (a b : LW K)
  | mul (a b : LW K)
  | inv (a : LW K)
  deriving DecidableEq

section LWEval

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The generator of tower step `i` at level `n` (`0` when `i ≥ n`). -/
def LvlK.genAt (n i : ℕ) : LvlK K n :=
  if h : i + 1 < n + 1 then LvlK.gens n ⟨i + 1, h⟩ else 0

/-- **TB-D2b (v2).** The checker's reading of a witness at level `n`. -/
def LW.eval (n : ℕ) : LW K → LvlK K n
  | .x => LvlK.x n
  | .t i => LvlK.genAt n i
  | .cst c => LvlK.cst n c
  | .add a b => a.eval n + b.eval n
  | .mul a b => a.eval n * b.eval n
  | .inv a => (a.eval n)⁻¹

/-- `vⁱ` as a witness. -/
def LW.pow (v : LW K) (i : ℕ) : LW K := (List.replicate i v).foldr .mul (.cst 1)

/-- A polynomial as a witness (`Σ f(cᵢ)·vⁱ`). -/
def LW.ofPolyWith {R : Type} [Zero R] (f : R → LW K) (v : LW K) (p : Poly R) : LW K :=
  (List.range (p.natDegree + 1)).foldr (fun i acc => .add (.mul (f (p.coeff i)) (v.pow i)) acc)
    (.cst 0)

/-- **TB-D2b (v2).** A level element as a witness (untrusted serializer: the checker evaluates it
back). -/
def LW.ofLvl : (n : ℕ) → LvlK K n → LW K
  | 0, v =>
    let f : Frac K := v
    .mul (LW.ofPolyWith .cst .x f.1.num) (.inv (LW.ofPolyWith .cst .x f.1.den))
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    .mul (LW.ofPolyWith (LW.ofLvl n) (.t n) f.1.num) (.inv (LW.ofPolyWith (LW.ofLvl n) (.t n) f.1.den))

/-- Map the constants of a witness (untrusted: `none` if a constant has no preimage). -/
def LW.mapO {K₀ : Type} (g : K → Option K₀) : LW K → Option (LW K₀)
  | .x => some .x
  | .t i => some (.t i)
  | .cst c => (g c).map .cst
  | .add a b => do pure (.add (← a.mapO g) (← b.mapO g))
  | .mul a b => do pure (.mul (← a.mapO g) (← b.mapO g))
  | .inv a => do pure (.inv (← a.mapO g))

end LWEval

/-! ## TB-D3: the certificate -/

/-- **TB-D3.** Per position. The witnesses are integers, rationals' numerators and constants of
`K'`; none is problem data (rule 9c): each is checked against values the checker computes. -/
inductive AnnC (K : Type) where
  | plain
  /-- A new log step `log v` (`v` the child's value, computed); the node's value is `t − h`
  (`h` a constant: the generator stands for the log shifted by `h`). -/
  | genL (h : K)
  /-- A new exp step `exp((v − q + Σ cⱼθⱼ)/d)`; the node's value is `tᵈ·Πρⱼ^{−cⱼ}·Πbᵢ^{mᵢ}`.
  Checked: `d ≥ 1`, `q − Σ cⱼhⱼ = Σ mᵢaᵢ` (the constant it drops is a ledger combination). -/
  | genE (d : ℕ) (c : List ℤ) (q : K) (m : List ℤ)
  /-- (Ledger vectors `m` may be shorter than the ledger: missing entries are `0`.)
  An exp rewrite: `v = Σ kⱼθⱼ + q` (`q` computed), `q + Σ kⱼhⱼ = Σ mᵢaᵢ`; value
  `Πρⱼ^{kⱼ}·Πbᵢ^{mᵢ}`. -/
  | rwE (k : List ℤ) (m : List ℤ)
  /-- A log rewrite: `vᴺ = (Πbᵢ^{mᵢ})·Πρⱼ^{kⱼ}`, `N ≥ 1`; value
  `Σ (kⱼ/N)θⱼ + (Σ mᵢaᵢ − Σ kⱼhⱼ)/N`. -/
  | rwL (N : ℕ) (k : List ℤ) (m : List ℤ)
  /-- **(v2, decision 2)** A witness log generator `log u` (`u` a piece of a coprime squarefree
  base of a log argument, evaluated from the witness), shifted by `h`; it takes no position. The
  position it serves is then visited as `rwL`. Checked: `u ≠ 0`; regularity at the end. -/
  | genW (u : LW K) (h : K)
  deriving DecidableEq

/-- **TB-D3.** The descent witness: the tower and the top value over the small field `K₀`; the
checker compares their lifts with what it computed. -/
structure DescentC (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  n : ℕ
  T₀ : TowerK K₀ n
  top₀ : LvlK K₀ n
  /-- (amendment, the lead 2026-11-25, decision 1) The ledger's preimages over `K₀` (a witness):
  the checker requires the ledger to be their image under `ι`, so a descent's ledger is
  symbol-free. -/
  ledger₀ : List (LedgerE K₀)
  /-- (amendment, the lead 2026-11-26) For each `genL` visit in order, its shift's witness: `(h₀,
  none)` for `ι h₀`, `(h₀, some i)` for `ι h₀ · σᵢ`. -/
  shifts₀ : List (K₀ × Option ℕ)
  /-- (stage 2, the lead 2026-11-27: the positivity witness) For each ledger entry in order, for an
  exact log entry `logK i c b false`: `(p, n, q)`, the input's subterm `p = log a`, an odd `n` and a
  rational `q > 0` with `a = q·bⁿ·Π aⱼ^{kⱼ}`, each `aⱼ` an `exp` or a `log`'s argument in the
  input (`posOK`); other entries' items are not read. -/
  posW : List (ℕ × ℤ × ℚ)

/-- (amendment, the lead 2026-11-26) A visit uses log entry `i` alone among the log entries with an
odd coefficient. -/
def oddLone {K K' : Type} [Field K] [DecidableEq K] (L : List (LedgerE K)) (vs : List (ℕ × AnnC K')) (i : ℕ) : Bool :=
  vs.any fun pa =>
    let odd (m : List ℤ) : Bool := m.getD i 0 % 2 != 0 &&
      (List.range L.length).all fun j => j == i || !(isLogAt L j) || m.getD j 0 == 0
    match pa.2 with
    | .genE _ _ _ m | .rwE _ m | .rwL _ _ m => odd m
    | _ => false

/-- (amendment, the lead 2026-11-26) Every **exact** log entry has an odd lone use. -/
def exactOK {K K' : Type} [Field K] [DecidableEq K] (L : List (LedgerE K)) (vs : List (ℕ × AnnC K')) : Bool :=
  (List.range L.length).all fun i => match L[i]? with
    | some (.logK _ _ _ false) => oddLone L vs i
    | _ => true

/-- **TB-D3.** The certificate over `K'` (symbols `σ`, supplied with the run), with an optional
descent to `K₀`. -/
structure RepCertC (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  visit : List (ℕ × AnnC K)
  ledger : List (LedgerE K)
  descent : Option (DescentC K₀)

/-! ## TB-D4: the checker -/

section Checker

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The checker's state: ADR 0018's (tower, values) and each generator's shift `hⱼ` (`0` for exp
steps). -/
structure StC (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  val : List (ℕ × LvlK K n)
  sh : List K

def StC.init : StC K := ⟨0, .base, [], []⟩

def StC.get (s : StC K) (p : ℕ) : Option (LvlK K s.n) := (s.val.find? (·.1 = p)).map (·.2)

def StC.getE (s : StC K) (p : ℕ) : Except String (LvlK K s.n) :=
  match s.get p with
  | some v => .ok v
  | none => .error s!"position {p} used before it is visited"

def StC.set (s : StC K) (p : ℕ) (v : LvlK K s.n) : StC K := ⟨s.n, s.T, s.val ++ [(p, v)], s.sh⟩

/-- Push a step; the position's value is `f t` at the new level. -/
def StC.push (s : StC K) (st : StepK K s.n) (p : ℕ) (h : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) : StC K :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, f (LvlK.t s.n))],
    s.sh ++ [h]⟩

/-- **(v2)** Push a witness step: no position gets a value. -/
def StC.pushW (s : StC K) (st : StepK K s.n) (h : K) : StC K :=
  ⟨s.n + 1, s.T.snoc st, s.val.map fun pv => (pv.1, LvlK.up pv.2), s.sh ++ [h]⟩

/-- `Σ kⱼ hⱼ` over the generators. -/
def StC.shK (s : StC K) (k : List ℤ) : K :=
  (k.zip s.sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0

/-- **TB-D4. One visit.** `σ` the symbols, `L` the ledger. -/
def visitC (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (s : StC K) (p : ℕ)
    (a : AnnC K) : Except String (StC K) := do
  if let .genW u h := a then
    let uv : LvlK K s.n := u.eval s.n
    if hv : uv = 0 then throw s!"position {p}: witness 0"
    else return s.pushW (.log uv hv) h
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : ExprK K) := s.getE (posOf sub c)
  let lenOK (k : List ℤ) (m : List ℤ) : Bool :=
    k.length == s.n && decide (m.length ≤ L.length) && absEven L m
  match node, a with
  | .x, .plain => pure (s.set p (LvlK.x s.n))
  | .cst c, .plain => pure (s.set p (LvlK.cst s.n c))
  | .add b c, .plain => do pure (s.set p ((← ch b) + (← ch c)))
  | .mul b c, .plain => do pure (s.set p ((← ch b) * (← ch c)))
  | .neg b, .plain => do pure (s.set p (- (← ch b)))
  | .inv b, .plain => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: inverse of 0"
      pure (s.set p v⁻¹)
  | .zpow b z, .plain => do
      let v ← ch b
      if z < 0 ∧ v = 0 then throw s!"position {p}: negative power of 0"
      pure (s.set p (v ^ z))
  | .log b, .genL h => do
      let v ← ch b
      if hv : v = 0 then throw s!"position {p}: log 0"
      else pure (s.push (.log v hv) p h (fun t => t - LvlK.cst (s.n + 1) h))
  | .exp b, .genE d c q m => do
      let v ← ch b
      if d = 0 then throw s!"position {p}: scale 0"
      if !lenOK c m then throw s!"position {p}: witness length"
      if q - s.shK c ≠ combA σ L m then throw s!"position {p}: dropped constant not in the ledger"
      let arg := (v - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK K s.n)
      let corr := radProdK (fun j => - vecOf c s.n j) s.T.rad * LvlK.cst s.n (combB σ L m)
      pure (s.push (.exp arg) p 0 (fun t => npowB t d * LvlK.up corr))
  | .exp b, .rwE k m => do
      let v ← ch b
      if !lenOK k m then throw s!"position {p}: witness length"
      let some q := constOfK (v - combZ (vecOf k s.n) s.T.theta)
        | throw s!"position {p}: exp identity fails"
      if q + s.shK k ≠ combA σ L m then throw s!"position {p}: exp constant not in the ledger"
      pure (s.set p (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ L m)))
  | .log b, .rwL N k m => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: log 0"
      if N = 0 then throw s!"position {p}: N = 0"
      if !lenOK k m then throw s!"position {p}: witness length"
      if npowB v N ≠ LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad then
        throw s!"position {p}: log identity fails"
      let lam : K := (combA σ L m - s.shK k) / (N : K)
      pure (s.set p (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta + LvlK.cst s.n lam))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

/-- (amendment, the lead 2026-11-26) Each shift is `ι h₀` or `ι h₀ · σᵢ` (`i < J`), by its witness. -/
def shiftsOK {K₀ : Type} (ι : K₀ → K) (J : ℕ) (σ : List K) (hs : List K) (ws : List (K₀ × Option ℕ)) :
    Bool :=
  hs.length == ws.length && (hs.zip ws).all fun hw => match hw.2.2 with
    | none => hw.1 == ι hw.2.1
    | some i => decide (i < J) && hw.1 == ι hw.2.1 * σ.getD i 0

/-- (stage 2, the positivity witness) An expression as a constant times atoms with integer
exponents, through `cst`, `mul`, `inv`, `zpow` and `neg`; any other node is an atom. -/
def flatP : ExprK K → K × List (ExprK K × ℤ)
  | .cst c => (c, [])
  | .mul a b => ((flatP a).1 * (flatP b).1, (flatP a).2 ++ (flatP b).2)
  | .inv a => ((flatP a).1⁻¹, (flatP a).2.map fun tk => (tk.1, -tk.2))
  | .zpow a k => ((flatP a).1 ^ k, (flatP a).2.map fun tk => (tk.1, tk.2 * k))
  | .neg a => (-(flatP a).1, (flatP a).2)
  | e => (1, [(e, 1)])

/-- (stage 2) An atom whose value lies in `P` wherever the input is defined: an `exp`, or the
argument of one of the input's `log`s. -/
def posAtom (sub : List (ExprK K)) : ExprK K → Bool
  | .exp _ => true
  | t => sub.contains (.log t)

/-- (stage 2) One positivity witness `(p, n, q)` for `b`: `sub[p] = log a`, `n` odd, `q > 0`, every
atom of `a` a `posAtom`, and `a`'s constant `= q·bⁿ`. -/
def posWitOK (sub : List (ExprK K)) (b : K) (w : ℕ × ℤ × ℚ) : Bool :=
  match sub[w.1]? with
  | some (.log a) => w.2.1 % 2 == 1 && decide (0 < w.2.2) &&
      (flatP a).2.all (fun tk => posAtom sub tk.1) && (flatP a).1 == (w.2.2 : K) * b ^ w.2.1
  | _ => false

/-- (stage 2, the lead 2026-11-27) Every exact log entry has a positivity witness. -/
def posOK (sub : List (ExprK K)) (L : List (LedgerE K)) (ws : List (ℕ × ℤ × ℚ)) : Bool :=
  (List.range L.length).all fun i => match L[i]? with
    | some (.logK _ _ b false) => posWitOK sub b (ws.getD i (0, 0, 0))
    | _ => true

/-- **TB-D4.** Run the visits in order. -/
def walkC (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (vs : List (ℕ × AnnC K)) :
    Except String (StC K) :=
  vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) StC.init

/-- **TB-D4.** The checked output: the tower and values over `K'`, the ledger, and, when the
certificate's descent passes, the tower and top value over `K₀` (the symbols cancelled). -/
structure RepOutC (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K]
    [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  vals : List (ℕ × LvlK K n)
  sh : List K
  top : LvlK K n
  ledger : List (LedgerE K)
  descent : Option (TowerK K₀ n × LvlK K₀ n)

/-- **TB-D4. The checker.** `ι : K₀ →+* K'` the inclusion (`FQL.liftFn 3` for `FQ`), `J` the
number of symbols, `σ` the symbols. The descent is checked (lifts equal, step by step, and the top
value), and the tower over `K₀` must be regular (`regularS`); without a descent, the tower over
`K'` must be regular. -/
def repOfC (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K) :
    Except String (RepOutC K₀ K) := do
  if σ.length ≠ J then throw "symbols"
  if !ledgerOK J c.ledger then throw "the ledger is not well formed"
  if !exactOK c.ledger c.visit then throw "an exact log entry has no odd lone use"
  let sub := e.subterms
  let s ← walkC σ c.ledger sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  let v ← s.getE (sub.length - 1)
  match c.descent with
  | none =>
    if !regularS s.T then throw "the tower is not regular"
    pure ⟨s.n, s.T, s.val, s.sh, v, c.ledger, none⟩
  | some d =>
    if h : d.n = s.n then
      let T₀' : TowerK K₀ s.n := h ▸ d.T₀
      let top₀ : LvlK K₀ s.n := h ▸ d.top₀
      if !towEq (TowerK.mapF ι T₀') s.T then throw "descent: the tower does not match"
      if LvlK.mapF ι s.n top₀ ≠ v then throw "descent: the top value does not match"
      if c.ledger ≠ d.ledger₀.map (LedgerE.map ι) then throw "descent: the ledger is not over K₀"
      if !(shiftsOK ι J σ (c.visit.filterMap fun pa => match pa.2 with | .genL h => some h | _ => none)
          d.shifts₀) then throw "descent: a shift is not over K₀"
      if !regularS T₀' then throw "the tower is not regular"
      if !posOK sub c.ledger d.posW then throw "descent: an exact log entry has no positivity witness"
      pure ⟨s.n, s.T, s.val, s.sh, v, c.ledger, some (T₀', top₀)⟩
    else throw "descent: level"

end Checker

end Risch.TB

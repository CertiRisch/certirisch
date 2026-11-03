import Risch.Run.Stages
import Risch.Rde.Liouvillian
import Risch.Linear.Arr

/-!
# The Liouvillian stage, executed, and its agreement with the model (ADR 0005 P10b, A13–A19, A22)

* `ParamRdeAns.map`; `ansCheckX` (decides `Check`), `ParamRdeAns.check_map_iff` (A17);
* `LStateX` with `next`, and `next_agree`;
* `liouInitX` (A16), `liouRunX` and `liouQueriesX` with an `Option` oracle (H-1), with
  `oracleL`/`junkAns` (M-2) and their agreement on success (A18, A18′);
* `toOutX` (A19); P6's algorithms under `φ` (A13–A15); `constFieldAns_map` (A22).
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

/-- An answer mapped along a ring hom (entrywise). -/
def ParamRdeAns.map {k K : Type*} [Field k] [Field K] (φ : k →+* K) {m : ℕ}
    (a : ParamRdeAns k m) : ParamRdeAns K m :=
  ⟨a.r, fun j => φ (a.f j), a.s, fun l j => φ (a.A l j), fun l => φ (a.W l)⟩

section Check

variable {K : Type*} [Field K] [DecidableEq K] [Differential K] {L : Type*} [Field L]
  [Differential L]

/-- The executable answer check (decides `ParamRdeAns.Check`). -/
def ansCheckX (b : K) {m : ℕ} (g : Fin m → K) (ans : ParamRdeAns K m) : Bool :=
  decide ((∀ l j, (ans.A l j)′ = 0) ∧ ∀ j : Fin (m + ans.r), ∑ l, ans.W l * ans.A l j =
      Fin.addCases (fun i => -g i) (fun j' => (ans.f j')′ + b * ans.f j') j)

theorem ansCheckX_iff (b : K) {m : ℕ} (g : Fin m → K) (ans : ParamRdeAns K m) :
    ansCheckX b g ans = true ↔ ans.Check b g := decide_eq_true_iff

/-- **(T) A17, both directions.** -/
theorem ParamRdeAns.check_map_iff (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (b : K) {m : ℕ}
    (g : Fin m → K) (ans : ParamRdeAns K m) :
    (ParamRdeAns.map φ ans).Check (φ b) (fun i => φ (g i)) ↔ ans.Check b g := by
  have hc : ∀ x : K, (φ x)′ = 0 ↔ x′ = 0 := fun x => by
    rw [← hD, map_eq_zero_iff φ φ.injective]
  unfold ParamRdeAns.Check
  refine and_congr (forall₂_congr fun l j => hc _) ?_
  show (∀ j : Fin (m + ans.r), _) ↔ _
  refine forall_congr' fun j => ?_
  show (∑ l : Fin ans.s, φ (ans.W l) * φ (ans.A l j)) =
      Fin.addCases (motive := fun _ => L) (fun i => -φ (g i))
        (fun j' => (φ (ans.f j'))′ + φ b * φ (ans.f j')) j ↔
    (∑ l, ans.W l * ans.A l j) = Fin.addCases (fun i => -g i) (fun j' => (ans.f j')′ + b * ans.f j') j
  have key : Fin.addCases (motive := fun _ => L) (fun i => -φ (g i))
      (fun j' => (φ (ans.f j'))′ + φ b * φ (ans.f j')) j =
      φ (Fin.addCases (motive := fun _ => K) (fun i => -g i)
        (fun j' => (ans.f j')′ + b * ans.f j') j) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left, map_neg]
    · simp only [Fin.addCases_right, map_add, map_mul, hD]
  rw [key, show (∑ l : Fin ans.s, φ (ans.W l) * φ (ans.A l j)) = φ (∑ l, ans.W l * ans.A l j) by
    simp only [map_sum, map_mul]]
  exact φ.injective.eq_iff

/-- The empty answer (used by `oracleL` off the image of `φ`). -/
def junkAns (L : Type*) [Field L] (M : ℕ) : ParamRdeAns L M :=
  ⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0⟩

/-- The filler passes `Check` only for `g = 0`. -/
theorem junkAns_check_iff (b : L) {M : ℕ} (g : Fin M → L) :
    (junkAns L M).Check b g ↔ ∀ i, g i = 0 := by
  constructor
  · rintro ⟨-, h⟩ i
    have := h (Fin.castAdd 0 i)
    erw [Fin.addCases_left, Fin.sum_univ_zero] at this
    exact neg_eq_zero.mp this.symm
  · intro hg
    refine ⟨fun l => l.elim0, fun j => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => i.elim0) j
    erw [Fin.addCases_left, Fin.sum_univ_zero]
    rw [hg i, neg_zero]

open Classical in
/-- **The model oracle** (review M-2). -/
noncomputable def oracleL (φ : K →+* L)
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M)) (M : ℕ) (y : Fin M → L) :
    ParamRdeAns L M :=
  if h : ∃ x : Fin M → K, (fun l => φ (x l)) = y then
    match oracle M h.choose with
    | some a => ParamRdeAns.map φ a
    | none => junkAns L M
  else junkAns L M

/-- `oracleL` on a mapped query. -/
theorem oracleL_spec (φ : K →+* L)
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M)) {M : ℕ} (x : Fin M → K)
    (a : ParamRdeAns K M) (ha : oracle M x = some a) :
    oracleL φ oracle M (fun l => φ (x l)) = ParamRdeAns.map φ a := by
  have hex : ∃ x' : Fin M → K, (fun l => φ (x' l)) = fun l => φ (x l) := ⟨x, rfl⟩
  have hx : hex.choose = x := funext fun l => φ.injective (congrFun hex.choose_spec l)
  rw [oracleL, dif_pos hex]
  split
  · rename_i a' h'
    rw [hx, ha] at h'
    cases h'; rfl
  · rename_i h'
    rw [hx, ha] at h'
    cases h'

end Check

section Agreement

variable {K : Type*} [Field K] [DecidableEq K] {L : Type*} [Field L]

/-- The executable state of the Liouvillian rounds (CompPoly polynomials). -/
structure LStateX (K : Type*) [Field K] (m : ℕ) where
  M : ℕ
  emb : Fin m → Fin M
  P : Fin M → Poly K
  Q : Fin M → Poly K
  rows : List (Fin M → K)

/-- Its image in the model under a ring hom `φ` (with `toPoly`). -/
noncomputable def LStateX.toModel (φ : K →+* L) {m : ℕ} (S : LStateX K m) : LState L m :=
  ⟨S.M, S.emb, fun l => (CompPoly.CPolynomial.toPoly (S.P l)).map φ,
    fun l => (CompPoly.CPolynomial.toPoly (S.Q l)).map φ, S.rows.map fun v j => φ (v j)⟩

/-- The executable round (computable), following `LState.next` (v3: body given). -/
def LStateX.next (η₀ : K) {m : ℕ} (S : LStateX K m) (j : ℕ) (ans : ParamRdeAns K S.M) :
    LStateX K m where
  M := S.M + ans.r
  emb := fun i => Fin.castAdd ans.r (S.emb i)
  P := Fin.append S.P fun x => CompPoly.CPolynomial.C (ans.f x) * CompPoly.CPolynomial.X ^ j
  Q := Fin.append (fun l => S.Q l - CompPoly.CPolynomial.C ((S.Q l).coeff j) *
      CompPoly.CPolynomial.X ^ j)
    fun x => -(CompPoly.CPolynomial.C (η₀ * j * ans.f x) * CompPoly.CPolynomial.X ^ (j - 1))
  rows := S.rows.map (fun v => Fin.append v 0) ++ List.ofFn ans.A

/-- **Round agreement** (representative; one such lemma per executable stage). The executable
round, mapped, is the model round on the mapped state and answer. **v3: proved** for every input
(including the degenerate `r = 0`, `M = 0`, `j = 0`, `η₀ = 0`; `~/scratch/p10b/Agree.lean`). -/
theorem LStateX.next_agree (φ : K →+* L) (η₀ : K) {m : ℕ} (S : LStateX K m) (j : ℕ)
    (ans : ParamRdeAns K S.M) :
    (S.next η₀ j ans).toModel φ = (S.toModel φ).next (φ η₀) j (ParamRdeAns.map φ ans) := by
  simp only [LStateX.next, LStateX.toModel, LState.next, ParamRdeAns.map]
  congr 1
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp
    · simp [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Fin.append_left, CompPoly.CPolynomial.toPoly_sub,
        CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        ← CompPoly.CPolynomial.coeff_toPoly, Polynomial.coeff_map]
    · simp [CompPoly.CPolynomial.toPoly_neg, CompPoly.CPolynomial.toPoly_mul,
        CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow,
        CompPoly.CPolynomial.X_toPoly]
  · simp only [List.map_append, List.map_map, Function.comp_def, List.map_ofFn]
    congr 1
    · refine List.map_congr_left fun v _ => ?_
      funext l
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · show φ (Fin.append v (0 : Fin ans.r → K) (Fin.castAdd ans.r i)) =
          Fin.append (fun j => φ (v j)) (0 : Fin ans.r → L) (Fin.castAdd ans.r i)
        rw [Fin.append_left, Fin.append_left]
      · show φ (Fin.append v (0 : Fin ans.r → K) (Fin.natAdd S.M i)) =
          Fin.append (fun j => φ (v j)) (0 : Fin ans.r → L) (Fin.natAdd S.M i)
        rw [Fin.append_right, Fin.append_right]
        simp

end Agreement

/-! ### P6's ConstantSystem, kernel and solve under `φ` (A13–A15) -/

section P6

variable {K : Type*} [Field K] {L : Type*} [Field L]

/-- **(M) A15.** `constantSystem` commutes with an injective differential `φ`, for any
decidability instances. -/
theorem constantSystem_map [Differential K] [Differential L] [DecidableEq K] [DecidableEq L]
    (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) {n : ℕ} (E : List (Risch.Linear.Eqn K n)) :
    (Risch.Linear.constantSystem E).map (fun e => (fun j => φ (e.1 j), φ e.2)) =
      Risch.Linear.constantSystem (E.map fun e => (fun j => φ (e.1 j), φ e.2)) := by
  set ψ : Risch.Linear.Eqn K n → Risch.Linear.Eqn L n := fun e => (fun j => φ (e.1 j), φ e.2)
  have hne : ∀ x : K, (φ x)′ ≠ 0 ↔ x′ ≠ 0 := fun x => by
    rw [← hD, Ne, map_eq_zero_iff φ φ.injective]
  have hstep : ∀ (j : Fin n) (E : List (Risch.Linear.Eqn K n)),
      (Risch.Linear.csStep j E).map ψ = Risch.Linear.csStep j (E.map ψ) := by
    intro j E
    unfold Risch.Linear.csStep
    rw [List.find?_map]
    have hp : ((fun e : Risch.Linear.Eqn L n => decide ((e.1 j)′ ≠ 0)) ∘ ψ) =
        fun e => decide ((e.1 j)′ ≠ 0) := by
      funext e; simp only [Function.comp_apply, ψ]; exact decide_eq_decide.mpr (hne _)
    rw [hp]
    cases E.find? (fun e => decide ((e.1 j)′ ≠ 0)) with
    | none => rfl
    | some e =>
      simp only [Option.map_some, List.map_cons, List.map_map, Function.comp_def, ψ]
      congr 1
      · simp [map_div₀, hD]
      · refine List.map_congr_left fun f _ => ?_
        simp [map_div₀, hD, map_sub, map_mul]
  have haux : ∀ (i : ℕ) (E : List (Risch.Linear.Eqn K n)),
      (Risch.Linear.csAux i E).map ψ = Risch.Linear.csAux i (E.map ψ) := by
    intro i
    induction i with
    | zero => intro E; rfl
    | succ i ih =>
      intro E
      unfold Risch.Linear.csAux
      split_ifs
      · rw [hstep, ih]
      · exact ih E
  exact haux n E

theorem findFin_congr : ∀ {m : ℕ} (p q : Fin m → Prop) [DecidablePred p] [DecidablePred q],
    (∀ i, p i ↔ q i) → Risch.Linear.findFin p = Risch.Linear.findFin q
  | 0, _, _, _, _, _ => rfl
  | m + 1, p, q, _, _, h => by
    unfold Risch.Linear.findFin
    by_cases h0 : p 0
    · rw [if_pos h0, if_pos ((h 0).mp h0)]
    · rw [if_neg h0, if_neg (fun h1 => h0 ((h 0).mpr h1)),
        findFin_congr (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ)]

variable [DecidableEq K] [DecidableEq L]

/-- **(M) A13.** `kernel` commutes with `φ`. -/
theorem kernel_map' (φ : K →+* L) : ∀ (m n : ℕ) (A : Fin m → Fin n → K),
    (Risch.Linear.kernel m n A).map (fun v j => φ (v j)) =
      Risch.Linear.kernel m n (fun i j => φ (A i j))
  | _, 0, _ => rfl
  | 0, n + 1, A => by
    simp only [Risch.Linear.kernel, List.map_map, Function.comp_def]
    refine List.map_congr_left fun j _ => funext fun i => ?_
    by_cases h : i = j <;> simp [Pi.single_apply, h]
  | m + 1, n + 1, A => by
    rw [Risch.Linear.kernel.eq_3 m n A, Risch.Linear.kernel.eq_3 m n (fun i j => φ (A i j))]
    have key : ∀ (i1 : DecidablePred fun i => φ (A i 0) ≠ 0)
        (i2 : DecidablePred fun i => A i 0 ≠ 0),
        @Risch.Linear.findFin _ (fun i => φ (A i 0) ≠ 0) i1 =
          @Risch.Linear.findFin _ (fun i => A i 0 ≠ 0) i2 := fun i1 i2 =>
      findFin_congr _ _ (fun i => map_ne_zero φ)
    rw [key _ (fun i => instDecidableNot)]
    cases Risch.Linear.findFin (fun i => A i 0 ≠ 0) with
    | none =>
      simp only [List.map_cons, List.map_map]
      rw [← kernel_map' φ (m + 1) n (fun i j => A i j.succ)]
      congr 1
      · funext j; by_cases h : j = 0 <;> simp [Pi.single_apply, h]
      · simp only [List.map_map]
        refine List.map_congr_left fun v _ => funext fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
    | some p =>
      simp only [List.map_map]
      have ih := kernel_map' φ m n
        (fun i j => A (p.succAbove i) j.succ - A (p.succAbove i) 0 / A p 0 * A p j.succ)
      simp only [map_sub, map_mul, map_div₀] at ih
      rw [← ih]
      simp only [List.map_map]
      refine List.map_congr_left fun v _ => funext fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [map_div₀, map_sum, map_neg, map_mul]
      · simp

/-- **(M) A14.** `solve` commutes with `φ`. -/
theorem solve_map' (φ : K →+* L) : ∀ (m n : ℕ) (A : Fin m → Fin n → K) (u : Fin m → K),
    (Risch.Linear.solve m n A u).map (fun x j => φ (x j)) (fun y i => φ (y i)) =
      Risch.Linear.solve m n (fun i j => φ (A i j)) (fun i => φ (u i))
  | m, 0, A, u => by
    rw [Risch.Linear.solve.eq_1 m u A, Risch.Linear.solve.eq_1 m (fun i => φ (u i))
      (fun i j => φ (A i j))]
    have key : ∀ (i1 : DecidablePred fun i => φ (u i) ≠ 0)
        (i2 : DecidablePred fun i => u i ≠ 0),
        @Risch.Linear.findFin _ (fun i => φ (u i) ≠ 0) i1 =
          @Risch.Linear.findFin _ (fun i => u i ≠ 0) i2 := fun i1 i2 =>
      findFin_congr _ _ (fun i => map_ne_zero φ)
    rw [key _ (fun i => instDecidableNot)]
    cases Risch.Linear.findFin (fun i => u i ≠ 0) with
    | some i =>
      simp only [Sum.map_inr]
      congr 1; funext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
    | none => simp only [Sum.map_inl]; congr 1; funext j; exact j.elim0
  | 0, n + 1, A, u => by
    rw [Risch.Linear.solve.eq_2 n A u, Risch.Linear.solve.eq_2 n (fun i j => φ (A i j))]
    simp only [Sum.map_inl]; congr 1; funext j; simp
  | m + 1, n + 1, A, u => by
    rw [Risch.Linear.solve.eq_3 m n A u, Risch.Linear.solve.eq_3 m n (fun i j => φ (A i j))]
    have key : ∀ (i1 : DecidablePred fun i => φ (A i 0) ≠ 0)
        (i2 : DecidablePred fun i => A i 0 ≠ 0),
        @Risch.Linear.findFin _ (fun i => φ (A i 0) ≠ 0) i1 =
          @Risch.Linear.findFin _ (fun i => A i 0 ≠ 0) i2 := fun i1 i2 =>
      findFin_congr _ _ (fun i => map_ne_zero φ)
    rw [key _ (fun i => instDecidableNot)]
    cases Risch.Linear.findFin (fun i => A i 0 ≠ 0) with
    | none =>
      simp only
      rw [← solve_map' φ (m + 1) n (fun i j => A i j.succ) u]
      cases Risch.Linear.solve (m + 1) n (fun i j => A i j.succ) u with
      | inl x =>
        simp only [Sum.map_inl]
        congr 1; funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
      | inr y => rfl
    | some p =>
      simp only
      have ih := solve_map' φ m n
        (fun i j => A (p.succAbove i) j.succ - A (p.succAbove i) 0 / A p 0 * A p j.succ)
        (fun i => u (p.succAbove i) - A (p.succAbove i) 0 / A p 0 * u p)
      simp only [map_sub, map_mul, map_div₀] at ih
      rw [← ih]
      cases Risch.Linear.solve m n
        (fun i j => A (p.succAbove i) j.succ - A (p.succAbove i) 0 / A p 0 * A p j.succ)
        (fun i => u (p.succAbove i) - A (p.succAbove i) 0 / A p 0 * u p) with
      | inl x =>
        simp only [Sum.map_inl]
        congr 1; funext j; refine Fin.cases ?_ (fun j => ?_) j
        · simp [map_div₀, map_sum, map_sub, map_mul]
        · simp
      | inr y =>
        simp only [Sum.map_inr]
        congr 1; funext i
        refine p.succAboveCases ?_ (fun i => ?_) i
        · simp [map_sum, map_neg, map_mul, map_div₀]
        · simp

/-- **(M) A13.** `kernel` commutes with `φ`. -/
theorem kernel_map (φ : K →+* L) (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) :
    (Risch.Linear.kernel m n A).map (fun v j => φ (v j)) =
      Risch.Linear.kernel m n (fun i j => φ (A i j)) := kernel_map' φ m n A

/-- **(M) A14.** `solve` commutes with `φ`. -/
theorem solve_map (φ : K →+* L) (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (u : Fin m → K) :
    (Risch.Linear.solve m n A u).map (fun x j => φ (x j)) (fun y i => φ (y i)) =
      Risch.Linear.solve m n (fun i j => φ (A i j)) (fun i => φ (u i)) := solve_map' φ m n A u

end P6

/-! ### The initial state, the rounds and the queries (A16, A18, A18′) -/

section Run

variable {K : Type*} [Field K] [DecidableEq K] [Differential K] {L : Type*} [Field L]
  [Differential L]

/-- `lowPart`, executed. -/
def lowPartX (n : ℕ) (x : Poly K) : Poly K :=
  ∑ j ∈ Finset.range (n + 1), CompPoly.CPolynomial.C (x.coeff j) * CompPoly.CPolynomial.X ^ j

/-- `highEqs`, executed. -/
def highEqsX {m : ℕ} (q : Fin m → Poly K) (n : ℕ) : List (Risch.Linear.Eqn K m) :=
  (List.range' (n + 1) (Finset.univ.sup fun i => (q i).natDegree)).map
    fun j => (fun i => (q i).coeff j, 0)

/-- **The executable initial state** (array-based ConstantSystem, P10a.1). -/
def liouInitX {m : ℕ} (q : Fin m → Poly K) (n : ℕ) : LStateX K m where
  M := m
  emb := id
  P := 0
  Q := fun i => lowPartX n (q i)
  rows := (Risch.Linear.constantSystemArr m ((highEqsX q n).map fun e => (Array.ofFn e.1, e.2))).map
    fun e => Risch.Linear.Arr.toVec m e.1

theorem pm_lowPartX (φ : K →+* L) (n : ℕ) (x : Poly K) :
    pm φ (lowPartX n x) = lowPart n (pm φ x) := by
  have hpm : ∀ p, pm φ p = ((Polynomial.mapRingHom φ).comp
      (CompPoly.CPolynomial.ringEquiv (R := K)).toRingHom) p := fun p => rfl
  simp only [lowPartX, lowPart]
  rw [hpm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hpm]
  rw [pm_mul, pm_C, pm_pow, pm_X, coeff_pm]

/-- **(C) A16.** -/
theorem liouInitX_agree [DecidableEq L] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ}
    (q : Fin m → Poly K) (n : ℕ) :
    (liouInitX q n).toModel φ = liouInit (fun i => pm φ (q i)) n := by
  have hrows : (Risch.Linear.constantSystemArr m ((highEqsX q n).map fun e =>
      (Array.ofFn e.1, e.2))).map (fun e => Risch.Linear.Arr.toVec m e.1) =
      (Risch.Linear.constantSystem (highEqsX q n)).map Prod.fst := by
    have := Risch.Linear.constantSystemArr_eq m ((highEqsX q n).map fun e => (Array.ofFn e.1, e.2))
    rw [List.map_map] at this
    simp only [Function.comp_def, Risch.Linear.Arr.toVec_ofFn] at this
    rw [List.map_id'] at this
    rw [← this, List.map_map]
    rfl
  have hhigh : (highEqsX q n).map (fun e => (fun j => φ (e.1 j), φ e.2)) =
      highEqs (fun i => pm φ (q i)) n := by
    simp only [highEqsX, highEqs, List.map_map, natDegree_pm]
    refine List.map_congr_left fun j _ => ?_
    simp [coeff_pm]
  have hcs := @constantSystem_map K _ L _ _ _ _ (fun a b => Classical.propDecidable (a = b)) φ hD _
    (highEqsX q n)
  rw [hhigh] at hcs
  simp only [liouInitX, LStateX.toModel, liouInit]
  congr 1
  · funext l; simp [CompPoly.CPolynomial.toPoly_zero]
  · funext i; exact pm_lowPartX φ n (q i)
  · rw [hrows, List.map_map]
    convert congrArg (List.map Prod.fst) hcs using 1
    rw [List.map_map]
    rfl

/-- The executable rounds (`liouRun`), with an `Option` oracle (H-1). -/
def liouRunX (η₀ : K) (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M)) {m : ℕ} :
    ℕ → LStateX K m → Option (LStateX K m)
  | 0, S => some S
  | j + 1, S =>
    match oracle S.M (fun l => (S.Q l).coeff j) with
    | none => none
    | some a =>
      if ansCheckX 0 (fun l => (S.Q l).coeff j) a then liouRunX η₀ oracle j (S.next η₀ j a)
      else none

/-- The queries the executable rounds make, up to a failure. -/
def liouQueriesX (η₀ : K) (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M))
    {m : ℕ} : ℕ → LStateX K m → List (Σ M : ℕ, Fin M → K)
  | 0, _ => []
  | j + 1, S =>
    ⟨S.M, fun l => (S.Q l).coeff j⟩ ::
      match oracle S.M (fun l => (S.Q l).coeff j) with
      | none => []
      | some a =>
        if ansCheckX 0 (fun l => (S.Q l).coeff j) a then
          liouQueriesX η₀ oracle j (S.next η₀ j a)
        else []

theorem toModel_query (φ : K →+* L) {m : ℕ} (S : LStateX K m) (j : ℕ) :
    (S.toModel φ).query j = fun l => φ ((S.Q l).coeff j) := by
  funext l
  show ((CompPoly.CPolynomial.toPoly (S.Q l)).map φ).coeff j = _
  rw [coeff_map, ← CompPoly.CPolynomial.coeff_toPoly]

/-- **(O) A18 (on success).** -/
theorem liouRunX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M))
    {m : ℕ} : ∀ (n : ℕ) (S S' : LStateX K m), liouRunX η₀ oracle n S = some S' →
      liouRun (φ η₀) (oracleL φ oracle) n (S.toModel φ) = some (S'.toModel φ)
  | 0, S, S', h => by cases h; rfl
  | j + 1, S, S', h => by
    simp only [liouRunX] at h
    split at h
    · cases h
    · rename_i a ha
      split_ifs at h with hc
      have hc' := (ansCheckX_iff _ _ _).mp hc
      have hor : oracleL φ oracle (S.toModel φ).M ((S.toModel φ).query j) =
          ParamRdeAns.map φ a := by
        rw [toModel_query]; exact oracleL_spec φ oracle _ a ha
      rw [liouRun, hor, if_pos]
      · erw [← LStateX.next_agree]
        exact liouRunX_agree φ hD η₀ oracle j _ S' h
      · rw [toModel_query, show (0 : L) = φ 0 from (map_zero φ).symm]
        exact (ParamRdeAns.check_map_iff φ hD 0 _ a).mpr hc'

/-- **(O) A18′, query agreement (on success).** -/
theorem liouQueriesX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M))
    {m : ℕ} : ∀ (n : ℕ) (S S' : LStateX K m), liouRunX η₀ oracle n S = some S' →
      liouQueries (φ η₀) (oracleL φ oracle) n (S.toModel φ) =
          (liouQueriesX η₀ oracle n S).map (fun x => ⟨x.1, fun l => φ (x.2 l)⟩) ∧
        ∀ x ∈ liouQueriesX η₀ oracle n S, ∃ a, oracle x.1 x.2 = some a ∧ ansCheckX 0 x.2 a = true
  | 0, S, S', _ => ⟨rfl, by simp [liouQueriesX]⟩
  | j + 1, S, S', h => by
    simp only [liouRunX] at h
    split at h
    · cases h
    · rename_i a ha
      split_ifs at h with hc
      have hc' := (ansCheckX_iff _ _ _).mp hc
      have hor : oracleL φ oracle (S.toModel φ).M ((S.toModel φ).query j) =
          ParamRdeAns.map φ a := by
        rw [toModel_query]; exact oracleL_spec φ oracle _ a ha
      obtain ⟨ih1, ih2⟩ := liouQueriesX_agree φ hD η₀ oracle j _ S' h
      have hcm : (ParamRdeAns.map φ a).Check 0 ((S.toModel φ).query j) := by
        rw [toModel_query, show (0 : L) = φ 0 from (map_zero φ).symm]
        exact (ParamRdeAns.check_map_iff φ hD 0 _ a).mpr hc'
      constructor
      · simp only [liouQueries, liouQueriesX, ha, hc, if_true, List.map_cons]
        rw [hor, if_pos hcm]
        erw [← LStateX.next_agree, ih1]
        rw [toModel_query]
        rfl
      · intro x hx
        simp only [liouQueriesX, ha, hc, if_true, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨a, ha, hc⟩
        · exact ih2 x hx

end Run

/-! ### The output (A19), the bottom answer (A22) -/

section Out

variable {K : Type*} [Field K] [DecidableEq K] {L : Type*} [Field L]

/-- The executable output (`LState.toOut`). -/
structure ParamPolyOutX (K : Type*) [Field K] (m : ℕ) where
  r : ℕ
  h : Fin r → Poly K
  s : ℕ
  A : Fin s → Fin (m + r) → K

noncomputable def ParamPolyOutX.toModel (φ : K →+* L) {m : ℕ} (o : ParamPolyOutX K m) :
    ParamPolyOut L m :=
  ⟨o.r, fun j => pm φ (o.h j), o.s, fun l j => φ (o.A l j)⟩

/-- `LState.toOut`, executed. -/
def LStateX.toOutX {m : ℕ} (S : LStateX K m) : ParamPolyOutX K m where
  r := S.M
  h := S.P
  s := S.rows.length + m
  A := Fin.append (fun l => Fin.append (0 : Fin m → K) (S.rows.get l))
    fun i => Fin.append (-(Pi.single i (1 : K))) (Pi.single (S.emb i) 1)

theorem ofFn_get_map {α β : Type*} (l : List α) (f : α → β) :
    List.ofFn (fun i : Fin l.length => f (l.get i)) = l.map f :=
  List.ofFn_getElem_eq_map l f

/-- The rows of `toOut` as a list (any field). -/
theorem LState.ofFn_toOut_A {k : Type*} [Field k] {m : ℕ} (S : LState k m) :
    List.ofFn S.toOut.A = S.rows.map (fun v => Fin.append (0 : Fin m → k) v) ++
      (List.finRange m).map fun i => Fin.append (-(Pi.single i (1 : k))) (Pi.single (S.emb i) 1) := by
  simp only [LState.toOut]
  rw [List.ofFn_fin_append, ofFn_get_map]
  congr 1
  exact List.ofFn_eq_map

theorem LStateX.ofFn_toOutX_A {m : ℕ} (S : LStateX K m) :
    List.ofFn S.toOutX.A = S.rows.map (fun v => Fin.append (0 : Fin m → K) v) ++
      (List.finRange m).map fun i => Fin.append (-(Pi.single i (1 : K))) (Pi.single (S.emb i) 1) := by
  simp only [LStateX.toOutX]
  rw [List.ofFn_fin_append, ofFn_get_map]
  congr 1
  exact List.ofFn_eq_map

/-- **(C) A19, as lists**: the output's rows (`ofFn_toOutX_A`), mapped, are the model output's
rows. -/
theorem toOut_rows_agree (φ : K →+* L) {m : ℕ} (S : LStateX K m) :
    (S.rows.map (fun v => Fin.append (0 : Fin m → K) v) ++
      (List.finRange m).map fun i => Fin.append (-(Pi.single i (1 : K))) (Pi.single (S.emb i) 1)).map
        (fun v j => φ (v j)) = List.ofFn (S.toModel φ).toOut.A := by
  rw [LState.ofFn_toOut_A, List.map_append, List.map_map, List.map_map]
  simp only [LStateX.toModel, List.map_map]
  congr 1
  · refine List.map_congr_left fun v _ => ?_
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  · refine List.map_congr_left fun i _ => ?_
    funext j
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) j
    · simp only [Function.comp_apply, Fin.append_left, Pi.neg_apply]
      by_cases h : i' = i <;> simp [Pi.single_apply, h]
    · simp only [Function.comp_apply, Fin.append_right]
      by_cases h : i' = S.emb i
      · subst h
        erw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · erw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- **(C) A22.** The bottom answer. -/
theorem constFieldAns_map (φ : K →+* L) (b : K) {m : ℕ} (g : Fin m → K) :
    ParamRdeAns.map φ (Rde.constFieldAns b g) = Rde.constFieldAns (φ b) (fun i => φ (g i)) := by
  simp only [ParamRdeAns.map, Rde.constFieldAns]
  congr 1
  · funext j; fin_cases j; simp
  · funext l j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  · funext l; fin_cases l; simp

omit [DecidableEq K] in
/-- **(C) A19, the equality form** (as signed off): the executable output, mapped, is the model
output. The row count agrees only propositionally (`List.length_map`), hence the `HEq` step. -/
theorem LStateX.toOut_agree (φ : K →+* L) {m : ℕ} (S : LStateX K m) :
    S.toOutX.toModel φ = (S.toModel φ).toOut := by
  obtain ⟨M, e, P, Q, rows⟩ := S
  simp only [ParamPolyOutX.toModel, LStateX.toOutX, LState.toOut, LStateX.toModel]
  have hlen : rows.length = (rows.map fun v j => φ (v j)).length := (List.length_map _).symm
  congr 1
  · rw [hlen]
  · refine Function.hfunext (by rw [hlen]) fun l l' hl => ?_
    have hv : (l : ℕ) = l' := (Fin.heq_ext_iff (by rw [hlen])).mp hl
    apply heq_of_eq
    revert l' hv hl
    refine Fin.addCases (fun a => ?_) (fun i => ?_) l <;> intro l' hl hv
    · have hl' : l' = Fin.castAdd m ⟨a, by rw [← hlen]; exact a.2⟩ := by
        ext; simpa using hv.symm
      subst hl'
      funext j
      simp only [Fin.append_left]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) j
      · simp
      · simp only [Fin.append_right, List.get_eq_getElem, List.getElem_map]
    · have hl' : l' = Fin.natAdd (rows.map fun v j => φ (v j)).length i := by
        ext; simp at hv ⊢; omega
      subst hl'
      funext j
      simp only [Fin.append_right]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) j
      · simp only [Fin.append_left, Pi.neg_apply]
        by_cases h : i' = i <;> simp [Pi.single_apply, h]
      · simp only [Fin.append_right]
        by_cases h : i' = e i
        · subst h
          erw [Pi.single_eq_same, Pi.single_eq_same, map_one]
        · erw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- **(C) A20.** The re-encoding (block (7.18)): the basis `Rᵢ/h`, `Hⱼ/h` as fractions, the rows
entrywise. -/
def reencodeX {m r s : ℕ} (R : Fin m → Poly K) (H : Fin r → Poly K) (h : Poly K) (hh : h ≠ 0)
    (A : Fin s → Fin (m + r) → K) : (Fin (m + r) → RatFn K) × (Fin s → Fin (m + r) → K) :=
  (Fin.append (fun i => ⟨R i, h, hh⟩) (fun j => ⟨H j, h, hh⟩), A)

theorem reencodeX_agree (φ : K →+* L) {m r s : ℕ} (R : Fin m → Poly K) (H : Fin r → Poly K)
    (h : Poly K) (hh : h ≠ 0) (A : Fin s → Fin (m + r) → K) :
    (∀ i, rm φ ((reencodeX R H h hh A).1 (Fin.castAdd r i)) =
      algebraMap L[X] (RatFunc L) (pm φ (R i)) / algebraMap L[X] (RatFunc L) (pm φ h)) ∧
    (∀ j, rm φ ((reencodeX R H h hh A).1 (Fin.natAdd m j)) =
      algebraMap L[X] (RatFunc L) (pm φ (H j)) / algebraMap L[X] (RatFunc L) (pm φ h)) :=
  ⟨fun i => by simp only [reencodeX, Fin.append_left]; exact rm_eq φ _,
    fun j => by simp only [reencodeX, Fin.append_right]; exact rm_eq φ _⟩

/-- **(C, M) A21.** `W` by `solve` commutes with `φ` (A14). -/
theorem findW_agree (φ : K →+* L) [DecidableEq L] {s N : ℕ} (A : Matrix (Fin s) (Fin N) K)
    (vec : Fin N → K) :
    (Risch.Linear.solve N s A.transpose vec).map (fun x j => φ (x j)) (fun y i => φ (y i)) =
      Risch.Linear.solve N s (fun i j => φ (A.transpose i j)) (fun i => φ (vec i)) :=
  solve_map φ N s A.transpose vec

end Out

end Risch.Run

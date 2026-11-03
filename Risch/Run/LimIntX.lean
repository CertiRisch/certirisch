import Risch.Run.ParamAns
import Risch.Linear.ArrQ

/-!
# LimitedIntegrate on `Lvl n` and the IPP step's answer (ADR 0005 P10b)

`limitedIntegrateX T f w` asks `paramAns T ![f, −w]` (Bronstein Cor. 7.2.1, p.247: `f = Db + c·w`
iff `(1, c)` solves `Dy = c₀·f − c₁·w`). If `paramAns` fails, the answer is `fail` (review H-1).
Otherwise the array-based `solve` decides whether the answer's rows allow `c₀ = 1` (O3: with the
constant matrix over `ℚ` when its entries read as rationals, `solveSel`, the same answer by
`solveSel_eq`):
* a solution `(c, d)` gives `sol (Σ dⱼ fⱼ) c`. It is not proved here; the IPP step checks it
  (`ippCheckX`);
* an inconsistency vector gives `no`, which is proved sound in every model
  (`limitedIntegrateX_no`).
-/

universe u

namespace Risch.Run

open Polynomial Risch.Rde Risch.Linear Matrix
open scoped Differential

/-- The answer of LimitedIntegrate(`f`, `w`) on `Lvl n` (H-1): a solution, "no", or an internal
failure (`paramAns` returned `none`). -/
inductive LIAnswer (k : Type*) where
  | sol (b c : k)
  | no
  | fail

section System

variable {K : Type*} [Field K]

/-- The column of the unknown `j` of `(c₁, d)` among the columns `(c₀, c₁, d)`. -/
def liCol {r : ℕ} (j : Fin (1 + r)) : Fin (2 + r) := ⟨j + 1, by omega⟩

/-- The system `A·(1, x) = 0` as `M·x = u`. -/
def liMat (ans : ParamRdeAns K 2) : Fin ans.s → Fin (1 + ans.r) → K :=
  fun l j => ans.A l (liCol j)

def liRhs (ans : ParamRdeAns K 2) : Fin ans.s → K := fun l => -ans.A l 0

/-- Expanding a row on `(1, c, d)`. -/
theorem li_row_expand {L : Type*} [Field L] {r : ℕ} (a : Fin (2 + r) → L) (c : L)
    (d : Fin r → L) :
    ∑ j, a j * Fin.append ![1, c] d j =
      a 0 + ∑ j : Fin (1 + r), a (liCol j) * Fin.append ![c] d j := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.append_left]
  have h0 : (Fin.castAdd r (0 : Fin 2)) = 0 := rfl
  have h1 : Fin.castAdd r (1 : Fin 2) = liCol (Fin.castAdd r (0 : Fin 1)) := by
    ext; simp [liCol]
  have h2 : ∀ j : Fin r, Fin.natAdd 2 j = liCol (Fin.natAdd 1 j) := fun j => by
    ext; simp [liCol]; omega
  simp only [Fin.append_right]
  rw [h0, h1]
  simp only [h2, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  ring

end System

variable {n : ℕ}

/-- **LimitedIntegrate on `Lvl n`** (signed off, Appendix H v5). -/
def limitedIntegrateX (T : Tower n) (f w : Lvl n) : LIAnswer (Lvl n) :=
  match paramAns T ![f, -w] with
  | none => .fail
  | some ans =>
    match solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans))
        (Array.ofFn (liRhs ans)) with
    | .inl x =>
      let xv := Arr.toVec (1 + ans.r) x
      .sol (∑ j : Fin ans.r, xv (Fin.natAdd 1 j) * ans.f j) (xv (Fin.castAdd ans.r 0))
    | .inr _ => .no

theorem limitedIntegrateX_fail (T : Tower n) (f w : Lvl n) :
    limitedIntegrateX T f w = .fail ↔ paramAns T ![f, -w] = none := by
  unfold limitedIntegrateX
  cases paramAns T ![f, -w] with
  | none => simp
  | some ans =>
    simp only [reduceCtorEq, iff_false]
    split <;> simp

/-- **The "no" exit is sound** (from `paramAns_spec`, Cor. 7.2.1 and the inconsistency vector):
no `(b, c)` exists in any model. -/
theorem limitedIntegrateX_no (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f w : Lvl n) (h : limitedIntegrateX T f w = .no) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  rintro ⟨b, c, hc, hf⟩
  unfold limitedIntegrateX at h
  cases hans : paramAns T ![f, -w] with
  | none => rw [hans] at h; cases h
  | some ans =>
    rw [hans] at h
    simp only at h
    cases hs : solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r)
        (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
    | inl x => rw [hs] at h; cases h
    | inr y =>
      have hsol := (solveSel_eq (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r)
        (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans))).trans
        (solveArr_eq ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)))
      rw [hs, Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
      have hspec := solve_spec ans.s (1 + ans.r) (liMat ans) (liRhs ans)
      rw [← hsol] at hspec
      simp only [Sum.map_inr] at hspec
      obtain ⟨hy0, hyu⟩ := hspec
      set yv := Arr.toVec ans.s y
      -- the model solution `(1, c)` with `y = b`
      have hspan := (paramAns_spec T hT hreg C ![f, -w] ans hans).2
      obtain ⟨d, -, hA, -⟩ := hspan ![1, c] b
        (fun i => by
          refine Fin.cases ?_ (fun i => ?_) i
          · show (1 : MO C n)′ = 0; exact Derivation.map_one_eq_zero _
          · have : i = 0 := Subsingleton.elim _ _
            subst this; exact hc)
        (by
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, zero_mul, add_zero]
          rw [hf]; ring)
      -- the mapped system has the solution `(c, d)`
      let d' : Fin ans.r → MO C n := d
      let x' : Fin (1 + ans.r) → MO C n := Fin.append ![c] d'
      have hrow : ∀ l, ∑ j, emb C n (liMat ans l j) * x' j = emb C n (liRhs ans l) := by
        intro l
        have this : ∑ j : Fin (2 + ans.r), emb C n (ans.A l j) * Fin.append ![1, c] d' j = 0 :=
          hA l
        rw [li_row_expand (fun j => emb C n (ans.A l j))] at this
        simp only [liRhs, liMat, map_neg]
        linear_combination this
      apply hyu
      apply (emb C n).injective
      rw [map_zero]
      have e1 : emb C n (yv ⬝ᵥ liRhs ans) = ∑ l, emb C n (yv l) * emb C n (liRhs ans l) := by
        simp [dotProduct, map_sum, map_mul]
      rw [e1]
      simp_rw [← hrow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ∑ l, yv l * liMat ans l j = 0 := by
        have := congrFun hy0 j
        simpa [vecMul, dotProduct] using this
      calc ∑ l, emb C n (yv l) * (emb C n (liMat ans l j) * x' j)
          = emb C n (∑ l, yv l * liMat ans l j) * x' j := by
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
        _ = 0 := by rw [hj, map_zero, zero_mul]

/-! ## The IPP step's answer -/

/-- What one IPP step does with LimitedIntegrate's answer (and with the remainder's entry test,
review M-3): reduce, answer `notElementary`, or answer `unknown .internalError`. -/
inductive IPPStep (k : Type*) where
  | reduce (b c : k)
  | notElementary
  | internalError

def ippFromLI {k : Type*} : LIAnswer k → IPPStep k
  | .sol b c => .reduce b c
  | .no => .notElementary
  | .fail => .internalError

/-- **H-1: a failure is never a "no".** -/
theorem ippFromLI_fail {k : Type*} : ippFromLI (k := k) .fail = .internalError := rfl

theorem ippFromLI_notElementary {k : Type*} (a : LIAnswer k) :
    ippFromLI a = .notElementary ↔ a = .no := by cases a <;> simp [ippFromLI]

end Risch.Run

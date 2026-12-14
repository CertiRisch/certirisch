import Risch.GC.C2.Dedekind
import Risch.GC.K.Maximal
import Risch.GC.K.Place
import Risch.GC.Div.Data

/-!
# ADR 0065 C2, amendment A: A-D1–A-D5, the executable θ search (§12.7.3)

Coordinates are over the checked basis `B` (C1), with the certificate's structure constants (`prodCoords`, the
checker's own product). `thetaDet` is the determinant of the coordinates of `1, θ, …, θⁿ⁻¹` (`mdet`, the checker's
determinant), `thetaOK` tests `π ∤ thetaDet`, and `thetaAt` searches the small candidates of A-D4 and then the grid
`{0, …, n(n − 1)/2}ⁿ` (depth-first, stopping at the first success). Untrusted producer code: nothing here is read by
a checker.
-/

namespace Risch.GC.C2

open Risch.GC CompPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- **A-D1/A-D2 helper.** Coordinates of `θⁱ` (`θ` with coordinates `u`). -/
def powC (n : ℕ) (mc : MaxCert K) (u : List (Poly K)) : ℕ → List (Poly K)
  | 0 => mc.one
  | i + 1 => prodCoords n mc u (powC n mc u i)

/-- The matrix whose column `i` holds the coordinates of `θⁱ` (row `l`, column `i`). -/
def thetaMat (n : ℕ) (mc : MaxCert K) (u : List (Poly K)) : Mat K :=
  (List.range n).map fun l => (List.range n).map fun i => lget (powC n mc u i) l

/-- **A-D2.** The index `d(θ)`. -/
def thetaDet (n : ℕ) (mc : MaxCert K) (u : List (Poly K)) : Poly K := mdet (thetaMat n mc u) n

/-- **A-D3.** `π ∤ d(θ)`. -/
def thetaOK (n : ℕ) (mc : MaxCert K) (π : Poly K) (u : List (Poly K)) : Bool :=
  nred π (thetaDet n mc u) != 0

/-- The unit vector `eⱼ`. -/
def unitV (n j : ℕ) : List (Poly K) := (List.range n).map fun i => if i = j then 1 else 0

/-- **A-D4, the small candidates:** `eⱼ`; `eⱼ + k·eₗ`; `eⱼ + k·x·eₗ` (`j ≠ l`, `k = 1, 2, 3`). -/
def thetaSmall (n : ℕ) : List (List (Poly K)) :=
  let pairs := (List.range n).flatMap fun j => ((List.range n).filter (· ≠ j)).map fun l => (j, l)
  (List.range n).map (unitV n) ++
  ([1, 2, 3] : List ℕ).flatMap (fun k => pairs.map fun jl =>
    (List.range n).map fun i => (if i = jl.1 then 1 else 0) + (if i = jl.2 then pCK (k : K) else 0)) ++
  ([1, 2, 3] : List ℕ).flatMap (fun k => pairs.map fun jl =>
    (List.range n).map fun i => (if i = jl.1 then 1 else 0) + (if i = jl.2 then pCK (k : K) * pXK else 0))

/-- **A-D4, the grid**, depth first: coordinates `acc ++ [m, …]` with every `m ≤ D`. -/
def gridSearch (ok : List (Poly K) → Bool) (D : ℕ) : ℕ → List (Poly K) → Option (List (Poly K))
  | 0, acc => if ok acc then some acc else none
  | k + 1, acc => (List.range (D + 1)).findSome? fun (m : ℕ) => gridSearch ok D k (acc ++ [pCK (m : K)])

/-- **A-D5.** The θ search at `π`. -/
def thetaAt (n : ℕ) (mc : MaxCert K) (π : Poly K) : Option (List (Poly K)) :=
  ((thetaSmall n : List (List (Poly K))).find? (thetaOK n mc π)).orElse fun _ =>
    gridSearch (thetaOK n mc π) (n * (n - 1) / 2) n []

/-- What the search returns passes the test. -/
lemma thetaOK_of_gridSearch {ok : List (Poly K) → Bool} {D : ℕ} :
    ∀ (k : ℕ) (acc u : List (Poly K)), gridSearch ok D k acc = some u → ok u = true := by
  intro k
  induction k with
  | zero =>
    intro acc u h
    simp only [gridSearch] at h
    split_ifs at h with hok
    cases h; exact hok
  | succ k ih =>
    intro acc u h
    simp only [gridSearch] at h
    obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some h
    exact ih _ _ hm

lemma thetaOK_of_thetaAt {n : ℕ} {mc : MaxCert K} {π : Poly K} {u : List (Poly K)}
    (h : thetaAt n mc π = some u) : thetaOK n mc π u = true := by
  unfold thetaAt at h
  cases hf : (thetaSmall n : List (List (Poly K))).find? (thetaOK n mc π) with
  | some v =>
    rw [hf] at h
    simp only [Option.orElse, Option.some.injEq] at h
    subst h
    exact List.find?_some hf
  | none =>
    rw [hf] at h
    simp only [Option.orElse] at h
    exact thetaOK_of_gridSearch _ _ _ h

/-- The grid search is complete. -/
lemma gridSearch_isSome {ok : List (Poly K) → Bool} {D : ℕ} :
    ∀ (k : ℕ) (acc : List (Poly K)) (ms : List ℕ), ms.length = k → (∀ m ∈ ms, m ≤ D) →
      ok (acc ++ ms.map fun (m : ℕ) => pCK (m : K)) = true → (gridSearch ok D k acc).isSome := by
  intro k
  induction k with
  | zero =>
    intro acc ms hl _ hok
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp only [gridSearch]
    simp_all
  | succ k ih =>
    intro acc ms hl hD hok
    cases ms with
    | nil => simp at hl
    | cons m ms' =>
    simp only [gridSearch]
    rw [List.isSome_findSome?, List.any_eq_true]
    refine ⟨m, List.mem_range.2 (Nat.lt_succ_of_le (hD m List.mem_cons_self)), ?_⟩
    refine ih _ ms' (by simpa using hl) (fun m' hm' => hD m' (List.mem_cons_of_mem _ hm')) ?_
    simpa [List.append_assoc] using hok

end Risch.GC.C2

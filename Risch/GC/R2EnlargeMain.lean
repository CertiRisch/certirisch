import Risch.GC.R2Enlarge
import Risch.GC.R2Bridge

/-!
# C1, P5: the enlarge lemma (ADR 0065 §11.4, T1–T3), assembly

`enlarge_spec`: one `.enlarge` round keeps the invariant and lowers the discriminant's degree by at least 2.
The round's intermediate values are named here (`TOf`, `dgOf`, …, `newBOf`) and `round_enlarge` identifies the
`.enlarge` branch with them.
-/

namespace Risch.GC.R2

open CompPoly Risch.Diag
open Risch.GC.K (toMatR toMat toMatR_mmul toMat_mmul toMatR_eq_of_meq)

variable {K : Type} [Field K] [DecidableEq K]

/-- The round's partial certificate (`c0` in `round`). -/
def c1Of (C : Curve K) (B : OrderBasis K) (p : Poly K) : MaxCert K :=
  { (default : MaxCert K) with one := (tables C B).1, m := (tables C B).2, p := p }

/-- The trace matrix of the current tables. -/
def TOf (C : Curve K) (B : OrderBasis K) : Mat K := traceT (tables C B).2 C.n
def dgOf (C : Curve K) (B : OrderBasis K) : Mat K × Mat K × Mat K × List (Poly K) := diagT (TOf C B) C.n
def gOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : List (Poly K) :=
  (dgOf C B).2.2.2.map fun di => (gcdB p di).1
def hOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : List (Poly K) := (gOf C B p).map fun gi => p / gi
def GOf (C : Curve K) (B : OrderBasis K) (p : Poly K) (j : ℕ) : List (Poly K) :=
  (List.range C.n).map fun r => mget (dgOf C B).2.1 r j * lget (hOf C B p) j
def CwOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : List (List (List (Poly K))) :=
  (List.range C.n).map fun j => (List.range C.n).map fun mm =>
    let v := mvec (dgOf C B).2.2.1 C.n C.n (cmul (c1Of C B p) C.n
      ((List.range C.n).map fun t => if t = mm then 1 else 0) (GOf C B p j))
    (List.range C.n).map fun l => lget v l / lget (hOf C B p) l
def PhiOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : Mat K :=
  (List.range (C.n * C.n)).map fun jl =>
    (List.range C.n).map fun mm => lget (((CwOf C B p).getD (jl / C.n) []).getD mm []) (jl % C.n)

/-- The enlarge branch's generator matrix `[Lc·I | (V2_{·i} mod g2ᵢ)·Lc/g2ᵢ]`. -/
def gensOf (n : ℕ) (V2 : Mat K) (g2 : List (Poly K)) : List (List (Poly K)) :=
  let Lc := g2.foldl (· * ·) 1
  ((List.range n).map fun i => (List.range n).map fun r => if r = i then Lc else 0) ++
  (List.range n).map fun i =>
    let gi := lget g2 i
    (List.range n).map fun r => (mget V2 r i - (mget V2 r i / gi) * gi) * (Lc / gi)

/-- `M·V3` for the generator matrix. -/
def MVOf (n : ℕ) (V2 : Mat K) (g2 : List (Poly K)) : Mat K :=
  let Mg := ofCols (gensOf n V2 g2) n
  mmul Mg (toL (diag eucPoly (ofL Mg n (n + n))).V) n (n + n) (n + n)

/-- The enlarge branch's new basis. -/
def newBOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : OrderBasis K :=
  let n := C.n
  let V2 := (stackDiag (PhiOf C B p) p n).1
  let g2 := (stackDiag (PhiOf C B p) p n).2
  let Lc := g2.foldl (· * ·) 1
  let MV := MVOf n V2 g2
  let dall := B.den.foldl (· * ·) 1
  let num (r : ℕ) := B.num.getD r []
  let newNum := (List.range n).map fun j =>
    (List.range n).foldl (fun acc r => ladd acc (lscale (mget MV r j * (dall / lget B.den r)) (num r))) []
  let newDen := (List.range n).map fun _ => Lc * dall
  let norm := (List.range n).map fun j =>
    let nj := (newNum.getD j []).map id
    let gj := nj.foldl (fun acc x => (gcdB acc x).1) (lget newDen j)
    let gj := if gj = 0 then 1 else gj
    (nj.map (· / gj), lget newDen j / gj)
  ⟨norm.map (·.1), norm.map (·.2)⟩

theorem round_enlarge {C : Curve K} {B B' : OrderBasis K} {p : Poly K} (he : round C B p = .enlarge B') :
    stopPR (PhiOf C B p) p C.n = none ∧ B' = newBOf C B p := by
  unfold round at he
  simp only at he
  split at he
  · cases he
  · rename_i hnone
    cases he
    exact ⟨hnone, rfl⟩

/-! ## D1's identities over `K[x]` -/

section D1map

local notation "tp" => CPolynomial.toPoly

/-- `toPoly` as a ring hom. -/
noncomputable def tpH : Poly K →+* Polynomial K := (CPolynomial.ringEquiv (R := K)).toRingHom

lemma tpH_apply (a : Poly K) : tpH a = tp a := rfl

lemma toMatR_toL {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Poly K)) : toMatR (toL M) r c = M.map tpH := by
  ext i j; simp [toMatR, mget_toL _ _ _ i.2 j.2, tpH_apply]

lemma ofL_map (M : Mat K) (r c : ℕ) : (ofL M r c).map tpH = toMatR M r c := by
  ext i j; simp [toMatR, ofL, tpH_apply]

/-- D1 over `K[x]`: `U·M·V = A` diagonal, `Vi·V = 1`, `U` has a left inverse (all mapped by `toPoly`). -/
theorem diag_map (M : Mat K) (r c : ℕ) :
    let s := diag eucPoly (ofL M r c)
    toMatR (toL s.U) r r * toMatR M r c * toMatR (toL s.V) c c = s.A.map tpH ∧
      toMatR (toL s.Vi) c c * toMatR (toL s.V) c c = 1 ∧
      (∃ Ui : Matrix (Fin r) (Fin r) (Polynomial K), Ui * toMatR (toL s.U) r r = 1) ∧
      ∀ (i : Fin r) (j : Fin c), i.1 ≠ j.1 → s.A.map tpH i j = 0 := by
  intro s
  obtain ⟨h1, h2, h3⟩ := diag_spec eucPoly (ofL M r c)
  obtain ⟨Ui, hUi⟩ := diag_U_inv eucPoly (ofL M r c)
  simp only [toMatR_toL]
  rw [← ofL_map M r c]
  refine ⟨?_, ?_, ⟨Ui.map tpH, ?_⟩, fun i j hij => ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h1]
  · rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero tpH) (map_one tpH)]
  · rw [← Matrix.map_mul, hUi, Matrix.map_one _ (map_zero tpH) (map_one tpH)]
  · simp only [Matrix.map_apply]; rw [show s.A i j = 0 from h3 i j hij, map_zero]

end D1map

end Risch.GC.R2

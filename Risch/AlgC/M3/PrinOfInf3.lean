import Risch.AlgC.M3.InfCond3
import Risch.AlgC.M3.Bodies

/-!
# ADR 0060 stage S5a: M3-D27 v2 `prinOf3`, M3-D35 `prinOfK3`, M3-D27p `precP3`, M3-D35p `precPK3`

Signed off 2026-12-05 (§11q, §11r). **Sign convention:** `prinOf` looks for `a = u/δ` with `ord_w a ≥ m_w`;
at a place at infinity the monomial `xˡyᵏ` needs no row iff `n·l + d·k ≤ n·dδ − g·m_w`, so the unknowns
are bounded by `n·dδ − g·min_w m_w` and the places with `m_w > min m` get the rows of `InfCond3`. The
inverse (divisor `−D`) is solved exactly within `n·dδ′ + g·max_w m_w`. At `g = 1` the body is milestone 1's.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

/-- The conditions at every place at infinity with `m_w > min m` (ℚ). -/
def condInf3 (C : Curve) (s : WSupp) (mD : Mults) (dδ : ℕ) (u : ℕ × ℕ) : List ℚ :=
  let f := (superF C).getD 0
  let n := C.n
  let d := f.natDegree
  let (_, e, _, r') := infArith n d
  let mn := minInf mD.inf
  let M := ((e * dδ : ℕ) - mn).toNat
  (s.inf.places.zip mD.inf).flatMap fun wm =>
    condInfMono n d M (wm.2 - mn).toNat f wm.1.μ (thetaW e r' wm.1.μ wm.1.cinv wm.1.ys) u.1 u.2

/-- **M3-D27 v2 (S5). `prinOf3`**: milestone 1's body with the loose bound `n·dδ − g·min_w m_w`, the
conditions at infinity `condInf3` beside `condAll`, and the inverse bounded by `n·dδ' + g·max_w m_w`. -/
def prinOf3 (C : Curve) (s : WSupp) (mD : Mults) : Option PCert :=
  let n := C.n
  let m := ((superF C).getD 0).natDegree
  let g := Nat.gcd n m
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip mD.fin).map fun fd => clearExp fd.1 fd.2
  let aexp' := (s.fins.zip (negM mD).fin).map fun fd => clearExp fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let us := unknowns n m δ.natDegree (g * minInf mD.inf)
  let col : ℕ × ℕ → List ℚ := fun c => condAll C s mD (monoU n c.1 c.2) ++ condInf3 C s mD δ.natDegree c
  let rows := (col (0, 0)).length
  let cols : List (List ℚ) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) ℚ := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := combU n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOf C u δ δ' (g * maxInf mD.inf) with
    | none => none
    | some u' =>
      let pc : PCert := ⟨u, aexp, u', aexp'⟩
      if checkPrinP3 C s mD (Mults.zeroOn s) pc then some pc else none

section K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- The conditions at infinity over `K`. -/
def condInfK3 (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) (dδ : ℕ) (u : ℕ × ℕ) : List K :=
  let f := (Risch.GC.K.superF C).getD 0
  let n := C.n
  let d := f.natDegree
  let (_, e, _, r') := infArith n d
  let mn := minInf mD.inf
  let M := ((e * dδ : ℕ) - mn).toNat
  (s.inf.places.zip mD.inf).flatMap fun wm =>
    condInfMono n d M (wm.2 - mn).toNat f wm.1.μ (thetaW e r' wm.1.μ wm.1.cinv wm.1.ys) u.1 u.2

/-- **M3-D35 (S5). `prinOfK3`**, `prinOfK`'s K1 counterpart: M2-D16's body rebuilt as `prinOf3`. -/
def prinOfK3 (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let g := Nat.gcd n mdeg
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let us := M1.unknowns n mdeg δ.natDegree (g * minInf m.inf)
  let col : ℕ × ℕ → List K := fun c =>
    M2.condAllK C s m (M2.monoUK n c.1 c.2) ++ condInfK3 C s m δ.natDegree c
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match M2.invOfK C u δ δ' (g * maxInf m.inf) with
    | none => none
    | some u' =>
      let pc : Risch.GC.PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK C.n) (M2.mcPowK C) s m (M2.zeroOnK s) pc then some pc
      else none

end K


/-- `ordInf` reads index `k = m_w + e·S` (`S = K − deg δ`, `K = max_i (deg u_i + E·i)`). At `g = 1` the
single place has `m = min m` and `k ≤ (nE − d)(n − 1)`, which `precPInf` bounds independently of `D`; at
`g ≥ 2` a place with `m_w > min m` reads past the weight (cancellation), so the bound uses `D`: `K` is at
most `max_i (⌊(n·dδ − g·min m − d·i)/n⌋ + E·i)` over the unknowns' columns. -/
def infReadK (n d E dδ : ℕ) (mn : ℤ) : ℤ :=
  let g := Nat.gcd n d
  (List.range n).foldl (fun a i =>
    let b := (((n * dδ : ℕ) : ℤ) - g * mn - d * i) / n
    if b < 0 then a else max a (b + E * i)) 0

/-- **`infReadK'` (§11w, signed off 2026-12-05).** `ordInf`'s `infCoords` counts `E·i` for every coordinate,
zero ones included, and the columns `j ≥ 1` give `E·(n − 1)`, so `K ≥ E·(n − 1)` whatever `u` is; `infReadK`
counts only the columns with unknowns. The reading bound is floored there. -/
def infReadK' (n d E dδ : ℕ) (mn : ℤ) : ℤ := max (infReadK n d E dδ mn) ((E * (n - 1) : ℕ) : ℤ)

/-- **M3-D27p (S5). The precision hypothesis for `checkPrinP3` on K1:** `precP`'s finite part, and at
every place at infinity `e·(K − deg δ) + m_w < N′`. -/
def precP3 (C : Curve) (s : WSupp) (mD : Mults) : Bool :=
  let d := ((superF C).getD 0).natDegree
  let aexp := (s.fins.zip mD.fin).map fun fd => clearExp fd.1 fd.2
  let dδ := (piPow (s.fins.map (·.π)) aexp).natDegree
  let K := infReadK' C.n d C.infExp dδ (minInf mD.inf)
  precPFin s mD && (s.inf.places.zip mD.inf).all fun wm =>
    decide ((wm.1.e : ℤ) * (K - dδ) + wm.2 < wm.1.ys.length)

/-- **M3-D35p (S5).** `precPK`'s K1 form (as `precP3`). -/
def precPK3 {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (s : Risch.GC.K.WSuppK K W)
    (mD : Mults) : Bool :=
  let d := ((Risch.GC.K.superF C).getD 0).natDegree
  let aexp := (s.fins.zip mD.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let dδ := (piPow (s.fins.map (·.π)) aexp).natDegree
  let Kr := infReadK' C.n d C.infExp dδ (minInf mD.inf)
  ((s.fins.zip mD.fin).all fun fd =>
    (fd.1.places.zip fd.2).all fun wd =>
      decide (((M2.clearExpK fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        M2.clearExpK fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)) &&
  (s.inf.places.zip mD.inf).all fun wm => decide ((wm.1.e : ℤ) * (Kr - dδ) + wm.2 < wm.1.ys.length)


end Risch.AlgC.M3

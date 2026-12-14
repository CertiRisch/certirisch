import Risch.GC.R2Prod
import Risch.GC.K.MaximalRed

/-!
# C1: the Round-2 invariant (ADR 0065 §11.4, T1)

`R2Inv C B p`: the order `Λ = spanR B` of the current round is a `K[x]`-order of `FF C = AdjoinRoot C.toPolyK`
(no irreducibility) containing `K[x][y]`, inside the integral closure, with a nonzero discriminant whose prime
factors divide the squarefree `p`.

**The discriminant's form (a choice, documented):** `discOf C B` is the determinant of the trace matrix of the
producer's own structure constants, `mdet (traceT (tables C B).2 C.n) C.n` — exactly the `det T` that `round`
computes and that `checkMaxAt` (c2) reads. When the order facts hold, `tables` returns the true structure
constants (`R2Solve.tables_m_spec`), and then `discOf` is the discriminant of the `K[x]`-basis `elemR` (`discr_bK`
in `MaximalRed`). Stating it on the computed value keeps the invariant executable-adjacent and lets the totality
proof (P6) read (c2) directly.
-/

namespace Risch.GC.R2

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- The discriminant of the current basis, as the producer computes it. -/
def discOf (C : Curve K) (B : OrderBasis K) : Poly K := mdet (traceT (tables C B).2 C.n) C.n

/-- Its degree: the fuel measure (T2, T3). -/
def discDeg (C : Curve K) (B : OrderBasis K) : ℕ := (discOf C B).natDegree

/-- **The Round-2 invariant (T1).** -/
structure R2Inv (C : Curve K) (B : OrderBasis K) (p : Poly K) : Prop where
  n2 : 2 ≤ C.n
  low : C.low.length = C.n
  numLen : B.num.length = C.n
  denLen : B.den.length = C.n
  den : ∀ j < C.n, lget B.den j ≠ 0 ∧ (B.num.getD j []).length ≤ C.n
  det : (ofL (numMat B C.n) C.n C.n).det ≠ 0
  sqf : Squarefree (CPolynomial.toPoly p)
  one : (1 : FF C) ∈ B.spanR C
  mul : ∀ x ∈ B.spanR C, ∀ y ∈ B.spanR C, x * y ∈ B.spanR C
  y : yF C ∈ B.spanR C
  int : ∀ j, IsIntegral (Polynomial K) (B.elemR C j)
  disc0 : discOf C B ≠ 0
  discDvd : ∃ m : ℕ, CPolynomial.toPoly (discOf C B) ∣ CPolynomial.toPoly p ^ m

/-- The fields of `R2Inv` that the bridge to `KR.BasisFacts` consumes (the order facts without the
discriminant): the bridge and the hypothesis of `enlarge_spec` are stated over it. -/
structure R2Core (C : Curve K) (B : OrderBasis K) : Prop where
  n2 : 2 ≤ C.n
  low : C.low.length = C.n
  numLen : B.num.length = C.n
  denLen : B.den.length = C.n
  den : ∀ j < C.n, lget B.den j ≠ 0 ∧ (B.num.getD j []).length ≤ C.n
  det : (ofL (numMat B C.n) C.n C.n).det ≠ 0
  one : (1 : FF C) ∈ B.spanR C
  mul : ∀ x ∈ B.spanR C, ∀ y ∈ B.spanR C, x * y ∈ B.spanR C

/-- **The local Round-2 invariant**: `R2Inv` without `discDvd` (the prime factors of the discriminant need not
divide `p`). This is the invariant of the run at infinity (`p = t`, a local check), where the discriminant of
`C.atInf` has other factors. -/
structure R2InvLoc (C : Curve K) (B : OrderBasis K) (p : Poly K) : Prop where
  n2 : 2 ≤ C.n
  low : C.low.length = C.n
  numLen : B.num.length = C.n
  denLen : B.den.length = C.n
  den : ∀ j < C.n, lget B.den j ≠ 0 ∧ (B.num.getD j []).length ≤ C.n
  det : (ofL (numMat B C.n) C.n C.n).det ≠ 0
  sqf : Squarefree (CPolynomial.toPoly p)
  one : (1 : FF C) ∈ B.spanR C
  mul : ∀ x ∈ B.spanR C, ∀ y ∈ B.spanR C, x * y ∈ B.spanR C
  y : yF C ∈ B.spanR C
  int : ∀ j, IsIntegral (Polynomial K) (B.elemR C j)
  disc0 : discOf C B ≠ 0

variable {C : Curve K} {B : OrderBasis K} {p : Poly K}

lemma R2Inv.toLoc (h : R2Inv C B p) : R2InvLoc C B p :=
  ⟨h.n2, h.low, h.numLen, h.denLen, h.den, h.det, h.sqf, h.one, h.mul, h.y, h.int, h.disc0⟩

lemma R2InvLoc.toCore (h : R2InvLoc C B p) : R2Core C B :=
  ⟨h.n2, h.low, h.numLen, h.denLen, h.den, h.det, h.one, h.mul⟩

lemma R2Inv.toCore (h : R2Inv C B p) : R2Core C B := h.toLoc.toCore

lemma R2InvLoc.toInv (h : R2InvLoc C B p) (hd : ∃ m : ℕ, CPolynomial.toPoly (discOf C B) ∣ CPolynomial.toPoly p ^ m) :
    R2Inv C B p :=
  ⟨h.n2, h.low, h.numLen, h.denLen, h.den, h.det, h.sqf, h.one, h.mul, h.y, h.int, h.disc0, hd⟩

end Risch.GC.R2

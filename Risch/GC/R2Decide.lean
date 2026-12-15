import Risch.GC.R2Prod

/-!
# C1 Steps 3–4: normal at infinity, the constants, the decision (ADR 0065 §11.3, §11.5), executable part

Untrusted producers (every output is checked: the two certificates by `checkMax`/`checkMaxAt`, the refusal by
`checkConstants`, `Risch/GC/R2Refuse.lean`).

* **Coordinates at infinity.** A finite-basis element `Σ_r (num_r/den)·yʳ` is, in `C.atInf`'s coordinates
  (`x = 1/t`, `y = w/t^E`, `E = infExp`), `Σ_r (num_r(1/t)/den(1/t))·t^{−E r}·wʳ`. Coordinates are kept as
  `TF = (P, Q, s)`, the rational function `P/Q · tˢ` (`s : ℤ`), so `1/t` never needs a negative power.
* **Trager's normalization** (thesis p. 28; ADR 0065 v2's sign): with `k(wᵢ)` the least `t`-valuation of `wᵢ`'s
  coordinates in the local basis at infinity and `N` the matrix of their leading coefficients, while `N` is
  singular take `c` with `Σ cᵢNᵢ = 0`, `i₀` with `cᵢ₀ ≠ 0` and least `k`, and replace
  `w_{i₀} ← Σ cᵢ x^{k(wᵢ) − k(w_{i₀})} wᵢ / c_{i₀}`. Output `δᵢ = −k(wᵢ)`.
* **The decision.** `h = Σ_{δᵢ≤0}(1 − δᵢ)`; `h = 1`: re-run Round 2 on the normalized basis (`w₀ = 1`) and on
  `z^{δᵢ}wᵢ` at infinity, emitting both certificates; `h ≥ 2`: a nonconstant `c ∈ H⁰` and `m` = the
  characteristic polynomial of multiplication by `c` on `H⁰`.
-/

namespace Risch.GC.R2

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

/-! ## Rational functions of `t` as `P/Q · tˢ` -/

/-- `P/Q · tˢ`. -/
structure TF (K : Type) [Field K] where
  P : Poly K
  Q : Poly K
  s : ℤ

/-- The least index of a nonzero coefficient (`0` for the zero polynomial). -/
def lowIdx (a : Poly K) : ℕ :=
  ((List.range (a.natDegree + 1)).find? fun i => a.coeff i != 0).getD 0

/-- The `t`-adic valuation of a nonzero `TF`. -/
def TF.val (f : TF K) : ℤ := (lowIdx f.P : ℤ) - lowIdx f.Q + f.s

/-- The leading coefficient at `t^{val}`. -/
def TF.lead (f : TF K) : K := f.P.coeff (lowIdx f.P) / f.Q.coeff (lowIdx f.Q)

/-- `a(1/t)` as `recip a (deg a) · t^{−deg a}`. -/
def atInvT (a : Poly K) : Poly K × ℤ := (recip a a.natDegree, -(a.natDegree : ℤ))

/-- The coordinates at infinity (in `wʳ`) of `Σ_r (num_r/den)·yʳ`. -/
def toInf (E n : ℕ) (num : List (Poly K)) (den : Poly K) : List (TF K) :=
  let (dq, ds) := atInvT den
  (List.range n).map fun r =>
    let (np, ns) := atInvT (lget num r)
    ⟨np, dq, ns - ds - (E * r : ℕ)⟩

/-! ## Linear algebra over `K` -/

/-- Euclidean data for a field (every nonzero element is a unit): D1's diagonalization over `K`. -/
def eucField : Risch.Diag.Euc K where
  sz a := if a = 0 then 0 else 1
  dv a b := a / b
  sz_eq_zero a := by split_ifs with h <;> simp [h]
  md_lt a b hb := by
    rw [div_mul_cancel₀ a hb, sub_self, if_pos rfl, if_neg hb]; exact Nat.zero_lt_one

/-- The `n × n` matrix of a list of rows. -/
def kMat (N : List (List K)) (n : ℕ) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (N.getD i []).getD j 0

/-- A nonzero `c` with `Σᵢ cᵢ·rowᵢ = 0`, if the `n × n` matrix (rows as lists) is singular; `none` if it is
nonsingular. Through D1 (`U·N·V = D` diagonal, `U` unimodular, `V` invertible): a zero `Dᵢᵢ` makes row `i` of `U`
a left-kernel vector. -/
def leftKernel (N : List (List K)) (n : ℕ) : Option (List K) :=
  let s := Risch.Diag.diag eucField (kMat N n)
  match (List.finRange n).find? (fun i => s.A i i == 0) with
  | none => none
  | some i => some (List.ofFn fun j => s.U i j)

/-! ## Trager's normalization -/

/-- A basis element as numerators (in `yʳ`) over one denominator. -/
abbrev Elt (K : Type) [Field K] := List (Poly K) × Poly K

def eltsOf (B : OrderBasis K) (n : ℕ) : List (Elt K) :=
  (List.range n).map fun j => (B.num.getD j [], lget B.den j)

/-- Normalize `(num, den)` by the monic gcd of all entries. -/
def eltNorm (e : Elt K) : Elt K :=
  let g := e.1.foldl (fun acc x => (gcdB acc x).1) e.2
  let g := if g = 0 then 1 else g
  let e1 := e.1.map (· / g)
  let d := e.2 / g
  let c := CPolynomial.C (d.leadingCoeff)⁻¹
  (e1.map (· * c), d * c)

/-- `Σ coefs_i · e_i` with polynomial coefficients. -/
def eltComb (es : List (Elt K)) (coefs : List (Poly K)) (n : ℕ) : Elt K :=
  let D := es.foldl (fun acc e => acc * e.2) 1
  let num := (List.range es.length).foldl (fun acc i =>
    let e := es.getD i ([], 1)
    ladd acc (lscale (lget coefs i * (D / e.2)) e.1)) ((List.range n).map fun _ => 0)
  eltNorm (num, D)

/-- The coordinates of a finite element in the local basis at infinity `Bi` (over `K[t]`, in `wʳ`), as `TF`s. -/
def locCoords (Si : Solver K) (Bi : OrderBasis K) (E n : ℕ) (e : Elt K) : List (TF K) :=
  let tg := toInf E n e.1 e.2
  let smin := (tg.map (·.s)).foldl min 0
  let Qall := tg.foldl (fun acc f => acc * f.Q) 1
  let T := tg.map fun f => f.P * (Qall / f.Q) * pXK ^ (f.s - smin).toNat
  let Uv := mvec Si.U n n T
  let w := (List.range n).map fun l => lget Uv l * (Si.D / lget Si.d l)
  let X := mvec Si.V n n w
  (List.range n).map fun j => ⟨lget Bi.den j * lget X j, Si.D * Qall, smin⟩

/-- `k` (least valuation) and the leading-coefficient row of an element at infinity. -/
def kRow (cs : List (TF K)) : ℤ × List K :=
  let nz := cs.filter fun f => f.P != 0
  let k := (nz.map TF.val).foldl min (nz.headD ⟨0, 1, 0⟩).val
  (k, cs.map fun f => if f.P != 0 ∧ f.val == k then f.lead else 0)

/-- Trager's normalization with fuel: the basis and `k(wᵢ)`, or `none` (fuel out). -/
def trager (Si : Solver K) (Bi : OrderBasis K) (E n : ℕ) : ℕ → List (Elt K) → Option (List (Elt K) × List ℤ)
  | 0, _ => none
  | f + 1, W =>
    let rows := W.map fun e => kRow (locCoords Si Bi E n e)
    let kk := rows.map (·.1)
    match leftKernel (rows.map (·.2)) n with
    | none => some (W, kk)
    | some c =>
      let idx := (List.range n).filter fun i => c.getD i 0 != 0
      let i0 := idx.foldl (fun b i => if kk.getD i 0 < kk.getD b 0 then i else b) (idx.headD 0)
      let k0 := kk.getD i0 0
      let coefs := (List.range n).map fun i =>
        if c.getD i 0 == 0 then 0 else CPolynomial.C (c.getD i 0 / c.getD i0 0) * pXK ^ (kk.getD i 0 - k0).toNat
      trager Si Bi E n f (W.set i0 (eltComb W coefs n))

/-! ## The decision -/

/-- The outcome. `stuck` is a producer failure (fuel out), which the totality proof excludes. -/
inductive AbsIrrResult (K : Type) [Field K]
  | accept (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ)
  | notSquarefree
  | constants (c : List (Poly K)) (m : Poly K)
  | stuck

def obOf (es : List (Elt K)) : OrderBasis K := ⟨es.map (·.1), es.map (·.2)⟩

def discPow (C : Curve K) : Poly K := mdet (traceT (tables C (powBasis C.n)).2 C.n) C.n

/-- `x^a · e`. -/
def eltXPow (e : Elt K) (a : ℕ) : Elt K := (e.1.map (· * pXK ^ a), e.2)

/-- `e` is a constant of `K` (only the `y⁰` coordinate, and it is a constant multiple of the denominator). -/
def eltConst (e : Elt K) : Bool :=
  ((List.range e.1.length).all fun i => i == 0 || lget e.1 i == 0) &&
    lget e.1 0 * CPolynomial.C e.2.leadingCoeff == e.2 * CPolynomial.C (lget e.1 0).leadingCoeff

/-- The product of two elements (numerators reduced mod `F`, denominators multiplied). -/
def eltMul (C : Curve K) (a b : Elt K) : Elt K := (yreduce C.n C.low (lmul a.1 b.1), a.2 * b.2)

/-- The element at infinity `z^δ·e` (`z = t`), as numerators in `wʳ` over one denominator in `K[t]`. -/
def infElt (E n : ℕ) (e : Elt K) (δ : ℤ) : Elt K :=
  let tg := (toInf E n e.1 e.2).map fun f => (⟨f.P, f.Q, f.s + δ⟩ : TF K)
  let smin := (tg.map (·.s)).foldl min 0
  let Qall := tg.foldl (fun acc f => acc * f.Q) 1
  eltNorm (tg.map (fun f => f.P * (Qall / f.Q) * pXK ^ (f.s - smin).toNat), Qall * pXK ^ (-smin).toNat)

/-- `h = Σ_{δᵢ≤0}(1 − δᵢ)` from the `k`'s (`δᵢ = −kᵢ`). -/
def hOfK (kk : List ℤ) : ℕ :=
  ((kk.map (fun k => -k)).map fun d => if d ≤ 0 then (1 - d).toNat else 0).foldl (· + ·) 0

/-- Step 4, `h = 1`: put `1` in place of the `δ = 0` element, re-run Round 2 on the normalized basis and on
`z^δ·w` at infinity, emit both certificates. -/
def acceptStep (C : Curve K) (p : Poly K) (fuel fueli : ℕ) (W : List (Elt K)) (δ : List ℤ) : AbsIrrResult K :=
  let n := C.n
  match (List.range n).find? (fun i => δ.getD i 0 == 0) with
  | none => .stuck
  | some i0 =>
    let order := i0 :: (List.range n).filter (· ≠ i0)
    let W1 : List (Elt K) := order.map fun i =>
      if i = i0 then ((List.range n).map fun r => if r = 0 then (1 : Poly K) else 0, 1) else W.getD i ([], 1)
    let δ1 := order.map fun i => δ.getD i 0
    match round2 C p fuel (obOf W1) with
    | none => .stuck
    | some (B1, mc) =>
      let Winf := (List.range n).map fun j => infElt C.infExp n (W1.getD j ([], 1)) (δ1.getD j 0)
      match round2 C.atInf pXK fueli (obOf Winf) with
      | none => .stuck
      | some (Bi1, mci) => .accept B1 mc Bi1 mci δ1

/-- Step 4, `h ≥ 2`: a nonconstant `c ∈ H⁰ = span{x^a w_i : δ_i ≤ 0, a ≤ −δ_i}` and `m` = the characteristic
polynomial of multiplication by `c` on `H⁰`. -/
def constantsStep (C : Curve K) (W : List (Elt K)) (δ : List ℤ) : AbsIrrResult K :=
  let n := C.n
  let H : List (ℕ × ℕ) := (List.range n).flatMap fun i =>
    if δ.getD i 0 ≤ 0 then (List.range ((-(δ.getD i 0)).toNat + 1)).map fun a => (i, a) else []
  let hEl := H.map fun ia => eltXPow (W.getD ia.1 ([], 1)) ia.2
  match hEl.find? (fun e => !eltConst e) with
  | none => .stuck
  | some c =>
    let S := mkSolver (numMat (obOf W) n) n
    let Wd := W.map (·.2)
    let Mc : Mat K := (List.range H.length).map fun r => (List.range H.length).map fun j =>
      let pr := eltMul C c (hEl.getD j ([], 1))
      let co := S.solve Wd pr.1 pr.2
      let ia := H.getD r (0, 0)
      CPolynomial.C ((lget co ia.1).coeff ia.2)
    let hd := H.length
    let XI : Mat K := (List.range hd).map fun i => (List.range hd).map fun j =>
      (if i = j then pXK else 0) - mget Mc i j
    .constants (c.1 ++ [c.2]) (mdet XI hd)

/-- Trager's fuel, exactly: each step raises `Σ kᵢ` by at least 1 and `Σ kᵢ ≤ ord_t det M` (the matrix of the
basis's coordinates at infinity, unchanged by the unimodular steps), so `ord_t det M − Σ kᵢ + 2` steps suffice.
The rows of `locCoords` share one denominator `Q` and one shift `s` each, so
`ord_t det M = lowIdx (det P) + Σ (s − lowIdx Q)` with `P` the numerator matrix. -/
def tragerFuel (Si : Solver K) (Bi : OrderBasis K) (E n : ℕ) (W : List (Elt K)) : ℕ :=
  let rows := W.map fun e => locCoords Si Bi E n e
  let P : Mat K := rows.map fun r => r.map (·.P)
  let ordDet : ℤ := (lowIdx (mdet P n) : ℤ) +
    (rows.map fun r => (r.headD ⟨0, 1, 0⟩).s - (lowIdx (r.headD ⟨0, 1, 0⟩).Q : ℤ)).sum
  let ks : ℤ := (rows.map fun r => (kRow r).1).sum
  (ordDet - ks).toNat + 2

/-- Steps 3–4, after the two Round-2 runs returned `B` (finite) and `Bi` (at infinity). Trager's fuel is the larger
of `tfuel` and the exact gap `tragerFuel`. -/
def decideFrom (C : Curve K) (p : Poly K) (fuel fueli tfuel : ℕ) (B Bi : OrderBasis K) : AbsIrrResult K :=
  let n := C.n
  let Si := mkSolver (numMat Bi n) n
  match trager Si Bi C.infExp n (max tfuel (tragerFuel Si Bi C.infExp n (eltsOf B n))) (eltsOf B n) with
  | none => .stuck
  | some (W, kk) =>
    if hOfK kk = 1 then acceptStep C p fuel fueli W (kk.map fun k => -k)
    else constantsStep C W (kk.map fun k => -k)

/-- **Steps 0–4** (§11.3). -/
def absIrrDecide (C : Curve K) : AbsIrrResult K :=
  let Δ := discPow C
  if Δ = 0 then .notSquarefree else
  let Δi := discPow C.atInf
  let fuel := Δ.natDegree / 2 + 2
  let fueli := Δi.natDegree / 2 + 2
  match round2 C (sqfree Δ) fuel (powBasis C.n) with
  | none => .stuck
  | some (B, _) =>
    match round2 C.atInf pXK fueli (powBasis C.n) with
    | none => .stuck
    | some (Bi, _) => decideFrom C (sqfree Δ) fuel fueli (4 * C.n * (Δ.natDegree + Δi.natDegree + 4)) B Bi

/-- `absIrrDecide` with Steps 1–2 run without the (c4′) chain (amendment C, F2): their certificates are discarded,
only the bases `B`, `Bi` are kept. Equal to `absIrrDecide` (`absIrrDecide_eq_NC`). -/
def absIrrDecideNC (C : Curve K) : AbsIrrResult K :=
  let Δ := discPow C
  if Δ = 0 then .notSquarefree else
  let Δi := discPow C.atInf
  let fuel := Δ.natDegree / 2 + 2
  let fueli := Δi.natDegree / 2 + 2
  match round2NC C (sqfree Δ) fuel (powBasis C.n) with
  | none => .stuck
  | some (B, _) =>
    match round2NC C.atInf pXK fueli (powBasis C.n) with
    | none => .stuck
    | some (Bi, _) => decideFrom C (sqfree Δ) fuel fueli (4 * C.n * (Δ.natDegree + Δi.natDegree + 4)) B Bi

/-- **F2.** Compiled code runs `absIrrDecideNC` for `absIrrDecide`; proofs and the pinned statements keep
`absIrrDecide`. -/
@[csimp] theorem absIrrDecide_eq_NC : @absIrrDecide = @absIrrDecideNC := by
  funext K _ _ C
  simp only [absIrrDecide, absIrrDecideNC]
  split_ifs
  · rfl
  · have e1 := round2NC_fst C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2) (powBasis C.n)
    have e2 := round2NC_fst C.atInf pXK ((discPow C.atInf).natDegree / 2 + 2) (powBasis C.n)
    generalize round2 C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2) (powBasis C.n) = o1 at e1 ⊢
    generalize round2NC C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2) (powBasis C.n) = o1' at e1 ⊢
    generalize round2 C.atInf pXK ((discPow C.atInf).natDegree / 2 + 2) (powBasis C.n) = o2 at e2 ⊢
    generalize round2NC C.atInf pXK ((discPow C.atInf).natDegree / 2 + 2) (powBasis C.n) = o2' at e2 ⊢
    rcases o1 with _ | ⟨B, c⟩ <;> rcases o1' with _ | ⟨B', c'⟩ <;> simp only [Option.map_none, Option.map_some,
      reduceCtorEq, Option.some.injEq] at e1 ⊢
    subst e1
    rcases o2 with _ | ⟨Bi, d⟩ <;> rcases o2' with _ | ⟨Bi', d'⟩ <;> simp only [Option.map_none, Option.map_some,
      reduceCtorEq, Option.some.injEq] at e2 ⊢
    rw [e2]

/-- `h = Σ_{δᵢ≤0}(1 − δᵢ)` and the `δᵢ` (Steps 1–3 only), or `none`. -/
def hdim (C : Curve K) : Option (ℕ × List ℤ) :=
  let n := C.n
  let Δ := discPow C
  let Δi := discPow C.atInf
  match round2 C (sqfree Δ) (Δ.natDegree / 2 + 2) (powBasis n),
      round2 C.atInf pXK (Δi.natDegree / 2 + 2) (powBasis n) with
  | some (B, _), some (Bi, _) =>
    match trager (mkSolver (numMat Bi n) n) Bi C.infExp n (4 * n * (Δ.natDegree + Δi.natDegree + 4)) (eltsOf B n) with
    | some (_, kk) =>
      let δ := kk.map (fun k => -k)
      some ((δ.map fun d => if d ≤ 0 then (1 - d).toNat else 0).foldl (· + ·) 0, δ)
    | none => none
  | _, _ => none

end Risch.GC.R2

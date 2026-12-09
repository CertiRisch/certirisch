import Risch.AlgC.M3.Holo
import Risch.AlgC.M2.RB.Run2Total
import Risch.AlgC.M3.CheckNF3Defs
import Risch.NatFindImpl

/-!
# ADR 0060 stage S1b: K1's scope forms and the K1 bodies (review H-1)

Signed off with ADR 0060 v3 (2026-12-02), Appendix A part 1, verbatim:
* M3-D10 `S2K`, M3-D10b `S1K`, M3-D11 `checkSuppP3`: the K1 forms read by part 2's texts;
* M3-D17–D27: the signed definitions that computed with `supGenus` or read `superM1`, each with
  `supGenus` → `kumGenus` and its callees' K1 versions (`nonWeier53`, `nonWeier5K3`, `taylorInv3`,
  `primeOKB3`, `primeOfB3`, `basePt3`, `ordFuel3`, `nonWeierA3`, `x0A3`, `primeOKA3`, `primeOfA3`,
  `taylorDetR3`, `primeOKRB3`, `primeOKRBA3`, `primeOKRBS3`, `primeOKRBAS3`, `checkPrinP3`, `prinOf3`).

**Cyclic-specific** (ADR 0060 §11): the torsion test's bodies on `yⁿ = T` (their rows are `holoIdx`'s
monomials). Their general statement is per place (M3-S9, every `DPlace`), so the bodies are producers.
-/

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField
open scoped Differential

/-! ## The K1 forms of milestone 1–2 scope predicates and checks (read by part 2's texts) -/

/-- **M3-D10.** `S₂`'s K1 form (on a normalized input): a K1 curve, `den ≠ 0`. -/
def S2K (inp : AlgInput) : Prop := kumSqf inp.C = true ∧ inp.den ≠ 0

/-- **M3-D10b.** `S₁`'s K1 form: rational residues (M1-D2) on a K1 curve. -/
def S1K (inp : AlgInput) : Prop := S2K inp ∧ RationalResidues inp

/-- **M3-D11. `checkSuppP` (M1-D18a) on K1:** its body with `superM1` replaced by `kumSqf`; the fibre
at infinity `s.inf` is checked against `biInf` as before, now with its `gcd(n, d)` places. -/
def checkSuppP3 (C : Curve) (s : WSupp) : Bool :=
  let ps := s.fins.map (·.π)
  kumSqf C && checkC01 C (powB C.n) (mcPow C) && checkC01 C.atInf (biInf C) (mcInf C) &&
  s.fins.all (checkFibre C (powB C.n)) && checkFibre C.atInf (biInf C) s.inf && s.inf.π == pX &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j => i == j || lget ps i != lget ps j

/-! ## H-1 (v2): K1 bodies of the signed definitions that computed with `supGenus` or read `superM1`

The review's H-1: `supGenus n d = (n − 1)(d − 1)/2` is the genus only when `gcd(n, d) = 1`; at
`gcd ≥ 3` it exceeds the genus, so `taylorInv`'s system has a zero column and the prime searches never
answer (`y³ = x³ + x + 1`, the review's `R2.lean`). Each definition below is its original's text with
`supGenus` → `kumGenus`, `superM1`/`checkSuppP` → `kumSqf`/`checkSuppP3`, and its callees' K1 versions.
New definitions, for sign-off (stage S1b). -/

/-- **M3-D17 (G5-D4's `nonWeier5` on K1).** -/
def nonWeier53 (n : ℕ) (f : PQ) (xA yA : ℚ) : Bool :=
  detQ (taylorM n f xA yA (kumGenus n f.natDegree)) != 0

/-- **M3-D17K (`nonWeier5K` on K1).** -/
def nonWeier5K3 {K : Type} [Field K] [DecidableEq K] (n : ℕ) (f : Poly K) (xA yA : K) : Bool :=
  Risch.GC.K.detK (Risch.GC.K.taylorMK n f xA yA (kumGenus n f.natDegree)) != 0

/-- **M3-D18 (M1's `taylorInv` on K1).** -/
def taylorInv3 (n : ℕ) (f : PQ) (x₀ y₀ : ℚ) : List (List ℚ) :=
  let g := kumGenus n f.natDegree
  let W := taylorM n f x₀ y₀ g
  let A : Matrix (Fin g) (Fin g) ℚ := fun i j => sget (W.getD j []) i
  (List.range g).map fun a =>
    match Risch.Linear.solveF g g A (fun i => if (i : ℕ) = a then 1 else 0) with
    | .inl x => (List.range g).map fun j => if h : j < g then x ⟨j, h⟩ else 0
    | .inr _ => []

/-- **M3-D19 (M1's `primeOKB` on K1).** -/
def primeOKB3 (n : ℕ) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  goodRed5 p n f gw && pInt p x₀ && pUnit p y₀ &&
  (List.range (kumGenus n f.natDegree)).all fun d' =>
    leftInvP p ((taylorInv3 n f x₀ y₀).take (d' + 1)) (taylorM n f x₀ y₀ (d' + 1)) (d' + 1)

/-- **M3-D19b (M1's `primeOfB` on K1).** -/
def primeOfB3 (C : Curve) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? (primeOKB3 C.n f gw x₀ y₀)

/-- **M3-D20 (M1-D23's `basePt` on K1).** -/
def basePt3 (C : Curve) : Option (ℚ × ℚ) :=
  match superF C with
  | some T => ([0, 1, -1, 2, -2] : List ℚ).firstM fun x₀ =>
      if T.eval x₀ = 0 then none else
        (ratRoot C.n (T.eval x₀)).bind fun y₀ =>
          if nonWeier53 C.n T x₀ y₀ then some (x₀, y₀) else none
  | none => none

/-- **M3-D21 v2 (§11u (A), signed off 2026-12-05). The order search's fuel on K1:** `(p·n + 1)^(g' + n) · (g' + n + 1)^n`
(`g' = kumGenus n d`), the pigeonhole's bound on K1's model (effective rational divisors of degree `< g' + n`: M1's
affine encoding and multiplicities at the `≤ n` points at infinity). A proof bound only: `Pic⁰(𝔽_p)` is finite and the
search stops at the order. (v1, S1b: `(n·(p^{g'} + 1) + n)^{g'}`, which needs a rational point of degree 1.) -/
def ordFuel3 (p n d : ℕ) : ℕ := (p * n + 1) ^ (kumGenus n d + n) * (kumGenus n d + n + 1) ^ n

/-- **M3-D22 (M2-D3's `nonWeierA` on K1).** -/
def nonWeierA3 (n : ℕ) (f : PQ) (x₀ : ℤ) : Bool :=
  f.eval (x₀ : ℚ) != 0 && detQ (taylorM n f x₀ 1 (kumGenus n f.natDegree)) != 0

/-- **M3-D22b (M2-D3b's `x0A` on K1).** -/
def x0A3 (C : Curve) (f : PQ) (hex : ∃ k, nonWeierA3 C.n f (zOrder k) = true) : ℤ :=
  zOrder (Nat.find hex)

/-- **M3-D23 (M2's `primeOKA` on K1).** -/
def primeOKA3 (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  goodRed5 p n f gw && pUnit p (f.eval (x₀ : ℚ)) && powResMod p n (f.eval (x₀ : ℚ)) &&
  (List.range (kumGenus n f.natDegree)).all fun d' =>
    leftInvP p ((taylorInv3 n f x₀ 1).take (d' + 1)) (taylorM n f x₀ 1 (d' + 1)) (d' + 1)

/-- **M3-D23b (M2's `primeOfA` on K1).** -/
def primeOfA3 (C : Curve) (f : PQ) (gw : GoodW) (x₀ : ℤ) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? (primeOKA3 C.n f gw x₀)

open Classical in
/-- **M3-D24 (M2's `taylorDetR` on K1).** -/
noncomputable def taylorDetR3 (n : ℕ) (f : PQ) : RatFunc ℚ :=
  Risch.GC.K.detK (Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) f)
    RatFunc.X 1 (kumGenus n f.natDegree))

/-- **M3-D25 (M2's `primeOKRB`, `primeOKRBA` on K1).** -/
def primeOKRB3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) (f : PQ)
    (gw : GoodW) (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  primeOKB3 n f gw x₀ y₀ p && Risch.GC.K.isDegOnePrime P 1 p

def primeOKRBA3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) (f : PQ)
    (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  primeOKA3 n f gw x₀ p && Risch.GC.K.isDegOnePrime P 1 p

/-- **M3-D25b (M2's `primeOKRBS`, `primeOKRBAS` on K1; §11r: the direct check is `checkNF3`, which also covers
the places at infinity, so it supplies `HintInfK`).** -/
def primeOKRBS3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (n : ℕ) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ)
    (p : ℕ) : Bool :=
  primeOKRB3 P n f gw x₀ y₀ p && checkNF3 (Risch.GC.K.nfAt P p) n s fK

def primeOKRBAS3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ)
    (p : ℕ) : Bool :=
  primeOKRBA3 P n f gw x₀ p && checkNF3 (Risch.GC.K.nfAt P p) n s fK

/-- **M3-D26 (M1-D13's `checkPrinP` on K1):** its body with `checkSuppP` → `checkSuppP3` (the
review's M-2: `checkPrinP`'s first conjunct carried `superM1`, so `prinOf` never answered off `S₂`). -/
def checkPrinP3 (C : Curve) (s : WSupp) (mD mE : Mults) (pc : PCert) : Bool :=
  let n := C.n
  let B := powB C.n
  let mc := mcPow C
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSuppP3 C s && checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

/-- **M3-D27's S1b stand-in (superseded, kept for the guards).** Milestone 1's body with `checkPrinP` →
`checkPrinP3`; its `dinf` reads the first place at infinity only. `Test/Adr60OrdCE.lean` refutes the pinned
`prinOf_spec3` on it (§11m). S5a's `prinOf3` (`PrinOfInf3.lean`, M3-D27 v2) is the signed body. -/
def prinOf3S1b (C : Curve) (s : WSupp) (mD : Mults) : Option PCert :=
  let n := C.n
  let m := ((superF C).getD 0).natDegree
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip mD.fin).map fun fd => clearExp fd.1 fd.2
  let aexp' := (s.fins.zip (negM mD).fin).map fun fd => clearExp fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let dinf := mD.inf.getD 0 0
  let us := unknowns n m δ.natDegree dinf
  let rows := (condAll C s mD ((List.range n).map fun _ => 0)).length
  let cols : List (List ℚ) := us.map fun c => condAll C s mD (monoU n c.1 c.2)
  let A : Matrix (Fin rows) (Fin us.length) ℚ := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := combU n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOf C u δ δ' dinf with
    | none => none
    | some u' =>
      let pc : PCert := ⟨u, aexp, u', aexp'⟩
      if checkPrinP3 C s mD (Mults.zeroOn s) pc then some pc else none

end Risch.AlgC.M3

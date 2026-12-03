import Risch.AlgC.M2.RB.Run2Total

/-!
# ADR 0060 stage S3: M3-D6 `infCoef`, M3-D6b `charpolyU`, M3-D6c `rInf`, M3-D7 `resZero3`, M3-D7b `resRational3`

Verbatim from ADR 0060 Appendix A part 1 (signed off, v3). Cyclic-specific producers: their outputs are
judged by the per-place statements M3-S4 (`rInf_spec`, at every `DPlace` over `∞`), M3-S5, M3-S6, M3-S6b.
-/

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField
open scoped Differential

/-! ## Residues at infinity (spike C3b) -/

/-- The reversed coefficient list `t^{deg a}·a(1/t)`. -/
def revP (a : PQ) : List ℚ := (List.range (a.natDegree + 1)).map fun i => a.coeff (a.natDegree - i)

/-- **M3-D6. The coefficient `c_m`** of the residue at infinity of the component `num·y^{e·m}/den`
(`g = gcd(n, d)`, `e = n/g`, `z = yᵉ`, `zᵍ = T`, unramified at infinity):
`c_m = e·res_{t=0}[num(1/t)/den(1/t)·t^{−dm/g}·(T̃/lc)^{m/g}·(−1/t²)]`, `T̃(t) = t^d T(1/t)`. The
factor `e` is the ramification index of a place at infinity over the subcover's place: without it
13 of 60 spike trials fail (C3b). -/
def infCoef (n : ℕ) (T num den : PQ) (m : ℕ) : ℚ :=
  let d := T.natDegree
  let g := Nat.gcd n d
  let e := n / g
  let jz : ℤ := (num.natDegree : ℤ) + ((d * m / g : ℕ) : ℤ) + 1 - den.natDegree
  if num == 0 || den == 0 || jz < 0 then 0 else
    let j := jz.toNat
    let K := j + 1
    let Dn := (revP den).map (· / den.leadingCoeff)
    let Tn := (revP T).map (· / T.leadingCoeff)
    let S := sMul K (sMul K (revP num) (powSer (-1) Dn K)) (powSer ((m : ℚ) / g) Tn K)
    Neg.neg ((e : ℚ) * sget S j) / den.leadingCoeff

/-- Multiplication in `ℚ[u]/(uᵍ − c)` (coefficient lists of length `g`). -/
def uMul (g : ℕ) (c : ℚ) (a b : List ℚ) : List ℚ :=
  (List.range g).map fun k => ((List.range g).map fun i => ((List.range g).map fun j =>
    if i + j = k then sget a i * sget b j else if i + j = k + g then c * sget a i * sget b j else 0).sum).sum

def uPow (g : ℕ) (c : ℚ) (a : List ℚ) (k : ℕ) : List ℚ :=
  (List.range k).foldl (fun acc _ => uMul g c acc a) (1 :: List.replicate (g - 1) 0)

/-- **M3-D6b. The characteristic polynomial of `β` on `ℚ[u]/(uᵍ − c)`** (power sums
`Tr(βᵏ) = g·[u⁰]βᵏ`, then Newton's identities). -/
def charpolyU (g : ℕ) (c : ℚ) (β : List ℚ) : PQ :=
  let p : ℕ → ℚ := fun k => (g : ℚ) * sget (uPow g c β k) 0
  let es : List ℚ := (List.range g).foldl (fun es k =>
    es ++ [((List.range (k + 1)).map fun i => (-1 : ℚ) ^ i * sget es (k - i) * p (i + 1)).sum / ((k : ℚ) + 1)]) [1]
  ofList ((List.range (g + 1)).map fun j => (-1 : ℚ) ^ (g - j) * sget es (g - j))

/-- **M3-D6c. `R∞(Z)`:** the residues of the input's `y^{≥1}` components at the places at infinity
(only the components `y^{e·m}`, `1 ≤ m < g`, contribute; spike C3). Applied to `upper (red inp)`. -/
def rInf (inp : AlgInput) : PQ :=
  match superF inp.C with
  | none => pX
  | some T =>
    let n := inp.C.n
    let g := Nat.gcd n T.natDegree
    let e := n / g
    charpolyU g T.leadingCoeff ((List.range g).map fun m =>
      if m = 0 then 0 else infCoef n T (inp.num.getD (e * m) 0) inp.den m)

/-- **M3-D7. The residue-free test on K1:** milestone 1's `resZero` and `R∞` a monomial. -/
def resZero3 (inp : AlgInput) : Bool := resZero inp && isMonoZ (rInf (upper (red inp)))

/-- **M3-D7b. `S₁`'s residue clause on K1:** milestone 1's `resRational` and every factor of `R∞`
linear. (M1-S13's K1 text with `resRational` is false: Appendix B's `x·y` on `y² = 2x⁴ + 1`.) -/
def resRational3 (inp : AlgInput) : Bool :=
  resRational inp && (factorQ (rInf (upper (red inp)))).all fun fe => fe.1.natDegree == 1
end Risch.AlgC.M3

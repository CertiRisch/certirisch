import Risch.GC.R2Decide
import Risch.GC.R2Accept

/-! ADR 0065 amendment C (known-debt 44): C1's chain on levels `Iʲ + pΛ` (F1), Steps 1–2 without the chain (F2),
D1's multipliers computed once (F3), one stacked diagonalization per round (F5).

* §10.9a's nodal quartic and the cuspidal quartic, which `absIrrDecide` did not finish (more than 20 min and more
  than 240 s interpreted), are accepted, and their certificates pass `checkAccept`.
* Negative controls on the nodal quartic's finite certificate: no chain, a level dropped, the witnesses zeroed, the
  levels reduced mod `p`; and `δ` shifted.
* Degenerate rows (amendment §7, item 2): `p = 1` (the chain stops at once, `k = 1`); a zero product (zero witness);
  a non-monic `p` (`remP` is exact where CompPoly's `%` is scaled); the chain over `ZMod 7`.
* A run at infinity with a chain of length 6 (`y⁶ = x³(x − 1)²`) and one with `k = 1` (the triple point). -/

namespace Adr65AmendCTests

open CompPoly Risch.GC Risch.GC.R2

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))

/-- §10.9a's nodal quartic `y⁴ + x³y + 2x⁴ + 3y² − 3x² + x³`. -/
def Cnq : Curve := ⟨4, [oz [0, 0, -3, 1, 2], oz [0, 0, 0, 1], oz [3], 0]⟩
/-- The cuspidal quartic of §10.9a.1, `y⁴ + x³y + x⁴ + y² − x³`. -/
def Ccq : Curve := ⟨4, [oz [0, 0, 0, -1, 1], oz [0, 0, 0, 1], oz [1], 0]⟩
/-- `y⁶ = x³(x − 1)²`. -/
def Csup6 : Curve := ⟨6, [oz [0, 0, 0, -1, 2, -1], 0, 0, 0, 0, 0]⟩
/-- An ordinary triple point, `y⁴ + y³ − x³ + x⁴`. -/
def Ctrip : Curve := ⟨4, [oz [0, 0, 0, -1, 1], 0, 0, oz [1]]⟩

/-- Accepted, the accept certificate passes `checkAccept`, with the expected `δ` and chain lengths. -/
def acceptC (C : Curve) (δ : List ℤ) (k ki : ℕ) : Bool :=
  match absIrrDecide C with
  | .accept B mc Bi mci δ' => AC.checkAccept C B mc Bi mci δ' && δ' == δ && mc.k == k && mci.k == ki
  | _ => false

#guard acceptC Cnq [0, 2, 2, 1] 2 1
#guard acceptC Ccq [0, 2, 2, 1] 2 1
#guard acceptC Csup6 [0, 1, 1, 1, 2, 1] 3 6
#guard acceptC Ctrip [0, 1, 1, 1] 3 1

-- The nodal quartic's accept certificate with its finite chain perturbed, and `δ` shifted: all rejected, while
-- the honest certificate is accepted. Each perturbation is near the honest one (the same certificate otherwise).
#guard match absIrrDecide Cnq with
  | .accept B mc Bi mci δ =>
    AC.checkAccept Cnq B mc Bi mci δ &&
    -- no chain (the producer's certificate before `withChain`)
    !AC.checkAccept Cnq B { mc with k := Cnq.n, ch := [], chW := [] } Bi mci δ &&
    -- the last level dropped
    !AC.checkAccept Cnq B { mc with k := mc.k - 1, ch := mc.ch.dropLast, chW := mc.chW.dropLast } Bi mci δ &&
    -- every witness zeroed
    !AC.checkAccept Cnq B { mc with chW := mc.chW.map fun lv => lv.map fun ra => ra.map fun w => w.map fun _ => 0 }
      Bi mci δ &&
    -- every level reduced by `p` (the level `pΛ` becomes 0: the witnesses no longer reproduce the products)
    !AC.checkAccept Cnq B { mc with ch := mc.ch.map fun lv => lv.map fun v => v.map fun x => x % mc.p } Bi mci δ &&
    -- `δ` shifted
    !AC.checkAccept Cnq B mc Bi mci (δ.map (· + 1)) &&
    -- the levels are nonempty and their entries have degree at most `deg p`: the point of F1
    mc.ch.length == 1 && (mc.ch.flatten.flatten.all fun x => x.natDegree ≤ mc.p.natDegree)
  | _ => false

/-! ## Degenerate rows -/

/-- The cusp certificate of `Test/Adr65ChainSpec.lean` (`MC0`), over any field. -/
def mc0 (K : Type) [Field K] [DecidableEq K] (p : CPolynomial K) : MaxCert K :=
  let o : CPolynomial K := 1
  let z : CPolynomial K := 0
  let x : CPolynomial K := pXK
  { one := [o, z], m := [[[o, z], [z, o]], [[z, o], [x, z]]], p := p, e := 1, a := 0, a₂ := 0, w := o, al' := o,
    be' := z, s := z, t := o, U := [[o, z], [z, o]], V := [[o, z], [z, o]], Vi := [[o, z], [z, o]], d := [o, x],
    g := [o, x], h := [x, o], al := [z, z], be := [o, o], k := 0, Cw := [], Psi := [], R := [] }

-- `p = x`: every product of two generators is divisible by `x`, so the chain has one level (`pΛ`), `k = 2`
#guard let c := (mc0 ℚ pXK).withChain 2
  c.k == 2 && c.ch.length == 1 && checkChain c c.k c.ch c.chW 2 (chainGens c 2)
-- `p = 1`: every entry is divisible by `1`, so the chain stops at `G` (`k = 1`, no levels), as before F1
#guard let c := (mc0 ℚ 1).withChain 2
  c.k == 1 && c.ch.isEmpty && c.chW.isEmpty && checkChain c c.k c.ch c.chW 2 (chainGens c 2)
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- over `ZMod 7`: the same chain
#guard let c := (mc0 (ZMod 7) pXK).withChain 2
  c.k == 2 && checkChain c c.k c.ch c.chW 2 (chainGens c 2)
-- a zero product has the zero witness
#guard let p : CPolynomial ℚ := pXK
  let bc := spanBasis 2 (modpList p 2 [])
  (witP p 2 bc.2 ((pRows p 2).map bc.2) bc.1.length [0, 0]).all (· == 0)
-- a non-monic `p`: `remP` gives the remainder with `remP x + (x / p)·p = x`, CompPoly's `%` a scaled one
#guard let p : CPolynomial ℚ := pCK 2 * pXK
  let x : CPolynomial ℚ := pXK + 1
  remP p x == 1 && remP p x + x / p * p == x && x % p != remP p x

end Adr65AmendCTests

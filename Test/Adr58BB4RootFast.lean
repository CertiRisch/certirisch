import Risch.NumField.RootModFast
import Risch.AlgC.M2.Defs
import Mathlib.Tactic.NormNum.Prime

/-!
# ADR 0058 part B, B4: the fast `simpleRootMod` and `powResMod` (`@[csimp]`; the lead, 2026-12-01)

`RootFast.rootCheck` is a checker (rule 9): honest witnesses pass; forged root lists (a root
missing, a non-root added, the empty list) fail, as does a non-monic input. A
duplicated root that passes is harmless (`roots_iff` holds for any passing list). The fast answers
are compared with verbatim copies of the signed scans (`scanRoot`, `scanPR`: `#eval` of
`simpleRootMod` or `powResMod` itself would run the fast code, through `@[csimp]`). The last
group runs at `p = 10⁹ + 7`, where the scans would take minutes.
-/

namespace Risch.NumField.RootFast.Test

open CompPoly Risch.GC Risch.AlgC.M2

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 100000 in
instance fact1e9 : Fact (Nat.Prime 1000000007) := ⟨by norm_num⟩

def dm (p : ℕ) (cs : List (ZMod p)) : List (ZMod p) :=
  (cs.drop 1).zipIdx.map fun (c, k) => ((k + 1 : ℕ) : ZMod p) * c

/-- `simpleRootMod`'s body, verbatim, on a coefficient list. -/
def scanRoot (p : ℕ) (cs : List (ZMod p)) : Option ℕ :=
  (List.range p).find? fun r =>
    cs.foldr (fun c acc => c + (r : ZMod p) * acc) 0 == 0 &&
      (dm p cs).foldr (fun c acc => c + (r : ZMod p) * acc) 0 != 0

/-- `powResMod`'s body, verbatim. -/
def scanPR (p n : ℕ) (a : ℚ) : Bool :=
  (List.range p).any fun y => decide (((y : ZMod p) ^ n * (a.den : ZMod p)) = (a.num : ZMod p))

/-- `(X − 2)²(X − 3)` over `𝔽₇`: the double root `2` is not simple, the least simple root is `3`. -/
def c7 : List (ZMod 7) := [((-12 : ℤ) : ZMod 7), 16, ((-7 : ℤ) : ZMod 7), 1]

-- honest controls
#guard rootCheck c7 (rootWit c7).1 (rootWit c7).2.1 (rootWit c7).2.2
#guard fastRoot c7 (dm 7 c7) = some 3
#guard fastRoot c7 (dm 7 c7) = scanRoot 7 c7
#guard fastAnyRoot c7 = true

-- forged root lists, with the honest Bézout pair: rejected
#guard !rootCheck c7 [3] (rootWit c7).2.1 (rootWit c7).2.2           -- root 2 missing
#guard !rootCheck c7 [2] (rootWit c7).2.1 (rootWit c7).2.2           -- root 3 missing
#guard !rootCheck c7 [2, 3, 5] (rootWit c7).2.1 (rootWit c7).2.2     -- 5 is not a root
#guard !rootCheck c7 [] (rootWit c7).2.1 (rootWit c7).2.2            -- empty
#guard !rootCheck c7 [] 0 0                                          -- empty, zero pair
#guard !rootCheck c7 [2, 3] 0 0                                      -- zero pair
-- adversarial: the honest pair scaled by `X − 5`, so `a·P + b·W = (X − 2)(X − 3)(X − 5)` holds exactly;
-- only the divisibility check rejects the non-root `5`
#guard (rootWit c7).2.1 * (CPolynomial.X - CPolynomial.C 5) * cpOf c7 +
    (rootWit c7).2.2 * (CPolynomial.X - CPolynomial.C 5) * frobW (cpOf c7) == linProd [2, 3, 5]
#guard !rootCheck c7 [2, 3, 5] ((rootWit c7).2.1 * (CPolynomial.X - CPolynomial.C 5))
    ((rootWit c7).2.2 * (CPolynomial.X - CPolynomial.C 5))
-- adversarial: `S = [3]` divides `P`; only the Bézout check rejects it (the missing root `2`)
#guard linProd [3] * (cpOf c7).divByMonic (linProd [3]) == cpOf c7
-- a duplicated root passes (with `a = 1`, `b = 0`): harmless, the set of roots is the same
#guard rootCheck c7 [2, 2, 3] 1 0

-- a non-monic input (trailing zero): the checker rejects, the fast path falls back to the scan
def c7nm : List (ZMod 7) := [1, 2, 0]
#guard !rootCheck c7nm (rootWit c7nm).1 (rootWit c7nm).2.1 (rootWit c7nm).2.2
#guard fastRoot c7nm (dm 7 c7nm) = scanRoot 7 c7nm

-- no root at all: `X² + 1` over `𝔽₇` (7 ≡ 3 mod 4)
def c7q : List (ZMod 7) := [1, 0, 1]
#guard rootCheck c7q (rootWit c7q).1 (rootWit c7q).2.1 (rootWit c7q).2.2
#guard fastRoot c7q (dm 7 c7q) = none
#guard fastAnyRoot c7q = false

-- a sextic over 𝔽₁₀₀₉ with four roots (1, 5, 5, 700) and an irreducible quadratic factor
def c1009 : List (ZMod 1009) :=
  let r := ((CPolynomial.X - CPolynomial.C 1) * (CPolynomial.X - CPolynomial.C 5) ^ 2 *
    (CPolynomial.X - CPolynomial.C 700) * (CPolynomial.X ^ 2 - CPolynomial.C 11) : Poly (ZMod 1009))
  (List.range (r.natDegree + 1)).map r.coeff
#guard rootCheck c1009 (rootWit c1009).1 (rootWit c1009).2.1 (rootWit c1009).2.2
#guard fastRoot c1009 (dm 1009 c1009) = some 1
#guard fastRoot c1009 (dm 1009 c1009) = scanRoot 1009 c1009

-- powResMod: the fast path against the verbatim scan (squares, cubes, `p ∣ den`, `n = 0`, composite `p`)
#guard (List.range 30).all fun k =>
  [2, 3, 7, 13, 1009, 9].all fun p => [0, 1, 2, 3].all fun n =>
    [1, 2, 7].all fun d =>
      powResMod p n (((k : ℤ) - 15 : ℚ) / d) == scanPR p n (((k : ℤ) - 15 : ℚ) / d)

-- at p = 10⁹ + 7: the checker passes and the root found is a simple root
def cbig : List (ZMod 1000000007) := [((-2 : ℤ) : ZMod 1000000007), 0, 0, 1]   -- X³ − 2
#guard rootCheck cbig (rootWit cbig).1 (rootWit cbig).2.1 (rootWit cbig).2.2
#guard match fastRoot cbig (dm _ cbig) with
  | some r => horner cbig (r : ZMod 1000000007) == 0 && horner (dm _ cbig) (r : ZMod 1000000007) != 0
  | none => false
#guard powResMod 1000000007 3 2 == fastAnyRoot cbig

end Risch.NumField.RootFast.Test

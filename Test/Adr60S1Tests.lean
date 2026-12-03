import Risch.AlgC.M3.Real

/-!
# ADR 0060 stage S1: guards on the class K1, its scope and the normalization

Appendix B's guards on M3-D1–D5b (`kumGenus`, `kumSqf`, `normSQ`, `kumIn`, `normIn`, `toYE`, `mapAns`),
verbatim from ADR 0060 v3, with their negative controls. Added at S1:
* `normSQ` on `T = 0` (`S = 0`, `Q = 1`: the degenerate input `normSQ_facts` covers);
* `normSQ_spec`'s exactness checked on Appendix B's splits (`T = S·Qⁿ`);
* a forged split rejected: `x⁴` with `n = 3` (`k = 4`, `4 mod 3 = 1`: `S = x`, `Q = x`) against the
  wrong split `S = x⁴`, `Q = 1`.
-/

namespace Risch.AlgC.M3.T60S1

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.AlgC.M3

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

/-! ## M3-D1, M3-D2: genus and scope -/
#guard [kumGenus 2 4, kumGenus 2 6, kumGenus 2 8, kumGenus 4 2, kumGenus 3 3, kumGenus 4 4, kumGenus 6 9,
        kumGenus 2 2, kumGenus 2 3, kumGenus 3 4] == [1, 2, 3, 1, 1, 3, 19, 0, 1, 3]
#guard (List.range 9).all fun d => (List.range 7).all fun n =>
  Nat.gcd (n + 2) (d + 1) != 1 || kumGenus (n + 2) (d + 1) == supGenus (n + 2) (d + 1)
#guard kumSqf (sup 2 (q [1, 0, 0, 0, 1]))                -- y² = x⁴ + 1: K1, genus 1, two places at ∞
#guard !superM1 (sup 2 (q [1, 0, 0, 0, 1]))              -- … outside milestone 2's scope
#guard kumSqf (sup 4 (q [1, 0, 1]))                      -- y⁴ = x² + 1
#guard kumSqf (sup 2 (q [1, 0, 0, 1]))                   -- y² = x³ + 1 (superM1 too)
#guard !kumSqf (sup 2 (q [1, 0, 1]))                     -- y² = x² + 1: genus 0 (control)
#guard !kumSqf (sup 2 (q [0, 0, 1, 1]))                  -- y² = x²(x + 1): not squarefree (control)
#guard !kumSqf ⟨2, [q [1], q [1]]⟩                        -- not yⁿ = T (control)

/-! ## M3-D3: the `S·Qⁿ` normalization -/
#guard normSQ 2 (q [0, 0, 1, 1, 0, 0, 1]) == some (q [1, 1, 0, 0, 1], q [0, 1])   -- x²(x⁴+x+1): S = x⁴+x+1, Q = x
#guard normSQ 2 (q [1, 0, 0, 0, 1]) == some (q [1, 0, 0, 0, 1], q [1])           -- squarefree: Q = 1
#guard normSQ 3 ((q [1, 0, 1]) * (q [-1, 1]) ^ 4) == some ((q [1, 0, 1]) * q [-1, 1], q [-1, 1])  -- T₂·L⁴ → T₂·L, Q = L
#guard normSQ 3 ((q [1, 0, 1]) * (q [-1, 1]) ^ 2) == none                          -- T₁T₂² (n = 3): K2, out
#guard normSQ 2 ((q [2]) * (q [1, 0, 0, 1]) * (q [0, 1]) ^ 4) == some ((q [2]) * q [1, 0, 0, 1], (q [0, 1]) ^ 2)
#guard kumIn (sup 2 (q [0, 0, 1, 1, 0, 0, 1]))
#guard !kumIn (sup 2 ((q [1, 0, 1]) * (q [0, 1]) ^ 2))   -- x²(x²+1): S = x² + 1, genus 0 after normalization (control)
#guard !kumIn (sup 3 ((q [1, 0, 1]) * (q [-1, 1]) ^ 2))  -- K2 (control)
#guard (normIn ⟨sup 2 (q [0, 0, 1, 1, 0, 0, 1]), [q [1], q [0, 0, 1]], q [1, 1]⟩).num == [q [1], q [0, 0, 0, 1]]

/-! ## M3-D5: reading back (`w = y/Q`) -/
#guard (toYE (q [0, 1]) ⟨[[q [1]], [q [0, 2]]], [q [3]]⟩).num == [[0, q [1]], [q [0, 2]]]   -- (1 + 2z·w)/3 → (x + 2z·y)/(3x)
#guard (toYE (q [0, 1]) ⟨[[q [1]], [q [0, 2]]], [q [3]]⟩).den == [0, q [3]]

-- `mapAns`
def inpN : AlgInput := ⟨sup 2 (q [0, 0, 1, 1, 0, 0, 1]), [0, q [0, 0, 1]], q [1, 1]⟩
#guard match mapAns inpN (q [0, 1]) (.notElementary : AlgResult2 (normIn inpN)) with | .notElementary => true | _ => false
#guard match mapAns inpN (q [0, 1]) (.integral ⟨⟨[[q [1]], [q [0, 2]]], [q [3]]⟩, [(q [-2, 0, 1], [(q [1], ⟨[[q [1]], [q [1]]], [q [1]]⟩)])]⟩ : AlgResult2 (normIn inpN)) with
  | .integral a => a.v.den == [0, q [3]] && a.blocks.length == 1 && (a.blocks.head!.2.head!.2.den == [0, q [1]])
  | _ => false

/-! ## Added at S1 -/
-- `T = 0` (M3-S3's degenerate input): `S = 0`, `Q = 1`
#guard normSQ 2 0 == some (0, 1) && normSQ 3 0 == some (0, 1)
-- exactness on Appendix B's splits: `T = S·Qⁿ`
#guard [(2, q [0, 0, 1, 1, 0, 0, 1]), (2, q [1, 0, 0, 0, 1]), (3, (q [1, 0, 1]) * (q [-1, 1]) ^ 4),
        (2, (q [2]) * (q [1, 0, 0, 1]) * (q [0, 1]) ^ 4)].all fun nT =>
  match normSQ nT.1 nT.2 with
  | some (S, Q) => S * Q ^ nT.1 == nT.2 && sqfreeQ S
  | none => false
-- `x⁴`, `n = 3`: `S = x`, `Q = x` (not the forged `S = x⁴`, `Q = 1`, which is not squarefree)
#guard normSQ 3 (q [0, 0, 0, 0, 1]) == some (q [0, 1], q [0, 1])
#guard normSQ 3 (q [0, 0, 0, 0, 1]) != some (q [0, 0, 0, 0, 1], q [1])
#guard !sqfreeQ (q [0, 0, 0, 0, 1])
-- `x²`, `n = 3`: `k = 2`, `2 mod 3 = 2`: K2, refused (control)
#guard normSQ 3 (q [0, 0, 1]) == none

end Risch.AlgC.M3.T60S1

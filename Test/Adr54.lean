import Risch.AlgC.M1.Run
import Risch.AlgC.M1.FibreOf
import Risch.AlgC.F2.Deliver

/-!
# ADR 0054's tests

Amendment A item 3's counterexample (a permanent negative control, lead 2026-11-22): the witness at
infinity that `fibreInfOf` produced before its precision was raised (`N = 3` on `y² = x³ + 1`)
passes `checkSuppP`, and no `L(D)` certificate for `D = 0` passes `checkLP` there
(`fib3_no_cert`, from `checkLP_prec`). So M1-S14 with only `s.fins = []` was false; it is stated
on the run's support `⟨[], fibreInfOf C⟩`.

Amendment A item 4's counterexamples (lead 2026-11-22): in-scope inputs whose unreduced `y⁰`
part has residues that cancel against `yⁿ` terms; `resZero` and `integrateM10` work on `red inp`.
Then the draft's Appendix B, adapted to the built stages.
-/

namespace Risch.AlgC.M1.T54
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.F2

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

/-! ## Amendment A item 3: the precision-3 witness at infinity -/

abbrev C3 : Curve := sup 2 (q [1, 0, 0, 1])
/-- The witness at infinity `fibreInfOf` produced before 619ed7e7 (precision `n·Σaᵢ + r + 2`, i.e.
`E := 0` in the precision): `N = 3` on `y² = x³ + 1`. -/
def fib3 : FibreW := ⟨pX, [infWOf { infData C3 with E := 0 }], []⟩

-- amendment A item 3's counterexample (permanent negative control): the precision-3 witness passes
-- `checkSuppP` (and M1-S6's checks) ...
#guard checkSuppP C3 ⟨[], fib3⟩
-- ... but no certificate passes `checkLP` for `D = 0` (`checkLP_prec`: `e·E·(n−1) − m + e = 6 > 3`)
theorem fib3_no_cert (lc : LCert) : checkLP C3 ⟨[], fib3⟩ ⟨[], [0]⟩ lc = false := by
  by_contra h
  have hp := checkLP_prec C3 fib3 _ rfl 0 le_rfl lc (by simpa using h)
  have h1 : C3.infExp = 2 := by decide +kernel
  have h2 : (infWOf { infData C3 with E := 0 }).e = 2 := by decide +kernel
  have h3 : (infWOf { infData C3 with E := 0 }).ys.length = 3 := by decide +kernel
  have h4 : C3.n = 2 := rfl
  rw [h1, h2, h3, h4] at hp
  norm_num at hp
-- in particular the closed-form certificate fails there, and passes on the run's witness
#guard !checkLP C3 ⟨[], fib3⟩ ⟨[], [0]⟩ (lcOf C3 ⟨[], fib3⟩ ⟨[], [0]⟩)
#guard checkLP C3 ⟨[], fibreInfOf C3⟩ ⟨[], [0]⟩ (lcOf C3 ⟨[], fibreInfOf C3⟩ ⟨[], [0]⟩)

/-! ## Amendment A item 4: the residue clauses on `red inp` -/

-- the counterexample (permanent): on y² = x³ + 1, `num = [−(x³+1), 0, 1]`, `den = x` has `gVal = 0`
-- in every realization (so it is in `S₁⁰`), but its unreduced `y⁰` part `g₀ = −x² − 1/x` has
-- residue `−1` at `0`: the unreduced `resPolyQ` is not a monomial (the clause before the fix
-- refused this input) ...
def inpA : AlgInput := ⟨C3, [q [-1, 0, 0, -1], 0, 1], q [0, 1]⟩
#guard !isMonoZ (resPolyQ inpA)
-- ... and on `red inp` it is, `resZero` holds and the run answers `integral`
#guard isMonoZ (resPolyQ (red inpA)) && resZero inpA
#guard (red inpA).num.length == 2
#guard match integrateM10 inpA with | .integral _ => true | _ => false
-- the nonzero variant `num = [−(x³+1), x, 1]` (`gVal = y`, residue-free, `∫ y dx` not elementary)
def inpB : AlgInput := ⟨C3, [q [-1, 0, 0, -1], q [0, 1], 1], q [0, 1]⟩
#guard !isMonoZ (resPolyQ inpB)
#guard resZero inpB
#guard match integrateM10 inpB with | .notElementary => true | _ => false
-- honest controls: an exact derivative (`(y)′ = 3x²y/(2(x³+1))`) is integral, the first-kind
-- integral `∫ dx/y` is not elementary, and inputs with residues are refused as out of scope
-- (`y/x`: residues ±1 over `x = 0`; `x/(2(x³+1)) + 3x²y/(2(x³+1))`: `g₀` has residues)
#guard match integrateM10 ⟨C3, [0, q [0, 0, 3]], q [2, 0, 0, 2]⟩ with | .integral _ => true | _ => false
#guard match integrateM10 ⟨C3, [0, 1], q [1, 0, 0, 1]⟩ with | .notElementary => true | _ => false
#guard match integrateM10 ⟨C3, [0, 1], q [0, 1]⟩ with | .refused .outOfScope => true | _ => false
#guard match integrateM10 ⟨C3, [q [0, 1], q [0, 0, 3]], q [2, 0, 0, 2]⟩ with
  | .refused .outOfScope => true | _ => false
#guard match integrateM10 ⟨C3, [0, 1], 0⟩ with | .refused .zeroDenominator => true | _ => false
#guard match integrateM10 ⟨sup 2 (q [1, 2, 1]), [0, 1], 1⟩ with | .refused .outOfScope => true | _ => false

/-! ## Beyond `y² = x³ + 1` (ADR 0054 amendment A item 5, L-2)

After `hermOf`, `lcOf` and `linOf` moved to `solveF` (array elimination) and `fibreInfOf` computes
its series once, the run takes about 0.1 s on genus 2 and 15 s on `y⁷ = x² + x + 1` (it took more
than 300 s on both before). -/

abbrev C5 : Curve := sup 2 (q [1, 0, 0, 0, 0, 1])    -- y² = x⁵ + 1 (genus 2)
abbrev C7 : Curve := sup 7 (q [1, 1, 1])             -- y⁷ = x² + x + 1 (genus 3)
-- `(y)′ = 5x⁴y/(2(x⁵ + 1))` is integral; `∫ dx/y` (first kind) is not elementary
#guard superM1 C5 && resZero ⟨C5, [0, q [0, 0, 0, 0, 5]], q [2, 0, 0, 0, 0, 2]⟩
#guard match integrateM10 ⟨C5, [0, q [0, 0, 0, 0, 5]], q [2, 0, 0, 0, 0, 2]⟩ with
  | .integral _ => true | _ => false
#guard match integrateM10 ⟨C5, [0, 1], q [1, 0, 0, 0, 0, 1]⟩ with | .notElementary => true | _ => false
-- `(y)′ = (2x + 1)y/(7(x² + x + 1))` on `y⁷ = x² + x + 1` is integral
#guard match integrateM10 ⟨C7, [0, q [1, 2]], q [7, 7, 7]⟩ with | .integral _ => true | _ => false

/-! ## Appendix B of the draft (v3), adapted to the built stages

Left out until their stages are built: D5's fallback base point (`basePt`, `iroot`, `ratRoot`),
`S1b`, and `integrateM1` (stage M1g). -/

-- the scope's curves (M1-D1): in scope
#guard superM1 (sup 2 (q [1, 0, 0, 1]))                 -- y² = x³ + 1 (genus 1)
#guard superM1 (sup 3 (q [1, 0, 1]))                    -- y³ = x² + 1 (genus 1)
#guard superM1 (sup 2 (q [1, 0, 0, 0, 0, 1]))           -- y² = x⁵ + 1 (genus 2)
#guard superM1 (sup 9 (q [-1, 1]))  = false             -- y⁹ = x − 1: genus 0, out of scope
#guard superM1 (sup 2 (q [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) = false  -- x⁹(x+1): not squarefree
#guard superM1 (sup 2 (q [1, 0, 0, 0, 1])) = false     -- y² = x⁴ + 1: gcd(2, 4) = 2
#guard superM1 (sup 2 (q [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) = false  -- genus 5
#guard superM1 (sup 3 (q [0, 0, 1])) = false            -- y³ = x²: not squarefree
#guard superM1 ⟨2, [q [-1, 0, 0, 1], q [1]]⟩ = false   -- y² + y = x³ + 1: not of the form yⁿ = T
#guard sqfreeQ (q [1, 0, 0, 1]) && !sqfreeQ (q [1, 2, 1])

-- P1: the Eisenstein witness passes on the scope (M1-S1) ...
#guard checkEis (sup 2 (q [1, 0, 0, 1])) (eisOf (sup 2 (q [1, 0, 0, 1])))
#guard checkEis (sup 3 (q [1, 0, 1])) (eisOf (sup 3 (q [1, 0, 1])))
#guard checkEis (sup 7 (q [1, 1, 1])) (eisOf (sup 7 (q [1, 1, 1])))   -- y⁷ = x² + x + 1 (genus 3)
-- ... and fails off it (negative controls: not squarefree; not superelliptic)
#guard !checkEis (sup 2 (q [1, 2, 1])) (eisOf (sup 2 (q [1, 2, 1])))
#guard !checkEis ⟨2, [q [-1, 0, 0, 1], q [1]]⟩ (eisOf ⟨2, [q [-1, 0, 0, 1], q [1]]⟩)
-- P1 as a computable service (R2, review L-1): through the instance
#guard curveService.check (sup 2 (q [1, 0, 0, 1])) (curveService.produce (sup 2 (q [1, 0, 0, 1])))
#guard !curveService.check (sup 2 (q [1, 2, 1])) (curveService.produce (sup 2 (q [1, 2, 1])))

-- P2 (review H-1, M-1): the computed structure constants pass (c0)–(c1), both sides, up to n = 9
-- (the Round-2 (c4) loop would need 9⁹ products here)
#guard checkC01 (sup 2 (q [1, 0, 0, 1])) (powB 2) (mcPow (sup 2 (q [1, 0, 0, 1])))
#guard checkC01 (sup 3 (q [1, 0, 1])) (powB 3) (mcPow (sup 3 (q [1, 0, 1])))
#guard checkC01 (sup 9 (q [1, 0, 1])) (powB 9) (mcPow (sup 9 (q [1, 0, 1])))      -- y⁹ = x² + 1
#guard checkC01 (sup 2 (q [1, 0, 0, 1])).atInf (biInf (sup 2 (q [1, 0, 0, 1]))) (mcInf (sup 2 (q [1, 0, 0, 1])))
#guard checkC01 (sup 3 (q [1, 0, 0, 0, 1])).atInf (biInf (sup 3 (q [1, 0, 0, 0, 1])))
  (mcInf (sup 3 (q [1, 0, 0, 0, 1])))                                               -- y³ = x⁴ + 1
#guard checkC01 (sup 9 (q [1, 0, 1])).atInf (biInf (sup 9 (q [1, 0, 1]))) (mcInf (sup 9 (q [1, 0, 1])))
#guard checkC01 (sup 7 (q [1, 1, 1])).atInf (biInf (sup 7 (q [1, 1, 1]))) (mcInf (sup 7 (q [1, 1, 1])))
#guard checkC01 (sup 2 (q [1, 0, 0, 0, 0, 1])).atInf (biInf (sup 2 (q [1, 0, 0, 0, 0, 1])))
  (mcInf (sup 2 (q [1, 0, 0, 0, 0, 1])))                                           -- y² = x⁵ + 1
-- the closed form at infinity: y⁹ = x² + 1 has r = 9 − 2 = 7, aᵢ = ⌊7i/9⌋
#guard infA (sup 9 (q [1, 0, 1])) == [0, 0, 1, 2, 3, 3, 4, 5, 6]
-- forgeries rejected (rule 9b): the default constants (H-1's mc = default), the power basis's
-- constants used at infinity, and the infinity constants with one exponent raised
#guard !checkC01 (sup 2 (q [1, 0, 0, 1])) (powB 2) default
#guard !checkC01 (sup 9 (q [1, 0, 1])).atInf (biInf (sup 9 (q [1, 0, 1]))) (mcPow (sup 9 (q [1, 0, 1])))
#guard !checkC01 (sup 9 (q [1, 0, 1])).atInf ⟨(powB 9).num, [1, 1, pX, pX ^ 2, pX ^ 3, pX ^ 4, pX ^ 4, pX ^ 5, pX ^ 6]⟩
  (mcDiag 9 (-((sup 9 (q [1, 0, 1])).atInf.low.getD 0 0)) [0, 0, 1, 2, 3, 4, 4, 5, 6])
-- the vacuous-unit forgery (review H-1, permanent): with `mc = default` the unit check of
-- `checkPrin` passes for the non-unit pair u = 5 + 7y, u' = 11 + 13x·y on y² = x³ + 1 ...
#guard leqN 2 (prodCoords 2 default [5, 7] [11, 13 * pX]) (lscale 3 (default : MaxCert).one)
-- ... and `checkPrinP`'s constants reject it, while a genuine unit pair (y · y = x³ + 1 = δδ') passes
#guard !leqN 2 (prodCoords 2 (mcPow (sup 2 (q [1, 0, 0, 1]))) [5, 7] [11, 13 * pX])
  (lscale 3 (mcPow (sup 2 (q [1, 0, 0, 1]))).one)
#guard leqN 2 (prodCoords 2 (mcPow (sup 2 (q [1, 0, 0, 1]))) [0, 1] [0, 1])
  (lscale (q [1, 0, 0, 1]) (mcPow (sup 2 (q [1, 0, 0, 1]))).one)

-- the support entry point is satisfiable (review H-1: v1's hypotheses were not): ADR 0029's own
-- fibre at infinity for y³ = x⁴ + 1 (Test/Adr29Checks.lean, verbatim), whose basis is `biInf`
def C_pic : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩
def Bi_pic : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩
def PW_pic_pinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }
def FWi_pic : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic_pinf], []⟩
#guard superM1 C_pic && C_pic.n == 3 && C_pic.low == (sup 3 (q [1, 0, 0, 0, 1])).low
#guard Bi_pic.den == (biInf C_pic).den && Bi_pic.num == (biInf C_pic).num
#guard checkSuppP C_pic ⟨[], FWi_pic⟩
-- forgeries: the fibre emptied; the fibre over t passed off as a finite fibre with the same π;
-- the support on a curve outside the scope
#guard !checkSuppP C_pic ⟨[], { FWi_pic with places := [] }⟩
#guard !checkSuppP C_pic ⟨[FWi_pic], FWi_pic⟩
#guard !checkSuppP (sup 2 (q [1, 2, 1])) ⟨[], FWi_pic⟩
-- the re-review's forgery (L-1, permanent; rule 9b): y³ = x⁴ + x³ (T = x³(x + 1), not squarefree, so
-- outside the scope) with the same r = 2 at infinity and a fibre at infinity that passes every
-- other check (w = s²(1 + s³)^{1/3}, 24 terms, in ADR 0029's format from PW_pic_pinf; the re-review's
-- a/tail.lean, verbatim): only `superM1` rejects it (mutant M12)
def C_bad : Curve := sup 3 (q [0, 0, 0, 1, 1])
def PW_bad : PlaceW := { PW_pic_pinf with ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-154/6561 : ℚ)], (0 : PQ), (0 : PQ), ofList [(374/19683 : ℚ)]] }
def FWi_bad : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_bad], []⟩
#guard superM1 C_bad = false
#guard checkC01 C_bad (powB 3) (mcPow C_bad)
#guard checkC01 C_bad.atInf (biInf C_bad) (mcInf C_bad)
#guard checkFibre C_bad.atInf (biInf C_bad) FWi_bad
-- so checkSuppP without its superM1 conjunct accepts this support: the guard below catches M12
#guard !checkSuppP C_bad ⟨[], FWi_bad⟩
-- the principal-divisor entry point on that support: the trivial certificate (a = 1, D = E = 0)
-- passes; the forgery "(x) = −3∞" (ord_∞ x = −3 is right, but x has zeros over x = 0, which
-- nothing lists) passes every order check, and is rejected only by the unit check that reads the
-- computed constants (review H-1: with `mc = default` it would pass; mutant M14)
#guard checkPrinP C_pic ⟨[], FWi_pic⟩ ⟨[], [0]⟩ ⟨[], [0]⟩ ⟨[1, 0, 0], [], [1, 0, 0], []⟩
#guard ordInf C_pic (powB 3) 1 PW_pic_pinf [pX, 0, 0] == some (-3)
#guard !checkPrinP C_pic ⟨[], FWi_pic⟩ ⟨[], [-3]⟩ ⟨[], [0]⟩ ⟨[pX, 0, 0], [], [pX, 0, 0], []⟩

-- R1, L-2 of ADR 0052: the scopes have valid inputs (the zero integrand on y² = x³ + 1). The
-- curve fact is evaluated by `native_decide` (CompPoly's polynomial arithmetic is well-founded
-- recursion, which the kernel does not reduce; tests only, never in `Risch/`); the denominator by
-- the kernel (review L-4)
def zeroInp : AlgInput := ⟨sup 2 (q [1, 0, 0, 1]), [0], 1⟩
theorem zeroInp_super : superM1 zeroInp.C = true := by native_decide
theorem zeroInp_den : zeroInp.den ≠ 0 := one_ne_zero
theorem zeroInp_gVal {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal zeroInp Ck L) : R.gVal = 0 := by
  simp [AlgReal.gVal, zeroInp, AlgReal.vx, CPolynomial.toPoly_zero]
theorem zeroInp_res : RationalResidues zeroInp := by
  intro Ck L _ _ _ _ _ _ _ R p
  refine ⟨0, ?_⟩
  rw [zeroInp_gVal, map_zero]
  simp [DPlace.res, Risch.Hyp.Laurent.res]
theorem zeroInp_free : ResidueFree zeroInp := by
  intro Ck L _ _ _ _ _ _ _ R p
  rw [zeroInp_gVal]
  simp [DPlace.res, Risch.Hyp.Laurent.res]
example : S1 zeroInp := ⟨zeroInp_super, zeroInp_den, zeroInp_res⟩
example : S10 zeroInp := ⟨zeroInp_super, zeroInp_den, zeroInp_free⟩
-- the run answers on that input (R1/R2): the zero integrand is integral (the placeholder that
-- refused it is refuted by this and `completeOn_M10.total`)
#guard match integrateM10 zeroInp with | .integral _ => true | _ => false
example : ∀ why, integrateM10 zeroInp ≠ .refused why :=
  completeOn_M10.total zeroInp (valid_of_superM1 zeroInp zeroInp_super zeroInp_den)
    ⟨zeroInp_super, zeroInp_den, zeroInp_free⟩

-- the scopes' definitions, pinned (a change to M1-D1–M1-D3⁰ stops these compiling)
example (inp : AlgInput) :
    S1 inp = (superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp) := rfl
example (inp : AlgInput) :
    S10 inp = (superM1 inp.C = true ∧ inp.den ≠ 0 ∧ ResidueFree inp) := rfl
example (inp : AlgInput) : RationalResidues inp =
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
      p.res R.gVal ∈ Set.range (algebraMap ℚ Ck) := rfl
example (inp : AlgInput) : ResidueFree inp =
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L), p.res R.gVal = 0 := rfl
example (C : Curve) : superM1 C = (inScope5 C && match superF C with
    | some T => sqfreeQ T
    | none => false) := rfl
-- the residue clauses, as decided (M1-D15 as amended by amendment A item 4: on `red inp`)
example (inp : AlgInput) : resRational inp =
    ((factorQ (resPolyQ (red inp))).all (fun fe => fe.1.natDegree == 1) &&
     (factorQ (resPoly (upper (red inp)))).all fun fe => fe.1.natDegree == 1) := rfl
example (inp : AlgInput) :
    resZero inp = (isMonoZ (resPolyQ (red inp)) && isMonoZ (resPoly (upper (red inp)))) := rfl
example (inp : AlgInput) : red inp = { inp with num := yreduce inp.C.n inp.C.low inp.num } := rfl
#guard isMonoZ (q [0, 0, 3]) && !isMonoZ (q [1, 0, 3]) && !isMonoZ 0 && isMonoZ (q [2])
-- the split keeps the curve and the denominator, and drops only y⁰
#guard (upper ⟨sup 2 (q [1, 0, 0, 1]), [q [1], q [0, 1]], q [1, 1]⟩).num == [0, q [0, 1]]
-- P1 as a service: its producer and checker
example : curveService.produce = eisOf ∧ curveService.check = checkEis := ⟨rfl, rfl⟩

/-! ## M1c: the fibre producer (M1-S5, amendment B)

`fibreOf F C π` on the four kinds of fibre (rational and degree-2 `π`, unramified and totally
ramified), with F2's `factorSystemNF`, each passing `checkFibre` with `Σ e·deg μ/deg π = n`. -/

/-- A fibre's check and its places' `(e, deg μ)`. -/
def fibInfo (C : Curve) (π : PQ) : Bool × List (ℕ × ℕ) :=
  let fw := fibreOf factorSystemNF C π
  (checkFibre C (powB C.n) fw, fw.places.map fun w => (w.e, w.μ.natDegree))

-- y² = x³ + 1: over x − 2 (`T = 9`) two rational places; over x − 1 (`T = 2`) one of degree 2;
-- over x + 1 and x² − x + 1 (`π ∣ T`) one ramified place; over x² + 1 one place of degree 4
#guard fibInfo C3 (q [-2, 1]) == (true, [(1, 1), (1, 1)])
#guard fibInfo C3 (q [-1, 1]) == (true, [(1, 2)])
#guard fibInfo C3 (q [1, 1]) == (true, [(2, 1)])
#guard fibInfo C3 (q [1, -1, 1]) == (true, [(2, 2)])
#guard fibInfo C3 (q [1, 0, 1]) == (true, [(1, 4)])
-- y³ = x² + 1: over x² + 2 (the places spike's fibre: `Y³ − T(α)` splits as degrees 1 and 2 over
-- `ℚ(α)`, the second through the norm-and-shift primitive element), over x, and ramified over x² + 1
abbrev C32 : Curve := sup 3 (q [1, 0, 1])
#guard fibInfo C32 (q [2, 0, 1]) == (true, [(1, 2), (1, 4)])
#guard fibInfo C32 (q [0, 1]) == (true, [(1, 1), (1, 2)])
#guard fibInfo C32 (q [1, 0, 1]) == (true, [(3, 2)])
-- amendment B's pin on the built producer
#guard (fibreOf factorSystemNF C32 (q [2, 0, 1])).π == q [2, 0, 1]

-- amendment B's permanent negative control: a producer that answers every `π` with the fibre over
-- `x − 2` passes `checkFibre` (which checks a fibre against its own `fw.π`) on `π = x − 3`, so
-- M1-S5 alone holds for it; only `fibreOf_π` excludes it
def fibreBad (C : Curve) (_π : PQ) : FibreW := fibreOf factorSystemNF C (q [-2, 1])
#guard checkFibre C3 (powB C3.n) (fibreBad C3 (q [-3, 1]))
#guard (fibreBad C3 (q [-3, 1])).π != q [-3, 1]
example : ¬ ∀ π : PQ, (fibreBad C3 π).π = π := fun h => by
  have := h (q [-3, 1]); revert this; decide +kernel

-- forgeries `checkFibre` rejects: a place dropped (the count fails), a place repeated (no
-- separator works), the ramified place as unramified (`e := 1`), the degree-2 place over `x − 1`
-- moved over `x − 2`
def fw2 : FibreW := fibreOf factorSystemNF C3 (q [-2, 1])
#guard !checkFibre C3 (powB C3.n) ⟨fw2.π, fw2.places.take 1, []⟩
#guard !checkFibre C3 (powB C3.n) ⟨fw2.π, [fw2.places.head!, fw2.places.head!], fw2.sep⟩
def fwr : FibreW := fibreOf factorSystemNF C3 (q [1, 1])
#guard !checkFibre C3 (powB C3.n) ⟨fwr.π, fwr.places.map fun w => { w with e := 1 }, []⟩
#guard !checkFibre C3 (powB C3.n) ⟨q [-2, 1], (fibreOf factorSystemNF C3 (q [-1, 1])).places, []⟩

end Risch.AlgC.M1.T54

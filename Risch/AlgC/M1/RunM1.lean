import Risch.AlgC.M1.RunRem
import Risch.AlgC.F2.Deliver

/-!
# ADR 0054 stage M1g-a: the milestone's run `integrateM1` (M1-D20)

Everything is computed on `red inp` (amendment A item 4), with no producer argument (rule R2):

1. Refusals as `integrateM10`, except that the residue clause is `resRational` (M1-S13).
2. If the `y^{≥1}` part is residue-free (its `R(Z)` a monomial), `solveRest`: the rational part's
   certificate (`ratCert`, with its logs) and M1⁰'s linear system for the `y^{≥1}` part.
3. Otherwise (`resBranch`), on `S1b` (`basePt`): the residue divisor `(m, s, mD) = resDivOf`
   (M1-S19), a D5 prime past `witBound s` and `sepBound s T` (`primeRun`, M1-S23ᵇ), the order
   `N = ordRed … (ordFuel …)` (M1-S10s, M1-S10), and `prinOf` on `N·mD` over the support at
   `precN` (M1-S11). A certificate gives the log term `a·log u`, `a = 1/(m·N)`, with the rational
   part's logs `Σ cᵢ log vᵢ` (`ratCert`); the remainder `g − a·u′/u − Σ cᵢ·vᵢ′/vᵢ` (`remIn`, `remB2`;
   residue-free, the lead's decision at M1g-b) goes through step 2. No certificate gives
   `notElementary` (M1-S9, M1-S25, M1-S12ᵇ, M1-S11: stage M1g-b).
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly

/-- **M1g-a.** The answer from the rational part's certificate and the run's linear system for
the `y^{≥1}` part (M1⁰'s path on `J`), with extra log terms. -/
def solveRest (inp : AlgInput) (J : AlgInput) (extra : List (PQ × AElt)) : AlgResult inp :=
  match ratCert J with
  | none => .refused .outOfScope
  | some rc =>
    match (gcertOf J).lin with
    | .sol cs => .integral ⟨pX, addAnti (gcertOf J).B.num.length (antiNs (gcertOf J) cs)
        (antiDd (gcertOf J)) rc.v.num rc.v.den, ratLogs rc ++ extra⟩
    | .incons _ => .notElementary

/-- **M1g-a. The residue branch** (on `S1b`): residue divisor, prime, order, principality, the log
term and the remainder. -/
def resBranch (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult inp :=
  match hT : superF J.C, hA : basePt J.C with
  | some T, some (x₀, y₀) =>
    let rd := resDivOf Risch.AlgC.F2.factorSystemNF J
    let B := max (witBound rd.2.1) (sepBound rd.2.1 T)
    let p := primeRun J.C T x₀ y₀ B (primeOfB_exists h hT hA B)
    haveI : Fact p.Prime :=
      ⟨prime_of_goodRed5 (primeRun_spec h hT hA B (primeOfB_exists h hT hA B)).2.1⟩
    match ordRed p J.C rd.2.1 rd.2.2 (ordFuel p J.C.n T.natDegree) with
    | none => .refused .outOfScope
    | some N =>
      let mN := Mults.smul N rd.2.2
      let s' := supportN Risch.AlgC.F2.factorSystemNF J.C rd.2.1 (precN J.C.n mN)
      match prinOf J.C s' mN with
      | none => .notElementary
      | some pc =>
        match ratCert J with
        | none => .refused .outOfScope
        | some rc =>
          let a : ℚ := 1 / ((rd.1 : ℚ) * N)
          solveRest inp (remIn J (remB2 J s' pc a rc.logs))
            (ratLogs rc ++ [(pC a, bAElt J.C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])
  | _, _ => .refused .outOfScope

/-- **M1-D20. The milestone's run** (stage M1g; no producer argument). -/
def integrateM1 (inp : AlgInput) : AlgResult inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if resRational inp = false then .refused .outOfScope
    else if isMonoZ (resPoly (upper (red inp))) then solveRest inp (red inp) []
    else resBranch inp (red inp) h
  else .refused .outOfScope

end Risch.AlgC.M1

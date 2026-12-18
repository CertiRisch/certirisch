import Risch.Route.Run2
import Tool.Prod.G0

/-!
# ADR 0070 U6 (§14.6, the middle way): the `sq` producer, ported to Lean

An **untrusted** producer for `toXYk`'s problem (several square roots `√Pᵢ`): the stored components and the
certificate of ADR 0016, made as the Python producer (`scripts/sq_frontend.py`) makes them. **Every offer goes through
the signed-off checks** (`checkSrcQ`, `checkIndep`, `checkAllComps`) inside the route.

- The stored part: the components of the integrand in the multiquadratic basis, by the library's own `Risch.Sqrt.toMQ`.
- The independence witness: Bézout pairs `s·P + t·P′ = 1` (squarefree) and `s·Pᵢ + t·Pⱼ = 1` (coprime), by
  `Risch.Poly.bezout`.
- Each component `c_S·y_S`: `zero`; for `S = ∅`, the library's rational integrator's certificate (`risch Tower.base`);
  for `deg R_S ≤ 2`, the `g0` port's parametrization of `y_S² = R_S` and the rational integrator's certificate for
  `c_S(X)·Y·X′` (ADR 0016's `g0` component).
- **Not here:** a component with `deg R_S ≥ 3` needs the Hyp family's log certificate or its refutation; this producer
  then makes no offer, and the Python `sq` producer (terminal and notebook) is used instead (§14.6).
-/

namespace Risch.Tool.Prod

open Risch Risch.G0 Risch.Route Risch.Sqrt Risch.Hyp

/-- The rational integrator's certificate for a level-0 integrand, as a component certificate (`none` if it does
not answer `integral`). -/
def ratComp (g : Lvl 0) : Option (Lvl 0 × List (ℚ × Lvl 0) × List (RootSumX 0)) :=
  match risch Tower.base g with
  | .integral ic _ => some (ic.v, ic.logs, ic.roots)
  | _ => none

/-- Bézout's pair for `a·p + b·q = 1`, if `p`, `q` are coprime polynomials. -/
def bez (p q : Lvl 0) : Option (Lvl 0 × Lvl 0) :=
  let (s, t) := Risch.Poly.bezout (numP p) (numP q)
  let sL := ofP s
  let tL := ofP t
  if sL * p + tL * q = 1 then some (sL, tL) else none

/-- **The `sq` producer** (`Producers2.sq`). -/
def sq (p : XYkProblem) : Option (SqStored × SqCert) := do
  let P := p.P
  -- polynomial radicands (`checkIndep` reads polynomials)
  if P.any (fun a => denP a != 1) then none
  let comps ← toMQ P p.src
  let sqs ← P.mapM fun a => bez a (D0 a)
  let cops ← (pairs P.length).mapM fun (i, j) => bez (P.getD i 1) (P.getD j 1)
  let indep : IndepCert := ⟨sqs, cops⟩
  let inp : SqInput := ⟨P, p.src, comps⟩
  let certs ← (List.range (2 ^ P.length)).mapM fun n => do
    let c := mqGet comps n
    if c = 0 then pure CompCert.zero
    else if n == 0 then
      let (v, logs, roots) ← ratComp c
      pure (CompCert.rat v logs roots)
    else
      let R := Risch.Sqrt.radProd P n
      if pdeg R ≤ 2 then
        let (coord, X, Y) ← param2 R
        let (v, logs, roots) ← ratComp (subst X c * Y * D0 X)
        pure (CompCert.g0 X Y coord v logs roots)
      else none   -- deg R_S ≥ 3: the Hyp family's (Python for now)
  let cert : SqCert := ⟨indep, certs, none⟩
  -- the producer's own check (the route checks again)
  if !(checkSrcQ inp && checkIndep P indep && checkAllComps inp cert) then none
  pure (⟨comps⟩, cert)

end Risch.Tool.Prod

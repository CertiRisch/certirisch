import Risch

/-!
# Axiom audit

Prints the axioms of **every** declaration defined in a `Risch.*` module, one
line per declaration, followed by a count.  New declarations are picked up
automatically; there is no list to maintain.

`scripts/check_axioms.sh` runs this file and fails if any declaration depends
on an axiom other than `propext`, `Classical.choice`, and `Quot.sound`.

It also audits the CompPoly bridge lemmas the project relies on (ADR 0003;
listed in `Risch/Rational/Poly.lean`). Add a name to `compPolyBridge` when
the project starts using a new one.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut lines : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Risch).isPrefixOf m then
      for n in env.header.moduleData[i]!.constNames do
        if !n.isInternal then
          let axs ← liftCoreM <| collectAxioms n
          let axStrs := axs.toList.map toString
          lines := lines.push s!"'{n}' depends on axioms: [{", ".intercalate axStrs}]"
  for l in lines.qsort (· < ·) do
    logInfo l
  logInfo s!"audited {lines.size} declarations"

/-- CompPoly declarations the project relies on (ADR 0003). -/
def compPolyBridge : List Lean.Name :=
  [``CompPoly.CPolynomial.ringEquiv,
   ``CompPoly.CPolynomial.toPoly_injective,
   ``CompPoly.CPolynomial.toPoly_add,
   ``CompPoly.CPolynomial.toPoly_mul,
   ``CompPoly.CPolynomial.toPoly_one,
   ``CompPoly.CPolynomial.toPoly_pow,
   ``CompPoly.CPolynomial.toPoly_sub,
   ``CompPoly.CPolynomial.toPoly_zero,
   ``CompPoly.CPolynomial.natDegree_toPoly,
   ``CompPoly.CPolynomial.C_toPoly,
   ``CompPoly.CPolynomial.leadingCoeff_toPoly,
   ``CompPoly.CPolynomial.derivative_toPoly,
   ``CompPoly.CPolynomial.div_toPoly_eq_div,
   ``CompPoly.CPolynomial.mod_toPoly_eq_smul_mod,
   ``CompPoly.CPolynomial.xgcd_toPoly_eq_xgcd,
   ``CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd,
   ``CompPoly.CPolynomial.CLagrange.cinterpolate_eq_interpolate,
   -- P10b (review F2, and the run's stages)
   ``CompPoly.CPolynomial.X_toPoly,
   ``CompPoly.CPolynomial.coeff_toPoly,
   ``CompPoly.CPolynomial.toPoly_neg,
   ``CompPoly.CPolynomial.monic_toPoly_iff,
   ``CompPoly.CPolynomial.toPoly_eq_zero_iff,
   ``CompPoly.CPolynomial.coeff_eq_zero_of_natDegree_lt,
   ``CompPoly.CPolynomial.modByMonic_toPoly_eq_modByMonic,
   ``CompPoly.CPolynomial.toPoly_mapRingHom]

open Lean Elab Command in
#eval show CommandElabM Unit from do
  for n in compPolyBridge do
    let axs ← liftCoreM <| collectAxioms n
    let axStrs := axs.toList.map toString
    logInfo s!"'{n}' depends on axioms: [{", ".intercalate axStrs}]"
  logInfo s!"audited {compPolyBridge.length} CompPoly bridge declarations"

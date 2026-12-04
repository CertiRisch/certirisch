import Risch.AlgC.M3.FibreInf3
import Risch.AlgC.M3.InfDefs
import Risch.AlgC.M1.ResDivDefs

/-!
# ADR 0060 stage S3: **M3-D14's body** `resDivOf3`, the residue divisor on K1 (for sign-off)

`resDivOf3 F inp = (m, s, mD)`, computed from `inp` (rule 9c), as milestone 1's `resDivOf` with the
places at infinity:
- the finite part is milestone 1's: the fibres `fibreOf F C π` over the factors `π` of the remainder's
  denominator `D`, with the readings `resAt` (`e·gAt(α, β)·t(α)` mod `μ_w`, its constant coefficient);
- the fibre at infinity is `fibreInfOf3 C` (M3-D12): one place per monic irreducible factor `q` of
  `Yᵍ − lc T` over `ℚ`;
- at the place of `q` the residue of the `y^{≥1}` part is `(−ord x / e)·β(θ)`, `θ` a root of `q`
  (M3-S4's `res_inf_eq`), with `β` the list `rInf` reads (M3-D6c: `β₀ = 0`,
  `βₘ = infCoef n T (num_{e·m}) den m`, on `upper (red inp)`); the reading `resInfQ3` is the constant
  coefficient of `β(Y) mod q` (`evK`), which is `β(θ)` when that value is rational (on `S₁`);
- `m` is the common denominator of all readings, finite and infinite, and `mD` is `m·q_w` at every
  listed place.

**Cyclic-specific (a producer).** Judged by the per-place statements `resDiv_spec3`/`resDiv_forall3`
(general place data: `DOver`, `wdivFun`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1

/-- The list `β` that `rInf` reads on `upper (red inp)` (M3-D6c's list; `[]` off K1). -/
def betaInf3 (inp : AlgInput) : List ℚ :=
  match superF inp.C with
  | none => []
  | some T =>
    let n := inp.C.n
    let g := Nat.gcd n T.natDegree
    let e := n / g
    (List.range g).map fun m => if m = 0 then 0 else
      infCoef n T ((upper (red inp)).num.getD (e * m) 0) (upper (red inp)).den m

/-- The residue read at the place at infinity of the factor `q`: the constant coefficient of
`β(Y) mod q`, i.e. `β(θ)` for a root `θ` of `q` when that value is rational. -/
def resInfQ3 (inp : AlgInput) (q : PQ) : ℚ := (evK q pX (ofList (betaInf3 inp))).coeff 0

/-- **M3-D14's body. K1's residue divisor:** milestone 1's finite part, the fibre at infinity
`fibreInfOf3` with the readings `resInfQ3` at its places (in `infFactors3`'s order), one common
denominator `m` over all readings. -/
def resDivOf3 (F : FactorDeliverable) (inp : AlgInput) : ℕ × WSupp × Mults :=
  let hw := hermOf inp.C (gOf inp)
  let s : WSupp := ⟨(factorQ hw.r.d).map fun pe => fibreOf F inp.C pe.1, fibreInfOf3 inp.C⟩
  let qs : List (List ℚ) := s.fins.map fun fw => fw.places.map (resAt inp.C.n hw)
  let qi : List ℚ := (infFactors3 (infData3 inp.C)).map (resInfQ3 inp)
  let m := denLcmL (qs.flatten ++ qi)
  (m, s, ⟨qs.map (·.map fun q : ℚ => (q * (m : ℚ)).num), qi.map fun q : ℚ => (q * (m : ℚ)).num⟩)

end Risch.AlgC.M3
